"""Targeted numerical checks for the four Paper 1 proof obligations."""

import unittest

import numpy as np
from scipy.integrate import quad
from scipy.linalg import eigvalsh, solve, toeplitz
from scipy.optimize import brentq, minimize_scalar
from scipy.special import ndtr, ndtri

from equilibrium_uniform_cut_check import ar_coeffs, post_cut_from_phi, reduced, roots, simulate_ar
from exact_rate_check import (
    gamma, harm, price_record_ceiling_decision, price_record_cut_budget, price_record_log_depths,
)


class FourProofGaps(unittest.TestCase):

    def test_stationary_kl_and_whittle(self):
        omega = 2 * np.pi * np.arange(32768) / 32768
        w = np.exp(-1j * omega)
        # These models each retain the infinite geometric feedback tail.
        a0 = 0.9 / np.abs(1 - 0.25 * w - 0.12 * w / (1 - 0.55 * w)) ** 2
        a1 = 1.1 / np.abs(1 - 0.18 * w - 0.10 * w / (1 - 0.62 * w)) ** 2
        c0, c1 = np.fft.ifft(a0).real, np.fft.ifft(a1).real
        ratio = a1 / a0
        limit = np.mean(ratio - 1 - np.log(ratio)) / 2
        errors = []
        for n in (16, 64, 256):
            s0, s1 = toeplitz(c0[:n]), toeplitz(c1[:n])
            log0 = np.linalg.slogdet(s0)[1]
            log1 = np.linalg.slogdet(s1)[1]
            kl = (np.trace(solve(s0, s1, assume_a="pos")) - n - log1 + log0) / 2
            eig = eigvalsh(s1, s0)
            np.testing.assert_allclose(kl, np.sum(eig - 1 - np.log(eig)) / 2, atol=1e-11)
            errors.append(abs(kl / n - limit))
        assert errors[2] < errors[1] < errors[0]
        assert errors[2] < 2e-4


    def test_observable_yule_walker_reconstructs_gaussian_ar(self):
        rng = np.random.default_rng(724)
        n, rep, phi = 16384, 96, 0.55
        errors = rng.normal(size=(rep, n + 1))
        from scipy.signal import lfilter

        x = lfilter([1.0], [1.0, -phi], errors, axis=1)
        x += rng.normal(scale=1 / np.sqrt(1 - phi**2), size=(rep, 1)) * phi ** (
            1 + np.arange(n + 1)
        )
        prices = x + np.cumsum(rng.normal(scale=0.25, size=(rep, n + 1)), axis=1)
        y = np.diff(prices, axis=1)
        depth = 10
        empirical = np.stack([np.mean(y[:, lag:] * y[:, :-lag], axis=1) for lag in range(1, depth + 1)])
        lag = np.arange(1, depth + 1)
        cov = phi ** np.arange(depth + 2) / (1 - phi**2)
        truth = 2 * cov[lag] - cov[lag - 1] - cov[lag + 1]
        assert np.max(np.abs(empirical.mean(axis=1) - truth)) < 0.012
        c0 = -(lag @ empirical)
        c1 = -((lag[1:] - 1) @ empirical[1:])
        assert np.median(np.abs(c1 / c0 - phi)) < 0.045


    def test_price_record_budget_root_and_fallback(self):
        primitives = (0.2, 0.34, 1.0, 1.0)
        weights, memories = np.array([0.033, 0.027]), np.array([0.25, 0.5])
        theta, margin = 0.5, 0.005
        pre = roots(1.0, weights, memories, primitives, n=1001)[-1][0]
        post = roots(theta, weights, memories, primitives, n=1001)[-1][0]
        truth = reduced(post, theta, weights, memories, primitives)["S_direct"]
        phi, model = ar_coeffs(pre, 1.0, weights, memories, primitives, 50)
        np.testing.assert_allclose(
            post_cut_from_phi(phi, primitives, theta, search_floor=0.885),
            (truth, post, pre),
            atol=1e-10,
        )

        rng = np.random.default_rng(2807)
        n = 2**20
        x = simulate_ar(phi, n, rng, sigma=model["kappa_star"])
        prices = x + np.cumsum(rng.standard_normal(n))
        estimate, root, _ = price_record_cut_budget(prices, primitives, theta, 0.5, margin, 14)
        order, depth = price_record_log_depths(len(prices) - 1, 0.5, 0.6)
        self.assertGreaterEqual(depth, order + 1)
        self.assertEqual(depth, 14)
        automatic = price_record_cut_budget(
            prices, primitives, theta, 0.5, margin, covariance_radius=0.6,
        )
        np.testing.assert_equal(automatic[:2], (estimate, root))
        self.assertIs(price_record_ceiling_decision(
            prices, primitives, theta, 0.5, margin,
            covariance_radius=0.6, radius=0.0, ceiling=estimate + 0.01,
        ), True)
        self.assertLess(abs(estimate - truth), 0.10)
        self.assertLess(abs(root - post), 0.02)
        self.assertTrue(np.isnan(
            price_record_cut_budget(np.ones(1024), primitives, theta, 0.5, margin, 12)[0]
        ))
        self.assertEqual(
            price_record_cut_budget(prices, primitives, 0.0, 0.5, margin, 14)[0], primitives[0]
        )

    def test_price_record_ceiling_decision(self):
        prices = np.ones(1024)
        primitives = (0.25, 0.34, 1.0, 1.0)
        args = (prices, primitives, 0.0, 0.5, 0.005, 12)
        self.assertIs(price_record_ceiling_decision(*args, radius=0.125, ceiling=0.5), True)
        self.assertIs(price_record_ceiling_decision(*args, radius=0.125, ceiling=0.0), False)
        self.assertIsNone(price_record_ceiling_decision(*args, radius=0.125, ceiling=0.375))
        self.assertIsNone(price_record_ceiling_decision(*args, radius=0.125, ceiling=0.125))
        self.assertIsNone(price_record_ceiling_decision(
            prices, primitives, 0.5, 0.5, 0.005, 12, radius=0.125, ceiling=0.5,
        ))
        with self.assertRaises(ValueError):
            price_record_ceiling_decision(*args, radius=-0.01, ceiling=0.5)

    def test_signed_gaussian_quadratic_log_mgf(self):
        eigenvalues = np.array([-0.65, 0.44, 0.08, 0.29])
        s = 0.25
        numerical = [
            quad(lambda z: np.exp(s * lam * (z**2 - 1) - z**2 / 2) / np.sqrt(2 * np.pi),
                 -np.inf, np.inf)[0]
            for lam in eigenvalues
        ]
        expected = -s * eigenvalues.sum() - np.log1p(-2 * s * eigenvalues).sum() / 2
        np.testing.assert_allclose(np.log(numerical).sum(), expected, atol=1e-12)
        assert expected <= 4 * s**2 * (eigenvalues @ eigenvalues)


    def test_slit_harmonic_measure_and_endpoint_distance(self):
        b = 0.7
        for z in (0.75, 0.85, 0.95):
            h, residual = harm(z, b)
            assert gamma(z, b) < h < 1
            assert residual < 1e-7
        a = 0.4
        theta = np.linspace(0, 2 * np.pi, 4097)
        for n in (10, 100, 1000):
            v = np.exp(1j * theta) * (1 + 1 / n)
            w = a / 2 * (v + 1 / v)
            distance = np.abs(w - np.clip(w.real, -a, a))
            lower = a / (2 * (1 + 1 / n)) / n**2
            assert distance.min() >= lower * (1 - 1e-8)
            np.testing.assert_allclose(distance.min(), lower, rtol=1e-8)


    def _check_uniform_monitoring(self, two_sided):
        n, length, loss, k, d0 = 4, 10**10, 4, 1, 1
        for alpha in np.linspace(0.05, 0.35, 11):
            cutoff = ndtri(1 - alpha / 2 if two_sided else 1 - alpha)

            def density(z):
                return np.exp(-z**2 / 2) / np.sqrt(2 * np.pi)

            def power(s):
                return ndtr(s - cutoff) + (ndtr(-s - cutoff) if two_sided else 0)

            def cost(d):
                shift = np.sqrt(2 * length) * d ** (n / 2)
                return loss * power(shift) + k * (d0 - d) ** 2

            def derivative(d):
                shift = np.sqrt(2 * length) * d ** (n / 2)
                slope = density(shift - cutoff) - (density(shift + cutoff) if two_sided else 0)
                return loss * slope * np.sqrt(2 * length) * (n / 2) * d ** (n / 2 - 1) - 2 * k * (d0 - d)

            if two_sided:
                guess = (2 * k * d0 / (n * loss * 2 * cutoff * density(cutoff) * length)) ** (1 / (n - 1))
            else:
                guess = (4 * k * d0 / (n * loss * np.sqrt(2) * density(cutoff))) ** (
                    2 / (n - 2)
                ) * length ** (-1 / (n - 2))
            optimum = brentq(derivative, 0, 2 * guess, xtol=1e-14)
            np.testing.assert_allclose(optimum, guess, rtol=0.005)
            assert cost(optimum) <= np.min([cost(d) for d in np.geomspace(2 * guess, 1, 1000)])
            assert power(np.sqrt(2 * length) * optimum ** (n / 2)) - alpha < 0.002
            low_stakes = minimize_scalar(
                lambda d: 0.5 * power(np.sqrt(2 * length) * d ** (n / 2)) + (1 - d) ** 2,
                bounds=(0, 1),
                method="bounded",
            )
            assert low_stakes.x > 0.99

    def test_one_sided_monitoring_asymptotics(self):
        self._check_uniform_monitoring(False)

    def test_two_sided_monitoring_asymptotics(self):
        self._check_uniform_monitoring(True)


if __name__ == "__main__":
    unittest.main()
