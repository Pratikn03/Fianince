## 7. Which claims of the text survive

Economy 1 = tables above with prescribed fast desk (t4). Economy 1r = the same with a responding fast desk (t5). Economy 2 = the 20 Dec code.

| Claim in the paper | Verdict | Evidence |
|---|---|---|
| A gross kink locks gradient learners | **Survives, if the kink exceeds the sleeve's profit** | 0/200 at every tau in economies 1 and 1r. But economy 1 does not test the kink: with prescribed gross responses the sleeve's profit stays negative (-0.074 to -0.029 per unit), and no fee also gives 0/200. Economy 1r is a real test: profit +0.12 to +0.13 per unit, kinks 0.25-0.75, 0/200. In economy 2 a kink of 0.25 is too small: 33/200 wake; 0.10: 2/200; 0.50 and 0.75: 0/200 |
| Smooth and firm-netted fees wake gradient learners on 200/200 seeds | **Direction survives, the numbers do not** | Economy 1: 1, 7, 0 (smooth 1.5, 2.75, 8) and 4 (netted) of 200 at the paper's threshold 0.05. The sleeve does leave zero: 197, 200, 200 and 195 of 200 exceed 0.01, against 2 with no fee. Economy 1r: 200/200 for smooth 1.5, 2.75 and netted; 0/200 for smooth 8. Economy 2: 200/200 for all four |
| Failure of smooth and netted fees is "consistent across every learner" | **Fails** | Smooth 8 wakes 0, 5, 0 of 200 (gradient, Hedge, epsilon-greedy) in economy 1. Epsilon-greedy under smooth 1.5 wakes 85/200, not distinguishable from no fee (66/200, p = 0.063). Hedge under netted fees wakes 0/200 in economy 2 |
| Gradient verdicts are "100% invariant" to the wake threshold | **Fails** | Smooth 1.5: 197, 1, 0 of 200 at 0.01, 0.05, 0.10 |
| Exploring learners escape the gross kink | **Only through their exploration floor** | Epsilon-greedy holds mean exposure of about 0.025 under every rule (200/200 above 0.01). At 0.05 a gross kink gives 18, 1, 0, 0 of 200 for tau = 0.10, 0.25, 0.50, 0.75 against 66 with no fee, so the kink suppresses it. In economy 2 it wakes in 48-53 of 200 under every kink, as under no fee (48) |
| Deadband share tracks p_atom for spread twins | **Survives** (an accounting identity plus sampling error) | 0.000, 0.249, 0.500, 0.750, 1.000 |
| Spread-twin exposure falls gradually: 200, 200, 200, 176, 0 wakes | **Fails** | 4, 0, 0, 0, 0 at 0.05; 195, 1, 0, 0, 0 at 0.01. An atom of 0.25 already locks the twin here, because 0.5 x 0.25 exceeds its profit |
| Conditioning twins wake 200/200 for p <= 0.75 and have zero share | **Share survives, 200/200 fails** | Share 0. Wakes 4, 3, 2, 1, 0 at 0.05 and 195, 175, 148, 101, 0 at 0.01. They do escape the atom that locks spread twins |
| Maximum exposure before the intervention is 0.0000 | **Fails** | Gradient 0.057 (economy 1), 0.013 (t5), 0.336 (economy 2) |
| Gross kinks raise the baseline Var(P_A) by 1.7% to 36.8% | **Sign reverses in economy 1** | -0.6%, -1.6%, -2.8%, -3.5%. Smooth 2.75: -7.3% (printed +111.9%). With a responding desk (1r): between 0% and +2%. In economy 2 all fees cut Var sharply |
| Gross kinks cut fast-desk activity by 34%-68% | **Not reproduced; depends on the assumed response** | Prescribed: 10.7%, 20.0%, 28.2% (4.4% at 0.10). Responding desk: 95%-100% |
| c = 2.75 matches the damping of gross 0.50 | **Fails** | 71.8% against 20.0% |
| Waking changes Var by 0.07 to 0.18 | **Fails** | Gradient learner: at most 0.0002 in economy 1 (Hedge 0.004), at most 0.0024 in 1r, where waking *lowers* Var |
| Batch auctions: 0 wakes, 2.5% drop, +7.5% Var, +15.1% SD | **Only the 0 wakes survive** | 0/200; fast flow +52%; Var +29%; SD -6.4% (own reading of the batch rule) |
| Copycat-N under smooth fees follows the closed form | **Survives when copycats see the expected return** | All 18 cells within sampling error (breaches 5, 182, 103 against 4, 181, 106). This is close to a check of algebra. Learning from realised returns raises Var well above the formula (c = 1.5, N = 5: 183 breaches against 5) |
| The gross kink gives 0/200 breaches uniformly in N | **True by construction with expected returns; fails with realised returns** | Realised: 0, 0, 58, 200, 200, 200 of 200 for N = 1, 2, 5, 10, 20, 50. Noisy steps push projected learners off zero |
| Second parameter set: 200, 173, 200, 0, 195 | **Pattern survives, 173 and 195 do not** | 200, 200, 200, 0, 200 |

What this evidence is: outcomes in three simulated designs, one of which the rebuilder chose after reading the printed tables. It cannot say how the printed tables were made.
The rebuilt numbers differ from them in nearly every cell and are not a correction of the same experiment.
