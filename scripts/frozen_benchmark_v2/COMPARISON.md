# Printed versus rebuilt, cell by cell

Rebuilt values: `results.json`, internal SHA-256 `e1685641304ac68f99796394917b6eb89a4597559097586c9af8ec41b0af51d4`. Format: printed -> rebuilt. Wakes are out of 200 at the paper's threshold 0.05 unless stated.

## 1. Table tab:mf_frontier_bench (gradient learner, t4)

| Rule | Var_A | IQR_A | SD(dx)_A | med abs dVar | its 95% CI | med abs dIQR | wakes | fast drop % |
|---|---|---|---|---|---|---|---|---|
| none | 0.4970 -> 1.1210 | 0.7691 -> 1.1890 | 1.0441 -> 1.5798 | 0.0000 -> 0.0000 | [0.0000,0.0000] -> [0.0000,0.0000] | 0.0000 -> 0.0000 | 0 -> 0 | 0.0 -> 0.0 |
| smooth_1.50 | 0.8373 -> 1.0470 | 1.2000 -> 1.1098 | 0.7074 -> 1.4229 | 0.0776 -> 0.0001 | [0.0732,0.0802] -> [0.0001,0.0001] | 0.0898 -> 0.0004 | 200 -> 1 | 40.1 -> 58.9 |
| smooth_8.00 | 1.1519 -> 1.0541 | 1.3970 -> 1.1111 | 0.6830 -> 1.3241 | 0.0712 -> 0.0001 | [0.0671,0.0752] -> [0.0001,0.0001] | 0.0622 -> 0.0011 | 200 -> 0 | 80.8 -> 87.4 |
| gross_0.10 | 0.5053 -> 1.1140 | 0.7954 -> 1.1794 | 0.9785 -> 1.5702 | 0.0000 -> 0.0000 | [0.0000,0.0000] -> [0.0000,0.0000] | 0.0000 -> 0.0000 | 0 -> 0 | 16.0 -> 4.4 |
| gross_0.25 | 0.5346 -> 1.1036 | 0.8537 -> 1.1682 | 0.9072 -> 1.5569 | 0.0000 -> 0.0000 | [0.0000,0.0000] -> [0.0000,0.0000] | 0.0000 -> 0.0000 | 0 -> 0 | 33.6 -> 10.7 |
| gross_0.50 | 0.6072 -> 1.0900 | 0.9588 -> 1.1559 | 0.8314 -> 1.5361 | 0.0000 -> 0.0000 | [0.0000,0.0000] -> [0.0000,0.0000] | 0.0000 -> 0.0000 | 0 -> 0 | 53.9 -> 20.0 |
| gross_0.75 | 0.6800 -> 1.0820 | 1.0441 -> 1.1446 | 0.7824 -> 1.5163 | 0.0000 -> 0.0000 | [0.0000,0.0000] -> [0.0000,0.0000] | 0.0000 -> 0.0000 | 0 -> 0 | 68.4 -> 28.2 |
| smooth_2.75 | 1.0529 -> 1.0391 | 1.3653 -> 1.1018 | 0.6899 -> 1.3818 | 0.0973 -> 0.0002 | [0.0940,0.1011] -> [0.0002,0.0002] | 0.0939 -> 0.0007 | 200 -> 7 | 55.1 -> 71.8 |
| net_0.50 | 0.8373 -> 1.0470 | 1.2000 -> 1.1098 | 0.7074 -> 1.4229 | 0.1795 -> 0.0001 | [0.1727,0.1831] -> [0.0001,0.0002] | 0.2084 -> 0.0004 | 200 -> 4 | 40.1 -> 58.9 |
| otr_1.50 | 0.7629 -> 1.0538 | 1.1339 -> 1.1170 | 0.7171 -> 1.4370 | 0.1392 -> 0.0001 | [0.1347,0.1423] -> [0.0001,0.0001] | 0.1657 -> 0.0003 | 200 -> 2 | 35.9 -> 52.9 |
| maker_taker | 0.5380 -> 1.1153 | 0.8325 -> 1.1818 | 1.0042 -> 1.5726 | 0.0000 -> 0.0000 | [0.0000,0.0000] -> [0.0000,0.0000] | 0.0000 -> 0.0000 | 0 -> 0 | 16.9 -> 3.3 |
| batch_5 | 0.5343 -> 1.4457 | 0.7675 -> 1.3481 | 1.2022 -> 1.4794 | 0.0000 -> 0.0000 | [0.0000,0.0000] -> [0.0000,0.0000] | 0.0000 -> 0.0000 | 0 -> 0 | 2.5 -> -52.1 |

Additional columns not in the paper:

| Rule | wakes at 0.01 / 0.05 / 0.10 | median w2 | max w2 before t=1450 | slow sleeve's median profit per unit without it | seeds with that profit > 0 |
|---|---|---|---|---|---|
| none | 2 / 0 / 0 | 0.000 | 0.057 | -0.082 | 1/200 |
| smooth_1.50 | 197 / 1 / 0 | 0.024 | 0.057 | +0.044 | 199/200 |
| smooth_8.00 | 200 / 0 / 0 | 0.035 | 0.057 | +0.101 | 200/200 |
| gross_0.10 | 0 / 0 / 0 | 0.000 | 0.057 | -0.074 | 1/200 |
| gross_0.25 | 0 / 0 / 0 | 0.000 | 0.057 | -0.064 | 1/200 |
| gross_0.50 | 0 / 0 / 0 | 0.000 | 0.057 | -0.046 | 4/200 |
| gross_0.75 | 0 / 0 / 0 | 0.000 | 0.057 | -0.029 | 9/200 |
| smooth_2.75 | 200 / 7 / 0 | 0.037 | 0.057 | +0.070 | 200/200 |
| net_0.50 | 195 / 4 / 0 | 0.025 | 0.057 | +0.044 | 199/200 |
| otr_1.50 | 185 / 2 / 0 | 0.022 | 0.057 | +0.036 | 195/200 |
| maker_taker | 0 / 0 / 0 | 0.000 | 0.057 | -0.076 | 1/200 |
| batch_5 | 0 / 0 / 0 | 0.000 | 0.057 | n/a (orders clear every 5 periods) | n/a |

Printed maximum pre-intervention exposure 0.0000 in every regime -> rebuilt 0.057 for the gradient learner (0 by construction for the other two).

## 2. Table tab:learner_boundary (t4)

| Rule | learner | wakes [95% CI] | med abs dVar | med abs dIQR | Fisher p |
|---|---|---|---|---|---|
| none | gradient | 0 -> 0 [0.0,1.8]% | 0.0000 -> 0.0000 | 0.0000 -> 0.0000 |  |
| none | mwu | 0 -> 2 [0.1,3.6]% | 0.0001 -> 0.0000 | 0.0009 -> 0.0001 |  |
| none | eps | 15 -> 66 [26.5,40.0]% | 0.0002 -> 0.0002 | 0.0014 -> 0.0006 | --- -> --- |
| smooth_1.50 | gradient | 200 -> 1 [0.0,2.8]% | 0.0776 -> 0.0001 | 0.0898 -> 0.0004 |  |
| smooth_1.50 | mwu | 200 -> 198 [96.4,99.9]% | 0.0739 -> 0.0006 | 0.0868 -> 0.0014 |  |
| smooth_1.50 | eps | 200 -> 85 [35.6,49.7]% | 0.0926 -> 0.0003 | 0.1074 -> 0.0010 | <1e-4 -> 0.0632 |
| net_0.50 | gradient | 200 -> 4 [0.5,5.0]% | 0.1795 -> 0.0001 | 0.2084 -> 0.0004 |  |
| net_0.50 | mwu | 200 -> 200 [98.2,100.0]% | 0.1867 -> 0.0010 | 0.2153 -> 0.0019 |  |
| net_0.50 | eps | 200 -> 115 [50.3,64.4]% | 0.1735 -> 0.0005 | 0.2005 -> 0.0012 | <1e-4 -> <1e-4 |
| gross_0.25 | gradient | 0 -> 0 [0.0,1.8]% | 0.0000 -> 0.0000 | 0.0000 -> 0.0000 |  |
| gross_0.25 | mwu | 0 -> 0 [0.0,1.8]% | 0.0004 -> 0.0000 | 0.0034 -> 0.0000 |  |
| gross_0.25 | eps | 14 -> 1 [0.0,2.8]% | 0.0005 -> 0.0002 | 0.0025 -> 0.0006 | 1.000 -> <1e-4 |
| gross_0.50 | gradient | 0 -> 0 [0.0,1.8]% | 0.0000 -> 0.0000 | 0.0000 -> 0.0000 |  |
| gross_0.50 | mwu | 0 -> 0 [0.0,1.8]% | 0.0006 -> 0.0000 | 0.0033 -> 0.0000 |  |
| gross_0.50 | eps | 2 -> 0 [0.0,1.8]% | 0.0016 -> 0.0002 | 0.0037 -> 0.0006 | 0.0019 -> <1e-4 |
| gross_0.75 | gradient | 0 -> 0 [0.0,1.8]% | 0.0000 -> 0.0000 | 0.0000 -> 0.0000 |  |
| gross_0.75 | mwu | 0 -> 0 [0.0,1.8]% | 0.0011 -> 0.0000 | 0.0036 -> 0.0000 |  |
| gross_0.75 | eps | 0 -> 0 [0.0,1.8]% | 0.0033 -> 0.0002 | 0.0055 -> 0.0007 | <1e-4 -> <1e-4 |

Rules the text also claims for all learners (200/200 each, lesson 1), and threshold sensitivity (rebuilt, wakes at 0.01/0.05/0.10):

| Rule | gradient | mwu | eps |
|---|---|---|---|
| none | 2/0/0 | 75/2/1 | 200/66/18 |
| smooth_1.50 | 197/1/0 | 200/198/141 | 200/85/32 |
| smooth_8.00 | 200/0/0 | 184/5/0 | 200/0/0 |
| gross_0.10 | 0/0/0 | 0/0/0 | 200/18/0 |
| gross_0.25 | 0/0/0 | 0/0/0 | 200/1/0 |
| gross_0.50 | 0/0/0 | 0/0/0 | 200/0/0 |
| gross_0.75 | 0/0/0 | 0/0/0 | 200/0/0 |
| smooth_2.75 | 200/7/0 | 200/200/67 | 200/33/9 |
| net_0.50 | 195/4/0 | 200/200/194 | 200/115/78 |
| otr_1.50 | 185/2/0 | 200/200/200 | 200/190/182 |
| maker_taker | 0/0/0 | 0/0/0 | 200/23/0 |
| batch_5 | 0/0/0 | 0/0/0 | 200/0/0 |

## 3. p_atom sweep (netted 0.50, gradient)

| p | spread wakes | spread deadband share | spread median w2 | conditioning wakes | conditioning share | rebuilt wakes at 0.01, spread / conditioning | t5 rebuilt: share, spread / cond. wakes |
|---|---|---|---|---|---|---|---|
| 0.00 | 200 -> 4 | 0.000 -> 0.000 | 0.898 -> 0.025 | 200 -> 4 | 0.000 -> 0.000 | 195 / 195 | 0.000, 0 / 0 |
| 0.25 | 200 -> 0 | 0.249 -> 0.249 | 0.770 -> 0.000 | 200 -> 3 | 0.000 -> 0.000 | 1 / 175 | 0.249, 0 / 1 |
| 0.50 | 200 -> 0 | 0.500 -> 0.500 | 0.507 -> 0.000 | 200 -> 2 | 0.000 -> 0.000 | 0 / 148 | 0.500, 0 / 1 |
| 0.75 | 176 -> 0 | 0.750 -> 0.750 | 0.142 -> 0.000 | 200 -> 1 | 0.000 -> 0.000 | 0 / 101 | 0.751, 0 / 0 |
| 1.00 | 0 -> 0 | 1.000 -> 1.000 | 0.000 -> 0.000 | 0 -> 0 | 0.000 -> 0.000 | 0 / 0 | 1.000, 0 / 0 |

Printed t5 shares: 0.000, 0.251, 0.501, 0.750, 1.000; printed t5 conditioning wakes 200/200 for p <= 0.75.

## 4. Copycat-N

Primary: copycats learn from the expected return (the theorem's assumption). Alternative: from the realised return.

| Cell | theory Var | median Var: printed -> rebuilt | breaches: printed -> rebuilt | realised-return variant: median Var, breaches |
|---|---|---|---|---|
| smooth_1.5_N1 | 1.0625 | 1.0620 -> 1.0617 | 0 -> 0 | 1.0932, 0 |
| smooth_1.5_N2 | 1.1600 | 1.1578 -> 1.1580 | 0 -> 0 | 1.2361, 0 |
| smooth_1.5_N5 | 1.3906 | 1.3869 -> 1.3845 | 4 -> 5 | 1.5879, 183 |
| smooth_1.5_N10 | 1.5917 | 1.5844 -> 1.5878 | 181 -> 182 | 1.8949, 200 |
| smooth_1.5_N20 | 1.7561 | 1.7475 -> 1.7480 | 200 -> 200 | 2.1382, 200 |
| smooth_1.5_N50 | 1.8900 | 1.8813 -> 1.8797 | 200 -> 200 | 2.3422, 200 |
| smooth_10.0_N1 | 1.0023 | 1.0022 -> 1.0001 | 0 -> 0 | 1.0016, 0 |
| smooth_10.0_N2 | 1.0083 | 1.0072 -> 1.0054 | 0 -> 0 | 1.0105, 0 |
| smooth_10.0_N5 | 1.0400 | 1.0367 -> 1.0398 | 0 -> 0 | 1.0590, 0 |
| smooth_10.0_N10 | 1.1111 | 1.1086 -> 1.1096 | 0 -> 0 | 1.1655, 0 |
| smooth_10.0_N20 | 1.2500 | 1.2469 -> 1.2466 | 0 -> 0 | 1.3729, 2 |
| smooth_10.0_N50 | 1.5102 | 1.5043 -> 1.5051 | 106 -> 103 | 1.7687, 200 |
| kink_1.0_N1 | 1.0000 | 0.9999 -> 0.9984 | 0 -> 0 | 1.0803, 0 |
| kink_1.0_N2 | 1.0000 | 0.9999 -> 0.9984 | 0 -> 0 | 1.1657, 0 |
| kink_1.0_N5 | 1.0000 | 0.9999 -> 0.9984 | 0 -> 0 | 1.4625, 58 |
| kink_1.0_N10 | 1.0000 | 0.9999 -> 0.9984 | 0 -> 0 | 2.1934, 200 |
| kink_1.0_N20 | 1.0000 | 0.9999 -> 0.9984 | 0 -> 0 | 5.0081, 200 |
| kink_1.0_N50 | 1.0000 | 0.9999 -> 0.9984 | 0 -> 0 | 24.8955, 200 |

Second parameter set (flow cap 0.2):

| Cell | theory flow | breaches: printed -> rebuilt | realised-return variant |
|---|---|---|---|
| smooth_1.5_N9 | 0.2400 | 200 -> 200 | 200 |
| smooth_2.0_N9 | 0.2118 | 173 -> 200 | 200 |
| smooth_2.0_N15 | 0.2609 | 200 -> 200 | 200 |
| smooth_10.0_N25 | 0.1538 | 0 -> 0 | 200 |
| smooth_10.0_N50 | 0.2222 | 195 -> 200 | 200 |

## 5. Table tab:t5_endogenous_bench (t5, fast desk responds)

| Rule | median alpha* | fast drop % | med abs dVar | gradient | mwu | eps | slow sleeve's median profit per unit |
|---|---|---|---|---|---|---|---|
| none | 1.000 -> 1.000 | 0.0 -> 0.0 | 0.0000 -> 0.0000 | 0 -> 0 | 0 -> 0 | 0 -> 82 | -0.068 |
| smooth_1.50 | 0.320 -> 0.020 | 68.0 -> 97.2 | 0.0087 -> 0.0023 | 200 -> 200 | 200 -> 200 | 200 -> 155 | +0.124 |
| smooth_2.75 | 0.205 -> 0.010 | 79.5 -> 98.6 | 0.0074 -> 0.0024 | 200 -> 200 | 200 -> 200 | 200 -> 52 | +0.126 |
| smooth_8.00 | 0.080 -> 0.000 | 92.0 -> 100.0 | 0.0040 -> 0.0014 | 200 -> 0 | 19 -> 0 | 140 -> 0 | +0.128 |
| net_0.50 | 0.595 -> 0.040 | 40.7 -> 94.3 | 0.0046 -> 0.0013 | 200 -> 200 | 200 -> 200 | 196 -> 184 | +0.118 |
| gross_0.25 | 0.735 -> 0.000 | 26.3 -> 95.2 | 0.0001 -> 0.0000 | 0 -> 0 | 0 -> 0 | 0 -> 16 | +0.122 |
| gross_0.50 | 0.475 -> 0.000 | 52.6 -> 100.0 | 0.0004 -> 0.0000 | 0 -> 0 | 0 -> 0 | 0 -> 0 | +0.128 |
| gross_0.75 | 0.210 -> 0.000 | 78.9 -> 100.0 | 0.0006 -> 0.0000 | 0 -> 0 | 0 -> 0 | 0 -> 0 | +0.128 |

t4 companion check, 50 seeds (printed: smooth 1.50 and netted 50/50, gross 0.50 and 0.75 0/50), rebuilt gradient wakes: smooth_1.50 50/50, net_0.50 50/50, gross_0.50 0/50, gross_0.75 0/50.

## 6. Second economy (20 Dec code unchanged, this paper's fee levels, 200 seeds)

| Rule | median Var_A | gradient wakes | mwu wakes | eps wakes | max gradient w2 before t=1450 |
|---|---|---|---|---|---|
| gross_0.10 | 1.902 | 2 | 0 | 48 | 0.336 |
| gross_0.25 | 0.737 | 33 | 0 | 53 | 0.336 |
| gross_0.50 | 0.754 | 0 | 0 | 48 | 0.336 |
| gross_0.75 | 0.763 | 0 | 0 | 48 | 0.336 |
| net_0.50 | 0.665 | 200 | 0 | 72 | 0.336 |
| none | 2.932 | 3 | 0 | 48 | 0.336 |
| smooth_1.50 | 0.693 | 200 | 200 | 86 | 0.336 |
| smooth_2.75 | 0.720 | 200 | 196 | 69 | 0.336 |
| smooth_8.00 | 0.749 | 200 | 0 | 48 | 0.336 |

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
