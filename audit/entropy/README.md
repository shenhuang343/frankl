# Independent checks of the entropy inputs

[Detailed mathematical audit in Chinese](../entropy-zh.md) · [Our finite-size note](../../finite/README.md) · [Lean scope](../../formal/README.md)

We reviewed the derivation of the entropy estimates in [Dumitru v2](https://hexagonmath.org/pdf/2612.04815v2), including the reductions in [Shao–Zhou v1](https://aixiv.online/pdf/2612.04396v1). The two bounds in Proposition 2.2 and Proposition 2.3 must use the same experiment. The reports in the proof of the second bound are auxiliary. They do not become part of the resampling record.

The programs in this folder implement checks directly from the certificate data. They do not import or run any code from the two external projects. The universal ten-atom comparisons have two separate upstream implementations. For those we reconstruct the exact input to the second implementation and compare its digest. The other calculations here include the price planes, rectangle inequalities, report estimates, entropy kernels and moment inequalities.

## Reproduce

Use a Linux machine with Python 3.10 or newer. The programs use the standard library, four workers at most, and a `fork` multiprocessing context. From the root of this repository, obtain the fixed data files.

```sh
work=$(mktemp -d)
git clone https://github.com/bogdan27182/ucs-1.git "$work/ucs-1"
git -C "$work/ucs-1" checkout --detach 5c189b753b2d6ad8acfb61b228d5b57f6a676aa3
curl -fsSL https://raw.githubusercontent.com/Puniru01/frankl-4042/89ce975f63f5c2d6680535bca9ca1281b4c7088a/certificate.zip -o "$work/sz.zip"
src="$work/ucs-1/code/data"
```

The following commands run offline once these files are present.

```sh
python3 -ESB audit/entropy/core.py "$src" "$work/sz.zip"
python3 -ESB audit/entropy/off.py
python3 -ESB audit/entropy/report.py "$src"
python3 -ESB audit/entropy/gibbs.py
python3 -ESB audit/entropy/moments.py "$src"
python3 -ESB audit/entropy/challenge.py "$src"
```

[Catalog](catalog.py) checks the ZIP and a sorted manifest of 407 files. Each manifest line consists of a lowercase SHA-256 digest, two spaces, the path relative to `code/data` with slash separators, and a newline.

| Object | SHA-256 |
|---|---|
| [Dumitru v2 PDF](https://hexagonmath.org/pdf/2612.04815v2) | `90a0809a31a4c4ecdb7e53fd2c61920bc1b129669132af7946515c5f311017c9` |
| [Shao–Zhou v1 PDF](https://aixiv.online/pdf/2612.04396v1) | `64607a3e6bc15a797b597999da2223cf82c19b35702b390669e202a8c8dc2553` |
| [Shao–Zhou certificate ZIP](https://github.com/Puniru01/frankl-4042/blob/89ce975f63f5c2d6680535bca9ca1281b4c7088a/certificate.zip) | `d63b7a6ecab39c20d0a2e7b691bac3b1b0ffc04c6edf47bb51590fe44dc2116c` |
| [Dumitru data](https://github.com/bogdan27182/ucs-1/tree/5c189b753b2d6ad8acfb61b228d5b57f6a676aa3/code/data) manifest | `55b1591e269064c0e63cb673a94f0169607c2a97a4d171d7197d65ea3c7431f9` |
| Reconstructed shifted template input | `2432e3ddc10ef112d659fc137d542c382a36bd48bf531df576ea5e4f66288e6e` |

## What each calculation establishes

| Program | Scope | Recorded result |
|---|---|---|
| [core.py](core.py) | Reconstructs every used interval, mark range and linear price. Checks all points and all two-point laws crossing the cut. Uses the exact corner coefficient including the upper-entropy multiplier. Tests clock offsets after mixing. | [290 strips, 3,349 bands, 20,937,012 corners](core.txt) plus 106,704 auxiliary corners |
| [off.py](off.py) | Both four-variable upper estimates with a fresh closed subdivision. The smaller intercept 0.305 is explicit. | [1,810, 3,496 and 2,965 boxes](off.txt) |
| [report.py](report.py) | Uses a different split at 0.019 and 0.028, a continuous tangent search and rational endpoint tests. Checks both the compensation and the cost. | [2,484 boxes, 60,621 scalar intervals](report.txt) |
| [gibbs.py](gibbs.py) | Product constants, Bernstein positivity, angle bounds by exact derivative bracketing and lower logarithmic bounds for divergence. Includes the four-corner Gibbs test. | [246 angle intervals, 441 cells](gibbs.txt) |
| [moments.py](moments.py) | Constructs the two interpolants by integrating their slopes. Checks both one-sided limits at the kernel jump, the mean reduction and the uncovered ends. | [9 sectors, 985 bands, 153,019 pieces](moments.txt) |
| [challenge.py](challenge.py) | Exercises six malformed inputs, including an interval gap of width $10^{-30}$ and a negative endpoint. Includes a regression for the fixed anchor and diagnostic Decimal comparisons. | [All six rejected](challenge.txt) |

The minimum adjusted core rate rounds down to 344.357880 parts per million. The target is 344. In the report computation the unused unmarked probability is only about $3.66\times10^{-11}$. The minimum moment band-end slack is about $1.25\times10^{-16}$. These decimals summarize rational inequalities.

[Rational arithmetic](rigor.py) brackets logarithms by scaling to $[1,2]$ and using odd powers through 95 in the atanh series. Positive powers and sums round outwards. The log tail is below $10^{-42}$. Square roots use integer square roots. Floating values propose weights, slopes or evaluation points in a few searches. Their acceptance uses rational bounds. The diagnostic checks in `challenge.py` are supplemental.

## Remaining dependencies

* For the ten-atom tests, the [C++ run](../../finite/dumitru-replay.txt) checks 143,163,573 grouped pairs. The [MPFR C run](../../finite/dumitru-independent.txt) checks 420,490,010 pairs on the 303 inherited strips separately. Both also cover 32 additional libraries in the first log. [Section 3.3](../entropy-zh.md) derives the one-dimensional reduction and the optional divergence correction used in C. To repeat both runs, see the [pinned upstream instructions](https://github.com/bogdan27182/ucs-1/tree/5c189b753b2d6ad8acfb61b228d5b57f6a676aa3/code). The commands from that checkout are `python3 -ES code/verify.py --source "$work/sz.zip"` and the same command with `--independent`.
* The numerical checks establish finite inequalities used in written analytic arguments. [Dumitru’s Lean replay](../dumitru-lean.txt) assumes `EntropyInputs`. Our separate Lean project proves selected information-theoretic, combinatorial and algebraic steps. The entire analytic chain has not been formalized.
* This is an internal recheck with independently written code on common data. It provides no external peer review or historical priority determination.
