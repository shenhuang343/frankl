# Replay of the small-ground inputs

**AI research draft without independent human peer review.** [中文推导](range-zh.md) · [Verification](verification.md) · [Thirteen-point diagnostics](margins.txt)

The [size calculation](range.cjs) originally used two external ground-size inputs. The first is the theorem through fourteen points. The second is the exclusion on fifteen points **given** the size lower bound of 601. The numerical lower bound itself can be proved separately here before the second input is used.

The [alternative proof through thirteen points](small.md) and the [extension through fourteen](fourteen.md) now supply the first input without the earlier case trees or the twelve-point theorem. The diagnostics below describe the historical route. They remain useful for checking the archived package.

The [fifteen-column calculation through 651](fifteen.md) also obtains the 653-member lower bound without the second input. The larger conditional bounds still rely on it.

## Through fourteen points

We used the [archived ground-size package](https://github.com/long-mathematics/frankl-union-closed-sets/tree/18258f3fbf294ec1a6cb84071dc7559620c16998/entropy/finite/universal-frontier/universal151/certificates) from Long's repository. The SHA-256 of `frankl14-certificate-replay.tar.gz` is `180ea0e168bc15bfe73564826ae21d3e033d2a993517dfab88678b2c40831ef7`. The two ZIP files in that package are pinned to [Asaka-Astronage's revision](https://github.com/Asaka-Astronage/frankl-union-closed/tree/f6c5304624a72fa9197aeb635c99405a8d496ed9).

To reproduce with Python 3.11 or newer, NumPy, and a C++20 compiler, start at the root of a checkout of this repository. Set `package` to the downloaded tar file. The following commands run third-party programs from the checked archive.

~~~sh
set -eu
printf '%s  %s\n' 180ea0e168bc15bfe73564826ae21d3e033d2a993517dfab88678b2c40831ef7 "$package" | sha256sum -c -
tmp=$(mktemp -d)
tar -xzf "$package" -C "$tmp"
(cd "$tmp/ground14" && python3 -IB verify.py --archives ./archives --jobs 1)
python3 -IB rows/margins.py "$tmp/ground14/archives/frankl-13-publication.zip" > "$tmp/margins"
diff -u rows/margins.txt "$tmp/margins"
~~~

We ran the nine tasks of `ground14/verify.py` in batches, saving each completed task across restarts. The original proof with prior inputs and the thirteen-point referee passed. So did the alternate fourteen-point audit, the rank and moment replay, the small-family frequency bounds, the reconstruction of the four-point avoidance rows, the shorter avoidance certificate, the triple and graph coverage test and the independent moment calculation. The last test compared 2,221 distinct signed inputs. We used the archived lattice census and catalogues. The historical full lattice enumerations were not regenerated.

### Comparing stored margins to computed margins

Two discrepancies already discussed in Long's `ground14/audit/audit/prior.md` are reproducible. Both refer to files inside the thirteen-point archive. [Our diagnostic](margins.py) runs the pinned referee. It observes each return from the tree calculation, reads the lower and right sides, and checks the sign of their actual difference. The diagnostic makes no changes to the stored leaf values. The resulting [table](margins.txt) uses one-based leaf order in that traversal.

* In `unique10_clean.json.gz`, 72 of 105 stored margins match. All 33 others are positive after recomputation and exceed the stored number by 1 to 97. The overall minimum is 14,802 at leaf 5, where the stored number is 14,800. The proof needs strict positivity.
* The English overview of the thirteen-point archive omits a dependency used in `basicmax6.json.gz`. The row `[98039, "fc", 504, 4, 6]` uses a cap for four-sets on six points. Removing that row in memory, with all remaining multipliers unchanged, lowers the recomputed margin from 1,970,029 to 1,087,683. This terminal still closes.

This diagnostic tests sensitivity and the meaning of the output of the supplied referee. A shared error in its interpretation of a mathematical constraint would not be detected by observing its intermediate values. The published twelve-point theorem, cited local Frankl-completeness results, archived enumerations and written reductions remain mathematical inputs to this route.

## Fifteen points conditional on 601

We also ran the inputs of the pinned [fifteen-point driver](https://github.com/long-mathematics/frankl-union-closed-sets/tree/7ceeb46451867e7c180c6c7b59b35041cdd374cb/research/fifteen). To reproduce with the upstream checkout at that revision, run in its `research/fifteen` directory

~~~bash
set -eo pipefail
sha256sum -c SHA256SUMS
python3 -IB verify.py | diff -u replay.txt -
~~~

The [dependency note](https://github.com/long-mathematics/frankl-union-closed-sets/blob/7ceeb46451867e7c180c6c7b59b35041cdd374cb/research/fifteen/reductions/README.md) specifies that the 601-member input supplies the smaller numerical lower bounds. The projection argument on grounds of size at most fifteen is valid within that class. We use the [direct directional proof](directions-zh.md).

We checked the triple classification, four companion packages, eleven structural steps and the examples. We regenerated the 88,699 profiles and the 11,981 six-point profiles. The interval programs were run in separate processes with the generated inputs, and their outputs checked against the corresponding pinned transcripts. In the table, each step takes out only the still possible odd sizes for which the certified strict upper bound applies.

| Check | Newly excluded | Odd sizes left |
|:---|---:|---:|
| Initial range 601 through 1415 | 0 | 408 |
| Upper range | 243 | 165 |
| Paired inputs | 45 | 120 |
| Sections | 29 | 91 |
| Membership states | 26 | 65 |
| Common directions | 24 | 41 |
| Joint counts | 24 | 17 |
| Degrees and paired edges | 17 | 0 |

The last 17 sizes were exactly 601, 603, …, 633. The second, strengthened final certificate also excluded all 17. The upper bounds in these last certificates are conditional on the tested interval. In particular they cannot serve as absolute upper bounds on smaller sizes.

The fifteen-point calculation still uses the fourteen-point base and the structural and local completeness inputs identified upstream. Reproducing the programs does not independently justify every mathematical inequality that the programs test. The full family-to-constraint translation remains outside the formalization.

## Independent run of the earlier numerical chain

The separate [range proof](range.md) obtains 601 before invoking the fifteen-point calculation. As a cross-check we also executed the programs on the original numerical route, with all eleven manifests matched against Long's [commit 5bacb24](https://github.com/long-mathematics/frankl-union-closed-sets/tree/5bacb24ef68849495be2122952ee679bb4f17bf5/research). This compares two calculations that share several mathematical inputs.

We verified the manifests, ran the computations in batches and matched the assembled output of each stage with its pinned transcript, including the 86 parent comparisons. The 521 calculation passed on 1,090 nonempty boxes, 63 of them tested over six size intervals. Its separate audit includes 1,500 diagnostic examples. The 551 calculation passed on 1,153 boxes. The four frontier computations and the seven refinements below also matched. In the final 601 check, 143 of 1,797 boxes used the last alternative covering fifteen columns and odd sizes from 591 to 599. We also reproduced the interior counting certificate used for that alternative.

The following commands run the upstream programs. In a checkout of the stated revision, start in its `research` directory and keep assertions enabled. Each of the worker settings may be increased.

~~~bash
set -eo pipefail
for dir in finite521 finite551 finite551/{frontier,six,seventeen,sixteen,sixedges,boundary,dense,multiple} finite601
do
    (cd "$dir" && sha256sum --quiet -c SHA256SUMS)
done
(
    cd finite521
    python3 -IB tables.py 1 | diff -u tables.txt -
    python3 -IB replay.py 1 | diff -u replay.txt -
    python3 -IB audit.py | diff -u audit.txt -
)
(cd finite551 && python3 -IB verify.py ../finite521 1 | diff -u run.txt -)
(
    cd finite551/frontier
    for n in 15 16 17 18
    do
        python3 -IB frontier.py .. 1 "$n"
    done | diff -u replay.txt -
)
for dir in six seventeen sixteen
do
    (cd "finite551/$dir" && python3 -IB "$dir.py" ../frontier 1 | diff -u replay.txt -)
done
for dir in sixedges boundary dense multiple
do
    (cd "finite551/$dir" && python3 -IB run.py ../frontier 1 | diff -u replay.txt -)
done
(
    cd finite601
    python3 -IB interior.py | diff -u interior.txt -
    python3 -IB run.py ../finite551/frontier 1 | diff -u replay.txt -
)
~~~

Matching the transcripts establishes reproducibility on the tested files. The proofs that these constraints apply to every family, the local inputs and the original code still require independent mathematical scrutiny. The [separate comparison checker](triples.cjs) tests the inequalities used in our own size calculations.
