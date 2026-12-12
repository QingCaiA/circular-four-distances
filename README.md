# Circular coloring of integer distance graphs with a four-point clique

**A Lean 4 answer to [D. D.-F. Liu, Problem 1, p. 861 (2008)](https://projecteuclid.org/journals/taiwanese-journal-of-mathematics/volume-12/issue-4/FROM-RAINBOW-TO-THE-LONELY-RUNNER--A-SURVEY-ON/10.11650/twjm/1500404981.pdf#page=11).** Research note, 12 December 2026. AI-assisted, kernel-checked, without external peer review. [中文说明](RESULTS.zh-CN.md) · [Proof](PROOF.md) · [Literature and priority](PRIORITY.md) · [Check log](verification/check.txt)

Join two integers when their absolute difference belongs to $\{x,y,y-x,y+x\}$, where $0<x<y$. A circular $(p,q)$-coloring assigns integers from $0$ through $p-1$ so that the absolute difference across every edge lies between $q$ and $p-q$, inclusively. We minimize $p/q$ for integers $q>0$. No periodicity assumption is made.

## Exact number

Divide both steps by their gcd and call the results $x,y$ again. For opposite parity the answer is **4**. For two odd steps set

$$
P=\begin{cases}
2y+x & x\equiv3\pmod4,\\
2y+x-2 & x\equiv1\pmod4,
\end{cases}
\qquad Q=(P-1)/4.
$$

Then the **circular chromatic number is $P/Q$**. [Four.exact_all](Four/Exact.lean) proves attainment and the universal lower bound on the original integer graph, including repeated distances. [Four.standard_iff](Four/Graph.lean) verifies the passage to the four corners of a translated square.

The gap left in [Liu and Zhu (2004), `5](https://www.calstatela.edu/sites/default/files/largecliquedensityjgt.pdf#page=17) concerns two odd steps. The mixed case is already in their Corollary 5.3, even though part of that case reappears in Problem 1. The lower-bound argument here uses the cyclic order in each four-clique, transport around two paths to the same endpoint, and bounded discrete differences.

## What the optimal colorings look like

Here $x,y$ themselves are coprime and odd, and the palette is $(P,Q)$. Identify colorings under a translation of the integer line and a rotation or reflection of the palette. For $Q>1$ the complete list is as follows.

| Condition | Classes | Least positive periods |
| --- | ---: | --- |
| $x\equiv3\pmod4$ | 1 | $P$ |
| $x\equiv1\pmod4$, $y>x+2$ | 1 | $xP$ |
| $x\equiv1\pmod4$, $y=x+2$ | 2 | $xP$ and $P$ |

Each coloring has exactly the multiples of its indicated period. The exceptional pair with $Q=1$ is $(1,3)$, where the least period is 5. We make no symmetry count for this pair. See [classification](Four/Classification.lean), [realize](Four/Exist.lean), [unique_mode and different_modes](Four/Unique.lean) and [five_periods](Four/Cycles.lean).

* **Larger palettes.** For every positive integer $m$, the $(mP,mQ)$-colorings are precisely $c(t)=m u(t)+b$ with $u$ a $(P,Q)$-coloring and one common $0\le b<m$. This includes $(1,3)$. See [dilation](Four/Dilation.lean).
* **Obstruction to a single multiplier.** When $x>1$, $x\equiv1\pmod4$ and $y>x+2$, no coloring at the optimal ratio has constant consecutive increment modulo its palette size, even on an unreduced palette. See [no_constant_step and no_affine](Four/Obstruction.lean).
* **Opposite parity.** For positive steps of different parity, write the even step as $2^k$ times an odd number. A four-coloring admitting a prescribed period $d$ exists exactly when $2^{k+1}$ divides $d$. This is an existence statement for each period. The [elementary proof](Four/Mixed.lean) is included for completeness. Older tiling theory already implies this condition.

## Verify

The only Lean dependency is the bundled standard library. Use the pinned Lean **4.19.0** and Python 3.9+ with its standard library. From this directory run

```sh
lake build
python3 verify.py
```

On Windows use `python verify.py` if that is the name of Python 3. With elan, `lean-toolchain` selects the release. Alternatively place the release's `bin` directory first on PATH. The Python driver also works without the preceding Lake build.

The driver hashes all verification inputs, checks the source list, compiles the proof modules in dependency order with warnings treated as errors into a new temporary directory, then runs [Audit.lean](Audit.lean) and [Replay.lean](Replay.lean). The latter loads the project declarations as data and resubmits them to the Lean kernel in a fresh environment containing only Init and Std. It rejects project axioms, unsafe or partial declarations, duplicates and unlisted external imports. Every declaration is audited transitively against `propext`, `Classical.choice` and `Quot.sound`. The use of `noncomputable def` keeps compiler helpers out of the replay inputs. The definitions and proof terms are checked by the kernel.

[Recorded run](verification/check.txt) — 29 project modules, 770 declarations replayed, 731 theorem constants including generated ones. This count includes internal lemmas. The main results are listed above and mapped to declarations in [PROOF.md](PROOF.md). The replay uses a fresh instance of the same Lean kernel.

This repository makes no claim of worldwide priority for the results, method or formalization. See the [claim-by-claim comparison](PRIORITY.md).
