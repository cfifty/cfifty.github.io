# The Tammes problem for 9 points on S³

A computer-assisted proof, formalized in Lean 4.

Let `c ≈ 0.16201519961` be the root of `16c³ − 16c² − 4c + 1` in `(0, 1/4)`, so `arccos c ≈ 80.676°`.

| Statement | Lean (`lean/TammesLean/Main.lean`) |
| --- | --- |
| Any 9 unit vectors in ℝ⁴ contain two with inner product `≥ c`. | `tammes_bound` |
| A pole, a regular tetrahedron at height `c` and the opposite tetrahedron at height `−√(3c+1)/2` have all inner products `≤ c`. | `tammes_attained` |
| Any 9 unit vectors with all inner products `≤ c` have, after relabelling, the Gram matrix of that configuration. | `tammes_unique` |

## Proof

Take 9 unit vectors with pairwise inner products `≤ c`, and let `θ = arccos c`.

1. **Pole** (`exists_pole`). Call `y` a partner of `x` if `⟨x, y⟩ < −cos(θ/2)`. Two partners of one
   point would be closer than `θ`, so partners pair up. 9 is odd, so some point has no partner.
   Make it the pole: the other 8 points have height in `[−cos(θ/2), c]`.
2. **Low zone** (`no_five_obtuse`). Points lower than `−√c` have pairwise obtuse horizontal parts,
   and ℝ³ has no five pairwise obtuse vectors. So at most four points are that low.
3. **Gauge** (`reduction`). Sort the 8 points by height and pick a frame with the pole as fourth axis
   and `y₀ = (0, 0, +, h)`, `y₁ = (+, 0, z, h)`, `(y₂)_y ≥ 0`.
4. **Search** (`search_ok`). The configuration is now a point of a box in ℝ³². Branch and bound in
   exact integer interval arithmetic (grid `2⁻¹⁴`) discards a box when it misses the unit sphere,
   forces some inner product above `c`, or cannot have sorted heights. After 601,520,932 boxes,
   everything left is within `82 · 2⁻¹⁴ ≈ 0.005` of the optimum, with its lower four points in one of
   the 24 possible orders.
5. **Rigidity** (`local_unique`). For two configurations `P`, `Y` in such a ball, `v = Y − P` solves a
   linear system whose coefficients are the midpoints `(P + Y)/2`: 11 equations (norms, gauge) and
   22 inequalities (the contacts of the optimum). A positive stress on the contacts and an
   approximate left inverse (`LocalData.lean`) force `v = 0` for every coefficient matrix that can
   occur (`farkas_interval`).
6. **Assembly** (`tammes_unique`). Steps 1–4 apply to the given configuration and to the optimum.
   Both land in the same ball, and step 5 identifies them.

## What is checked

- The search itself is one `native_decide` (`search_ok` in `Run.lean`). This trusts the Lean compiler
  to run the checker in `TammesSearch.lean`, which is plain Lean without Mathlib.
- Everything else is checked by the Lean kernel, including the soundness of the checker
  (`searchAll_sound`) and the rational arithmetic of step 5. There is no `sorry`.
- `tammes_bb.cpp` is the same search in C++. It splits into the same 34,581 subproblems as the Lean
  checker and also closes all of them.
- Not formalized: that equal Gram matrices make two configurations congruent.

## Files

```
tammes_bb.cpp                     the search in C++
gen_local_cert.py                 generates LocalData.lean (needs numpy, scipy)
lean/TammesSearch.lean            the checker
lean/TammesLean/Run.lean          runs the checker
lean/TammesLean/SearchSound.lean  soundness of the checker
lean/TammesLean/Basic.lean        c, pole, no five obtuse vectors
lean/TammesLean/Reduction.lean    gauge and root box
lean/TammesLean/Local.lean        rigidity
lean/TammesLean/Config.lean       the optimal configuration
lean/TammesLean/Main.lean         the theorems
```

## Running it

```sh
c++ -O2 -std=c++20 -pthread -o tammes_bb tammes_bb.cpp
./tammes_bb             # frontier 34581, boxes 601520932, open 0   (40 s on 18 cores)

cd lean
lake exe cache get      # prebuilt Mathlib
lake build              # about 8 minutes on 18 cores, nearly all of it the search
```
