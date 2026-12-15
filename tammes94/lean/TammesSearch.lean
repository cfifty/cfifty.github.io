/-! The branch-and-bound checker: plain executable Lean, proved sound in `TammesLean/SearchSound.lean`. -/

namespace Tammes.Search

/-- Intervals for 8 points × 4 coordinates `(x, y, z, h)` in units of `2⁻¹⁴`:
`lo` at index `8i + 2k`, `hi` at `8i + 2k + 1`. -/
abbrev Box := Array Int

def U2 : Int := 268435456
/-- `⌈c · 2²⁸⌉` -/
def CC : Int := 43490624
def RHO : Int := 82
def RATIO : Int := 3

@[inline] def lo (b : Box) (i k : Nat) : Int := b.getD (8 * i + 2 * k) 0
@[inline] def hi (b : Box) (i k : Nat) : Int := b.getD (8 * i + 2 * k + 1) 0
@[inline] def setLo (b : Box) (i k : Nat) (v : Int) : Box := b.setIfInBounds (8 * i + 2 * k) v
@[inline] def setHi (b : Box) (i k : Nat) (v : Int) : Box := b.setIfInBounds (8 * i + 2 * k + 1) v

/-- An excluded box gets the empty interval `[1, 0]` in its first coordinate. -/
@[inline] def kill (b : Box) : Box := (b.setIfInBounds 0 1).setIfInBounds 1 0
@[inline] def dead (b : Box) : Bool := b.getD 1 0 < b.getD 0 0

@[inline] def mulmin (a b c d : Int) : Int := min (min (a * c) (a * d)) (min (b * c) (b * d))
@[inline] def minsq (a b : Int) : Int := if a ≤ 0 ∧ 0 ≤ b then 0 else min (a * a) (b * b)
@[inline] def maxsq (a b : Int) : Int := max (a * a) (b * b)

def isqrtAux (n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | fuel + 1, x => let y := (x + n / x) / 2; if y < x then isqrtAux n fuel y else x
def isqrt (z : Int) : Int := if z ≤ 0 then 0 else Int.ofNat (isqrtAux z.toNat 64 16384)

/-- Cut the slab `[max t0 p, q]` off `[p, q]` if `test` excludes it; returns the new upper end. -/
@[inline] def cutHi (test : Int → Int → Bool) (t0 p q : Int) : Int :=
  if t0 ≤ q then
    let s := max t0 p
    if test s q then (if s ≤ p then p - 1 else s) else q
  else q

@[inline] def cutLo (test : Int → Int → Bool) (t1 p q : Int) : Int :=
  if p ≤ t1 then
    let s := min t1 q
    if test p s then (if q ≤ s then q + 1 else s) else p
  else p

/-- Shave `[p, q]`, given `rmn ≤ (sum of the other three squares) ≤ rmx`. -/
@[inline] def sphereCoord (rmn rmx p q : Int) : Int × Int :=
  let t0 := isqrt (U2 - rmn) + 1
  let q := cutHi (fun a b => U2 < rmn + minsq a b) t0 p q
  if q < p then (p, q) else
  let p := cutLo (fun a b => U2 < rmn + minsq a b) (-t0) p q
  if q < p then (p, q) else
  let dn := U2 - rmx
  if 1 < dn then
    let r := isqrt (dn - 1)
    let p := if -r ≤ p ∧ p < r then cutLo (fun a b => rmx + maxsq a b < U2) r p q else p
    if q < p then (p, q) else
    let q := if q ≤ r ∧ -r < q then cutHi (fun a b => rmx + maxsq a b < U2) (-r) p q else q
    (p, q)
  else (p, q)

@[inline] def sphereCoordStep (b : Box) (i k : Nat) (rmn rmx : Int) : Box :=
  if dead b then b else
  let r := sphereCoord rmn rmx (lo b i k) (hi b i k)
  if r.2 < r.1 then kill b else setHi (setLo b i k r.1) i k r.2

def sphereStep (b : Box) (i : Nat) : Box :=
  if dead b then b else
  let n0 := minsq (lo b i 0) (hi b i 0); let x0 := maxsq (lo b i 0) (hi b i 0)
  let n1 := minsq (lo b i 1) (hi b i 1); let x1 := maxsq (lo b i 1) (hi b i 1)
  let n2 := minsq (lo b i 2) (hi b i 2); let x2 := maxsq (lo b i 2) (hi b i 2)
  let n3 := minsq (lo b i 3) (hi b i 3); let x3 := maxsq (lo b i 3) (hi b i 3)
  let smn := n0 + n1 + n2 + n3
  let smx := x0 + x1 + x2 + x3
  if U2 < smn ∨ smx < U2 then kill b else
  let b := sphereCoordStep b i 0 (smn - n0) (smx - x0)
  let b := sphereCoordStep b i 1 (smn - n1) (smx - x1)
  let b := sphereCoordStep b i 2 (smn - n2) (smx - x2)
  sphereCoordStep b i 3 (smn - n3) (smx - x3)

/-- Shave `[p, q]` against the other factor `[a, bb]`, given `rest ≤` (sum of the other three products). -/
@[inline] def shave (a bb rest p q : Int) : Int × Int :=
  let R := CC - rest
  if 0 ≤ R then
    if 0 < a then (p, cutHi (fun x y => CC < rest + mulmin a bb x y) (R / a + 1) p q)
    else if bb < 0 then (cutLo (fun x y => CC < rest + mulmin a bb x y) (-(R / (-bb) + 1)) p q, q)
    else (p, q)
  else
    let Rm := -R - 1
    let q := cutHi (fun x y => CC < rest + mulmin a bb x y) (if 0 < bb then -(Rm / bb) else p) p q
    if q < p then (p, q) else
    let p := cutLo (fun x y => CC < rest + mulmin a bb x y) (if a < 0 then Rm / (-a) else q) p q
    (p, q)

@[inline] def pairCoord (b : Box) (i j k : Nat) (rest : Int) : Box :=
  if dead b then b else
  let rj := shave (lo b i k) (hi b i k) rest (lo b j k) (hi b j k)
  if rj.2 < rj.1 then kill b else
  let ri := shave rj.1 rj.2 rest (lo b i k) (hi b i k)
  if ri.2 < ri.1 then kill b else
  setHi (setLo (setHi (setLo b j k rj.1) j k rj.2) i k ri.1) i k ri.2

def pairStep (b : Box) (i j : Nat) : Box :=
  if dead b then b else
  let m0 := mulmin (lo b i 0) (hi b i 0) (lo b j 0) (hi b j 0)
  let m1 := mulmin (lo b i 1) (hi b i 1) (lo b j 1) (hi b j 1)
  let m2 := mulmin (lo b i 2) (hi b i 2) (lo b j 2) (hi b j 2)
  let m3 := mulmin (lo b i 3) (hi b i 3) (lo b j 3) (hi b j 3)
  let tot := m0 + m1 + m2 + m3
  if CC < tot then kill b else
  let b := pairCoord b i j 0 (tot - m0)
  let b := pairCoord b i j 1 (tot - m1)
  let b := pairCoord b i j 2 (tot - m2)
  pairCoord b i j 3 (tot - m3)

@[inline] def orderDown (b : Box) (i : Nat) : Box :=
  if hi b i 3 < hi b (i + 1) 3 then setHi b (i + 1) 3 (hi b i 3) else b
@[inline] def orderUp (b : Box) (i : Nat) : Box :=
  if lo b i 3 < lo b (i + 1) 3 then setLo b i 3 (lo b (i + 1) 3) else b

def orderStep (b : Box) : Box :=
  [6, 5, 4, 3, 2, 1, 0].foldl orderUp ([0, 1, 2, 3, 4, 5, 6].foldl orderDown b)

def pairList : List (Nat × Nat) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),
   (3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)]

def round (b : Box) : Box :=
  pairList.foldl (fun b ij => pairStep b ij.1 ij.2) ([0, 1, 2, 3, 4, 5, 6, 7].foldl sphereStep (orderStep b))

def propagate (b : Box) : Box := round (round b)

def isEmpty (b : Box) : Bool :=
  (List.range 32).any fun n => hi b (n / 4) (n % 4) < lo b (n / 4) (n % 4)

def inBall (b : Box) (x : Array Int) : Bool :=
  (List.range 32).all fun n => x.getD n 0 - RHO ≤ lo b (n / 4) (n % 4) ∧ hi b (n / 4) (n % 4) ≤ x.getD n 0 + RHO

/-- The optimum, rounded: points 0-3 are the upper tetrahedron, 4-7 the lower one. -/
def center0 : Array Int := #[
  0, 0, 16168, 2654,   15243, 0, -5389, 2654,   -7621, 13201, -5389, 2654,   -7621, -13201, -5389, 2654,
  0, 0, -12989, -9986,   -12246, 0, 4330, -9986,   6123, -10605, 4330, -9986,   6123, 10605, 4330, -9986]

def perms4 : List (List Nat) :=
  [[0,1,2,3],[0,1,3,2],[0,2,1,3],[0,2,3,1],[0,3,1,2],[0,3,2,1],[1,0,2,3],[1,0,3,2],[1,2,0,3],[1,2,3,0],[1,3,0,2],[1,3,2,0],
   [2,0,1,3],[2,0,3,1],[2,1,0,3],[2,1,3,0],[2,3,0,1],[2,3,1,0],[3,0,1,2],[3,0,2,1],[3,1,0,2],[3,1,2,0],[3,2,0,1],[3,2,1,0]]

/-- `center0` with its lower points relabelled: point `4 + m` is lower point `s[m]`. -/
def centerOf (s : List Nat) : Array Int :=
  Array.ofFn (n := 32) fun n =>
    let i := n.val / 4; let k := n.val % 4
    if i < 4 then center0.getD n.val 0 else center0.getD (4 * (4 + s.getD (i - 4) 0) + k) 0

def centers : List (Array Int) := perms4.map centerOf

def isFinal (b : Box) : Bool := centers.any (inBall b)

/-- The widest coordinate `4i + k` and its width; `(32, 1)` if no width exceeds 1. -/
def widest (b : Box) : Nat × Int :=
  (List.range 32).foldl (fun acc n =>
    let w := hi b (n / 4) (n % 4) - lo b (n / 4) (n % 4)
    if acc.2 < w then (n, w) else acc) (32, 1)

@[inline] def centerDot (b : Box) (i j : Nat) : Int :=
  (lo b i 0 + hi b i 0) * (lo b j 0 + hi b j 0) + (lo b i 1 + hi b i 1) * (lo b j 1 + hi b j 1)
  + (lo b i 2 + hi b i 2) * (lo b j 2 + hi b j 2) + (lo b i 3 + hi b i 3) * (lo b j 3 + hi b j 3)

/-- The pair whose box centres violate the constraint most; `(8, 8, _)` if none does. -/
def worstPair (b : Box) : Nat × Nat × Int :=
  pairList.foldl (fun acc ij =>
    let cd := centerDot b ij.1 ij.2
    if acc.2.2 < cd then (ij.1, ij.2, cd) else acc) (8, 8, 4 * CC)

@[inline] def pairCand (b : Box) (W : Int) (a c : Nat) (acc : Nat × Int) : Nat × Int :=
  [0, 1, 2, 3].foldl (fun acc k =>
    let wd := hi b a k - lo b a k
    if wd * RATIO < W then acc else
    let w := wd * max (-lo b c k) (hi b c k)
    if acc.2 < w then (4 * a + k, w) else acc) acc

/-- The coordinate `4i + k` to split, or `32` if there is none. -/
def choose (b : Box) : Nat :=
  let wd := widest b
  if wd.1 = 32 then 32 else
  let wp := worstPair b
  if wp.1 = 8 then wd.1 else
  let c := pairCand b wd.2 wp.2.1 wp.1 (pairCand b wd.2 wp.1 wp.2.1 (32, 0))
  if c.1 = 32 then wd.1 else c.1

/-- Depth-first search; boxes it cannot close within `fuel` splits are appended to `acc`. -/
def leaves : Nat → Box → Array Box → Array Box
  | 0, b, acc =>
    let b := propagate b
    if isEmpty b || isFinal b then acc else acc.push b
  | fuel + 1, b, acc =>
    let b := propagate b
    if isEmpty b || isFinal b then acc else
    let n := choose b
    if n = 32 then acc.push b else
    let mid := (lo b (n / 4) (n % 4) + hi b (n / 4) (n % 4)) / 2
    leaves fuel (setLo b (n / 4) (n % 4) mid) (leaves fuel (setHi b (n / 4) (n % 4) mid) acc)

/-- Heights in `[-T, c]`, the gauge `y₀ = (0, 0, +, h)`, `y₁ = (+, 0, z, h)`, `(y₂)_y ≥ 0`, and `h₃ ≥ -√c`. -/
def root : Box := #[
  0, 0,   0, 0,   0, 16384,   -12489, 2655,
  0, 16384,   0, 0,   -16384, 16384,   -12489, 2655,
  -16384, 16384,   0, 16384,   -16384, 16384,   -12489, 2655,
  -16384, 16384,   -16384, 16384,   -16384, 16384,   -6595, 2655,
  -16384, 16384,   -16384, 16384,   -16384, 16384,   -12489, 2655,
  -16384, 16384,   -16384, 16384,   -16384, 16384,   -12489, 2655,
  -16384, 16384,   -16384, 16384,   -16384, 16384,   -12489, 2655,
  -16384, 16384,   -16384, 16384,   -16384, 16384,   -12489, 2655]

/-- Search the boxes left open at depth `d` in parallel; `true` if all of them get closed. -/
def searchAll (d fuel : Nat) : Bool :=
  ((leaves d root #[]).map fun b => Task.spawn fun _ => (leaves fuel b #[]).isEmpty).all Task.get

end Tammes.Search
