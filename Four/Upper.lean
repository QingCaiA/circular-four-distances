import Four.Bezout

namespace Four

private theorem one_more (j x : Int) (hx : 0 < x) :
    (j + 1) / x = j / x ∨ (j + 1) / x = j / x + 1 := by
  have h := Int.ediv_le_ediv hx (show j ≤ j + 1 by omega)
  have g := Int.ediv_le_ediv hx (show j + 1 ≤ j + 1 * x by omega)
  rw [Int.add_mul_ediv_right j 1 (by omega)] at g
  omega

/-- Bézout coefficients give the coordinates (u*n,v*n) of n on the grid.
    The floor term changes the sign of a vertical increment at multiples
    of x when s = 2, and vanishes when s = 0. -/
private noncomputable def liftColor (x u v h q s n : Int) :=
  u * n * h + (v * n - s * (v * n / x)) * q

private theorem liftHorizontal {x y u v h q s n : Int}
    (hx : 0 < x) (hb : u * x + v * y = 1) :
    liftColor x u v h q s (n + x) - liftColor x u v h q s n =
      h - v * (y * h - (x - s) * q) := by
  have e : u * (n + x) = u * n + (1 - v * y) := by rw [Int.mul_add]; omega
  unfold liftColor
  rw [e, Int.mul_add v n x, Int.add_mul_ediv_right _ _ (by omega)]
  simp only [Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm, Int.one_mul, Int.mul_one]
  omega

private theorem liftVertical {x y u v h q s n : Int}
    (hx : 0 < x) (hb : u * x + v * y = 1) (hs : s = 0 ∨ s = 2) :
    let d := liftColor x u v h q s (n + y) - liftColor x u v h q s n
    d = q + u * (y * h - (x - s) * q) ∨ d = -q + u * (y * h - (x - s) * q) := by
  have e : v * (n + y) = (v * n + 1) - u * x := by rw [Int.mul_add]; omega
  dsimp only [liftColor]
  rw [e, Int.sub_mul_ediv_right _ _ (by omega)]
  rcases hs with rfl | rfl
  · left
    simp only [Int.zero_mul, Int.sub_zero, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_add,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.one_mul, Int.mul_one]
    omega
  · rcases one_more (v * n) x hx with hj | hj
    · left
      rw [hj]
      simp only [Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_assoc,
        Int.mul_left_comm, Int.mul_comm, Int.one_mul, Int.mul_one]
      omega
    · right
      rw [hj]
      simp only [Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_assoc,
        Int.mul_left_comm, Int.mul_comm, Int.one_mul, Int.mul_one]
      omega

private theorem byShift {p q a b : Int} (hq : 0 < q) (d k : Int)
    (hd : b - a = d + k*p) (hlo : q ≤ d) (hhi : d ≤ p - q) :
    Sep p q (a % p) (b % p) := by
  unfold Sep
  rw [Int.emod_sub_emod, Int.sub_emod_emod, hd, Int.add_mul_emod_self,
    Int.emod_eq_of_lt (by omega) (by omega)]
  exact ⟨hlo, hhi⟩

/-- A horizontal displacement of h and vertical displacements ±q separate
    the four pairs of vertices in the definition of Coloring. -/
private theorem tiltedSquare {p q h a b c d r k : Int}
    (hq : 0 < q) (hlo : 2*q ≤ h) (hhi : h ≤ p-2*q)
    (hab : b-a = h + r*p)
    (hac : c-a = q + k*p ∨ c-a = -q + k*p)
    (hcd : d-c = h + r*p) :
    Sep p q (a%p) (b%p) ∧ Sep p q (a%p) (c%p) ∧
    Sep p q (a%p) (d%p) ∧ Sep p q (b%p) (c%p) := by
  refine ⟨byShift hq h r hab (by omega) (by omega), ?_⟩
  rcases hac with hpos | hneg
  · refine ⟨byShift hq q k hpos (by omega) (by omega),
      byShift hq (h+q) (r+k) ?_ (by omega) (by omega),
      byShift hq (p+q-h) (k-r-1) ?_ (by omega) (by omega)⟩
    · rw [Int.add_mul]; omega
    · rw [Int.sub_mul, Int.sub_mul, Int.one_mul]; omega
  · refine ⟨byShift hq (p-q) (k-1) ?_ (by omega) (by omega),
      byShift hq (h-q) (r+k) ?_ (by omega) (by omega),
      byShift hq (p-q-h) (k-r-1) ?_ (by omega) (by omega)⟩
    · rw [Int.sub_mul, Int.one_mul]; omega
    · rw [Int.add_mul]; omega
    · rw [Int.sub_mul, Int.sub_mul, Int.one_mul]; omega

private theorem period_of_step {f : Int → Int} {x d p : Int} (hp : 0 < p)
    (hs : ∀ t, f (t+x) - f t = d) (t : Int) :
    f (t+x*p) % p = f t % p := by
  have iter (n : Nat) : f (t+x*n) = f t + d*n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one, ← Int.add_assoc t,
        Int.mul_add, Int.mul_one]
      have h := hs (t+x*n)
      omega
  have h := iter p.toNat
  rw [Int.toNat_of_nonneg (by omega)] at h
  rw [h, Int.add_mul_emod_self]

/-- The change around the lattice relation y·x − x·y is y*h − (x−s)*q.
    Its divisibility by p makes the grid construction descend to ℤ. -/
private theorem construct {x y : Nat} {p q h s : Int} (hx : 0 < x) (hg : x.gcd y = 1)
    (hq : 0 < q) (hlo : 2*q ≤ h) (hhi : h ≤ p-2*q) (hs : s = 0 ∨ s = 2)
    (hm : p ∣ (y:Int)*h - ((x:Int)-s)*q) :
    ∃ c, Coloring x y p q c ∧ (∀ t : Int, c (t + (x:Int)*p) = c t) ∧
      ∀ t : Int, (c (t+x) - c t)%p = h := by
  obtain ⟨u, v, hb⟩ := bezout hg
  obtain ⟨k, hk⟩ := hm
  rw [Int.mul_comm p k] at hk
  have hx' : 0 < (x : Int) := by omega
  let f := liftColor x u v h q s
  have hh (t : Int) : f (t+x) - f t = h + (-(v*k))*p := by
    unfold f
    rw [liftHorizontal hx' hb, hk, ← Int.mul_assoc, Int.neg_mul]
    omega
  have hv (t : Int) :
      f (t+y) - f t = q + (u*k)*p ∨ f (t+y) - f t = -q + (u*k)*p := by
    have H := liftVertical (n := t) (q := q) (h := h) hx' hb hs
    dsimp only at H
    rw [hk, ← Int.mul_assoc] at H
    exact H
  refine ⟨fun t => f t % p, ⟨fun t => ⟨Int.emod_nonneg _ (by omega),
    Int.emod_lt_of_pos _ (by omega)⟩, ?_⟩, period_of_step (by omega) hh, ?_⟩
  · intro t
    apply tiltedSquare hq hlo hhi (hh t) (hv t)
    rw [show t + x + y = t + y + x by omega]
    exact hh (t+y)
  · intro t
    rw [Int.emod_sub_emod, Int.sub_emod_emod, hh, Int.add_mul_emod_self]
    exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Either axis may serve as the horizontal direction if the corresponding
    formula for p holds. The horizontal increment selects the orientation. -/
theorem tilted_odd {x y : Nat} {p q s : Int}
    (hx : 0 < x) (hc : Nat.gcd x y = 1) (hq : 0 < q) (hp : p = 4*q+1)
    (hs : s = 0 ∨ s = 2) (he : p = 2*(y:Int) + ((x:Int)-s)) :
    ∃ c, Coloring x y p q c ∧ (∀ t : Int, c (t + (x:Int)*p) = c t) ∧
      ∀ t : Int, (c (t+x) - c t)%p = 2*q+1 := by
  rw [show 2*q+1 = p-2*q by omega]
  apply construct hx hc hq (by omega) (by omega) hs
  refine ⟨(y : Int) - q, ?_⟩
  rw [show (x : Int) - s = p - 2 * y by omega]
  simp only [Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_add, Int.mul_assoc,
    Int.mul_left_comm, Int.mul_comm]
  omega

/-- If x is 1 modulo four, reverse one vertical step in every block
    of x. If x is 3 modulo four, all vertical steps have the same sign. -/
theorem upper_odd_period {x y : Nat} (hxy : x < y) (hc : Nat.gcd x y = 1)
    (hx : x % 2 = 1) (hy : y % 2 = 1) :
    ∃ c, Coloring x y (num x y) (den x y) c ∧ ∀ t : Int, c (t + (x:Int)*num x y) = c t := by
  have hq : 0 < den x y := by
    unfold den num ell
    split <;> omega
  have he : num x y = 4 * den x y + 1 := by
    unfold den num ell
    split <;> omega
  let s := (x : Int) - ell x
  have hs : s = 0 ∨ s = 2 := by
    unfold s ell
    split <;> omega
  obtain ⟨c, h, per, _⟩ := tilted_odd (by omega) hc hq he hs (by unfold s num; omega)
  exact ⟨c, h, per⟩

theorem upper_odd {x y : Nat} (hxy : x < y) (hc : Nat.gcd x y = 1)
    (hx : x % 2 = 1) (hy : y % 2 = 1) :
    ∃ c, Coloring x y (num x y) (den x y) c := by
  obtain ⟨c, h, _⟩ := upper_odd_period hxy hc hx hy
  exact ⟨c, h⟩

private theorem mixedEven {x y : Nat} (hx : 0 < x) (hc : Nat.gcd x y = 1)
    (he : x % 2 = 0) (ho : y % 2 = 1) :
    ∃ c, Coloring x y 4 1 c ∧ ∀ t : Int, c (t + (x:Int)*4) = c t := by
  let s : Int := if x % 4 = 2 then 0 else 2
  have hs : s = 0 ∨ s = 2 := by unfold s; split <;> omega
  obtain ⟨c, h, per, _⟩ := construct (p:=4) (q:=1) (h:=2) hx hc
    (by decide) (by decide) (by decide) hs (by unfold s; split <;> omega)
  exact ⟨c, h, per⟩

/-- For opposite parity, make the even distance the horizontal step. -/
theorem upper_mixed_period {x y : Nat} (hx : 0 < x) (hxy : x < y)
    (hc : Nat.gcd x y = 1) (hp : x % 2 ≠ y % 2) :
    ∃ c, Coloring x y 4 1 c ∧ ∀ t : Int,
      c (t + (if x % 2 = 0 then (x:Int) else (y:Int))*4) = c t := by
  by_cases he : x % 2 = 0
  · rw [if_pos he]
    exact mixedEven hx hc he (by omega)
  · rw [if_neg he]
    obtain ⟨c, ⟨hc0, hc1⟩, per⟩ := mixedEven (x := y) (y := x) (by omega)
      (by rw [Nat.gcd_comm]; exact hc) (by omega) (by omega)
    refine ⟨c, ⟨hc0, ?_⟩, per⟩
    intro t
    obtain ⟨a, b, d, e⟩ := hc1 t
    rw [show t + x + y = t + y + x by omega]
    refine ⟨b, a, d, ?_⟩
    unfold Sep at e ⊢
    omega

theorem upper_mixed {x y : Nat} (hx : 0 < x) (hxy : x < y)
    (hc : Nat.gcd x y = 1) (hp : x % 2 ≠ y % 2) :
    ∃ c, Coloring x y 4 1 c := by
  obtain ⟨c, h, _⟩ := upper_mixed_period hx hxy hc hp
  exact ⟨c, h⟩

end Four
