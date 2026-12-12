import Four.Graph
import Four.Upper
import Four.Oriented

namespace Four

/-- The ratio a/b is attainable and no positive-denominator circular
coloring has smaller ratio. Cross multiplication keeps the comparison exact. -/
def Exact (x y : Nat) (a b : Int) : Prop :=
  0 < b ∧ 2*b ≤ a ∧ (∃ c, Standard x y a b c) ∧
    ∀ p q : Int, 0 < q → ∀ c, Standard x y p q c → a*q ≤ p*b

/-- The coprime odd case, including x = 1. -/
theorem exact_odd {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxy : x < y) (hg : Nat.gcd x y = 1) : Exact x y (num x y) (den x y) := by
  obtain ⟨hd, hn⟩ := parameters hx hy hxy
  obtain ⟨c, hc⟩ := upper_odd hxy hg hx hy
  refine ⟨hd, by omega, ⟨c, (standard_iff hxy).mpr hc⟩, ?_⟩
  intro p q hq u hu
  exact lower_odd hx hy hxy hg hq ((standard_iff hxy).mp hu)

/-- The coprime opposite-parity case. -/
theorem exact_mixed {x y : Nat} (hx : 0 < x) (hxy : x < y)
    (hg : Nat.gcd x y = 1) (hp : x % 2 ≠ y % 2) : Exact x y 4 1 := by
  obtain ⟨c, hc⟩ := upper_mixed hx hxy hg hp
  refine ⟨by decide, by decide, ⟨c, (standard_iff hxy).mpr hc⟩, ?_⟩
  intro p q hq u hu
  rw [Int.mul_one]
  exact four_le hq ((standard_iff hxy).mp hu)

private theorem exact_scale {x y g : Nat} {a b : Int} (hxy : x < y)
    (hg : 0 < g) (h : Exact x y a b) : Exact (g*x) (g*y) a b := by
  have hxy' := Nat.mul_lt_mul_of_pos_left hxy hg
  obtain ⟨pos, bound, ⟨c, hc⟩, lower⟩ := h
  obtain ⟨u, hu⟩ := (scale_iff hg).mpr ⟨c, (standard_iff hxy).mp hc⟩
  refine ⟨pos, bound, ⟨u, (standard_iff hxy').mpr hu⟩, ?_⟩
  intro p q hq v hv
  obtain ⟨w, hw⟩ := (scale_iff hg).mp ⟨v, (standard_iff hxy').mp hv⟩
  exact lower p q hq w ((standard_iff hxy).mpr hw)

/-- Numerator and denominator after dividing both steps by their gcd. -/
noncomputable def ratio (x y : Nat) : Int × Int :=
  let g := Nat.gcd x y
  let u := x / g
  let v := y / g
  if u % 2 = 1 ∧ v % 2 = 1 then (num u v, den u v) else (4, 1)

/-- The exact circular chromatic number for every pair of positive steps x < y. -/
theorem exact_all {x y : Nat} (hx : 0 < x) (hxy : x < y) :
    Exact x y (ratio x y).1 (ratio x y).2 := by
  let g := Nat.gcd x y
  let u := x / g
  let v := y / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have gx : g ∣ x := Nat.gcd_dvd_left x y
  have gy : g ∣ y := Nat.gcd_dvd_right x y
  have gu : g*u = x := Nat.mul_div_cancel' gx
  have gv : g*v = y := Nat.mul_div_cancel' gy
  have hu : 0 < u := Nat.div_pos (Nat.le_of_dvd hx gx) hg
  have huv : u < v := Nat.lt_of_mul_lt_mul_left (a := g) (by rw [gu, gv]; exact hxy)
  have cop : Nat.gcd u v = 1 := (Nat.gcd_div gx gy).trans (Nat.div_self hg)
  suffices h : Exact u v (ratio x y).1 (ratio x y).2 by
    have lifted := exact_scale huv hg h
    rw [gu, gv] at lifted
    exact lifted
  dsimp only [ratio]
  by_cases odd : u % 2 = 1 ∧ v % 2 = 1
  · rw [if_pos odd]
    exact exact_odd odd.1 odd.2 huv cop
  · have mixed : u % 2 ≠ v % 2 := by
      intro e
      have hd : 2 ∣ Nat.gcd u v :=
        Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
          (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
      omega
    rw [if_neg odd]
    exact exact_mixed hu huv cop mixed

end Four
