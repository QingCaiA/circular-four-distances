import Four.Base

namespace Four

/-! For opposite parity no coprimality assumption is necessary to characterize
    all periods of ordinary four-colorings. The coloring used for sufficiency
    records parity and one further binary digit. -/

noncomputable def evenDistance (x y : Nat) : Nat := if x % 2 = 0 then x else y

def PeriodFour (x y d : Nat) : Prop :=
  ∃ c, Coloring x y 4 1 c ∧ ∀ t : Int, c (t+d) = c t

private theorem swapPeriod {x y d : Nat} (p : PeriodFour x y d) : PeriodFour y x d := by
  obtain ⟨c, ⟨bound, pairs⟩, per⟩ := p
  refine ⟨c, ⟨bound, ?_⟩, per⟩
  intro t
  obtain ⟨h, v, a, b⟩ := pairs t
  rw [Int.add_right_comm t (y:Int) x]
  refine ⟨v, h, a, ?_⟩
  unfold Sep at b ⊢
  omega

private theorem many {c : Int → Int} {d : Nat} (per : ∀ t : Int, c (t+d) = c t)
    (t : Int) (j : Nat) : c (t + ((d*j : Nat):Int)) = c t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, Int.ofNat_add, ← Int.add_assoc, per, ih]

private theorem growPeriod {x y d d' : Nat} (per : PeriodFour x y d) (h : d ∣ d') :
    PeriodFour x y d' := by
  obtain ⟨c, hc, hp⟩ := per
  obtain ⟨j, rfl⟩ := h
  exact ⟨c, hc, fun t => many hp t j⟩

private noncomputable def bitColor (a : Nat) (t : Int) : Int := 2*((t/a)%2) + t%2

private theorem bitUpper {x y a m : Nat} (hx : x % 2 = 0) (hy : y % 2 = 1)
    (ha : 0 < a) (hm : m % 2 = 1) (e : x = a*m) : PeriodFour x y (a*2) := by
  have ha' : (a:Int) ≠ 0 := by omega
  have he : (x:Int) = (a:Int)*m := by rw [e, Int.ofNat_mul]
  have hor (t : Int) : (t + x) / a = t / a + m := by
    rw [he, Int.add_mul_ediv_left _ _ ha']
  refine ⟨bitColor a, ⟨?_, ?_⟩, ?_⟩
  · intro t
    unfold bitColor
    omega
  · intro t
    unfold Sep bitColor
    rw [hor]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · intro t
    unfold bitColor
    rw [Int.ofNat_mul, Int.add_mul_ediv_left _ _ ha']
    omega

private def hit (c : Int → Int) (y : Nat) (t : Int) : Prop :=
  c t = 0 ∨ c (t+y) = 0

/-- Each square uses all four colors. Moving horizontally exchanges
    a vertical pair of colors with its complement. -/
private theorem toggle {x y : Nat} {c : Int → Int} (hc : Coloring x y 4 1 c)
    (t : Int) : hit c y (t+x) ↔ ¬ hit c y t := by
  obtain ⟨b, u⟩ := hc
  have a0 := b t
  have b0 := b (t+x)
  have c0 := b (t+y)
  have d0 := b (t+x+y)
  obtain ⟨ab, ac, ad, bc⟩ := u t
  have bd := (u (t+x)).2.1
  have cd := (u (t+y)).1
  rw [Int.add_right_comm t (y:Int) x] at cd
  have ne {a b : Int} (s : Sep 4 1 a b) : a ≠ b := by
    intro eq
    unfold Sep at s
    omega
  have e1 := ne ab
  have e2 := ne ac
  have e3 := ne ad
  have e4 := ne bc
  have e5 := ne bd
  have e6 := ne cd
  unfold hit
  omega

private theorem noOddReturn {x y d : Nat} (per : PeriodFour x y d)
    (n : Nat) (ho : n % 2 = 1) (div : d ∣ x*n) : False := by
  obtain ⟨c, h, hp⟩ := per
  have walk (i : Nat) :
      (i % 2 = 0 → (hit c y ((x*i : Nat):Int) ↔ hit c y 0)) ∧
      (i % 2 = 1 → (hit c y ((x*i : Nat):Int) ↔ ¬ hit c y 0)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ, Int.ofNat_add, toggle h]
      constructor
      · intro hi
        rw [ih.2 (by omega)]
        exact Classical.not_not
      · intro hi
        rw [ih.1 (by omega)]
  have z := (walk n).2 ho
  obtain ⟨j, hj⟩ := div
  have h0 := many hp 0 j
  have hy := many hp y j
  rw [Int.zero_add] at h0
  unfold hit at z
  rw [hj, h0, Int.add_comm ((d*j:Nat):Int) y, hy, Int.zero_add] at z
  have absent := fun h => (z.mp h) h
  exact absent (z.mpr absent)

/-- Failure of the divisibility condition gives an odd number of
    horizontal steps returning to a multiple of the proposed period. -/
private theorem oddMultiple (k d : Nat) (fail : ¬ 2^(k+1) ∣ d) :
    ∃ n : Nat, n % 2 = 1 ∧ d ∣ 2^k*n := by
  induction k generalizing d with
  | zero =>
    rw [Nat.pow_one] at fail
    exact ⟨d, by omega, by simp⟩
  | succ k ih =>
    by_cases he : 2 ∣ d
    · obtain ⟨b, rfl⟩ := he
      have notDiv : ¬ 2^(k+1) ∣ b := by
        intro h
        apply fail
        rw [Nat.pow_succ, Nat.mul_comm _ 2]
        exact Nat.mul_dvd_mul_left 2 h
      obtain ⟨n, hn, hn'⟩ := ih b notDiv
      refine ⟨n, hn, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
      exact Nat.mul_dvd_mul_left 2 hn'
    · exact ⟨d, by omega, Nat.dvd_mul_left _ _⟩

private theorem horizontalFactor {x y d k : Nat}
    (per : PeriodFour x y d) (hx : 2^k ∣ x) : 2^(k+1) ∣ d := by
  apply Classical.byContradiction
  intro fail
  obtain ⟨n, ho, hn⟩ := oddMultiple k d fail
  exact noOddReturn per n ho (Nat.dvd_trans hn (Nat.mul_dvd_mul_right hx n))

private theorem factorOdd (a : Nat) (ha : 0 < a) :
    ∃ k m : Nat, a = 2^k*m ∧ m % 2 = 1 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases he : 2 ∣ a
    · obtain ⟨b, rfl⟩ := he
      obtain ⟨k, m, e, hm⟩ := ih b (by omega) (by omega)
      refine ⟨k+1, m, ?_, hm⟩
      rw [e, Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]
    · exact ⟨0, a, by simp, by omega⟩

/-- Factor the even distance as 2^k times an odd number. The admissible
    four-coloring periods are exactly the multiples of 2^(k+1). -/
theorem mixed_period_iff {x y : Nat} (hp : x % 2 ≠ y % 2)
    {k m : Nat} (he : evenDistance x y = 2^k*m) (hm : m % 2 = 1) (d : Nat) :
    PeriodFour x y d ↔ 2^(k+1) ∣ d := by
  have pos : 0 < 2^k := Nat.pow_pos (by decide)
  unfold evenDistance at he
  split at he
  · next hx =>
    constructor
    · intro per
      exact horizontalFactor per ⟨m, he⟩
    · intro div
      rw [Nat.pow_succ] at div
      exact growPeriod (bitUpper hx (by omega) pos hm he) div
  · next hx =>
    constructor
    · intro per
      exact horizontalFactor (swapPeriod per) ⟨m, he⟩
    · intro div
      rw [Nat.pow_succ] at div
      exact swapPeriod (growPeriod (bitUpper (by omega) (by omega) pos hm he) div)

/-- Both distances may be arbitrary positive integers of opposite parity.
    In particular, normalization by a common odd factor is unnecessary. -/
theorem mixed_periods {x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (hp : x % 2 ≠ y % 2) :
    ∃ k m : Nat, evenDistance x y = 2^k*m ∧ m % 2 = 1 ∧
      ∀ d : Nat, PeriodFour x y d ↔ 2^(k+1) ∣ d := by
  obtain ⟨k, m, he, hm⟩ := factorOdd (evenDistance x y) (by
    unfold evenDistance
    split <;> omega)
  exact ⟨k, m, he, hm, mixed_period_iff hp he hm⟩

end Four
