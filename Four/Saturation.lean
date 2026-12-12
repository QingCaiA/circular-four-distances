import Four.Rigidity

namespace Four

private theorem pairLower {V : Int → Int} {a : Int}
    (vv : ∀ t : Int, V t + V (t+a) ≥ -2) (b t : Int) (n : Nat) :
    seg V b t n + seg V b (t+a) n ≥ -2 * (n:Int) := by
  induction n with
  | zero => simp [seg_zero, seg_succ]
  | succ n ih =>
    have z := vv (t+n*b)
    rw [seg_succ, seg_succ, Int.add_right_comm t a (n*b)]
    omega

private theorem singleLoss {H : Int → Int}
    (hh : ∀ t, H t = 2 ∨ H t = -2) (a t : Int) (n : Nat)
    (e : H t = -2 ∨ H (t+a) = -2) (hn : 2 ≤ n) :
    seg H a t n ≤ 2 * (n:Int) - 4 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases u : n = 1
    · subst n
      have x := hh t
      have y := hh (t+a)
      simp only [seg_zero, seg_succ, Int.natCast_zero, Int.natCast_one, Int.one_mul, Int.zero_mul, Int.add_zero]
      omega
    · have v := ih (by omega)
      have w := hh (t+n*a)
      rw [seg_succ]
      omega

/-- The two horizontal sums starting at t−x and t share the edge at t.
If it had error −2, both sums would lose four units. The paired vertical
edges can compensate for at most half of this loss. -/
theorem saturated {x y : Nat} (hy : 2 ≤ y)
    {H V : Int → Int} {p : Int} (hp : 2*(y:Int)+x-2 ≤ p) (wind : Wind x y H V 1 p)
    (hh : ∀ t, H t = 2 ∨ H t = -2) (vv : ∀ t : Int, V t + V (t+x) ≥ -2) :
    ∀ t, H t = 2 := by
  intro t
  rcases hh t with h | h
  · exact h
  have ht := singleLoss hh x t y (.inl h) hy
  have hs := singleLoss hh x (t-x) y (.inr (by rw [Int.sub_add_cancel]; exact h)) hy
  have v := pairLower vv y (t-x) x
  rw [Int.sub_add_cancel] at v
  have first := wind (t-x)
  have q := wind t
  omega

end Four
