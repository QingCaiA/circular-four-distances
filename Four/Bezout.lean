import Four.Base

namespace Four

/-- Bézout coefficients by the same recursion as the natural gcd. -/
private theorem coefficients (x y : Nat) :
    ∃ u v : Int, u * x + v * y = (x.gcd y : Int) := by
  induction x, y using Nat.gcd.induction with
  | H0 y => exact ⟨0, 1, by simp⟩
  | H1 x y _ ih =>
    obtain ⟨u, v, huv⟩ := ih
    refine ⟨v - u * (y / x : Nat), u, ?_⟩
    have e : ((y % x : Nat) : Int) = (y : Int) - ((y / x : Nat) : Int) * x := by
      have h := congrArg (fun z : Nat => (z : Int)) (Nat.mod_add_div y x)
      dsimp only at h
      rw [Int.ofNat_add, Int.ofNat_mul, Int.mul_comm] at h
      omega
    rw [Nat.gcd_rec, ← huv, e, Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    omega

theorem bezout {x y : Nat} (hc : Nat.gcd x y = 1) :
    ∃ u v : Int, u*x + v*y = 1 := by
  obtain ⟨u, v, h⟩ := coefficients x y
  exact ⟨u, v, by rw [h, hc]; rfl⟩

end Four
