import Four.Bridge
import Four.Bezout

namespace Four

/-- For p = 4q+1 the doubled horizontal increment equals one modulo p.
    Thus any return after j horizontal steps requires p to divide j. -/
private theorem returnCount {x : Nat} {p q : Int} (hp : p = 4*q+1)
    {c : Int → Int} (hh : ∀ t : Int, (c (t+x) - c t) % p = 2*q+1)
    (j : Nat) (back : c ((x:Int)*j) = c 0) : p ∣ (j:Int) := by
  have walk (i : Nat) : p ∣ (i:Int) - 2 * (c ((x:Int)*i) - c 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h := Int.dvd_sub_of_emod_eq (hh ((x:Int)*i))
      obtain ⟨k, hk⟩ := Int.dvd_sub (Int.dvd_sub ih (Int.dvd_add h h)) (Int.dvd_refl p)
      refine ⟨k, ?_⟩
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one]
      omega
  simpa [back] using walk j

/-- Every period is divisible by p, without a prior divisibility hypothesis on x. -/
theorem numerator_period {x : Nat} {p q : Int} (hp : p = 4*q+1)
    (c : Int → Int) (hh : ∀ t : Int, (c (t+x) - c t) % p = 2*q+1)
    (d : Nat) (per : ∀ t : Int, c (t+d) = c t) : p ∣ (d:Int) := by
  apply returnCount hp hh d
  have move (i : Nat) : c ((i:Int)*d) = c 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [Int.natCast_succ, Int.add_mul, Int.one_mul, per, ih]
  exact move x

/-- A period aligned with the horizontal lattice is a multiple of x·p. -/
theorem horizontal_period {x : Nat} {p q : Int} (hp : p = 4*q+1)
    (c : Int → Int) (hh : ∀ t : Int, (c (t+x) - c t) % p = 2*q+1)
    (d : Nat) (per : ∀ t : Int, c (t+d) = c t) (hd : x ∣ d) :
    (x:Int)*p ∣ (d:Int) := by
  obtain ⟨j, rfl⟩ := hd
  have back := per 0
  rw [Int.zero_add, Int.ofNat_mul] at back
  obtain ⟨k, hk⟩ := returnCount hp hh j back
  exact ⟨k, by rw [Int.ofNat_mul, hk, Int.mul_assoc]⟩

end Four
