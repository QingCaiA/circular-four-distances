import Four.Dilation

namespace Four

/-- Cross-multiplication against the reduced optimum forces the palette
    and spacing to have the same positive scaling factor. -/
theorem factor_optimum {p q P Q : Int} (hq : 0 < q) (hQ : 0 < Q)
    (hP : P = 4*Q+1) (eq : p*Q = P*q) :
    ∃ m : Int, 0 < m ∧ p = m*P ∧ q = m*Q := by
  rw [hP,Int.add_mul,Int.mul_assoc,Int.one_mul,Int.mul_comm Q] at eq
  have e : (p-4*q)*Q = q := by rw [Int.sub_mul,Int.mul_assoc]; omega
  refine ⟨p-4*q,?_,?_,e.symm⟩
  · by_cases u : p-4*q ≤ 0
    · have z := Int.mul_le_mul_of_nonneg_right u (Int.le_of_lt hQ)
      rw [Int.zero_mul,e] at z
      omega
    · omega
  · rw [hP,Int.mul_add,Int.mul_one,Int.mul_left_comm (p-4*q) 4,e]
    omega

/-- Even allowing an unreduced optimal palette, a fixed clockwise step
    on consecutive integers cannot work in the strict exceptional range. -/
theorem no_constant_step {x y : Nat} (hx : 1 < x) (h4 : x%4 = 1)
    (hy : y%2 = 1) (gap : x+2 < y) (hg : x.gcd y = 1)
    {p q : Int} (hq : 0 < q) (eq : p * den x y = num x y * q)
    {c : Int → Int} (hc : Standard x y p q c) :
    ¬ ∃ a : Int, ∀ t : Int, (c (t+1)-c t)%p = a := by
  rintro ⟨a,ha⟩
  have odd : x%2 = 1 := by omega
  have lt : x < y := by omega
  obtain ⟨pos,hp⟩ := parameters odd hy lt
  obtain ⟨m,hm,rfl,rfl⟩ := factor_optimum hq pos hp eq
  obtain ⟨b,u,_,_,hu,e⟩ := (dilation odd hy lt hg hm c).mp hc
  have step (t : Int) : m * ((u (t+1)-u t) % num x y) = a := by
    have z := ha t
    rw [e,e,show m*u (t+1)+b-(m*u t+b) = m*(u (t+1)-u t) by rw [Int.mul_sub]; omega,
      Int.mul_emod_mul_of_pos _ _ hm] at z
    exact z
  have per := step_cycle (a:=1) (b:=(u (0+1)-u 0)%num x y) (by omega) hu.1
    (fun t => Int.eq_of_mul_eq_mul_left (by omega : m ≠ 0) ((step t).trans (step 0).symm))
  rw [Int.one_mul] at per
  have big : 1 < den x y := by unfold den num ell; split <;> omega
  obtain ⟨_,_,_,classify,_⟩ := classification odd hy lt hg big
  have s := (classify (by unfold Tie; omega) u hu).2
  have v := (s.2 (num x y).toNat).mp (by rw [Int.toNat_of_nonneg (by omega)]; exact per)
  rw [Int.toNat_of_nonneg (by omega)] at v
  unfold firstPeriod modeLength turns at v
  rw [if_neg (by omega : ¬x%4=3), if_neg (show (1:Int) ≠ 0 by decide)] at v
  obtain ⟨j,ej⟩ := v
  rw [Int.mul_comm (x:Int),Int.mul_assoc] at ej
  have z : (1:Int) = (x:Int)*j := Int.eq_of_mul_eq_mul_left (by omega : num x y ≠ 0)
    (by rw [Int.mul_one]; exact ej)
  have z' : x ∣ 1 := Int.ofNat_dvd.mp ⟨j,z⟩
  exact (Nat.not_le.mpr hx) (Nat.le_of_dvd (by decide) z')

theorem no_affine {x y : Nat} (hx : 1 < x) (h4 : x%4 = 1)
    (hy : y%2 = 1) (gap : x+2 < y) (hg : x.gcd y = 1)
    {p q : Int} (hq : 0 < q) (eq : p * den x y = num x y * q) (a b : Int) :
    ¬ Standard x y p q (fun t => (a*t+b)%p) := by
  intro hc
  apply no_constant_step hx h4 hy gap hg hq eq hc
  refine ⟨a%p, ?_⟩
  intro t
  rw [← Int.sub_emod,Int.mul_add,Int.mul_one,show a*t+a+b-(a*t+b) = a by omega]

end Four
