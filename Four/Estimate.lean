import Four.Ranks
import Four.Bridge

namespace Four

private theorem blockFloor {f : Int → Int}
    (h : ∀ t, 0 ≤ f t) (a t : Int) (n : Nat) :
    0 ≤ seg f a t n := by
  induction n with
  | zero => simp [seg_zero, seg_succ]
  | succ n ih =>
    have e := h (t + n*a)
    rw [seg_succ]
    omega

private theorem blockSaving {f : Int → Int} {S : Int}
    (h : ∀ t, 0 ≤ f t) (a t : Int) (n : Nat)
    (hit : ∃ i : Nat, i < n ∧ f (t + (i:Int)*a) = S) :
    S ≤ seg f a t n := by
  induction n with
  | zero => obtain ⟨i, hi, _⟩ := hit; omega
  | succ n ih =>
    obtain ⟨i, hi, e⟩ := hit
    rw [seg_succ]
    by_cases he : i = n
    · subst i
      have z := blockFloor h a t n
      omega
    · have z := ih ⟨i, by omega, e⟩
      have w := h (t+n*a)
      omega

private theorem combine {x y a b r w l : Int} (hx : 0 ≤ x) (hy : x ≤ y)
    (ha : a ≤ l) (hab : a-b+w ≤ 6*r) :
    y*a - x*b + x*w ≤ (y-x)*l + x*(6*r) := by
  have u := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ y-x by omega)
  have v := Int.mul_le_mul_of_nonneg_left hab hx
  rw [Int.sub_mul] at u
  rw [Int.mul_add, Int.mul_sub] at v
  omega


private theorem coarse {x y a b r w : Int} (hx : 0 ≤ x) (hy : x ≤ y)
    (ha : a ≤ 4*r) (hab : a-b+w ≤ 6*r) :
    y*a - x*b + x*w ≤ 2*((2*y+x)*r) := by
  have e := combine hx hy ha hab
  rw [Int.sub_mul, Int.mul_left_comm y 4, Int.mul_left_comm x 4, Int.mul_left_comm x 6] at e
  rw [Int.add_mul, Int.mul_assoc]
  omega

private theorem fine {x y a b r w : Int} (hx : 0 ≤ x) (hy : x ≤ y)
    (ha : a ≤ 2*r) (hab : a-b+w ≤ 6*r) :
    y*a - x*b + x*w ≤ 2*((y+2*x)*r) := by
  have e := combine hx hy ha hab
  rw [Int.sub_mul, Int.mul_left_comm y 2, Int.mul_left_comm x 2, Int.mul_left_comm x 6] at e
  rw [Int.add_mul, Int.mul_assoc]
  omega

/-- Charge 4r to each reversed vertical adjacency with horizontal rank 2.
    This charge fits inside the local error bound. Unit winding then forces
    at least one charged edge per vertical block in the exceptional class. -/
theorem estimate {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxy : x < y) (conn : Linked x y) (h v H V : Int → Int) {k p r : Int}
    (hp : 0 < p) (hr : 0 ≤ r) (hk : 0 ≤ k)
    (hol : ∀ t : Int, (seg h x t y - seg v y t x + k) % 4 = 0)
    (loc : LocalData x y h v H V r) (avg : Budget x y H V k p) :
    p ≤ num x y * r := by
  obtain ⟨nz, unit⟩ := rank_result hx hy conn h v (fun t => (loc t).1) k hol
  let B := fun t => if h t = 2 ∧ v t = 3 then 4*r else 0
  have bn : ∀ t, 0 ≤ B t := by intro t; unfold B; split <;> omega
  obtain ⟨t, budget⟩ := avg B ⟨(4*r).natAbs, by
    intro t
    unfold B
    split <;> omega⟩
  obtain ⟨_, base, dif, opp, rev⟩ := loc t
  have charged : H t + H (t+y) - (V t + V (t+x)) + B t ≤ 6*r := by
    unfold B
    split
    · next e => have z := rev e.1 e.2; omega
    · omega
  have x0 : 0 ≤ (x:Int) := by omega
  have xy : (x:Int) ≤ y := by omega
  have cap := coarse x0 xy base charged
  have pos := blockFloor bn y t x
  have pk := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (show 0 ≤ p by omega)
  rw [Int.one_mul] at pk
  by_cases hm : x % 4 = 3
  · rw [num, ell, if_pos hm]
    omega
  rw [num, ell, if_neg hm, show 2*(y:Int)+((x:Int)-2)=2*(y:Int)+x-2 by omega, Int.sub_mul]
  by_cases ku : k = 1
  · rcases unit ku with vv | ⟨hh, bad⟩
    · have sharp := fine x0 xy (opp (vv t)) charged
      have comp := Int.mul_le_mul_of_nonneg_right
        (show (y:Int)+2*x ≤ 2*y+x-2 by omega) hr
      rw [Int.sub_mul] at comp
      omega
    · have save : 4*r ≤ seg B y t x := by
        apply blockSaving bn
        obtain ⟨i, hi, e⟩ := bad (by omega) t
        exact ⟨i, hi, by simp [B, hh, e]⟩
      omega
  · have pk2 := Int.mul_le_mul_of_nonneg_right (show 2 ≤ k by omega) (show 0 ≤ p by omega)
    have large := Int.mul_le_mul_of_nonneg_right (show 4 ≤ 2*(y:Int)+x by omega) hr
    omega

end Four
