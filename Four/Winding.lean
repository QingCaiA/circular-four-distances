import Four.Bridge
import Four.Bezout

namespace Four

private theorem translate {P : Int → Prop} {a : Int} (h : ∀ t, P (t+a) ↔ P t)
    (t k : Int) : P (t+k*a) ↔ P t := by
  have pos (z : Int) (n : Nat) : P (z + (n:Int)*a) ↔ P z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc]
      exact (h _).trans ih
  cases k with
  | ofNat n => exact pos t n
  | negSucc n =>
    have u := pos (t + Int.negSucc n * a) (n+1)
    rw [Int.negSucc_eq, Int.natCast_succ, Int.neg_mul, Int.add_assoc,
      show -(((n:Int)+1)*a) + ((n:Int)+1)*a = 0 by omega, Int.add_zero] at u
    rw [Int.negSucc_eq, Int.neg_mul]
    exact u.symm

theorem linked {x y : Nat} (hc : Nat.gcd x y = 1) : Linked x y := by
  intro P hx hy h0 t
  obtain ⟨u, v, e⟩ := bezout hc
  have h := (translate hy _ (t*v)).mpr ((translate hx 0 (t*u)).mpr h0)
  rw [Int.zero_add, Int.mul_assoc, Int.mul_assoc, ← Int.mul_add, e, Int.mul_one] at h
  exact h

/-- The sum on a translated path differs from the original sum by
    the transverse displacement at the end minus that at the start. -/
private theorem strip {a b : Int} {f g : Int → Int}
    (curl : ∀ t, f t + g (t+a) = g t + f (t+b)) (t : Int) (n : Nat) :
    seg f a (t+b) n - seg f a t n = g (t+(n:Int)*a) - g t := by
  induction n with
  | zero => simp [seg_zero, seg_succ]
  | succ n ih =>
    rw [seg_succ, seg_succ, Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc t,
      Int.add_right_comm t b (n*a)]
    have h := curl (t + n*a)
    omega

private theorem constantDiff {x y : Nat} (conn : Linked x y)
    {f g : Int → Int} (curl : ∀ t, f t + g (t+x) = g t + f (t+y)) (t : Int) :
    seg f x t y - seg g y t x = seg f x 0 y - seg g y 0 x := by
  apply conn (fun s => seg f x s y - seg g y s x = seg f x 0 y - seg g y 0 x) _ _ rfl t
  · intro s
    have l := strip (a:=x) (b:=x) (f:=f) (g:=f) (fun _ => rfl) s y
    have r := strip (a:=y) (b:=x) (f:=g) (g:=f) (fun z => (curl z).symm) s x
    rw [Int.mul_comm (x:Int) y] at r
    omega
  · intro s
    have l := strip curl s y
    have r := strip (a:=y) (b:=y) (f:=g) (g:=g) (fun _ => rfl) s x
    rw [Int.mul_comm (x:Int) y] at r
    omega

/-- Summing the errors along a path telescopes the actual color
    differences. Its integer correction agrees with the sum of ranks
    modulo four. -/
private theorem along (p q : Int) (c : Int → Int) (t a : Int) (n : Nat) :
    ∃ k : Int, seg (fun s => err p q (c s) (c (s+a))) a t n =
        4*(c (t+(n:Int)*a)-c t) - k*p ∧
      (seg (fun s => step p q (c s) (c (s+a))) a t n - k) % 4 = 0 := by
  induction n with
  | zero => exact ⟨0, by simp [seg_zero, seg_succ], by simp [seg_zero, seg_succ]⟩
  | succ n ih =>
    obtain ⟨k, hk, hs⟩ := ih
    let z := t + (n:Int)*a
    let d := c (z+a) - c z
    refine ⟨k + (step p q (c z) (c (z+a)) + 4*(d / p)), ?_, ?_⟩
    · rw [seg_succ, hk, Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc t]
      rw [Int.add_mul, Int.add_mul, Int.mul_assoc]
      unfold err
      have h := Int.emod_add_ediv' d p
      unfold d z at *
      omega
    · rw [seg_succ]
      unfold z
      omega

private theorem atPoint (x y : Nat) (p q : Int) (c : Int → Int) (t : Int) :
    ∃ k : Int, seg (fun s => err p q (c s) (c (s+x))) x t y -
        seg (fun s => err p q (c s) (c (s+y))) y t x = k*p ∧
      (seg (fun s => step p q (c s) (c (s+x))) x t y -
        seg (fun s => step p q (c s) (c (s+y))) y t x + k) % 4 = 0 := by
  obtain ⟨a, ha, hsa⟩ := along p q c t x y
  obtain ⟨b, hb, hsb⟩ := along p q c t y x
  rw [Int.mul_comm (x:Int) y] at hb
  refine ⟨b-a, ?_, ?_⟩
  · rw [Int.sub_mul]; omega
  · omega

/-- The two paths from t to t+xy give a winding integer independent of t.
    Its sign is chosen for the difference horizontal minus vertical. -/
theorem winding {x y : Nat} (conn : Linked x y) {p q : Int} (hp : 0 < p)
    (c : Int → Int)
    (curl : ∀ t : Int, err p q (c t) (c (t+x)) + err p q (c (t+x)) (c (t+x+y)) =
      err p q (c t) (c (t+y)) + err p q (c (t+y)) (c (t+x+y))) :
    ∃ k : Int, Wind x y (fun t => err p q (c t) (c (t+x)))
        (fun t => err p q (c t) (c (t+y))) k p ∧
      ∀ t : Int, (seg (fun s => step p q (c s) (c (s+x))) x t y -
        seg (fun s => step p q (c s) (c (s+y))) y t x + k) % 4 = 0 := by
  obtain ⟨k, hk, _⟩ := atPoint x y p q c 0
  have w : Wind x y (fun t => err p q (c t) (c (t+x)))
      (fun t => err p q (c t) (c (t+y))) k p := by
    intro t
    refine (constantDiff conn (f := fun s => err p q (c s) (c (s+x)))
      (g := fun s => err p q (c s) (c (s+y))) ?_ t).trans hk
    intro z
    dsimp only
    rw [Int.add_right_comm z (y:Int) x]
    exact curl z
  refine ⟨k, w, ?_⟩
  intro t
  obtain ⟨j, hj, hmod⟩ := atPoint x y p q c t
  have eq : k = j := Int.eq_of_mul_eq_mul_right (by omega) ((w t).symm.trans hj)
  rw [eq]
  exact hmod

end Four
