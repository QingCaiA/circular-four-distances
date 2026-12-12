import Four.Form

namespace Four

private theorem iterLeft {f : Int → Int} {a : Int}
    (left : ∀ t, f (t+a) ≤ f t) (t : Int) (n : Nat) :
    f (t + (n:Int)*a) ≤ f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc]
    exact Int.le_trans (left _) ih

private theorem iterUp {f : Int → Int} {a : Int}
    (up : ∀ t, f t ≤ f (t+a)) (t : Int) (n : Nat) :
    f t ≤ f (t + (n:Int)*a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc]
    exact Int.le_trans ih (up _)

private theorem backwardsPeriod {v : Int → Int} {a : Int}
    (per : ∀ t, v (t+a) = v t) (t m : Int) (hm : 0 ≤ m) :
    v (t - m*a) = v t := by
  have l := iterLeft (f:=v) (a:=a) (fun s => by simp [per]) (t-m*a) m.toNat
  have u := iterUp (f:=v) (a:=a) (fun s => by simp [per]) (t-m*a) m.toNat
  rw [Int.toNat_of_nonneg hm, Int.sub_add_cancel] at l u
  exact Int.le_antisymm u l

/-- Along the increasing path, subtract one horizontal step at each
reversed vertical edge. Horizontal periodicity of the marks lets us count
the reversals on the original vertical path instead. -/
private theorem stair {x y : Nat} (f v : Int → Int)
    (per : ∀ t : Int, v (t+x) = v t)
    (up : ∀ t : Int, f t ≤ f (t+y - reverseMark v t * x)) (t : Int) (n : Nat) :
    0 ≤ seg (reverseMark v) y t n ∧
    f t ≤ f (t + n*y - seg (reverseMark v) y t n * x) := by
  induction n with
  | zero => simp [seg_zero, seg_succ]
  | succ n ih =>
    have z := up (t + n*y - seg (reverseMark v) y t n * x)
    have e : reverseMark v (t + n*y - seg (reverseMark v) y t n * x) =
        reverseMark v (t + n*y) := by
      exact backwardsPeriod (v:=reverseMark v) (a:=x)
        (fun s => by simp [reverseMark, per]) _ _ ih.1
    rw [e] at z
    have pos : 0 ≤ reverseMark v (t+n*y) := by unfold reverseMark; split <;> omega
    rw [seg_succ]
    refine ⟨Int.add_nonneg ih.1 pos, Int.le_trans ih.2 ?_⟩
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_mul]
    rw [show t + (n*y + (y:Int)) -
           (seg (reverseMark v) y t n * x + reverseMark v (t+n*y)*x) =
           t + n*y - seg (reverseMark v) y t n * x + y - reverseMark v (t+n*y)*x by omega]
    exact z

/-- One full block of x vertical moves gains at least one horizontal
step. The two monotonicity inequalities force equality along x, then y. -/
theorem slack_constant {x y : Nat} (hx : 0 < x) (hy : 2 ≤ y) (conn : Linked x y)
    (f v : Int → Int) (per : ∀ t : Int, v (t+x) = v t)
    (mark : ∀ t : Int, seg (reverseMark v) y t x ≤ 1)
    (left : ∀ t : Int, f (t+x) ≤ f t)
    (up : ∀ t : Int, f t ≤ f (t+y - reverseMark v t * x)) : ∀ t, f t = f 0 := by
  have fx (t : Int) : f (t+x) = f t := by
    have e := (stair (x:=x) (y:=y) f v per up t x).2
    let m := (y:Int) - seg (reverseMark v) y t x - 1
    have hm : 0 ≤ m := by unfold m; have := mark t; omega
    have b := iterLeft left (t+x) m.toNat
    rw [Int.toNat_of_nonneg hm] at b
    have p : t+x+m*x = t+(x:Int)*y-seg (reverseMark v) y t x * x := by
      unfold m
      rw [Int.sub_mul, Int.sub_mul, Int.one_mul, Int.mul_comm (y:Int) (x:Int)]
      omega
    rw [p] at b
    exact Int.le_antisymm (left t) (Int.le_trans e b)
  have rise (t : Int) : f t ≤ f (t+y) := by
    have e := up t
    rw [backwardsPeriod fx _ _ (by unfold reverseMark; split <;> omega)] at e
    exact e
  have fy (t : Int) : f (t+y) = f t := by
    have u := iterUp rise (t+y) (x-1)
    have b := iterLeft left t y
    rw [show ((x-1:Nat):Int) = (x:Int)-1 by omega, Int.sub_mul, Int.one_mul,
        show t+y+((x:Int)*y-y) = t+(y:Int)*x by rw [Int.mul_comm (x:Int) (y:Int)]; omega] at u
    exact Int.le_antisymm (Int.le_trans u b) (rise t)
  exact conn (fun t => f t = f 0) (fun t => by simp only [fx]) (fun t => by simp only [fy]) rfl

end Four
