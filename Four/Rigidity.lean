import Four.Estimate

namespace Four

/-- Count the reverse vertical adjacencies. -/
noncomputable def reverseMark (v : Int → Int) (t : Int) : Int := if v t = 3 then 1 else 0

private theorem moveSteps (f : Int → Int) (d : Nat) (per : ∀ t : Int, f (t+d) = f t)
    (t : Int) (n : Nat) : f (t + d*(n:Int)) = f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one, ← Int.add_assoc, per, ih]

private theorem parallel (f : Int → Int) (d : Nat) (per : ∀ t : Int, f (t+d) = f t)
    (a t : Int) (n : Nat) : seg f a (t+d) n = seg f a t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [seg_succ, seg_succ, ih, Int.add_right_comm t (d:Int) (n*a), per]

private theorem rotate (f : Int → Int) (a t : Int) (n : Nat) :
    seg f a (t+a) n + f t = seg f a t n + f (t+n*a) := by
  induction n with
  | zero => simp [seg_zero, seg_succ]
  | succ n ih =>
    rw [seg_succ, seg_succ, Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc t,
      Int.add_right_comm t a (n*a)]
    omega

private theorem invariant (f : Int → Int) (d : Nat) (per : ∀ t : Int, f (t+d) = f t)
    (y : Nat) (t : Int) : seg f y (t+y) d = seg f y t d := by
  have r := rotate f y t d
  rw [moveSteps f d per t y] at r
  omega

private theorem constantAlong (f : Int → Int) (a : Int) (e : ∀ t, f (t+a) = f t)
    (t : Int) (n : Nat) : seg f a t n = (n:Int)*f t := by
  have same : ∀ i : Nat, f (t + i*a) = f t := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc, e, ih]
  induction n with
  | zero => simp [seg_zero, seg_succ]
  | succ n ih => rw [seg_succ, same, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

private theorem swapBlocks (f : Int → Int) (a t : Int) (m n : Nat) :
    seg (fun s => seg f a s n) a t m = seg (fun s => seg f a s m) a t n := by
  induction m with
  | zero =>
    rw [constantAlong (fun s => seg f a s 0) a (by intros; rfl)]
    simp [seg_zero, seg_succ]
  | succ m ih =>
    rw [seg_succ, ih]
    clear ih
    induction n with
    | zero => simp [seg_zero, seg_succ]
    | succ n ih =>
      simp only [seg_zero, seg_succ] at ih ⊢
      rw [Int.add_right_comm t (m*a) (n*a)]
      omega

/-- A single mark in every x-step block forces x to divide any period.
    Count an x-by-d array of consecutive marks in both orders. -/
theorem mark_period {x y : Nat} {v : Int → Int}
    (once : ∀ t : Int, seg (reverseMark v) y t x = 1)
    (d : Nat) (per : ∀ t : Int, v (t+d) = v t) : x ∣ d := by
  have w := swapBlocks (reverseMark v) y 0 d x
  rw [constantAlong (fun t => seg (reverseMark v) y t x) y (fun t => by simp [once]),
      constantAlong (fun t => seg (reverseMark v) y t d) y
        (invariant (reverseMark v) d (fun t => by simp [reverseMark, per]) y),
      once 0, Int.mul_one] at w
  exact Int.ofNat_dvd.mp ⟨_, w⟩


private theorem boundCharge {x y a b w c : Int} (hx : 0 ≤ x) (hy : x ≤ y)
    (ha : a ≤ c) (hab : a-b+w ≤ 6) :
    y*a - x*b + x*w ≤ (y-x)*c + x*6 := by
  have u := Int.mul_le_mul_of_nonneg_left ha (show 0 ≤ y-x by omega)
  have v := Int.mul_le_mul_of_nonneg_left hab hx
  rw [Int.sub_mul] at u
  rw [Int.mul_add, Int.mul_sub] at v
  omega

private theorem nonnegCharge (B : Int → Int) (pos : ∀ t, 0 ≤ B t)
    (a t : Int) (n : Nat) : 0 ≤ seg B a t n := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_nonneg ih (pos _)

private theorem sumCharge (B : Int → Int) (v : Int → Int)
    (eq : ∀ t, B t = 4 * reverseMark v t)
    (a t : Int) (n : Nat) : seg B a t n = 4 * seg (reverseMark v) a t n := by
  induction n with
  | zero => simp [seg_zero, seg_succ]
  | succ n ih => rw [seg_succ, seg_succ, ih, eq, Int.mul_add]

private theorem sumRanks (v : Int → Int) (e : ∀ t, v t = 1 ∨ v t = 3)
    (a t : Int) (n : Nat) :
    seg v a t n = (n:Int) + 2 * seg (reverseMark v) a t n := by
  induction n with
  | zero => simp [seg_zero, seg_succ]
  | succ n ih =>
    rw [seg_succ, seg_succ, ih]
    have w : v (t+n*a) = 1 + 2 * reverseMark v (t+n*a) := by
      have ee := e (t+n*a)
      unfold reverseMark
      split <;> omega
    omega

/-- At the reduced optimal pair, horizontal opposites force zero or one
    reversal per vertical block. The other axis can only occur in a tie. -/
theorem rigidity {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxy : x < y) (conn : Linked x y) (h v H V : Int → Int) {k : Int}
    (hk : 0 ≤ k) (hol : ∀ t : Int, (seg h x t y - seg v y t x + k) % 4 = 0)
    (loc : LocalData x y h v H V 1) (avg : Budget x y H V k (num x y)) :
    k = 1 ∧ ((x % 4 = 1 ∧ y = x+2 ∧ ∀ t, v t = 2) ∨
      ((∀ t, h t = 2) ∧ (∀ t : Int, seg (reverseMark v) y t x = if x % 4 = 3 then 0 else 1))) := by
  obtain ⟨nz, unit⟩ := rank_result hx hy conn h v (fun t => (loc t).1) k hol
  let B := fun t => if h t = 2 then 4 * reverseMark v t else 0
  have bn : ∀ t, 0 ≤ B t := by
    intro t
    unfold B reverseMark
    split
    · split <;> omega
    · omega
  obtain ⟨t, budget⟩ := avg B ⟨4, by
    intro t
    unfold B reverseMark
    split
    · split <;> omega
    · omega⟩
  obtain ⟨_, base, dif, opp, rev⟩ := loc t
  have charged : H t + H (t+y) - (V t + V (t+x)) + B t ≤ 6 := by
    unfold B reverseMark
    split
    · next eh =>
      split
      · next ev => have z := rev eh ev; omega
      · omega
    · omega
  have x0 : 0 ≤ (x:Int) := by omega
  have xy : (x:Int) ≤ y := by omega
  have cap := boundCharge x0 xy base charged
  have pos := nonnegCharge B bn y t x
  have val : 2*(y:Int)+x-2 ≤ num x y := by
    unfold num ell
    split <;> omega
  have cls : x % 4 = 3 → num x y = 2*(y:Int)+x := by
    intro hx3
    simp [num, ell, hx3]
  have ku : k = 1 := by
    by_cases e : k = 1
    · exact e
    have z := Int.mul_le_mul_of_nonneg_right (show 2 ≤ k by omega) (show 0 ≤ num x y by omega)
    omega
  rw [ku, Int.one_mul] at budget
  rcases unit ku with vv | ⟨hh, _⟩
  · have sharp := boundCharge x0 xy (opp (vv t)) charged
    exact ⟨ku, .inl ⟨by omega, by omega, vv⟩⟩
  have vert : ∀ s, v s = 1 ∨ v s = 3 := by
    intro s
    have w := (loc s).1
    have z := hh s
    unfold Pattern at w
    omega
  have per : ∀ s : Int, v (s+x) = v s := by
    intro s
    have w := (loc s).1
    have z := hh s
    unfold Pattern at w
    omega
  have low : seg (reverseMark v) y t x = if x % 4 = 3 then 0 else 1 := by
    have u := hol t
    have c := sumCharge B v (fun s => by simp [B, hh]) y t x
    have m := nonnegCharge (reverseMark v)
      (by intro s; unfold reverseMark; split <;> omega) y t x
    rw [constantAlong h x (fun s => by simp [hh]), hh, sumRanks v vert] at u
    split <;> omega
  have pp : ∀ s : Int, reverseMark v (s+x) = reverseMark v s := by
    intro s
    simp [reverseMark, per]
  have every : ∀ s : Int, seg (reverseMark v) y s x = if x % 4 = 3 then 0 else 1 := by
    have same : ∀ s : Int, seg (reverseMark v) y s x = seg (reverseMark v) y 0 x := by
      apply conn (fun s => seg (reverseMark v) y s x = seg (reverseMark v) y 0 x)
      · intro s
        rw [parallel (reverseMark v) x pp]
      · intro s
        rw [invariant (reverseMark v) x pp]
      · rfl
    exact fun s => (same s).trans ((same t).symm.trans low)
  exact ⟨ku, .inr ⟨hh, every⟩⟩

end Four
