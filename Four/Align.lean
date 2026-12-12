import Four.Rigidity

namespace Four

private theorem existsReverse {v : Int → Int} {n : Nat} {a t : Int}
    (e : seg (reverseMark v) a t n = 1) : ∃ u, v u = 3 := by
  induction n with
  | zero => simp [seg_zero, seg_succ] at e
  | succ n ih =>
    by_cases h : v (t+n*a) = 3
    · exact ⟨_, h⟩
    · apply ih
      simpa [seg_zero, seg_succ, reverseMark, h] using e

/-- A block beginning at a reversal has no further reversals before its end. -/
private theorem afterReverse {v : Int → Int} {n : Nat} {a t : Int}
    (start : v t = 3) (hn : 0 < n) :
    1 ≤ seg (reverseMark v) a t n ∧
    (seg (reverseMark v) a t n = 1 →
      ∀ i : Nat, 0 < i → i < n → v (t+i*a) ≠ 3) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n = 0
    · subst n
      constructor
      · simp [seg_zero, seg_succ, reverseMark, start]
      · intros; omega
    obtain ⟨lo, uniq⟩ := ih (by omega)
    have pos : 0 ≤ reverseMark v (t+n*a) := by unfold reverseMark; split <;> omega
    rw [seg_succ]
    refine ⟨by omega, ?_⟩
    intro he i hi hn'
    by_cases u : i = n
    · subst i
      intro w
      have w' : reverseMark v (t+n*a) = 1 := by simp [reverseMark, w]
      omega
    · exact uniq (by omega) i hi (by omega)

private theorem repeatX {x : Nat} {v : Int → Int}
    (vx : ∀ t : Int, v (t+x) = v t)
    (t : Int) (y : Nat) : v (t + x*(y:Int)) = v t := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Int.natCast_succ, Int.mul_add, Int.mul_one, ← Int.add_assoc, vx, ih]

/-- Align one reversed edge of each pattern. The next x−1 vertical edges
are then forward in both. Horizontal periodicity lets the entire aligned
block be rotated, and connectivity carries agreement to every integer. -/
theorem align {x y : Nat} (conn : Linked x y) (v w : Int → Int)
    (vx : ∀ t : Int, v (t+x) = v t) (wx : ∀ t : Int, w (t+x) = w t)
    (vs : ∀ t, v t = 1 ∨ v t = 3) (ws : ∀ t, w t = 1 ∨ w t = 3)
    (vo : ∀ t : Int, seg (reverseMark v) y t x = 1)
    (wo : ∀ t : Int, seg (reverseMark w) y t x = 1) :
    ∃ s : Int, ∀ t, v t = w (t+s) := by
  have xpos : 0 < x := by
    by_cases h : x = 0
    · have e := vo 0
      simp [h, seg_zero, seg_succ] at e
    · omega
  obtain ⟨u, vu⟩ := existsReverse (vo 0)
  obtain ⟨z, wz⟩ := existsReverse (wo 0)
  let P := fun t : Int => ∀ i : Nat, i < x → v (u+t+i*y) = w (z+t+i*y)
  have p0 : P 0 := by
    intro i hi
    simp only [Int.add_zero]
    by_cases e : i = 0
    · simp [e, vu, wz]
    have f := (afterReverse (a:=y) vu xpos).2 (vo u) i (by omega) hi
    have g := (afterReverse (a:=y) wz xpos).2 (wo z) i (by omega) hi
    exact ((vs _).resolve_right f).trans ((ws _).resolve_right g).symm
  have px : ∀ t : Int, P (t+x) ↔ P t := by
    intro t
    unfold P
    simp only [← Int.add_assoc, Int.add_right_comm (u+t) (x:Int),
      Int.add_right_comm (z+t) (x:Int), vx, wx]
  have py : ∀ t : Int, P (t+y) ↔ P t := by
    intro t
    have step (b : Int) (i : Nat) :
        b+(t+y)+i*y = b+t+((i+1:Nat):Int)*y := by
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      omega
    constructor
    · intro e i hi
      by_cases j : i = 0
      · have q := e (x-1) (by omega)
        rw [step, step, show x-1+1=x by omega, repeatX vx, repeatX wx] at q
        simpa [j] using q
      · have q := e (i-1) (by omega)
        rw [step, step, show i-1+1=i by omega] at q
        exact q
    · intro e i hi
      rw [step, step]
      by_cases j : i+1=x
      · rw [j, repeatX vx, repeatX wx]
        simpa using e 0 xpos
      · exact e (i+1) (by omega)
  refine ⟨z-u, ?_⟩
  intro t
  have eq := conn P px py p0 (t-u) 0 xpos
  simp only [Int.natCast_zero, Int.zero_mul, Int.add_zero] at eq
  rwa [show u + (t-u) = t by omega, show z + (t-u) = t + (z-u) by omega] at eq

end Four
