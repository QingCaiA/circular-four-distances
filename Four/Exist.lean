import Four.Form

namespace Four

private theorem swapAxes {x y : Nat} {p q : Int} {c : Int → Int}
    (hq : 0 < q) (hc : Coloring x y p q c) : Coloring y x p q c := by
  refine ⟨hc.1, ?_⟩
  intro t
  obtain ⟨a,b,d,z⟩ := hc.2 t
  rw [Int.add_right_comm t (y:Int) x]
  refine ⟨b,a,d,?_⟩
  have k := backwards hq z
  rw [show p-1-c (t+y)-(p-1-c (t+x)) = c (t+x)-c (t+y) by omega] at k
  unfold Sep at z ⊢
  omega

/-- An increment of 2q+1 on one axis cannot be a vertical increment
    in either orientation of the palette. -/
private theorem notVertical {x y : Nat} {p q m : Int} {c : Int → Int}
    (hq : 0 < q) (hp : p = 4*q+1)
    (hh : ∀ t : Int, (c (t+x) - c t)%p = 2*q+1) :
    ¬ SignedForm y x p q m c := by
  rintro ⟨u, hu, form⟩
  have h := hh 0
  have sep : Sep p q (c 0) (c (0+x)) := by unfold Sep; omega
  have hv := form.2.2.2.1 0
  rcases hu with rfl | rfl
  · split at hv <;> omega
  · unfold mirror at hv
    rw [backwards hq sep] at hv
    split at hv <;> omega

/-- The first mode always occurs. When x is 1 modulo four and y = x+2,
    making y horizontal instead realizes the second mode as well. -/
theorem realize {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1) (hxy : x < y)
    (hg : Nat.gcd x y = 1) (hq : 1 < den x y) :
    (∃ c, Coloring x y (num x y) (den x y) c ∧
      SignedForm x y (num x y) (den x y) (turns x) c) ∧
    (x % 4 = 1 → y = x+2 → ∃ c, Coloring x y (num x y) (den x y) c ∧
      SignedForm y x (num x y) (den x y) 0 c) := by
  obtain ⟨pos, hp⟩ := parameters hx hy hxy
  constructor
  · let s := (x:Int) - ell x
    have hs : s = 0 ∨ s = 2 := by unfold s ell; split <;> omega
    obtain ⟨c, hc, _, hh⟩ := tilted_odd (by omega) hg pos hp hs (by unfold num s; omega)
    refine ⟨c, hc, ?_⟩
    rcases normal_form hx hy hxy hg hq hc with good | ⟨_, _, wrong⟩
    · exact good
    · exact False.elim (notVertical pos hp hh wrong)
  · intro mod4 tie
    have g : Nat.gcd y x = 1 := by rw [Nat.gcd_comm, hg]
    have e : num x y = 2*(x:Int) + ((y:Int)-0) := by unfold num ell; split <;> omega
    obtain ⟨c, cy, _, hh⟩ := tilted_odd (by omega) g pos hp (.inl rfl) e
    have hc := swapAxes pos cy
    refine ⟨c, hc, ?_⟩
    rcases normal_form hx hy hxy hg hq hc with wrong | ⟨_, _, good⟩
    · exact False.elim (notVertical pos hp hh wrong)
    · exact good

end Four
