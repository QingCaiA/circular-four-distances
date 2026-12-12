import Four.Exact
import Four.Exist
import Four.Unique
import Four.Cycles
import Four.Mixed

namespace Four

def Tie (x y : Nat) : Prop := x % 4 = 1 ∧ y = x+2

def Spectrum (c : Int → Int) (n : Int) : Prop :=
  0 < n ∧ ∀ d : Nat, Repeats c d ↔ n ∣ (d:Int)

noncomputable def firstPeriod (x y : Nat) : Int := modeLength x (num x y) (turns x)

private theorem turn_cases (x : Nat) : turns x = 0 ∨ turns x = 1 := by
  unfold turns
  split <;> omega

private theorem main_period {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxy : x < y) (hg : x.gcd y = 1) {c : Int → Int}
    (hc : Coloring x y (num x y) (den x y) c)
    (hf : SignedForm x y (num x y) (den x y) (turns x) c) :
    Spectrum c (firstPeriod x y) := by
  obtain ⟨hq,hp⟩ := parameters hx hy hxy
  refine ⟨?_,mode_periods (by omega) hg hp hq (turn_cases x) hc.1 hf⟩
  unfold firstPeriod modeLength
  split
  · omega
  · exact Int.mul_pos (by omega) (by omega)

private theorem second_period {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxy : x < y) (hg : x.gcd y = 1) {c : Int → Int}
    (hc : Coloring x y (num x y) (den x y) c)
    (hf : SignedForm y x (num x y) (den x y) 0 c) :
    Spectrum c (num x y) := by
  obtain ⟨hq,hp⟩ := parameters hx hy hxy
  rw [Nat.gcd_comm] at hg
  exact ⟨by omega, mode_periods (by omega) hg hp hq (.inl rfl) hc.1 hf⟩

/-- One symmetry class except at the tie, where exactly two occur.
    The period assertion is for every coloring, including a priori
    nonperiodic maps on the entire integer line. -/
theorem classification {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxy : x < y) (hg : x.gcd y = 1) (hq : 1 < den x y) :
    let p := num x y
    let q := den x y
    let n := firstPeriod x y
    ∃ a, Standard x y p q a ∧ Spectrum a n ∧
      (¬ Tie x y → ∀ c, Standard x y p q c → Equivalent p c a ∧ Spectrum c n) ∧
      (Tie x y → ∃ b, Standard x y p q b ∧ Spectrum b p ∧ ¬ Equivalent p a b ∧
        ∀ c, Standard x y p q c →
         (Equivalent p c a ∧ Spectrum c n) ∨ (Equivalent p c b ∧ Spectrum c p)) := by
  obtain ⟨⟨a,ca,fa⟩,other⟩ := realize hx hy hxy hg hq
  have hp := (parameters hx hy hxy).2
  refine ⟨a,(standard_iff hxy).mpr ca,main_period hx hy hxy hg ca fa,?_,?_⟩
  · intro nt c cc
    have col := (standard_iff hxy).mp cc
    rcases normal_form hx hy hxy hg hq col with fc | ⟨u,v,_⟩
    · exact ⟨unique_mode hg (turn_cases x) fc fa,main_period hx hy hxy hg col fc⟩
    · exact False.elim (nt ⟨u,v⟩)
  · intro tie
    obtain ⟨b,cb,fb⟩ := other tie.1 tie.2
    refine ⟨b,(standard_iff hxy).mpr cb,second_period hx hy hxy hg cb fb,
      different_modes hp hq fa fb,?_⟩
    intro c cc
    have col := (standard_iff hxy).mp cc
    rcases normal_form hx hy hxy hg hq col with fc | ⟨_,_,fc⟩
    · exact .inl ⟨unique_mode hg (turn_cases x) fc fa,main_period hx hy hxy hg col fc⟩
    · exact .inr ⟨unique_mode (by rw [Nat.gcd_comm]; exact hg) (.inl rfl) fc fb,
        second_period hx hy hxy hg col fc⟩

theorem small_case {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1) (hxy : x < y) :
    den x y = 1 ↔ x = 1 ∧ y = 3 := by
  unfold den num ell
  split <;> omega

end Four
