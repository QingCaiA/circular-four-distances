import Four.Form

namespace Four

def Repeats (c : Int → Int) (n : Int) : Prop := ∀ t, c (t+n) = c t

private theorem multiply_period {c : Int → Int} {n : Int}
    (h : Repeats c n) (k : Int) : Repeats c (k*n) := by
  have e (i : Nat) : Repeats c (i*n) := by
    induction i with
    | zero => simp [Repeats]
    | succ i ih =>
      intro t
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc, h, ih]
  cases k with
  | ofNat i => exact e i
  | negSucc i =>
    intro t
    rw [Int.negSucc_eq, Int.neg_mul]
    have z := e (i+1) (t + -(((i:Int)+1)*n))
    rw [Int.natCast_succ, Int.add_assoc, show -(((i:Int)+1)*n) + ((i:Int)+1)*n = 0 by omega, Int.add_zero] at z
    exact z.symm

private theorem repeat_of_dvd {c : Int → Int} {n d : Int}
    (h : Repeats c n) (hd : n ∣ d) : Repeats c d := by
  obtain ⟨k,rfl⟩ := hd
  rw [Int.mul_comm]
  exact multiply_period h k

theorem step_cycle {c : Int → Int} {p a b : Int} (hp : 0 < p)
    (range : ∀ t, 0 ≤ c t ∧ c t < p)
    (step : ∀ t : Int, (c (t+a)-c t)%p = b) : Repeats c (a*p) := by
  intro t
  have e (i : Nat) : (c (t+a*i)-c t)%p = (b*i)%p := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Int.natCast_succ, Int.mul_add, Int.mul_one, ← Int.add_assoc,
        show c (t+a*i+a) - c t = (c (t+a*i)-c t) + (c (t+a*i+a)-c (t+a*i)) by omega,
        Int.add_emod, ih, step, Int.emod_add_emod, Int.mul_add, Int.mul_one]
  have w := e p.toNat
  rw [Int.toNat_of_nonneg (by omega), Int.mul_emod_left] at w
  have u := range (t+a*p)
  have v := range t
  by_cases z : 0 ≤ c (t+a*p)-c t
  · rw [Int.emod_eq_of_lt z (by omega)] at w
    omega
  · rw [← Int.add_emod_self, Int.emod_eq_of_lt (by omega) (by omega)] at w
    omega

private theorem no_marks {v : Int → Int} {a t : Int} {n : Nat} (hn : 0 < n)
    (h : seg (reverseMark v) a t n = 0) : v t ≠ 3 := by
  intro e
  have u (j : Nat) : 1 ≤ seg (reverseMark v) a t (j+1) := by
    induction j with
    | zero => simp [seg_zero, seg_succ,reverseMark,e]
    | succ j ih =>
      rw [seg_succ]
      unfold reverseMark at *
      split <;> omega
  have z := u (n-1)
  rw [show n-1+1=n by omega,h] at z
  omega

noncomputable def modeLength (x : Nat) (p m : Int) : Int := if m = 0 then p else (x:Int)*p

/-- Every coloring in this mode has exactly the indicated periods. -/
theorem mode_periods {x y : Nat} {p q m : Int} {c : Int → Int}
    (hx : 0 < x) (hg : x.gcd y = 1) (hp : p = 4*q+1) (hq : 0 < q)
    (hm : m = 0 ∨ m = 1) (range : ∀ t, 0 ≤ c t ∧ c t < p)
    (hc : SignedForm x y p q m c) (d : Nat) :
    Repeats c d ↔ modeLength x p m ∣ (d:Int) := by
  obtain ⟨u,hu,h,_,_,v,s⟩ := hc
  have ru : ∀ t, 0 ≤ u t ∧ u t < p := by
    intro t
    rcases hu with rfl | rfl
    · exact range t
    · have := range t
      unfold mirror
      omega
  have eq : Repeats c d ↔ Repeats u d := by
    rcases hu with rfl | rfl
    · rfl
    · unfold Repeats mirror
      exact ⟨fun z t => by rw [z], fun z t => by have := z t; omega⟩
  rw [eq]
  have a := step_cycle (show 0 < p by omega) ru h
  rcases hm with rfl | rfl
  · rw [modeLength, if_pos rfl]
    refine ⟨numerator_period hp u h d, fun div => repeat_of_dvd ?_ div⟩
    have w (t : Int) : (u (t+y)-u t)%p = q := by
      rw [v, if_neg (no_marks hx (s t))]
    have b := step_cycle (show 0 < p by omega) ru w
    obtain ⟨i,j,ij⟩ := bezout hg
    have e : i*((x:Int)*p) + j*((y:Int)*p) = p := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, ← Int.add_mul, ij, Int.one_mul]
    intro t
    have aa := multiply_period a i t
    have bb := multiply_period b j (t+i*((x:Int)*p))
    rw [Int.add_assoc,e] at bb
    exact bb.trans aa
  · rw [modeLength, if_neg (show (1:Int) ≠ 0 by decide)]
    refine ⟨fun per => horizontal_period hp u h d per ?_, repeat_of_dvd a⟩
    apply mark_period s
    intro t
    unfold ranks
    rw [Int.add_right_comm t (d:Int) y, per, per]

theorem distinct4 {c : Int → Int} (hc : Coloring 1 3 5 1 c) (t : Int) :
    c t ≠ c (t+1) ∧ c t ≠ c (t+2) ∧ c t ≠ c (t+3) ∧ c t ≠ c (t+4) := by
  have f {a b : Int} (s : Sep 5 1 a b) : a ≠ b := by unfold Sep at s; omega
  have e := (hc.2 (t-1)).2.2.2
  rw [show t-1+↑(1:Nat) = t by omega, show t-1+↑(3:Nat)=t+2 by omega] at e
  have k := f (hc.2 t).2.2.1
  rw [show t+↑(1:Nat)+↑(3:Nat)=t+4 by omega] at k
  exact ⟨f (hc.2 t).1, f e, f (hc.2 t).2.1, k⟩

theorem six {a b c d e f : Int}
    (ha : 0 ≤ a ∧ a < 5) (hb : 0 ≤ b ∧ b < 5) (hc : 0 ≤ c ∧ c < 5)
    (hd : 0 ≤ d ∧ d < 5) (he : 0 ≤ e ∧ e < 5) (hf : 0 ≤ f ∧ f < 5)
    (u : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e)
    (v : b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f)
    (w : c ≠ d ∧ c ≠ e ∧ c ≠ f)
    (z : d ≠ e ∧ d ≠ f) (r : e ≠ f) : a = f := by
  omega

theorem five_periods {c : Int → Int} (hc : Coloring 1 3 5 1 c) (d : Nat) :
    Repeats c d ↔ (5:Int) ∣ (d:Int) := by
  have h5 : Repeats c 5 := by
    intro t
    symm
    apply six (hc.1 t) (hc.1 (t+1)) (hc.1 (t+2)) (hc.1 (t+3)) (hc.1 (t+4)) (hc.1 (t+5))
    · exact distinct4 hc t
    · simpa only [Int.add_assoc, Int.reduceAdd] using distinct4 hc (t+1)
    · have h := distinct4 hc (t+2)
      simpa only [Int.add_assoc, Int.reduceAdd] using And.intro h.1 (And.intro h.2.1 h.2.2.1)
    · have h := distinct4 hc (t+3)
      simpa only [Int.add_assoc, Int.reduceAdd] using And.intro h.1 h.2.1
    · simpa only [Int.add_assoc, Int.reduceAdd] using (distinct4 hc (t+4)).1
  refine ⟨?_,repeat_of_dvd h5⟩
  intro per
  have e := multiply_period h5 ((d:Int)/5) ((d:Int)%5)
  rw [Int.emod_add_ediv'] at e
  have g := per 0
  rw [Int.zero_add] at g
  have z := distinct4 hc 0
  simp only [Int.zero_add] at z
  have : (d:Int)%5 = 0 ∨ (d:Int)%5 = 1 ∨ (d:Int)%5 = 2 ∨
      (d:Int)%5 = 3 ∨ (d:Int)%5 = 4 := by omega
  rcases this with a|a|a|a|a <;> rw [a] at e <;> omega

end Four
