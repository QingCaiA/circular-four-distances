import Four.Form

namespace Four

/-- Translate the integer line and rotate or reflect the circular palette. -/
def Equivalent (p : Int) (c d : Int → Int) : Prop :=
  ∃ s k : Int, (∀ t, (c t - d (t+s))%p = k) ∨ (∀ t, (c t + d (t+s))%p = k)

private theorem rectangle {p a b c d : Int}
    (e : (a-b)%p = (c-d)%p) : (a-c)%p = (b-d)%p := by
  rw [show a-c=(a-b)+(b-c) by omega, show b-d=(c-d)+(b-c) by omega,
    Int.add_emod, e, ← Int.add_emod]

private theorem noReverse {v : Int → Int} {a t : Int} {n : Nat} (h : 0 < n)
    (e : seg (reverseMark v) a t n = 0) : v t ≠ 3 := by
  intro q
  have z : 1 ≤ seg (reverseMark v) a t n := by
    clear e
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases m : n = 0
      · subst n
        simp [seg_zero, seg_succ, reverseMark, q]
      have y := ih (by omega)
      rw [seg_succ]
      have g : 0 ≤ reverseMark v (t+n*a) := by unfold reverseMark; split <;> omega
      omega
  omega

/-- The two oriented increment fields coincide after translating their
vertical patterns. Connectivity then determines the offset in the palette. -/
private theorem orientedUnique {x y : Nat} {p q m : Int} {c d : Int → Int}
    (conn : Linked x y) (hm : m=0 ∨ m=1)
    (hc : Form x y p q m c) (hd : Form x y p q m d) :
    ∃ s k : Int, ∀ t, (c t - d (t+s))%p = k := by
  obtain ⟨ch, cx, cs, cv, co⟩ := hc
  obtain ⟨dh, dx, ds, dv, do'⟩ := hd
  have shift : ∃ s : Int, ∀ t, ranks p q c y t = ranks p q d y (t+s) := by
    rcases hm with rfl | rfl
    · have hx : 0 < x := by
        by_cases h : x = 0
        · have e := ch 0
          simp [h] at e
          omega
        · omega
      refine ⟨0, ?_⟩
      intro t
      rw [Int.add_zero]
      exact ((cs t).resolve_right (noReverse hx (co t))).trans
        ((ds t).resolve_right (noReverse hx (do' t))).symm
    · exact align conn _ _ cx dx cs ds co do'
  obtain ⟨s, e⟩ := shift
  let k := (c 0 - d (0+s))%p
  refine ⟨s, k, ?_⟩
  apply conn (fun t => (c t - d (t+s))%p = k)
  · intro t
    have z := rectangle ((ch t).trans (dh (t+s)).symm)
    rw [Int.add_right_comm t (x:Int) s, z]
  · intro t
    have r := cv t
    rw [e] at r
    have z := rectangle (r.trans (dv (t+s)).symm)
    rw [Int.add_right_comm t (y:Int) s, z]
  · rfl

/-- A fixed choice of opposite axis and either zero or one reverse step
per block gives at most one class under translations and palette isometries. -/
theorem unique_mode {x y : Nat} {p q m : Int} {c d : Int → Int}
    (hg : Nat.gcd x y = 1) (hm : m=0 ∨ m=1)
    (hc : SignedForm x y p q m c) (hd : SignedForm x y p q m d) :
    Equivalent p c d := by
  obtain ⟨u, hu, hc'⟩ := hc
  obtain ⟨w, hw, hd'⟩ := hd
  obtain ⟨s,k,e⟩ := orientedUnique (linked hg) hm hc' hd'
  rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
  · exact ⟨s,k,.inl e⟩
  · refine ⟨s, (k+(p-1))%p, .inr ?_⟩
    intro t
    rw [show u t + d (t+s) = (u t - mirror p d (t+s)) + (p-1) by unfold mirror; omega,
      Int.add_emod, e, Int.add_emod_emod]
  · refine ⟨s, ((p-1)-k)%p, .inr ?_⟩
    intro t
    rw [show c t + w (t+s) = (p-1) - (mirror p c t - w (t+s)) by unfold mirror; omega,
      Int.sub_emod, e, Int.emod_sub_emod]
  · refine ⟨s, (0-k)%p, .inl ?_⟩
    intro t
    rw [show c t - d (t+s) = 0 - (mirror p c t - mirror p d (t+s)) by unfold mirror; omega,
      Int.sub_emod, e, Int.emod_sub_emod]



private theorem flipDelta {a b p r : Int} (hr : 0 < r) (hrp : r < p)
    (e : (a-b)%p = r ∨ (a-b)%p = p-r) :
    (b-a)%p = r ∨ (b-a)%p = p-r := by
  rw [show b-a = -(a-b) by omega, Int.neg_emod]
  split
  · next h => have := Int.emod_eq_zero_of_dvd h; omega
  · omega

private theorem front {x y : Nat} {p q m : Int} {c : Int → Int}
    (hp : p = 4*q+1) (hq : 1 < q) (hc : SignedForm x y p q m c)
    (t : Int) : (c (t+x)-c t)%p = 2*q+1 ∨ (c (t+x)-c t)%p = p-(2*q+1) := by
  obtain ⟨u, hu, h⟩ := hc
  have e := h.1 t
  rcases hu with rfl | rfl
  · exact .inl e
  · unfold mirror at e
    rw [show p-1-c (t+x)-(p-1-c t) = c t-c (t+x) by omega] at e
    exact flipDelta (by omega) (by omega) (.inl e)

private theorem side {x y : Nat} {p q m : Int} {c : Int → Int}
    (hp : p = 4*q+1) (hq : 1 < q) (hc : SignedForm x y p q m c)
    (t : Int) : (c (t+y)-c t)%p = q ∨ (c (t+y)-c t)%p = p-q := by
  obtain ⟨u, hu, h⟩ := hc
  have e : (u (t+y)-u t)%p = q ∨ (u (t+y)-u t)%p = p-q := by
    rw [h.2.2.2.1]
    split <;> omega
  rcases hu with rfl | rfl
  · exact e
  · unfold mirror at e
    rw [show p-1-c (t+y)-(p-1-c t) = c t-c (t+y) by omega] at e
    exact flipDelta (by omega) (by omega) e

/-- The two possible opposite axes give genuinely different classes.
The circular lengths across an x-edge distinguish them. -/
theorem different_modes {x y : Nat} {p q m n : Int} {c d : Int → Int}
    (hp : p = 4*q+1) (hq : 1 < q)
    (hc : SignedForm x y p q m c) (hd : SignedForm y x p q n d) :
    ¬ Equivalent p c d := by
  rintro ⟨s,k,e⟩
  have f := front hp hq hc 0
  have g := side hp hq hd (0+s)
  have z := flipDelta (by omega : 0 < q) (by omega : q < p) g
  have h : 0+(x:Int)+s = 0+s+x := by omega
  rcases e with e | e
  · have u := rectangle ((e (0+x)).trans (e 0).symm)
    rw [h] at u
    omega
  · have u := (e (0+x)).trans (e 0).symm
    rw [h, show c (0+x)+d (0+s+x)=c (0+x)-(-d (0+s+x)) by omega,
      show c 0+d (0+s)=c 0-(-d (0+s)) by omega] at u
    have w := rectangle u
    rw [show -d (0+s+x)-(-d (0+s))=d (0+s)-d (0+s+x) by omega] at w
    omega

end Four
