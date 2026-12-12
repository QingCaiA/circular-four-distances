import Four.Oriented
import Four.Saturation
import Four.Tight
import Four.Align
import Four.Period
import Four.Upper

namespace Four

/-- The oriented form. m counts reverse steps in each vertical block. -/
def Form (x y : Nat) (p q m : Int) (c : Int → Int) : Prop :=
  (∀ t : Int, (c (t+x)-c t)%p = 2*q+1) ∧
  (∀ t : Int, ranks p q c y (t+x) = ranks p q c y t) ∧
  (∀ t, ranks p q c y t = 1 ∨ ranks p q c y t = 3) ∧
  (∀ t : Int, (c (t+y)-c t)%p = if ranks p q c y t = 3 then p-q else q) ∧
  (∀ t : Int, seg (reverseMark (ranks p q c y)) y t x = m)

noncomputable def turns (x : Nat) : Int := if x % 4 = 3 then 0 else 1

def SignedForm (x y : Nat) (p q m : Int) (c : Int → Int) : Prop :=
  ∃ u, (u = c ∨ u = mirror p c) ∧ Form x y p q m u

private theorem vertical {p q a b c d : Int} (hq : 1 < q) (hp : p = 4*q+1)
    (cl : Clique p q a b c d) (h : (b-a)%p = 2*q+1) (j : (d-c)%p = 2*q+1)
    (v : step p q a c = 1 ∨ step p q a c = 3) :
    (c-a)%p = if step p q a c = 3 then p-q else q := by
  have vc := (rank_range (r:=1) (by omega) hp (by omega) hq cl).2
  have bc := cl.2.2.2.1
  have ad := cl.2.2.1
  unfold Sep at bc ad
  rcases v with e | e
  · rw [e] at vc ⊢
    have eq : (d-a)%p = ((c-a)%p + (d-c)%p)%p := by
      rw [← Int.add_emod, show c-a+(d-c)=d-a by omega]
    rw [j, Int.emod_eq_of_lt (a:=(c-a)%p+(2*q+1)) (by omega) (by omega)] at eq
    rw [if_neg (show (1:Int) ≠ 3 by decide)]
    omega
  · rw [e] at vc ⊢
    have eq : (c-b)%p = ((c-a)%p - (b-a)%p)%p := by
      rw [← Int.sub_emod, show c-a-(b-a)=c-b by omega]
    rw [h, Int.emod_eq_of_lt (a:=(c-a)%p-(2*q+1)) (by omega) (by omega)] at eq
    rw [if_pos rfl]
    omega

private theorem flat_sum {f : Int → Int} (h : ∀ t, f t = 2) (a t : Int) (n : Nat) :
    seg f a t n = 2 * (n:Int) := by
  induction n with
  | zero => simp [seg_zero, seg_succ]
  | succ n ih => rw [seg_succ, h]; omega

private theorem counted {f v : Int → Int} (h : ∀ t, f t = 2 * reverseMark v t - 1)
    (a t : Int) (n : Nat) : seg f a t n = 2 * seg (reverseMark v) a t n - (n:Int) := by
  induction n with
  | zero => simp [seg_zero, seg_succ]
  | succ n ih => rw [seg_succ, seg_succ, h]; omega

private theorem extract {x y : Nat} {p q m : Int} {c : Int → Int}
    (hy : 2 ≤ y) (hq : 1 < q) (hp : p = 4*q+1) (hm : p = 2*(y:Int)+x-2*m)
    (hm1 : m ≤ 1) (hc : Coloring x y p q c)
    (w : Wind x y (errors p q c x) (errors p q c y) 1 p)
    (h : ∀ t, ranks p q c x t = 2) : Form x y p q m c := by
  have data (t : Int) := tight hq hp (square hc t) (h t)
  have e := saturated hy (by omega) w (fun t => (data t).1) (fun t => (data t).2.2)
  have a (t : Int) := (data t).2.1 (e t)
  have signs (t : Int) : ranks p q c y (t+x) = ranks p q c y t ∧
      (ranks p q c y t = 1 ∨ ranks p q c y t = 3) := by
    have pat := (local_bounds (r:=1) (by omega) hp (by omega) hq (square hc t)).1
    have j := h t
    unfold ranks at j ⊢
    unfold Pattern at pat
    omega
  have b (t : Int) : (c (t+y)-c t)%p = if ranks p q c y t = 3 then p-q else q := by
    apply vertical hq hp (square hc t) (a t) _ (signs t).2
    rw [Int.add_right_comm t (x:Int) y]
    exact a (t+y)
  refine ⟨a, fun t => (signs t).1, fun t => (signs t).2, b, ?_⟩
  have ev (t : Int) : errors p q c y t = 2 * reverseMark (ranks p q c y) t - 1 := by
    unfold errors err reverseMark
    change 4 * ((c (t+y)-c t)%p) - ranks p q c y t * p = _
    rw [b]
    rcases (signs t).2 with z|z <;> rw [z] <;> simp <;> omega
  intro t
  have z := w t
  rw [flat_sum e, counted ev] at z
  omega

private theorem transpose_col {x y : Nat} {p q : Int} {c : Int → Int}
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

/-- Necessary forms of all optimal colorings, with no periodicity hypothesis.
    The small complete-graph bound p/q = 5 is excluded by q > 1. -/
theorem normal_form {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxy : x < y) (hg : Nat.gcd x y = 1) (hq : 1 < den x y)
    {c : Int → Int} (hc : Coloring x y (num x y) (den x y) c) :
    SignedForm x y (num x y) (den x y) (turns x) c ∨
    (x % 4 = 1 ∧ y = x+2 ∧ SignedForm y x (num x y) (den x y) 0 c) := by
  have hp := (parameters hx hy hxy).2
  have l := linked hg
  have hq0 : 0 < den x y := by omega
  obtain ⟨u,k,hu,cu,hk,w,hol,loc,avg⟩ := orient l hq0 hp (by omega) hq hc
  obtain ⟨rfl' , ch⟩ := rigidity hx hy hxy l _ _ _ _ hk hol loc avg
  subst k
  rcases ch with ⟨mod4,tie,hv⟩ | ⟨hh,_⟩
  · right
    have e : num x y = 2*(x:Int)+y := by unfold num ell; split <;> omega
    have z : 2 ≤ x := by omega
    let p := num x y
    let q := den x y
    have u' : mirror p u = c ∨ mirror p u = mirror p c := by
      rcases hu with rfl|rfl
      · exact .inr rfl
      · left
        funext t
        unfold mirror p
        omega
    have m := mirror_coloring hq0 cu
    have xr : ∀ t, errors p q (mirror p u) x t = -errors p q u x t := fun t =>
      mirror_err hq0 hp hq (cu.2 t).1 (rank_range hq0 hp (by omega) hq (square cu t)).1
    have yr : ∀ t, errors p q (mirror p u) y t = -errors p q u y t := fun t =>
      mirror_err hq0 hp hq (cu.2 t).2.1 (rank_range hq0 hp (by omega) hq (square cu t)).2
    refine ⟨mod4,tie,mirror p u,u',extract z hq hp (by omega) (by omega)
      (transpose_col hq0 m) ?_ ?_⟩
    · intro t
      rw [seg_neg yr,seg_neg xr]
      have := w t
      unfold p q at *
      omega
    · intro t
      have i := hv t
      have j := yr t
      unfold ranks at i ⊢
      unfold errors err at j
      unfold mirror p q at j
      unfold mirror p
      rw [backwards hq0 (cu.2 t).2.1, i] at j
      apply Int.eq_of_mul_eq_mul_right (show num x y ≠ 0 by omega)
      omega
  · left
    refine ⟨u,hu,extract (by omega) hq hp ?_ ?_ cu w hh⟩
    · unfold num ell turns
      split <;> omega
    · unfold turns
      split <;> omega

end Four
