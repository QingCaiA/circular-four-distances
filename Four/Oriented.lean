import Four.Winding
import Four.Local
import Four.Average
import Four.Estimate

namespace Four

noncomputable def ranks (p q : Int) (c : Int → Int) (a : Nat) (t : Int) := step p q (c t) (c (t+a))
noncomputable def errors (p q : Int) (c : Int → Int) (a : Nat) (t : Int) := err p q (c t) (c (t+a))

theorem square {x y : Nat} {p q : Int} {c : Int → Int}
    (hc : Coloring x y p q c) (t : Int) :
    Clique p q (c t) (c (t+x)) (c (t+y)) (c (t+x+y)) := by
  obtain ⟨ab, ac, ad, bc⟩ := hc.2 t
  refine ⟨ab, ac, ad, bc, (hc.2 (t+x)).2.1, ?_⟩
  rw [Int.add_right_comm t (x:Int) y]
  exact (hc.2 (t+y)).1

theorem four_le {x y : Nat} {p q : Int} {c : Int → Int}
    (hq : 0 < q) (hc : Coloring x y p q c) : 4*q ≤ p :=
  clique_size hq (by have := hc.1 0; omega) (square hc 0)

private theorem errors_bdd (p q : Int) (c : Int → Int) (a : Nat) (hp : 0 < p) :
    ∃ m : Nat, ∀ t, (errors p q c a t).natAbs ≤ m := by
  refine ⟨(4*p).natAbs, ?_⟩
  intro t
  have h := Int.emod_nonneg (c (t+a)-c t) (by omega : p ≠ 0)
  have g := Int.emod_lt_of_pos (c (t+a)-c t) hp
  unfold errors err step rk
  split
  · omega
  · split <;> omega

noncomputable def mirror (p : Int) (c : Int → Int) (t : Int) := p-1-c t

theorem backwards {p q a b : Int} (hq : 0 < q) (ab : Sep p q a b) :
    ((p-1-b)-(p-1-a))%p = p-(b-a)%p := by
  unfold Sep at ab
  rw [show p-1-b-(p-1-a) = -(b-a) by omega, Int.neg_emod]
  split
  · next h => have := Int.emod_eq_zero_of_dvd h; omega
  · omega

private theorem reflect_sep {p q a b : Int} (hq : 0 < q) (ab : Sep p q a b) :
    Sep p q (p-1-a) (p-1-b) := by
  unfold Sep
  rw [backwards hq ab]
  unfold Sep at ab
  omega

theorem mirror_coloring {x y : Nat} {p q : Int} {c : Int → Int}
    (hq : 0 < q) (hc : Coloring x y p q c) : Coloring x y p q (mirror p c) := by
  constructor
  · intro t
    have := hc.1 t
    unfold mirror
    omega
  intro t
  obtain ⟨a,b,d,e⟩ := hc.2 t
  exact ⟨reflect_sep hq a, reflect_sep hq b, reflect_sep hq d, reflect_sep hq e⟩

theorem mirror_err {p q r a b : Int} (hq : 0 < q) (hp : p = 4*q+r)
    (hrq : r < q) (ab : Sep p q a b)
    (h : step p q a b * q ≤ (b-a)%p ∧ (b-a)%p ≤ step p q a b * q + r) :
    err p q (p-1-a) (p-1-b) = -err p q a b := by
  unfold step rk at h
  unfold err step rk
  rw [backwards hq ab]
  split at h
  · repeat' first | split | omega
  · split at h <;> repeat' first | split | omega

theorem seg_neg {f g : Int → Int} (h : ∀ t, g t = -f t) (a t : Int) (n : Nat) :
    seg g a t n = -seg f a t n := by
  induction n with
  | zero => simp [seg_zero, seg_succ]
  | succ n ih => rw [seg_succ, seg_succ, ih, h]; omega

/-- All estimates used after orienting the palette by reflection. -/
def Certificate (x y : Nat) (p q r k : Int) (c : Int → Int) : Prop :=
  Wind x y (errors p q c x) (errors p q c y) k p ∧
  (∀ t : Int, (seg (ranks p q c x) x t y - seg (ranks p q c y) y t x + k) % 4 = 0) ∧
  LocalData x y (ranks p q c x) (ranks p q c y) (errors p q c x) (errors p q c y) r ∧
  Budget x y (errors p q c x) (errors p q c y) k p

private theorem certify {x y : Nat} (conn : Linked x y) {p q r : Int} {c : Int → Int}
    (hq : 0 < q) (hp : p = 4*q+r) (hr : 0 ≤ r) (hrq : r < q)
    (hc : Coloring x y p q c) : ∃ k, Certificate x y p q r k c := by
  have localAt (t : Int) := local_bounds hq hp hr hrq (square hc t)
  obtain ⟨k,w,z⟩ := winding conn (show 0 < p by omega) c (q:=q) (fun t => (localAt t).2.1)
  refine ⟨k,w,z,?_,budget w (errors_bdd p q c x (by omega)) (errors_bdd p q c y (by omega))⟩
  intro t
  dsimp only [errors,ranks]
  rw [Int.add_right_comm t (y:Int) x]
  exact ⟨(localAt t).1,(localAt t).2.2⟩

/-- Reflection negates both path errors and hence the winding number. -/
theorem orient {x y : Nat} (conn : Linked x y) {p q r : Int} {c : Int → Int}
    (hq : 0 < q) (hp : p = 4*q+r) (hr : 0 ≤ r) (hrq : r < q)
    (hc : Coloring x y p q c) :
    ∃ u k, (u = c ∨ u = mirror p c) ∧ Coloring x y p q u ∧
      0 ≤ k ∧ Certificate x y p q r k u := by
  obtain ⟨k,h⟩ := certify conn hq hp hr hrq hc
  by_cases e : 0 ≤ k
  · exact ⟨c,k,.inl rfl,hc,e,h⟩
  have cm := mirror_coloring hq hc
  obtain ⟨l,g⟩ := certify conn hq hp hr hrq cm
  have h1 : ∀ t, errors p q (mirror p c) x t = -errors p q c x t := fun t =>
    mirror_err hq hp hrq (hc.2 t).1 (rank_range hq hp hr hrq (square hc t)).1
  have h2 : ∀ t, errors p q (mirror p c) y t = -errors p q c y t := fun t =>
    mirror_err hq hp hrq (hc.2 t).2.1 (rank_range hq hp hr hrq (square hc t)).2
  have v := g.1 0
  rw [seg_neg h1, seg_neg h2] at v
  have a := h.1 0
  have lk : l = -k := by
    apply Int.eq_of_mul_eq_mul_right (show p ≠ 0 by omega)
    rw [Int.neg_mul]
    omega
  exact ⟨mirror p c,l,.inr rfl,cm,by omega,g⟩

theorem parameters {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1) (hxy : x < y) :
    0 < den x y ∧ num x y = 4 * den x y + 1 := by
  unfold den num ell
  split <;> omega

/-- Universal lower bound. The coloring may be nonperiodic. -/
theorem lower_odd {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hxy : x < y) (hg : Nat.gcd x y = 1) {p q : Int} (hq : 0 < q)
    {c : Int → Int} (hc : Coloring x y p q c) :
    num x y * q ≤ p * den x y := by
  obtain ⟨hd,hn⟩ := parameters hx hy hxy
  have size := four_le hq hc
  have h : p ≤ num x y * (p-4*q) := by
    by_cases z : p-4*q < q
    · have l := linked hg
      obtain ⟨u,k,_,_,hk,_,hol,loc,avg⟩ := orient l hq (r:=p-4*q) (by omega) (by omega) z hc
      exact estimate hx hy hxy l _ _ _ _ (by omega) (by omega) hk hol loc avg
    · have v := Int.mul_le_mul_of_nonneg_right (show 5 ≤ num x y by omega)
        (show 0 ≤ p-4*q by omega)
      omega
  rw [Int.mul_sub, Int.mul_left_comm (num x y) 4] at h
  have b : num x y * p = 4*(p*den x y)+p := by
    rw [hn, Int.add_mul, Int.one_mul, Int.mul_assoc, Int.mul_comm (den x y) p]
  omega

end Four
