import Four.Classification
import Four.Project
import Four.Slack
import Four.Routes

namespace Four

private theorem residue {x y : Nat} {p q m j : Int} {c : Int → Int}
    (hx : 0 < x) (hy : 2 ≤ y) (hg : x.gcd y = 1) (hp : p = 4*q+1)
    (hq : 1 < q) (hm : 0 < m) (hj : j ≤ 1)
    (hc : ∀ t, 0 ≤ c t ∧ c t < m*p)
    (edge : ∀ a b : Int, (b-a).natAbs ∈ [x,y,y-x,x-y,x+y] → a ≠ b →
      Sep (m*p) (m*q) (c a) (c b))
    (sf : SignedForm x y p q j (fun t => c t / m)) :
    ∀ t, c t % m = c 0 % m := by
  have order (a b : Int) (mem : (b-a).natAbs ∈ [x,y,y-x,x-y,x+y])
      (eq : (c b / m - c a / m)%p = q) : c a % m ≤ c b % m := by
    have ne : a ≠ b := by
      intro z
      rw [z,Int.sub_self,Int.zero_emod] at eq
      omega
    exact tight_order hm (by omega) (hc a) (hc b) (edge a b mem ne) eq
  obtain ⟨u,hu,form⟩ := sf
  have applyTo (f : Int → Int) (go : ∀ a b : Int,
      (b-a).natAbs ∈ [x,y,y-x,x-y,x+y] → (u b-u a)%p = q → f a ≤ f b) :
      ∀ t, f t = f 0 := by
    obtain ⟨left, up⟩ := routes hp hq form f go
    exact slack_constant hx hy (linked hg) f _ form.2.1
      (fun t => by rw [form.2.2.2.2 t]; exact hj) left up
  rcases hu with e|e
  · rw [e] at applyTo
    exact applyTo _ order
  · have z : ∀ t, -(c t % m) = -(c 0 % m) := by
      apply applyTo (fun t => -(c t % m))
      intro a b ab step
      rw [e] at step
      simp only [mirror] at step
      rw [show p-1-c b/m-(p-1-c a/m) = c a/m-c b/m by omega] at step
      have ba := order b a (by rw [show (a-b).natAbs = (b-a).natAbs by omega]; exact ab) step
      omega
    intro t
    have := z t
    omega

private theorem raiseColor {x y : Nat} {p q m b : Int} {u : Int → Int}
    (hm : 0 < m) (hb : 0 ≤ b) (bl : b < m) (hc : Coloring x y p q u) :
    Coloring x y (m*p) (m*q) (fun t => m*u t + b) := by
  have sep {s t : Int} (h : Sep p q s t) : Sep (m*p) (m*q) (m*s+b) (m*t+b) := by
    unfold Sep at *
    rw [show m*t+b-(m*s+b) = m*(t-s) by rw [Int.mul_sub]; omega,
      Int.mul_emod_mul_of_pos _ _ hm, ← Int.mul_sub]
    exact ⟨Int.mul_le_mul_of_nonneg_left h.1 (by omega),
      Int.mul_le_mul_of_nonneg_left h.2 (by omega)⟩
  refine ⟨?_,?_⟩
  · intro t
    have a := hc.1 t
    have z := Int.mul_nonneg (Int.le_of_lt hm) a.1
    have v := Int.mul_le_mul_of_nonneg_left (show u t + 1 ≤ p by omega) (Int.le_of_lt hm)
    rw [Int.mul_add,Int.mul_one] at v
    dsimp only
    omega
  intro t
  obtain ⟨a,d,e,f⟩ := hc.2 t
  exact ⟨sep a,sep d,sep e,sep f⟩

private theorem all_five {u : Int → Int} (hu : Coloring 1 3 5 1 u)
    (t k : Int) (hk : 0 ≤ k ∧ k < 5) : ∃ a, (t ≤ a ∧ a ≤ t+4) ∧ u a = k := by
  have miss (a : Int) (ha : t ≤ a ∧ a ≤ t+4) (bad : ¬ ∃ b, (t ≤ b ∧ b ≤ t+4) ∧ u b = k) :
      u a ≠ k := fun h => bad ⟨a,ha,h⟩
  apply Classical.byContradiction
  intro bad
  apply miss t (by omega) bad
  apply six (hu.1 t) (hu.1 (t+1)) (hu.1 (t+2)) (hu.1 (t+3)) (hu.1 (t+4)) hk
  · exact distinct4 hu t
  · have h := distinct4 hu (t+1)
    simp only [Int.add_assoc,Int.reduceAdd] at h
    exact ⟨h.1,h.2.1,h.2.2.1,miss _ (by omega) bad⟩
  · have h := distinct4 hu (t+2)
    simp only [Int.add_assoc,Int.reduceAdd] at h
    exact ⟨h.1,h.2.1,miss _ (by omega) bad⟩
  · have h := distinct4 hu (t+3)
    simp only [Int.add_assoc,Int.reduceAdd] at h
    exact ⟨h.1,miss _ (by omega) bad⟩
  · exact miss _ (by omega) bad

private theorem five_residue {m : Int} {c : Int → Int} (hm : 0 < m)
    (hc : Standard 1 3 (m*5) (m*1) c) : ∀ t, c t%m = c 0%m := by
  let u := fun t => c t/m
  let f := fun t => c t%m
  have hu : Coloring 1 3 5 1 u := project hm (by decide) ((standard_iff (by decide)).mp hc)
  have step (t : Int) : f (t+1) = f t := by
    have tight {a b : Int} (ha : t ≤ a ∧ a ≤ t+4) (hb : t ≤ b ∧ b ≤ t+4)
        (e : (u b-u a)%5 = 1) : f a ≤ f b := by
      have edge : Adj 1 3 a b := by
        have ne : a ≠ b := by intro h; rw [h] at e; omega
        simp [Adj]
        omega
      exact tight_order hm (by decide) (hc.1 a) (hc.1 b)
        ((sep_abs (hc.1 a) (hc.1 b)).mpr (hc.2 a b edge)) e
    obtain ⟨a,ha,ea⟩ := all_five hu t 0 (by decide)
    obtain ⟨b,hb,eb⟩ := all_five hu t 1 (by decide)
    obtain ⟨z,hz,ez⟩ := all_five hu t 2 (by decide)
    obtain ⟨d,hd,ed⟩ := all_five hu t 3 (by decide)
    obtain ⟨g,hg,eg⟩ := all_five hu t 4 (by decide)
    have p := tight ha hb (by omega)
    have q := tight hb hz (by omega)
    have r := tight hz hd (by omega)
    have s := tight hd hg (by omega)
    have l := tight hg ha (by omega)
    have eq (j : Int) (hj : t ≤ j ∧ j ≤ t+4) : f j = f a := by
      have w := hu.1 j
      have cases5 : u j = 0 ∨ u j = 1 ∨ u j = 2 ∨ u j = 3 ∨ u j = 4 := by omega
      rcases cases5 with e|e|e|e|e
      · have := tight hg hj (by omega); have := tight hj hb (by omega); omega
      · have := tight ha hj (by omega); have := tight hj hz (by omega); omega
      · have := tight hb hj (by omega); have := tight hj hd (by omega); omega
      · have := tight hz hj (by omega); have := tight hj hg (by omega); omega
      · have := tight hd hj (by omega); have := tight hj ha (by omega); omega
    exact (eq _ (by omega)).trans (eq _ (by omega)).symm
  apply linked (x:=1) (y:=1) (by decide) (fun t => f t = f 0) _ _ rfl
  all_goals intro t; simp only [Int.natCast_one,step]

/-- At any common multiple of the optimal pair a coloring is exactly a
    dilated reduced coloring, with one common residue on all vertices. -/
theorem dilation {x y : Nat} (hx : x%2 = 1) (hy : y%2 = 1) (hxy : x < y)
    (hg : x.gcd y = 1) {m : Int} (hm : 0 < m) (c : Int → Int) :
    Standard x y (m * num x y) (m * den x y) c ↔
      ∃ b u, 0 ≤ b ∧ b < m ∧ Standard x y (num x y) (den x y) u ∧
        ∀ t, c t = m * u t + b := by
  obtain ⟨pos,hp⟩ := parameters hx hy hxy
  constructor
  · intro hc
    have col := (standard_iff hxy).mp hc
    have pc := project hm pos col
    refine ⟨c 0%m,fun t => c t/m,Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hm,
      (standard_iff hxy).mpr pc,?_⟩
    suffices w : ∀ t, c t%m = c 0%m by
      intro t
      rw [← w t]
      exact (Int.ediv_add_emod _ _).symm
    by_cases z : den x y = 1
    · obtain ⟨rfl,rfl⟩ := (small_case hx hy hxy).mp z
      exact five_residue hm hc
    have hq : 1 < den x y := by omega
    have edge (a b : Int) (mem : (b-a).natAbs ∈ [x,y,y-x,x-y,x+y]) (ne : a ≠ b) :
        Sep (m*num x y) (m*den x y) (c a) (c b) := by
      apply (sep_abs (hc.1 a) (hc.1 b)).mpr
      apply hc.2
      simp [Adj] at mem ⊢
      omega
    rcases normal_form hx hy hxy hg hq pc with u | ⟨_,tie,u⟩
    · exact residue (by omega) (by omega) hg hp hq hm (by unfold turns; split <;> omega)
        hc.1 edge u
    · have sx : 2 ≤ x := by unfold den num ell at hq; split at hq <;> omega
      apply residue (by omega) sx (by rw [Nat.gcd_comm]; exact hg) hp hq hm (by decide) hc.1 _ u
      intro a b mem
      apply edge
      simp at mem ⊢
      omega
  · rintro ⟨b,u,hb,bl,cu,e⟩
    rw [funext e]
    exact (standard_iff hxy).mpr (raiseColor hm hb bl ((standard_iff hxy).mp cu))

end Four
