import Four.Base

namespace Four

/-! Rigidity of the rank patterns. Each edge has rank 1, 2 or 3 in its
four-clique. Rank 2 means an opposite pair, ranks 1 and 3 are adjacent. -/

private theorem transpose {h v h' v' : Int}
    (e : Pattern h v h' v') : Pattern v h v' h' := by
  unfold Pattern at *
  omega

private theorem carry {H V : Int → Int} {a b : Int}
    (law : ∀ t, Pattern (H t) (V t) (H (t+b)) (V (t+a)))
    (t : Int) (h : H t = 2) (n : Nat) : H (t + n*b) = 2 := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have e := law (t + n*b)
    unfold Pattern at e
    rw [Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc]
    omega

private theorem axes {H V : Int → Int} {a b : Int}
    (law : ∀ t, Pattern (H t) (V t) (H (t+b)) (V (t+a)))
    (t : Int) : (∀ i : Nat, H (t + i*a) ≠ 2) ∨ (∀ j : Nat, V (t + j*b) ≠ 2) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro h
  obtain ⟨i, hi⟩ := Classical.not_forall.mp h
  intro j hj
  have u := carry law _ (Classical.byContradiction hi) j
  have v := carry (H:=V) (V:=H) (a:=b) (b:=a) (fun s => transpose (law s)) _ hj i
  have e := law (t + i*a + j*b)
  unfold Pattern at e
  rw [Int.add_right_comm t (j*b) (i*a)] at v
  omega

/-- When the transverse rank is adjacent, the longitudinal ranks telescope.
If both are adjacent at every step, the transverse orientation alternates. -/
private theorem sweep {H V : Int → Int} {a b : Int}
    (law : ∀ t, Pattern (H t) (V t) (H (t+b)) (V (t+a)))
    (t : Int) (h : V t ≠ 2) (n : Nat) :
    V (t + n*a) ≠ 2 ∧
    2 * seg H a t n = 4 * (n:Int) + V (t + n*a) - V t ∧
    ((∀ i : Nat, H (t + i*a) ≠ 2) →
      (n % 2 = 1 → V (t + n*a) = 4 - V t) ∧ (n % 2 = 0 → V (t + n*a) = V t)) := by
  induction n with
  | zero => simp [h, seg_zero, seg_succ]
  | succ n ih =>
    have e := law (t + n*a)
    unfold Pattern at e
    rw [seg_succ, Int.natCast_succ, Int.add_mul, Int.one_mul, ← Int.add_assoc t]
    refine ⟨by omega, by omega, ?_⟩
    intro u
    have p := ih.2.2 u
    have z := u n
    omega


/-- At a square with neither axial pair opposite, both transverse ranks
must reverse from t to t+xy. The two lifted sums differ by 2 modulo 4. -/
private theorem crossing {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (H V : Int → Int)
    (pat : ∀ t : Int, Pattern (H t) (V t) (H (t+y)) (V (t+x)))
    (t : Int) (h : H t ≠ 2) (v : V t ≠ 2) :
    (seg H x t y - seg V y t x) % 4 = 2 := by
  obtain ⟨v', rv, fy⟩ := sweep pat t v y
  obtain ⟨h', rh, fx⟩ := sweep (H:=V) (V:=H) (a:=y) (b:=x)
    (fun s => transpose (pat s)) t h x
  have e := pat t
  have e' := pat (t + y*(x:Int))
  unfold Pattern at e e'
  rw [Int.mul_comm (x:Int) (y:Int)] at h' rh fx
  rcases axes pat t with u | u
  · have w := (fy u).1 hy
    omega
  · have w := (fx u).1 hx
    omega

private theorem sum_two (H : Int → Int) (h : ∀ t, H t = 2) (a t : Int) (n : Nat) :
    seg H a t n = 2 * (n:Int) := by
  induction n with
  | zero => simp [seg_zero, seg_succ]
  | succ n ih => rw [seg_succ, h]; omega

private theorem sum_odd (H : Int → Int) (h : ∀ t, H t = 1 ∨ H t = 3)
    (a t : Int) (n : Nat) : seg H a t n % 2 = (n:Int) % 2 := by
  induction n with
  | zero => simp [seg_zero, seg_succ]
  | succ n ih =>
    have e := h (t + n*a)
    rw [seg_succ]
    omega

private theorem sum_ones (H : Int → Int) (a t : Int) (n : Nat)
    (h : ∀ i : Nat, i < n → H (t+i*a) = 1) :
    seg H a t n = (n:Int) := by
  induction n with
  | zero => simp [seg_zero, seg_succ]
  | succ n ih =>
    have e := ih (fun i hi => h i (by omega))
    rw [seg_succ, h n (by omega)]
    omega

/-- For unit holonomy all squares have the same opposite axis. When
x ≡ 1 mod 4 and that axis is horizontal, every x consecutive vertical
steps must include a reverse adjacency. -/
theorem rank_result {x y : Nat} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (conn : ∀ P : Int → Prop, (∀ t : Int, P (t+x) ↔ P t) →
      (∀ t : Int, P (t+y) ↔ P t) → P 0 → ∀ t, P t)
    (H V : Int → Int)
    (pat : ∀ t : Int, Pattern (H t) (V t) (H (t+y)) (V (t+x)))
    (k : Int) (hol : ∀ t : Int, (seg H x t y - seg V y t x + k) % 4 = 0) :
    k ≠ 0 ∧ (k = 1 → (∀ t, V t = 2) ∨
      ((∀ t, H t = 2) ∧ (x % 4 = 1 → ∀ t : Int, ∃ i : Nat, i < x ∧ V (t+(i:Int)*y) = 3))) := by
  by_cases hk : k = 0 ∨ k = 1
  case neg => exact ⟨fun h => hk (.inl h), fun h => False.elim (hk (.inr h))⟩
  have pure : ∀ t, H t = 2 ∨ V t = 2 := by
    intro t
    by_cases h : H t = 2
    · exact .inl h
    by_cases v : V t = 2
    · exact .inr v
    have w := crossing hx hy H V pat t h v
    have z := hol t
    omega
  have ihx : ∀ t : Int, H (t+x) = 2 ↔ H t = 2 := by
    intro t
    have u := pat t
    have v := pat (t+x)
    have z := pure t
    have w := pure (t+x)
    unfold Pattern at u v
    omega
  have ihy : ∀ t : Int, H (t+y) = 2 ↔ H t = 2 := by
    intro t
    have u := pat t
    unfold Pattern at u
    omega
  by_cases h0 : H 0 = 2
  · have a := conn (fun t => H t = 2) ihx ihy h0
    have b : ∀ t, V t = 1 ∨ V t = 3 := by
      intro t
      have u := pat t
      have z := a t
      unfold Pattern at u
      omega
    constructor
    · have z := hol 0
      rw [sum_two H a] at z
      have w := sum_odd V b y 0 x
      omega
    intro hk1
    refine .inr ⟨a, ?_⟩
    intro hx4 t
    apply Classical.byContradiction
    intro hh
    have u : ∀ i : Nat, i < x → V (t+i*y) = 1 := by
      intro i hi
      exact (b _).resolve_right (fun z => hh ⟨i, hi, z⟩)
    have z := hol t
    rw [sum_two H a, sum_ones V y t x u] at z
    omega
  · have a := conn (fun t => H t ≠ 2) (fun t => not_congr (ihx t)) (fun t => not_congr (ihy t)) h0
    have b : ∀ t, V t = 2 := fun t => (pure t).resolve_left (a t)
    have w : ∀ t, H t = 1 ∨ H t = 3 := by
      intro t
      have u := pat t
      have z := a t
      unfold Pattern at u
      omega
    have z := hol 0
    rw [sum_two V b] at z
    have u := sum_odd H w x 0 y
    exact ⟨by omega, fun _ => .inl b⟩

end Four
