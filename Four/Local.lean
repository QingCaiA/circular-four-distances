import Four.Base
namespace Four

/-- Compare two clockwise coordinates based at a, including the wrap correction. -/
private theorem order_at (p q a b c : Int) (hp : 0 < p) (hq : 0 < q) (bc : Sep p q b c) :
    ((b-a)%p + q ≤ (c-a)%p ∧ (c-b)%p = (c-a)%p - (b-a)%p) ∨
    ((c-a)%p + q ≤ (b-a)%p ∧ (c-b)%p = (c-a)%p - (b-a)%p + p) := by
  unfold Sep at bc
  have ab0 := Int.emod_nonneg (b-a) (by omega : p ≠ 0)
  have ac0 := Int.emod_nonneg (c-a) (by omega : p ≠ 0)
  have abp := Int.emod_lt_of_pos (b-a) hp
  have acp := Int.emod_lt_of_pos (c-a) hp
  have hem : (c-b)%p = ((c-a)%p - (b-a)%p)%p := by
    rw [← Int.sub_emod, show c-a-(b-a) = c-b by omega]
  have hne : (b-a)%p ≠ (c-a)%p := by
    intro he
    rw [he, Int.sub_self, Int.zero_emod] at hem
    omega
  by_cases h : (b-a)%p < (c-a)%p
  · rw [Int.emod_eq_of_lt (a := (c-a)%p - (b-a)%p) (by omega) (by omega)] at hem
    exact .inl ⟨by omega, hem⟩
  · rw [← Int.add_emod_self (a := (c-a)%p - (b-a)%p),
        Int.emod_eq_of_lt (a := (c-a)%p - (b-a)%p + p) (by omega) (by omega)] at hem
    exact .inr ⟨by omega, hem⟩


theorem clique_size {p q a b c d : Int} (hq : 0 < q) (hp : 0 < p)
    (cl : Clique p q a b c d) : 4*q ≤ p := by
  rcases cl with ⟨ab, ac, ad, bc, bd, cd⟩
  have hbc := order_at p q a b c (by omega) hq bc
  have hbd := order_at p q a b d (by omega) hq bd
  have hcd := order_at p q a c d (by omega) hq cd
  unfold Sep at ab ac ad
  omega

private theorem rank1 {q z : Int} (h : z < 2*q) : rk q z = 1 := by
  simp [rk, h]

private theorem rank2 {q z : Int} (h : 2*q ≤ z ∧ z < 3*q) : rk q z = 2 := by
  unfold rk
  rw [if_neg (by omega), if_pos h.2]

private theorem rank3 {q z : Int} (h : 2*q ≤ z ∧ 3*q ≤ z) : rk q z = 3 := by
  unfold rk
  rw [if_neg (by omega), if_neg (by omega)]

/-- The six cyclic orders give the ranks and simultaneous bounds for the four errors. -/
private theorem clique_data {p q r a b c d : Int} (hq : 0 < q) (hp : p = 4*q+r)
    (hr : 0 ≤ r) (hrq : r < q) (cl : Clique p q a b c d) :
  ((step p q a b * q ≤ (b-a)%p ∧ (b-a)%p ≤ step p q a b * q + r) ∧
    (step p q a c * q ≤ (c-a)%p ∧ (c-a)%p ≤ step p q a c * q + r)) ∧
    let h := step p q a b
    let v := step p q a c
    let H := err p q a b
    let V := err p q a c
    let J := err p q c d
    let W := err p q b d
    Pattern h v (step p q c d) (step p q b d) ∧ H+W=V+J ∧
    H+J ≤ 4*r ∧ H+J-(V+W) ≤ 6*r ∧ (v=2 → H+J ≤ 2*r) ∧
    (h=2 → v=3 → H+J-(V+W) ≤ 2*r) := by
  rcases cl with ⟨ab, ac, ad, bc, bd, cd⟩
  have hbc := order_at p q a b c (by omega) hq bc
  have hbd := order_at p q a b d (by omega) hq bd
  have hcd := order_at p q a c d (by omega) hq cd
  unfold Sep at ab ac ad
  clear bc bd cd
  simp only [err, step, Pattern]
  -- The third and sixth branches would give a strict cycle of coordinates.
  rcases hbc with ⟨hbc, _⟩ | ⟨hbc, _⟩ <;>
    rcases hbd with ⟨hbd, W⟩ | ⟨hbd, W⟩ <;>
    rcases hcd with ⟨hcd, J⟩ | ⟨hcd, J⟩
  · rw [rank1 (q := q) (z := (b-a)%p) (by omega),
        rank2 (q := q) (z := (c-a)%p) (by omega),
        rank1 (q := q) (z := (d-c)%p) (by omega),
        rank2 (q := q) (z := (d-b)%p) (by omega)]
    omega
  · rw [rank1 (q := q) (z := (b-a)%p) (by omega),
        rank3 (q := q) (z := (c-a)%p) (by omega),
        rank3 (q := q) (z := (d-c)%p) (by omega),
        rank1 (q := q) (z := (d-b)%p) (by omega)]
    omega
  · omega
  · rw [rank2 (q := q) (z := (b-a)%p) (by omega),
        rank3 (q := q) (z := (c-a)%p) (by omega),
        rank2 (q := q) (z := (d-c)%p) (by omega),
        rank3 (q := q) (z := (d-b)%p) (by omega)]
    omega
  · rw [rank2 (q := q) (z := (b-a)%p) (by omega),
        rank1 (q := q) (z := (c-a)%p) (by omega),
        rank2 (q := q) (z := (d-c)%p) (by omega),
        rank1 (q := q) (z := (d-b)%p) (by omega)]
    omega
  · omega
  · rw [rank3 (q := q) (z := (b-a)%p) (by omega),
        rank1 (q := q) (z := (c-a)%p) (by omega),
        rank1 (q := q) (z := (d-c)%p) (by omega),
        rank3 (q := q) (z := (d-b)%p) (by omega)]
    omega
  · rw [rank3 (q := q) (z := (b-a)%p) (by omega),
        rank2 (q := q) (z := (c-a)%p) (by omega),
        rank3 (q := q) (z := (d-c)%p) (by omega),
        rank2 (q := q) (z := (d-b)%p) (by omega)]
    omega

theorem rank_range {p q r a b c d : Int} (hq : 0 < q) (hp : p = 4*q+r)
    (hr : 0 ≤ r) (hrq : r < q) (cl : Clique p q a b c d) :
    (step p q a b * q ≤ (b-a)%p ∧ (b-a)%p ≤ step p q a b * q + r) ∧
    (step p q a c * q ≤ (c-a)%p ∧ (c-a)%p ≤ step p q a c * q + r) :=
  (clique_data hq hp hr hrq cl).1

theorem local_bounds {p q r a b c d : Int} (hq : 0 < q) (hp : p = 4*q+r)
    (hr : 0 ≤ r) (hrq : r < q) (cl : Clique p q a b c d) :
    let h := step p q a b
    let v := step p q a c
    let H := err p q a b
    let V := err p q a c
    let J := err p q c d
    let W := err p q b d
    Pattern h v (step p q c d) (step p q b d) ∧ H+W=V+J ∧
    H+J ≤ 4*r ∧ H+J-(V+W) ≤ 6*r ∧ (v=2 → H+J ≤ 2*r) ∧
    (h=2 → v=3 → H+J-(V+W) ≤ 2*r) :=
  (clique_data hq hp hr hrq cl).2

end Four
