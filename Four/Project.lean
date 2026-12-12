import Four.Base

namespace Four

/-- For a separated pair, passing to the block indices preserves the
    wrap around the palette. The two remainders describe the exact
    correction to the clockwise distance. -/
private theorem projectEdge {p q m a b : Int} (hm : 0 < m) (hq : 0 < q)
    (hs : Sep (m*p) (m*q) a b) :
    Sep p q (a/m) (b/m) ∧
      (b-a)%(m*p) = m*((b/m - a/m)%p) + (b%m - a%m) := by
  let w := (b-a)/(m*p)
  let z := (b/m - a/m) - p*w
  have eq : (b-a)%(m*p) = m*z + (b%m - a%m) := by
    have A := Int.emod_add_ediv a m
    have B := Int.emod_add_ediv b m
    have D := Int.emod_add_ediv (b-a) (m*p)
    unfold z w
    rw [Int.mul_sub, Int.mul_sub, ← Int.mul_assoc]
    omega
  have am := Int.emod_nonneg a (by omega : m ≠ 0)
  have bm := Int.emod_nonneg b (by omega : m ≠ 0)
  have al := Int.emod_lt_of_pos a hm
  have bl := Int.emod_lt_of_pos b hm
  unfold Sep at hs
  have lo : q ≤ z := by
    by_cases h : z+1 ≤ q
    · have e := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hm)
      rw [Int.mul_add, Int.mul_one] at e
      omega
    · omega
  have hi : z ≤ p-q := by
    by_cases h : p-q+1 ≤ z
    · have e := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hm)
      rw [Int.mul_add, Int.mul_sub, Int.mul_one] at e
      omega
    · omega
  have ze : (b/m - a/m)%p = z := by
    calc
      _ = z%p := by
        unfold z
        rw [Int.sub_emod (b/m-a/m) (p*w), Int.mul_emod_right,
          Int.sub_zero, Int.emod_emod]
      _ = z := Int.emod_eq_of_lt (by omega) (by omega)
  unfold Sep
  rw [ze]
  exact ⟨⟨lo, hi⟩, eq⟩

/-- Merge each block of m consecutive colors into a single color. -/
theorem project {x y : Nat} {p q m : Int} (hm : 0 < m) (hq : 0 < q)
    {c : Int → Int} (hc : Coloring x y (m*p) (m*q) c) :
    Coloring x y p q (fun t => c t / m) := by
  constructor
  · intro t
    obtain ⟨lo, hi⟩ := hc.1 t
    rw [Int.mul_comm] at hi
    exact ⟨Int.ediv_nonneg lo (Int.le_of_lt hm), Int.ediv_lt_of_lt_mul hm hi⟩
  · intro t
    obtain ⟨ab, ac, ad, bc⟩ := hc.2 t
    exact ⟨(projectEdge hm hq ab).1, (projectEdge hm hq ac).1,
      (projectEdge hm hq ad).1, (projectEdge hm hq bc).1⟩

/-- On a clockwise edge tight in the projection, the residue within
    a block cannot decrease. -/
theorem tight_order {p q m a b : Int} (hm : 0 < m) (hq : 0 < q)
    (ha : 0 ≤ a ∧ a < m*p) (hb : 0 ≤ b ∧ b < m*p)
    (hs : Sep (m*p) (m*q) a b) (e : (b/m - a/m)%p = q) : a%m ≤ b%m := by
  -- Only separation and the projected distance are needed here.
  obtain ⟨_, _⟩ := ha
  obtain ⟨_, _⟩ := hb
  have z := (projectEdge hm hq hs).2
  rw [e] at z
  unfold Sep at hs
  omega

end Four
