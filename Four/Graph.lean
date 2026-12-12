import Four.Base

namespace Four

/-- Adjacency by absolute integer distance. Membership ignores repeated distances. -/
def Adj (x y : Nat) (a b : Int) : Prop :=
  (a-b).natAbs ∈ [x, y, y-x, x+y]

/-- The usual absolute-difference formulation of circular coloring. -/
def Standard (x y : Nat) (p q : Int) (c : Int → Int) : Prop :=
  (∀ t, 0 ≤ c t ∧ c t < p) ∧
  ∀ a b : Int, Adj x y a b →
    q ≤ ((c a - c b).natAbs : Int) ∧ ((c a - c b).natAbs : Int) ≤ p - q

theorem sep_abs {p q a b : Int} (ha : 0 ≤ a ∧ a < p) (hb : 0 ≤ b ∧ b < p) :
    Sep p q a b ↔ q ≤ ((a-b).natAbs : Int) ∧ ((a-b).natAbs : Int) ≤ p - q := by
  unfold Sep
  by_cases h : a ≤ b
  · rw [Int.emod_eq_of_lt (a := b-a) (by omega) (by omega)]
    omega
  · rw [← Int.add_emod_self (a := b-a),
        Int.emod_eq_of_lt (a := b-a+p) (by omega) (by omega)]
    omega

/-- Every edge can be placed in a translate of the square with corners
0, x, y, x+y. The last pair realizes the difference y-x. -/
theorem standard_iff {x y : Nat} (hxy : x < y) {p q : Int} {c : Int → Int} :
    Standard x y p q c ↔ Coloring x y p q c := by
  constructor
  · rintro ⟨range, proper⟩
    have sep (a b : Int) (e : Adj x y a b) : Sep p q (c a) (c b) :=
      (sep_abs (range a) (range b)).mpr (proper a b e)
    refine ⟨range, ?_⟩
    intro t
    refine ⟨sep _ _ ?_, sep _ _ ?_, sep _ _ ?_, sep _ _ ?_⟩ <;> simp [Adj] <;> omega
  · rintro ⟨range, squares⟩
    have ordered (a b : Int) (le : a ≤ b) (e : Adj x y a b) : Sep p q (c a) (c b) := by
      simp only [Adj, List.mem_cons, List.not_mem_nil, or_false] at e
      rcases e with eq | eq | eq | eq
      · rw [show b = a+x by omega]
        exact (squares a).1
      · rw [show b = a+y by omega]
        exact (squares a).2.1
      · have h := (squares (a-x)).2.2.2
        rw [show a-x+x = a by omega, show a-x+y = b by omega] at h
        exact h
      · rw [show b = a+x+y by omega]
        exact (squares a).2.2.1
    refine ⟨range, ?_⟩
    intro a b e
    by_cases le : a ≤ b
    · exact (sep_abs (range a) (range b)).mp (ordered a b le e)
    · have e' : Adj x y b a := by
        unfold Adj at *
        rw [show (b-a).natAbs = (a-b).natAbs by omega]
        exact e
      have r := (sep_abs (range b) (range a)).mp (ordered b a (by omega) e')
      omega

/-- Restrict to the multiples of g, or repeat an unscaled coloring on all
residue classes. Integer division is floor division, including for negative t. -/
theorem scale_iff {x y g : Nat} (hg : 0 < g) {p q : Int} :
    (∃ c, Coloring (g*x) (g*y) p q c) ↔ ∃ c, Coloring x y p q c := by
  constructor
  · rintro ⟨c, range, squares⟩
    refine ⟨fun t => c (g*t), fun t => range _, ?_⟩
    intro t
    simpa only [Int.natCast_mul, Int.mul_add] using squares (g*t)
  · rintro ⟨c, range, squares⟩
    refine ⟨fun t => c (t/g), fun t => range _, ?_⟩
    intro t
    have shift (a : Int) (n : Nat) : (a + ((g*n : Nat) : Int)) / g = a / g + n := by
      rw [Int.natCast_mul, Int.add_mul_ediv_left _ _ (by omega)]
    simpa only [shift] using squares (t/g)

end Four
