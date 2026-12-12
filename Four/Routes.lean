import Four.Form

namespace Four

private theorem reverse_edge {a b p q : Int} (hp : p = 4*q+1) (hq : 1 < q)
    (h : (b-a)%p = p-q) : (a-b)%p = q := by
  rw [show a-b = 0-(b-a) by omega, Int.sub_emod, Int.zero_emod, h,
      ← Int.add_emod_self (a := 0-(p-q)), show 0-(p-q)+p = q by omega,
      Int.emod_eq_of_lt (by omega) (by omega)]

private theorem cross_edge {a b d p q : Int} (hp : p = 4*q+1) (hq : 1 < q)
    (h : (b-a)%p = 2*q+1) (v : (d-a)%p = p-q) : (d-b)%p = q := by
  rw [show d-b = (d-a)-(b-a) by omega, Int.sub_emod, h, v,
      show p-q-(2*q+1) = q by omega, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Along the oriented square, tight edges give a two-step path from
t+x to t, and a single step increasing the vertical coordinate. -/
theorem routes {x y : Nat} {p q m : Int} {c : Int → Int}
    (hp : p = 4*q+1) (hq : 1 < q) (hc : Form x y p q m c) (f : Int → Int)
    (go : ∀ a b : Int, ((b-a).natAbs ∈ [x,y,y-x,x-y,x+y]) →
      (c b-c a)%p = q → f a ≤ f b) :
    (∀ t : Int, f (t+x) ≤ f t) ∧
    (∀ t : Int, f t ≤ f (t+y - reverseMark (ranks p q c y) t * x)) := by
  obtain ⟨h, same, _, v, _⟩ := hc
  constructor
  · intro t
    by_cases e : ranks p q c y t = 3
    · -- A reverse vertical step gives t+x → t+y → t.
      have rev := v t
      rw [if_pos e] at rev
      apply Int.le_trans (go (t+x) (t+y) (by simp; omega)
        (cross_edge hp hq (h t) rev))
      exact go (t+y) t (by simp; omega) (reverse_edge hp hq rev)
    · -- Otherwise the route is t+x → t+x+y → t.
      have forward := v (t+x)
      rw [same t, if_neg e] at forward
      apply Int.le_trans (go (t+x) (t+x+y) (by simp; omega) forward)
      apply go (t+x+y) t (by simp; omega)
      apply reverse_edge hp hq
      rw [show c (t+x+y)-c t = (c (t+x+y)-c (t+x)) + (c (t+x)-c t) by omega,
          Int.add_emod, forward, h t, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  · intro t
    unfold reverseMark
    by_cases e : ranks p q c y t = 3
    · rw [if_pos e, Int.one_mul]
      have rev := v t
      rw [if_pos e] at rev
      have back := h (t+y-x)
      rw [show t+y-x+x = t+y by omega] at back
      apply go t (t+y-x) (by simp; omega)
      rw [show c (t+y-x)-c t = (c (t+y)-c t) - (c (t+y)-c (t+y-x)) by omega,
          Int.sub_emod, rev, back, show p-q-(2*q+1) = q by omega,
          Int.emod_eq_of_lt (by omega) (by omega)]
    · rw [if_neg e, Int.zero_mul, Int.sub_zero]
      exact go t (t+y) (by simp; omega) (by rw [v, if_neg e])

end Four
