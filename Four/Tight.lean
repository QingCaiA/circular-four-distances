import Four.Local

namespace Four

/-- At one spare unit, opposite horizontal edges force a joint lower
bound on the errors of the two vertical edges. -/
theorem tight {p q a b c d : Int} (hq : 1 < q) (hp : p = 4*q+1)
    (cl : Clique p q a b c d) (hh : step p q a b = 2) :
    let H := err p q a b
    let V := err p q a c
    let W := err p q b d
    (H = 2 ∨ H = -2) ∧ (H=2 → (b-a)%p=2*q+1) ∧ V+W ≥ -2 := by
  obtain ⟨ab, ac⟩ := rank_range (r:=1) (by omega) hp (by omega) hq cl
  rw [hh] at ab
  simp only [err, hh]
  refine ⟨by omega, by omega, ?_⟩
  have bounds := local_bounds (r:=1) (by omega) hp (by omega) hq cl
  obtain ⟨pat, curl, _, _, _, last⟩ := bounds
  rw [hh] at pat
  unfold Pattern at pat
  have vw : step p q b d = step p q a c := by omega
  have va : step p q a c = 1 ∨ step p q a c = 3 := by omega
  clear pat
  rw [vw]
  have bd := cl.2.2.2.2.1
  unfold Sep at bd
  by_cases hv : step p q a c = 3
  · rw [hv] at ac ⊢
    have wb : 3*q ≤ (d-b)%p := by
      have e := vw.trans hv
      unfold step rk at e
      split at e <;> first | contradiction | split at e <;> first | contradiction | omega
    have u := last hh hv
    clear last
    simp only [err, hh, hv] at u curl
    apply Classical.byContradiction
    intro bad
    have hb : (b-a)%p = 2*q := by omega
    have hw : (d-b)%p = 3*q := by omega
    have eq : (d-a)%p = ((b-a)%p + (d-b)%p)%p := by
      rw [← Int.add_emod, show b-a+(d-b) = d-a by omega]
    rw [hb, hw, show 2*q + 3*q = (q-1)+p by omega,
      Int.add_emod_self, Int.emod_eq_of_lt (a := q-1) (by omega) (by omega)] at eq
    have ad := cl.2.2.1
    unfold Sep at ad
    omega
  · have hv1 : step p q a c = 1 := by omega
    rw [hv1] at ac ⊢
    omega

end Four
