import Four.Bridge

namespace Four

/-- A bounded discrete derivative. No invariant mean or periodicity is needed. -/
private def Bal (f : Int → Int) : Prop :=
  ∃ (g : Int → Int) (m : Nat), (∀ t, (g t).natAbs ≤ m) ∧ ∀ t, f t = g (t+1) - g t

private theorem Bal.add {f g : Int → Int} (hf : Bal f) (hg : Bal g) :
    Bal (fun t => f t + g t) := by
  obtain ⟨a, m, ha, ua⟩ := hf
  obtain ⟨b, n, hb, ub⟩ := hg
  refine ⟨fun t => a t + b t, m+n, fun t => ?_, fun t => ?_⟩
  · exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (ha t) (hb t))
  · dsimp only
    rw [ua, ub]
    omega

private theorem Bal.sub {f g : Int → Int} (hf : Bal f) (hg : Bal g) :
    Bal (fun t => f t - g t) := by
  obtain ⟨a, m, ha, ua⟩ := hf
  obtain ⟨b, n, hb, ub⟩ := hg
  refine ⟨fun t => a t - b t, m+n, fun t => ?_, fun t => ?_⟩
  · exact Nat.le_trans (Int.natAbs_sub_le ..) (Nat.add_le_add (ha t) (hb t))
  · dsimp only
    rw [ua, ub]
    omega

private theorem Bal.scale {f : Int → Int} (hf : Bal f) (k : Int) :
    Bal (fun t => k * f t) := by
  obtain ⟨a, m, ha, ua⟩ := hf
  refine ⟨fun t => k * a t, k.natAbs*m, fun t => ?_, fun t => ?_⟩
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (ha t)
  · dsimp only
    rw [ua, Int.mul_sub]

private theorem Bal.some_nonpos {f : Int → Int} (hf : Bal f) : ∃ t, f t ≤ 0 := by
  obtain ⟨a, m, ha, ua⟩ := hf
  apply Classical.byContradiction
  intro bad
  have h (n : Nat) : a 0 + (n : Int) ≤ a n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have b : ¬ f n ≤ 0 := fun hn => bad ⟨n, hn⟩
      rw [ua] at b
      rw [Int.ofNat_succ]
      omega
  have z := h (2*m+1)
  have w := ha ((2*m+1 : Nat) : Int)
  have v := ha 0
  omega

private theorem bal_shift {f : Int → Int} (hf : ∃ m : Nat, ∀ t, (f t).natAbs ≤ m) (a : Nat) :
    Bal (fun t => f (t + a) - f t) := by
  induction a with
  | zero => exact ⟨fun _ => 0, 0, by simp, by simp⟩
  | succ a ih =>
    obtain ⟨m, hm⟩ := hf
    have u : Bal (fun t : Int => f (t + 1 + a) - f (t + a)) :=
      ⟨fun t => f (t+a), m, fun t => hm _, fun _ => rfl⟩
    have e := ih.add u
    have d : (fun t : Int => f (t + a.succ) - f t) =
        (fun t : Int => f (t + a) - f t + (f (t+1+a) - f (t+a))) := by
      funext t
      rw [show t + (a.succ:Int) = t+1+a by omega]
      omega
    rw [d]
    exact e

private theorem bal_seg {f : Int → Int} (hf : ∃ m : Nat, ∀ t, (f t).natAbs ≤ m) (a n : Nat) :
    Bal (fun t => seg f a t n - (n:Int)*f t) := by
  induction n with
  | zero => exact ⟨fun _ => 0, 0, by simp, by simp [seg_zero, seg_succ]⟩
  | succ n ih =>
    have e := ih.add (bal_shift hf (n*a))
    have d : (fun t : Int => seg f a t n.succ - (n.succ:Int)*f t) =
        (fun t : Int => seg f a t n - (n:Int)*f t + (f (t+↑(n*a)) - f t)) := by
      funext t
      rw [seg_succ, Int.ofNat_succ, Int.add_mul, Int.one_mul, Int.ofNat_mul]
      omega
    rw [d]
    exact e

private theorem bal_pair {f : Int → Int} (hf : ∃ m : Nat, ∀ t, (f t).natAbs ≤ m) (a n : Nat) :
    Bal (fun t => 2 * seg f a t n - (n:Int)*(f t + f (t+n))) := by
  have e := ((bal_seg hf a n).scale 2).sub ((bal_shift hf n).scale n)
  have d : (fun t : Int => 2 * seg f a t n - (n:Int)*(f t + f (t+n))) =
      (fun t : Int => 2*(seg f a t n - (n:Int)*f t) - (n:Int)*(f (t+n)-f t)) := by
    funext t
    rw [Int.mul_add, Int.mul_sub (n:Int)]
    omega
  rw [d]
  exact e

theorem budget {x y : Nat} {H V : Int → Int} {k p : Int} (w : Wind x y H V k p)
    (bh : ∃ m : Nat, ∀ t, (H t).natAbs ≤ m)
    (bv : ∃ m : Nat, ∀ t, (V t).natAbs ≤ m) :
    Budget x y H V k p := by
  intro B b
  obtain ⟨t, ht⟩ := (((bal_pair bh x y).sub (bal_pair bv y x)).add
    (bal_seg b y x)).some_nonpos
  refine ⟨t, ?_⟩
  have hw := w t
  omega

end Four
