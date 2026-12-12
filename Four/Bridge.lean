import Four.Base

namespace Four

def Linked (x y : Nat) : Prop :=
  ∀ P : Int → Prop, (∀ t : Int, P (t+x) ↔ P t) → (∀ t : Int, P (t+y) ↔ P t) →
    P 0 → ∀ t, P t

def Wind (x y : Nat) (H V : Int → Int) (k p : Int) : Prop :=
  ∀ t : Int, seg H x t y - seg V y t x = k*p

def Budget (x y : Nat) (H V : Int → Int) (k p : Int) : Prop :=
  ∀ B : Int → Int, (∃ m : Nat, ∀ t, (B t).natAbs ≤ m) →
    ∃ t : Int, 2*(k*p) + seg B y t x ≤
      (y:Int)*(H t + H (t+y)) - (x:Int)*(V t + V (t+x)) + (x:Int)*B t

def LocalData (x y : Nat) (h v H V : Int → Int) (r : Int) : Prop :=
  ∀ t : Int,
    let a := H t + H (t+y)
    let b := V t + V (t+x)
    Pattern (h t) (v t) (h (t+y)) (v (t+x)) ∧
    a ≤ 4*r ∧ a-b ≤ 6*r ∧ (v t = 2 → a ≤ 2*r) ∧ (h t = 2 → v t = 3 → a-b ≤ 2*r)

end Four
