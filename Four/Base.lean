import Std
namespace Four

def Sep (p q a b : Int) : Prop := q ≤ (b - a) % p ∧ (b - a) % p ≤ p - q

def Coloring (x y : Nat) (p q : Int) (c : Int → Int) : Prop :=
  (∀ t, 0 ≤ c t ∧ c t < p) ∧ ∀ t : Int,
    Sep p q (c t) (c (t+x)) ∧ Sep p q (c t) (c (t+y)) ∧
    Sep p q (c t) (c (t+x+y)) ∧ Sep p q (c (t+x)) (c (t+y))

noncomputable def ell (x : Nat) : Int := if x % 4 = 3 then x else (x:Int) - 2
noncomputable def num (x y : Nat) : Int := 2 * (y:Int) + ell x
noncomputable def den (x y : Nat) : Int := (num x y - 1) / 4

/-- Sum on n successive steps from t with stride a. -/
noncomputable def seg (f : Int → Int) (a t : Int) : Nat → Int :=
  Nat.rec 0 (fun n z => z + f (t + (n:Int)*a))

theorem seg_zero (f : Int → Int) (a t : Int) : seg f a t 0 = 0 := rfl
theorem seg_succ (f : Int → Int) (a t : Int) (n : Nat) :
    seg f a t (n+1) = seg f a t n + f (t + (n:Int)*a) := rfl

def Pattern (h v h' v' : Int) : Prop :=
  (h = 2 ∧ h' = 2 ∧ (v = 1 ∨ v = 3) ∧ v' = v) ∨
  (v = 2 ∧ v' = 2 ∧ (h = 1 ∨ h = 3) ∧ h' = h) ∨
  ((h = 1 ∨ h = 3) ∧ v = 4-h ∧ h' = v ∧ v' = h)

noncomputable def rk (q d : Int) : Int := if d < 2*q then 1 else if d < 3*q then 2 else 3
noncomputable def step (p q a b : Int) : Int := rk q ((b-a)%p)
noncomputable def err (p q a b : Int) : Int := 4*((b-a)%p) - step p q a b * p

def Clique (p q a b c d : Int) : Prop :=
  Sep p q a b ∧ Sep p q a c ∧ Sep p q a d ∧ Sep p q b c ∧ Sep p q b d ∧ Sep p q c d

end Four
