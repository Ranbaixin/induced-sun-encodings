module
public import Std

/-!
# Induced sun coding on weakly chordal graphs

The statement uses an explicit adjacency matrix domain and only elementary
definitions. The displayed graph size counts all vertices, including the
clique. A variable with no occurrence remains a bit of the assignment.
-/

@[expose] public section
namespace SunFormula

structure Literal (q : Nat) where
  idx : Fin q
  value : Bool

abbrev Pos := Fin 3
abbrev Clause (q : Nat) := Pos → Literal q
abbrev Formula (q r : Nat) := Fin r → Clause q
abbrev Assignment (q : Nat) := Fin q → Bool
abbrev Picks (r : Nat) := Fin r → Pos

variable {q r : Nat}

abbrev TrueAt (a : Assignment q) (c : Clause q) (i : Pos) : Prop :=
  a (c i).idx = (c i).value

def Satisfies (F : Formula q r) (a : Assignment q) : Prop :=
  ∀ j, ∃ i, TrueAt a (F j) i

end SunFormula

namespace SunWeak

variable {V : Type u} {E F : V → V → Prop} {B : V → Prop} {k : Nat}

/-- A simple graph with a clique B and maximum degree at most one on its
remaining vertices. The complement of B is implicit in the last field. -/
structure CliqueMatching (E : V → V → Prop) (B : V → Prop) : Prop where
  symm : ∀ x y, E x y → E y x
  irrefl : ∀ x, ¬ E x x
  clique : ∀ x y, B x → B y → x ≠ y → E x y
  matching : ∀ x y z, ¬ B x → ¬ B y → ¬ B z → E x y → E x z → y = z

/-- Simple graph complement, excluding loops. -/
def complement (E : V → V → Prop) (x y : V) : Prop := x ≠ y ∧ ¬ E x y

/-- Forward step on the cyclic order, including the wrap from k-1 to 0. -/
def nextTo (i j : Fin k) : Prop :=
  i.val + 1 = j.val ∨ i.val + 1 = j.val + k

def cycleAdj (i j : Fin k) : Prop := nextTo i j ∨ nextTo j i

/-- An injective enumeration with all and only the edges of a cycle. -/
structure InducedCycle (E : V → V → Prop) (f : Fin k → V) : Prop where
  size : 3 ≤ k
  inj : ∀ i j, f i = f j → i = j
  edges : ∀ i j, E (f i) (f j) ↔ cycleAdj i j

def NoLongHole (E : V → V → Prop) : Prop :=
  ∀ k : Nat, 5 ≤ k → ∀ f : Fin k → V, ¬ InducedCycle E f

def WeaklyChordal (E : V → V → Prop) : Prop :=
  NoLongHole E ∧ NoLongHole (complement E)

end SunWeak

namespace SunHost
universe u v w z
variable {X : Type w} {Y : Type z} {k : Nat}
def imageSet (f : Fin k → X) (s : X) : Prop := ∃ i, f i = s

/-- Restricted inverse laws avoid selecting an ordering for any set. -/
structure InverseOn (P : X → Prop) (Q : Y → Prop) (f : X → Y) (g : Y → X) : Prop where
  forward : ∀ x, P x → Q (f x) ∧ g (f x) = x
  backward : ∀ y, Q y → P (g y) ∧ f (g y) = y

/-- Exact finite cardinality by a complete, duplicate-free enumeration. -/
def HasCount (P : X → Prop) (n : Nat) : Prop :=
  ∃ d : Fin n → X, (∀ i j, d i = d j → i = j) ∧ ∀ x, P x ↔ imageSet d x

end SunHost

namespace SunCanonical

variable {k l : Nat} {V : Type}

abbrev Position (k : Nat) := Fin k ⊕ Fin k

def Next (i j : Fin k) : Prop :=
  j.val = i.val + 1 ∨ (i.val + 1 = k ∧ j.val = 0)

def Adj : Position k → Position k → Prop
  | .inl i, .inl j => i ≠ j
  | .inr _, .inr _ => False
  | .inr i, .inl j => j = i ∨ Next i j
  | .inl j, .inr i => j = i ∨ Next i j

structure Embedding (R : V → V → Prop) (f : Position k → V) : Prop where
  inj : ∀ i j, f i = f j → i = j
  adj_iff : ∀ i j, R (f i) (f j) ↔ Adj i j

def image (f : Position k → V) (x : V) : Prop := ∃ i, f i = x

def Induces (R : V → V → Prop) (k : Nat) (S : V → Prop) : Prop :=
  3 ≤ k ∧ ∃ f : Position k → V, Embedding R f ∧ S = image f

def SunImage (R : V → V → Prop) (S : V → Prop) : Prop :=
  ∃ k, Induces R k S

end SunCanonical

namespace SunCoding
open SunFormula SunCanonical SunHost
/-- Exact host size, a clique with a matching outside it, explicit bit
    coordinates and one unordered induced copy per satisfying assignment. -/
theorem inducedSunCoding (q r : Nat) (F : Formula q r) :
    ∃ A : Fin (11*q + 76*r + 6) → Fin (11*q + 76*r + 6) → Bool,
      let R := fun i j => A i j = true
      (∃ B, SunWeak.CliqueMatching R B) ∧ SunWeak.WeaklyChordal R ∧
      (∃ (p : Fin q → Fin (11*q + 76*r + 6))
         (f : Assignment q → Fin (11*q + 76*r + 6) → Prop)
         (g : (Fin (11*q + 76*r + 6) → Prop) → Assignment q),
        (∀ i j, p i = p j → i = j) ∧
        (∀ a i, f a (p i) ↔ a i = true) ∧
        (∀ S i, g S i = true ↔ S (p i)) ∧
        InverseOn (Satisfies F) (SunImage R) f g) ∧
      (∀ n, HasCount (Satisfies F) n ↔ HasCount (SunImage R) n) ∧
      (∃ n, n ≤ 2 ^ q ∧ HasCount (Satisfies F) n ∧ HasCount (SunImage R) n) := by sorry

/-- The fixed order is prescribed in advance, including for repeated literals.
    All images are counted once, independently of their possible embeddings. -/
theorem uniformSunCoding (q r : Nat) (F : Formula q r) :
    ∃ A : Fin (11*q + 228*r + 6) → Fin (11*q + 228*r + 6) → Bool,
      let R := fun i j => A i j = true
      (∃ B, SunWeak.CliqueMatching R B) ∧ SunWeak.WeaklyChordal R ∧
      (∀ k S, Induces R k S → k = 3*q + 43*r + 3) ∧
      (∃ (p : Fin q → Fin (11*q + 228*r + 6))
         (f : Assignment q → Fin (11*q + 228*r + 6) → Prop)
         (g : (Fin (11*q + 228*r + 6) → Prop) → Assignment q),
        (∀ i j, p i = p j → i = j) ∧
        (∀ a i, f a (p i) ↔ a i = true) ∧
        (∀ S i, g S i = true ↔ S (p i)) ∧
        InverseOn (Satisfies F) (SunImage R) f g) ∧
      (∀ n, HasCount (Satisfies F) n ↔ HasCount (SunImage R) n) ∧
      (∃ n, n ≤ 2 ^ q ∧ HasCount (Satisfies F) n ∧ HasCount (SunImage R) n) := by sorry

end SunCoding
end
