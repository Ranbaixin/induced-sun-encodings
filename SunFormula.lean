module
public import Std

/-!
# First-true branch choices for three-literal clauses

The three positions are occurrence indices, so the same signed variable may
occur at several positions. The extra earlier-true bans refine the existential
construction of B756 §2 to a bijection. We work at the level of segment
choices. The three one-path segments make no choices and contribute no bans.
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

def IsFirst (a : Assignment q) (c : Clause q) (i : Pos) : Prop :=
  TrueAt a c i ∧ ∀ k, k < i → ¬ TrueAt a c k

/-- A ban identifies two paths. In the last constructor the source occurrence
    k is retained even if two occurrences refer to the very same path. -/
inductive Ban (q r : Nat) where
  | varBoth (x : Fin q)
  | clauseBoth (j : Fin r) (i k : Pos)
  | falseAt (j : Fin r) (i : Pos)
  | earlier (j : Fin r) (i k : Pos)

def Hit (F : Formula q r) (a : Assignment q) (p : Picks r) : Ban q r → Prop
  | .varBoth x => a x = false ∧ a x = true
  | .clauseBoth j i k => p j = i ∧ p j = k
  | .falseAt j i => p j = i ∧ a (F j i).idx = (!(F j i).value)
  | .earlier j i k => p j = i ∧ TrueAt a (F j) k

def increasing : List (Pos × Pos) := [(0, 1), (0, 2), (1, 2)]

theorem mem_increasing : ∀ i k : Pos, (i, k) ∈ increasing ↔ i < k := by
  decide

def crossBans (q : Nat) (j : Fin r) : List (Ban q r) :=
  (List.finRange 3).map (Ban.falseAt (q := q) j) ++
    increasing.map (fun ik => Ban.earlier (q := q) j ik.2 ik.1)

def clauseBans (q : Nat) (j : Fin r) : List (Ban q r) :=
  increasing.map (fun ik => Ban.clauseBoth (q := q) j ik.1 ik.2) ++ crossBans q j

def bans (q r : Nat) : List (Ban q r) :=
  (List.finRange q).map (Ban.varBoth (r := r)) ++ (List.finRange r).flatMap (clauseBans q)

def Compatible (F : Formula q r) (a : Assignment q) (p : Picks r) : Prop :=
  ∀ b ∈ bans q r, ¬ Hit F a p b

theorem crossBans_length (q : Nat) (j : Fin r) : (crossBans q j).length = 6 := by
  simp only [crossBans, List.length_append, List.length_map, List.length_finRange] <;> rfl

theorem clauseBans_length (q : Nat) (j : Fin r) : (clauseBans q j).length = 9 := by
  simp only [clauseBans, List.length_append, List.length_map, crossBans_length] <;> rfl

/-- Counts records before allocating one private edge to each end of a pair.
    This includes one within-variable and three within-clause pairs per segment. -/
theorem bans_length (q r : Nat) : (bans q r).length = q + 9 * r := by
  have aux : ∀ js : List (Fin r), (js.flatMap (clauseBans q)).length = 9 * js.length := by
    intro js
    induction js with
    | nil => rfl
    | cons j js ih =>
      rw [List.flatMap_cons, List.length_append, clauseBans_length, ih, List.length_cons]
      omega
  simp only [bans, List.length_append, List.length_map, aux, List.length_finRange]

theorem distinct_sources (j : Fin r) (i k l : Pos) (h : k ≠ l) :
    (Ban.earlier j i k : Ban q r) ≠ Ban.earlier j i l := by
  intro e
  cases e
  exact h rfl

theorem cross_mem (j : Fin r) (b : Ban q r) (hb : b ∈ crossBans q j) :
    b ∈ bans q r := by
  unfold bans
  refine List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩))
  unfold clauseBans
  exact List.mem_append.mpr (.inr hb)

theorem not_opposite (x y : Bool) : x ≠ (!y) ↔ x = y := by
  cases x <;> cases y <;> decide

/-- Avoidance of the actual list of path pairs is exactly the first-true rule. -/
theorem compatible_iff_first (F : Formula q r) (a : Assignment q) (p : Picks r) :
    Compatible F a p ↔ ∀ j, IsFirst a (F j) (p j) := by
  constructor
  · intro h j
    constructor
    · apply (not_opposite _ _).mp
      intro he
      have hm : Ban.falseAt j (p j) ∈ crossBans q j := by
        unfold crossBans
        exact List.mem_append.mpr (.inl (List.mem_map.mpr
          ⟨p j, List.mem_finRange (p j), rfl⟩))
      exact h _ (cross_mem j _ hm) ⟨rfl, he⟩
    · intro k hk ht
      have hm : Ban.earlier j (p j) k ∈ crossBans q j := by
        unfold crossBans
        exact List.mem_append.mpr (.inr (List.mem_map.mpr
          ⟨(k, p j), (mem_increasing k (p j)).mpr hk, rfl⟩))
      exact h _ (cross_mem j _ hm) ⟨rfl, ht⟩
  · intro hf b hb
    unfold bans at hb
    rcases List.mem_append.mp hb with hv | hc
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
      change ¬ (a x = false ∧ a x = true)
      exact fun e => (by decide : false ≠ true) (e.1.symm.trans e.2)
    obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hc
    unfold clauseBans at hj
    rcases List.mem_append.mp hj with hs | hx
    · obtain ⟨⟨i, k⟩, hik, rfl⟩ := List.mem_map.mp hs
      have hlt := (mem_increasing i k).mp hik
      change ¬ (p j = i ∧ p j = k)
      rintro ⟨hi, hk⟩
      exact (by decide : ∀ x y : Pos, x < y → x ≠ y) i k hlt (hi.symm.trans hk)
    unfold crossBans at hx
    rcases List.mem_append.mp hx with hn | he
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hn
      change ¬ (p j = i ∧ a (F j i).idx = (!(F j i).value))
      rintro ⟨hi, hv⟩
      subst i
      exact (not_opposite _ _).mpr (hf j).1 hv
    · obtain ⟨⟨k, i⟩, hki, rfl⟩ := List.mem_map.mp he
      change ¬ (p j = i ∧ TrueAt a (F j) k)
      rintro ⟨hi, ht⟩
      subst i
      exact (hf j).2 k ((mem_increasing k (p j)).mp hki) ht

def firstTrue (a : Assignment q) (c : Clause q) : Pos :=
  if TrueAt a c 0 then 0 else if TrueAt a c 1 then 1 else 2

theorem firstTrue_spec (a : Assignment q) (c : Clause q) (h : ∃ i, TrueAt a c i) :
    IsFirst a c (firstTrue a c) := by
  by_cases h₀ : TrueAt a c 0
  · rw [firstTrue, ite_eq_left h₀]
    exact ⟨h₀, fun k hk => False.elim ((by decide : ∀ i : Pos, ¬ i < 0) k hk)⟩
  rw [firstTrue, ite_eq_right h₀]
  by_cases h₁ : TrueAt a c 1
  · rw [ite_eq_left h₁]
    refine ⟨h₁, ?_⟩
    intro k hk
    have hz : k = 0 := (by decide : ∀ j : Pos, j < 1 → j = 0) k hk
    rw [hz]
    exact h₀
  rw [ite_eq_right h₁]
  constructor
  · obtain ⟨i, hi⟩ := h
    have ne₀ : i ≠ 0 := fun e => h₀ (e ▸ hi)
    have ne₁ : i ≠ 1 := fun e => h₁ (e ▸ hi)
    have eq : i = 2 := (by decide : ∀ j : Pos, j ≠ 0 → j ≠ 1 → j = 2) i ne₀ ne₁
    exact eq ▸ hi
  · intro k hk
    have casesK : k = 0 ∨ k = 1 := (by decide : ∀ j : Pos, j < 2 → j = 0 ∨ j = 1) k hk
    rcases casesK with rfl | rfl
    · exact h₀
    · exact h₁

theorem first_unique {a : Assignment q} {c : Clause q} {i k : Pos}
    (hi : IsFirst a c i) (hk : IsFirst a c k) : i = k := by
  have h₁ : ¬ i < k := fun e => hk.2 i e hi.1
  have h₂ : ¬ k < i := fun e => hi.2 k e hk.1
  exact (by decide : ∀ x y : Pos, (¬ x < y) → (¬ y < x) → x = y) i k h₁ h₂

def canonical (F : Formula q r) (a : Assignment q) : Picks r :=
  fun j => firstTrue a (F j)

theorem compatible_iff (F : Formula q r) (a : Assignment q) (p : Picks r) :
    Compatible F a p ↔ Satisfies F a ∧ p = canonical F a := by
  rw [compatible_iff_first]
  constructor
  · intro h
    have hs : Satisfies F a := fun j => ⟨p j, (h j).1⟩
    exact ⟨hs, funext fun j => first_unique (h j) (firstTrue_spec a (F j) (hs j))⟩
  · rintro ⟨hs, rfl⟩ j
    exact firstTrue_spec a (F j) (hs j)

theorem unique_extension (F : Formula q r) (a : Assignment q) (hs : Satisfies F a) :
    ∃ p, Compatible F a p ∧ ∀ p', Compatible F a p' → p' = p :=
  ⟨canonical F a, (compatible_iff F a _).mpr ⟨hs, rfl⟩,
    fun p' hp => ((compatible_iff F a p').mp hp).2⟩

abbrev Models (F : Formula q r) := {a : Assignment q // Satisfies F a}
abbrev Solutions (F : Formula q r) :=
  {s : Assignment q × Picks r // Compatible F s.1 s.2}

def extend (F : Formula q r) (a : Models F) : Solutions F :=
  ⟨(a.val, canonical F a.val), (compatible_iff F _ _).mpr ⟨a.property, rfl⟩⟩

def project (F : Formula q r) (s : Solutions F) : Models F :=
  ⟨s.val.1, ((compatible_iff F _ _).mp s.property).1⟩

/-- The maps are mutual inverses, including for an empty list of clauses. -/
theorem bijection (F : Formula q r) :
    (∀ a : Models F, project F (extend F a) = a) ∧
    (∀ s : Solutions F, extend F (project F s) = s) := by
  constructor
  · intro a
    rfl
  · intro s
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact ((compatible_iff F _ _).mp s.property).2.symm

end SunFormula
end
