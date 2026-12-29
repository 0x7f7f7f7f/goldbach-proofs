import Conjectures.LanglandsBridges.CubicProfileEndpointRanks.Coordinates

section
/- Associative words and their right-nested signed commutators. -/
noncomputable section
namespace EPR
def word {D : Type} [Monoid D] (X : U → D) (l : List U) : D := (l.map X).prod

def comb {D : Type} [Ring D] (X : U → D) : List U → D
  | [] => 0
  | [i] => X i
  | i :: j :: l => X i * comb X (j :: l) - (-1 : D) ^ (j :: l).length * (comb X (j :: l) * X i)

variable (K : Type) [Field K] {D : Type} [Ring D] [Algebra K D] (X : U → D)

def Letters : Prop :=
  ∃ p : U → D, ∀ i j, X i * X j + X j * X i = ∑ t : U, (C i j t : K) • p t

def Universal : Prop :=
  Letters K X ∧ ∀ (E : Type) [Ring E] [Algebra K E] (Y : U → E),
    Letters K Y → ∃ f : D →ₐ[K] E, ∀ i, f (X i) = Y i

def words (n : ℕ) : Submodule K D :=
  Submodule.span K {z | ∃ l : List U, l.length = n ∧ z = word X l}

def lies (n : ℕ) : Submodule K D :=
  Submodule.span K {z | ∃ l : List U, l.length = n ∧ z = comb X l}

theorem words_module_finite (n : ℕ) : Module.Finite K ↥(words K X n) := by
  have h : {z | ∃ l : List U, l.length = n ∧ z = word X l} ⊆
      Set.range (fun c : Fin n → U => word X (List.ofFn c)) := by
    rintro _ ⟨l,rfl,rfl⟩
    exact ⟨l.get, by simp⟩
  exact Module.Finite.span_of_finite K ((Set.finite_range _).subset h)

theorem lies_module_finite (n : ℕ) : Module.Finite K ↥(lies K X n) := by
  have h : {z | ∃ l : List U, l.length = n ∧ z = comb X l} ⊆
      Set.range (fun c : Fin n → U => comb X (List.ofFn c)) := by
    rintro _ ⟨l,rfl,rfl⟩
    exact ⟨l.get, by simp⟩
  exact Module.Finite.span_of_finite K ((Set.finite_range _).subset h)

variable {K}
theorem word_append {D : Type} [Monoid D] (X : U → D) (l m : List U) :
    word X (l ++ m) = word X l * word X m := by simp [word]

theorem word_cons {D : Type} [Monoid D] (X : U → D) (i : U) (l : List U) :
    word X (i::l) = X i * word X l := by simp [word]

end EPR
end
end

section
/- The PBW alphabet is ordered first by positive weight, then by an
   arbitrary basis index. Odd letters are not repeated in ordered words. -/
noncomputable section
namespace EPR.PBW

abbrev Letter (l : ℕ → ℕ) := Σₗ i : ℕ, Fin (l (i+1))

variable {l : ℕ → ℕ}
def degree (a : Letter l) : ℕ := a.fst + 1
def weight (s : List (Letter l)) : ℕ := (s.map degree).sum
def before (a b : Letter l) : Prop := a < b ∨ (a = b ∧ Even (degree a))
def Ordered (s : List (Letter l)) : Prop := s.Pairwise before
abbrev Sorted (l : ℕ → ℕ) (n : ℕ) := {s : List (Letter l) // Ordered s ∧ weight s = n}

theorem degree_pos (a : Letter l) : 0 < degree a := Nat.succ_pos _

theorem degree_mono : Monotone (degree (l := l)) := by
  intro a b hab
  rcases Sigma.Lex.le_def.mp hab with h | ⟨h,_⟩
  · exact Nat.add_le_add_right (le_of_lt h) _
  · exact Nat.add_le_add_right (le_of_eq h) _

theorem before_le {a b : Letter l} (h : before a b) : a ≤ b := by
  rcases h with h | ⟨h,_⟩
  · exact le_of_lt h
  · exact le_of_eq h

theorem before_trans {a b c : Letter l} (ab : before a b) (bc : before b c) : before a c := by
  rcases ab with ab | ⟨rfl,_⟩
  · exact Or.inl (ab.trans_le (before_le bc))
  · exact bc

@[simp] theorem weight_nil : weight ([] : List (Letter l)) = 0 := rfl

@[simp] theorem weight_cons (a : Letter l) (s : List (Letter l)) :
    weight (a::s) = degree a + weight s := by simp [weight]

theorem weight_append (s t : List (Letter l)) : weight (s ++ t) = weight s + weight t := by
  simp [weight]

theorem ordered_cons {a : Letter l} {s : List (Letter l)} :
    Ordered (a :: s) ↔ (∀ b ∈ s, before a b) ∧ Ordered s := List.pairwise_cons

end EPR.PBW
end
end

section
noncomputable section
namespace EPR
variable {K D : Type} [Field K] [Ring D] [Algebra K D]

def quadratic (X : U → D) (t : U) : D :=
  X (recL t) * X (recR t) + X (recR t) * X (recL t)

theorem C_dual (i j : U) :
    (C (recL i) (recR i) j : K) = if j = i then 1 else 0 := by
  rw [C₂₃, C₁₂, C_rec]

theorem letters_iff {X : U → D} : Letters K X ↔
    ∀ i j, X i * X j + X j * X i = ∑ t : U, (C i j t : K) • quadratic X t := by
  constructor
  · rintro ⟨p,h⟩
    have eq : quadratic X = p := by
      funext t
      rw [quadratic, h]
      simp [C_dual, ite_smul]
    rw [eq]; exact h
  · exact fun h => ⟨_, h⟩

section
open FreeAlgebra
variable (K : Type) [Field K]

def rel : FreeAlgebra K U → FreeAlgebra K U → Prop :=
  fun u v => ∃ i j : U, u = ι K i * ι K j + ι K j * ι K i ∧
    v = ∑ t : U, (C i j t : K) • quadratic (ι K) t

def relations : RingCon (FreeAlgebra K U) := ringConGen (rel K)
abbrev Env := (relations K).Quotient
def gen (i : U) : Env K := (relations K).mkₐ K (ι K i)

theorem gen_letters : Letters K (gen K) := by
  apply letters_iff.mpr
  intro i j
  have he : relations K (ι K i * ι K j + ι K j * ι K i)
      (∑ t : U, (C i j t : K) • quadratic (ι K) t) :=
    RingConGen.Rel.of _ _ ⟨i,j,rfl,rfl⟩
  have hh := (relations K).eq.mpr he
  change (relations K).mkₐ K _ = (relations K).mkₐ K _ at hh
  simpa only [map_add, map_mul, map_sum, map_smul, quadratic, gen] using hh

theorem gen_universal : Universal K (gen K) := by
  refine ⟨gen_letters K, ?_⟩
  intro E _ _ Y hY
  let f := FreeAlgebra.lift K Y
  have hf : relations K ≤ RingCon.ker f.toRingHom := by
    apply RingCon.ringConGen_le.mpr
    rintro u v ⟨i,j,rfl,rfl⟩
    change f _ = f _
    simp only [f, map_add, map_mul, map_sum, map_smul, quadratic,
      FreeAlgebra.lift_ι_apply]
    exact letters_iff.mp hY i j
  refine ⟨RingCon.liftₐ _ f hf, fun i => ?_⟩
  change RingCon.liftₐ _ f hf (↑(ι K i) : Env K) = _
  rw [RingCon.liftₐ_mk]
  exact FreeAlgebra.lift_ι_apply Y i
end

end EPR
end
end
