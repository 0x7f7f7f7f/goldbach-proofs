import Conjectures.Bsd.PortErStripZeroFree.L018
import Conjectures.Bsd.PortErStripZeroFree.L035
import Conjectures.Bsd.PortErStripZeroFree.L037
import Conjectures.Bsd.PortErStripZeroFree.L041
import Conjectures.Bsd.PortErStripZeroFree.L045
import Conjectures.Bsd.PortErStripZeroFree.L052

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Categories/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory MonoidalCategory Filter Topology Statement Bridge
open scoped NNReal
variable {Z : Flow}

section
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin} [World L]

variable (C L) in
structure Completion extends Bridge.Cocone (factor C) L where
  perm_φ {κ : Type} [Finite κ] (g : Equiv.Perm Site) (l h) (X : SumSubobject _ κ) : perm g (φ l h X) = φ (l.map (Prod.map g id))
    (h.map (g.injective.prodMap Function.injective_id)) (push (eqToHom (word_map (U := factor C) (g := Prod.map g id) (fun _ => rfl) l)) X)
  bdl {κ : Type} [Finite κ] (l h) (X : SumSubobject _ κ) : Bdl (φ l h X)
  ht_eq {κ : Type} [Finite κ] (l h) {X : SumSubobject _ κ} : Sat X ⊤ → ht (φ l h X) = -(Bridge.size Statement.Numbers.degree) X
  near_iff {κ : Type} [Finite κ] (l h) {X' X : SumSubobject _ κ} {Q : C} (a m) : Sat X' ⊤ → Sat X ⊤ → IsQuot X' X Q →
    (SlopesNear (fun _ => 0) (φ l h X') (φ l h X) a m ↔ Bridge.Near Q a m)
  dense {κ : Type} [Finite κ] {Y : L.Sub κ} : Bdl Y → ∀ ε > 0, ∃ l X, toCocone.Has l X ∧ dist X Y < ε ∧ ht X < ht Y + ε

def Completion.chart (K : Completion C L) (s : Site) {W : C} (h : Spectator W) : Chart L W := (K.φ [(s, ⟨W, h⟩)] (by simp)).pull (ρ_ W).inv

def Completion.Saturated (K : Completion C L) : Prop :=
  ∀ ⦃κ : Type⦄ [Finite κ] ⦃Y : L.Sub κ⦄, Neutral Y → ∀ ε > 0, ∃ l X, K.Has l X ∧ Neutral X ∧ dist X Y < ε

abbrev Completion.family {F : Family Z} (K : Completion F.C L) (s : Site) (h : Spectator F.W) : RiemannRochFamily.Family Z :=
  ⟨L, fun z => K.chart s h (auxiliaryTransform (F.A z))⟩

structure Solved (F : Family Z) (K : Completion F.C L) where
  spec : Spectator F.W
  site : Site
  ξ : ℕ → ℝ
  L' : Lin
  [world : World L']
  Λ : ModelUltralimit (hyperfilter ℕ) (fun _ => L) (fun n => (ξ n).exp) L'
  A : Z → L'.Sub Unit
  to_A (z) : Λ.To (fun n => K.chart site spec (auxiliaryTransform (F.A (z * Z.real (ξ n))))) (A z)
  σ : Sections Λ.constants A
  off : site ∉ σ.sites
  thin : ∃ t : ℕ → List (Site × {W : F.C // Spectator W}), ∀ {κ : Type} [Finite κ] (k) {G : L'.Sheaf κ}, σ.Dom G →
    ∃ X, Λ.To X (σ.Γ k G) ∧ ∀ n, Neutral (X n) ∧ ∃ l, K.Has l (X n) ∧ ∀ a ∈ l, a.1 ∈ σ.sites → a ∈ t n

instance fgx715_1 : FoundationFieldType (@Solved.world) := @Solved.world

structure IsModelBumpKernel {C : Constants L} {A : Z → L.Sub Unit} (σ : Sections C A) (K : ∀ k : ℕ, (Z → ℝ) → L.Sub (Fin k)) (ψ : Z → ℝ) : Prop
    extends IsProfile ψ where
  continuous : Continuous ψ
  mass_pos : 0 < ∫ z, ψ z
  balanced : ∫ z, Z.exp z * ψ z = ∫ z, ψ z
  ht_le : ∃ c, ∀ h > 0, ∀ (u : Z) (k : ℕ), ∀ w ∈ Set.Icc (0 : ℝ) k, let Y := K k (fun z => h * ψ (z * u⁻¹)) ⊓ σ.T k w
    Bdl Y ∧ ht Y ≤ h * Z.exp u * ((∫ z, ψ z) * w + c * h)

structure ModelKernelFamily (π : Primes Z) {C : Constants L} {A : Z → L.Sub Unit} (σ : Sections C A) where
  K (k : ℕ) (ψ : Z → ℝ) : L.Sub (Fin k)
  algebraic {ψ} (k) : IsProfile ψ → C.algebraic A (K k ψ) ∧ On σ.sites (K k ψ)
  comap_widen {ψ j k} (h : j ≤ k) : IsProfile ψ → (K k ψ).comap (.widen h) = K j ψ
  rk_eq {ψ} {k : ℕ} {w : ℝ} : IsProfile ψ → 0 ≤ w → w ≤ k → rk (K k ψ ⊓ σ.T k w) = max (w - ∫ z, ψ z) 0
  sup {ψ ψ'} (k) : IsProfile ψ → IsProfile ψ' → K k (ψ ⊔ ψ') = K k ψ ⊓ K k ψ'
  translate (u : Z) : ∃ tr : PartialRankEmbedding (C.algebraic A) L, (∀ {κ : Type} [Finite κ] (X : L.Sub κ), C X → tr X = X) ∧
    (∀ g z, tr (perm g (A z)) = perm g (A (z * u))) ∧ ∀ k ψ, IsProfile ψ → tr (K k ψ) = K k fun z => ψ (z * u⁻¹)
  exists_bump : ∀ V ∈ 𝓝 (1 : Z), ∃ ψ, IsModelBumpKernel σ K ψ ∧ tsupport ψ ⊆ V
  weil {ψ} : IsModelBumpKernel σ K ψ → π.Weil ψ

end

section
variable {S D : Type} [SmallCategory S] [MonoidalCategory S] [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D]
  [Statement.Rules D] (ι : S ⥤ D) [ι.Monoidal] {U V V' W : S} {κ ν : Type} [Finite κ] [Finite ν]

def subobjectTensor (X : SumSubobject (ι.obj V) κ) (Y : SumSubobject (ι.obj V') ν) : SumSubobject (ι.obj (V ⊗ V')) (κ × ν) := push (Functor.LaxMonoidal.μ ι V V') (Bridge.tensor X Y)

def sim (m : κ → (U ⟶ V)) : SumSubobject (ι.obj V) κ := im fun i => ι.map (m i)

structure OnSums (A : Z → Subobject (ι.obj W)) where
  T : ℝ≥0 ⥤ S
  increasing {w w'} (h : w ⟶ w') : Mono (ι.map (T.map h))
  rank_T (w) : rank (ι.obj (T.obj w)) = w
  Reg (V : S) : Class (lin (ι.obj V))
  spec : Spectator (ι.obj W)
  reg_code (z) : Reg W (auxiliaryTransform (A z))
  reg_sim {κ : Type} [Finite κ] {U V} (m : κ → (U ⟶ V)) : Spectator (ι.obj V) → Reg V (sim ι m)
  reg_closed {κ : Type} [Finite κ] {V} {X : SumSubobject (ι.obj V) κ} : Spectator (ι.obj V) →
    (∀ ε > 0, ∃ (Q : S) (Y : SumSubobject _ (κ × Unit)), Spectator (ι.obj Q) ∧ Reg (V ⊗ Q) Y ∧ (Bridge.size Statement.Numbers.rank) (Y ⊔ subobjectTensor ι X ⊤) - (Bridge.size Statement.Numbers.rank) (Y ⊓ subobjectTensor ι X ⊤) < ε) → Reg V X
  reg_step {κ : Type} [Finite κ] {V E E' a} {Y' X Y : SumSubobject (ι.obj V) κ} : Spectator (ι.obj V) → Reg V Y' → Reg V Y → Sat Y' ⊤ → Sat X ⊤ → Sat Y ⊤ →
    IsQuot Y' X E → IsQuot X Y E' → (∀ᵐ s ∂Statement.slopes E, a ≤ s) → (∀ᵐ s ∂Statement.slopes E', s < a) → Reg V X
  regular_tensor {κ ν : Type} [Finite κ] [Finite ν] {U V V'} {X : SumSubobject (ι.obj V) κ} (m : ν → (U ⟶ V')) : Spectator (ι.obj V) → Spectator (ι.obj V') →
    (Reg (V ⊗ V') (subobjectTensor ι X (sim ι m)) ↔ Reg V X ∨ (Bridge.size Statement.Numbers.rank) (sim ι m) = 0)
  reg_iso {κ : Type} [Finite κ] {V V'} {X : SumSubobject (ι.obj V) κ} (e : V ≅ V') : Spectator (ι.obj V) → Reg V X → Reg V' (push (ι.map e.hom) X)
  Γ (w : ℝ≥0) {V : S} {κ : Type} [Finite κ] (F : SumSubobject (ι.obj V) κ) (X : SumSubobject (ι.obj (T.obj w ⊗ V)) κ) : Prop
  exists_Γ {κ ν : Type} [Finite κ] [Finite ν] {V} {Y : SumSubobject (ι.obj V) κ} (f : Mat κ ν) : Spectator (ι.obj V) → Reg V Y → Sat Y ⊤ →
    ∃ Q, Spectator (ι.obj Q) ∧ ∀ w, ∃ X, Γ w (subobjectTensor ι (Y.map f) (⊤ : SumSubobject (ι.obj Q) Unit)) X
  strict {κ : Type} [Finite κ] {w V X} {F : SumSubobject (ι.obj V) κ} : Γ w F X → ∃ (U : S) (m : κ → (U ⟶ _)), sim ι m = X
  mono {κ : Type} [Finite κ] {w V X Y} {F G : SumSubobject (ι.obj V) κ} : Γ w F X → Γ w G Y → F ≤ G → X ≤ Y
  inf {κ : Type} [Finite κ] {w V X Y} {F G : SumSubobject (ι.obj V) κ} : Γ w F X → Γ w G Y → Γ w (F ⊓ G) (X ⊓ Y)
  comap {κ ν : Type} [Finite κ] [Finite ν] {w V X} {F : SumSubobject (ι.obj V) κ} (f : Mat ν κ) : Γ w F X → Γ w (F.comap f) (X.comap f)
  map {κ ν : Type} [Finite κ] [Finite ν] {w V X} {F : SumSubobject (ι.obj V) κ} (f : Mat κ ν) : Γ w F X → F ⊓ .ker f = ⊥ → Γ w (F.map f) (X.map f)
  product {κ ν : Type} [Finite κ] [Finite ν] {w U V V' X} {F : SumSubobject (ι.obj V) κ} (m : ν → (U ⟶ V')) : Spectator (ι.obj V') → Γ w F X →
    Γ w (subobjectTensor ι F (sim ι m)) (push (ι.map (α_ _ V V').hom) (subobjectTensor ι X (sim ι m)))
  iso {κ : Type} [Finite κ] {w V V' X} {F : SumSubobject (ι.obj V) κ} (e : V ≅ V') : Γ w F X → Γ w (push (ι.map e.hom) F) (push (ι.map (_ ◁ e.hom)) X)
  constant {κ : Type} [Finite κ] {U V} (w) (m : κ → (U ⟶ V)) : Spectator (ι.obj V) → Γ w (sim ι m) (sim ι fun i => T.obj w ◁ m i)
  width {κ : Type} [Finite κ] {w w' V X} {F : SumSubobject (ι.obj V) κ} (h : w ⟶ w') : Γ w' F X →
    ∃ Y, Γ w F Y ∧ push (ι.map (T.map h ▷ V)) Y = X ⊓ push (ι.map (T.map h ▷ V)) ⊤
  riemann_roch {κ : Type} [Finite κ] {w V X E} {F : SumSubobject (ι.obj V) κ} : Γ w F X → IsQuot ⊥ F E → (Bridge.size Statement.Numbers.rank) X = h₀ E w
  generation {κ ν : Type} [Finite κ] [Finite ν] {w w' V X E} {F : SumSubobject (ι.obj V) κ} (f : Mat κ ν) (h : w ⟶ w') : Γ w' F X → IsQuot ⊥ F E →
    ((w' : ℝ) - w) * (Bridge.size Statement.Numbers.rank) (F.map f) - ((Bridge.size Statement.Numbers.rank) (X.map f) - (Bridge.size Statement.Numbers.rank) (X.map f ⊓ push (ι.map (T.map h ▷ V)) ⊤)) ∈ Set.Icc 0 (h₁ E w)
  exactness {κ ν : Type} [Finite κ] [Finite ν] {w V X Y E} {F : SumSubobject (ι.obj V) κ} {f : Mat κ ν} : Γ w F X → Γ w (F.map f) Y →
    IsQuot ⊥ (F ⊓ .ker f) E → (Bridge.size Statement.Numbers.rank) Y - (Bridge.size Statement.Numbers.rank) (Y ⊓ X.map f) ≤ h₁ E w

end

def FamiliesHaveLimits : Prop := ∀ (Z : Flow) (F : Family Z) (ξ) (Λ : LimitCategory (fun _ => F.C) ξ), (∀ z, IsSubbundle (F.A z)) →
  (∃ c, ∀ z, Statement.height (F.A z) ≤ c * Z.exp z) →
    ∀ z, ∃ A : Subobject (Λ.strict.obj F.copies), IsSubbundle A ∧ Λ.HasSubobjectLimit (fun n => F.A (z * Z.real (ξ n))) A

def LimitsAreSaturated : Prop := ∀ (Z : Flow) (F : Family Z) (G : F.RescaledLimit) (L : Lin) [World L] (K : Completion G.family.C L), K.Saturated

def RescaledLimitExists : Prop := ∀ (Z : Flow) (π : AnyPrimes Z) (F : Family Z) (τ : Twists F.C π.P), F.IsAnyCode π τ →
  ∃ G : F.RescaledLimit, ∀ (L : Lin) [World L] (K : Completion G.family.C L) (s h), (K.family s h).HasRobustPositions

def CompletionsExist : Prop := ∀ (C P : Type) [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C]
  (τ : Twists C P), ∃ (L : Lin) (_ : World L) (K : Completion C L) (δ : PrimeDivisors L P), ∀ l h, Realizes τ δ (K.φ l h)

def CompletionsAreSolved : Prop := ∀ (Z : Flow) (F : Family Z) (L : Lin) [World L] (K : Completion F.C L) (s h), K.Saturated →
  (K.family s h).Linear → (K.family s h).HasRobustPositions → Nonempty (Solved F K)

def CodesAreAny : Prop := ∀ (Z : Flow) (π : Primes Z) (F : Family Z) (τ : Twists F.C π.P), IsCode π τ F.A → ∃ π' τ', F.IsAnyCode π' τ'

def LimitsAreLinear : Prop := ∀ (Z : Flow) (π : AnyPrimes Z) (F : Family Z) (τ : Twists F.C π.P) (G : F.RescaledLimit), F.IsAnyCode π τ →
  ∃ (L : Lin) (_ : World L) (K : Completion G.family.C L) (s : Site) (h : _), (K.family s h).Linear

def LimitsHaveTestObjects : Prop := ∀ (Z : Flow) [IsMulCommutative Z] (π : Primes Z) (F : Family Z) (τ : Twists F.C π.P) (G : F.RescaledLimit),
  Z.Lie → π.Independent → IsCode π τ F.A → IsLipschitz π τ F.A → IsFaithful F.A →
    ∃ (L : Lin) (_ : World L) (K : Completion G.family.C L) (s : Site) (h : _),
      (K.family s h).Linear ∧ ∀ R : Solved G.family K, Nonempty (ModelKernelFamily π R.σ)

def SolvedGivesSums : Prop := ∀ (Z : Flow) (F : Family Z) (L : Lin) [World L] (K : Completion F.C L) (R : Solved F K) (H : F.RescaledLimit),
  K.Saturated → H.ξ = R.ξ → Nonempty (OnSums H.Λ.strict H.A)

def SolvedGivesKernels : Prop := ∀ (Z : Flow) (π : Primes Z) (F : Family Z) (L : Lin) [World L] (K : Completion F.C L) (R : Solved F K)
  (H : F.RescaledLimit), K.Saturated → H.ξ = R.ξ → ModelKernelFamily π R.σ → ∃ (σ : OnSums H.Λ.strict H.A) (κ : Kernels H.Λ.strict H.A σ.T),
    (∀ V ∈ 𝓝 (1 : Z), ∃ ψ, κ.IsBump ψ ∧ tsupport ψ ⊆ V) ∧ ∀ ψ, κ.IsBump ψ → π.Weil ψ

end GaussianFoundations.Cat
end
end

-- Categories/Completion/Basic.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory MonoidalCategory Function Filter Topology Statement Bridge Lin.Sub
open Colimit (sites countable_sites)
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin} [World L]
  {ι : Type} [Finite ι] {X Y : L.Sub ι} {S A : Set Site} {W W' : C} {ε : ℝ}

variable (C) in
abbrev Letter := Site × {W : C // Spectator W}

variable (C) in
structure Renaming where
  site : Letter C → Site
  inj : Injective fun a => (site a, a.2)

namespace Renaming

abbrev toFun (g : Renaming C) (a : Letter C) : Letter C := (g.site a, a.2)
instance : CoeFun (Renaming C) fun _ => Letter C → Letter C := ⟨toFun⟩

theorem injective (g : Renaming C) : Injective g := g.inj

def comp (g h : Renaming C) : Renaming C := ⟨fun a => g.site (h a), g.inj.comp h.inj⟩
def ofPerm (g : Equiv.Perm Site) : Renaming C := ⟨fun a => g a.1, g.injective.prodMap injective_id⟩

theorem exists_extend (F : Set (Letter C)) (f : Letter C → Site) (i : F.InjOn fun a => (f a, a.2)) (c : (f '' F).Countable) (hA : A.Countable) :
    ∃ g : Renaming C, (∀ a ∈ F, g a = (f a, a.2)) ∧ ∀ a ∉ F, g.site a ∉ A := by
  classical
  obtain ⟨e⟩ : Nonempty (Site ↪ ↥(f '' F ∪ A)ᶜ) := (Cardinal.le_def ..).1 (Cardinal.mk_compl_of_infinite _
    ((c.union hA).le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).ge
  refine ⟨⟨fun a => if a ∈ F then f a else e a.1, fun a b h => ?_⟩, fun a m => by simp [m], fun a m => by simpa [m] using fun h => (e a.1).2 (.inr h)⟩
  obtain ⟨h, k⟩ := Prod.mk.inj h
  split_ifs at h with p q q
  exacts [i p q (Prod.ext h k), ((e b.1).2 (.inl ⟨a, p, h⟩)).elim, ((e a.1).2 (.inl ⟨b, q, h.symm⟩)).elim, Prod.ext (e.injective (Subtype.ext h)) k]

theorem exists_away (F : Set (Letter C)) (c : (Prod.fst '' F).Countable) (hA : A.Countable) :
    ∃ g : Renaming C, (∀ a ∈ F, g a = a) ∧ ∀ a ∉ F, g.site a ∉ A := exists_extend F Prod.fst (fun _ _ _ _ => id) c hA

theorem exists_inverse (g : Renaming C) {F : Set (Letter C)} (c : F.Countable) : ∃ h : Renaming C, ∀ a ∈ F, h (g a) = a := by
  have : Nonempty (Letter C) := ⟨(0 : ℝ), _, .unit⟩
  obtain ⟨v, l⟩ := g.injective.hasLeftInverse
  obtain ⟨h, e, -⟩ := exists_extend (g '' F) (fun a => (v a).1)
    (by rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ e; simp only [l a, l b] at e; exact congrArg g e) ((c.image _).image _) Set.countable_empty
  exact ⟨h, fun a m => (e _ ⟨a, m, rfl⟩).trans (by rw [l])⟩

end Renaming

namespace Completion
variable (K : Completion C L) {l m : List (Letter C)} {F G : Set (Letter C)}

theorem has_mono (h : K.Has l Y) (d : m.Nodup) (sub : l ⊆ m) : K.Has m Y := h.mono (·.2.2) d sub

theorem bdl_of_has (h : K.Has l Y) : Bdl Y := by obtain ⟨h, X, rfl⟩ := h; exact K.bdl ..

theorem exists_sat (h : K.Has l Y) : ∃ d X, Sat X ⊤ ∧ K.φ l d X = Y := by
  obtain ⟨d, X, rfl⟩ := h
  obtain ⟨Z, le, r, s⟩ := Bridge.exists_sat (le_top (a := X))
  exact ⟨d, Z, s, (eq_of_le_of_rk_le (Lax.mono _ le) (by simp [r])).symm⟩

theorem ht_le (l h) (X : SumSubobject _ ι) : ht (K.φ l h X) ≤ -(Bridge.size Statement.Numbers.degree) X := by
  obtain ⟨Z, le, r, s⟩ := Bridge.exists_sat (le_top (a := X))
  rw [eq_of_le_of_rk_le ((K.φ l h).mono le) (by simp [r]), K.ht_eq l h s]; exact neg_le_neg (dgr_le_of_le_of_rnk_le le r.le)

def inWord (l : List (Letter C)) (d : l.Nodup) : Class L where
  Mem Y := K.Has l Y
  top := ⟨d, ⊤, by simp⟩
  inf := by rintro _ _ _ _ ⟨_, X, rfl⟩ ⟨_, Y, rfl⟩; exact ⟨d, _, Hom.map_inf ..⟩
  map := fun ⟨h, _, e⟩ => ⟨h, _, e ▸ Hom.map_map ..⟩
  comap := fun ⟨h, _, e⟩ => ⟨h, _, e ▸ Hom.map_comap ..⟩

def uses (F : Set (Letter C)) : Class L where
  Mem Y := ∃ l, K.Has l Y ∧ ∀ a ∈ l, a ∈ F
  top := ⟨[], (K.inWord [] .nil).top, by simp⟩
  inf := fun ⟨l, h, p⟩ ⟨m, k, q⟩ => by
    classical
    have d := (l ++ m).nodup_dedup
    exact ⟨_, (K.inWord _ d).inf (K.has_mono h d fun _ h => by simp [h]) (K.has_mono k d fun _ h => by simp [h]),
      fun a h => (List.mem_append.1 (List.mem_dedup.1 h)).elim (p a) (q a)⟩
  map := fun ⟨l, h, p⟩ => ⟨l, (K.inWord l h.1).map h, p⟩
  comap := fun ⟨l, h, p⟩ => ⟨l, (K.inWord l h.1).comap h, p⟩

theorem uses_mono (h : F ⊆ G) : K.uses F ≤ K.uses G := fun _ _ _ ⟨l, k, p⟩ => ⟨l, k, fun a m => h (p a m)⟩

theorem exists_near (Y : L.Sub ι) (p : 0 < ε) : ∃ l X, K.Has l X ∧ dist X Y < ε := by
  obtain ⟨Z, b, d⟩ := (Degrees.dense (L := L)).exists_dist_lt Y (half_pos p)
  obtain ⟨l, X, h, e, -⟩ := K.dense b _ (half_pos p)
  exact ⟨l, X, h, by linarith [dist_triangle_right X Y Z]⟩

theorem dense_has : Dense {Y : L.Sub ι | ∃ l, K.Has l Y} := Metric.dense_iff.2 fun Y _ p =>
  let ⟨l, X, h, d⟩ := K.exists_near Y p; ⟨X, d, l, h⟩

theorem induction {p : L.Sub ι → Prop} (Y) (closed : IsClosed {Y | p Y}) (word : ∀ l h X, p (K.φ l h X)) : p Y :=
  K.dense_has.induction (by rintro _ ⟨l, h, X, rfl⟩; apply word) closed Y

theorem exists_emb {L' : Lin} [Ranked L'] [Complete L'] (K' : Bridge.Cocone (factor C) L') :
    ∃ θ : Emb L L', ∀ {ι : Type} [Finite ι] (l h) (X : SumSubobject _ ι), θ (K.φ l h X) = K'.φ l h X := by
  let M : Matching L L' :=
    { Rel Y Y' := ∃ l h X, K.φ l h X = Y ∧ K'.φ l h X = Y'
      top := ⟨[], .nil, ⊤, by simp⟩
      inf := by
        rintro ι _ _ _ _ _ ⟨l, h, X, rfl, rfl⟩ ⟨m, k, Y, rfl, rfl⟩
        obtain ⟨s, d, a, b⟩ := Bridge.Cocone.exists_union l m
        obtain ⟨_, _, -, -, a⟩ := Bridge.Cocone.exists_move (U := factor C) (·.2.2) h d a
        obtain ⟨_, _, -, -, b⟩ := Bridge.Cocone.exists_move (U := factor C) (·.2.2) k d b
        rw [← a, ← a, ← b, ← b]; exact ⟨s, d, _, Hom.map_inf .., Hom.map_inf ..⟩
      map := by rintro ι κ _ _ f _ _ ⟨l, h, X, rfl, rfl⟩; exact ⟨l, h, X.map f, by simp⟩
      comap := by rintro ι κ _ _ f _ _ ⟨l, h, X, rfl, rfl⟩; exact ⟨l, h, X.comap f, by simp⟩
      rk_eq := by rintro ι _ _ _ ⟨l, h, X, rfl, rfl⟩; simp }
  obtain ⟨θ, e⟩ := M.exists_pEmb le_rfl
  have r {ι : Type} [Finite ι] (l h) (X : SumSubobject _ ι) : M.Rel (K.φ l h X) (K'.φ l h X) := ⟨l, h, X, rfl, rfl⟩
  exact ⟨θ.closure.compEmb (.id L) fun ι _ Y => K.induction (p := fun Y => M.dom.closure Y) Y isClosed_closure fun l h X => subset_closure ⟨_, r l h X⟩,
    fun l h X => (θ.closure_apply ⟨_, r l h X⟩).trans (e (r l h X))⟩

def rename (g : Renaming C) : Emb L L := (K.exists_emb (K.renamed g.injective fun _ => rfl)).choose

theorem rename_φ (g : Renaming C) (l h) (X : SumSubobject _ ι) :
    K.rename g (K.φ l h X) = K.φ (l.map g) (h.map g.injective) (push (eqToHom (word_map (U := factor C) (g := g) (fun _ => rfl) l)) X) :=
  (K.exists_emb (K.renamed g.injective fun _ => rfl)).choose_spec ..

theorem rename_ofPerm (g) (Y : L.Sub ι) : K.rename (.ofPerm g) Y = perm g Y :=
  K.induction (p := fun Y => K.rename (.ofPerm g) Y = perm g Y) Y (isClosed_eq (by (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop)))
    fun _ _ _ => (K.rename_φ ..).trans (K.perm_φ ..).symm

theorem rename_rename (g h) (Y : L.Sub ι) : K.rename g (K.rename h Y) = K.rename (g.comp h) Y :=
  K.induction (p := fun Y => K.rename g (K.rename h Y) = K.rename (g.comp h) Y) Y (isClosed_eq (by (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop)) (by (have mathRule0 := @GaussianFoundations.Emb.continuous; fun_prop))) fun l d X => by
    simp only [rename_φ, push_push, eqToHom_trans]; exact K.cast_eq (by rw [List.map_map]; rfl) ..

theorem has_rename (g : Renaming C) (h : K.Has l Y) : K.Has (l.map g) (K.rename g Y) := by
  obtain ⟨h, X, rfl⟩ := h; exact ⟨_, _, (K.rename_φ ..).symm⟩

theorem has_perm (g : Equiv.Perm Site) (h : K.Has l Y) : K.Has (l.map (Prod.map g id)) (perm g Y) := K.rename_ofPerm g Y ▸ K.has_rename (.ofPerm g) h

theorem uses_rename {g : Renaming C} (h : K.uses F Y) (e : ∀ a ∈ F, g a ∈ G) : K.uses G (K.rename g Y) :=
  h.elim fun _ h => ⟨_, K.has_rename g h.1, List.forall_mem_map.2 fun a m => e a (h.2 a m)⟩

theorem rename_congr {g g' : Renaming C} (h : (K.uses F).closure Y) (e : ∀ a ∈ F, g a = g' a) : K.rename g Y = K.rename g' Y := by
  refine (Class.closed_equalizer (K.rename g) (K.rename g')).closure_le.2 ?_ h
  rintro ι _ _ ⟨l, ⟨d, X, rfl⟩, p⟩
  exact (K.rename_φ ..).trans ((K.cast_eq (List.map_congr_left fun a m => e a (p a m)) ..).trans (K.rename_φ ..).symm)

theorem rename_fixed {g : Renaming C} (h : (K.uses F).closure Y) (e : ∀ a ∈ F, g a = a) : K.rename g Y = Y := by
  rw [K.rename_congr (g' := .ofPerm 1) h e, rename_ofPerm, perm_one]

theorem has_fixed {g : Renaming C} (h : K.Has l Y) (e : ∀ a ∈ l, g a = a) : K.rename g Y = Y :=
  K.rename_fixed (F := {a | a ∈ l}) (subset_closure ⟨l, h, fun _ => id⟩) e

theorem has_on (h : K.Has l Y) (sub : ∀ a ∈ l, a.1 ∈ S) : On S Y := ⟨sites l, Set.image_subset_iff.2 sub, countable_sites l, fun g e => by
  rw [← K.rename_ofPerm]; exact K.has_fixed h fun a m => Prod.ext (e _ ⟨a, m, rfl⟩) rfl⟩

theorem on_sites (h : K.Has l Y) : On (sites l) Y := K.has_on h fun a m => ⟨a, m, rfl⟩

theorem exists_support (o : On S Y) (hA : A.Countable) :
    ∃ F : Set (Letter C), F.Countable ∧ (∀ a ∈ F, a.1 ∈ A → a.1 ∈ S) ∧ (K.uses F).closure Y := by
  obtain ⟨X, h, t⟩ := mem_closure_iff_seq_limit.1 (K.dense_has Y)
  choose l h using h
  obtain ⟨T, sub, c, e⟩ := o
  have b := Set.countable_iUnion fun n => (l n).finite_toSet.countable
  obtain ⟨g, fix, k⟩ := exists_copy c ((b.image Prod.fst).mono Set.sdiff_subset) hA Set.disjoint_sdiff_right
  refine ⟨_, b.image (Prod.map g id), ?_, e g fix ▸ mem_closure_of_tendsto (((perm g).continuous.tendsto Y).comp t) (.of_forall fun n =>
    ⟨_, K.has_perm g (h n), List.forall_mem_map.2 fun a m => ⟨a, Set.mem_iUnion.2 ⟨n, m⟩, rfl⟩⟩)⟩
  rintro _ ⟨a, m, rfl⟩ n
  by_cases p : a.1 ∈ T
  exacts [by simpa [fix _ p] using sub p, (Set.disjoint_left.1 k n ⟨a.1, ⟨⟨a, m, rfl⟩, p⟩, rfl⟩).elim]

theorem rename_congr_on {g g' : Renaming C} (o : On S Y) (e : ∀ a : Letter C, a.1 ∈ S → g a = g' a) : K.rename g Y = K.rename g' Y := by
  classical
  obtain ⟨F, c, -, h⟩ := K.exists_support o Set.countable_empty
  obtain ⟨G, c', p, h'⟩ := K.exists_support o ((c.union ((c.image g).preimage g'.injective)).image Prod.fst)
  have key {a b} (m : a ∈ F) (n : b ∈ G) (q : g a = g' b) : a = b := g.injective (q.trans (e b (p b n ⟨b, .inr ⟨a, m, q⟩, rfl⟩)).symm)
  obtain ⟨k, q, -⟩ := Renaming.exists_extend (F ∪ G) (fun a => if a ∈ F then g.site a else g'.site a) (fun a m b n q => by
    dsimp only at q; split_ifs at q with x y y
    exacts [g.injective q, key x (n.resolve_left y) q, (key y (m.resolve_left x) q.symm).symm, g'.injective q]) ((c.union c').image _) Set.countable_empty
  refine (K.rename_congr (g' := k) h fun a m => by rw [q a (.inl m), ite_eq_left m]).trans (K.rename_congr h' fun a m => ?_)
  rw [q a (.inr m)]; split_ifs with n
  exacts [e a (p a m ⟨a, .inl n, rfl⟩), rfl]

theorem rename_on {g : Renaming C} (o : On S Y) (e : ∀ a : Letter C, a.1 ∈ S → g a = a) : K.rename g Y = Y := by
  rw [K.rename_congr_on (g' := .ofPerm 1) o e, rename_ofPerm, perm_one]

theorem rename_le_iff (g : Renaming C) {c : ℝ} : Bdl (K.rename g Y) ∧ ht (K.rename g Y) ≤ c ↔ Bdl Y ∧ ht Y ≤ c := by
  have key g {Y : L.Sub ι} (h : Bdl Y ∧ ht Y ≤ c) : Bdl (K.rename g Y) ∧ ht (K.rename g Y) ≤ c := bdl_and_height_le_of_approximation fun ε p => by
    obtain ⟨l, _, x, near, low⟩ := K.dense h.1 ε p
    obtain ⟨d, X, s, rfl⟩ := K.exists_sat x
    refine ⟨_, K.bdl_of_has (K.has_rename g x), by simpa using near.le, ?_⟩
    grw [rename_φ, K.ht_le, size_push, ← K.ht_eq l d s, low, h.2]
  obtain ⟨F, n, -, h⟩ := K.exists_support (on_univ Y) Set.countable_empty
  obtain ⟨k, e⟩ := g.exists_inverse n
  exact ⟨fun p => by simpa only [rename_rename, K.rename_fixed (g := k.comp g) h e] using key k p, key g⟩

@[simp] theorem bundle_rename (g) : Bdl (K.rename g Y) ↔ Bdl Y :=
  ⟨fun h => ((K.rename_le_iff g).1 ⟨h, le_rfl⟩).1, fun h => ((K.rename_le_iff g).2 ⟨h, le_rfl⟩).1⟩

theorem ht_rename (g) (h : Bdl Y) : ht (K.rename g Y) = ht Y := eq_of_forall_ge_iff fun c => by simpa [h] using K.rename_le_iff (Y := Y) (c := c) g

@[simp] theorem neutral_rename (g) : Neutral (K.rename g Y) ↔ Neutral Y := by rw [neutral_iff_le, neutral_iff_le, rename_le_iff]

theorem exists_away (h : K.Has l X) (o : On S Y) (hA : A.Countable) :
    ∃ g : Equiv.Perm Site, perm g Y = Y ∧ K.uses {a | a.1 ∈ A → a.1 ∈ S ∧ a ∈ l} (perm g X) := by
  obtain ⟨T, sub, t, e⟩ := o
  obtain ⟨g, fix, k⟩ := exists_copy t ((countable_sites l).mono Set.sdiff_subset) hA Set.disjoint_sdiff_right
  refine ⟨g, e g fix, _, K.has_perm g h, List.forall_mem_map.2 fun a m n => ?_⟩
  by_cases p : a.1 ∈ T
  exacts [by simpa [Prod.map, fix _ p, m] using sub p, (Set.disjoint_left.1 k n ⟨a.1, ⟨⟨a, m, rfl⟩, p⟩, rfl⟩).elim]

theorem has_chart (s) (h : Spectator W) (X : SumSubobject W ι) : K.Has [(s, ⟨W, h⟩)] (K.chart s h X) := ⟨_, _, rfl⟩

theorem on_chart (s) (h : Spectator W) (X : SumSubobject W ι) : On {s} (K.chart s h X) := K.has_on (K.has_chart ..) (by simp)

@[simp] theorem perm_chart (g s) (h : Spectator W) (X : SumSubobject W ι) : perm g (K.chart s h X) = K.chart (g s) h X :=
  (K.perm_φ ..).trans (congrArg _ (push_id _))

@[simp] theorem rename_chart (g s) (h : Spectator W) (X : SumSubobject W ι) : K.rename g (K.chart s h X) = K.chart (g.site (s, ⟨W, h⟩)) h X :=
  (K.rename_φ ..).trans (congrArg _ (push_id _))

theorem chart_mem_bdl (s) (h : Spectator W) (X : SumSubobject W ι) : Bdl (K.chart s h X) := K.bdl ..

theorem ht_chart (s) (h : Spectator W) {X : SumSubobject W ι} (x : Sat X ⊤) : ht (K.chart s h X) = -(Bridge.size Statement.Numbers.degree) X :=
  (K.ht_eq [(s, ⟨W, h⟩)] _ (push_top (ι := ι) (ρ_ W).inv ▸ x.push _)).trans (by simp)

end Completion
end GaussianFoundations.Cat
end
end

-- Categories/Completion/MapsOfConstants.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Completion
open CategoryTheory MonoidalCategory Function Statement Bridge Lin.Sub
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin} [World L]
  {ι κ : Type} [Finite ι] [Finite κ] {X X' Y Y' : L.Sub ι} {N W W' : C} {l l' m m' : List (Letter C)}

variable (ι) in
theorem exists_kernel (e : W ⟶ W') : ∃ T : SumSubobject W ι, ∀ (χ : C → ℝ) [Bridge.Adds χ] (Y), size χ (push e Y) = size χ Y - size χ (Y ⊓ T) := by
  obtain ⟨A, k, -, ex⟩ := exists_ker e
  refine ⟨(im fun _ => k).pow ι, fun χ _ Y => ?_⟩
  obtain ⟨B, f, i, rfl⟩ := exists_im Y
  obtain ⟨Q, g, j, h⟩ := exists_im (push e (im f))
  obtain ⟨q, p, c⟩ := exists_epi ⟨j, h.trans (push_im ..)⟩
  rw [← h, size_im χ j]
  refine IsQuot.size χ ⟨inf_le_left, B, f, q, i, rfl, p, fun a => ?_⟩
  rw [← j.eq_iff, map_zero, Lin.Sub.mem_inf, mem_pow, and_iff_right (ev_mem ..), funext_iff]
  refine forall_congr' fun i => ?_
  rw [ev_apply, ← elementMap_comp₂, ← c, elementMap_comp₂]; simpa [mem_im, funext_iff] using ex _

theorem size_up (n : IsConstant N) (b : IsBundle W) (Z : SumSubobject W ι) : (Bridge.size Statement.Numbers.rank) (up N Z) = rank N * (Bridge.size Statement.Numbers.rank) Z ∧ (Bridge.size Statement.Numbers.degree) (up N Z) = rank N * (Bridge.size Statement.Numbers.degree) Z := by
  simp [up, times, subobjectRank_tensor n.1 b, degree_tensor₂ n.1 b, (constant_iff.1 n).2.1]

theorem constant_tensor (n : IsConstant N) (w : IsConstant W) : IsConstant (N ⊗ W) := by
  obtain ⟨b, d, s⟩ := constant_iff.1 n
  obtain ⟨b', d', s'⟩ := constant_iff.1 w
  exact constant_iff.2 ⟨Rules.bundle_tensor b b', by simp [Rules.degree_tensor W b, d, d'], by simpa using s.tensor b b' s'⟩

variable (K : Completion C L) (u : N ⊗ word (factor C) l ⟶ word (factor C) l')

def behind : ∀ m, N ⊗ word (factor C) (m ++ l) ⟶ word (factor C) (m ++ l')
  | [] => u
  | a :: m => sw N (factor C a) _ ≫ factor C a ◁ behind m

theorem behind_perm (p : m.Perm m') : ∃ f f', Canon (factor C) (m ++ l) (m' ++ l) f ∧ Canon (factor C) (m ++ l') (m' ++ l') f' ∧
    N ◁ f ≫ behind u m' = behind u m ≫ f' := by
  induction p with
  | nil => exact ⟨_, _, .refl _, .refl _, by simp⟩
  | cons a _ h =>
    obtain ⟨f, f', c, c', e⟩ := h
    refine ⟨_, _, c.cons a, c'.cons a, ?_⟩
    change N ◁ factor C a ◁ f ≫ sw _ _ _ ≫ _ = (sw _ _ _ ≫ _) ≫ factor C a ◁ f'
    rw [whiskerLeft_comp_tensorSwap_assoc, ← whiskerLeft_comp, e]; simp
  | swap a b m =>
    refine ⟨_, _, .swap b a _, .swap b a _, ?_⟩
    have key (A B : C) {W W' : C} (e : N ⊗ W ⟶ W') :
        N ◁ sw B A W ≫ sw N A _ ≫ A ◁ (sw N B W ≫ B ◁ e) = (sw N B _ ≫ B ◁ (sw N A W ≫ A ◁ e)) ≫ sw B A W' := by
      simp [tensorSwap_braid_relation_assoc, whiskerLeft_comp_tensorSwap]
    exact key ..
  | trans _ _ h k =>
    obtain ⟨⟨f, f', c, c', e⟩, g, g', d, d', e'⟩ := And.intro h k
    exact ⟨_, _, c.trans d, c'.trans d', by simp [e', post22 e]⟩

theorem behind_join (m) : ∃ f f', Join (factor C) m l (m ++ l) f ∧ Join (factor C) m l' (m ++ l') f' ∧
    N ◁ f ≫ behind u m = sw N _ _ ≫ _ ◁ u ≫ f' := by
  induction m with
  | nil =>
    have key {W W' : C} (e : N ⊗ W ⟶ W') : N ◁ (λ_ W).hom ≫ e = sw N _ _ ≫ _ ◁ e ≫ (λ_ W').hom := by simp only [sw, braiding_tensorUnit_right]; monoidal
    exact ⟨_, _, .nil l, .nil l', key u⟩
  | cons a m h =>
    obtain ⟨f, f', j, j', e⟩ := h
    have key (A : C) {Q W W' V V' : C} {f : Q ⊗ W ⟶ V} {f' : Q ⊗ W' ⟶ V'} {u v} (e : N ◁ f ≫ v = sw N _ _ ≫ _ ◁ u ≫ f') :
        N ◁ ((α_ A Q W).hom ≫ A ◁ f) ≫ sw N A _ ≫ A ◁ v = sw N _ _ ≫ _ ◁ u ≫ (α_ A Q W').hom ≫ A ◁ f' := by
      rw [whiskerLeft_comp_assoc, whiskerLeft_comp_tensorSwap_assoc, ← whiskerLeft_comp, e]
      simp only [sw, BraidedCategory.braiding_tensor_right_hom]; monoidal
    exact ⟨_, _, j.cons a, j'.cons a, key _ e⟩

def Carries (m : List (Letter C)) (X Y : L.Sub ι) : Prop := ∃ h h' Z, K.φ (m ++ l) h Z = X ∧ K.φ (m ++ l') h' (push (behind u m) (up N Z)) = Y

namespace Carries
variable {K u}

theorem of_perm (p : m.Perm m') : K.Carries u m X Y → K.Carries u m' X Y := by
  rintro ⟨h, h', Z, rfl, rfl⟩
  obtain ⟨f, f', c, c', e⟩ := behind_perm u p
  exact ⟨c.perm.nodup h, c'.perm.nodup h', _, K.canon _ h Z c, by rw [up_push, push_push, e, ← push_push, K.canon _ h' _ c']⟩

theorem mono (c : K.Carries u m X Y) (h : (m' ++ l).Nodup) (h' : (m' ++ l').Nodup) (sub : m ⊆ m') : K.Carries u m' X Y := by
  obtain ⟨s, p⟩ := exists_append c.1.of_append_left sub
  replace h := (p.append_right _).symm.nodup h
  replace h' := (p.append_right _).symm.nodup h'
  refine .of_perm p ?_
  clear p
  induction s with
  | nil => exact c
  | cons a s ih =>
    obtain ⟨k, k', Z, rfl, rfl⟩ := ih h.of_cons h'.of_cons
    refine ⟨h, h', _, K.cons h k Z, .trans (congrArg (K.φ _ h' ·) ?_) (K.cons h' k' _)⟩
    exact (push_push ..).symm.trans ((congrArg _ (push_sw_up_up Z)).trans (up_push ..).symm)

theorem common {Y Y' : L.Sub κ} (c : K.Carries u m X X') (d : K.Carries u m' Y Y') : ∃ s, K.Carries u s X X' ∧ K.Carries u s Y Y' := by
  classical
  have n {l} (h : (m ++ l).Nodup) (k : (m' ++ l).Nodup) : ((m ++ m').dedup ++ l).Nodup := (List.nodup_dedup _).append h.of_append_right fun a p =>
    (List.mem_append.1 (List.mem_dedup.1 p)).elim (List.disjoint_of_nodup_append h ·) (List.disjoint_of_nodup_append k ·)
  exact ⟨_, c.mono (n c.1 d.1) (n c.2.1 d.2.1) fun _ h => by simp [h], d.mono (n c.1 d.1) (n c.2.1 d.2.1) fun _ h => by simp [h]⟩

theorem map (f : Mat ι κ) : K.Carries u m X Y → K.Carries u m (X.map f) (Y.map f) := by
  rintro ⟨h, h', Z, rfl, rfl⟩
  refine ⟨h, h', Z.map f, Hom.map_map .., ?_⟩
  rw [up_map, ← Hom.map_map]; congr 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp [mem_push, funext (f.app_natural (el (behind u m)) _)]

theorem sup : K.Carries u m X X' → K.Carries u m Y Y' → K.Carries u m (X ⊔ Y) (X' ⊔ Y') := by
  rintro ⟨h, h', Z, rfl, rfl⟩ ⟨_, _, Z', rfl, rfl⟩
  exact ⟨h, h', Z ⊔ Z', Hom.map_sup .., by rw [← Hom.map_sup, ← push_sup, up, times_sup]; rfl⟩

theorem exc_le_rank_mul_exc_of_carries (n : IsConstant N) : K.Carries u m X X' → K.Carries u m Y Y' → exc X' Y' ≤ rank N * exc X Y := by
  rintro ⟨h, h', Z, rfl, rfl⟩ ⟨_, _, Z', rfl, rfl⟩
  obtain ⟨T, e⟩ := exists_kernel ι (behind u m)
  rw [exc, exc, ← Hom.map_sup, ← Hom.map_sup, ← push_sup, up, up, ← times_sup]
  simp only [Chart.rk_eq, e, ← up.eq_1, (size_up n (K.φ _ h).spec.bundle _).1]
  linarith [subobjectRank_mono (inf_le_inf_right T (show up N Z' ≤ up N (Z ⊔ Z') from times_mono le_rfl le_sup_right))]

theorem ht_le (n : IsConstant N) (c : K.Carries u m X Y) : Bdl Y ∧ ht Y ≤ rank N * ht X := by
  obtain ⟨h, Z, s, rfl⟩ := K.exists_sat (Y := X) (let ⟨h, _, Z, e, _⟩ := c; ⟨h, Z, e⟩)
  have d : K.Carries u m _ _ := ⟨h, c.2.1, Z, rfl, rfl⟩
  rw [le_antisymm (excess_eq_zero₂.1 ((exc_nonneg Y _).antisymm' ((c.exc_le_rank_mul_exc_of_carries n d).trans (by simp))))
    (excess_eq_zero₂.1 ((exc_nonneg _ Y).antisymm' ((d.exc_le_rank_mul_exc_of_carries n c).trans (by simp))))]
  obtain ⟨T, e⟩ := exists_kernel ι (behind u m)
  refine ⟨K.bdl .., ?_⟩
  grw [K.ht_le, e, K.ht_eq _ _ s, (size_up n (K.φ _ h).spec.bundle _).2]
  linarith [dgr_nonpos_of_isConstant (constant_tensor n (K.φ _ h).spec.const) (up N Z ⊓ T)]

theorem rename {g : Renaming C} (e : l.map g = l) (e' : l'.map g = l') :
    K.Carries u m X Y → K.Carries u (m.map g) (K.rename g X) (K.rename g Y) := by
  rintro ⟨h, h', Z, rfl, rfl⟩
  have a {l : List (Letter C)} (e : l.map g = l) (m : List (Letter C)) : (m ++ l).map g = m.map g ++ l := by rw [List.map_append, e]
  have w {l : List (Letter C)} (e : l.map g = l) (m : List (Letter C)) : word (factor C) (m ++ l) = word (factor C) (m.map g ++ l) :=
    a e m ▸ word_map (U := factor C) (g := g) (fun _ => rfl) _
  have b (m) : behind u m ≍ behind u (m.map g) := by
    have key (A : C) {W W' V V' : C} (p : W = V) (q : W' = V') {e : N ⊗ W ⟶ W'} {e' : N ⊗ V ⟶ V'} (h : e ≍ e') : sw N A W ≫ A ◁ e ≍ sw N A V ≫ A ◁ e' := by
      subst p q h; rfl
    induction m with
    | nil => rfl
    | cons a m h => exact key _ (w e m) (w e' m) h
  have key {W W' V V' : C} (p : W = V) (q : W' = V') {e : N ⊗ W ⟶ W'} {e' : N ⊗ V ⟶ V'} (h : e ≍ e') (Z : SumSubobject W ι) :
      push e' (up N (push (eqToHom p) Z)) = push (eqToHom q) (push e (up N Z)) := by subst p q h; simp
  refine ⟨a e m ▸ h.map g.injective, a e' m ▸ h'.map g.injective, push (eqToHom (w e m)) Z, ?_, ?_⟩
  · rw [rename_φ]; exact K.cast_eq (a e m).symm ..
  · rw [rename_φ, key (w e m) (w e' m) (b m)]; exact K.cast_eq (a e' m).symm ..

end Carries

theorem carries_self [Epi u] (x : K.Has m X) (h : (m ++ l).Nodup) (h' : (m ++ l').Nodup) : K.Carries u m X X := by
  obtain ⟨d, Z, rfl⟩ := x
  obtain ⟨A, z, -, rfl⟩ := exists_im Z
  obtain ⟨f, f', j, j', e⟩ := behind_join u m
  have key {l f} (j : Join (factor C) m l (m ++ l) f) (h) : K.φ (m ++ l) h (im fun i => z i ▷ _ ≫ f) = K.φ m d (im z) := by
    obtain ⟨s, g, k, e⟩ := K.join_left m l
    obtain rfl := k.eq
    exact k.unique j ▸ e h d z
  refine ⟨h, h', _, key j h, .trans ?_ (key j' h')⟩
  rw [up_im, push_im]; congr 1
  refine im_eq_im (sw N A _ ≫ A ◁ u) fun i => ?_
  have := (tensorSwap_naturality_assoc) (𝟙 N) (z i) (𝟙 _) (_ ◁ u ≫ f')
  simpa [e, whisker_exchange_assoc] using this

end GaussianFoundations.Cat.Completion
end
end

-- Categories/Completion/TensorFactor.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Completion
open CategoryTheory Limits MonoidalCategory Function Statement Bridge Lin.Sub
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin} [World L]
  (K : Completion C L) {ι : Type} [Finite ι] {l : List (Letter C)} {E : L.Sub Unit} {S : Set Site}

theorem exists_extension {α β : Type} [MetricSpace α] [MetricSpace β] [CompleteSpace β] {ρ : α → β → Prop} (d : Dense {x | ∃ y, ρ x y}) (c : ℝ)
    (h : ∀ {x y x' y'}, ρ x y → ρ x' y' → dist y y' ≤ c * dist x x') : ∃ f : α → β, Continuous f ∧ ∀ {x y}, ρ x y → f x = y := by
  choose f r using fun x : {x | ∃ y, ρ x y} => x.2
  have u := (LipschitzWith.of_dist_le' (f := f) fun x y => h (r x) (r y)).uniformContinuous
  exact ⟨_, (d.uniformContinuous_extend u).continuous, fun {x y} k => (d.extend_of_ind u ⟨x, y, k⟩).trans (by simpa using h (r ⟨x, y, k⟩) k)⟩

theorem exists_shift (i : S.Infinite) : ∃ σ : Site → Site, σ.Injective ∧ (∀ s ∉ S, σ s = s) ∧ ∃ s, ∀ t, σ t ≠ s := by
  obtain ⟨e, i, m⟩ : ∃ u : ℕ → Site, u.Injective ∧ ∀ n, u n ∈ S :=
    ⟨fun n => i.natEmbedding _ n, Subtype.val_injective.comp (i.natEmbedding _).injective, fun n => (i.natEmbedding _ n).2⟩
  obtain ⟨σ, p, q⟩ : ∃ σ : Site → Site, (∀ n, σ (e n) = e (n + 1)) ∧ ∀ s, (¬∃ n, e n = s) → σ s = s :=
    ⟨e.extend (fun n => e (n + 1)) id, i.extend_apply _ _, fun _ => Function.extend_apply' _ _ _⟩
  exact ⟨σ, fun s t _ => by by_cases h : ∃ n, e n = s <;> by_cases k : ∃ n, e n = t <;> grind, by grind, e 0, fun s => by by_cases h : ∃ n, e n = s <;> grind⟩

theorem exists_quotient (h : K.Has l E) (n : Neutral E) (p : 0 < 1 - rk E) (s : Site) :
    ∃ (N : C) (V : _) (u : N ⊗ word (factor C) l ⟶ word (factor C) [(s, V)]), IsConstant N ∧ rank N = (1 - rk E)⁻¹ ∧ Epi u ∧
      ∀ (ι : Type) [Finite ι], K.Carries u [] (E.pow ι) ⊥ := by
  obtain ⟨d, Y, sat, rfl⟩ := K.exists_sat h
  obtain ⟨Y, rfl⟩ := auxiliaryTransform.surjective Y
  obtain ⟨N, c, r⟩ := Statement.Rules.exists_constant (C := C) (inv_pos.2 p).le
  have q := isQuot_ofSubobject_cokernel Y
  have w := (K.φ l d).spec
  have z : (Bridge.size Statement.Numbers.degree) (auxiliaryTransform Y) = 0 := by simpa [n.2] using K.ht_eq l d sat
  refine ⟨N, ⟨N ⊗ cokernel Y.arrow, constant_tensor c (constant_iff.2 ⟨q.bundle_iff.2 sat, by simp [q.size degree, z, w.degree],
    q.near_iff.2 fun Z _ _ => by simpa [z] using dgr_nonpos_of_isConstant w.const Z⟩), ?_⟩, N ◁ cokernel.π _ ≫ (ρ_ _).inv, c, r, epi_comp .., fun ι _ =>
    ⟨d, by simp, (auxiliaryTransform Y).pow ι, Lax.map_pow .., .trans (congrArg _ ?_) (Lax.map_bot _)⟩⟩
  · rw [Statement.Rules.rank_tensor _ c.1, r, q.size rank]; simpa [w.rank] using inv_mul_cancel₀ p.ne'
  obtain ⟨A, f, -, e⟩ := exists_im ((auxiliaryTransform Y).pow ι)
  have this i : f i ≫ cokernel.π Y.arrow = 0 := elementMap_ext fun a => by
    obtain ⟨b, k⟩ := mem_pow.1 (e ▸ ev_mem f a) i
    rw [elementMap_comp₂, ← show el Y.arrow b = el (f i) a from congrFun k (), ← elementMap_comp₂]; simp
  change push (N ◁ cokernel.π Y.arrow ≫ (ρ_ _).inv) (up N ((auxiliaryTransform Y).pow ι)) = ⊥
  simp only [← e, up_im, push_im, ← whiskerLeft_comp_assoc, this]; simp

def thin (S : Set Site) (t : List (Letter C)) : Class L := K.uses {a | a.1 ∈ S → a ∈ t}

theorem exists_factor (h : K.Has l E) (n : Neutral E) (lt : E < ⊤) (i : S.Infinite) (count : S.Countable) (sub : ∀ a ∈ l, a.1 ∈ S) :
    ∃ f : RiemannRochFamily.PreFactor S E ⊤, ∀ t, ∃ t', ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, K.thin S t X → K.thin S t' (f.down X) := by
  classical
  have p : 0 < 1 - rk E := by simpa using rk_strictMono lt
  obtain ⟨σ, inj, fix, s, new⟩ := exists_shift (i.sdiff (l.finite_toSet.image Prod.fst))
  have off t (m : t ∉ S) : σ t = t := fix t (m ·.1)
  have stay t : σ t ∈ S ↔ t ∈ S := by clear * - off inj; grind
  have first : s ∈ S := by_contra fun m => new s (off s m)
  let g : Renaming C := ⟨fun a => σ a.1, inj.prodMap injective_id⟩
  have fixed a (m : a ∈ l) : g a = a := Prod.ext (fix _ (·.2 ⟨a, m, rfl⟩)) rfl
  obtain ⟨N, V, u, c, r, _, kill⟩ := K.exists_quotient h n p s
  have fin {ι : Type} [Finite ι] {m} {X : L.Sub ι} (x : K.Has m X) : ∃ m' ⊆ m.map g, ∃ Y, K.Carries u m' (K.rename g X) Y := by
    have x := K.has_rename g x
    have d := x.1.filter (· ∉ l)
    obtain ⟨k, Z, e⟩ := K.has_mono x (d.append h.1 fun a => by simp +contextual) fun a => by rw [List.mem_append, List.mem_filter]; grind
    exact ⟨_, List.filter_sublist.subset, _, k, d.append (by simp) (by simp [g, new]), Z, e, rfl⟩
  have ex (ι : Type) [Finite ι] := exists_extension (ρ := fun X Y : L.Sub ι => ∃ m, K.Carries u m (K.rename g X) Y)
    (K.dense_has.mono (by rintro _ ⟨_, x⟩; obtain ⟨m, -, Y, k⟩ := fin x; exact ⟨Y, m, k⟩)) (rank N) fun ⟨_, x⟩ ⟨_, y⟩ => by
      obtain ⟨_, x, y⟩ := x.common y
      simpa [dist_eq_excess_add_excess, mul_add] using add_le_add (x.exc_le_rank_mul_exc_of_carries c y) (y.exc_le_rank_mul_exc_of_carries c x)
  choose d cont eq using ex
  have car {ι : Type} [Finite ι] (m k) (X : SumSubobject _ ι) : ∃ m', K.Carries u m' (K.rename g (K.φ m k X)) (d ι (K.φ m k X)) :=
    let ⟨m, _, Y, x⟩ := fin ⟨k, X, rfl⟩; ⟨m, eq _ ⟨m, x⟩ ▸ x⟩
  have two {ι : Type} [Finite ι] (X Y : L.Sub ι) : d ι (X ⊔ Y) = d ι X ⊔ d ι Y ∧ exc (d ι X) (d ι Y) ≤ rank N * exc X Y := by
    have := cont ι
    induction X using K.induction (ι := ι) with | closed => exact (isClosed_eq (by fun_prop) (by fun_prop)).and (isClosed_le (continuous_excess₃ (cont ι) continuous_const) (continuous_const.mul (continuous_excess₃ continuous_id continuous_const))) | word m k X => ?_
    induction Y using K.induction (ι := ι) with | closed => exact (isClosed_eq (by fun_prop) (by fun_prop)).and (isClosed_le (continuous_excess₃ continuous_const (cont ι)) (continuous_const.mul (continuous_excess₃ continuous_const continuous_id))) | word m' k' Y => ?_
    obtain ⟨m, x, y⟩ := (car m k X).choose_spec.common (car m' k' Y).choose_spec
    exact ⟨eq _ ⟨m, by rw [Hom.map_sup]; exact x.sup y⟩, by simpa only [Emb.excess_hom_eq] using x.exc_le_rank_mul_exc_of_carries c y⟩
  have map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X) : d κ (X.map f) = (d ι X).map f := by
    have := cont ι; have := cont κ
    induction X using K.induction (ι := ι) with
    | closed => exact isClosed_eq ((cont κ).comp (Lin.Sub.continuous_map f)) ((Lin.Sub.continuous_map f).comp (cont ι))
    | word m k X => exact eq _ ((car m k X).imp fun _ x => by rw [Hom.map_map]; exact x.map f)
  have self {ι : Type} [Finite ι] {X : L.Sub ι} (o : On Sᶜ X) : d ι X = X := by
    obtain ⟨F, -, away, x⟩ := K.exists_support o count
    refine Class.closure_induction (p := fun X => d ι X = X) x (isClosed_eq (cont ι) continuous_id) fun X ⟨m, x, f⟩ => eq _ ⟨m, ?_⟩
    have o a (k : a ∈ m) : a.1 ∉ S := fun s => away a (f a k) s s
    rw [K.has_fixed (g := g) x fun a k => Prod.ext (off _ (o a k)) rfl]
    exact K.carries_self u x (x.1.append h.1 fun a k j => o a k (sub a j)) (x.1.append (by simp) (by simpa using fun k => o (s, V) k first))
  have I : Limit.Induces ⊤ E ⊤ (d _) := by
    refine ⟨trivial, trivial, lt, fun {_ _ _ _ f X Y} _ _ l => ?_, fun {ι _ X} _ => ?_, fun f X _ _ => map f X⟩
    · rw [← map_le_iff, ← sup_eq_right] at l ⊢; rw [← map, ← (two ..).1, l]
    have z : d ι (E.pow ι) = ⊥ := eq _ ⟨[], by rw [Lax.map_pow, K.has_fixed h fixed]; exact kill ι⟩
    have a := (two X (E.pow ι)).2
    have b := (two ⊤ (X ⊔ E.pow ι)).2
    rw [r, le_inv_mul_iff₀ p] at a b
    simp [(two ..).1, z, self (On Sᶜ).top, exc] at a b ⊢
    linarith [rk_sup_add_inf X (E.pow ι), rk_pow (ι := ι) E]
  refine ⟨{
    down := ⟨d _, I.eq_top trivial le_top, I.eq_bot trivial bot_le, I.le_comap trivial trivial⟩
    down_induced X := by rw [sup_comm]; exact I.induced trivial
    down_sup _ := I.sup trivial trivial
    down_comap f _ := I.comap f trivial
    rk_down {ι} _ X := by rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 (I.pow_le (ι := ι)), ← I.rk_eq trivial, mul_div_cancel_left₀ _ I.pos.ne']
    down_off := self
    ht_down {ι _ X} b := ?_
    down_perm {ι _ k} X e := ?_ }, fun t => ⟨(s, V) :: t.map g, fun {ι _ X} ⟨m, x, f⟩ => ?_⟩⟩
  · choose m Y y near low using fun n => K.dense b _ (RiemannRochFamily.tolerance_pos₂ n)
    refine bdl_and_height_le_of_tendsto (((cont ι).tendsto X).comp (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (by simp) (near · |>.le) RiemannRochFamily.tendsto_tolerance_atTop)))
      (by simpa using (RiemannRochFamily.tendsto_tolerance_atTop.const_add (ht X)).div_const (1 - rk E)) (.of_forall fun n => ?_)
    obtain ⟨m, -, Z, z⟩ := fin (y n)
    grw [Function.comp_apply, eq _ ⟨m, z⟩, ← low n]
    simpa [K.ht_rename g (K.bdl_of_has (y n)), r, inv_mul_eq_div] using z.ht_le c
  · have := cont ι
    change d ι _ = perm k (d ι X)
    induction X using K.induction (ι := ι) with | closed => exact isClosed_eq ((cont ι).comp (perm k).continuous) ((perm k).continuous.comp (cont ι)) | word m j X => ?_
    obtain ⟨m, x⟩ := car m j X
    have x := x.rename (g := .ofPerm k) (.trans (List.map_congr_left fun a m => by exact Prod.ext (e _ (sub a m)) rfl) l.map_id)
      (by simp [Renaming.ofPerm, e s first])
    have comm t : k (σ t) = σ (k t) := by have := k.injective; clear * - this e off stay; grind
    rw [rename_rename, K.rename_congr_on (g := .comp (.ofPerm k) g) (g' := g.comp (.ofPerm k)) (on_univ _) fun a _ => Prod.ext (comm _) rfl,
      ← rename_rename, rename_ofPerm, rename_ofPerm] at x
    exact eq _ ⟨_, x⟩
  · obtain ⟨m', le, Y, y⟩ := fin x
    refine ⟨m' ++ [(s, V)], let ⟨_, k, _, _, e⟩ := y; ⟨k, _, e.trans (eq _ ⟨m', y⟩).symm⟩, List.forall_mem_append.2 ⟨fun a k => ?_, by simp⟩⟩
    obtain ⟨a, b, rfl⟩ := List.mem_map.1 (le k)
    exact fun j => .tail _ (List.mem_map_of_mem (f a b ((stay _).1 j)))

end GaussianFoundations.Cat.Completion
end
end

-- Categories/Completion/MetricCompletion.lean
section
noncomputable section
namespace GaussianFoundations.Limit
end GaussianFoundations.Limit
section
open GaussianFoundations GaussianFoundations.Limit
open Filter Topology Lin.Sub
variable {L L' : Lin} [Tensor L] [Degrees L] [World L'] {ι : Type} [Finite ι] {ε : ℝ}

theorem GaussianFoundations.Limit.Bound.near {L : Lin} [Ranked L] [Degrees L] {D : ι → L.Div} {w a m} {R' R : L.Sub ι} (h : Bound D w a R' R m) (p : 0 ≤ a) (Y' Y) :
    Bound D w a Y' Y (m + a * (dist R' Y' + dist R Y)) := fun X b => by
  grw [h X b, excess_triangle₄ X Y R, excess_triangle₄ R' Y' X, excess_le_dist₂ Y R, excess_le_dist₂ R' Y', dist_comm Y]; linarith

namespace GaussianFoundations.Limit.Power
end GaussianFoundations.Limit.Power
section
open GaussianFoundations GaussianFoundations.Limit GaussianFoundations.Limit.Power
variable (Λ : Power L L')

def GaussianFoundations.Limit.Power.closure : Class L' := ((⊤ : Class L).image Λ.emb.toHom).closure

theorem GaussianFoundations.Limit.Power.closure_emb (X : L.Sub ι) : Λ.closure (Λ.emb X) := subset_closure ⟨X, trivial, rfl⟩

theorem GaussianFoundations.Limit.Power.closure_perm (g) {Y : L'.Sub ι} (h : Λ.closure Y) : Λ.closure (perm g Y) :=
  map_mem_closure (perm g).continuous h fun _ ⟨X, _, e⟩ => ⟨perm g X, trivial, e ▸ Λ.emb.map_perm g X⟩

theorem GaussianFoundations.Limit.Power.exists_near {Y : L'.Sub ι} (h : Λ.closure Y) (p : 0 < ε) : ∃ X, Bdl X ∧ dist Y (Λ.emb X) < ε := by
  obtain ⟨_, ⟨X, -, rfl⟩, d⟩ := Class.closure_iff.1 h _ (half_pos p)
  obtain ⟨Z, b, e⟩ := (Degrees.dense (L := L)).exists_dist_lt X (half_pos p)
  exact ⟨Z, b, by linarith [dist_triangle Y (Λ.emb X) (Λ.emb Z), Λ.emb.dist_eq X Z]⟩

theorem GaussianFoundations.Limit.Power.exists_low {Y : L'.Sub ι} (h : Λ.closure Y) (b : Bdl Y) (p : 0 < ε) : ∃ X, Bdl X ∧ dist (Λ.emb X) Y < ε ∧ ht X < ht Y + ε := by
  obtain ⟨Z, -, d⟩ := Λ.exists_near h (half_pos p)
  obtain ⟨X, x⟩ := Λ.exists_best b
  obtain ⟨n, e, l⟩ := (((x.lim.tendsto_dist (Λ.to_emb Z)).eventually_lt_const d).and (x.tendsto_ht.eventually_lt_const (lt_add_of_pos_right _ p))).exists
  exact ⟨X n, x.bdl n, by linarith [dist_triangle_right (Λ.emb (X n)) Y (Λ.emb Z), Λ.emb.dist_eq (X n) Z], by simpa using l⟩

def GaussianFoundations.Limit.Power.move (g : Equiv.Perm Site) : Emb Λ.closure.lin Λ.closure.lin :=
  Λ.closure.retractEmb.compEmb ((perm g).comp Λ.closure.emb) fun _ _ X => Λ.closure_perm g (Class.incl_mem _ X)

def GaussianFoundations.Limit.Power.into : Emb L Λ.closure.lin := Λ.closure.retractEmb.compEmb Λ.emb.toEmb fun _ _ => Λ.closure_emb

@[simp] theorem GaussianFoundations.Limit.Power.incl_move (g) (X : Λ.closure.lin.Sub ι) : Λ.closure.incl (Λ.move g X) = perm g (Λ.closure.incl X) :=
  congrArg (Λ.closure.incl ·) (Λ.closure.retract_apply (Λ.closure_perm g (Class.incl_mem _ X)))

@[simp] theorem GaussianFoundations.Limit.Power.incl_into (X : L.Sub ι) : Λ.closure.incl (Λ.into X) = Λ.emb X := by simp [into, Λ.closure_emb]

instance : Sited Λ.closure.lin where
  perm := Λ.move
  perm_one X := Λ.closure.incl_eq_iff.1 (by rw [incl_move, perm_one])
  perm_mul g h X := Λ.closure.incl_eq_iff.1 (by simp only [incl_move, perm_mul])
  exists_fixed X := by simpa only [← Λ.closure.incl_eq_iff, incl_move] using Sited.exists_fixed (Λ.closure.incl X)

@[simp] theorem GaussianFoundations.Limit.Power.incl_perm (g) (X : Λ.closure.lin.Sub ι) : Λ.closure.incl (perm g X) = perm g (Λ.closure.incl X) := Λ.incl_move g X

theorem GaussianFoundations.Limit.Power.on_incl {S} {X : Λ.closure.lin.Sub ι} : On S X → On S (Λ.closure.incl X) := by simp only [On, ← incl_perm, Class.incl_eq_iff]; exact id

instance : Degrees Λ.closure.lin where
  divisors := Degrees.divisors L
  Bdl := Class.preimage Λ.closure.incl Bdl
  ht X := ht (Λ.closure.incl X)
  vol D X := vol (fun i => Λ.emb.div (D i)) (Λ.closure.incl X)
  dense := Metric.dense_iff.2 fun Y _ p => let ⟨X, b, d⟩ := Λ.exists_near (Class.incl_mem _ Y) p
    ⟨Λ.into X, by rwa [Metric.mem_ball', ← Class.dist_incl, incl_into], by simpa [Λ.emb.bdl_iff]⟩
  closed c := (Degrees.closed c).preimage Λ.closure.emb.continuous
  ht_nonneg h := ht_nonneg h
  ht_top := by simp [ht_top]
  ht_prod h k := by simpa using ht_prod h k
  continuous_vol D := (continuous_vol _).comp Λ.closure.emb.continuous
  vol_zero := by simp [vol_zero]
  vol_bot := by simp [Degrees.vol_bot]
  vol_add D E X := by simp only [map_add, Degrees.vol_add]; exact congrArg (_ + _ * ·) (Λ.emb.divisorDegree_div E)
  vol_prod D E X Y := by rw [← vol_prod, Lax.map_prod]; congr 1; ext1 (_ | _) <;> rfl
  vol_diagonal D E := by
    refine Eq.trans ?_ ((Degrees.vol_diagonal (Λ.emb.div D) (Λ.emb.div E)).trans (Λ.emb.div_inf D E ▸ Λ.emb.divisorDegree_div _))
    congr 1; ext1 (_ | _) <;> rfl
  exact {_ _ _ _ f D E X} i b := by
    simpa using Degrees.exact (f := f) (D := fun i => Λ.emb.div (D i)) (E := fun i => Λ.emb.div (E i))
      (fun k x h => i k x fun j l => h j (Λ.emb.div_mono l)) b

def GaussianFoundations.Limit.Power.ext : Ext L Λ.closure.lin where
  toEmb := Λ.into
  bdl_iff := (iff_of_eq (congrArg (Bdl ·) (Λ.incl_into _))).trans Λ.emb.bdl_iff
  ht_eq b := (congrArg ht (Λ.incl_into _)).trans (Λ.emb.ht_eq b)
  div := .id
  div_sup _ _ := rfl
  divisorDegree_div _ := rfl
  vol_eq D X := (congrArg (vol _) (Λ.incl_into _)).trans (Λ.emb.vol_eq D X)
  map_perm g X := Λ.closure.incl_eq_iff.1 (by rw [incl_perm, incl_into, incl_into, Λ.emb.map_perm])

theorem GaussianFoundations.Limit.Power.dist_ext (Y) (X : L.Sub ι) : dist Y (Λ.ext X) = dist (Λ.closure.incl Y) (Λ.emb X) := by rw [← incl_into, Class.dist_incl]; rfl

theorem GaussianFoundations.Limit.Power.keeps_ext : Λ.ext.Keeps := fun ι _ D w a m R' R p h X b => by
  have := Λ.keeps p h _ b
  rwa [← Λ.incl_into, ← Λ.incl_into, Class.excess_incl, Class.excess_incl] at this

theorem GaussianFoundations.Limit.Power.deg_incl (D : ι → Λ.closure.lin.Div) (X : Λ.closure.lin.Sub ι) : deg D X = deg (fun i => Λ.emb.div (D i)) (Λ.closure.incl X) := rfl

theorem GaussianFoundations.Limit.Power.incl_tens {κ : Type} [Finite κ] (X : Λ.closure.lin.Sub ι) (Y : Λ.closure.lin.Sub κ) :
    Λ.closure.incl (X.tens Y) = (Λ.closure.incl X).tens (Λ.closure.incl Y) := by simp [tens]

theorem GaussianFoundations.Limit.Power.slopesLe_incl {D a} {Y' Y : Λ.closure.lin.Sub ι} (b' : Bdl Y') (b : Bdl Y) (l : Y' ≤ Y) (h : SlopesLe D Y' Y a) :
    SlopesLe (fun i => Λ.emb.div (D i)) (Λ.closure.incl Y') (Λ.closure.incl Y) a := fun X x l' l'' => le_of_forall_pos_le_add fun ε p => by
  obtain ⟨t, q, k⟩ := exists_bound (D := D) (w := -a) (m := deg D Y' - a * rk Y') b' b l (fun X x p q => by linarith [h X x p q]) (half_pos p)
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt p (8 * t)
  obtain ⟨R', -, d'⟩ := Λ.exists_near (Class.incl_mem _ Y') p
  obtain ⟨R, -, d⟩ := Λ.exists_near (Class.incl_mem _ Y) p
  have := Λ.keeps (D := D) (w := -a) (R' := R') (R := R) q fun Z z => by
    simpa only [Emb.rk_eq, Emb.excess_hom_eq, ← Λ.ext.deg_eq D z] using! k.near q (Λ.ext R') (Λ.ext R) _ (Λ.ext.bdl_iff.2 z)
  have := this.near q (Λ.closure.incl Y') (Λ.closure.incl Y) X x
  simp only [excess_eq_zero₂.2 l', excess_eq_zero₂.2 l'', dist_ext, dist_comm (Λ.emb _)] at this
  change _ - deg D Y' ≤ a * (_ - rk Y') + ε
  linarith [mul_le_mul_of_nonneg_left (add_le_add d.le d'.le) q]

instance [Invariant L] [PreModel₂ L] : World Λ.closure.lin where
  toComplete := Class.complete_lin _ (Class.closed_closure _)
  rk_tens x y := by rw [← Class.rk_incl]; simpa [tens] using Tensor.rk_tens (Λ.on_incl x) (Λ.on_incl y)
  bdl_perm g X b := show Bdl (Λ.closure.incl _) by rw [incl_perm]; exact Invariant.bdl_perm g b
  ht_perm g X b := (congrArg ht (Λ.incl_perm g X)).trans (ht_perm g b)
  vol_perm g D X := (congrArg (vol _) (Λ.incl_perm g X)).trans (vol_perm ..)
  exists_packing ι _ _ := by
    obtain ⟨Φ, ⟨⟨Q, a⟩, b, f, i⟩, n⟩ := PreModel₂.exists_packing (L := L) ι
    exact ⟨Λ.ext Φ, ⟨⟨Λ.ext Q, by simpa using congrArg (Λ.ext ·) a⟩, by simpa using congrArg (Λ.ext ·) b, by simpa using congrArg (Λ.ext ·) f,
      by simpa using congrArg (Λ.ext ·) i⟩, Λ.ext.neutral_iff.2 n⟩
  deg_tens D E S X Y x y a b := by
    simpa only [Λ.deg_incl, map_add, incl_tens, Class.rk_incl] using
      World.deg_tens (fun i => Λ.emb.div (D i)) (fun i => Λ.emb.div (E i)) (Λ.on_incl x) (Λ.on_incl y) a b
  slopes_tens D E S X' X Y' Y x' x y' y a' a b' b l k := by
    have h := World.slopes_tens (fun i => Λ.emb.div (D i)) (fun i => Λ.emb.div (E i)) (Λ.on_incl x') (Λ.on_incl x) (Λ.on_incl y') (Λ.on_incl y) a' a b' b l k
    simp only [← map_add, ← incl_tens, ← Hom.map_sup] at h
    exact ⟨h.1, fun s t p q Z => h.2 s t (Λ.slopesLe_incl a' a l p) (Λ.slopesLe_incl b' b k q) (Λ.closure.incl Z)⟩

end

variable (L) in
theorem GaussianFoundations.Limit.exists_completion [Invariant L] [PreModel₂ L] : ∃ (L' : Lin) (_ : World L') (e : Ext L L'), e.Keeps ∧
    ∀ {ι : Type} [Finite ι] {Y : L'.Sub ι}, Bdl Y → ∀ ε > 0, ∃ X, Bdl X ∧ dist (e X) Y < ε ∧ ht X < ht Y + ε := by
  obtain ⟨L', _, ⟨Λ⟩⟩ := exists_power L
  exact ⟨_, inferInstance, Λ.ext, Λ.keeps_ext, fun {ι _ Y} b ε p => (Λ.exists_low (Class.incl_mem _ Y) b p).imp fun X h => by
    rwa [dist_comm, Λ.dist_ext, dist_comm]⟩

theorem GaussianFoundations.Ext.Keeps.slopesNear_iff {e : Ext L L'} (k : e.Keeps) {Y' Y : L.Sub ι} (q : IsSubbundlePair Y' Y) (a m : ℝ) :
    SlopesNear (fun _ => 0) (e Y') (e Y) a m ↔ SlopesNear (fun _ => 0) Y' Y a m := by
  have d {X : L.Sub ι} (b : Bdl X) : deg (fun _ => 0) (e X) = deg (fun _ => 0) X := by simpa using e.deg_eq (fun _ => 0) b
  refine ⟨fun h X x l l' => by simpa [d x, d q.1] using h (e X) (e.bdl_iff.2 x) (e.mono l) (e.mono l'), fun h X x l l' => le_of_forall_pos_le_add fun ε p => ?_⟩
  obtain ⟨t, p, b⟩ := exists_bound (D := fun _ => 0) (w := -a) (m := m + deg (fun _ => 0) Y' - a * rk Y') q.1 q.2 q.3
    (fun X x p q => by linarith [h X x p q]) p
  have := k p b X x
  simp only [map_zero, excess_eq_zero₂.2 l, excess_eq_zero₂.2 l'] at this
  rw [d q.1, e.rk_eq]; linarith

end

namespace GaussianFoundations.Cat
end GaussianFoundations.Cat
section
open GaussianFoundations GaussianFoundations.Cat
open CategoryTheory Statement Bridge

theorem GaussianFoundations.Cat.completionsExist : CompletionsExist := by
  intro C P _ _ _ _ _ _ τ
  obtain ⟨L, _, ⟨K⟩⟩ := exists_colimit (U := factor C) (·.2.2)
  let _ := K.tensor; let _ := K.atlas.degrees τ; have := K.invariant τ; have := K.incompleteModel_tensor τ
  obtain ⟨L', _, e, keeps, dense⟩ := GaussianFoundations.Limit.exists_completion L
  obtain ⟨δ, real⟩ := K.atlas.exists_realizes τ e
  have r l h : Realizes τ δ ((K.φ l h).comp e.toEmb) := by
    obtain ⟨a, b, c⟩ := real (K.mem_atlas l h)
    simp only [Chart.comp, Hom.comp_apply, Chart.pull_apply, push_id] at a b c
    exact ⟨a, b, c⟩
  refine ⟨L', _, ⟨⟨fun l h => (K.φ l h).comp e.toEmb, fun h h' X => congrArg (e ·) (K.cons h h' X), fun h' h X c => congrArg (e ·) (K.canon h' h X c)⟩,
    fun g l h X => (e.map_perm ..).symm.trans (congrArg (e ·) (K.move_apply ..)), fun l h => (r l h).bdl, fun l h => (r l h).ht_eq,
    fun {ι} _ l h X' X Q a m x' x q => ?_, fun b ε p => ?_⟩, δ, r⟩
  · have := K.atlas.near_iff τ (K.mem_atlas l h) (fun _ : ι => le_refl 0) (by rwa [ambient_self_eq_top]) (by rwa [ambient_self_eq_top]) q a m
    simp only [map_zero, sub_zero, Chart.pull_apply, push_id] at this
    refine (keeps.slopesNear_iff ⟨trivial, trivial, (K.φ l h).mono q.le⟩ a m).trans (.trans ?_ this)
    exact forall_congr' fun Z => by rw [← K.atlas.deg_eq, ← K.atlas.deg_eq]; exact ⟨fun h => h trivial, fun h _ => h⟩
  · obtain ⟨X, x, d, low⟩ := dense b ε p
    obtain ⟨l, h, X, rfl⟩ := K.onto X
    exact ⟨l, _, ⟨h, X, rfl⟩, d, (e.ht_eq x).trans_lt low⟩

end
end
end

-- Graphs/Boxes/QuantileSheaves.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology Set Metric
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] {y : c.Point}
  {T : Set Site} {g : ℕ → Equiv.Perm Site} {t : ℝ} {φ' φ : Z → ℝ}

variable (c) in
theorem exists_code_copies : ∃ (T : Set Site) (g : ℕ → Equiv.Perm Site), Copies c.σ.sites T g ∧ On T c.B := by
  obtain ⟨T, l, n, o⟩ := On.exists_countable c.off_B
  obtain ⟨g, C, -⟩ := exists_copies ℕ c.σ.countable n n (subset_compl_iff_disjoint_left.1 l)
  exact ⟨T, g, C, o⟩

theorem lies_meet (o : On T c.B) (y : c.Point) (z z') : Lies T (y.meet z z') :=
  (Lies T).sup (lies_sheaf (c.on_tr z o)) (lies_sheaf (y.on (c.on_tr z' o)))

section
variable (C : Copies c.σ.sites T g) (o : On T c.B)
include C o

theorem presents_meet (z z' : Z) (m r) : Presents (fun y : c.Point => copies g (y.meet z z') m r) (fun y => copies g (y.meet z' z) m r)
    fun k => copies g (sheaf ((c.σ.Γ k (sheaf (c.tr z c.B))).map (out k 1)) ⊔ (sheaf (c.tr z' c.B)).pow (Fin k)) m r := by
  have h i z : Letter c (perm (g i) (c.tr z c.B)) :=
    ⟨Constants.expr_perm _ (c.expr_tr z c.expr_B), On.compl (On.image (c.on_tr z o) _) (C.shared i)⟩
  refine Presents.sorted (F := fun i y => move (g i) (y.meet z z')) (F' := fun i y => move (g i) (y.meet z' z))
    (G := fun i k => move (g i) (sheaf ((c.σ.Γ k (sheaf (c.tr z c.B))).map (out k 1)) ⊔ (sheaf (c.tr z' c.B)).pow (Fin k))) (fun i => ?_) m r
  convert ((Presents.second (h i z)).sup_inf (.first (h i z'))).1 using 1 <;> funext x
  · simp [Curve.Point.meet, x.map_perm]
  · simp [Curve.Point.meet, x.map_perm, sup_comm]
  · rw [Pi.sup_apply, ← move_sheaf (g i) (c.tr z c.B), c.σ.Γ_move _ _ (C.fix i)]; simp

theorem tendsTo_meet (f : y.Fine) (l : c.S.t₁ < t) {z z' : Z} {J} (e : y.graph (fun σ => Z.exp z * c.S.q t (z * σ * z'⁻¹)) =ᵐ[volume] J) :
    TendsTo (fun m => copies g (y.meet z z') m ⌈(1 - t - Vanishing.margin m) * m⌉₊) J :=
  have h := Vanishing.tendsTo_sorted (separate_copies C (lies_meet o y z z')) ((f.corank_meet_le z z').trans_lt l)
  have e := (f.quantile_meet l z z').trans e
  ⟨h.1.congr e, h.2.trans_eq e, h.3, by simpa only [lenMod_congr e] using h.4, integral_congr_ae e ▸ h.5⟩

theorem volume_levels : ∀ᶠ y : c.Point in c.generic, ∀ φ' φ, IsProfile φ' → IsProfile φ → ∀ κ > 0,
    volume {t ∈ Ioo c.S.t₁ c.S.γ | ∃ χ, IsProfile χ ∧ χ ≤ φ' ∧ χ ≤ c.S.q t ∧ κ < y.Λ (c.S.q t) χ φ} ≤
      .ofReal (excMod (y.graph φ) c.B (y c.B) * (∫ σ, φ' σ) / κ) := by
  filter_upwards [c.fine, Presents.lower fun n : ℕ × ℕ => presents_meet C o 1 1 n.1 n.2] with y f low φ' φ p' p κ hκ
  have r' := f.regular p'
  have oV k := c.σ.vanLaws.on k (y.graph φ)
  have nV k := neutral_van (c := c) k (y.graph φ)
  have lies := lies_meet o y 1 1
  let X k := (c.σ.Γ k (sheaf c.B)).map (out k 1)
  let e k := slack (y.graph φ') g (y.meet 1 1) (c.σ.van k (y.graph φ)) (X k)
  have sum k m : ∑ i ∈ .range m, e k m (i + 1) ≤ m * (excMod (y.graph φ) c.B (y c.B) * ∫ σ, φ' σ) := by
    refine (sum_slack_le C (oV k) lies (nV k).1 r'.integrable r'.nonneg (N := c.σ.van k (y.graph φ) ⊔ (y c.B).pow _)
      (Bdl.map (c.finiteHeight_of_const (c.σ.const_Γ ..))) (Bdl.sup (nV k).1 (Bdl.pow (y.isBundle_point_apply _))) ?_ m).trans ?_
    · rw [sheaf_sup (nV k) (Neutral.pow (y.neutral _)), sheaf_pow (y.isBundle_point_apply _)]; gcongr; simp [Curve.Point.meet]; exact Lin.Sub.pow_mono le_sup_right
    have := p'.integral_nonneg
    grw [deg_graph f p', ← exc_sections_le_excMod (f.regular p) (Constants.regular_of_expr c.expr_B) (c.isBundle_of_expr c.expr_B) c.off_B (y.const _) (y.on c.off_B) k,
      ← excess_map_le₃ (out k 1) (c.σ.Γ k _), Lin.Sub.map_sup]
    gcongr; apply excess_mono₃ le_rfl; apply sup_le_sup
    exacts [map_le_iff.2 (left_le_comap_out ..), map_le_iff.2 fun x m => by simpa [out] using m]
  refine fatou (l := atTop) (P := fun m : ℕ => (· + Vanishing.margin m) ⁻¹' {t ∈ Ico 0 1 | ∀ᶠ k in atTop, κ ≤ e k m ⌈(1 - t) * m⌉₊})
    ((eventually_gt_atTop 0).mono fun m hm => (measure_preimage_add_right ..).trans_le <| fatou (l := atTop)
      (.of_forall fun k => markov hm hκ (fun i l => slack_nonneg C (oV k) r'.integrable l _) (sum k m)) (.of_forall fun t h => h.2.mono fun k l => ⟨h.1, l⟩))
    (.of_forall fun t ⟨ht, χ, q, l', l, big⟩ => ?_)
  have P := c.S.isProfile_q ht.1
  have r := f.regular q
  have hε := half_pos (sub_pos.2 big)
  filter_upwards [low (fun m => (m, ⌈(1 - t - Vanishing.margin m) * m⌉₊)) (c.graph (c.S.q t))
      ((c.fine.and (c.coe_graph P)).mono fun y h => tendsTo_meet C o h.1 ht.1 (by simpa using h.2.symm)) _ (y.graph φ) r (isPure_graph ..) _ hε,
    ((tendsTo_meet C o f ht.1 (z := 1) (z' := 1) (J := y.graph (c.S.q t)) (by simp)).lenMod.const_mul (∫ v, y.graph φ v)).eventually_le_const
      ((mul_zero _).trans_lt hε),
    (Vanishing.tendsto_margin.const_add t).eventually (Ico_mem_nhds (a := 1) (b := 0) (by linarith [c.S.t₁_pos, ht.1]) (by linarith [c.S.γ_le_one, ht.2]))]
    with m low small mem
  refine ⟨mem, low.mono fun k low => ?_⟩
  simp only [← sub_sub, c.tr_one, ← Λ_eq_boxLen f p] at low ⊢
  have hi : ⌈(1 - t - Vanishing.margin m) * m⌉₊ ≤ m := Nat.ceil_le.2 (mul_le_of_le_one_left m.cast_nonneg (by linarith [mem.1]))
  generalize ⌈(1 - t - Vanishing.margin m) * m⌉₊ = i at *
  have a := le_slack C (oV k) lies (nV k).1 r'.integrable r.integrable r.nonneg (y.graph_mono l') hi (X k)
  have b : copies g (sheaf (X k) ⊔ (sheaf c.B).pow (Fin k)) m i ≤ copies g (sheaf (X k) ⊔ (y.meet 1 1).pow (Fin k)) m i :=
    sorted_mono (fun _ _ => by apply Lax.mono; apply sup_le_sup le_rfl; apply Lin.Sub.pow_mono; simp [Curve.Point.meet]) i
  have d := mul_le_mul (exc_van_le_integral (k := k) (f.regular p) ⊤) (lenMod_mono_left (f.regular P).integrable (.of_forall (y.graph_mono l))
    (copies g (y.meet 1 1) m i)) (lenMod_nonneg ..) (deg_nonneg (f.regular p))
  have b := lenMod_mono r.integrable (sup_le_sup_right b (sheaf (c.σ.van k (y.graph φ))))
  simp only [e, X] at a b ⊢
  linarith

end

theorem Settled.symmetric (s : Settled y) (l : c.S.t₁ < t) : Symmetric y.Λ (c.S.q t) := by
  obtain ⟨T, g, C, o⟩ := exists_code_copies c
  have P := c.S.isProfile_q l
  let q z z' σ := Z.exp z * c.S.q t (z * σ * z'⁻¹)
  have Q z z' : IsProfile (q z z') := (P.shift z').pullback z
  have lim z z' := (c.fine.and (c.coe_graph (Q z z'))).mono fun y h => tendsTo_meet C o h.1 l h.2.symm
  have le z z' {φ' φ} (p' : IsProfile φ') (p : IsProfile φ) : y.Λ (q z z') φ' φ ≤ y.Λ (q z' z) φ φ' := by
    obtain ⟨y', e, f, x⟩ := (s.2.and (c.fine.and (Presents.exchange (fun m => presents_meet C o z z' m _) (lim z z') (lim z' z)))).exists
    rw [← e _ _ _ (Q ..) p' p, ← e _ _ _ (Q ..) p p', Λ_eq_boxLen f p, Λ_eq_boxLen f p']
    exact x _ _ (f.regular p') (f.regular p) (isPure_graph ..)
  refine ⟨P, fun z φ' φ p' p => ?_⟩
  unfold Flow.shift Flow.pullback
  simpa [q] using (le 1 z p' p).antisymm (le z 1 p p')

theorem Settled.isEven (s : Settled y) : IsEven (ell y.Λ) := s.rules.isEven_of_q fun _ m => s.symmetric m.1

variable (c) in
theorem thin : ∀ᶠ y : c.Point in c.generic, ∃ C > 0, ∀ b > 0, ell y.Λ 1 1 b ≤ C * b * c.modulus c.B 1 (C * b) := by
  obtain ⟨T, g, C, o⟩ := exists_code_copies c
  obtain ⟨t₂, l₁, l⟩ := exists_between c.S.t₁_lt
  obtain ⟨t₃, l₂, l₃⟩ := exists_between l
  have A := c.alg_of_expr c.expr_B
  filter_upwards [eventually_generic_settled c, volume_levels C o, c.excMod_graph A A] with y s V E
  refine s.rules.thin_of_levels s.isEven (q := c.S.q) l₂ (c.S.q_one_pos (l₁.trans l₂) l₃) (c.S.q_one_pos l₁ l) (fun b h => c.modulus_nonneg A 1 h.le)
    (c.monotoneOn_modulus A 1) ((ae_continuousAt_q c.S 1).mono fun t h m => have l := l₁.trans m.1
      ⟨c.S.isProfile_q l, h l, c.S.q_anti l m.2.le 1, c.S.q_anti l₁ m.1.le 1⟩) fun b hb ω big => ?_
  have near := (Continuous.tendsto (f := fun σ => c.modulus c.B 1 b + dist (c.tr σ c.B) c.B / 2) (by have ht := c.continuous_tr c.B; fun_prop) 1).eventually_le_const (u := ω) (by simpa)
  filter_upwards [(eventually_ball_subset near).filter_mono nhdsWithin_le_nhds] with r near κ hκ
  have B := Piece.ball (1 : Z) r
  have H := c.S.q_nonneg t₂ 1
  refine le_trans (measure_mono ?_) ((V _ _ (B.ind H) (B.ind hb.le) κ hκ).trans ?_)
  · exact fun t ⟨m, a, h, k⟩ => ⟨⟨l₁.trans m.1, m.2.trans l₃⟩, _, B.ind h.1, ind_mono h.2, k⟩
  have E := E _ (B.ind hb.le) 1 1
  simp only [c.tr_one, Flow.exp_one, one_mul, div_one, inv_one, mul_one] at E
  rw [B.integral, mul_comm, E, mul_assoc _ b, ← B.integral (a := b * ω)]
  gcongr .ofReal (_ * ?_ / _)
  refine integral_mono_of_nonneg (.of_forall fun σ => integral_nonneg (c.drift_nonneg A (c.alg_tr _ A)))
    (B.ind (mul_nonneg hb.le ((c.modulus_nonneg A 1 hb.le).trans big.le))).2 (.of_forall fun σ => ?_)
  by_cases m : σ ∈ ball 1 r
  · simpa only [ind_of_mem m, one_mul, Curve.modulus, div_le_iff₀' hb] using (c.modulus_mul_le A 1 σ hb).trans (near m)
  · simp [ind, indicator_of_notMem m]

end GaussianFoundations.Boxes
end
end

-- Graphs/Boxes/Main.lean
section
noncomputable section
namespace GaussianFoundations.Boxes
open Lin.Sub Sheaf Places Graphs MeasureTheory Filter Topology Set
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] {y : c.Point}
  {ψ φ' φ : Z → ℝ}

theorem Settled.exc_sections_copy_le (s : Settled y) (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) {g : Equiv.Perm Site} {k} (k') {Y : L.Sub (Fin k)}
    (d : Disjoint (g '' c.σ.sites) c.σ.sites) (reg : c.Reg Y) (o : On (g '' c.σ.sites)ᶜ Y) (l : Y ≤ c.K k ψ) :
    exc ((c.σ.copy g).Γ k' (sheaf Y)) ((perm g (c.K k' φ')).left (Fin k) ⊔ (c.K k φ).right (Fin k')) ≤ y.Λ ψ φ' φ := by
  by_cases b : Bdl Y
  swap
  · simpa [sheaf_of_not_isBundle b, exc] using (s.rules.bounds h p' p).1
  have C := c.σ.const_Γ k' (sheaf (perm g⁻¹ Y))
  obtain ⟨y', e, f, dΓ, dK⟩ := (s.2.and (c.fine.and ((c.eventually_dom (c.alg_of_const C)).and
    (c.eventually_dom ((c.alg_perm (g := g⁻¹)).2 (c.alg_K k φ)))))).exists
  have O {X : L.Sub (Fin k)} (o : On (g '' c.σ.sites)ᶜ X) : On c.σ.sitesᶜ (perm g⁻¹ X) :=
    (on_image_perm (g := g)).1 (by simpa [Set.image_compl_eq g.bijective] using o)
  have r := f.regular p'
  have d' := f.dom_K p' k'
  rw [← (perm g⁻¹).excess_hom_eq, c.σ.copy_Γ, Hom.map_sup, Lax.map_left, Lax.map_right, perm_inv_perm, perm_inv_perm, move_sheaf,
    ← y'.emb.exc_apply_apply dΓ (y'.Dom.sup (y'.Dom.left d') (y'.Dom.right dK)), y'.emb.map_sup (y'.Dom.left d') (y'.Dom.right dK), y'.emb.map_left d',
    y'.emb.map_right dK, y'.map_const C, f.apply_K p', y'.map_perm]
  grw [exc_sections_le_excMod r (Constants.regular_perm _ reg) (Invariant.bdl_perm _ b) (O o) (c.C.perm _ (y'.const _)) (O (y'.on (On.compl (c.on_K k φ) d))),
    excMod_perm r b (y'.isBundle_point_apply _), excMod_mono r.integrable r.nonneg l le_rfl, le_Λ f p' p, e _ _ _ h p' p]

theorem Settled.smul (s : Settled y) (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) {a : ℝ} (ha : 0 < a) :
    y.Λ (a • ψ) (a • φ') (a • φ) = a ^ 2 * y.Λ ψ φ' φ := by
  rw [s.rules.formula h p' p, s.rules.formula (h.smul ha.le) (p'.smul ha.le) (p.smul ha.le), ← integral_const_mul]
  congr with x
  simp only [integrand, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm _ a, s.isEven.smul ha (h.1 _) (mul_nonneg (inv_pos.2 (Z.exp_pos _)).le (p'.1 _)) (p.1 _), mul_left_comm]

theorem Settled.adj (s : Settled y) (h : IsProfile ψ) (p' : IsProfile φ') (p : IsProfile φ) : y.Λ (Z.adj ψ) φ φ' = y.Λ ψ φ' φ := by
  let e := (Homeomorph.shearMulRight Z).trans ((Homeomorph.inv Z).prodCongr (.refl Z))
  have m : MeasurePreserving e := ((Measure.measurePreserving_inv _).prod (.id _)).comp (measurePreserving_prod_mul ..)
  rw [s.rules.formula h p' p, s.rules.formula h.adj p p', ← m.integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  rintro ⟨σ, θ⟩
  have := Z.exp_pos σ
  have H := s.isEven.smul this (h.1 σ) (p.1 (σ * θ)) (mul_nonneg (inv_pos.2 this).le (p'.1 θ))
  rw [mul_inv_cancel_left₀ this.ne', s.isEven.symm (ψ σ)] at H
  simp only [show e (σ, θ) = (σ⁻¹, σ * θ) from rfl, integrand, Flow.adj, Flow.exp_inv, inv_inv, inv_mul_cancel_left, H]
  field_simp

variable (c)

theorem exists_boxes : Nonempty (GraphBoxes c) := by
  obtain ⟨y, s, C, hC, T⟩ := ((eventually_generic_settled c).and (thin c)).exists
  have R := s.rules
  have F := s.isEven
  have A := c.alg_of_expr c.expr_B
  have z (x : ℝ) := le_max_right x 0
  exact ⟨{
    ℓ := ell y.Λ, isEven := F, continuous := F.continuous, symm := F.symm, zero := F.zero
    nonneg m a b := by rw [F.clamp m a b]; exact F.nonneg (z _) (z _) (z _)
    mono {m a b m' a' b'} l l' l'' := by
      rw [F.clamp, F.clamp m' a']
      exact (F.anti (z m') (z _) (z _) (by gcongr)).trans (F.mono (z _) (z _) (z _) (by gcongr) (by gcongr))
    smul m a b p := by rw [F.clamp, F.clamp m, ← F.smul p (z _) (z _) (z _)]; simp only [mul_max_of_nonneg _ _ p.le, mul_zero]
    Λ_eq h p' p := s.2.mono fun y e => (e _ _ _ h p' p).trans (R.formula h p' p)
    thin := ⟨C, hC, fun _ _ _ => F.thin T⟩
    thin_lipschitz lip := F.thin_lipschitz hC T ((c.drift_le_mul lip).imp fun C H h p => (c.modulus_mem A 1 p).2.trans (by simpa using H h p))
    exc_le k' _ h p' p d r o l := (s.exc_sections_copy_le h p' p k' d r o l).trans_eq (R.formula h p' p)
    adj_bump := R.adj_bump (fun _ m => s.symmetric m.1) hC T (by simpa using c.tendsto_modulus A 1) }⟩

instance : GraphBoxes c := (exists_boxes c).some

theorem eventually_formula [GraphBoxes c] : ∀ᶠ y : c.Point in c.generic, ∀ ψ φ' φ, IsProfile ψ → IsProfile φ' → IsProfile φ →
    y.Λ ψ φ' φ = boxIntegral (GraphBoxes.ℓ c) ψ φ' φ ∧ Tendsto (fun k => excMod (y.graph φ') (c.K k ψ) (y (c.K k φ))) atTop (𝓝 (y.Λ ψ φ' φ)) :=
  (eventually_generic_settled c).mono fun _ s ψ _ _ h p' p =>
    have ⟨_, e, k⟩ := (s.2.and (GraphBoxes.Λ_eq h p' p)).exists
    ⟨(e _ _ _ h p' p).symm.trans k, tendsto_Λ s.1 p' p ψ⟩

theorem integral_le_excess_kernel_apply (f : y.Fine) (h : IsProfile ψ) (p : IsProfile φ) {k : ℕ} {w : ℝ} (l : w ≤ k) (e : ∫ σ, φ σ = w - ∫ σ, ψ σ) :
    ∫ σ, φ σ ≤ exc (c.K k ψ ⊓ c.σ.T k w) (y (c.K k φ)) := by
  obtain ⟨v, pos, -⟩ := f.exists_place (p := fun _ => True) (by simp)
  obtain ⟨r, bound⟩ := ((IsCompact.inv h.3).mul p.3).bddAbove_image Z.continuous_pos.continuousOn
  let u := Z.real (r + 1)
  have d : Disjoint (Z.shift u ψ).support φ.support := Set.disjoint_left.2 fun σ m m' => by
    have := bound (mem_image_of_mem _ (mul_mem_mul (inv_mem_inv.2 (subset_tsupport ψ (a := σ * u⁻¹) m)) (subset_tsupport φ m')))
    norm_num [u] at this
  have dT := c.alg_of_const (c.σ.const_T k w)
  have pure := Curve.Point.pure_of_unit pos
  let X := c.tr (u * (y.offset v)⁻¹) (c.K k ψ)
  have : val v (X ⊓ c.σ.T k w ⊓ y (c.K k φ)) ≤ val v (c.σ.van k (y.graph (Z.shift u ψ ⊔ φ)) ⊓ c.σ.T k w) := by
    rw [y.graph_sup, c.σ.vanLaws.sup (f.regular (h.shift u)) (f.regular p), val_inf v (Neutral.inf (neutral_van ..) (neutral_van ..)) (c.C.neutral (c.σ.const_T ..)),
      val_inf v (neutral_van ..) (neutral_van ..), ← f.apply_K p, ← f.apply_K (h.shift u), inf_right_comm X]
    grw [Lax.inf_le, Lax.inf_le, pure.val_tr _ (f.dom_K h k), inv_mul_cancel_right, c.K_shift h]
  have := rk_mono this
  rw [Spec.rk_eq, Spec.rk_eq, c.σ.vanLaws.rk_inf_T (f.regular ((h.shift u).sup p)) l, deg_graph f ((h.shift u).sup p), sup_eq_add (h.shift u) p d,
    integral_add' (h.shift u).2 p.2, Flow.integral_shift, e, add_sub_cancel, sub_self, max_self] at this
  rw [excess_eq_rank_sub_rank_inf₂, c.rk_K_inf_T h l, ← c.rk_tr (u * (y.offset v)⁻¹), (c.tr _).map_inf (c.Alg.inf (c.alg_K k ψ) dT) (c.alg_of_const (y.const _)),
    (c.tr _).map_inf (c.alg_K k ψ) dT, c.tr_const (y.const _), c.tr_const (c.σ.const_T ..)]
  linarith [le_max_left (w - ∫ σ, ψ σ) 0]

theorem castelnuovo (h : IsProfile ψ) {k : ℕ} {w : ℝ} (lo : ∫ σ, ψ σ ≤ w) (l : w ≤ k) (b : Bdl (c.K k ψ ⊓ c.σ.T k w)) :
    (w - ∫ σ, ψ σ) * ∫ σ, Z.exp σ * ψ σ ≤ ht (c.K k ψ ⊓ c.σ.T k w) := by
  obtain ⟨y, s, C, hC, T⟩ := ((eventually_generic_settled c).and (thin c)).exists
  refine s.rules.castelnuovo s.isEven hC T (by simpa using c.tendsto_modulus (c.alg_of_expr c.expr_B) 1) h (sub_nonneg.2 lo) fun φ' φ p' p e => ?_
  have r := s.1.regular p'
  have comp := mul_le_mul_of_nonneg_left (integral_le_excess_kernel_apply c s.1 h p l e) p'.integral_nonneg
  have le := (excMod_mono r.integrable r.nonneg (inf_le_left (b := c.σ.T k w)) le_rfl).trans (le_Λ s.1 p' p ψ k)
  set K := c.K k ψ ⊓ c.σ.T k w
  have H := (ht_add_le_height r.integrable (sheaf K ⊔ sheaf (y (c.K k φ)))).trans (height_sup_le ..)
  rw [Hom.map_sup, sat_sheaf b, sat_sheaf (y.isBundle_point_apply _), height_sheaf b, height_neutral (y.neutral _), deg_graph s.1 p'] at H
  rw [excMod_eq r.integrable r.nonneg b (y.isBundle_point_apply _), deg_graph s.1 p'] at le
  rw [e, exc] at comp
  linarith [Degrees.ht_nonneg (Bdl.sup b (y.isBundle_point_apply (c.K k φ)))]

end GaussianFoundations.Boxes
end
end

-- Statement/FieldOfIntegers.lean
section
namespace GaussianFoundations.Statement
open Filter Topology Galois Integers

structure LargeExtensions : Prop where
  exists_large (L : Lin) [World L] {P : Type} [Infinite P] : PrimeDivisors L P → (Neutral : Class L).HasSwaps →
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L'), φ.KeepsSlopes ∧ Integers.Large L'
  solves (L : Lin) [World L] [Integers.Large L] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (c : Label L G) (S g) :
    c.In Neutral → c.IsCocycle S g → ∃ u : Label L G, u.In Neutral ∧ u.Solves c S g
  closed (L : Lin) [World L] [Integers.Large L] : IsClosure (constants L) (constants L)

def LargeThetaModelExists : Prop := ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L), Integers.Large L ∧ Nonempty (Integers.Theta L)

variable {L : Lin} [World L] [Sheaves L] [Places L] (Θ : Integers.Theta L)

structure ClosedOrbits {Z : Flow} (c : Curve L Z) (D : PrimeDivisors L Nat.Primes) (p₀ : ℕ) (Fr : ℕ → Z) : Prop where
  pos (p) : Z.pos (Fr p) = Real.log p
  unique (p : ℕ) : p.Prime → p₀ ≤ p → ∃ v : c.Periodic, v.period = Fr p ∧ ∀ v' : c.Periodic, Z.pos v'.period = Real.log p → v' ≈ v
  likely : Tendsto (fun p => placesOver D p {w | ¬∃ v : c.Periodic, v.place = w ∧ Z.pos v.period = Real.log p}) cofinite (𝓝 0)

structure FieldOfIntegersStructure : Prop where
  embeds : ∃ Ω : SubField L, IsClosure Θ.field Ω
  acts {F : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : GalExt Θ.field F G) : NoSmallSubgroups G → ∃ (Z : Flow) (N : Cover Θ Z) (e : G ≃ₜ* Z.ker),
      Z.Lie ∧ N.field = F ∧ ∀ (ι : Type) [Finite ι] (g) (X : L.Sub ι), F X → N.act (e g) X = E g X
  cover : ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (φ : Ext L L') (D : PrimeDivisors L' Nat.Primes),
    φ.KeepsSlopes ∧ (Neutral : Class L').HasSwaps ∧ (∀ p, D.div p = φ.div (Θ.primes.div p)) ∧
    ∀ {Z : Flow} (N : Cover Θ Z), Z.Lie → ∃ (A : Z → L.Sub Unit) (θ : Classes Θ.primes Z) (p₀ : ℕ) (Fr : ℕ → Z),
      fieldOf A = N.field ∧ (∀ u z, N.act u (A z) = A (z * u)) ∧ θ.IsCode A ∧ θ.Full ∧ FiniteHeight A ∧
      (∃ c : Curve L' Z, (∀ z, c.A z = φ (A z)) ∧ (∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → c.C (φ X)) ∧ ClosedOrbits c D p₀ Fr) ∧
      Tendsto (fun p => placesOver Θ.primes p {v | ¬∃ u ∈ N.act.periods v, IsConj (Fr p) u}) cofinite (𝓝 0) ∧
      HasLFunctions p₀ fun p => (⟨Z.phase (Fr p), Z.pos_phase _⟩ : Z.ker)

structure FieldOfIntegersProperties : Prop where
  between {Z : Flow} {θ : Classes Θ.primes Z} {A : Z → L.Sub Unit} {Ω : SubField L} : θ.IsCode A → (∃ z, ¬Neutral (A z)) →
    IsClosure Θ.field Ω → Θ.field ≤ fieldOf A ∧ fieldOf A ≤ Ω
  galois {Z : Flow} {θ : Classes Θ.primes Z} {A : Z → L.Sub Unit} : θ.IsCode A → (∃ z, ¬Neutral (A z)) → θ.Full → IsGaloisExt Θ.field (fieldOf A)
  symmetries {Z : Flow} {θ : Classes Θ.primes Z} {A : Z → L.Sub Unit} : θ.IsCode A → (∃ z, ¬Neutral (A z)) → θ.Full → Faithful A →
    ∃ (Z' : Flow) (i : Z' →ₜ* Z) (N : Cover Θ Z'), Function.Injective i ∧ (∀ u, Z.pos (i u) = Z'.pos u) ∧ Set.range i = symmetries A ∧
      N.field = fieldOf A ∧ (∀ u z, N.act u (A z) = A (z * i u)) ∧ ∀ ε > 0, HoldsForMostPlaces Θ.primes fun x =>
        (∃ u ∈ N.act.periods x.2, Z'.pos u = Real.log x.1) ∧ ∀ u ∈ N.act.periods x.2, Z'.pos u = Real.log x.1 → dist (i u) (θ.cls x) ≤ ε
  unique {Z : Flow} {θ : Classes Θ.primes Z} {A B : Z → L.Sub Unit} : θ.Full → θ.IsCode A → (∃ z, ¬Neutral (A z)) → Faithful A →
    θ.IsCode B → (∃ z, ¬Neutral (B z)) → Faithful B → fieldOf A = fieldOf B

structure FieldOfIntegersLaws : Prop where
  embeddings {Ω : SubField L} (τ : PartialFieldEmb Θ.field L) : IsClosure Θ.field Ω → (∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → τ X = X) →
    τ.range ≤ Ω → ∃ s, ∀ t, τ (Θ.A t) = Θ.A (t + s)
  automorphisms {Ω : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : GalExt Θ.field Ω G) : IsClosure Θ.field Ω → ∃ β : ℝ → PartialFieldEmb Ω L, (∀ s t, β s (Θ.A t) = Θ.A (t + s)) ∧
      (∀ (ι : Type) [Finite ι] (X : L.Sub ι), Ω X → β 0 X = X ∧ (Continuous fun s => β s X) ∧
        ∀ s, Ω (β s X) ∧ (Neutral X → β s X = X) ∧ (∀ t, β (s + t) X = β t (β s X)) ∧ ∀ g, β s (E g X) = E g (β s X)) ∧
      ∀ τ : PartialFieldEmb Ω L, (∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → τ X = X) → τ.range ≤ Ω →
        ∃! u : ℝ × G, ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Ω X → τ X = β u.1 (E u.2 X)

def LargestGaloisExtensionBaseChange : Prop := ∀ {Ω : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (E : GalExt Θ.field Ω G), IsClosure Θ.field Ω → ∀ (L' : Lin) [World L'] [Integers.Large L'] (φ : Ext L L'), φ.KeepsSlopes →
  let K' := fieldOf fun t => φ (Θ.A t)
  let Ω' := constants L' ⊔ Ω.image ⟨φ.toEmb, φ.map_perm⟩
  IsClosure K' Ω' ∧ ∃ E' : GalExt K' Ω' G, ∀ (ι : Type) [Finite ι] (g) (X : L.Sub ι), Ω X → E' g (φ X) = φ (E g X)

def FieldOfIntegers : Prop := LargeThetaModelExists ∧
  ∀ (L : Lin) [World L] [Sheaves L] [Places L] [Integers.Large L] (Θ : Integers.Theta L), FieldOfIntegersStructure Θ ∧ FieldOfIntegersProperties Θ ∧ FieldOfIntegersLaws Θ ∧ LargestGaloisExtensionBaseChange Θ

end GaussianFoundations.Statement
end

-- Statement/SlidingFunctions.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Filter Topology MeasureTheory Set
open Integers (PrimePlace placesOver Cover)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ℓ s : ℕ} [Fact ℓ.Prime]
  {k : IntermediateField ℚ Qbar} [NumberField k] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {R : Digits L ℓ}

structure Extension (Θ : Integers.Theta L) (F : Frobenii Θ.primes) (Z : Flow) extends Cover Θ Z, Frobenius Θ.primes Z where
  period (p) : ∀ᵐ v ∂placesOver Θ.primes p, θ (p, v) ∈ act.periods v
  galois_θ (p) : ∀ᵐ v ∂placesOver Θ.primes p, galois (θ (p, v)) = F (p, v)
  exists_div (p) {U} : MeasurableSet U → ∃ V : L.Div, 0 ≤ V ∧ ∀ᵐ v, Places.order V v = {v | θ (p, v) ∈ U}.indicator (Θ.primes.ord p) v

structure GaloisData.IsBasis (S : GaloisData k ℓ) (b : GalQ → Fin s → ℤ_[ℓ]) : Prop where
  independent : LinearIndependent ℤ_[ℓ] fun i σ => (b σ i : ℚ_[ℓ])
  span : Submodule.span ℤ_[ℓ] (range fun i σ => (b σ i : ℚ_[ℓ])) = S.module

namespace Frobenius
variable (T : Frobenius D Z)

variable (k) in
def above : Subgroup Z := Z.ker ⊓ k.fixingSubgroup.comap T.galois.toMonoidHom

structure Realises (U : Motive S ι) (w : ℤ) (π : T.above k →ₜ* Matrix.unitaryGroup (Fin U.d) ℂ) : Prop where
  weight : U.HasWeight w
  irreducible : IsIrreducible fun g => (π g).1
  roots : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, ∀ (n : ℕ) (g : T.above k) (σ : k.fixingSubgroup),
    g = Z.phase (T.θ (p, v) ^ n) → σ = T.galois (T.θ (p, v) ^ n) →
      (π g).1.charpoly.roots = (U.ρ σ).charpoly.roots.map (· / ((((p : ℝ) ^ n) ^ ((w : ℝ) / 2) : ℝ) : ℂ))

def Selects (ω : PrimePlace L) (𝔭 : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers k)) (g : T.above k) : Prop :=
  ∃ n, IsLeast {n : ℕ | 0 < n ∧ T.galois (T.θ ω ^ n) ∈ k.fixingSubgroup} n ∧ normOf 𝔭 = ω.1 ^ n ∧ g = Z.phase (T.θ ω ^ n) ∧
    ∃ σ, IsFrobAt 𝔭 σ ∧ σ.1⁻¹ * T.galois (T.θ ω ^ n) ∈ inertia ω.1

variable (k) in
structure ForIdeals : Prop where
  onto (σ : k.fixingSubgroup) : ∃ g : T.above k, T.galois g = σ
  place : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, ∃ 𝔭, ∃ g : T.above k, T.Selects (p, v) 𝔭 g
  ideal : ∀ᶠ 𝔭 in cofinite, ∃ p, ∃ᵐ v ∂placesOver D p, ∃ g : T.above k, T.Selects (p, v) 𝔭 g
  roots {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {U : Motive S ι} {w π} : T.Realises U w π →
    ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver D p, ∀ 𝔭 g σ, T.Selects (p, v) 𝔭 g → IsFrobAt 𝔭 σ →
      (π g).1.charpoly.roots = (U.ρ σ).charpoly.roots.map (· / (((normOf 𝔭 : ℝ) ^ ((w : ℝ) / 2) : ℝ) : ℂ))

structure HasCoherence (c : Lead R) (b : Z → Fin s → ℤ_[ℓ]) (N : ℕ) : Prop where
  limits {κ δ} : IsNarrow κ δ → ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (T.coherence c b N κ δ)) ∧
    ∀ᶠ n in atTop, Tendsto (fun ξ => ∫ z in unitBand Z ξ, T.energy c b N κ δ n z) atTop (𝓝 (a n))
  pointwise {κ δ} : IsNarrow κ δ → (∀ᵐ ζ, ContinuousAt κ ζ ∧ ContinuousAt δ ζ) → ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (T.coherence c b N κ δ)) ∧
    ∀ᶠ n in atTop, Tendsto (T.energy c b N κ δ n) (comap Z.pos atTop) (𝓝 (a n))
  continuous {κ δ} {κ' : ℕ → Z → ℝ} {δ' : ℕ → Z → Controls ℓ → UnitAddCircle} (B : ℝ) : IsNarrow κ δ → (∀ i, IsNarrow (κ' i) (δ' i)) →
    (∀ i ζ, κ' i ζ ≤ B ∧ (κ' i ζ ≠ 0 → |Z.pos ζ| ≤ B)) → (∀ᵐ ζ, Tendsto (κ' · ζ) atTop (𝓝 (κ ζ)) ∧ TendstoUniformly (δ' · ζ) (δ ζ) atTop) →
      Tendsto (fun i => T.coherence c b N (κ' i) (δ' i)) atTop (𝓝 (T.coherence c b N κ δ))
  dense {κ : Z → ℝ} {δ : Z → Controls ℓ → UnitAddCircle} : IsNarrow κ δ → ∃ (κ' : ℕ → Z → ℝ) (δ' : ℕ → Z → Controls ℓ → UnitAddCircle) (B : ℝ),
    (∀ i, IsNarrow (κ' i) (δ' i) ∧ Continuous (κ' i) ∧ Continuous (δ' i)) ∧ (∀ i ζ, κ' i ζ ≤ B ∧ (κ' i ζ ≠ 0 → |Z.pos ζ| ≤ B)) ∧
      ∀ᵐ ζ, Tendsto (κ' · ζ) atTop (𝓝 (κ ζ)) ∧ TendstoUniformly (δ' · ζ) (δ ζ) atTop

variable (S) in
structure SlidingFunctionCoherence (c : Lead R) (b : Z → Fin s → ℤ_[ℓ]) : Prop where
  coherence : ∀ N > 0, T.HasCoherence c b N
  real : ∃ 𝒮 : Submodule ℝ C(Z, ℝ), FiniteDimensional ℝ 𝒮 ∧
    Module.finrank ℝ 𝒮 = Module.finrank ℚ_[ℓ] (Submodule.span ℚ_[ℓ] (range fun (i : Fin S.r × Fin S.r) σ => S.ρ σ i.1 i.2)) ∧
    ∀ φ : Z → ℝ, Measurable φ → IsLocallyBounded φ → (T.Slides c b φ ↔ ∃ ψ ∈ 𝒮, φ =ᵐ[volume] ψ)
  complex (ι : ℚ_[ℓ] →+* ℂ) (w : Motive S ι → ℤ) (π : ∀ U : Motive S ι, T.above k →ₜ* Matrix.unitaryGroup (Fin U.d) ℂ) (t : Motive S ι → Z → ℂ) :
    (∀ U, T.Realises U (w U) (π U)) → (∀ U ξ (g : T.above k), t U (Z.real ξ * g) = Real.exp (w U * ξ / 2) * (π U g).1.trace) →
      ∀ φ : Z → ℂ, Measurable φ → IsLocallyBounded φ → (T.Slides c b (fun ζ => (φ ζ).re) ∧ T.Slides c b (fun ζ => (φ ζ).im) ↔
        ∃ ψ ∈ Submodule.span ℂ {ψ : Z → ℂ | ∃ U z, ψ = fun ζ => t U (ζ * z)}, φ =ᵐ[volume] ψ)

structure Theorems : Prop where
  one {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {ι} (U : Motive S ι) : ∃ w π, T.Realises U w π
  two {ℓ s : ℕ} [Fact ℓ.Prime] (S : GaloisData ⊥ ℓ) {R : Digits L ℓ} (c : Lead R) {b : GalQ → Fin s → ℤ_[ℓ]} : 0 < S.r → S.IsBasis b →
    T.SlidingFunctionCoherence S c fun ζ => b (T.galois ζ)

end Frobenius

structure FrobeniusSystemProperties (Θ : Integers.Theta L) (F : Frobenii Θ.primes) : Prop where
  extensions : ∃ (Z₀ : Flow) (M₀ : Cover Θ Z₀), ∀ (Z : Flow) (M : Cover Θ Z), M₀.field ≤ M.field →
    (∃ E : Extension Θ F Z, E.toCover = M) ∧ ∀ E : Extension Θ F Z, E.toCover = M → E.Theorems
  ideals {Z : Flow} (E : Extension Θ F Z) (k : IntermediateField ℚ Qbar) [NumberField k] : E.ForIdeals k
  marks (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (Digits L ℓ) ∧ ∀ R : Digits L ℓ, Nonempty (Lead R)
  basis {ℓ : ℕ} [Fact ℓ.Prime] (S : GaloisData ⊥ ℓ) : 0 < S.r → ∃ (s : ℕ) (b : GalQ → Fin s → ℤ_[ℓ]), S.IsBasis b
  colours {Z : Flow} (E : Extension Θ F Z) : Function.Bijective fun x : ℝ × E.above ⊥ => Z.real x.1 * x.2

end GaussianFoundations.SlidingFunctions
end
end

-- SlidingFunctions/Systems/Defs.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions
end GaussianFoundations.SlidingFunctions
section
open GaussianFoundations GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Filter Topology Set Polynomial NumberField IsDedekindDomain Module
open scoped Classical Kronecker

namespace GaussianFoundations.SlidingFunctions.Systems
end GaussianFoundations.SlidingFunctions.Systems
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.Systems

section
variable {G K : Type} [Group G] [Field K]

def GaussianFoundations.SlidingFunctions.Systems.char {n : Type} [Fintype n] {H : Subgroup G} (ρ : H → Matrix n n K) (σ : G) : K := if h : σ ∈ H then (ρ ⟨σ, h⟩).trace else 0

def GaussianFoundations.SlidingFunctions.Systems.IsChar (H : Subgroup G) (f : G → K) : Prop := ∃ (d : ℕ) (ρ : H →* Matrix (Fin d) (Fin d) K), char ρ = f

def GaussianFoundations.SlidingFunctions.Systems.IsIrr (H : Subgroup G) (u : G → ℂ) : Prop := ∃ (d : ℕ) (ρ : H →* Matrix (Fin d) (Fin d) ℂ), IsIrreducible ρ ∧ char ρ = u

def GaussianFoundations.SlidingFunctions.Systems.pieces (H : Subgroup G) (f : G → ℂ) : Multiset (G → ℂ) :=
  if h : ∃ s : Multiset (G → ℂ), (∀ u ∈ s, IsIrr H u) ∧ s.sum = f then h.choose else 0

def GaussianFoundations.SlidingFunctions.Systems.parts (H : Subgroup G) (f : G → ℂ) : Finset (G → ℂ) := (pieces H f).toFinset

def GaussianFoundations.SlidingFunctions.Systems.mult (H : Subgroup G) (f u : G → ℂ) : ℕ := (pieces H f).count u

def GaussianFoundations.SlidingFunctions.Systems.dim (f : G → ℂ) : ℕ := ⌊(f 1).re⌋₊

def GaussianFoundations.SlidingFunctions.Systems.eigen (f : G → ℂ) (σ : G) : Multiset ℂ := if h : ∃ s : Multiset ℂ, ∀ j : ℕ, f (σ ^ j) = (s.map (· ^ j)).sum then h.choose else 0

def GaussianFoundations.SlidingFunctions.Systems.unit (H : Subgroup G) : G → K := indicator H 1

def GaussianFoundations.SlidingFunctions.Systems.dual (f : G → K) (σ : G) : K := f σ⁻¹

def GaussianFoundations.SlidingFunctions.Systems.conjugate (g : G) (f : G → K) (σ : G) : K := f (g⁻¹ * σ * g)

def GaussianFoundations.SlidingFunctions.Systems.reps (H H' : Subgroup G) : Finset G :=
  if h : (range fun x : H' ⧸ H.subgroupOf H' => x.out.1).Finite then h.toFinset else ∅

def GaussianFoundations.SlidingFunctions.Systems.induce (H H' : Subgroup G) (f : G → K) : G → K := ∑ g ∈ reps H H', conjugate g f

def GaussianFoundations.SlidingFunctions.Systems.kernel {X : Type} (f : G → X) : Subgroup G where
  carrier := {τ | ∀ σ, f (σ * τ) = f σ}
  one_mem' := by simp
  mul_mem' h k σ := by rw [← mul_assoc, k, h]
  inv_mem' h σ := by rw [← h, inv_mul_cancel_right]

def GaussianFoundations.SlidingFunctions.Systems.translates (H : Subgroup G) (f : G → K) : Submodule K (G → K) := .span K ((fun g σ => f (σ * g)) '' H)

variable (K) in
def GaussianFoundations.SlidingFunctions.Systems.classes (H : Subgroup G) : Submodule K (G → K) :=
  { carrier := {x | (∀ σ ∉ H, x σ = 0) ∧ ∀ g ∈ H, ∀ σ, x (g * σ) = x (σ * g)}
    zero_mem' := by simp, add_mem' h k := ⟨fun σ m => by simp [h.1 σ m, k.1 σ m], fun g m σ => by simp [h.2 g m, k.2 g m]⟩
    smul_mem' a x h := ⟨fun σ m => by simp [h.1 σ m], fun g m σ => by simp [h.2 g m]⟩ }

def GaussianFoundations.SlidingFunctions.Systems.convolve (c : G →₀ K) (x : G → K) (σ : G) : K := c.sum fun g a => a * x (g * σ)

variable (G) in
class GaussianFoundations.SlidingFunctions.Systems.Characters : Prop where
  sum_pieces {H : Subgroup G} {f} : IsChar H f → (pieces H f).sum = f
  pieces_sum {H : Subgroup G} {s : Multiset _} : (∀ u ∈ s, IsIrr H u) → pieces H s.sum = s
  independent (H : Subgroup G) : LinearIndepOn ℂ id {u | IsIrr H u}
  separate {H : Subgroup G} {d} {ρ : H →* Matrix (Fin d) (Fin d) ℂ} (A : Matrix (Fin d) (Fin d) ℂ) (s : Finset (G → ℂ)) : IsIrreducible ρ →
    ∃ c : G →₀ ℂ, ↑c.support ⊆ (H : Set G) ∧ convolve c (char ρ) = char (fun σ => ρ σ * A) ∧ ∀ u ∈ s, IsIrr H u → u ≠ char ρ → convolve c u = 0
  span_eq_top {H : Subgroup G} {d} {ρ : H →* Matrix (Fin d) (Fin d) ℂ} : IsIrreducible ρ → Submodule.span ℂ (range ρ) = ⊤
  mem_pieces_iff_hom {H : Subgroup G} {d r} {π : H →* Matrix (Fin d) (Fin d) ℂ} {ρ : H →* Matrix (Fin r) (Fin r) ℂ} : IsIrreducible π →
    IsSemisimple ρ → (char π ∈ pieces H (char ρ) ↔ ∃ A : Matrix (Fin r) (Fin d) ℂ, A ≠ 0 ∧ ∀ σ, ρ σ * A = A * π σ)
  mem_translates_char {K : Type} [Field K] [CharZero K] {H : Subgroup G} {r x} {ρ : H →* Matrix (Fin r) (Fin r) K} : IsSemisimple ρ →
    (x ∈ translates H (char ρ) ↔ ∃ A : Matrix (Fin r) (Fin r) K, x = char fun σ => ρ σ * A)
  mem_pieces_iff {H H' : Subgroup G} {f u} : IsChar H f → H ≤ H' → (u ∈ pieces H f ↔ IsIrr H u ∧ u ∈ translates H' f)
  translates_eq {H H' : Subgroup G} {f} : IsChar H f → H ≤ H' → translates H' f = ⨆ u ∈ pieces H f, translates H' u
  inf_classes {H H' : Subgroup G} {f} : IsChar H f → H ≤ H' → translates H' f ⊓ classes ℂ H = .span ℂ (parts H f)
  finrank_translates {H H' : Subgroup G} {f} : IsChar H f → H ≤ H' → H.relIndex H' ≠ 0 →
    FiniteDimensional ℂ (translates H' f) ∧ finrank ℂ (translates H' f) = H.relIndex H' * ∑ u ∈ parts H f, dim u ^ 2

variable (G) in
class GaussianFoundations.SlidingFunctions.Systems.Products : Prop where
  translates_mul {H : Subgroup G} {f f' : G → ℂ} : IsChar H f → IsChar H f' → translates H (f * f') = translates H f * translates H f'
  mult_mul_dual {H : Subgroup G} {f u} : IsChar H f → IsIrr H u → mult H (f * dual u) (unit H) = mult H f u
  mult_induce {H H' : Subgroup G} [H.FiniteIndex] {f v} : IsChar H f → H ≤ H' → IsIrr H' v →
    mult H' (induce H H' f) v = mult H (f * dual v) (unit H)

end

def GaussianFoundations.SlidingFunctions.Systems.usual : Filter ℕ := .comk (fun s => (fun x : ℕ => ({p ∈ s | p.Prime ∧ p ≤ x}.ncard : ℝ)) =o[atTop] fun x => x / Real.log x)
  (by simp) (fun _ h _ l => Asymptotics.IsBigO.trans_isLittleO (Asymptotics.isBigO_of_le _ fun x => by
    simp only [Real.norm_natCast, Nat.cast_le]
    exact ncard_le_ncard (fun p m => by exact ⟨l m.1, m.2⟩) ((finite_Iic x).subset fun _ m => by exact m.2.2)) h)
  fun s h t k => (Asymptotics.isBigO_of_le _ fun x => by
    simp only [← Nat.cast_add, Real.norm_natCast, Nat.cast_le, mem_union, or_and_right]; exact ncard_union_le {p ∈ s | p.Prime ∧ p ≤ x} {p ∈ t | p.Prime ∧ p ≤ x}).trans_isLittleO (h.add k)

def GaussianFoundations.SlidingFunctions.Systems.primeOf {k : Type} [Field k] [NumberField k] (𝔭 : HeightOneSpectrum (𝓞 k)) : ℕ := (normOf 𝔭).minFac

def GaussianFoundations.SlidingFunctions.Systems.degOf {k : Type} [Field k] [NumberField k] (𝔭 : HeightOneSpectrum (𝓞 k)) : ℕ := Nat.log (primeOf 𝔭) (normOf 𝔭)

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime]

def GaussianFoundations.SlidingFunctions.Systems.frobAt (𝔭 : HeightOneSpectrum (𝓞 k)) : k.fixingSubgroup := Classical.epsilon (IsFrobAt 𝔭)

def GaussianFoundations.SlidingFunctions.Systems.idealsOver (k : Type) [Field k] [NumberField k] (p : ℕ) : Finset (HeightOneSpectrum (𝓞 k)) :=
  if h : {𝔭 : HeightOneSpectrum (𝓞 k) | primeOf 𝔭 = p}.Finite then h.toFinset else ∅

structure GaussianFoundations.SlidingFunctions.Systems.Selects (τ : GalQ) (𝔭 : HeightOneSpectrum (𝓞 k)) : Prop where
  isFrobenius : IsFrobenius (primeOf 𝔭) τ
  pow_mem {j : ℕ} : τ ^ j ∈ k.fixingSubgroup ↔ degOf 𝔭 ∣ j
  isFrobAt : IsFrobAt 𝔭 ⟨τ ^ degOf 𝔭, pow_mem.2 dvd_rfl⟩

variable (k) in
class GaussianFoundations.SlidingFunctions.Systems.Ideals : Prop where
  prime_primeOf (𝔭 : HeightOneSpectrum (𝓞 k)) : (primeOf 𝔭).Prime
  degOf_pos (𝔭 : HeightOneSpectrum (𝓞 k)) : 0 < degOf 𝔭
  normOf_eq (𝔭 : HeightOneSpectrum (𝓞 k)) : normOf 𝔭 = primeOf 𝔭 ^ degOf 𝔭
  natCast_mem {p : ℕ} {𝔭 : HeightOneSpectrum (𝓞 k)} : p.Prime → ((p : 𝓞 k) ∈ 𝔭.asIdeal ↔ primeOf 𝔭 = p)
  mem_idealsOver {p 𝔭} : 𝔭 ∈ idealsOver k p ↔ primeOf 𝔭 = p
  sum_degOf_le (p) : ∑ 𝔭 ∈ idealsOver k p, degOf 𝔭 ≤ finrank ℚ k
  isFrobAt_frobAt (𝔭 : HeightOneSpectrum (𝓞 k)) : IsFrobAt 𝔭 (frobAt 𝔭)
  isFrobAt_conj {𝔭} {σ : k.fixingSubgroup} : IsFrobAt 𝔭 σ → ∀ g, IsFrobAt 𝔭 (g * σ * g⁻¹)
  isFrobAt_exists_conj {𝔭} {σ τ : k.fixingSubgroup} : IsFrobAt 𝔭 σ → IsFrobAt 𝔭 τ → ∃ g, InInertiaAt 𝔭 ((g * σ * g⁻¹)⁻¹ * τ)
  inInertiaAt_inInertia {𝔭} {σ : k.fixingSubgroup} : InInertiaAt 𝔭 σ → InInertia (primeOf 𝔭) σ
  exists_inInertiaAt {p : ℕ} {σ : k.fixingSubgroup} : p.Prime → InInertia p σ → ∃ 𝔭, primeOf 𝔭 = p ∧ InInertiaAt 𝔭 σ
  isFrobAt_exists_pow {𝔭} {σ : k.fixingSubgroup} : IsFrobAt 𝔭 σ → inertia (primeOf 𝔭) ≤ k.fixingSubgroup →
    ∃ τ, Selects τ 𝔭 ∧ (τ ^ degOf 𝔭)⁻¹ * σ ∈ inertia (primeOf 𝔭)
  exists_selects {p : ℕ} {τ} : p.Prime → IsFrobenius p τ → inertia p ≤ k.fixingSubgroup → ∃ 𝔭 : GalQ → HeightOneSpectrum (𝓞 k),
    (∀ 𝔮, primeOf 𝔮 = p ↔ ∃ g, 𝔭 g = 𝔮) ∧ (∀ g, Selects (g⁻¹ * τ * g) (𝔭 g)) ∧ ∀ g g', 𝔭 g = 𝔭 g' ↔ ∃ j : ℕ, g⁻¹ * τ ^ j * g' ∈ k.fixingSubgroup
  induce_pow {p : ℕ} {τ x} : p.Prime → IsFrobMod p τ → inertia p ≤ k.fixingSubgroup → x ∈ classes ℂ k.fixingSubgroup → inertia p ≤ kernel x →
    ∀ j : ℕ, induce k.fixingSubgroup ⊤ x (τ ^ j) = ∑ 𝔭 ∈ idealsOver k p with degOf 𝔭 ∣ j, degOf 𝔭 * x ((frobAt 𝔭).1 ^ (j / degOf 𝔭))

class GaussianFoundations.SlidingFunctions.Systems.Densities : Prop where
  densityOne_iff {k : IntermediateField ℚ Qbar} [NumberField k] {s : Set (HeightOneSpectrum (𝓞 k))} :
    DensityOne s ↔ ∀ᶠ p in usual, ∀ 𝔭, normOf 𝔭 = p → 𝔭 ∈ s
  most_iff {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Q : ℕ → Prop} :
    Integers.HoldsForMostPlaces D (fun ω => Q ω.1) ↔ ∀ᶠ p in usual, Q p
  chebotarev {Q : ℕ → Prop} : (∀ᶠ p in usual, Q p) → Dense {σ | ∃ p, p.Prime ∧ Q p ∧ IsFrobenius p σ}
  dense_places {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {Q} :
    Integers.HoldsForMostPlaces D Q → Dense {σ | ∃ ω, Q ω ∧ T.galois (T.θ ω) = σ}
  integral_places {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {H : Subgroup GalQ}
    {p : Nat.Primes} {x τ} : IsOpen (H : Set GalQ) → x ∈ classes ℂ H → inertia p ≤ kernel x → IsFrobMod p τ →
      MeasureTheory.Integrable (fun v => x (T.galois (T.θ (p, v)))) (Integers.placesOver D p) ∧
        ∫ v, x (T.galois (T.θ (p, v))) ∂Integers.placesOver D p = induce H ⊤ x τ / H.index

def GaussianFoundations.SlidingFunctions.GaloisData.char (S : GaloisData k ℓ) (ι : ℚ_[ℓ] →+* ℂ) (σ : GalQ) : ℂ := ι (S.f σ)

abbrev GaussianFoundations.SlidingFunctions.Motive.char {S : GaloisData k ℓ} {ι} (U : Motive S ι) : GalQ → ℂ := Systems.char U.ρ

variable (ι : ℚ_[ℓ] →+* ℂ)

def GaussianFoundations.SlidingFunctions.Systems.IsSystem (H : Subgroup GalQ) (f : GalQ → ℂ) : Prop :=
  ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (S : GaloisData k ℓ), k.fixingSubgroup = H ∧ S.char ι = f

def GaussianFoundations.SlidingFunctions.Systems.IsMotive (H : Subgroup GalQ) (u : GalQ → ℂ) : Prop := ∃ f, IsSystem ι H f ∧ u ∈ pieces H f

variable (ℓ) in
structure GaussianFoundations.SlidingFunctions.Systems.IsGood {X : Type} (f : GalQ → X) (p : ℕ) : Prop where
  prime : p.Prime
  ne : p ≠ ℓ
  le : inertia p ≤ kernel f

def GaussianFoundations.SlidingFunctions.Systems.adic : Subalgebra ℂ (GalQ → ℂ) := Algebra.adjoin ℂ {y | ∃ x : GalQ → ℚ_[ℓ], Continuous x ∧ y = fun σ => ι (x σ)}

class GaussianFoundations.SlidingFunctions.Systems.Operations : Prop where
  zero {H : Subgroup GalQ} : IsOpen (H : Set GalQ) → IsSystem ι H 0
  one : IsSystem ι ⊤ 1
  cyclo : IsSystem ι ⊤ (cyclo ι)
  add {H f f'} : IsSystem ι H f → IsSystem ι H f' → IsSystem ι H (f + f')
  mul {H f f'} : IsSystem ι H f → IsSystem ι H f' → IsSystem ι H (f * f')
  restrict {H H' : Subgroup GalQ} {f} : IsSystem ι H' f → H ≤ H' → IsOpen (H : Set GalQ) → IsSystem ι H (unit H * f)
  conjugate {H H' f} : IsSystem ι H f → ∀ g, (∀ σ, σ ∈ H' ↔ g⁻¹ * σ * g ∈ H) → IsSystem ι H' (conjugate g f)
  induce {H H' f} : IsSystem ι H f → H ≤ H' → IsSystem ι H' (induce H H' f)
  part {H f} : IsSystem ι H f → ∀ (P : Finset (GalQ → ℂ)) (C : ℕ),
    (∀ᶠ p in usual, ∀ σ, IsFrobenius p σ → ∃ a : ℤ, ∑ u ∈ P, mult H f u * u σ = a ∧ |a| ≤ p ^ C) → IsSystem ι H (∑ u ∈ P, mult H f u • u)
  small {H f} : IsSystem ι H f → ∃ C : ℕ, ∀ᶠ p in usual, ∀ σ, IsFrobenius p σ → ∃ a : ℤ, f σ = a ∧ |a| ≤ p ^ C
  isGood_cyclo {p : ℕ} : p.Prime → p ≠ ℓ → IsGood ℓ (SlidingFunctions.cyclo ι) p
  cyclo_frob {p : ℕ} {σ} : p.Prime → p ≠ ℓ → IsFrobMod p σ → SlidingFunctions.cyclo ι σ = p

class GaussianFoundations.SlidingFunctions.Systems.Links (S : GaloisData k ℓ) : Prop where
  mem_pieces {ι : ℚ_[ℓ] →+* ℂ} {u} : u ∈ pieces k.fixingSubgroup (S.char ι) ↔ ∃ U : Motive S ι, U.char = u
  semisimple_map (ι : ℚ_[ℓ] →+* ℂ) : IsSemisimple fun σ => (S.ρ σ).map ι
  good_iff {p} : S.Good p ↔ inertia p ≤ k.fixingSubgroup ∧ IsGood ℓ S.f p
  eventually_good : ∀ᶠ p : ℕ in atTop, p.Prime → S.Good p
  exists_central {x} : x ∈ translates ⊤ S.f ⊓ classes ℚ_[ℓ] k.fixingSubgroup → ∃ c : GalQ →₀ ℚ_[ℓ], ↑c.support ⊆ (k.fixingSubgroup : Set GalQ) ∧
    convolve c S.f = x ∧ ∀ ι, ∀ u ∈ pieces k.fixingSubgroup (S.char ι), ∃ a : ℂ, convolve (c.mapRange ι (map_zero ι)) u = a • u
  finrank_entries (ι : ℚ_[ℓ] →+* ℂ) : finrank ℚ_[ℓ] (Submodule.span ℚ_[ℓ] (range fun (i : Fin S.r × Fin S.r) σ => S.ρ σ i.1 i.2)) =
    ∑ u ∈ parts k.fixingSubgroup (S.char ι), dim u ^ 2
  exists_tensor (S' : GaloisData k ℓ) : ∃ (T : GaloisData k ℓ) (e : Fin S.r × Fin S'.r ≃ Fin T.r), ∀ σ, T.ρ σ = (S.ρ σ ⊗ₖ S'.ρ σ).reindex e e
  exists_restrict {k' : IntermediateField ℚ Qbar} [NumberField k'] (l : k'.fixingSubgroup ≤ k.fixingSubgroup) :
    ∃ (T : GaloisData k' ℓ) (e : Fin S.r ≃ Fin T.r), ∀ σ, T.ρ σ = (S.ρ (Subgroup.inclusion l σ)).reindex e e
  exists_coefs : 0 < S.r → ∃ M : Coefs ℓ, M.IsModuleOfSystem S ∧ M.t = 0
  exists_coefs_of_basis {s} {b : GalQ → Fin s → ℤ_[ℓ]} : 0 < S.r → S.IsBasis b → ∃ M : Coefs ℓ, M.IsModuleOfSystem S ∧ M.t = 0 ∧ M.s = s ∧ HEq (M.form 0) b
  isBasis {M : Coefs ℓ} : M.IsModuleOfSystem S → S.IsBasis (M.form 0)
  r_pos {M : Coefs ℓ} : M.IsModuleOfSystem S → 0 < S.r
  coefs_good {M : Coefs ℓ} : M.IsModuleOfSystem S → ∀ {p}, M.Good p ↔ S.Good p
  s_eq {M : Coefs ℓ} : M.IsModuleOfSystem S → ∀ ι, M.s = k.fixingSubgroup.index * ∑ u ∈ parts k.fixingSubgroup (S.char ι), dim u ^ 2

class GaussianFoundations.SlidingFunctions.Systems.Calculus : Prop where
  [characters (G : Type) [Group G] : Characters G]
  [products (G : Type) [Group G] : Products G]
  [ideals (k : IntermediateField ℚ Qbar) [NumberField k] : Ideals k]
  [densities : Densities]
  [operations {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ) : Operations ι]
  [links {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : GaloisData k ℓ) : Links S]
  semisimplify {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ r : ℕ} [Fact ℓ.Prime] (ρ : k.fixingSubgroup →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]) :
    (∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → ρ σ = 1) → (∃ β, SmallTraces ρ β) →
      ∃ S : GaloisData k ℓ, S.r = r ∧ ∀ σ, (S.ρ σ).trace = (ρ σ).trace ∧ (S.ρ σ).charpoly = (ρ σ).charpoly ∧ (ρ σ = 1 → S.ρ σ = 1)
  of_finite {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ r : ℕ} [Fact ℓ.Prime] (ρ : k.fixingSubgroup →ₜ* Matrix (Fin r) (Fin r) ℚ_[ℓ]) :
    (range ρ).Finite → (∀ σ, ∃ a : ℤ, (ρ σ).trace = a) → IsSemisimple ρ ∧ (∀ᶠ 𝔭 in cofinite, ∀ σ, InInertiaAt 𝔭 σ → ρ σ = 1) ∧ SmallTraces ρ 0
  countable (ℓ : ℕ) [Fact ℓ.Prime] : {f | ∃ (k : IntermediateField ℚ Qbar) (_ : NumberField k) (S : GaloisData k ℓ), S.f = f}.Countable

instance fgx778_1 : FoundationFieldType (@Calculus.characters) := @Calculus.characters
instance fgx778_2 : FoundationFieldType (@Calculus.products) := @Calculus.products
instance fgx778_3 : FoundationFieldType (@Calculus.ideals) := @Calculus.ideals
instance fgx778_4 : FoundationFieldType (@Calculus.densities) := @Calculus.densities
instance fgx778_5 : FoundationFieldType (@Calculus.operations) := @Calculus.operations
instance fgx778_6 : FoundationFieldType (@Calculus.links) := @Calculus.links

end
end
end
end

-- SlidingFunctions/Systems/Spans.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open Set Submodule Module
variable {G K K' X I : Type} [Group G] [Field K] [Field K'] {H H' : Subgroup G}

section
variable {f x : G → K} {g : G}

theorem translate_mem (f : G → K) (m : g ∈ H) : (fun σ => f (σ * g)) ∈ translates H f := subset_span ⟨g, m, rfl⟩

theorem self_mem_translates : f ∈ translates H f := by simpa using translate_mem f H.one_mem

theorem translates_mono (l : H ≤ H') : translates H f ≤ translates H' f := span_mono (image_mono l)

theorem translates_le {V : Submodule K (G → K)} : translates H f ≤ V ↔ ∀ g ∈ H, (fun σ => f (σ * g)) ∈ V := span_le.trans image_subset_iff

theorem translate_mem_of_mem (h : x ∈ translates H f) (m : g ∈ H) : (fun σ => x (σ * g)) ∈ translates H f :=
  (translates_le (V := (translates H f).comap (LinearMap.funLeft K K (· * g)))).2 (fun a k => by simpa [← mul_assoc] using! translate_mem f (mul_mem m k)) h

theorem translates_le_of_mem (h : x ∈ translates H f) : translates H x ≤ translates H f := translates_le.2 fun _ => translate_mem_of_mem h

theorem eq_zero_of_mem_translates (h : x ∈ translates H f) (o : ∀ σ ∉ H, f σ = 0) (n : g ∉ H) : x g = 0 :=
  (translates_le (V := (LinearMap.proj g).ker)).2 (fun a k => o _ (mt (H.mul_mem_cancel_right k).1 n)) h

theorem mem_kernel_of_mem_translates (h : x ∈ translates H f) (k : ∀ a ∈ H, a⁻¹ * g * a ∈ kernel f) : g ∈ kernel x := fun σ =>
  (translates_le (V := LinearMap.eqLocus (.proj (σ * g)) (.proj σ : (G → K) →ₗ[K] K))).2 (fun a m => by simpa [mul_assoc] using k a m (σ * a)) h

theorem le_kernel_of_mem_translates {N : Subgroup G} [n : N.Normal] (h : x ∈ translates H f) (l : N ≤ kernel f) : N ≤ kernel x :=
  fun _ m => mem_kernel_of_mem_translates h fun a _ => l (n.conj_mem' _ m a)

theorem continuous_of_mem_translates [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace K] [IsTopologicalRing K] (h : x ∈ translates H f)
    (c : Continuous f) : Continuous x :=
  (translates_le (V := continuousSubmodule G K K)).2 (fun a _ => c.comp (continuous_mul_const a)) h

end

variable (ι : K →+* K') {s : Set (X → K)} {x : X → K} {y : X → K'}

def along : (X → K) →ₛₗ[ι] X → K' where
  toFun x σ := ι (x σ)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem along_apply (σ : X) : along ι x σ = ι (x σ) := rfl

theorem span_along (s : Set (X → K)) : span K' (along ι '' span K s) = span K' (along ι '' s) :=
  le_antisymm (span_le.2 (image_span_subset_span _ _)) (span_mono (image_mono subset_span))

theorem comp_mem_span [Algebra K K'] (h : y ∈ span K' (along (algebraMap K K') '' s)) (φ : K' →ₗ[K] K) : φ ∘ y ∈ span K s := by
  induction h using span_induction generalizing φ with
  | mem _ h =>
    obtain ⟨x, m, rfl⟩ := h
    convert smul_mem _ (φ 1) (subset_span (R := K) m)
    ext; simp [Algebra.algebraMap_eq_smul_one, mul_comm]
  | zero => convert zero_mem (span K s); ext; simp
  | add _ _ _ _ h k => convert add_mem (h φ) (k φ); ext; simp
  | smul a _ _ h => exact h (φ ∘ₗ .mulLeft K a)

theorem along_mem_span : along ι x ∈ span K' (along ι '' s) ↔ x ∈ span K s := by
  refine ⟨fun h => ?_, fun h => image_span_subset_span _ _ ⟨x, h, rfl⟩⟩
  let _ := ι.toAlgebra
  obtain ⟨φ, e⟩ := (Algebra.linearMap K K').exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ι.injective)
  convert comp_mem_span h φ
  exact funext fun σ => (LinearMap.congr_fun e _).symm

theorem independent_along {v : I → X → K} : LinearIndependent K' (fun i => along ι (v i)) ↔ LinearIndependent K v := by
  simp only [linearIndependent_iff_notMem_span, ← along_mem_span ι (x := v _), image_image]

theorem rank_along (s : Set (X → K)) : Module.rank K' (span K' (along ι '' s)) = Module.rank K (span K s) := by
  obtain ⟨t, -, e, i⟩ := exists_linearIndependent K s
  have j := (independent_along ι).2 i
  rw [← span_along, ← e, span_along, image_eq_range, rank_span j, rank_span_set i, Cardinal.mk_range_eq _ j.injective]

theorem finrank_along (s : Set (X → K)) : finrank K' (span K' (along ι '' s)) = finrank K (span K s) := congrArg _ (rank_along ι s)

theorem translates_along (f : G → K) : translates H (along ι f) = span K' (along ι '' translates H f) := by
  rw [translates, translates, span_along, image_image]; rfl

theorem finrank_translates_along (f : G → K) : finrank K' (translates H (along ι f)) = finrank K (translates H f) := by
  rw [translates_along, finrank_along, span_eq]

theorem mem_span_along [Algebra K K'] {t : Set (X → K)} (h : y ∈ span K' (along (algebraMap K K') '' s)) (k : ∀ φ : K' →ₗ[K] K, φ ∘ y ∈ t) :
    y ∈ span K' (along (algebraMap K K') '' t) := by
  classical
  let b := Basis.ofVectorSpace K K'
  obtain ⟨n, a, x, e⟩ := mem_span_set'.1 h
  convert sum_mem (t := Finset.univ.biUnion fun i => (b.repr (a i)).support) fun i _ =>
    smul_mem (span K' (along (algebraMap K K') '' t)) (b i) (subset_span ⟨_, k (b.coord i), rfl⟩)
  ext σ
  rw [← b.linearCombination_repr (y σ), Finsupp.linearCombination_apply, Finset.sum_apply]
  refine (Finsupp.sum_of_support_subset _ (fun i m => ?_) _ (by simp)).trans (Finset.sum_congr rfl (by simp [Algebra.smul_def, mul_comm]))
  contrapose m
  choose z _ c using fun i => (x i).2
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finsupp.mem_support_iff, true_and, not_exists, not_not] at m
  simp [← e, ← c, mul_comm (a _), ← Algebra.smul_def, m]

theorem inf_classes_along (f : G → K) : translates H' (along ι f) ⊓ classes K' H = span K' (along ι '' ↑(translates H' f ⊓ classes K H)) := by
  let _ := ι.toAlgebra
  rw [translates_along]
  refine le_antisymm (fun y ⟨h, a, b⟩ => mem_span_along h fun φ => ⟨by simpa using comp_mem_span h φ, fun σ m => by simp [a σ m],
    fun g m σ => congrArg φ (b g m σ)⟩) (span_le.2 ?_)
  rintro _ ⟨x, ⟨h, a, b⟩, rfl⟩
  exact ⟨subset_span ⟨x, h, rfl⟩, fun σ m => by simp [a σ m], fun g m σ => congrArg ι (b g m σ)⟩

theorem isClosed_zeros [TopologicalSpace X] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] (h : y ∈ span K' (along ι '' {x | Continuous x})) :
    IsClosed {σ | y σ = 0} := by
  let _ := ι.toAlgebra
  simp only [← forall_dual_apply_eq_zero_iff K (y _), ofPred_forall]
  exact isClosed_iInter fun φ => isClosed_eq ((span_le (p := continuousSubmodule X K K)).2 le_rfl (comp_mem_span h φ)) continuous_const

open Cardinal in
instance instNonemptyRingHomPadicComplex {ℓ : ℕ} [Fact ℓ.Prime] : Nonempty (ℚ_[ℓ] →+* ℂ) := by
  have a : #ℚ_[ℓ] ≤ 𝔠 := mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))
  have b : #(PadicAlgCl ℓ) = 𝔠 := le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[ℓ] _).trans (max_le a aleph0_le_continuum))
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[ℓ]).trans (mk_le_of_injective (algebraMap ℚ_[ℓ] _).injective))
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := PadicAlgCl ℓ) (L := ℂ) (b ▸ aleph0_lt_continuum) (Cardinal.eq.1 (by simp [b]))
  exact ⟨e.toRingHom.comp (algebraMap ..)⟩

end GaussianFoundations.SlidingFunctions.Systems
end
end

-- SlidingFunctions/RationalRelations/Defs.lean
section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Motives Matrix Systems
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ}

def GaloisData.FrobPow (S : GaloisData k ℓ) (σ : GalQ) : Prop := ∃ (p : ℕ) (F : GalQ) (j : ℕ), S.Good p ∧ IsFrobMod p F ∧ (F ^ j)⁻¹ * σ ∈ inertia p

theorem GaloisData.Good.frobPow {p F} (g : S.Good p) (h : IsFrobMod p F) : S.FrobPow F := ⟨p, F, 1, g, h, by simp⟩

theorem GaloisData.FrobPow.pow {σ} (h : S.FrobPow σ) (n : ℕ) : S.FrobPow (σ ^ n) := by
  obtain ⟨p, F, j, g, f, e⟩ := h
  refine ⟨p, F, j * n, g, f, QuotientGroup.eq.1 ?_⟩
  rw [pow_mul, QuotientGroup.mk_pow, QuotientGroup.eq.2 e, QuotientGroup.mk_pow]

structure Coefs.IntClass (M : Coefs ℓ) (S : GaloisData k ℓ) (x : Fin M.s → ℤ_[ℓ]) : Prop where
  integral : M.IsIntegral x
  int (i) {σ} : S.FrobPow σ → M.form i σ ⬝ᵥ x = M.int x i σ
  small {p F} : S.Good p → IsFrobMod p F → ∃ C : ℝ, ∀ j > 0, M.Small x (F ^ j) (C ^ j)
  vanish (i) {σ} : σ ∉ k.fixingSubgroup → M.form i σ ⬝ᵥ x = 0
  conj (i σ) {g} : g ∈ k.fixingSubgroup → M.form i (g * σ * g⁻¹) ⬝ᵥ x = M.form i σ ⬝ᵥ x

section
variable (S) (ι : ℚ_[ℓ] →+* ℂ)

structure GaloisData.Conjugates (τ : ℂ ≃+* ℂ) (u u' : GalQ → ℂ) : Prop where
  mem : u' ∈ (pieces k.fixingSubgroup (S.char ι))
  eq {σ} : S.FrobPow σ → mult k.fixingSubgroup (S.char ι) u * τ (u σ) = mult k.fixingSubgroup (S.char ι) u' * u' σ

def GaloisData.Spans (M : Coefs ℓ) (𝔠 : M.TypeIndex → (GalQ → ℂ) → ℂ) (u : GalQ → ℂ) : Prop :=
  ∃ (n : ℕ) (x : Fin n → Fin M.s → ℤ_[ℓ]) (a : Fin n → ℂ), (∀ i σ, 𝔠 i u * u σ = ∑ j, a j * ι (M.form i σ ⬝ᵥ x j : ℤ_[ℓ])) ∧
    ∀ j, M.IntClass S (x j) ∧ ∃ b : (GalQ → ℂ) → ℂ, (∀ v, b v ≠ 0 → ∃ τ, S.Conjugates ι τ u v) ∧
      ∀ i σ, ι (M.form i σ ⬝ᵥ x j : ℤ_[ℓ]) = ∑ v ∈ parts k.fixingSubgroup (S.char ι), b v * 𝔠 i v * v σ

structure GaloisData.HasRelations : Prop where
  frobPow {𝔭} {σ : k.fixingSubgroup} : S.GoodAt 𝔭 → IsFrobAt 𝔭 σ → S.FrobPow σ
  spans {M : Coefs ℓ} : M.IsModuleOfSystem S → M.t = 0 → ∀ u ∈ (pieces k.fixingSubgroup (S.char ι)), S.Spans ι M 1 u
  field : ∃ E : Subfield ℂ, NumberField E ∧ ∀ u ∈ (pieces k.fixingSubgroup (S.char ι)), ∀ σ, S.FrobPow σ → u σ ∈ E
  conjugates (τ) : ∀ u ∈ (pieces k.fixingSubgroup (S.char ι)), ∃ u', S.Conjugates ι τ u u'
  eigen {τ u u' σ} (z) : u ∈ (pieces k.fixingSubgroup (S.char ι)) → S.Conjugates ι τ u u' → S.FrobPow σ → σ ∈ k.fixingSubgroup → (τ z ∈ eigen u' σ ↔ z ∈ eigen u σ)
  power {τ u} (j : ℤ) : u ∈ (pieces k.fixingSubgroup (S.char ι)) → S.Conjugates ι τ u (unit k.fixingSubgroup * cyclo ι ^ j) → u = unit k.fixingSubgroup * cyclo ι ^ j
  orbit : ∀ u ∈ (pieces k.fixingSubgroup (S.char ι)), ∃ S' : GaloisData k ℓ, (∀ p, S.Good p → S'.Good p) ∧ u ∈ pieces k.fixingSubgroup (S'.char ι) ∧
    (∀ v, v ∈ pieces k.fixingSubgroup (S'.char ι) ↔ ∃ τ, S.Conjugates ι τ u v) ∧
    ∀ v ∈ pieces k.fixingSubgroup (S'.char ι), ∀ v' ∈ pieces k.fixingSubgroup (S'.char ι), ∃ τ, S'.Conjugates ι τ v v'
  separate {M₀ : Coefs ℓ} : M₀.IsModuleOfSystem S → ∃ M : Coefs ℓ, M.IsModuleOfSystem S ∧ M.Integral ∧ M.s = M₀.s ∧ M.t ≤ 1 ∧ ∃ 𝔠, 𝔠 0 = 1 ∧
    (∀ u ∈ (pieces k.fixingSubgroup (S.char ι)), S.Spans ι M 𝔠 u) ∧ ∃ i, Set.InjOn (𝔠 i) {u | u ∈ (pieces k.fixingSubgroup (S.char ι))}

end

class Relations : Prop where
  out {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : GaloisData k ℓ) (ι) : S.HasRelations ι

theorem GaloisData.relations [Relations] (S : GaloisData k ℓ) (ι) : S.HasRelations ι := Relations.out S ι

class Tate {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {R : Digits L ℓ} (T : Tower D Z)
    (c : Lead R) : Prop where
  out {S : GaloisData ⊥ ℓ} {M : Coefs ℓ} {α : ℂ} (ι) : M.IsModuleOfSystem S → M.t = 0 → T.Slide c M (fun _ ζ => (α * Z.pos ζ).exp.re) →
    T.Slide c M (fun _ ζ => (α * Z.pos ζ).exp.im) → ∃ j : ℤ, α = j ∧ cyclo ι ^ j ∈ pieces ⊤ (S.char ι)

end GaussianFoundations.SlidingFunctions
end

-- SlidingFunctions/Packets/Defs.lean
section
namespace GaussianFoundations.SlidingFunctions
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z)

def Tower.InClass (p : Nat.Primes) (z : Z) : Prop := ∃ g, (g * T.cls p * g⁻¹)⁻¹ * z ∈ T.inertia p

class HasPackets : Prop where
  theorems : T.Theorems
  every {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {ι} {w : Motive S ι → ℤ}
    {π : ∀ U : Motive S ι, T.above k →ₜ* Matrix.unitaryGroup (Fin U.d) ℂ} {p : Nat.Primes} {z} : (∀ U, T.Realises U (w U) (π U)) → S.Good p →
    (∀ U (g : T.above k), g.1 ∈ T.inertia p → π U g = 1) → T.InClass p z →
    ∀ U (n : ℕ) (g : T.above k) (σ : k.fixingSubgroup), g = Z.phase (z ^ n) → σ = T.galois (z ^ n) →
      (π U g).1.charpoly.roots = (U.ρ σ).charpoly.roots.map (· / ((((p : ℝ) ^ n) ^ ((w U : ℝ) / 2) : ℝ) : ℂ))
  connected {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {ι} {w : Motive S ι → ℤ}
    {π : ∀ U : Motive S ι, T.above k →ₜ* Matrix.unitaryGroup (Fin U.d) ℂ} : (∀ U, T.Realises U (w U) (π U)) →
    ∃ N : Subgroup GalQ, IsOpen (N : Set GalQ) ∧ N ≤ k.fixingSubgroup ∧ IsPreconnected ((fun g U => π U g) '' {g | T.galois g.1 ∈ N})

end GaussianFoundations.SlidingFunctions
end

-- SlidingFunctions/Curves/Defs.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Curve
open Filter MeasureTheory Set Places Graphs
open Rules (IsOpenProfile mass comass)
open Integers (placesOver)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (C : Curve D Z)

structure SharpAt (p : Nat.Primes) (v : L.Place) : Prop where
  ord_pos : 0 < D.ord p v
  period {w : ℕ} {ψ} (k : ℤ) : IsOpenProfile ψ → mass ψ < w → val v (C.K w (Z.shift (C.frob (p, v) ^ k) ψ)) = val v (C.K w ψ)
  crossing {w : ℕ} {ψ α} {h : ℝ} (k : ℕ) : IsOpenProfile ψ → IsOpenProfile α → mass ψ < w → 0 < h →
    (∀ z, 0 < α (z * C.frob (p, v) ^ k) → α (z * C.frob (p, v) ^ k) + h / Z.exp z ≤ ψ z) → ReductionLE v (h * Real.log p * D.ord p v) (C.K w ψ) (C.K w α)
  excAt_zero {w : ℕ} {φ α} : IsOpenProfile φ → IsOpenProfile α → mass φ < w → mass α < w →
    excessAtDepth (C.K w φ) (C.K w α) v 0 = exc (val v (C.K w φ)) (val v (C.K w α))
  twist {w w' : ℕ} {χ φ α} : IsOpenProfile χ → IsOpenProfile φ → IsOpenProfile α → mass χ + mass (φ ⊔ α) < w → mass (φ ⊔ α) < w' →
    ∀ a, w * excessAtDepth (C.K w (χ + φ)) (C.K w (χ + α)) v a = w' * excessAtDepth (C.K w' φ) (C.K w' α) v a
  length {w : ℕ} {φ α} {m : ℝ} : IsOpenProfile φ → IsOpenProfile α → Continuous φ → Continuous α → mass (φ ⊔ α) < w →
    (∀ k ≠ (1 : ℤ), ∀ z ∈ tsupport φ, z * C.frob (p, v) ^ k ∉ tsupport α) → 0 ≤ m → (∀ z ∈ tsupport φ, ∀ y, Z.exp z * (φ z + α y) < m) →
      m * Real.log p * D.ord p v * mass α - w * excessUpToDepth (C.K w φ) (C.K w α) v (m * Real.log p * D.ord p v) =
        Real.log p * D.ord p v * ∫ z, Z.exp z * φ z * α (z * C.frob (p, v))

class Sharp : Prop where
  out : ∀ p ∈ C.good, ∀ᵐ v ∂placesOver D p, C.SharpAt p v

theorem sharp [C.Sharp] {p} (good : p ∈ C.good) : ∀ᵐ v ∂placesOver D p, C.SharpAt p v := Sharp.out p good

structure IsFiniteEnergyCutoff (χ : Z → ℝ) : Prop where
  continuous : Continuous χ
  nonneg : 0 ≤ χ
  mul_real (z t) : χ (z * Z.real t) = χ z
  finite : C.energy ((Z.pos ⁻¹' Ioo 0 1).indicator χ) ≠ ∞

end Motives.Curve

namespace SlidingFunctions
open GaussianFoundations.Motives Filter MeasureTheory Set Galois
open Integers (placesOver Cover Acts)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Z' : Flow} (T : Tower D Z)

structure IsShortUnimodal (φ : ℝ → ℝ) : Prop where
  mem (ξ) : φ ξ ∈ Icc 0 1
  lsc : LowerSemicontinuous φ
  once : QuasiconcaveOn ℝ univ φ
  short : ∃ a, Function.support φ ⊆ Ioo a (a + 1 / 2)

structure Tower.Curves {F : Frobenii D} {N : SubField L} {ρ : Acts Z N} (M : Motives.Tower F ρ) : Prop where
  frob : M.frob = T.θ
  galois : M.galois = T.galois
  inertia : M.inertia = T.inertia
  sharp {Z' : Flow} (q : Onto Z Z') (h) : (M.curve q h).Sharp
  exists_auxiliaryFunction {Z' : Flow} (q : Onto Z Z') (h) {A U : Set Z'} : IsClosed A → IsOpen U → A ⊆ U →
    ∃ χ, (M.curve q h).IsFiniteEnergyCutoff χ ∧ χ ≤ 1 ∧ ∀ z, (Z'.phase z ∈ A → χ z = 1) ∧ (Z'.phase z ∉ U → χ z = 0)
  energy_le {Z' : Flow} (q : Onto Z Z') (h) {χ} : (M.curve q h).IsFiniteEnergyCutoff χ →
    ∃ C : ℝ, ∀ (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E] (φ), IsShortUnimodal φ →
      ∑' g : GalQ ⧸ E.fixingSubgroup, M.energy (Trace.part (fun z => ↑(M.galois z)) g fun z => χ (q z) * φ (Z.pos z)) ≤
        .ofReal (C * (genus E + Real.log (∫ ξ, φ ξ)⁻¹) * ∫ ξ, Real.exp ξ * φ ξ)

class HasCurves : Prop where
  out : ∃ (F : Frobenii D) (N : SubField L) (ρ : Acts Z N) (M : Motives.Tower F ρ), T.Curves M

namespace Tower

namespace Curves
variable {T} {F : Frobenii D} {N : SubField L} {ρ : Acts Z N} {M : Motives.Tower F ρ} (h : T.Curves M)

def copy : Motives.Tower F ρ := { M with
  frob := T.θ, galois := T.galois, inertia := T.inertia, measurable_frob := T.measurable_θ, pos_frob := T.pos_θ, surjective := T.surjective
  equidistributed := T.equidistributed, pos_inertia := T.pos_inertia, galois_inertia := T.galois_inertia
  isCode := h.frob ▸ M.isCode, frob_curve := h.frob ▸ M.frob_curve, good_iff := h.inertia ▸ M.good_iff
  galois_frob := h.frob ▸ h.galois ▸ M.galois_frob, energy_strip := h.galois ▸ M.energy_strip }

theorem copy_eq : h.copy = M := by simp only [copy, ← h.frob, ← h.galois, ← h.inertia]

theorem curves_copy : T.Curves h.copy := h.copy_eq.symm ▸ h

end Curves

structure HasLFunctions : Prop where
  lie {Z' : Flow} (q : Onto Z Z') : Z'.Lie → ∃ (N : ℕ) (g : ℕ → Z'.ker), Statement.HasLFunctions N g ∧ ∀ p : Nat.Primes, g p = Z'.phase (q (T.cls p))

variable [h : HasCurves T]

def old : Motives.Tower h.out.choose h.out.choose_spec.choose_spec.choose := h.out.choose_spec.choose_spec.choose_spec.choose_spec.copy

@[simp] theorem underlying_frobenius : T.old.frob = T.θ := rfl
@[simp] theorem underlying_galois : T.old.galois = T.galois := rfl
@[simp] theorem underlying_inertia : T.old.inertia = T.inertia := rfl

theorem curves : T.Curves T.old := Curves.curves_copy _

instance (q : Onto Z Z') (lie) : (T.old.curve q lie).Sharp := T.curves.sharp q lie

end Tower

variable (Θ : Integers.Theta L) (F : Frobenii Θ.primes)

structure Ground : Prop where
  large : Integers.Large L
  readings : HasReadings L
  appendix : Appendix Θ F
  extension : ∃ (Z₀ : Flow) (M₀ : Cover Θ Z₀), ∀ (Z : Flow) (M : Cover Θ Z), M₀.field ≤ M.field → ∃ E : Extension Θ F Z, E.toCover = M
  exists_tower {Z : Flow} (E : Extension Θ F Z) : ∃ T : Tower Θ.primes Z, T.toFrobenius = E.toFrobenius ∧ T.HasLFunctions ∧
    ∃ M : Motives.Tower F E.act, T.Curves M ∧ ∀ (Z' : Flow) (q : Onto Z Z') (h), ∃ N, (M.curve q h).BelongsTo N ∧ Restriction E.toCover N q

namespace Ground
variable {Θ F} (G : Ground Θ F) (E : Extension Θ F Z)

def tower : Tower Θ.primes Z :=
  letI T := (G.exists_tower E).choose
  haveI e : T.toFrobenius = E.toFrobenius := (G.exists_tower E).choose_spec.1
  { T with
    toFrobenius := E.toFrobenius, isPart := e ▸ T.isPart, equidistributed := e ▸ T.equidistributed, galois_inertia := e ▸ T.galois_inertia
    law := e ▸ T.law }

@[simp] theorem tower_toFrobenius : (G.tower E).toFrobenius = E.toFrobenius := rfl

private theorem tower_eq : G.tower E = (G.exists_tower E).choose := by
  have ext (T T' : Tower Θ.primes Z) : T.toFrobenius = T'.toFrobenius → T.inertia = T'.inertia → T.cls = T'.cls → T = T' := by
    cases T; cases T'; simp +contextual
  exact ext _ _ (G.exists_tower E).choose_spec.1.symm rfl rfl

theorem hasLFunctions : (G.tower E).HasLFunctions := G.tower_eq E ▸ (G.exists_tower E).choose_spec.2.1

theorem exists_tower_curves_belongsTo : ∃ M : Motives.Tower F E.act, (G.tower E).Curves M ∧
    ∀ (Z' : Flow) (q : Onto Z Z') (h), ∃ N, (M.curve q h).BelongsTo N ∧ Restriction E.toCover N q := G.tower_eq E ▸ (G.exists_tower E).choose_spec.2.2

def old : Motives.Tower F E.act := (G.exists_tower_curves_belongsTo E).choose_spec.1.copy

@[simp] theorem underlying_frobenius : (G.old E).frob = E.θ := rfl
@[simp] theorem underlying_galois : (G.old E).galois = E.galois := rfl
@[simp] theorem underlying_inertia : (G.old E).inertia = (G.tower E).inertia := rfl

theorem curves : (G.tower E).Curves (G.old E) := Tower.Curves.curves_copy _

theorem belongsTo (q : Onto Z Z') (h) : ∃ N, ((G.old E).curve q h).BelongsTo N ∧ Restriction E.toCover N q := (G.exists_tower_curves_belongsTo E).choose_spec.2 Z' q h

instance : HasCurves (G.tower E) := ⟨_, _, _, _, G.curves E⟩

instance (q : Onto Z Z') (lie) : ((G.old E).curve q lie).Sharp := (G.curves E).sharp q lie

include G in
theorem exists_extension (Z : ℕ → Flow) (N : ∀ i, Cover Θ (Z i)) : ∃ (Z' : Flow) (E : Extension Θ F Z'), ∀ i, (N i).field ≤ E.field := by
  obtain ⟨Z₀, M₀, h⟩ := G.extension
  obtain ⟨Z', M, -, le⟩ := G.appendix.composita (fun n => n.casesOn Z₀ Z) fun n => n.casesOn M₀ N
  obtain ⟨E, rfl⟩ := h Z' M (le 0)
  exact ⟨Z', E, fun i => le (i + 1)⟩

end Ground
end GaussianFoundations.SlidingFunctions
end
end

