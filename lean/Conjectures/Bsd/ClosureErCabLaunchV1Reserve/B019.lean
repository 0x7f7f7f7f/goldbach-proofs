import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology
import Conjectures.Bsd.LfunctionRational.Part65
import Conjectures.Bsd.ShaAvInitP269ErhDedekindZeta.SharedCompound
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

-- OAI.Logic.Equiv.ApplyEq

-- OAI.NumberTheory.EllipticRank.Gems.Shape
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems

structure Grid where
  C : Type
  [finite : Finite C]
  mass : C → ℝ
  mass_nonneg (c) : 0 ≤ mass c
  m : ℕ
  m_big : 1 < m

  Rep : Type
  [repFin : Finite Rep]

instance cabLaunchInst0197x1 : (fun {t : Sort _} (_ : t) => t) (@Grid.finite) := @Grid.finite
instance cabLaunchInst0197x2 : (fun {t : Sort _} (_ : t) => t) (@Grid.repFin) := @Grid.repFin

instance (g : Grid) : NeZero g.m := ⟨ne_of_gt (lt_trans Nat.zero_lt_one g.m_big)⟩

abbrev Grid.R (g : Grid) := ZMod g.m
abbrev Grid.𝕜 (g : Grid) := g.C → ℤ

structure Shape (g : Grid) where
  slot : Type
  [finite : Finite slot]
  cell : slot → g.C
  Sig : Type
  [add : AddCommGroup Sig]
  [mod : Module g.𝕜 Sig]
  coord : Sig ≃+ (slot → g.R)
  coord_smul (r : g.𝕜) (x : Sig) (s : slot) : coord (r • x) s = r (cell s) • coord x s

instance cabLaunchInst0197x3 : (fun {t : Sort _} (_ : t) => t) (@Shape.finite) := @Shape.finite
instance cabLaunchInst0197x4 : (fun {t : Sort _} (_ : t) => t) (@Shape.add) := @Shape.add
instance cabLaunchInst0197x5 : (fun {t : Sort _} (_ : t) => t) (@Shape.mod) := @Shape.mod

variable {g : Grid}

structure Layer {C : Type} (c : C) (A : Type) where
  val : A

theorem Layer.ext {C : Type} {c : C} {A : Type} {x y : Layer c A}
    (h0 : x.val = y.val) : x = y := by
  cases x
  cases y
  simp_all

namespace Layer

variable {C : Type} (c : C) (A : Type)

def equiv : Layer c A ≃ A := ⟨val, mk, fun _ => rfl, fun _ => rfl⟩

instance [Finite A] : Finite (Layer c A) := .of_equiv A (equiv c A).symm

variable [AddCommGroup A]

instance : AddCommGroup (Layer c A) := (equiv c A).addCommGroup
def get : Layer c A ≃+ A := (equiv c A).addEquiv

instance : Module (C → ℤ) (Layer c A) := Module.compHom _ (Pi.evalRingHom _ c)

variable {c A}
theorem smul_def (r : C → ℤ) (x : Layer c A) : r • x = r c • x := rfl

@[simp] theorem get_smul (r : C → ℤ) (x : Layer c A) :
    get c A (r • x) = r c • get c A x := by
  rw [smul_def, map_zsmul]

def lin {B : Type} [AddCommGroup B] (f : A →+ B) (c : C) :
    Layer c A →ₗ[C → ℤ] Layer c B where
  __ := (get c _).symm.toAddMonoidHom.comp (f.comp (get c _).toAddMonoidHom)
  map_smul' := by
    intro r x
    rw [smul_def, RingHom.id_apply, smul_def]
    exact map_zsmul ((get c _).symm.toAddMonoidHom.comp (f.comp (get c _).toAddMonoidHom)) _ _

end Layer

namespace Shape

instance (α : Shape g) : Finite α.Sig := .of_equiv _ α.coord.symm.toEquiv

abbrev Label (α : Shape g) := g.Rep → α.Sig

abbrev Hom (α β : Shape g) := α.Sig →ₗ[g.𝕜] β.Sig
abbrev Iso (α β : Shape g) := α.Sig ≃ₗ[g.𝕜] β.Sig

abbrev of (g : Grid) {S : Type} [Finite S] (cell : S → g.C) : Shape g where
  slot := S
  cell := cell
  Sig := (s : S) → Layer (cell s) g.R
  coord := .piCongrRight fun s => Layer.get (cell s) _
  coord_smul r x s := Layer.get_smul r (x s)

theorem of_coord {S : Type} [Finite S] (cell : S → g.C)
    (x : (of g cell).Sig) (s : S) :
    (of g cell).coord x s = Layer.get (cell s) g.R (x s) := rfl

abbrev empty (g : Grid) := of g (S := Empty) Empty.elim

instance : Inhabited (Shape g) := ⟨empty g⟩

abbrev prod (α β : Shape g) : Shape g where
  slot := α.slot ⊕ β.slot
  cell := Sum.elim α.cell β.cell
  Sig := α.Sig × β.Sig
  coord := (α.coord.prodCongr β.coord).trans
    (LinearEquiv.sumPiEquivProdPi ℤ _ _ (fun _ => g.R)).symm.toAddEquiv
  coord_smul r x s := by
    cases s with
    | inl t => exact α.coord_smul r x.1 t
    | inr t => exact β.coord_smul r x.2 t

theorem prod_coord_inl {α β : Shape g} (x : (α.prod β).Sig) (s : α.slot) :
    (α.prod β).coord x (.inl s) = α.coord x.1 s := rfl
theorem prod_coord_inr {α β : Shape g} (x : (α.prod β).Sig) (s : β.slot) :
    (α.prod β).coord x (.inr s) = β.coord x.2 s := rfl

abbrev pi {ι : Type} [Finite ι] (α : ι → Shape g) : Shape g where
  slot := (i : ι) × (α i).slot
  cell s := (α s.1).cell s.2
  Sig := (i : ι) → (α i).Sig
  coord := (AddEquiv.piCongrRight fun i => (α i).coord).trans
    (LinearEquiv.piCurry ℤ (fun _ _ => g.R)).symm.toAddEquiv
  coord_smul r x s := (α s.1).coord_smul r (x s.1) s.2

theorem pi_coord {ι : Type} [Finite ι] (α : ι → Shape g)
    (x : (pi α).Sig) (s) :
    (pi α).coord x s = (α s.1).coord (x s.1) s.2 := rfl

def vol (α : Shape g) : ℝ := ∑ᶠ s, g.mass (α.cell s)

theorem vol_nonneg (α : Shape g) : 0 ≤ α.vol := finsum_nonneg fun _ => g.mass_nonneg _

@[simp] theorem vol_empty : (empty g).vol = 0 := by
  simp [vol, finsum_eq_sum_of_fintype]

@[simp] theorem vol_prod (α β : Shape g) : (α.prod β).vol = α.vol + β.vol := by
  let := Fintype.ofFinite α.slot
  let := Fintype.ofFinite β.slot
  simp only [vol, finsum_eq_sum_of_fintype]
  exact Fintype.sum_sum_type _

@[simp] theorem vol_pi {ι : Type} [Finite ι] (α : ι → Shape g) :
    (pi α).vol = ∑ᶠ i, (α i).vol := by
  let := Fintype.ofFinite ι
  let := fun i => Fintype.ofFinite (α i).slot
  simp only [vol, finsum_eq_sum_of_fintype]
  exact Fintype.sum_sigma _

variable {α β : Shape g}

theorem vol_eq (e : α.slot ≃ β.slot) (h : ∀ s, β.cell (e s) = α.cell s) :
    α.vol = β.vol := by
  let := Fintype.ofFinite α.slot
  let := Fintype.ofFinite β.slot
  simp only [vol, finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv e _ _ fun s => congrArg g.mass (h s).symm

def iso (e : α.slot ≃ β.slot) (h : ∀ s, β.cell (e s) = α.cell s) : α.Iso β where
  __ := (α.coord.trans (AddEquiv.arrowCongr e (AddEquiv.refl _))).trans β.coord.symm
  map_smul' := by
    intro r x
    apply β.coord.injective
    funext s
    obtain ⟨s, rfl⟩ := e.surjective s
    simp [coord_smul, h]

@[simp] theorem coord_iso (e : α.slot ≃ β.slot) (h : ∀ s, β.cell (e s) = α.cell s)
    (x : α.Sig) (s) :
    β.coord (iso e h x) s = α.coord x (e.symm s) := by
  simp [iso]

structure Code (g : Grid) where
  n : ℕ
  cell : Fin n → g.C

def Code.shape (c : Code g) : Shape g := of g c.cell

def code (α : Shape g) : Code g :=
  ⟨_, fun i => α.cell ((Finite.equivFin _).symm i)⟩

def codeIso (α : Shape g) : α.Iso α.code.shape :=
  (iso (Finite.equivFin _).symm (fun _ => rfl)).symm

@[simp] theorem vol_code (α : Shape g) : α.code.shape.vol = α.vol :=
  vol_eq (Finite.equivFin _).symm (fun _ => rfl)

theorem card_le (f : α.Hom β) (hf : Function.Injective f) (c : g.C) :
    Nat.card {s // α.cell s = c} ≤ Nat.card {s // β.cell s = c} := by
  classical
  let X := {s // α.cell s = c} → g.R
  let Y := {s // β.cell s = c} → g.R
  let input (x : X) : α.Sig := α.coord.symm fun s =>
    if h : α.cell s = c then x ⟨s, h⟩ else 0
  have recov (x : X) (s : {s // α.cell s = c}) :
      α.coord (input x) s.val = x s := by simp [input, s.2]
  let send (x : X) : Y := fun s => β.coord (f (input x)) s
  let r : g.𝕜 := fun c' => if c' = c then 1 else 0
  have cut (x : X) : r • input x = input x := by
    apply α.coord.injective
    funext s
    by_cases h : α.cell s = c <;> simp [coord_smul, input, r, h]
  have key : Function.Injective send := by
    intro x y h
    have H : input x = input y := by
      apply hf
      rw [← cut x, ← cut y, map_smul, map_smul]
      apply β.coord.injective
      funext s
      rw [coord_smul, coord_smul]
      by_cases hs : β.cell s = c
      · exact congrArg (_ • ·) (congrFun h ⟨s,hs⟩)
      · simp [r, hs]
    funext s
    rw [← recov x s, ← recov y s, H]
  apply (Nat.pow_le_pow_iff_right g.m_big).mp
  simpa only [X, Y, Grid.R, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card]
    using Nat.card_le_card_of_injective send key

theorem relabel_of_iso (e : α.Iso β) :
    ∃ i : α.slot ≃ β.slot, ∀ s, β.cell (i s) = α.cell s := by
  let r (c : g.C) : {s // α.cell s = c} ≃ {s // β.cell s = c} :=
    (Finite.equivFin _).trans <| (finCongr (le_antisymm
      (card_le e.toLinearMap e.injective c)
      (card_le e.symm.toLinearMap e.symm.injective c))).trans (Finite.equivFin _).symm
  exact ⟨_, Equiv.ofFiberEquiv_map r⟩

theorem vol_eq_of_iso (e : α.Iso β) : α.vol = β.vol := by
  obtain ⟨i, hi⟩ := relabel_of_iso e
  exact vol_eq i hi

end Shape
end OAI.NumberTheory.EllipticRank.Gems
end
end

-- OAI.NumberTheory.RankCircuits.Flow.Test
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

structure Ports where
  Label : Type 1
  Val : Label → Type
  [group (p) : AddCommGroup (Val p)]

instance (P : Ports) (p : P.Label) : AddCommGroup (P.Val p) := P.group p

inductive Band (P : Ports)
  | exact (A : Type)
  | probe (p : P.Label)

def Band.Val {P} : Band P → Type
  | .exact A => A
  | .probe p => P.Val p

structure Read (P : Ports) (Ω : Type) where
  depth : ℝ
  band : Band P
  fn : Ω → band.Val

def Test (P : Ports) (Ω : Type) := Multiset (Read P Ω)

variable {P : Ports} {Ω X Y : Type}

def Read.exact {A : Type} (d : ℝ) (f : Ω → A) : Read P Ω :=
  ⟨d, .exact A, f⟩

def Read.probe (d : ℝ) (p : P.Label) (f : Ω → P.Val p) : Read P Ω :=
  ⟨d, .probe p, f⟩

def Read.pull (r : Read P Ω) (f : X → Ω) : Read P X :=
  ⟨r.depth, r.band, r.fn ∘ f⟩

def Read.retime (r : Read P Ω) (h : ℝ → ℝ) : Read P Ω :=
  ⟨h r.depth, r.band, r.fn⟩

namespace Test

instance : AddCommMonoid (Test P Ω) := inferInstanceAs (AddCommMonoid (Multiset _))
instance : Membership (Read P Ω) (Test P Ω) := inferInstanceAs (Membership _ (Multiset _))
instance : Singleton (Read P Ω) (Test P Ω) := inferInstanceAs (Singleton _ (Multiset _))

def reads (T : Test P Ω) : Multiset (Read P Ω) := T

def exact {A : Type} (d : ℝ) (f : Ω → A) : Test P Ω := {Read.exact d f}

def probe (d : ℝ) (p : P.Label) (f : Ω → P.Val p) : Test P Ω :=
  {Read.probe d p f}

def pull (T : Test P Ω) (f : X → Ω) : Test P X := T.reads.map (·.pull f)
def retime (T : Test P Ω) (h : ℝ → ℝ) : Test P Ω := T.reads.map (·.retime h)
def shift (T : Test P Ω) (t : ℝ) : Test P Ω := T.retime (· + t)

def Bounded (T : Test P Ω) (d : ℝ) : Prop := ∀ r ∈ T, r.depth ≤ d

def Agree (T : Test P Ω) (d : ℝ) (a b : Ω) : Prop :=
  ∀ ⦃e⦄, d ≤ e → ∀ ⦃A⦄ ⦃f : Ω → A⦄, Read.exact e f ∈ T → f a = f b

def Determines (T : Test P Ω) (d : ℝ) (f : Ω → X) : Prop :=
  ∀ ⦃a b⦄, T.Agree d a b → f a = f b

inductive Can (T : Test P Ω) : Read P Ω → Prop
  | determined {r} : T.Determines r.depth r.fn → Can T r
  | givenProbe {d e p f} : d ≤ e → Read.probe e p f ∈ T → Can T (.probe d p f)
  | subProbe {d p f g} :
      Can T (.probe d p f) → Can T (.probe d p g) → Can T (.probe d p (f - g))

instance : LE (Test P Ω) := ⟨fun S T ↦ ∀ ⦃r⦄, r ∈ S → T.Can r⟩

def Additive [AddCommGroup X] (T : Test P X) : Prop :=
  T.pull (fun p : X × X ↦ p.1 - p.2) ≤ T.pull Prod.fst + T.pull Prod.snd

end Test
end OAI.NumberTheory.RankCircuits.Flow
end
end

-- OAI.NumberTheory.Transcendence.Shared.Compound
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CauchyBinet

open Matrix Polynomial

variable {R m n : Type*} [CommRing R]
variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem coeff_det_one_add_X_smul_card (M : Matrix n n R) :
    (Matrix.det (1 + (X : R[X]) • M.map C)).coeff (Fintype.card n) = M.det := by
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  have hsets : (Finset.univ : Finset n).powersetCard (Fintype.card n) =
      {Finset.univ} := by
    ext s
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_singleton]
    exact Finset.card_eq_iff_eq_univ s
  rw [hsets, Finset.sum_singleton]
  let e : (Finset.univ : Finset n) ≃ n :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Matrix.det_submatrix_equiv_self e M

theorem det_one_add_X_mul_comm (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (1 + (X : R[X]) • (A * B).map C) =
      Matrix.det (1 + (X : R[X]) • (B * A).map C) := by
  simpa only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul] using
    Matrix.det_one_add_mul_comm ((X : R[X]) • A.map C) (B.map C)

theorem det_mul_eq_sum_principal_minors (A : Matrix n m R) (B : Matrix m n R) :
    Matrix.det (A * B) =
      ∑ s ∈ (Finset.univ : Finset m).powersetCard (Fintype.card n),
        Matrix.det ((B * A).submatrix (Subtype.val : s → m) (Subtype.val : s → m)) := by
  rw [← coeff_det_one_add_X_smul_card (A * B), det_one_add_X_mul_comm A B,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors]

end OAI.NumberTheory.Transcendence.CauchyBinet

open Set (powersetCard)

variable {m n p R S : Type*} {k l : ℕ}

namespace OAI.NumberTheory.Transcendence

def enumSubEquiv (I : powersetCard m k) : Fin k ≃ (I.val : Finset m) :=
  Fintype.equivOfCardEq (by simp)

def enumSub (I : powersetCard m k) : Fin k ↪ m :=
  (enumSubEquiv I).toEmbedding.trans (Function.Embedding.subtype _)

@[simp]
theorem coe_enumSubEquiv (I : powersetCard m k) (i : Fin k) :
    (enumSubEquiv I i : m) = enumSub I i :=
  rfl

theorem enumSub_mem (I : powersetCard m k) (i : Fin k) :
    enumSub I i ∈ I :=
  (enumSubEquiv I i).property

@[simp]
theorem range_enumSub (I : powersetCard m k) : Set.range (enumSub I) = I := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact enumSub_mem I i
  · intro hx
    refine ⟨(enumSubEquiv I).symm ⟨x, hx⟩, ?_⟩
    rw [← coe_enumSubEquiv, Equiv.apply_symm_apply]

theorem sum_enumSub {M : Type*} [AddCommMonoid M] (I : powersetCard m k) (f : m → M) :
    ∑ i, f (enumSub I i) = ∑ x ∈ I.val, f x := by
  exact ((enumSubEquiv I).sum_comp (fun x => f x.val)).trans (Finset.sum_coe_sort _ _)

theorem prod_enumSub {M : Type*} [CommMonoid M] (I : powersetCard m k) (f : m → M) :
    ∏ i, f (enumSub I i) = ∏ x ∈ I.val, f x := by
  exact ((enumSubEquiv I).prod_comp (fun x => f x.val)).trans (Finset.prod_coe_sort _ _)

section
variable [DecidableEq m] [Fintype m]
def enumSubCompl (h : l + k = Fintype.card m)
    (I : powersetCard m k) : (Fin k ⊕ Fin l) ≃ m :=
  (Equiv.sumCongr (enumSubEquiv I)
      ((enumSubEquiv (Set.powersetCard.compl h I)).trans
        (Equiv.subtypeEquivRight fun _ => Set.powersetCard.mem_compl))).trans
    (Equiv.sumCompl (fun x => x ∈ I.val))

end
end OAI.NumberTheory.Transcendence

open Matrix
namespace OAI_S2Pin.Matrix

open OAI.NumberTheory.Transcendence

variable [CommRing R]

theorem cauchyBinet [Fintype m] (A : Matrix (Fin k) m R) (B : Matrix m (Fin k) R) :
    (A * B).det = ∑ I : powersetCard m k,
      (A.submatrix id (enumSub I)).det * (B.submatrix (enumSub I) id).det := by
  classical
  rw [CauchyBinet.det_mul_eq_sum_principal_minors, Fintype.card_fin]
  symm
  refine Finset.sum_bij (fun I _ => I.val) (by simp)
    (fun _ _ _ _ => Subtype.ext) ?_ ?_
  · intro s hs
    exact ⟨⟨s, (Finset.mem_powersetCard.mp hs).2⟩, Finset.mem_univ _, rfl⟩
  · intro I _
    rw [mul_comm, ← det_mul,
      ← det_submatrix_equiv_self (enumSubEquiv I) ((B * A).submatrix _ _)]
    rfl

def compound (k : ℕ) (A : Matrix m n R) :
    Matrix (powersetCard m k) (powersetCard n k) R :=
  .of fun I J => (A.submatrix (enumSub I) (enumSub J)).det

theorem compound_apply (A : Matrix m n R)
    (I : powersetCard m k) (J : powersetCard n k) :
    (compound k A) I J = (A.submatrix (enumSub I) (enumSub J)).det :=
  rfl

theorem compound_mul [Fintype n] (k : ℕ) (A : Matrix m n R) (B : Matrix n p R) :
    (compound k (A * B)) = (compound k A) * (compound k B) := by
  ext I J
  exact cauchyBinet (A.submatrix (enumSub I) id) (B.submatrix id (enumSub J))

theorem compound_transpose (k : ℕ) (A : Matrix m n R) :
    (compound k A.transpose) = ((compound k A)).transpose := by
  ext I J
  exact det_transpose _

theorem compound_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (k : ℕ) (A : Matrix m n R) (f : F) :
    (compound k (A.map f)) = ((compound k A)).map f := by
  ext I J
  exact ((f : R →+* S).map_det (A.submatrix _ _)).symm

theorem compound_diagonal [DecidableEq m] (k : ℕ) (d : m → R) :
    (compound k (diagonal d)) =
      diagonal (fun I => ∏ x ∈ I.val, d x) := by
  ext I J
  rw [compound_apply]
  by_cases h : I = J
  · subst J
    rw [diagonal_apply_eq, submatrix_diagonal d _ (enumSub I).injective, det_diagonal]
    exact prod_enumSub I d
  · rw [diagonal_apply_ne _ h]
    obtain ⟨x, hx, hx'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne I J).mp h
    obtain ⟨i, rfl⟩ : x ∈ Set.range (enumSub I) := range_enumSub I ▸ hx
    apply det_eq_zero_of_row_eq_zero i
    intro j
    exact diagonal_apply_ne _ (fun he => hx' (he.symm ▸ enumSub_mem J j))

@[simp]
theorem compound_one [DecidableEq m] (k : ℕ) :
    (compound k (1 : Matrix m m R)) = 1 := by
  simpa using compound_diagonal k (1 : m → R)

section square

variable [DecidableEq m] [Fintype m] {A : Matrix m m R}

theorem compound_isUnit (k : ℕ) (hA : IsUnit A) : IsUnit ((compound k A)) := by
  apply IsUnit.of_mul_eq_one ((compound k A⁻¹))
  rw [← compound_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hA), compound_one]

theorem compound_isUnit_det (k : ℕ) (hA : IsUnit A.det) : IsUnit ((compound k A)).det :=
  (isUnit_iff_isUnit_det _).mp (compound_isUnit k ((isUnit_iff_isUnit_det _).mpr hA))

theorem compound_inv (k : ℕ) (hA : IsUnit A.det) :
    (compound k (A⁻¹)) = ((compound k A))⁻¹ := by
  symm
  apply inv_eq_right_inv
  rw [← compound_mul, mul_nonsing_inv _ hA, compound_one]

end square

theorem jacobi_blocks [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]
    (A B : Matrix (m ⊕ n) (m ⊕ n) R) (h : A * B = 1) :
    A.det * B.toBlocks₁₁.det = A.toBlocks₂₂.det := by
  rw [← fromBlocks_toBlocks A, ← fromBlocks_toBlocks B,
    fromBlocks_multiply, ← fromBlocks_one] at h
  have eq :
      A * fromBlocks B.toBlocks₁₁ 0 B.toBlocks₂₁ (1 : Matrix n n R) =
        fromBlocks (1 : Matrix m m R) A.toBlocks₁₂ 0 A.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks A, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.mul_one, zero_add]
    congr 1
    · exact congrArg toBlocks₁₁ h
    · exact congrArg toBlocks₂₁ h
  apply_fun det at eq
  simpa only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one, one_mul]
    using eq

section Jacobi

variable [DecidableEq m] [Fintype m] (h : l + k = Fintype.card m)

theorem det_submatrix_equivs [DecidableEq n] [Fintype n] (r c : n ≃ m)
    (A : Matrix m m R) :
    (A.submatrix r c).det = (Equiv.Perm.sign (c.symm.trans r) : ℤ) * A.det := by
  rw [← det_permute, ← det_submatrix_equiv_self c (A.submatrix _ id)]
  congr 1
  ext
  simp

theorem compound_inv_apply {A : Matrix m m R} (hA : IsUnit A.det)
    (I J : powersetCard m k) :
    (Equiv.Perm.sign ((OAI.NumberTheory.Transcendence.enumSubCompl h I).symm.trans (OAI.NumberTheory.Transcendence.enumSubCompl h J)) : ℤ) * A.det *
        (compound k (A⁻¹)) I J =
      (compound l A) (Set.powersetCard.compl h J) (Set.powersetCard.compl h I) := by
  rw [← det_submatrix_equivs]
  exact jacobi_blocks _ ((A⁻¹).submatrix (OAI.NumberTheory.Transcendence.enumSubCompl h I) (OAI.NumberTheory.Transcendence.enumSubCompl h J)) (by
    rw [submatrix_mul_equiv, mul_nonsing_inv A hA, submatrix_one _ (OAI.NumberTheory.Transcendence.enumSubCompl h J).injective])

end Jacobi

theorem det_mul_expand_cols [Fintype n] [DecidableEq m] [Fintype m]
    (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ x : m → n, (A.submatrix id x).det * ∏ i, B (x i) i := by
  simp only [det_apply', Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum,
    Finset.sum_mul, submatrix_apply, id_eq, mul_assoc]
  rw [Finset.sum_comm]

section exteriorQuot

def exteriorQuot (m : Type*) (k : ℕ) (R : Type*) [DecidableEq m] [CommRing R] :
    Matrix (powersetCard m k) (Fin k → m) R :=
  .of fun I x => ((1 : Matrix m m R).submatrix (enumSub I) x).det

variable [DecidableEq m]

theorem exteriorQuot_map [CommRing S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) :
    (exteriorQuot m k R).map f = exteriorQuot m k S := by
  ext I x
  have e : (1 : Matrix m m R).map f = 1 :=
    Matrix.map_one _ ((f : R →+* S).map_zero) ((f : R →+* S).map_one)
  simp only [exteriorQuot, map_apply, of_apply]
  rw [← e]
  exact (f : R →+* S).map_det _

variable [Fintype m]

theorem exteriorQuot_right_inv :
    ∃ Q : Matrix (Fin k → m) (powersetCard m k) R, exteriorQuot m k R * Q = 1 := by
  refine ⟨(1 : Matrix (Fin k → m) (Fin k → m) R).submatrix (Equiv.refl _) (fun I => enumSub I), ?_⟩
  rw [Matrix.mul_submatrix_one]
  exact compound_one k

theorem exteriorQuot_surjective : Function.Surjective (exteriorQuot m k R).mulVec := by
  obtain ⟨Q, h⟩ := exteriorQuot_right_inv (m := m) (k := k) (R := R)
  exact fun x => ⟨Q.mulVec x, by rw [mulVec_mulVec, h, one_mulVec]⟩

theorem compound_times_exteriorQuot [Fintype n] [DecidableEq n] (k : ℕ) (A : Matrix m n R) :
    (compound k A) * exteriorQuot n k R =
      exteriorQuot m k R * of (fun x y => ∏ i, A (x i) (y i)) := by
  ext I y
  calc
    _ = ((A * (1 : Matrix n n R)).submatrix (enumSub I) y).det :=
      (cauchyBinet (A.submatrix (enumSub I) id) ((1 : Matrix n n R).submatrix id y)).symm
    _ = (((1 : Matrix m m R) * A).submatrix (enumSub I) y).det := by rw [Matrix.mul_one, Matrix.one_mul]
    _ = _ := det_mul_expand_cols ((1 : Matrix m m R).submatrix (enumSub I) id) (A.submatrix id y)

end exteriorQuot

theorem compound_weight_eq {W : Type*} [AddCommMonoid W]
    {w : m → W} {v : n → W} {A : Matrix m n R}
    (h : ∀ i j, A i j ≠ 0 → w i = v j)
    (I : powersetCard m k) (J : powersetCard n k) (hne : (compound k A) I J ≠ 0) :
    ∑ x ∈ I.val, w x = ∑ y ∈ J.val, v y := by
  rw [compound_apply, det_apply'] at hne
  obtain ⟨σ, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [← sum_enumSub I, ← sum_enumSub J, ← Equiv.sum_comp σ]
  apply Finset.sum_congr rfl
  intro i hi
  apply h
  intro he
  apply hs
  rw [Finset.prod_eq_zero hi he, mul_zero]

end OAI_S2Pin.Matrix
end
end

-- OAI.NumberTheory.EllipticRank.Gems.Catalog
section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

universe u v

structure SlotList (W : Type u) where
  I : Type
  [fintype : Fintype I]
  slot : I → W

instance cabLaunchInst0210x1 : (fun {t : Sort _} (_ : t) => t) (@SlotList.fintype) := @SlotList.fintype
variable {W : Type u} {W' : Type v}

namespace SlotList

def ofFamily {I : Type} [Fintype I] (s : I → W) : SlotList W := { I := I, slot := s }
def map (f : W → W') (l : SlotList W) := ofFamily fun i => f (l.slot i)
def single (w : W) := ofFamily fun _ : Unit => w
def prod (l l' : SlotList W) := ofFamily (Sum.elim l.slot l'.slot)
def pi {ι : Type} [Fintype ι] (l : ι → SlotList W) :=
  ofFamily fun s : Σ i, (l i).I => (l s.1).slot s.2
abbrev Val (l : SlotList W) (α : W → Type) := ∀ i, α (l.slot i)

end SlotList

structure Ctx (α : W → Type) extends SlotList W where
  Ω : Type
  symbols : Ω ≃ ∀ i, α (slot i)

variable {α : W → Type} {β : W' → Type}

def SlotList.ctx (l : SlotList W) (α : W → Type) : Ctx α :=
  ⟨l, l.Val α, .refl _⟩

structure Clock where
  V : Type
  [fintype : Fintype V]
  wt : V → ℝ
  hot : V → Ports

abbrev Clock.dry : Ports where
  Label := PEmpty
  Val := fun _ => Unit

def Clock.ports (K : Clock) : Option K.V → Ports
  | none => Clock.dry
  | some v => K.hot v

instance cabLaunchInst0210x2 : (fun {t : Sort _} (_ : t) => t) (@Clock.fintype) := @Clock.fintype

namespace Ctx

def sym (c : Ctx α) (i : c.I) (x : c.Ω) : α (c.slot i) := c.symbols x i

def reveals (c : Ctx α) {P : Ports} (s : c.I → ℝ) : Test P c.Ω :=
  ∑ i, Test.exact (s i) (c.sym i)

instance (c : Ctx α) [∀ w, Finite (α w)] : Finite c.Ω := .of_equiv _ c.symbols.symm
instance (c : Ctx α) [∀ w, Nonempty (α w)] : Nonempty c.Ω := c.symbols.nonempty_congr.mpr inferInstance

def ofFamily (α : W → Type) {I : Type} [Fintype I] (f : I → W) : Ctx α where
  I := I
  slot := f
  Ω := ∀ i, α (f i)
  symbols := .refl _

def single (α : W → Type) (s : W) : Ctx α where
  I := Unit
  slot := fun _ => s
  Ω := α s
  symbols := {
    toFun x _ := x
    invFun y := y ()
    left_inv _ := rfl
    right_inv _ := rfl
  }

def prod (c c' : Ctx α) : Ctx α where
  I := c.I ⊕ c'.I
  slot := Sum.elim c.slot c'.slot
  Ω := c.Ω × c'.Ω
  symbols := (c.symbols.prodCongr c'.symbols).trans
    (Equiv.sumPiEquivProdPi (fun i => α (Sum.elim c.slot c'.slot i))).symm

def pi {J : Type} [Fintype J] (d : J → Ctx α) : Ctx α where
  I := Σ j, (d j).I
  slot := fun i => (d i.1).slot i.2
  Ω := ∀ j, (d j).Ω
  symbols := (Equiv.piCongrRight fun j => (d j).symbols).trans
    (Equiv.piCurry (fun j i => α ((d j).slot i))).symm

@[simp] theorem single_sym (s : W) (i : Unit) (x) : (single α s).sym i x = x := rfl
@[simp] theorem ofFamily_sym {I : Type} [Fintype I] (f : I → W) (i) (x) :
    (ofFamily α f).sym i x = x i := rfl
@[simp] theorem prod_sym_inl (c c' : Ctx α) (i) (x) :
    (c.prod c').sym (.inl i) x = c.sym i x.1 := rfl
@[simp] theorem prod_sym_inr (c c' : Ctx α) (i) (x) :
    (c.prod c').sym (.inr i) x = c'.sym i x.2 := rfl
@[simp] theorem pi_sym {J : Type} [Fintype J] (d : J → Ctx α) (s) (x) :
    (pi d).sym s x = (d s.1).sym s.2 (x s.1) := rfl

end Ctx

structure Query (α : W → Type) (K : Clock) where
  c : Ctx α
  v : Option K.V
  s : c.I → ℝ
  t : Test (K.ports v) c.Ω

abbrev Db (α : W → Type) (K : Clock) := Query α K → ℝ

namespace Db

variable {K : Clock}

def ent (p : Db α K) (c : Ctx α) {A : Type} (f : c.Ω → A) : ℝ :=
  p ⟨c, none, 0, Test.exact 1 f⟩

def rate (p : Db α K) (s : W) : ℝ := p.ent (.single α s) id

end Db

structure Rename (α : W → Type) (β : W' → Type) where
  slot : W → W'
  alphabet : ∀ s, α s ≃ β (slot s)

def Rename.ctx (r : Rename α β) (c : Ctx α) : Ctx β where
  I := c.I
  slot := fun i => r.slot (c.slot i)
  Ω := c.Ω
  symbols := c.symbols.trans (Equiv.piCongrRight fun i => r.alphabet (c.slot i))

abbrev Rename.query (r : Rename α β) {K : Clock} (q : Query α K) : Query β K :=
  ⟨r.ctx q.c, q.v, q.s, q.t⟩

structure Catalog (g : Grid) where
  Key : Type u
  shape : Key → Shape g
  Aux : Type v
  auxSym : Aux → Type
  [finite (a) : Finite (auxSym a)]
  [nonempty (a) : Nonempty (auxSym a)]

instance cabLaunchInst0210x3 : (fun {t : Sort _} (_ : t) => t) (@Catalog.finite) := @Catalog.finite
instance cabLaunchInst0210x4 : (fun {t : Sort _} (_ : t) => t) (@Catalog.nonempty) := @Catalog.nonempty

variable {g : Grid}

namespace Catalog

inductive Slot (C : Catalog g)
  | key (k : C.Key)
  | aux (a : C.Aux)

def Sym (C : Catalog g) : C.Slot → Type
  | .key k => (C.shape k).Label
  | .aux a => C.auxSym a

instance (C : Catalog g) (s : C.Slot) : Finite (C.Sym s) := by
  cases s <;> unfold Sym <;> infer_instance

instance (C : Catalog g) (s : C.Slot) : Nonempty (C.Sym s) := by
  cases s <;> unfold Sym <;> infer_instance

end Catalog

namespace SlotList

variable (C : Catalog g) (l : SlotList C.Key)

abbrev bundle : Shape g := Shape.pi (fun i => C.shape (l.slot i))

@[simp] theorem vol_bundle :
    (l.bundle C).vol = ∑ i, (C.shape (l.slot i)).vol := by
  rw [bundle, Shape.vol_pi, finsum_eq_sum_of_fintype]

def lot : Ctx C.Sym where
  toSlotList := l.map Catalog.Slot.key
  Ω := (l.bundle C).Label
  symbols := {
    toFun x i r := x r i
    invFun x r i := x i r
    left_inv _ := rfl
    right_inv _ := rfl
  }

@[simp] theorem lot_sym (x : (l.bundle C).Label) (i : l.I) (r) :
    (l.lot C).sym i x r = x r i := rfl

end SlotList
end OAI.NumberTheory.EllipticRank.Gems
end
end

-- OAI.NumberTheory.RankCircuits.Flow.Raw
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open OAI.NumberTheory.RankCircuits.Flow

structure Flow where
  V : Type
  weight : V → ℝ
  ports : Option V → Ports
  Desk : Type 1
  Sym : Desk → Type
  [inh (d) : Nonempty (Sym d)]
  [fin (d) : Finite (Sym d)]
  ht : Desk → ℝ

  cost (v : Option V) (I : Type) [Fintype I] (d : I → Desk) (Ω : Type)
    (symbols : Ω ≃ ∀ i, Sym (d i))
    (starts : I → ℝ) (t : Test (ports v) Ω) : ℝ

namespace Flow

instance cabLaunchInst0026x1 : (fun {t : Sort _} (_ : t) => t) (@inh) := @inh
instance cabLaunchInst0026x2 : (fun {t : Sort _} (_ : t) => t) (@fin) := @fin

structure Ctx (F : Flow) where
  I : Type
  [fintype : Fintype I]
  desk : I → F.Desk
  Ω : Type
  symbols : Ω ≃ ∀ i, F.Sym (desk i)

instance cabLaunchInst0026x3 : (fun {t : Sort _} (_ : t) => t) (@Ctx.fintype) := @Ctx.fintype

variable {F : Flow}

namespace Ctx

variable (c c' : Ctx F)

instance : Nonempty c.Ω := c.symbols.nonempty_congr.mpr inferInstance
instance : Finite c.Ω := Finite.of_equiv _ c.symbols.symm

def sym (i : c.I) (x : c.Ω) : F.Sym (c.desk i) := c.symbols x i

def Q (v) (s : c.I → ℝ) (t : Test (F.ports v) c.Ω) : ℝ :=
  F.cost v c.I c.desk c.Ω c.symbols s t

def ent {A : Type} (f : c.Ω → A) : ℝ :=
  c.Q none 0 (.exact 1 f)

def height : ℝ := ∑ i, F.ht (c.desk i)

def reveals {P : Ports} (s : c.I → ℝ) : Test P c.Ω :=
  ∑ i, Test.exact (s i) (c.sym i)

abbrev ofFamily {I : Type} [Fintype I] (d : I → F.Desk) : Ctx F where
  I := I
  desk := d
  Ω := ∀ i, F.Sym (d i)
  symbols := .refl _

abbrev single (d : F.Desk) : Ctx F where
  I := Unit
  desk := fun _ ↦ d
  Ω := F.Sym d
  symbols := {
    toFun x _ := x
    invFun y := y ()
    left_inv _ := rfl
    right_inv _ := rfl
  }

abbrev prod : Ctx F where
  I := c.I ⊕ c'.I
  desk := Sum.elim c.desk c'.desk
  Ω := c.Ω × c'.Ω
  symbols := (c.symbols.prodCongr c'.symbols).trans
    (Equiv.sumPiEquivProdPi (fun i ↦ F.Sym (Sum.elim c.desk c'.desk i))).symm

abbrev pi {J : Type} [Fintype J] (d : J → Ctx F) : Ctx F where
  I := Σ j, (d j).I
  desk := fun i ↦ (d i.1).desk i.2
  Ω := ∀ j, (d j).Ω
  symbols := (Equiv.piCongrRight fun j ↦ (d j).symbols).trans
    (Equiv.piCurry (fun j i ↦ F.Sym ((d j).desk i))).symm

def Dom {A : Type} (f : c.Ω → A) (c' : Ctx F) (g : c'.Ω → A) : Prop :=
  Set.range f ⊆ Set.range g ∧
  ∀ (z : Ctx F) {B : Type} (h : A → z.Ω → B),
    (c.prod z).ent (fun p ↦ h (f p.1) p.2) ≤
      (c'.prod z).ent (fun p ↦ h (g p.1) p.2)

end Ctx

def e (F : Flow) (d : F.Desk) : ℝ := (Ctx.single d).ent id

structure Packet (F : Flow) (A : Type) where
  desk : F.Desk
  signal : F.Sym desk → A
  inj : Function.Injective signal

structure Request (F : Flow) where
  places : Finset F.V
  depth : F.V → ℝ
  ok : ∀ v ∈ places, 0 ≤ depth v

def Request.rebate (r : Request F) (c : Ctx F) {A : Type} (f : c.Ω → A) : ℝ :=
  ∑ v ∈ r.places, F.weight v *
    (r.depth v * c.ent f - c.Q (some v) 0 (.exact (r.depth v) f))

structure Grade (d : F.Desk) {A : Type} (f : F.Sym d → A) (r : Request F) (ε : ℝ) where
  I : Type
  [fintype : Fintype I]
  [inh : Nonempty I]
  k : Packet F (F.Sym d)
  y : Packet F (I → A)
  k_dom : (Ctx.single k.desk).Dom k.signal (Ctx.single d) id
  k_entropy : F.e k.desk = F.e d - (Ctx.single d).ent f
  k_trivial : (Ctx.single k.desk).ent (f ∘ k.signal) = 0
  y_dom : (Ctx.single y.desk).Dom y.signal
    (.ofFamily (fun _ : I ↦ d)) (fun w i ↦ f (w i))
  y_entropy : F.e y.desk = Fintype.card I * (Ctx.single d).ent f
  budget :
    F.ht k.desk + F.ht y.desk / (Fintype.card I : ℝ) + r.rebate (Ctx.single d) f ≤
    F.ht d + ε

instance cabLaunchInst0026x4 : (fun {t : Sort _} (_ : t) => t) (@Grade.fintype) := @Grade.fintype
instance cabLaunchInst0026x5 : (fun {t : Sort _} (_ : t) => t) (@Grade.inh) := @Grade.inh

class Laws (F : Flow) : Prop where
  weight_nonneg (v) : 0 ≤ F.weight v
  ht_nonneg (d) : 0 ≤ F.ht d

  empty (c : Ctx F) (v s) : c.Q v s 0 = 0

  mono (c : Ctx F) (v s) {t u} :
    t ≤ u + c.reveals s → c.Q v s t ≤ c.Q v s u

  prod (c c' : Ctx F) (v s s') (t : Test (F.ports v) c.Ω) (t' : Test (F.ports v) c'.Ω) :
    (c.prod c').Q v (Sum.elim s s') (t.pull Prod.fst + t'.pull Prod.snd) =
    c.Q v s t + c'.Q v s' t'

  reindex (c c' : Ctx F) (a : c.I ≃ c'.I) (b : c.Ω ≃ c'.Ω)
    (ha : ∀ i, c.desk i = c'.desk (a i))
    (hb : ∀ i x, cast (congrArg F.Sym (ha i)) (c.sym i x) = c'.sym (a i) (b x))
    (v s') (t' : Test (F.ports v) c'.Ω) :
    c.Q v (s' ∘ a) (t'.pull b) = c'.Q v s' t'

  ready (c : Ctx F) (v) {s s'} (h : s ≤ s') (t) :
    c.Q v s (t + c.reveals s') =
    c.Q v s' t + ∑ i, (s' i - s i) * F.e (c.desk i)

  convex (c : Ctx F) (v) (s : ℝ → c.I → ℝ)
    (hs : ∀ i, (∀ x, s x i = s 0 i + x) ∨ (∀ x, s x i = s 0 i))
    (t u : Test (F.ports v) c.Ω) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ c.Q v (s x) (t + u.shift x))

  aligned (c : Ctx F) (v) (d : ℝ) (hd : 0 ≤ d) {A : Type} (f : c.Ω → A) :
    c.Q v 0 (.exact d f) ≤ d * c.ent f

  size (c : Ctx F) {A : Type} (f : c.Ω → A) :
    c.ent f ≤ Real.log (Nat.card (Set.range f))

class Good (F : Flow) : Prop extends Laws F where
  fresh (A : Type) [Nonempty A] [Finite A] :
    ∃ p : Packet F A, Function.Surjective p.signal ∧
      F.ht p.desk = 0 ∧ F.e p.desk = Real.log (Nat.card A)

  pack (c : Ctx F) {A : Type} (f : c.Ω → A) :
    ∃ p : Packet F A, (Ctx.single p.desk).Dom p.signal c f ∧
      F.e p.desk = c.ent f ∧ F.ht p.desk ≤ c.height

  grade (d : F.Desk) {A : Type} (f : F.Sym d → A) (r : Request F) (ε : ℝ) (h : 0 < ε) :
    Nonempty (Grade d f r ε)

end Flow
end OAI.NumberTheory.RankCircuits
end
end

-- OAI.NumberTheory.RankCircuits.Flow.TestLemmas
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

variable {P : Ports} {Ω X Y Z A : Type} {ι : Type*} {d e : ℝ}

namespace Test

variable {r : Read P Ω} {S T U : Test P Ω} {a b : Ω}

@[simp] theorem notMem_zero : r ∉ (0 : Test P Ω) := Multiset.notMem_zero _
@[simp] theorem mem_singleton {s} : r ∈ ({s} : Test P Ω) ↔ r = s := Multiset.mem_singleton

@[simp] theorem mem_exact {f : Ω → A} : r ∈ (exact d f : Test P Ω) ↔ r = .exact d f :=
  mem_singleton
@[simp] theorem mem_probe {p f} : r ∈ probe d p f ↔ r = .probe d p f := mem_singleton

@[simp] theorem mem_add : r ∈ S + T ↔ r ∈ S ∨ r ∈ T := Multiset.mem_add

@[simp] theorem mem_sum {s : Finset ι} {T : ι → Test P Ω} :
    r ∈ (∑ i ∈ s, T i) ↔ ∃ i ∈ s, r ∈ T i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [ha, ih]

@[simp] theorem mem_pull {f : Ω → X} {T : Test P X} :
    r ∈ T.pull f ↔ ∃ s ∈ T, s.pull f = r := Multiset.mem_map

@[simp] theorem mem_retime {h} : r ∈ T.retime h ↔ ∃ s ∈ T, s.retime h = r := Multiset.mem_map

section
variable (r S T d e)

section
variable (g : X → Ω)

@[simp] theorem zero_pull : (0 : Test P Ω).pull g = 0 := rfl
@[simp] theorem singleton_pull :
    ({r} : Test P Ω).pull g = {r.pull g} := rfl

@[simp] theorem exact_pull (f : Ω → A) :
    (exact d f : Test P Ω).pull g = exact d (f ∘ g) := rfl

@[simp] theorem probe_pull (p : P.Label) (f : Ω → P.Val p) :
    (probe d p f).pull g = probe d p (f ∘ g) := rfl

@[simp] theorem add_pull :
    (S + T).pull g = S.pull g + T.pull g :=
  Multiset.map_add _ _ _

@[simp] theorem sum_pull (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).pull g = ∑ i ∈ s, (T i).pull g := by
  let l : Test P Ω →+ Test P X := ⟨⟨(·.pull g), rfl⟩, fun _ _ ↦ add_pull ..⟩
  exact map_sum l T s

end

section
variable (g : ℝ → ℝ)

@[simp] theorem zero_retime : (0 : Test P Ω).retime g = 0 := rfl
@[simp] theorem singleton_retime :
    ({r} : Test P Ω).retime g = {r.retime g} := rfl

@[simp] theorem exact_retime (f : Ω → A) :
    (exact d f : Test P Ω).retime g = exact (g d) f := rfl

@[simp] theorem probe_retime (p : P.Label) (f : Ω → P.Val p) :
    (probe d p f).retime g = probe (g d) p f := rfl

@[simp] theorem add_retime :
    (S + T).retime g = S.retime g + T.retime g :=
  Multiset.map_add _ _ _

@[simp] theorem sum_retime (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).retime g = ∑ i ∈ s, (T i).retime g := by
  let l : Test P Ω →+ Test P Ω := ⟨⟨(·.retime g), rfl⟩, fun _ _ ↦ add_retime ..⟩
  exact map_sum l T s

end

section
variable (g : ℝ)

@[simp] theorem zero_shift : (0 : Test P Ω).shift g = 0 := rfl
@[simp] theorem singleton_shift :
    ({r} : Test P Ω).shift g = {r.retime (· + g)} := rfl

@[simp] theorem exact_shift (f : Ω → A) :
    (exact d f : Test P Ω).shift g = exact (d + g) f := rfl

@[simp] theorem probe_shift (p : P.Label) (f : Ω → P.Val p) :
    (probe d p f).shift g = probe (d + g) p f := rfl

@[simp] theorem add_shift :
    (S + T).shift g = S.shift g + T.shift g :=
  Multiset.map_add _ _ _

@[simp] theorem sum_shift (s : Finset ι) (T : ι → Test P Ω) :
    (∑ i ∈ s, T i).shift g = ∑ i ∈ s, (T i).shift g := by
  let l : Test P Ω →+ Test P Ω := ⟨⟨(·.shift g), rfl⟩, fun _ _ ↦ add_shift ..⟩
  exact map_sum l T s

end

@[simp] theorem pull_id : T.pull id = T := Multiset.map_id _
@[simp] theorem retime_id : T.retime id = T := Multiset.map_id _

@[simp] theorem pull_pull (f : X → Ω) (g : Y → X) :
    (T.pull f).pull g = T.pull (f ∘ g) :=
  Multiset.map_map _ _ _

@[simp] theorem retime_retime (f g) :
    (T.retime f).retime g = T.retime (g ∘ f) :=
  Multiset.map_map _ _ _

@[simp] theorem pull_retime (f : X → Ω) (g) :
    (T.pull f).retime g = (T.retime g).pull f :=
  (Multiset.map_map _ _ _).trans (Multiset.map_map (·.pull f) (·.retime g) T.reads).symm

@[simp] theorem pull_shift (f : X → Ω) :
    (T.pull f).shift d = (T.shift d).pull f :=
  pull_retime ..

@[simp] theorem shift_zero : T.shift 0 = T := by
  simp only [shift, add_zero]; exact T.retime_id

@[simp] theorem shift_shift :
    (T.shift d).shift e = T.shift (d + e) := by
  simp [shift, Function.comp_def, add_assoc]

end

@[simp] theorem bounded_zero : (0 : Test P Ω).Bounded d := by simp [Bounded]

@[simp] theorem bounded_singleton :
    ({r} : Test P Ω).Bounded d ↔ r.depth ≤ d := by simp [Bounded]

@[simp] theorem bounded_exact {f : Ω → A} :
    (exact e f : Test P Ω).Bounded d ↔ e ≤ d := bounded_singleton

@[simp] theorem bounded_probe {p : P.Label} {f : Ω → P.Val p} :
    (probe e p f).Bounded d ↔ e ≤ d := bounded_singleton

theorem Bounded.mono (h : T.Bounded d) (l : d ≤ e) : T.Bounded e :=
  fun r m ↦ (h r m).trans l

@[simp] theorem bounded_add :
    (S + T).Bounded d ↔ S.Bounded d ∧ T.Bounded d := by
  simp [Bounded, or_imp, forall_and]

@[simp] theorem bounded_sum {s : Finset ι} {T : ι → Test P Ω} :
    (∑ i ∈ s, T i).Bounded d ↔ ∀ i ∈ s, (T i).Bounded d := by
  constructor
  · exact fun h i m r n ↦ h r (mem_sum.mpr ⟨i, m, n⟩)
  · intro h r n
    obtain ⟨i, m, n⟩ := mem_sum.mp n
    exact h i m r n

@[simp] theorem bounded_pull {f : X → Ω} :
    (T.pull f).Bounded d ↔ T.Bounded d := by
  constructor
  · exact fun h r m ↦ h (r.pull f) (mem_pull.mpr ⟨r, m, rfl⟩)
  · intro h r m
    obtain ⟨s, ms, rfl⟩ := mem_pull.mp m
    exact h s ms

theorem Bounded.retime (h : T.Bounded d) {g} (hg : Monotone g) :
    (T.retime g).Bounded (g d) := by
  intro r m
  obtain ⟨s, ms, rfl⟩ := mem_retime.mp m
  exact hg (h s ms)

theorem Bounded.shift (h : T.Bounded d) (e) :
    (T.shift e).Bounded (d + e) :=
  h.retime (fun _ _ l ↦ add_le_add_left l _)

theorem induction {motive : Test P Ω → Prop} (T : Test P Ω)
    (zero : motive 0) (step : ∀ r T, motive T → motive ({r} + T)) : motive T := by
  change Multiset (Read P Ω) at T
  induction T using Multiset.induction_on with
  | empty => exact zero
  | @cons r t ih =>
    have e : r ::ₘ t = {r} + t := by simp
    rw [e]
    exact step r t ih

theorem exists_bounded (T : Test P Ω) : ∃ d, T.Bounded d := by
  induction T using induction with
  | zero => exact ⟨0, bounded_zero⟩
  | step r T ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨max r.depth d, bounded_add.mpr
      ⟨bounded_singleton.mpr (le_max_left ..), h.mono (le_max_right ..)⟩⟩

theorem can_exact {f : Ω → A} :
    T.Can (.exact d f) ↔ T.Determines d f := by
  constructor
  · intro h
    cases h with
    | determined h => exact h
  · exact fun h ↦ .determined h

theorem Agree.mono (l : d ≤ e) (h : T.Agree d a b) : T.Agree e a b :=
  fun _ k _ _ m ↦ h (l.trans k) m

theorem Determines.mono {f : Ω → A} (l : d ≤ e) (h : T.Determines e f) :
    T.Determines d f :=
  fun _ _ m ↦ h (m.mono l)

theorem Can.lower (l : d ≤ r.depth) (h : T.Can r) :
    T.Can ⟨d, r.band, r.fn⟩ := by
  induction h with
  | determined h => exact .determined (h.mono l)
  | givenProbe k m => exact .givenProbe (l.trans k) m
  | subProbe _ _ i j => exact .subProbe (i l) (j l)

theorem can_of_mem (m : r ∈ T) : T.Can r := by
  obtain ⟨d, B, f⟩ := r
  cases B with
  | exact A => exact .determined (fun _ _ a ↦ a le_rfl m)
  | probe p => exact .givenProbe le_rfl m

theorem Agree.of_le (l : S ≤ T) (h : T.Agree d a b) : S.Agree d a b :=
  fun _ k _ _ m ↦ (can_exact.mp (l m)) (h.mono k)

theorem Can.of_le (l : S ≤ T) (h : S.Can r) : T.Can r := by
  induction h with
  | determined h => exact .determined fun _ _ a ↦ h (a.of_le l)
  | givenProbe k m => exact (l m).lower k
  | subProbe _ _ i j => exact .subProbe i j

instance : Preorder (Test P Ω) where
  le_refl _ := fun _ ↦ can_of_mem
  le_trans _ _ _ h k := fun _ m ↦ (h m).of_le k

@[simp] theorem singleton_le : ({r} : Test P Ω) ≤ T ↔ T.Can r :=
  ⟨fun h ↦ h (by simp), fun h _ m ↦ mem_singleton.mp m ▸ h⟩

@[simp] theorem exact_le {f : Ω → A} : exact d f ≤ T ↔ T.Determines d f :=
  singleton_le.trans can_exact

@[simp] theorem probe_le {p : P.Label} {f : Ω → P.Val p} :
    probe d p f ≤ T ↔ T.Can (.probe d p f) :=
  singleton_le

theorem Agree.eq {f : Ω → A} (h : T.Agree d a b) (l : exact d f ≤ T) :
    f a = f b :=
  exact_le.mp l h

theorem exact_mono {f : Ω → A} (h : d ≤ e) :
    (exact d f : Test P Ω) ≤ exact e f :=
  exact_le.mpr (fun _ _ a ↦ a h (by simp))

@[simp] theorem nonneg : 0 ≤ T := fun _ m ↦ (notMem_zero m).elim

@[simp] theorem fst_le : S ≤ S + T :=
  fun _ m ↦ can_of_mem (mem_add.mpr (.inl m))
@[simp] theorem snd_le : T ≤ S + T :=
  fun _ m ↦ can_of_mem (mem_add.mpr (.inr m))

@[simp] theorem add_le : S + T ≤ U ↔ S ≤ U ∧ T ≤ U :=
  ⟨fun h ↦ ⟨fst_le.trans h, snd_le.trans h⟩,
   fun h _ m ↦ (mem_add.mp m).elim (fun a ↦ h.1 a) (fun a ↦ h.2 a)⟩

instance : AddLeftMono (Test P Ω) :=
  ⟨fun _ _ _ h ↦ add_le.mpr ⟨fst_le, h.trans snd_le⟩⟩

theorem le_sum {s : Finset ι} {T : ι → Test P Ω} {i} (m : i ∈ s) :
    T i ≤ ∑ i ∈ s, T i :=
  fun _ h ↦ can_of_mem (mem_sum.mpr ⟨i, m, h⟩)

theorem le_total [Fintype ι] (T : ι → Test P Ω) (i : ι) :
    T i ≤ ∑ i, T i := le_sum (Finset.mem_univ i)

@[simp] theorem sum_le {s : Finset ι} {T : ι → Test P Ω} :
    (∑ i ∈ s, T i) ≤ U ↔ ∀ i ∈ s, T i ≤ U := by
  constructor
  · exact fun h _ m ↦ (le_sum m).trans h
  · intro h r m
    obtain ⟨i, a, b⟩ := mem_sum.mp m
    exact h i a b

theorem Agree.pull {f : X → Ω} {x y} (h : (T.pull f).Agree d x y) :
    T.Agree d (f x) (f y) :=
  fun _ l _ g m ↦ h l (f := g ∘ f) (mem_pull.mpr ⟨_, m, rfl⟩)

theorem Can.pull (f : X → Ω) (h : T.Can r) :
    (T.pull f).Can (r.pull f) := by
  induction h with
  | determined h => exact .determined (fun _ _ a ↦ h a.pull)
  | givenProbe k m => exact .givenProbe k (mem_pull.mpr ⟨_, m, rfl⟩)
  | @subProbe d p g g' _ _ i j =>
    exact Can.subProbe (f := g ∘ f) (g := g' ∘ f) i j

theorem pull_mono (h : S ≤ T) (f : X → Ω) : S.pull f ≤ T.pull f := by
  intro r m
  obtain ⟨s, n, rfl⟩ := mem_pull.mp m
  exact (h n).pull f

theorem pull_le {f : X → Ω} {U : Test P X}
    (h : ∀ r ∈ T, U.Determines r.depth (r.fn ∘ f)) :
    T.pull f ≤ U := by
  intro r m
  obtain ⟨s, n, rfl⟩ := mem_pull.mp m
  exact .determined (h s n)

theorem Bounded.pull_le (b : T.Bounded d) {f : X → Ω} {U : Test P X}
    (h : U.Determines d f) : T.pull f ≤ U :=
  Test.pull_le (fun r m _ _ a ↦ congrArg r.fn (h (a.mono (b r m))))

@[simp] theorem pull_const (x : Ω) (U : Test P X) :
    T.pull (fun _ ↦ x) ≤ U :=
  pull_le (fun _ _ _ _ _ ↦ rfl)

theorem Agree.retime {g} (hg : Monotone g) (h : (T.retime g).Agree (g d) a b) :
    T.Agree d a b :=
  fun _ l _ _ m ↦ h (hg l) (mem_retime.mpr ⟨_, m, rfl⟩)

theorem Can.retime {g} (hg : Monotone g) (h : T.Can r) :
    (T.retime g).Can (r.retime g) := by
  induction h with
  | determined h => exact .determined (fun _ _ a ↦ h (a.retime hg))
  | givenProbe k m => exact .givenProbe (hg k) (mem_retime.mpr ⟨_, m, rfl⟩)
  | subProbe _ _ i j => exact .subProbe i j

theorem retime_mono {g} (hg : Monotone g) (h : S ≤ T) : S.retime g ≤ T.retime g := by
  intro r m
  obtain ⟨s, n, rfl⟩ := mem_retime.mp m
  exact (h n).retime hg

theorem retime_le_retime (T : Test P Ω) {f g} (l : f ≤ g) :
    T.retime f ≤ T.retime g := by
  intro r m
  obtain ⟨s, n, rfl⟩ := mem_retime.mp m
  have h : s.retime g ∈ T.retime g := mem_retime.mpr ⟨_, n, rfl⟩
  exact (can_of_mem h).lower (r := s.retime g) (l s.depth)

theorem shift_mono (h : S ≤ T) (d) : S.shift d ≤ T.shift d :=
  retime_mono (fun _ _ k ↦ add_le_add_left k d) h

theorem le_shift (T : Test P Ω) (l : 0 ≤ d) : T ≤ T.shift d :=
  (T.retime_id.ge).trans (retime_le_retime T (fun _ ↦ le_add_of_nonneg_right l))

variable [AddCommGroup Ω]

theorem Additive.retime (h : T.Additive) {g} (hg : Monotone g) :
    (T.retime g).Additive := by
  unfold Test.Additive
  simpa only [pull_retime, add_retime] using retime_mono hg h

theorem Additive.shift (h : T.Additive) (d) : (T.shift d).Additive :=
  h.retime (fun _ _ l ↦ add_le_add_left l d)

@[simp] theorem additive_zero : (0 : Test P Ω).Additive := by simp [Additive]

theorem Additive.sub (h : T.Additive) {f g : X → Ω} {U : Test P X}
    (hf : T.pull f ≤ U) (hg : T.pull g ≤ U) :
    T.pull (f - g) ≤ U := by
  have l := pull_mono h (fun x ↦ (f x, g x))
  rw [pull_pull, add_pull, pull_pull, pull_pull] at l
  exact l.trans (add_le.mpr ⟨hf, hg⟩)

theorem Additive.neg (h : T.Additive) {f : X → Ω} {U : Test P X}
    (hf : T.pull f ≤ U) : T.pull (-f) ≤ U := by
  rw [← zero_sub f]
  exact h.sub (pull_const 0 _) hf

theorem Additive.plus (h : T.Additive) {f g : X → Ω} {U : Test P X}
    (hf : T.pull f ≤ U) (hg : T.pull g ≤ U) :
    T.pull (f + g) ≤ U := by
  rw [← sub_neg_eq_add]
  exact h.sub hf (h.neg hg)

theorem Additive.pull [AddCommGroup X] (h : T.Additive) (f : X →+ Ω) :
    (T.pull f).Additive := by
  have e : f ∘ (fun x : X × X ↦ x.1 - x.2) = (f ∘ Prod.fst) - (f ∘ Prod.snd) :=
    funext fun x ↦ map_sub f _ _
  rw [Test.Additive, pull_pull, pull_pull, pull_pull, e]
  exact h.sub fst_le snd_le

theorem Additive.add (h : S.Additive) (k : T.Additive) : (S + T).Additive := by
  rw [Test.Additive, add_pull, add_pull, add_pull, add_add_add_comm]
  exact add_le_add h k

theorem additive_sum {s : Finset ι} {T : ι → Test P Ω} (h : ∀ i ∈ s, (T i).Additive) :
    (∑ i ∈ s, T i).Additive :=
  Finset.sum_induction _ Additive (fun _ _ ↦ Additive.add) additive_zero h

@[simp] theorem additive_exact_id :
    (exact d id : Test P Ω).Additive := by
  rw [Additive, exact_pull, exact_pull, exact_pull, exact_le]
  intro a b h
  have u : a.1 = b.1 := h.eq (f := id ∘ Prod.fst) fst_le
  have v : a.2 = b.2 := h.eq (f := id ∘ Prod.snd) snd_le
  exact congrArg₂ (· - ·) u v

theorem additive_exact [AddCommGroup A] (d) (f : Ω →+ A) :
    (exact d f : Test P Ω).Additive :=
  (additive_exact_id (P := P) (d := d)).pull f

@[simp] theorem additive_probe_id {p : P.Label} : (probe d p id).Additive := by
  rw [Additive, probe_pull, probe_pull, probe_pull, probe_le]
  exact Can.subProbe (f := id ∘ Prod.fst) (g := id ∘ Prod.snd)
    (probe_le.mp fst_le) (probe_le.mp snd_le)

theorem additive_probe (d) (p : P.Label) (f : Ω →+ P.Val p) :
    (probe d p f).Additive :=
  (additive_probe_id (d := d) (p := p)).pull f

end Test
end OAI.NumberTheory.RankCircuits.Flow
end
end

-- OAI.NumberTheory.EllipticRank.Arrow.Lyric
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Arrow
open Gems

variable {g : Grid}

abbrev Duo (S : Shape g) := S.prod S

abbrev aln (S : Shape g) (M : Type) (_ : M) := (Duo S).Label

abbrev Report (S : Shape g) := (Duo (Duo S)).prod (Duo S)

structure Lyric (S : Shape g) where
  ua : (Duo S).Hom S := 0
  ub : (Duo S).Hom S := 0
  uc : (Duo S).Hom S := 0
  ac : S.Hom S := 0
  x : (Duo S).Hom (Duo S) := 0
  a : S.Hom (Duo S) := 0
  b : S.Hom (Duo S) := 0
  c : S.Hom (Duo S) := 0
  d : S.Hom (Duo S) := 0

namespace Lyric

inductive Col | x | y | a | b | c | d
deriving DecidableEq

instance : Fintype Col :=
  ⟨{.x, .y, .a, .b, .c, .d}, by intro column; cases column <;> simp⟩

abbrev Col.tuple {A : Type*} (x y a b c d : A) : Col → A
  | .x => x
  | .y => y
  | .a => a
  | .b => b
  | .c => c
  | .d => d

abbrev Read (S : Shape g) := Shape.pi fun _ : Col => Duo S

abbrev fst {S : Shape g} : (Duo S).Hom S := .fst _ _ _
abbrev snd {S : Shape g} : (Duo S).Hom S := .snd _ _ _
abbrev inl {S : Shape g} : S.Hom (Duo S) := .inl _ _ _
abbrev inr {S : Shape g} : S.Hom (Duo S) := .inr _ _ _

variable {S : Shape g} {M : Type}

def matrix (L : Lyric S) : (Read S).Hom (Report S) :=
  let p : Col → (Read S).Hom (Duo S) := LinearMap.proj
  let sa := fst.comp (p .a) - L.ua.comp (p .x)
  let sb := fst.comp (p .b) - L.ub.comp (p .x)
  let y g := snd.comp (p g)
  let sc := fst.comp (p .c) - (L.uc.comp (p .x) + L.ac.comp (y .a))
  let sd := fst.comp (p .d) - y .b
  ((sa.prod sb).prod (sc.prod sd)).prod <| p .y +
    (L.x.comp (p .x) + L.a.comp (y .a) + L.b.comp (y .b)
    + L.c.comp (y .c) + L.d.comp (y .d))

theorem matrix_def (L : Lyric S) (v : Col → (Duo S).Sig) :
    L.matrix v =
    (( ((v .a).1 - L.ua (v .x), (v .b).1 - L.ub (v .x)),
       ((v .c).1 - (L.uc (v .x) + L.ac (v .a).2), (v .d).1 - (v .b).2) ),
      v .y + (L.x (v .x) + L.a (v .a).2 + L.b (v .b).2 + L.c (v .c).2 + L.d (v .d).2)) := rfl

abbrev ctx (S : Shape g) (m : Col → M) : Ctx (aln S M) where
  I := Col
  slot := m
  Ω := (Read S).Label
  symbols := {
    toFun v i r := v r i
    invFun v r i := v i r
    left_inv _ := rfl
    right_inv _ := rfl
  }

variable {K : Clock}

def ent (L : Lyric S) (p : Db (aln S M) K) (m : Col → M) : ℝ :=
  p.ent (ctx S m) (L.matrix.compLeft g.Rep)

def Echo (L : Lyric S) (p : Db (aln S M) K) (err : ℝ)
    (X Y A B C D : M) : Prop :=
  L.ent p (Col.tuple X Y A B C D) ≤ 4*S.vol + p.rate Y + err

def mask (S : Shape g) : Lyric S :=
  { ua := fst, ub := snd, a := inl, b := inr }

def direct (s : (Duo S).Hom (Duo S)) : Lyric S := { x := s }

def add (S : Shape g) : Lyric S :=
  { ua := fst, ub := fst, uc := fst, a := inr, b := inr, c := -inr }

def slide (s t : S.Hom S) : Lyric S :=
  { ua := fst, ub := t.comp fst, a := inr.comp s, b := -inr }

def square (S : Shape g) : Lyric S :=
  { ua := fst, ub := fst, ac := LinearMap.id, c := inr, d := -inr }

end Lyric
open Lyric

variable {S : Shape g} {M : Type} {K : Clock}

def face (p : Db (aln S M) K) (m : M) {T : Shape g}
    (s : (Duo S).Hom T) : ℝ :=
  p.ent (.single _ m) (s.compLeft g.Rep)

def IsGraph (p : Db (aln S M) K) (err : ℝ) (A : M) : Prop :=
  p.rate A ≤ S.vol + err ∧ S.vol ≤ face p A fst + err

def Active (p : Db (aln S M) K) (err : ℝ) (A : M) : Prop :=
  S.vol ≤ face p A snd + err

def Keeps (p : Db (aln S M) K) (err : ℝ) (X Y A B : M) : Prop :=
  (mask S).Echo p err X Y A B A A

def Adds (p : Db (aln S M) K) (err : ℝ) (A B C : M) : Prop :=
  (Lyric.add S).Echo p err A A A B C A

def Slides (p : Db (aln S M) K) (err : ℝ) (s t : S.Hom S) (A B : M) : Prop :=
  (slide s t).Echo p err A A A B A A

def Squares (p : Db (aln S M) K) (err : ℝ) (A B C D : M) : Prop :=
  (square S).Echo p err A A A B C D

end OAI.NumberTheory.EllipticRank.Arrow
end
end

-- OAI.NumberTheory.EllipticRank.Gems.Token
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems.Catalog

variable {g : Grid} {C : Catalog.{0,0} g}

inductive Tag (C : Catalog.{0,0} g)
  | seed (x : C.Key)
  | code (k : Shape.Code g)

def Tag.shape : C.Tag → Shape g
  | .seed x => C.shape x
  | .code k => k.shape

structure Tip (C : Catalog.{0,0} g) where
  n : ℕ
  src : Fin n → C.Tag
  k : Shape.Code g
  i : Shape.Code g
  e : (Shape.pi (fun j => (src j).shape)).Iso (k.shape.prod i.shape)

def Tip.out (t : C.Tip) : Bool → C.Tag
  | false => .code t.k
  | true => .code t.i

inductive Tree (C : Catalog.{0,0} g) : C.Tag → Type
  | leaf (x : C.Key) : Tree C (.seed x)
  | node (t : C.Tip) (arg : ∀ j, Tree C (t.src j)) (b : Bool) : Tree C (t.out b)

structure Tok (C : Catalog.{0,0} g) where
  tag : C.Tag
  tree : Tree C tag

abbrev Tok.shape (x : C.Tok) := x.tag.shape

abbrev tokens (C : Catalog.{0,0} g) : Catalog.{0,0} g where
  Key := C.Tok
  shape := Tok.shape
  Aux := C.Aux
  auxSym := C.auxSym

abbrev Tok.seed (x : C.Key) : C.Tok := ⟨.seed x, .leaf x⟩

@[simp] theorem Tok.shape_seed (x : C.Key) : (seed x).shape = C.shape x := rfl

def offer (C : Catalog.{0,0} g) : Rename C.Sym C.tokens.Sym where
  slot
    | .key x => .key (.seed x)
    | .aux a => .aux a
  alphabet s := by cases s <;> exact .refl _

structure Fork (C : Catalog.{0,0} g) where
  n : ℕ
  arg : Fin n → C.Tok
  K : Shape.Code g
  I : Shape.Code g
  e : ((SlotList.ofFamily arg).bundle C.tokens).Iso (K.shape.prod I.shape)

namespace Fork

abbrev src (f : C.Fork) : SlotList C.Tok := .ofFamily f.arg

abbrev shape (f : C.Fork) := f.src.bundle C.tokens

abbrev ctx (f : C.Fork) := f.src.lot C.tokens

abbrev tip (f : C.Fork) : C.Tip :=
  ⟨f.n, fun j => (f.arg j).tag, f.K, f.I, f.e⟩

def child (f : C.Fork) (b : Bool) : C.Tok :=
  ⟨_, .node f.tip (fun j => (f.arg j).tree) b⟩

abbrev k (f : C.Fork) := f.child false
abbrev i (f : C.Fork) := f.child true

@[simp] theorem shape_k (f : C.Fork) : f.k.shape = f.K.shape := rfl
@[simp] theorem shape_i (f : C.Fork) : f.i.shape = f.I.shape := rfl

theorem vol (f : C.Fork) : f.shape.vol = f.k.shape.vol + f.i.shape.vol := by
  rw [Shape.vol_eq_of_iso f.e, Shape.vol_prod]; rfl

theorem vol_child_le (f : C.Fork) (b) : (f.child b).shape.vol ≤ f.shape.vol := by
  rw [vol]
  cases b with
  | false => exact le_add_of_nonneg_right (Shape.vol_nonneg _)
  | true => exact le_add_of_nonneg_left (Shape.vol_nonneg _)

def proj (f : C.Fork) : f.shape.Hom f.i.shape :=
  (LinearMap.snd _ _ _).comp f.e.toLinearMap

def inc (f : C.Fork) : f.k.shape.Hom f.shape :=
  f.e.symm.toLinearMap.comp (LinearMap.inl _ _ _)

end Fork

namespace Tok

def view : C.Tok → C.Key ⊕ (C.Fork × Bool)
  | ⟨_, .leaf x⟩ => .inl x
  | ⟨_, .node t arg b⟩ =>
    .inr (⟨t.n, fun j => ⟨_, arg j⟩, t.k, t.i, t.e⟩, b)

@[simp] theorem view_seed (x : C.Key) : (seed x).view = Sum.inl x := rfl
@[simp] theorem view_child (f : C.Fork) (b) : (f.child b).view = Sum.inr (f, b) := rfl

def unroll : C.Tok ≃ C.Key ⊕ (C.Fork × Bool) where
  toFun := view
  invFun := Sum.elim seed (fun p => p.1.child p.2)
  left_inv
    | ⟨_, .leaf _⟩ | ⟨_, .node ..⟩ => rfl
  right_inv
    | .inl _ | .inr _ => rfl

theorem induction {motive : C.Tok → Prop}
    (seed : ∀ x : C.Key, motive (.seed x))
    (child : ∀ (f : C.Fork) (b : Bool), (∀ j, motive (f.arg j)) → motive (f.child b))
    (x : C.Tok) : motive x := by
  obtain ⟨_, t⟩ := x
  induction t with
  | leaf x => exact seed x
  | node t arg b ih =>
    exact child ⟨t.n, fun j => ⟨_, arg j⟩, t.k, t.i, t.e⟩ b ih
end Tok

namespace Tok

def fold {β : Sort*} (x₀ : C.Key → β)
    (child : (f : C.Fork) → Bool → (Fin f.n → β) → β) (x : C.Tok) : β :=
  Tree.rec (motive := fun _ _ => β) x₀
    (fun t arg => child ⟨t.n, fun j => ⟨_, arg j⟩, t.k, t.i, t.e⟩) x.tree

def depth : C.Tok → ℕ := fold (fun _ => 0) (fun _ _ d => Finset.univ.sup d + 1)

def Fits (m : ℕ) : C.Tok → Prop :=
  fold (fun x => (C.shape x).vol ≤ m)
    (fun f _ r => f.n ≤ m ∧ f.shape.vol ≤ m ∧ ∀ j, r j)

@[simp] theorem depth_seed (x : C.Key) : (seed x).depth = 0 := rfl
@[simp] theorem fits_seed (m : ℕ) (x : C.Key) :
    (seed x).Fits m ↔ (C.shape x).vol ≤ m := .rfl

end Tok

namespace Fork

def depth (f : C.Fork) := Finset.univ.sup (fun j => (f.arg j).depth) + 1

def Fits (m : ℕ) (f : C.Fork) : Prop :=
  f.n ≤ m ∧ f.shape.vol ≤ m ∧ ∀ j, (f.arg j).Fits m

@[simp] theorem depth_child (f : C.Fork) (b) : (f.child b).depth = f.depth := rfl

@[simp] theorem fits_child (m) (f : C.Fork) (b) : (f.child b).Fits m ↔ f.Fits m := .rfl

theorem arg_lt (f : C.Fork) (j) : (f.arg j).depth < f.depth :=
  Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (f.arg j).depth) (Finset.mem_univ j))

end Fork

theorem Tok.Fits.vol {m} {x : C.Tok} (h : x.Fits m) : x.shape.vol ≤ m := by
  induction x using Tok.induction with
  | seed => exact h
  | child f b =>
    rw [Fork.fits_child] at h
    exact (f.vol_child_le b).trans h.2.1

end OAI.NumberTheory.EllipticRank.Gems.Catalog
end
end

-- OAI.NumberTheory.EllipticRank.Inv.Block
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

def SlotList.size (l : SlotList W) : ℕ := Fintype.card l.I

def SlotList.nil (W : Type*) := ofFamily (Empty.elim : Empty → W)

variable (α) in

structure Block (P : Ports) where
  c : Ctx α
  s : c.I → ℝ
  t : Test P c.Ω

variable {K : Clock} {P : Ports}

def Db.cost (p : Db α K) (v) (A : Block α (K.ports v)) : ℝ := p ⟨A.c, v, A.s, A.t⟩

namespace Block

def slots (A : Block α P) : SlotList W := A.c.toSlotList

def map (r : Rename α β) (A : Block α P) : Block β P :=
  ⟨r.ctx A.c, A.s, A.t⟩

def prod (A B : Block α P) : Block α P where
  c := A.c.prod B.c
  s := Sum.elim A.s B.s
  t := A.t.pull Prod.fst + B.t.pull Prod.snd

def pi [Fintype ι] (A : ι → Block α P) : Block α P where
  c := Ctx.pi fun i => (A i).c
  s j := (A j.1).s j.2
  t := ∑ i, (A i).t.pull (· i)

def noop (c : Ctx α) : Block α P := ⟨c, 0, 0⟩

def nil : Block α P := noop ((SlotList.nil W).ctx α)

end Block

end OAI.NumberTheory.EllipticRank.Gems
end
end

-- OAI.NumberTheory.EllipticRank.LEX.Stitch
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Test
variable {P Q : Ports} {Ω X : Type}

inductive Stitch (A : Test P Ω) (B : Test Q Ω) : Test P Ω → Prop
  | give {band : Band P} {f : Ω → band.Val} (d e) :
      A.Can ⟨d, band, f⟩ → Test.exact e f ≤ B → Stitch A B {⟨d+e, band, f⟩}
  | zero : Stitch A B 0
  | add {T U} : Stitch A B T → Stitch A B U → Stitch A B (T + U)
  | down {T U} : Stitch A B T → U ≤ T → Stitch A B U
namespace Stitch

variable {A : Test P Ω} {B : Test Q Ω} {T : Test P Ω}

theorem up {A' B'} (h : Stitch A B T) (a : A ≤ A') (b : B ≤ B') :
    Stitch A' B' T := by
  induction h with
  | give d e l r => exact .give d e (l.of_le a) (r.trans b)
  | zero => exact .zero
  | add _ _ i j => exact i.add j
  | down _ l i => exact i.down l

theorem pull (h : Stitch A B T) (f : X → Ω) :
    Stitch (A.pull f) (B.pull f) (T.pull f) := by
  induction h with
  | @give k g d e l r => exact give (band := k) (f := g ∘ f) d e (l.pull f) (pull_mono r f)
  | zero => exact .zero
  | add _ _ i j => rw [add_pull]; exact i.add j
  | down _ l i => exact i.down (pull_mono l _)

theorem shift (h : Stitch A B T) (d e) :
    Stitch (A.shift d) (B.shift e) (T.shift (d + e)) := by
  induction h with
  | @give k g a b l r =>
    change Stitch _ _ {⟨a+b+(d+e), k, g⟩}
    rw [add_add_add_comm]
    exact give (a+d) (b+e) (l.retime (g := (·+d)) fun _ _ h ↦ add_le_add_left h _) (shift_mono r e)
  | zero => exact .zero
  | add _ _ i j => rw [add_shift]; exact i.add j
  | down _ l i => exact i.down (shift_mono l _)

theorem tap {f : Ω → X} (d e : ℝ) {s}
    (l : exact d f ≤ A) (r : exact e f ≤ B) (le : s ≤ d + e) :
    Stitch A B (exact s f) :=
  (give (band := .exact X) d e (singleton_le.mp l) r).down (exact_mono le)

theorem sum {ι : Type*} {F : ι → Test P Ω} {s : Finset ι}
    (h : ∀ i ∈ s, Stitch A B (F i)) : Stitch A B (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ ↦ Stitch.add) zero h

theorem of_mem (h : ∀ r ∈ T, Stitch A B {r}) : Stitch A B T := by
  induction T using Test.induction with
  | zero => exact .zero
  | step r T ih => exact (h r (by simp)).add (ih fun _ m ↦ h _ (mem_add.mpr (.inr m)))

theorem left (l : T ≤ A) (r : ∀ t ∈ T, exact 0 t.fn ≤ B) : Stitch A B T := by
  refine of_mem fun t m ↦ ?_
  simpa only [add_zero] using give (band := t.band) t.depth 0 (l m) (r t m)

theorem carry (T : Test P X) (f : Ω → X) (d e : ℝ)
    (l : (T.pull f).shift d ≤ A) (r : exact e f ≤ B) :
    Stitch A B ((T.pull f).shift (d + e)) := by
  refine of_mem ?_
  intro _ m₀
  obtain ⟨_, m₁, rfl⟩ := mem_retime.mp m₀
  obtain ⟨t, m, rfl⟩ := mem_pull.mp m₁
  change Stitch _ _ {⟨t.depth+(d+e), t.band, t.fn ∘ f⟩}
  rw [← add_assoc]
  exact give _ _ (l (mem_retime.mpr ⟨_, mem_pull.mpr ⟨_, m, rfl⟩, rfl⟩))
    (exact_le.mpr fun _ _ h ↦ congrArg t.fn (h.eq r))

theorem keep (T : Test P X) (f : Ω → X) (l : T.pull f ≤ A) (r : exact 0 f ≤ B) :
    Stitch A B (T.pull f) := by
  simpa using carry T f 0 0 ((shift_zero _).le.trans l) r

end Stitch
end OAI.NumberTheory.RankCircuits.Flow.Test
end
end

-- OAI.NumberTheory.RankCircuits.Flow.Deck
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

structure Var (F : Flow) (A : Type) where
  ctx : F.Ctx
  start : ctx.I → ℝ
  signal : ctx.Ω → A

variable {F : Flow} {A B C D : Type}

inductive Var.Rel : Var F A → Var F A → Prop
  | reindex {c c' : F.Ctx} {s s' f f'}
      (a : c.I ≃ c'.I) (b : c.Ω ≃ c'.Ω)
      (ha : ∀ i, c.desk i = c'.desk (a i))
      (hb : ∀ i x, cast (congrArg F.Sym (ha i)) (c.sym i x) = c'.sym (a i) (b x))
      (hs : ∀ i, s i = s' (a i))
      (hf : ∀ x, f x = f' (b x)) : Rel ⟨c, s, f⟩ ⟨c', s', f'⟩
  | drop (c c' : F.Ctx) (s s') (f : c.Ω → A) :
      Rel ⟨c.prod c', Sum.elim s s', f ∘ Prod.fst⟩ ⟨c, s, f⟩

def Deck (F : Flow) (A : Type) := Quot (@Var.Rel F A)

namespace Deck

def mk (c : F.Ctx) (s : c.I → ℝ) (f : c.Ω → A) : Deck F A := Quot.mk _ ⟨c, s, f⟩

theorem induction {motive : Deck F A → Prop}
    (x : Deck F A) (mk : ∀ c s f, motive (mk c s f)) : motive x :=
  Quot.ind (fun _ ↦ mk ..) x

theorem exists_mk (x : Deck F A) : ∃ c s f, mk c s f = x := by
  induction x using induction
  exact ⟨_, _, _, rfl⟩

variable (c c' c'' : F.Ctx)

theorem reindex {s s'} {f : c.Ω → A} {f'}
    (a : c.I ≃ c'.I) (b : c.Ω ≃ c'.Ω)
    (ha : ∀ i, c.desk i = c'.desk (a i))
    (hb : ∀ i x, cast (congrArg F.Sym (ha i)) (c.sym i x) = c'.sym (a i) (b x))
    (hs : ∀ i, s i = s' (a i))
    (hf : ∀ x, f x = f' (b x)) :
    mk c s f = mk c' s' f' :=
  Quot.sound (.reindex a b ha hb hs hf)

theorem swap (s s') (f : (c.prod c').Ω → A) :
    mk (c.prod c') (Sum.elim s s') f =
    mk (c'.prod c) (Sum.elim s' s) (fun p ↦ f (p.2, p.1)) :=
  reindex _ _ (Equiv.sumComm ..) (Equiv.prodComm ..)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) _ <;> rfl)
    (by rintro (_ | _) <;> rfl) (fun _ ↦ rfl)

theorem assoc (s s' s'') (f : (c.prod (c'.prod c'')).Ω → A) :
    mk ((c.prod c').prod c'') (Sum.elim (Sum.elim s s') s'')
        (fun p ↦ f (p.1.1, p.1.2, p.2)) =
    mk (c.prod (c'.prod c'')) (Sum.elim s (Sum.elim s' s'')) f :=
  reindex _ _ (Equiv.sumAssoc ..) (Equiv.prodAssoc ..)
    (by rintro ((_ | _)|_) <;> rfl) (by rintro ((_ | _)|_) _ <;> rfl)
    (by rintro ((_ | _)|_) <;> rfl) (fun _ ↦ rfl)

theorem fst (s s') (f : c.Ω → A) :
    mk (c.prod c') (Sum.elim s s') (fun p ↦ f p.1) =
    mk c s f :=
  Quot.sound (.drop ..)

theorem snd (s s') (f : c'.Ω → A) :
    mk (c.prod c') (Sum.elim s s') (fun p ↦ f p.2) =
    mk c' s' f := by
  rw [swap]
  exact fst c' c s' s f

def push (x : Deck F A) (g : A → B) : Deck F B :=
  Quot.lift (fun v ↦ mk v.ctx v.start (g ∘ v.signal)) (by
    intro v w h
    cases h with
    | reindex a b ha hb hs hf =>
      exact reindex _ _ a b ha hb hs (fun x ↦ congrArg g (hf x))
    | drop d d' s s' f => exact fst d d' s s' (g ∘ f)) x

def retime (x : Deck F A) (h : ℝ → ℝ) : Deck F A :=
  Quot.lift (fun v ↦ mk v.ctx (h ∘ v.start) v.signal) (by
    intro v w e
    cases e with
    | reindex a b ha hb hs hf =>
      exact reindex _ _ a b ha hb (fun i ↦ congrArg h (hs i)) hf
    | drop d d' s s' f =>
      dsimp
      rw [show h ∘ Sum.elim s s' = Sum.elim (h ∘ s) (h ∘ s') by
        funext i; cases i <;> rfl]
      exact fst ..) x

def merge (g : A → B → C) (v : Var F A) (w : Var F B) :=
  mk (v.ctx.prod w.ctx) (Sum.elim v.start w.start)
    (fun p ↦ g (v.signal p.1) (w.signal p.2))

theorem merge_swap (g : A → B → C) (v : Var F A) (w : Var F B) :
    merge g v w = merge (fun y x ↦ g x y) w v := by
  rw [merge, swap]; rfl

theorem merge_congr (g : A → B → C) (v : Var F A) (w w' : Var F B)
    (h : w.Rel w') : merge g v w = merge g v w' := by
  unfold merge
  cases h with
  | reindex a b ha hb hs hf =>
    refine reindex _ _ ((Equiv.refl _).sumCongr a) ((Equiv.refl _).prodCongr b)
      (by rintro (_|i); exact rfl; exact ha i) ?_ ?_ ?_
    · rintro (_|i) p
      · rfl
      · exact hb i p.2
    · rintro (_|i)
      · rfl
      · exact hs i
    · exact fun p ↦ congrArg (g (v.signal p.1)) (hf p.2)
  | drop d d' s s' f =>
    dsimp
    rw [← assoc]
    exact fst (v.ctx.prod d) d' (Sum.elim v.start s) s'
      (fun p ↦ g (v.signal p.1) (f p.2))

def prod : Deck F A → Deck F B → Deck F (A × B) :=
  Quot.lift₂ (merge Prod.mk) (merge_congr _)
    (fun _ _ _ h ↦ (merge_swap ..).trans
      ((merge_congr _ _ _ _ h).trans (merge_swap ..).symm))

end Deck

abbrev Ctx.nil (F : Flow) : F.Ctx := Ctx.ofFamily (fun i : Empty ↦ nomatch i)

namespace Deck

def point (a : A) : Deck F A := mk (.nil F) 0 (fun _ ↦ a)

variable (c c' : F.Ctx) (s : c.I → ℝ) (s' : c'.I → ℝ)
variable (x : Deck F A) (y : Deck F B) (z : Deck F C)

theorem mk_const (a : A) : mk c s (fun _ ↦ a) = point a :=
  (fst c (.nil F) s 0 (fun _ ↦ a)).symm.trans (snd c (.nil F) s 0 (fun _ ↦ a))

theorem push_mk (f : c.Ω → A) (g : A → B) :
    (mk c s f).push g = mk c s (g ∘ f) := rfl

theorem retime_mk (f : c.Ω → A) (h) :
    (mk c s f).retime h = mk c (h ∘ s) f := rfl

theorem prod_mk (f : c.Ω → A) (g : c'.Ω → B) :
    (mk c s f).prod (mk c' s' g) =
      mk (c.prod c') (Sum.elim s s') (fun p ↦ (f p.1, g p.2)) := rfl

@[simp] theorem push_point (a : A) (g : A → B) :
    (point a : Deck F A).push g = point (g a) := rfl

@[simp] theorem push_id : x.push id = x := by induction x using induction; rfl
@[simp] theorem push_const (b : B) : x.push (fun _ ↦ b) = point b := by
  induction x using induction; exact mk_const ..

@[simp] theorem push_push (f : A → B) (g : B → C) :
    (x.push f).push g = x.push (g ∘ f) := by induction x using induction; rfl

@[simp] theorem prod_push (f : A → C) (g : B → D) :
    (x.push f).prod (y.push g) = (x.prod y).push (Prod.map f g) := by
  induction x using induction; induction y using induction; rfl

@[simp] theorem point_prod (a : A) :
    (point a).prod y = y.push (fun b ↦ (a, b)) := by
  induction y using induction with
  | mk d s f => exact snd (.nil F) d 0 s (fun p ↦ (a, f p))

@[simp] theorem prod_point (b : B) :
    x.prod (point b) = x.push (fun a ↦ (a, b)) := by
  induction x using induction with
  | mk d s f => exact fst d (.nil F) s 0 (fun p ↦ (f p, b))

@[simp] theorem push_fst : (x.prod y).push Prod.fst = x := by
  induction x using induction; induction y using induction
  exact fst ..

@[simp] theorem push_snd : (x.prod y).push Prod.snd = y := by
  induction x using induction; induction y using induction
  exact snd ..

theorem prod_comm : x.prod y = (y.prod x).push Prod.swap := by
  induction x using induction; induction y using induction
  rw [prod_mk, swap]
  rfl

theorem prod_assoc : (x.prod y).prod z =
    (x.prod (y.prod z)).push (fun p ↦ ((p.1, p.2.1), p.2.2)) := by
  induction x using induction; induction y using induction; induction z using induction
  rw [prod_mk, prod_mk, prod_mk, prod_mk, push_mk, ← assoc]

  rfl

@[simp] theorem retime_point (a : A) (h) :
    (point a : Deck F A).retime h = point a :=
  mk_const _ _ _

@[simp] theorem retime_id : x.retime id = x := by induction x using induction; rfl

@[simp] theorem retime_retime (g h) :
    (x.retime g).retime h = x.retime (h ∘ g) := by induction x using induction; rfl

@[simp] theorem retime_push (f : A → B) (h) :
    (x.push f).retime h = (x.retime h).push f := by induction x using induction; rfl

@[simp] theorem retime_prod (h) :
    (x.prod y).retime h = (x.retime h).prod (y.retime h) := by
  induction x using induction; induction y using induction
  rw [prod_mk, retime_mk, retime_mk, retime_mk, prod_mk]
  congr 1
  funext i; cases i <;> rfl

def support (x : Deck F A) : Set A :=
  Quot.lift (fun v ↦ Set.range v.signal) (by
    intro v w e
    cases e with
    | reindex a b ha hb hs hf =>
      dsimp
      rw [funext hf]
      exact b.surjective.range_comp _
    | drop d d' s s' f =>
      exact Prod.fst_surjective.range_comp f) x

@[simp] theorem support_mk (f : c.Ω → A) :
    (mk c s f).support = Set.range f := rfl

theorem support_finite : x.support.Finite := by
  induction x using induction
  exact Set.finite_range _

theorem support_nonempty : x.support.Nonempty := by
  induction x using induction
  exact Set.range_nonempty _

@[simp] theorem support_point (a : A) :
    (point a : Deck F A).support = {a} :=
  by rw [point, support_mk, Set.range_const]

@[simp] theorem support_push (f : A → B) :
    (x.push f).support = f '' x.support := by
  induction x using induction; simp [push_mk, Set.range_comp]

@[simp] theorem support_prod :
    (x.prod y).support = x.support ×ˢ y.support := by
  induction x using induction; induction y using induction
  rw [prod_mk, support_mk, support_mk, support_mk]
  ext ⟨a, b⟩
  exact ⟨by rintro ⟨⟨i, j⟩, h⟩; exact ⟨⟨i, congrArg Prod.fst h⟩, ⟨j, congrArg Prod.snd h⟩⟩,
    by rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩; exact ⟨(i, j), rfl⟩⟩

@[simp] theorem support_retime (h) : (x.retime h).support = x.support := by
  induction x using induction; rfl

theorem push_congr {f g : A → B} (h : x.support.EqOn f g) :
    x.push f = x.push g := by
  induction x using induction
  rw [push_mk, push_mk]
  exact congrArg _ (funext (fun i ↦ h (Set.mem_range_self i)))

variable [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

instance : Zero (Deck F A) := ⟨point 0⟩
instance : Add (Deck F A) := ⟨fun x y ↦ (x.prod y).push (fun p ↦ p.1 + p.2)⟩

theorem zero_def : (0 : Deck F A) = point 0 := rfl
theorem add_def (x y : Deck F A) :
    x + y = (x.prod y).push (fun p ↦ p.1 + p.2) := rfl

theorem add_mk (f : c.Ω → A) (g : c'.Ω → A) :
    mk c s f + mk c' s' g =
    mk (c.prod c') (Sum.elim s s') (fun p ↦ f p.1 + g p.2) := rfl

instance : AddCommMonoid (Deck F A) := {
  zero_add x := by
    rw [zero_def, add_def, point_prod, push_push]
    simp only [Function.comp_def, zero_add]
    exact x.push_id
, add_zero x := by
    rw [zero_def, add_def, prod_point, push_push]
    simp only [Function.comp_def, add_zero]
    exact x.push_id
, add_comm x y := by
    rw [add_def, add_def, x.prod_comm y, push_push]
    exact push_congr _ (fun _ _ ↦ add_comm ..)
, add_assoc x y z := by
    induction x using induction; induction y using induction; induction z using induction
    rw [add_mk, add_mk, add_mk, add_mk, ← assoc]
    simp only [add_assoc]
  nsmul := nsmulRec }

def map (x : Deck F A) (f : A →+ B) : Deck F B := x.push f

@[simp] theorem map_point (a : A) (f : A →+ B) :
    (point a : Deck F A).map f = point (f a) := rfl

theorem map_mk (f : c.Ω → A) (g : A →+ B) :
    (mk c s f).map g = mk c s (g ∘ f) := rfl

@[simp] theorem map_id : x.map (.id A) = x := x.push_id
@[simp] theorem map_bot : x.map (0 : A →+ B) = 0 := x.push_const 0

@[simp] theorem map_map (f : A →+ B) (g : B →+ C) :
    (x.map f).map g = x.map (g.comp f) := x.push_push f g

@[simp] theorem zero_map (f : A →+ B) : (0 : Deck F A).map f = 0 := by
  rw [zero_def, zero_def, map_point, map_zero]

@[simp] theorem add_map (x y : Deck F A) (f : A →+ B) :
    (x + y).map f = x.map f + y.map f := by
  unfold map
  rw [add_def, add_def, prod_push, push_push, push_push]
  exact push_congr _ (fun _ _ ↦ map_add ..)

def mapHom (F : Flow) (f : A →+ B) : Deck F A →+ Deck F B where
  toFun x := x.map f
  map_zero' := zero_map f
  map_add' x y := add_map x y f

@[simp] theorem nsmul_map (n : ℕ) (f : A →+ B) :
    (n • x).map f = n • x.map f :=
  map_nsmul (mapHom F f) n x

variable {ι : Type*}

@[simp] theorem sum_map (s : Finset ι) (x : ι → Deck F A) (f : A →+ B) :
    (∑ i ∈ s, x i).map f = ∑ i ∈ s, (x i).map f :=
  map_sum (mapHom F f) x s

theorem map_congr {f g : A →+ B} (h : x.support.EqOn f g) :
    x.map f = x.map g := x.push_congr h

@[simp] theorem map_fst : (x.prod y).map (.fst ..) = x := x.push_fst y
@[simp] theorem map_snd : (x.prod y).map (.snd ..) = y := x.push_snd y

@[simp] theorem map_prodMap [AddCommGroup D] (f : A →+ C) (g : B →+ D) :
    (x.prod y).map (f.prodMap g) = (x.map f).prod (y.map g) :=
  (x.prod_push y f g).symm

theorem prod_eq : x.prod y = x.map (.inl ..) + y.map (.inr ..) := by
  rw [add_def, ← map_prodMap, map, push_push]
  nth_rw 1 [← (x.prod y).push_id]
  apply push_congr
  intro p _
  simp

@[simp] theorem zero_prod : (0 : Deck F A).prod y = y.map (.inr ..) := by
  rw [prod_eq, zero_map, zero_add]

@[simp] theorem prod_zero : x.prod (0 : Deck F B) = x.map (.inl ..) := by
  rw [prod_eq, zero_map, add_zero]

theorem add_prod (x' : Deck F A) (y' : Deck F B) :
    (x + x').prod (y + y') = x.prod y + x'.prod y' := by
  simp only [prod_eq, add_map]
  rw [add_add_add_comm]

theorem nsmul_prod (n : ℕ) :
    n • (x.prod y) = (n • x).prod (n • y) := by
  rw [prod_eq, prod_eq, nsmul_map, nsmul_map, smul_add]

theorem sum_prod (s : Finset ι) (x : ι → Deck F A) (y : ι → Deck F B) :
    (∑ i ∈ s, x i).prod (∑ i ∈ s, y i) = ∑ i ∈ s, (x i).prod (y i) := by
  simp only [prod_eq, sum_map, Finset.sum_add_distrib]

@[simp] theorem retime_zero (h) : (0 : Deck F A).retime h = 0 := retime_point ..

@[simp] theorem retime_add (x y : Deck F A) (h) :
    (x + y).retime h = x.retime h + y.retime h := by simp [add_def]

@[simp] theorem retime_map (f : A →+ B) (h) :
    (x.map f).retime h = (x.retime h).map f := x.retime_push f h

@[simp] theorem retime_sum (s : Finset ι) (x : ι → Deck F A) (h) :
    (∑ i ∈ s, x i).retime h = ∑ i ∈ s, (x i).retime h :=
  map_sum (show Deck F A →+ Deck F A from
    ⟨⟨(·.retime h), retime_zero h⟩, fun _ _ ↦ retime_add ..⟩) x s

def flip : Deck F A := x.map (-AddMonoidHom.id _)

@[simp] theorem flip_flip : x.flip.flip = x := by
  rw [flip, flip, map_map]
  exact (x.map_congr (g := .id A) (fun a _ ↦ neg_neg a)).trans x.map_id

@[simp] theorem flip_zero : (0 : Deck F A).flip = 0 := zero_map _
@[simp] theorem flip_add (x y : Deck F A) : (x + y).flip = x.flip + y.flip :=
  (add_map x y (-AddMonoidHom.id A))

theorem map_opposite (f : A →+ B) : x.map (-f) = (x.map f).flip := by
  rw [flip, map_map]
  rfl

@[simp] theorem map_flip (f : A →+ B) : x.flip.map f = (x.map f).flip := by
  rw [← map_opposite, flip, map_map]
  exact x.map_congr (fun a _ ↦ map_neg f a)

@[simp] theorem flip_prod : (x.prod y).flip = x.flip.prod y.flip :=
  x.map_prodMap y (-AddMonoidHom.id A) (-AddMonoidHom.id B)

@[simp] theorem support_zero : (0 : Deck F A).support = {0} := support_point _

@[simp] theorem support_map (f : A →+ B) : (x.map f).support = f '' x.support :=
  x.support_push f

open scoped Pointwise in
@[simp] theorem support_add (x y : Deck F A) :
    (x + y).support = x.support + y.support := by
  rw [add_def, support_push, support_prod, Set.image_prod]
  rfl

end Deck
end OAI.NumberTheory.RankCircuits.Flow
end
end

-- OAI.NumberTheory.RankCircuits.Flow.Motion
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow

private theorem ray {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {x y d : ℝ} (c : ℝ)
    (h : ∀ t, 1 ≤ t → f (x + t * (y - x)) ≤ c + t * d) :
    f y ≤ f x + d := by
  by_contra! k
  obtain ⟨t, ht⟩ := exists_gt (max 1 ((c - f x) / (f y - (f x + d))))
  obtain ⟨ht, hk⟩ := max_lt_iff.mp ht
  rw [div_lt_iff₀ (sub_pos.mpr k)] at hk
  have tp : 0 < t := zero_lt_one.trans ht
  have a : 0 ≤ (t - 1) / t := div_nonneg (sub_nonneg.mpr ht.le) tp.le
  have b : 0 ≤ 1 / t := by positivity
  have e := hf.2 (Set.mem_univ x) (Set.mem_univ (x + t * (y - x))) a b (by field_simp; ring)
  simp only [smul_eq_mul] at e
  rw [show (t - 1) / t * x + 1 / t * (x + t * (y - x)) = y by field_simp; ring] at e
  field_simp at e
  linarith [h t ht.le]

private theorem ray_const {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (c : ℝ)
    (h : ∀ z, f z ≤ c) (x y) : f x = f y := by
  have step (a b) : f b ≤ f a + 0 := ray hf c (fun _ _ ↦ by simpa using h _)
  exact le_antisymm (by simpa using step y x) (by simpa using step x y)

private theorem ray_flat {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {c : ℝ} (d : ℝ)
    (h : ∀ t, d ≤ t → f t = c) : c ≤ f 0 := by
  let y := max d 0
  have : f y ≤ f 0 + 0 := by
    refine ray hf c (fun t ht ↦ ?_)
    rw [zero_add, sub_zero, h, mul_zero, add_zero]
    exact (le_max_left d 0).trans (le_mul_of_one_le_left (le_max_right ..) ht)
  rwa [add_zero, h y (le_max_left ..)] at this

namespace Ctx

variable {F : Flow} {P : Ports} {A B : Type} {d : ℝ}
variable (c c' : Ctx F)

theorem exact_sym_le (s) (i) :
    Test.exact (s i) (c.sym i) ≤ (c.reveals s : Test P _) :=
  Test.le_total (fun j ↦ Test.exact (s j) (c.sym j)) i

theorem exact_id_le_of_sym {t : Test P c.Ω}
    (h : ∀ i, Test.exact d (c.sym i) ≤ t) :
    Test.exact d id ≤ t :=
  Test.exact_le.mpr fun _ _ a ↦ c.symbols.injective (funext fun i ↦ a.eq (h i))

theorem exact_id_le_reveals {s} (h : ∀ i, d ≤ s i) :
    Test.exact d id ≤ (c.reveals s : Test P _) :=
  c.exact_id_le_of_sym fun i ↦ (Test.exact_mono (h i)).trans (c.exact_sym_le s i)

theorem le_reveals {s} (h : ∀ i, d ≤ s i) {t : Test P c.Ω} (b : t.Bounded d) :
    t ≤ c.reveals s := by
  simpa using b.pull_le (Test.exact_le.mp (c.exact_id_le_reveals h))

theorem reveals_mono {s s' : c.I → ℝ} (h : s ≤ s') :
    c.reveals s ≤ (c.reveals s' : Test P _) :=
  Test.sum_le.mpr fun i _ ↦ (Test.exact_mono (h i)).trans (c.exact_sym_le _ i)

theorem reveals_bounded {s} (h : ∀ i, s i ≤ d) :
    (c.reveals s : Test P _).Bounded d :=
  Test.bounded_sum.mpr fun i _ ↦ Test.bounded_exact.mpr (h i)

@[simp] theorem reveals_prod (s s') :
    ((c.prod c').reveals (Sum.elim s s') : Test P _) =
      (c.reveals s).pull Prod.fst + (c'.reveals s').pull Prod.snd := by
  rw [reveals, Fintype.sum_sum_type]
  rw [reveals, reveals, Test.sum_pull, Test.sum_pull]
  rfl

@[simp] theorem reveals_shift (s) (d) :
    ((c.reveals s).shift d : Test P _) = c.reveals (fun i ↦ s i + d) := by
  simp [reveals]

variable [Laws F] (v : Option F.V) (s : c.I → ℝ)

@[simp] theorem Q_zero : c.Q v s 0 = 0 := Laws.empty ..

theorem Q_mono {t u} (h : t ≤ u) : c.Q v s t ≤ c.Q v s u :=
  Laws.mono c v s (h.trans Test.fst_le)

theorem Q_nonneg (t) : 0 ≤ c.Q v s t :=
  (c.Q_zero v s).ge.trans (c.Q_mono v s Test.nonneg)

theorem Q_eq_zero {t} (h : t ≤ c.reveals s) : c.Q v s t = 0 :=
  le_antisymm ((Laws.mono c v s (h.trans Test.snd_le)).trans (c.Q_zero v s).le)
    (c.Q_nonneg ..)

theorem Q_add_eq {t u} (h : u ≤ t + c.reveals s) :
    c.Q v s (t + u) = c.Q v s t :=
  le_antisymm (Laws.mono c v s (Test.add_le.mpr ⟨Test.fst_le, h⟩))
    (c.Q_mono v s Test.fst_le)

theorem Q_reveals {s' : c.I → ℝ} (h : s ≤ s') :
    c.Q v s (c.reveals s') = ∑ i, (s' i - s i) * F.e (c.desk i) := by
  simpa using Laws.ready c v h 0

theorem Q_exact_inj (h : ∀ i, s i ≤ d) {f : c.Ω → A} (inj : Function.Injective f) :
    c.Q v s (.exact d f) = ∑ i, (d - s i) * F.e (c.desk i) := by
  rw [← c.Q_reveals v s (s' := fun _ ↦ d) h]
  refine le_antisymm (c.Q_mono v s ?_) (c.Q_mono v s ?_)
  · exact c.le_reveals (d := d) (fun _ ↦ le_rfl) (by simp)
  · exact Test.sum_le.mpr fun i _ ↦ Test.exact_le.mpr fun _ _ a ↦
      congrArg (c.sym i) (inj (a.eq le_rfl))

theorem Q_bound (h : ∀ i, s i ≤ d) {t} (b : t.Bounded d) :
    c.Q v s t ≤ ∑ i, (d - s i) * F.e (c.desk i) := by
  rw [← c.Q_reveals v s (s' := fun _ ↦ d) h]
  exact c.Q_mono v s (c.le_reveals (fun _ ↦ le_rfl) b)

@[simp] theorem Q_shift (t) (x) :
    c.Q v (fun i ↦ s i + x) (t.shift x) = c.Q v s t := by
  obtain ⟨d, hd⟩ := (Set.finite_range s).bddAbove
  obtain ⟨e, he⟩ := t.exists_bounded
  let f x := c.Q v (fun i ↦ s i + x) (t.shift x)
  have cv : ConvexOn ℝ Set.univ f := by
    simpa [f] using Laws.convex c v (fun x i ↦ s i + x) (by simp) 0 t
  have bd (z) : f z ≤ ∑ i, (max d e - s i) * F.e (c.desk i) := by
    have hb i : s i + z ≤ max d e + z :=
      (add_le_add_left) ((hd (Set.mem_range_self i)).trans (le_max_left ..)) _
    simpa using c.Q_bound v (fun i ↦ s i + z) hb ((he.mono (le_max_right d e)).shift z)
  simpa [f] using ray_const cv _ bd x 0

theorem Q_aligned (d) {x} (hx : 0 ≤ x) (f : c.Ω → A) :
    c.Q v (fun _ ↦ d) (.exact (d + x) f) ≤ x * c.ent f := by
  have h := Laws.aligned c v x hx f
  rw [← c.Q_shift _ _ _ d] at h
  simpa [add_comm] using h

theorem Q_growth {f : c.Ω → A} (t : Test (F.ports v) c.Ω)
    {u} (h : u ≤ Test.exact d f) {x : ℝ} (hx : 0 ≤ x) :
    c.Q v s (t + u.shift x) ≤ c.Q v s (t + u) + x * c.ent f := by
  obtain ⟨d₁, h₁⟩ := (Set.finite_range s).bddAbove
  obtain ⟨d₂, h₂⟩ := t.exists_bounded
  let e := max (max d d₁) d₂
  let s' : c.I → ℝ := fun _ ↦ e
  have hs : s ≤ s' := fun i ↦
    (h₁ (Set.mem_range_self i)).trans ((le_max_right ..).trans (le_max_left ..))
  have ht : t ≤ c.reveals s' :=
    c.le_reveals (fun _ ↦ le_max_right ..) h₂
  have hu := h.trans (Test.exact_mono (show d ≤ e from le_max_of_le_left (le_max_left ..)))
  let g z := c.Q v s (t + u.shift z)
  have cv : ConvexOn ℝ Set.univ g :=
    Laws.convex c v (fun _ ↦ s) (fun _ ↦ .inr (fun _ ↦ rfl)) t u
  suffices g x ≤ g 0 + x * c.ent f by simpa [g] using this
  refine ray cv (∑ i, (s' i - s i) * F.e (c.desk i)) (fun a ha ↦ ?_)
  rw [sub_zero, zero_add, add_comm, ← mul_assoc]

  refine le_trans ?_ (add_le_add_left (c.Q_aligned v e (mul_nonneg (by linarith) hx) f) _)
  rw [← Laws.ready c v hs]
  exact c.Q_mono v s (Test.add_le.mpr
    ⟨ht.trans Test.snd_le, (Test.shift_mono hu _).trans Test.fst_le⟩)

theorem Q_add_le {f : c.Ω → A} (t : Test (F.ports v) c.Ω)
    {u} (h : u ≤ Test.exact d f) {x : ℝ} (hx : 0 ≤ x)
    (free : u.shift (-x) ≤ t + c.reveals s) :
    c.Q v s (t + u) ≤ c.Q v s t + x * c.ent f := by
  have l := Test.shift_mono h (-x)
  rw [Test.exact_shift] at l
  simpa [c.Q_add_eq v s free] using c.Q_growth v s t l hx

@[simp] theorem Q_prod_fst (s') (t : Test (F.ports v) c.Ω) :
    (c.prod c').Q v (Sum.elim s s') (t.pull Prod.fst) = c.Q v s t := by
  simpa using Laws.prod c c' v s s' t 0

@[simp] theorem Q_prod_snd (s') (u : Test (F.ports v) c'.Ω) :
    (c.prod c').Q v (Sum.elim s s') (u.pull Prod.snd) = c'.Q v s' u := by
  simpa using Laws.prod c c' v s s' 0 u

section
variable [AddCommGroup A] {t : Test (F.ports v) A}

theorem Q_pull_free (h : t.Additive) (f : c.Ω → A) (u) {g : c.Ω → A}
    (free : t.pull g ≤ c.reveals s) :
    c.Q v s (t.pull (f + g) + u) = c.Q v s (t.pull f + u) := by
  apply le_antisymm
  · exact Laws.mono c v s (Test.add_le.mpr
      ⟨h.plus (Test.fst_le.trans Test.fst_le) (free.trans Test.snd_le),
       Test.snd_le.trans Test.fst_le⟩)
  · refine Laws.mono c v s (Test.add_le.mpr ⟨?_, Test.snd_le.trans Test.fst_le⟩)
    conv => lhs; rw [← add_sub_cancel_right f g]
    exact h.sub (Test.fst_le.trans Test.fst_le) (free.trans Test.snd_le)

theorem Q_free_snd (s') (h : t.Additive) (f : c.Ω → A) (g : c'.Ω → A)
    (b : t.Bounded d) (hs : ∀ i, d ≤ s' i) (u : Test (F.ports v) c'.Ω) :
    (c.prod c').Q v (Sum.elim s s')
      (t.pull (fun p ↦ f p.1 + g p.2) + u.pull Prod.snd) =
    c.Q v s (t.pull f) + c'.Q v s' u := by
  have l : t.pull g ≤ c'.reveals s' :=
    c'.le_reveals hs (Test.bounded_pull.mpr b)
  have l' : t.pull (g ∘ Prod.snd) ≤ (c.prod c').reveals (Sum.elim s s') := by
    rw [reveals_prod, ← Test.pull_pull]
    exact (Test.pull_mono l Prod.snd).trans Test.snd_le
  refine ((c.prod c').Q_pull_free v _ h (f ∘ Prod.fst) _ l').trans ?_
  rw [← Test.pull_pull, Laws.prod]

theorem Q_triangular (s') (h : t.Additive) (f : c.Ω → A) (g : c'.Ω → A)
    (u : Test (F.ports v) c'.Ω) :
    c.Q v s (t.pull f) + c'.Q v s' u ≤
    (c.prod c').Q v (Sum.elim s s')
      (t.pull (fun p ↦ f p.1 + g p.2) + u.pull Prod.snd) := by
  let move x := Sum.elim s (fun i ↦ s' i + x)

  have cv := Laws.convex (c.prod c') v move (by rintro (_|_) <;> simp [move])
    (t.pull (fun p ↦ f p.1 + g p.2)) (u.pull Prod.snd)
  obtain ⟨d, b⟩ := t.exists_bounded
  obtain ⟨a, ha⟩ := (Set.finite_range s').bddBelow
  rw [show Sum.elim s s' = move 0 by simp [move], ← Test.shift_zero (u.pull Prod.snd)]
  refine ray_flat cv (d - a) (fun x hx ↦ ?_)
  rw [Test.pull_shift, c.Q_free_snd c' v s _ h f g b, c'.Q_shift]
  intro i
  have l : a ≤ s' i := ha (Set.mem_range_self i)
  linarith

theorem Q_delete (s') (h : t.Additive) (f : c.Ω → A) (g : c'.Ω → A) :
    c.Q v s (t.pull f) ≤
    (c.prod c').Q v (Sum.elim s s') (t.pull (fun p ↦ f p.1 + g p.2)) := by
  simpa using c.Q_triangular c' v s s' h f g 0

end

theorem ent_nonneg (f : c.Ω → A) : 0 ≤ c.ent f := c.Q_nonneg ..

theorem ent_mono {f : c.Ω → A} {g : c.Ω → B}
    (h : ∀ ⦃x y⦄, g x = g y → f x = f y) :
    c.ent f ≤ c.ent g :=
  c.Q_mono _ _ (Test.exact_le.mpr (fun _ _ a ↦ h (a.eq le_rfl)))

theorem ent_comp_le (g : A → B) (f : c.Ω → A) : c.ent (g ∘ f) ≤ c.ent f :=
  c.ent_mono (fun _ _ ↦ congrArg g)

theorem ent_comp_eq {g : A → B} (h : Function.Injective g) (f : c.Ω → A) :
    c.ent (g ∘ f) = c.ent f :=
  le_antisymm (c.ent_comp_le g f) (c.ent_mono (fun _ _ e ↦ h e))

@[simp] theorem ent_const (x : A) : c.ent (fun _ ↦ x) = 0 :=
  c.Q_eq_zero _ _ (Test.exact_le.mpr (fun _ _ _ ↦ rfl))

theorem ent_inj {f : c.Ω → A} (h : Function.Injective f) :
    c.ent f = ∑ i, F.e (c.desk i) := by
  rw [ent, c.Q_exact_inj _ 0 (fun _ ↦ zero_le_one) h]
  simp

@[simp] theorem ent_id : c.ent id = ∑ i, F.e (c.desk i) := c.ent_inj Function.injective_id

theorem ent_le (f : c.Ω → A) : c.ent f ≤ ∑ i, F.e (c.desk i) :=
  (c.ent_comp_le f id).trans (c.ent_id.le)

theorem Q_pair (f : c.Ω → A) (g : c.Ω → B) (d) :
    c.Q v s (.exact d (fun x ↦ (f x, g x))) =
      c.Q v s (.exact d f + .exact d g) := by
  apply le_antisymm
  · exact c.Q_mono v s (Test.exact_le.mpr (fun _ _ a ↦ Prod.ext
      (a.eq Test.fst_le) (a.eq Test.snd_le)))
  · apply c.Q_mono
    exact Test.add_le.mpr
      ⟨Test.exact_le.mpr (fun _ _ a ↦ congrArg Prod.fst (a.eq le_rfl)),
       Test.exact_le.mpr (fun _ _ a ↦ congrArg Prod.snd (a.eq le_rfl))⟩

theorem ent_pair_le (f : c.Ω → A) (g : c.Ω → B) :
    c.ent (fun x ↦ (f x, g x)) ≤ c.ent f + c.ent g := by
  rw [ent, c.Q_pair, ← one_mul (c.ent g)]
  refine c.Q_add_le _ _ _ le_rfl zero_le_one ?_
  exact (c.le_reveals (d := 0) (fun _ ↦ le_rfl) (by simp)).trans Test.snd_le

omit [Laws F] in
theorem zero_prod : (0 : (c.prod c').I → ℝ) = Sum.elim (0 : c.I → ℝ) (0 : c'.I → ℝ) := by
  funext i; cases i <;> rfl

theorem ent_prod_fst (f : c.Ω → A) :
    (c.prod c').ent (fun p ↦ f p.1) = c.ent f := by
  rw [ent, zero_prod c c']
  exact c.Q_prod_fst c' none 0 0 (.exact 1 f)

theorem ent_prod_snd (g : c'.Ω → B) :
    (c.prod c').ent (fun p ↦ g p.2) = c'.ent g := by
  rw [ent, zero_prod c c']
  exact c.Q_prod_snd c' none 0 0 (.exact 1 g)

theorem ent_prod (f : c.Ω → A) (g : c'.Ω → B) :
    (c.prod c').ent (fun p ↦ (f p.1, g p.2)) = c.ent f + c'.ent g := by
  rw [ent, zero_prod c c', Q_pair]
  exact Laws.prod c c' none 0 0 (.exact 1 f) (.exact 1 g)

theorem ent_triangular [AddCommGroup A] (f : c.Ω → A) (g : c'.Ω → A) (u : c'.Ω → B) :
    c.ent f + c'.ent u ≤ (c.prod c').ent (fun p ↦ (f p.1 + g p.2, u p.2)) := by
  unfold ent
  rw [zero_prod c c', Q_pair]
  exact c.Q_triangular c' none 0 0 (Test.additive_exact_id (d := 1)) f g (.exact 1 u)

end Ctx

theorem Packet.ent {F : Flow} [Laws F] {A} (p : Packet F A) :
    (Ctx.single p.desk).ent p.signal = F.e p.desk :=
  (Ctx.single p.desk).ent_comp_eq p.inj id

theorem e_nonneg (F : Flow) [Laws F] (d : F.Desk) : 0 ≤ F.e d := (Ctx.single d).ent_nonneg id

end OAI.NumberTheory.RankCircuits.Flow
end
end

-- OAI.NumberTheory.EllipticRank.FQ.Countable
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open Catalog
variable {g : Grid} {C : Catalog.{0,0} g}

set_option synthInstance.maxSize 2048 in
theorem Shape.finite_iso (α β : Shape g) : Finite (α.Iso β) :=
  Finite.of_injective (fun e : α.Iso β => (⇑e : α.Sig → β.Sig)) DFunLike.coe_injective

set_option synthInstance.maxSize 2048 in
local instance (R M N : Type) [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Finite M] [Finite N] :
    Finite (M ≃ₗ[R] N) :=
  Finite.of_injective (fun e : M ≃ₗ[R] N => (⇑e : M → N)) DFunLike.coe_injective

set_option synthInstance.maxSize 2048 in
instance (g : Grid) : Countable (Shape.Code g) := by
  apply Function.Surjective.countable
    (f := fun t : Σ n, Fin n → g.C => ⟨t.1,t.2⟩)
  intro t
  exact ⟨⟨t.n,t.cell⟩,rfl⟩

namespace Catalog

variable [Countable C.Key]

set_option synthInstance.maxSize 2048 in
private theorem tok_layer (n : ℕ) : { t : C.Tok | t.depth < n }.Countable := by
  induction n with
  | zero => simp
  | succ n ih =>
    let T := { t : C.Tok | t.depth < n }
    have : Countable T := ih
    let make : (Σ (m : ℕ) (x : Fin m → T) (K I : Shape.Code g),
        ((SlotList.ofFamily fun i => (x i).val).bundle C.tokens).Iso (K.shape.prod I.shape) ×
        Bool) → C.Tok :=
      fun ⟨m,x,K,I,e,b⟩ => Fork.child ⟨m,fun i => (x i).val,K,I,e⟩ b
    apply ((Set.countable_range (Tok.seed (C := C))).union (Set.countable_range make)).mono
    intro t
    induction t using Tok.induction with
    | seed x => exact fun _ => .inl ⟨x,rfl⟩
    | child f b =>
      intro h
      right
      exact ⟨⟨f.n, fun i => ⟨f.arg i, (f.arg_lt i).trans_le (Nat.le_of_lt_succ h)⟩,
        f.K,f.I,f.e,b⟩, rfl⟩

set_option synthInstance.maxSize 2048 in
instance : Countable C.Tok := by
  rw [← Set.countable_univ_iff]
  apply (Set.countable_iUnion tok_layer).mono
  exact fun t _ => Set.mem_iUnion.mpr ⟨_,Nat.lt_succ_self t.depth⟩
end Catalog
end Gems
end EllipticRank
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.EllipticRank.Gems.Laws
section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W : Type*} {α : W → Type} {K : Clock}

structure Ctx.Reindex (c d : Ctx α) where
  a : c.I ≃ d.I
  b : c.Ω ≃ d.Ω
  ha : ∀ i, c.slot i = d.slot (a i)
  hb : ∀ i x, cast (congrArg α (ha i)) (c.sym i x) = d.sym (a i) (b x)

namespace Db

structure Invariant (p : Db α K) : Prop where
  mono (c) (v) {s s' t t'} :
    c.reveals s + t ≤ c.reveals s' + t' → p ⟨c, v, s, t⟩ ≤ p ⟨c, v, s', t'⟩
  reindex {c d} (r : Ctx.Reindex c d) (v s t) :
    p ⟨c, v, s ∘ r.a, t.pull r.b⟩ = p ⟨d, v, s, t⟩

structure LocalCore (p : Db α K) (c : Ctx α) : Prop where
  zero (v) : p ⟨c, v, 0, 0⟩ = 0
  stitch {v s u r t a b} :
    (c.reveals u + a).Stitch (c.reveals r + b) (c.reveals s + t) →
    p ⟨c, v, s, t⟩ ≤ p ⟨c, v, u, a⟩ + p ⟨c, none, r, b⟩
  scale (k : ℝ) (hk : 0 ≤ k) (s : c.I → ℝ) (t : Test Clock.dry c.Ω) :
    p ⟨c, none, k • s, t.retime (k * ·)⟩ = k * p ⟨c, none, s, t⟩

structure Local (p : Db α K) (c : Ctx α) (err : ℝ) : Prop extends LocalCore p c where
  upper {s} (h : ∀ i, |s i| ≤ (1 : ℝ)) :
    p ⟨c, none, s, 0⟩ ≤ (∑ i, s i * p.rate (c.slot i)) + err

end Db
end OAI.NumberTheory.EllipticRank.Gems
end
end

-- OAI.NumberTheory.EllipticRank.Inv.Bundle
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {g : Grid} {α β K I : Shape g}

structure Bundle (C : Catalog g) (α : Shape g) where
  l : SlotList C.Key
  coords : α.Iso (l.bundle C)

variable {C : Catalog g} {ι : Type} [Fintype ι]

def SlotList.wrap (C : Catalog g) (l : SlotList C.Key) : Bundle C (l.bundle C) :=
  ⟨l, .refl _ _⟩

namespace Bundle

theorem vol (x : Bundle C α) :
    α.vol = ∑ j, (C.shape (x.l.slot j)).vol := by
  rw [Shape.vol_eq_of_iso x.coords, SlotList.vol_bundle]

def slots (x : Bundle C α) : SlotList C.Slot := x.l.map .key

def ctx (x : Bundle C α) : Ctx C.Sym where
  toSlotList := x.slots
  Ω := α.Label
  symbols := (Equiv.arrowCongr (.refl _) x.coords.toEquiv).trans (x.l.lot C).symbols

@[simp] theorem sym (x : Bundle C α) (j : x.l.I) (u : α.Label) (r) :
    x.ctx.sym j u r = x.coords (u r) j := rfl

def turn (x : Bundle C α) (e : α.Iso β) : Bundle C β :=
  ⟨x.l, e.symm.trans x.coords⟩

@[simp] theorem turn_coords (x : Bundle C α) (e : α.Iso β) (v : β.Sig) :
    (x.turn e).coords v = x.coords (e.symm v) := rfl

def single (C : Catalog g) (k : C.Key) : Bundle C (C.shape k) where
  l := .single k
  coords := {
    toFun u _ := u, invFun v := v ()
    left_inv _ := rfl, right_inv _ := rfl
    map_add' _ _ := rfl, map_smul' _ _ := rfl }

@[simp] theorem single_coords (C : Catalog g) (k : C.Key) (u) (j) :
    (single C k).coords u j = u := rfl

def prod (x : Bundle C α) (y : Bundle C β) : Bundle C (α.prod β) where
  l := x.l.prod y.l
  coords := (x.coords.prodCongr y.coords).trans <|
    LinearEquiv.symm (LinearEquiv.sumPiEquivProdPi g.𝕜 _ _
      (fun j => (C.shape ((x.l.prod y.l).slot j)).Sig))

@[simp] theorem prod_coords_inl (x : Bundle C α) (y : Bundle C β) (u) (j) :
    (x.prod y).coords u (.inl j) = x.coords u.1 j := rfl

@[simp] theorem prod_coords_inr (x : Bundle C α) (y : Bundle C β) (u) (j) :
    (x.prod y).coords u (.inr j) = y.coords u.2 j := rfl

variable {γ : ι → Shape g}

def pi (z : ∀ i, Bundle C (γ i)) : Bundle C (Shape.pi γ) where
  l := SlotList.pi fun i => (z i).l
  coords := (LinearEquiv.piCongrRight fun i => (z i).coords).trans
    (LinearEquiv.piCurry g.𝕜 (fun i j => (C.shape ((z i).l.slot j)).Sig)).symm

@[simp] theorem pi_coords (z : ∀ i, Bundle C (γ i)) (u) (s) :
    (pi z).coords u s = (z s.1).coords (u s.1) s.2 := rfl

def nil (C : Catalog g) : Bundle C (Shape.empty g) where
  l := .nil _
  coords := {
    toFun _ := fun x => Empty.elim x
    invFun _ := fun x => Empty.elim x
    left_inv _ := funext fun x => Empty.elim x
    right_inv _ := funext fun x => Empty.elim x
    map_add' _ _ := funext fun x => Empty.elim x
    map_smul' _ _ := funext fun x => Empty.elim x }

def read (x : Bundle C α) (d : ℝ) {Λ : Type} (f : α.Label → Λ) {P : Ports} :
    Block C.Sym P := ⟨x.ctx, 0, Test.exact d f⟩

def proj (x : Bundle C (K.prod I)) (s d : ℝ) {P : Ports} : Block C.Sym P :=
  ⟨x.ctx, fun _ => s, Test.exact d (fun u r => (u r).2)⟩

end Bundle

namespace Db

variable {S : Clock}

def full (p : Db C.Sym S) (x : Bundle C α) : ℝ := p.ent x.ctx id

def diff (p : Db C.Sym S) (x y : Bundle C α) : ℝ :=
  p.ent (x.prod y).ctx (fun u r => (u r).1 - (u r).2)

def proj (p : Db C.Sym S) (x : Bundle C (K.prod I)) : ℝ :=
  p.cost none (x.proj 0 1)

def rebate (p : Db C.Sym S) (B : ℝ) (x : Bundle C (K.prod I)) : ℝ :=
  ∑ v : S.V, S.wt v * (p.cost none (x.proj 0 B) - p.cost (some v) (x.proj 0 B))

def minusK (p : Db C.Sym S) (x : Bundle C (K.prod I)) (k : Bundle C K) : ℝ :=
  p.ent (x.prod k).ctx (fun u r => (u r).1 - ((u r).2,0))

def minusI (p : Db C.Sym S) (i : Bundle C I) (x : Bundle C (K.prod I)) : ℝ :=
  p.ent (i.prod x).ctx (fun u r => (u r).1 - (u r).2.2)

end Db

end OAI.NumberTheory.EllipticRank.Gems
end
end

-- OAI.NumberTheory.RankCircuits.Flow.DPI
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Flow.Ctx

variable {F : Flow} [Laws F] {A B : Type}
variable (c y x : Ctx F) (v : Option F.V)
variable (s : c.I → ℝ) (r : x.I → ℝ) {w d : ℝ}

theorem ent_assoc (f : (c.prod (y.prod x)).Ω → A) :
    ((c.prod y).prod x).ent (fun p ↦ f (p.1.1, p.1.2, p.2)) =
    (c.prod (y.prod x)).ent f := by
  exact Laws.reindex ((c.prod y).prod x) (c.prod (y.prod x))
    (Equiv.sumAssoc ..) (Equiv.prodAssoc ..)
    (by rintro ((_ | _) | _) <;> rfl)
    (by rintro ((_ | _) | _) <;> intro <;> rfl) none 0 (.exact 1 f)

private theorem charge_sum (w) :
    (∑ i : (c.prod x).I, ((Sum.elim s r i + w) -
      Sum.elim s (fun j ↦ r j + w) i) * F.e ((c.prod x).desk i)) =
    w * c.ent id := by
  rw [Fintype.sum_sum_type, ent_id, Finset.mul_sum]
  simp

theorem Q_mask (hw : 0 ≤ w) {t m : Test (F.ports v) (c.prod x).Ω} {f : (c.prod x).Ω → A}
    (hf : t + m ≤ Test.exact d f)
    (decode : (c.prod x).reveals (Sum.elim s r) ≤ m + (x.reveals r).pull Prod.snd)
    (free : m ≤ (c.prod x).reveals (Sum.elim s r)) :
    (c.prod x).Q v (Sum.elim s r) t ≤
    (c.prod x).Q v (Sum.elim s (fun j ↦ r j + w)) t +
      w * ((c.prod x).ent f - c.ent id) := by
  let a := Sum.elim s r
  let b := Sum.elim s (fun j ↦ r j + w)
  have old : a ≤ b := by
    rintro (_|_)
    · exact le_rfl
    · exact le_add_of_nonneg_right hw
  have adv : b ≤ fun i ↦ a i + w := by
    rintro (_|_)
    · exact le_add_of_nonneg_right hw
    · exact le_rfl
  have step := Test.shift_mono decode w
  rw [reveals_shift, Test.add_shift, Test.pull_shift, reveals_shift] at step

  rw [mul_sub, ← add_sub_assoc, le_sub_iff_add_le]
  calc
    _ = (c.prod x).Q v b (t.shift w + (c.prod x).reveals (fun i ↦ a i + w)) := by
      rw [Laws.ready _ _ adv, Q_shift, ← charge_sum c x s r]
    _ ≤ (c.prod x).Q v b ((t + m).shift w) := by
      apply Laws.mono
      dsimp [b]
      rw [Test.add_shift, reveals_prod]
      exact Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le,
        step.trans (add_le_add Test.snd_le Test.snd_le)⟩
    _ ≤ (c.prod x).Q v b (t + m) + w * (c.prod x).ent f := by
      simpa using (c.prod x).Q_growth v b 0 hf hw
    _ = _ := by
      rw [(c.prod x).Q_add_eq v b
        (free.trans (((c.prod x).reveals_mono old).trans Test.snd_le))]

variable [AddCommGroup A] [AddCommGroup B]

theorem Q_dpi {f : y.Ω → A} (inj : Function.Injective f)
    (g : x.Ω → A) (k : c.Ω → B) (l : A →+ B)
    {t : Test (F.ports v) B} (add : t.Additive)
    (hw : 0 ≤ w) (bound : t.Bounded (d + w)) (start : ∀ j, d ≤ r j) :
    ((c.prod y).prod x).Q v (Sum.elim (Sum.elim s (fun _ ↦ d)) r)
      (t.pull (fun p ↦ (k p.1.1 + l (f p.1.2)) + l (g p.2))) ≤
    (c.prod y).Q v (Sum.elim s (fun _ ↦ d))
      (t.pull (fun p ↦ k p.1 + l (f p.2))) +
      w * ((y.prod x).ent (fun p ↦ f p.1 + g p.2) - y.ent f) := by
  let b := c.prod y
  let a := b.prod x
  let sb := Sum.elim s (fun _ : y.I ↦ d)
  let mix (p : a.Ω) := f p.1.2 + g p.2
  let joint (p : a.Ω) := (p.1.1, mix p)
  let p₁ (p : a.Ω) := p.1.1
  let p₂ (p : a.Ω) := p.1.2

  let C : Test (F.ports v) a.Ω := (c.reveals s).pull p₁
  let Y : Test (F.ports v) a.Ω := (y.reveals (fun _ ↦ d)).pull p₂
  let X : Test (F.ports v) a.Ω := (x.reveals r).pull Prod.snd
  let mask := C + Test.exact d mix
  have rev : a.reveals (Sum.elim sb r) = C + Y + X := by
    unfold a b sb
    rw [reveals_prod, reveals_prod, Test.add_pull, Test.pull_pull, Test.pull_pull]
    rfl
  have knowX : Test.exact d Prod.snd ≤ X :=
    Test.pull_mono (x.exact_id_le_reveals start) Prod.snd
  have knowY : Test.exact d p₂ ≤ Y :=
    Test.pull_mono (y.exact_id_le_reveals (fun _ ↦ le_rfl)) p₂
  have decode : a.reveals (Sum.elim sb r) ≤ mask + X := by
    rw [rev]
    refine Test.add_le.mpr ⟨Test.add_le.mpr
      ⟨Test.fst_le.trans Test.fst_le, ?_⟩, Test.snd_le⟩
    apply (y.reveals_bounded (d := d) (fun _ ↦ le_rfl)).pull_le
    intro p q h
    have hx : p.2 = q.2 := h.eq (knowX.trans Test.snd_le)
    have hm : mix p = mix q := h.eq (Test.snd_le.trans Test.fst_le)
    unfold mix at hm
    rw [hx] at hm
    exact inj (add_right_cancel hm)
  have free : mask ≤ a.reveals (Sum.elim sb r) := by
    rw [rev]
    exact Test.add_le.mpr ⟨Test.fst_le.trans Test.fst_le, Test.exact_le.mpr fun _ _ h ↦

      congrArg₂ (· + ·)
        (congrArg f (h.eq ((knowY.trans Test.snd_le).trans Test.fst_le)))
        (congrArg g (h.eq (knowX.trans Test.snd_le)))⟩
  let h₀ (p : b.Ω) := k p.1 + l (f p.2)
  let T := t.pull (fun p : a.Ω ↦ h₀ p.1 + l (g p.2))
  obtain ⟨u, hu⟩ := (c.reveals (P := F.ports v) s).exists_bounded
  let e := max (d + w) u
  have read : T + mask ≤ Test.exact e joint := by
    refine Test.add_le.mpr ⟨?_, Test.add_le.mpr ⟨?_, ?_⟩⟩
    · apply (bound.mono (le_max_left ..)).pull_le
      intro p q h
      have hj := h.eq (f := joint) le_rfl
      change h₀ p.1 + l (g p.2) = h₀ q.1 + l (g q.2)
      simpa [joint, mix, h₀, add_assoc] using congrArg (fun z ↦ k z.1 + l z.2) hj
    · exact (hu.mono (le_max_right ..)).pull_le
        (fun _ _ h ↦ congrArg (fun p : c.Ω × A ↦ p.1) (h.eq (f := joint) le_rfl))
    · refine (Test.exact_mono (show d ≤ e from
        (le_add_of_nonneg_right hw).trans (le_max_left ..))).trans ?_
      exact Test.exact_le.mpr fun _ _ h ↦ congrArg Prod.snd (h.eq (f := joint) le_rfl)

  have ej : a.ent joint = c.ent id + (y.prod x).ent (fun p ↦ f p.1 + g p.2) :=
    (c.ent_assoc y x (fun p ↦ (p.1, f p.2.1 + g p.2.2))).trans
      (c.ent_prod (y.prod x) id (fun p ↦ f p.1 + g p.2))
  have eb : b.ent id = c.ent id + y.ent f := by
    rw [show y.ent f = y.ent id from y.ent_comp_eq inj id]
    exact c.ent_prod y id id
  have qt : a.Q v (Sum.elim sb (fun j ↦ r j + w)) T = b.Q v sb (t.pull h₀) := by
    have h := b.Q_free_snd x v sb (fun j ↦ r j + w) add h₀ (fun z ↦ l (g z))
      bound (fun j ↦ add_le_add_left (start j) _) 0
    rw [Test.zero_pull, add_zero, Q_zero, add_zero] at h
    exact h
  have step := b.Q_mask x v sb r hw read decode free
  rw [ej, eb, add_sub_add_left_eq_sub, qt] at step
  exact step

end OAI.NumberTheory.RankCircuits.Flow.Ctx
end
end
