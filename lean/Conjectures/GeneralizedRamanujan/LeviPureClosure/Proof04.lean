import Conjectures.GeneralizedRamanujan.LeviPureClosure.Proof03

section SourceAdjointCompactPin
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

structure CompactPin (C : PinnedAction D) where
  P : GLPoints m ℂ
  positive : P.val.PosDef
  torus : ∀ i : Fin r, D.target.t (Pi.mulSingle i rotation) ∈ isometries P.val
  inside : ∀ b : SimpleIndex D, adjRoot P (C.pin b.val) 1 ∈ neutral B
  generate : ∀ L : Subgroup (GLPoints m ℂ), D.target.t.range ≤ L →
    (∀ b : SimpleIndex D, C.pin b.val 1 ∈ L) →
    (∀ b : SimpleIndex D, adjRoot P (C.pin b.val) 1 ∈ L) → neutral B ≤ L

variable {C} (A : CompactPin C)

def CompactPin.lines : RootLineForm C where
  P := A.P
  positive := A.positive
  torus := A.torus
  inside := A.inside
  line := by
    intro b
    have hu := pinned_positive (C := C) b
    have hv := adjRoot_map A.P hu A.torus (A.inside b)
    dsimp only
    rw [negVelocity_eq A.P hu hv]
    exact root_bracket_line hu hv
  generate := A.generate

def CompactPin.form (hp : PositiveCoefficient) (hw : PrescribeWeights)
    (hi : IndependentSimple D) : TangentForm C :=
  (A.lines.adjoint hp hw hi).tangent

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointCompactPin

section SourceAdjointUpper
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D) (P : GLPoints m ℂ)

def pinUpper : Subgroup (GLPoints m ℂ) :=
  Subgroup.closure {x | ∃ (b : SimpleIndex D) (z : ℂ), C.pin b.val z = x}

def gramAdj (g : GLPoints m ℂ) := P⁻¹ * star g * P

theorem gramAdj_mul (x y : GLPoints m ℂ) :
    gramAdj P (x*y) = gramAdj P y * gramAdj P x := by
  unfold gramAdj
  rw [star_mul]
  group

theorem gramAdj_inv (x : GLPoints m ℂ) : gramAdj P x⁻¹ = (gramAdj P x)⁻¹ := by
  simp [gramAdj,star_inv,mul_assoc]

theorem upper_in (L : Subgroup (GLPoints m ℂ)) (ht : D.target.t.range ≤ L)
    (hu : ∀ b : SimpleIndex D, C.pin b.val 1 ∈ L) : pinUpper C ≤ L := by
  unfold pinUpper
  rw [Subgroup.closure_le]
  rintro _ ⟨b,z,rfl⟩
  exact root_line (pinned_positive (C := C) b) (fun t => ht ⟨t,rfl⟩) ⟨1,one_ne_zero,hu b⟩ z

theorem adjoint_in (ht : ∀ i : Fin r, D.target.t (Pi.mulSingle i rotation) ∈ isometries P.val)
    (L : Subgroup (GLPoints m ℂ)) (hl : D.target.t.range ≤ L)
    (hv : ∀ b : SimpleIndex D, adjRoot P (C.pin b.val) 1 ∈ L)
    (x : GLPoints m ℂ) (h : x ∈ pinUpper C) : gramAdj P x ∈ L := by
  induction h using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨b,z,rfl⟩ := hy
    have hu := C.pinned _ b.property
    have hz : adjRoot P (C.pin b.val) 0 = 1 := by simp [adjRoot,hu.2.1]
    have hx := orbit_inside _ (neg_ne_zero.mpr hu.1) hz (adjRoot_weight P hu ht) L hl (hv b) (star z)
    simpa only [adjRoot,gramAdj,star_star] using hx
  | one => simp [gramAdj]
  | mul x y _ _ hx hy => rw [gramAdj_mul]; exact L.mul_mem hy hx
  | inv x _ hx => rw [gramAdj_inv]; exact L.inv_mem hx

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointUpper

section SourceAdjointSeparate
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} {C : PinnedAction D} (A : CompactPin C)

theorem CompactPin.lower (b : SimpleIndex D) :
    RootMap D.target (neutral B) (-b.val) (adjRoot A.P (C.pin b.val)) :=
  adjRoot_map A.P (C.pinned _ b.property) A.torus (A.inside b)

include A in
theorem CompactPin.hgen : neutral B ≤ Subgroup.closure D.simpleGenerators := by
  apply A.generate _ (fun _ h => Subgroup.subset_closure (Or.inl h))
  · exact fun b => Subgroup.subset_closure
      (Or.inr ⟨_,_,1,b.property,Or.inl (pinned_positive (C := C) b),rfl⟩)
  · exact fun b => Subgroup.subset_closure (Or.inr ⟨_,_,1,b.property,Or.inr (A.lower b),rfl⟩)

theorem CompactPin.shift_lower (b : SimpleIndex D) (t : SplitPoints r ℂ) :
    RootMap D.target (neutral B) (-b.val) (adjRoot (changeGram A.P (D.target.t t)) (C.pin b.val)) := by
  apply adjRoot_map _ (C.pinned _ b.property) (shifted_rotation A.P A.torus t)
  rw [adjRoot_shift A.P (C.pinned _ b.property) A.torus]
  exact (A.lower b).2.2.2.1 _

theorem norm_onto {b : Weight r} (hb : b ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∃ t : SplitPoints r ℂ, ‖(wtEval b t : ℂ)‖ ^ 2 = c := by
  have h : (Real.sqrt c : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hc).ne'
  obtain ⟨t,e⟩ := weight_onto hb (Units.mk0 _ h)
  exact ⟨t,by rw [e,Units.val_mk0,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hc.le]⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointSeparate

section SourceAdjointSeparateIntegral
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} {C : PinnedAction D} (A : CompactPin C)

theorem CompactPin.integrate (hp : PositiveCoefficient) (b : SimpleIndex D) :
    ∃ (t : SplitPoints r ℂ) (φ : RankOne →* GLPoints m ℂ),
      (∀ z, φ (elementary z) = C.pin b.val z) ∧
      ∀ z, φ (negative z) = adjRoot (changeGram A.P (D.target.t t)) (C.pin b.val) z := by
  obtain ⟨a,ha,he⟩ := A.lines.coefficient hp b
  obtain ⟨t,ht⟩ := norm_onto (C.pinned _ b.property).1 (div_pos (show (0 : ℝ) < 2 by norm_num) ha)
  have hw : ((‖(wtEval b.val t : ℂ)‖ ^ 2 : ℝ) : ℂ) * (a : ℂ) = 2 := by
    rw [ht,Complex.ofReal_div,Complex.ofReal_ofNat,div_mul_cancel₀ _ (by exact_mod_cast ha.ne')]
  let P := changeGram A.P (D.target.t t)
  let u := C.pin b.val
  let v := adjRoot P u
  let E := velocity u
  let N := velocity v
  let Y := E*N-N*E
  have h := C.pinned _ b.property
  have k := A.shift_lower b t
  have hr : E*Y = Y*E - (2 : ℂ) • E := by
    have e := bracket_rescale _ _ _ _ he hw
    rw [show A.lines.P = A.P from rfl,← negVelocity_shift A.P h A.torus (A.inside b) t,negVelocity_eq _ h k] at e
    exact e
  have hx := adjRoot_pair P h k
  have hy := self_bracket P (shifted_positive _ _ A.positive).isHermitian hx
  refine ⟨t,?_⟩
  exact Conjectures.GeneralizedRamanujan.PairedRootIntegration m u v E Y N
    h.2.1 k.2.1 h.2.2.1 k.2.2.1 (velocity_deriv h) (velocity_deriv k)
    (by unfold Y; abel) hr (dual_bracket P hx hy hr)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointSeparateIntegral

section SourceAdjointShiftGroup
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} {C : PinnedAction D} (A : CompactPin C)

theorem isometry_shift {P y g : GLPoints m ℂ}
    (h : g ∈ isometries (changeGram P y).val) :
    y * g * y⁻¹ ∈ isometries P.val := by
  change star g.val * (star y.val * P.val * y.val) * g.val = star y.val * P.val * y.val at h
  change star (y.val * g.val * (y⁻¹).val) * P.val * (y.val * g.val * (y⁻¹).val) = P.val
  calc
    _ = star (y⁻¹).val * (star g.val * (star y.val * P.val * y.val) * g.val) * (y⁻¹).val := by
      simp only [star_mul,mul_assoc]
    _ = _ := by
      rw [h,← mul_assoc,← mul_assoc,← star_mul,Units.mul_inv,star_one,one_mul,
        mul_assoc,Units.mul_inv,mul_one]

def CompactPin.K := neutral B ⊓ isometries A.P.val

theorem CompactPin.sub : A.K ≤ neutral B := inf_le_left

theorem CompactPin.bound : ∃ R : ℝ, ∀ g ∈ A.K, ∀ i j, ‖g.val i j‖ ≤ R := by
  obtain ⟨P,hp⟩ := gram_basis A.positive
  exact conjugated_bound P _ (fun g h => preserves_of_gram P g hp h.2)

theorem CompactPin.shift_mem (L : Subgroup (GLPoints m ℂ))
    (ht : D.target.t.range ≤ L) (hk : A.K ≤ L) (t : SplitPoints r ℂ) (g : GLPoints m ℂ)
    (hg : g ∈ neutral B) (h : g ∈ isometries (changeGram A.P (D.target.t t)).val) :
    g ∈ L := by
  let y := D.target.t t
  have hy : y ∈ neutral B := D.target.inside ⟨t,rfl⟩
  have hl : y ∈ L := ht ⟨t,rfl⟩
  have he : y*g*y⁻¹ ∈ L :=
    hk ⟨(neutral B).mul_mem ((neutral B).mul_mem hy hg) ((neutral B).inv_mem hy),isometry_shift h⟩
  simpa only [mul_assoc,inv_mul_cancel,one_mul,mul_one,inv_mul_cancel_left] using
    L.mul_mem (L.inv_mem hl) (L.mul_mem he hl)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointShiftGroup

section SourceAdjointBoth
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} {C : PinnedAction D} (A : CompactPin C)

theorem CompactPin.both (hp : PositiveCoefficient) (L : Subgroup (GLPoints m ℂ))
    (ht : D.target.t.range ≤ L) (hk : A.K ≤ L) (b : SimpleIndex D) :
    C.pin b.val 1 ∈ L ∧ adjRoot A.P (C.pin b.val) 1 ∈ L := by
  obtain ⟨t,φ,hu,hv⟩ := A.integrate hp b
  let P := changeGram A.P (D.target.t t)
  have h := pinned_positive (C := C) b
  have k := A.shift_lower b t
  have hm := pair_range φ hu hv (neutral B) h.2.2.2.1 k.2.2.2.1
  have he : adjointAt φ P.val (elementary 1) := by
    unfold adjointAt
    rw [show dagger (elementary 1) = negative 1 by
      simpa only [negative,star_one] using dagger_elementary 1,hu,hv]
    simpa only [star_one] using adjRoot_eq P (C.pin b.val) 1
  have hr : polynomialRoots φ := by
    apply polynomial_opposite
    simp_rw [hu]
    exact h.2.2.2.2.1
  have hall : L.comap φ = ⊤ := by
    apply Conjectures.GeneralizedRamanujan.UnitaryDiagonalGeneration
    · intro g hg
      apply A.shift_mem L ht hk t _ (hm ⟨g,rfl⟩)
      exact gram_invariant _ (shifted_positive _ _ A.positive).isHermitian
        (adjoint_one φ hr he) g hg
    · exact fun g h₀ h₁ => ht (pair_diagonal φ hu hv h k g h₀ h₁)
  have hl (g : RankOne) : φ g ∈ L := by
    change g ∈ L.comap φ
    rw [hall]
    trivial
  refine ⟨hu 1 ▸ hl (elementary 1),?_⟩
  have hx := hl (negative 1)
  rw [hv,adjRoot_shift A.P h A.torus] at hx
  exact root_line (A.lower b) (fun s => ht ⟨_,rfl⟩) ⟨_,by
    exact mul_ne_zero (mul_ne_zero (Units.ne_zero _) (star_ne_zero.mpr (Units.ne_zero _))) one_ne_zero,hx⟩ 1

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointBoth

section SourceAdjointSeparateData
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} {C : PinnedAction D} (A : CompactPin C)

theorem CompactPin.full (hp : PositiveCoefficient) (L : Subgroup (GLPoints m ℂ))
    (ht : D.target.t.range ≤ L) (hk : A.K ≤ L) : neutral B ≤ L :=
  A.generate L ht (fun b => (A.both hp L ht hk b).1) (fun b => (A.both hp L ht hk b).2)

def CompactPin.data (hp : PositiveCoefficient) : CompactData D := by
  letI : CompactSpace A.K.topologicalClosure :=
    compact_bound A.K A.bound.choose A.bound.choose_spec
  let u := closureMap D A.sub
  have hc : A.K ≤ (compactHom (B := B) u).range := closure_range D A.sub
  apply CompactData.ofRotations D u (closure_continuous D A.sub)
    (fun i => hc ⟨D.target.inside ⟨_,rfl⟩,A.torus i⟩)
  intro b v _ hv
  refine ⟨1,one_ne_zero,A.full hp (withTorus D u) ?_ ?_ ?_⟩
  · exact fun _ h => Subgroup.subset_closure (Or.inr h)
  · exact fun _ h => Subgroup.subset_closure (Or.inl (hc h))
  · exact hv.elim (fun hu => hu.2.2.2.1 1) (fun hu => hu.2.2.2.1 1)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointSeparateData

section SourceAdjointCommunity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} {C : PinnedAction D} (A : CompactPin C)

def CompactPin.simultaneous (hi : IndependentSimple D) : TangentForm C :=
  A.form Conjectures.GeneralizedRamanujan.AdjointBracketPositive
    Conjectures.GeneralizedRamanujan.WeightNormPrescription hi

def CompactPin.compactData : CompactData D :=
  A.data Conjectures.GeneralizedRamanujan.AdjointBracketPositive

include A in
theorem CompactPin.split (d : ℕ) : SplitFiniteTranslations B.G B.J d :=
  A.compactData.generating.split A.hgen d

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointCommunity

section SourceAdjointBigCell
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D) (P : GLPoints m ℂ)

def bigCell : Set (GLPoints m ℂ) :=
  {x | ∃ a ∈ pinUpper C, ∃ t, ∃ b ∈ pinUpper C, x = gramAdj P a * D.target.t t * b}

structure OpenPin (C : PinnedAction D) where
  P : GLPoints m ℂ
  positive : P.val.PosDef
  torus : ∀ i : Fin r, D.target.t (Pi.mulSingle i rotation) ∈ isometries P.val
  inside : ∀ b : SimpleIndex D, adjRoot P (C.pin b.val) 1 ∈ neutral B
  cell : ∃ p : Reg m ℂ, (∃ y ∈ neutral B, MvPolynomial.eval (entriesInv y) p ≠ 0) ∧
    ∀ x ∈ neutral B, MvPolynomial.eval (entriesInv x) p ≠ 0 → x ∈ bigCell C P

variable {C} (A : OpenPin C)

def OpenPin.compactPin : CompactPin C where
  P := A.P
  positive := A.positive
  torus := A.torus
  inside := A.inside
  generate := by
    intro L ht hu hv
    obtain ⟨p,hp,h⟩ := A.cell
    apply generate_of_open D.red.2.1 p hp
    intro x hx ex
    obtain ⟨a,ha,t,b,hb,rfl⟩ := h x hx ex
    exact L.mul_mem (L.mul_mem (adjoint_in C A.P A.torus L ht hv a ha) (ht ⟨t,rfl⟩))
      (upper_in C L ht hu hb)

include A in
theorem OpenPin.split (d : ℕ) : SplitFiniteTranslations B.G B.J d :=
  A.compactPin.split d

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointBigCell

section SourceTorusCoefficients
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} (T : TorusChart r J)

structure TorusCoefficients (T : TorusChart r J) where
  support : Finset (Weight r)
  coeff : Weight r → Square m
  expand : ∀ t i j, (T.t t).val i j =
    ∑ a ∈ support, coeff a i j * weightCharacter ℂ a t

def torusCoefficients : TorusCoefficients T := by
  classical
  let I (i j : Fin m) := (T.regular i j).choose
  let c (i j : Fin m) := (T.regular i j).choose_spec.choose
  let S := Finset.univ.biUnion (fun i => Finset.univ.biUnion (I i))
  refine ⟨S,fun a => Matrix.of fun i j => if a ∈ I i j then c i j a else 0,?_⟩
  intro t i j
  have e := (T.regular i j).choose_spec.choose_spec t
  change (T.t t).val i j = ∑ a ∈ I i j, c i j a * weightCharacter ℂ a t at e
  rw [e]
  have hs : I i j ⊆ S := by
    intro a ha
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,ha⟩⟩
  simp only [Matrix.of_apply,ite_mul,zero_mul,← Finset.sum_filter]
  rw [show S.filter (fun a => a ∈ I i j) = I i j from Finset.ext fun a =>
    Finset.mem_filter.trans ⟨And.right,fun h => ⟨hs h,h⟩⟩]

theorem character_injective : Function.Injective (weightCharacter (r := r) ℂ) := by
  intro a b e
  funext i
  apply rotation_injective
  apply Units.ext
  have he := DFunLike.congr_fun e (lattice rotation (Multiplicative.ofAdd (Pi.single i (1 : ℤ))))
  simpa [weightCharacter,wtEval,lattice,Pi.single_apply,apply_ite] using he

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTorusCoefficients

section SourceTorusEigen
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable (A : TorusCoefficients T)

theorem TorusCoefficients.eigen (t : SplitPoints r ℂ) (i j : Fin m)
    (a : Weight r) (ha : a ∈ A.support) :
    (A.coeff a * (T.t t).val) i j = A.coeff a i j * weightCharacter ℂ a t := by
  let f := fun b : Weight r => (A.coeff b * (T.t t).val) i j -
    A.coeff b i j * weightCharacter ℂ b t
  have hi := (linearIndependent_monoidHom (SplitPoints r ℂ) ℂ).comp _
    (character_injective (r := r))
  apply sub_eq_zero.mp
  refine linearIndependent_iff'.mp hi A.support f ?_ a ha
  funext s
  simp only [Finset.sum_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
    Pi.zero_apply,f,sub_mul,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  calc
    _ = (T.t s * T.t t).val i j := by
      simp only [Units.val_mul,Matrix.mul_apply,A.expand s,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [← map_mul,mul_comm s t,A.expand]; simp only [map_mul,mul_assoc]

theorem TorusCoefficients.total (i j : Fin m) :
    ∑ a ∈ A.support, A.coeff a i j = (1 : Square m) i j := by
  simpa using (A.expand 1 i j).symm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTorusEigen

section SourceReflectedRootLine
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Polynomial
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b a : Weight r} {u : ℂ → GLPoints m ℂ}

theorem reflected_weight (h : pairing b a = 2) (t : SplitPoints r ℂ) :
    wtEval b (t * coEval a (wtEval b t)⁻¹) = wtEval (-b) t := by
  have e : ∀ x y : SplitPoints r ℂ, wtEval b (x*y) = wtEval b x * wtEval b y := by
    intros
    simp only [wtEval,Pi.mul_apply,mul_zpow,Finset.prod_mul_distrib]
  rw [e,eval_pair,h,show wtEval (-b) t = (wtEval b t)⁻¹ by simp [wtEval]]
  group

def reflectedLine (g : GLPoints m ℂ) (u : ℂ → GLPoints m ℂ) (z : ℂ) := g⁻¹ * u z * g

theorem reflected_polynomial (hu : RootMap T J b u) (g : GLPoints m ℂ) (i j : Fin m) :
    ∃ p : ℂ[X], ∀ z, (reflectedLine g u z).val i j = p.eval z := by
  choose p hp using hu.2.2.2.2.1
  refine ⟨∑ l, (∑ k, C ((g⁻¹).val i k) * p k l) * C (g.val l j),?_⟩
  intro z
  simp only [reflectedLine,Units.val_mul,Matrix.mul_apply,hp,eval_finsetSum,eval_mul,eval_C]

theorem reflected_root (hu : RootMap T J b u) (hc : CorootOf T b a) :
    ∃ g ∈ J, RootMap T J (-b) (reflectedLine g u) := by
  obtain ⟨h,g,hg,he⟩ := hc
  refine ⟨g,hg,neg_ne_zero.mpr hu.1,?_,?_,?_,reflected_polynomial hu g,?_,?_⟩
  · simp [reflectedLine,hu.2.1]
  · intro x y
    unfold reflectedLine
    rw [hu.2.2.1]
    group
  · exact fun x => J.mul_mem (J.mul_mem (J.inv_mem hg) (hu.2.2.2.1 x)) hg
  · obtain ⟨p,hp⟩ := hu.2.2.2.2.2.1
    refine ⟨MvPolynomial.bind₁ (readConjugate g⁻¹) p,?_⟩
    intro z
    rw [eval_conjugate,show (g⁻¹)⁻¹ * reflectedLine g u z * g⁻¹ = u z by
      unfold reflectedLine; group,hp]
  · intro t x
    unfold reflectedLine
    rw [← reflected_weight h,← hu.2.2.2.2.2.2,← he]
    group

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReflectedRootLine

section SourceOppositeGram
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

structure OppositeLines (D : BasedDual G B r) where
  v : SimpleIndex D → ℂ → GLPoints m ℂ
  root : ∀ b, RootMap D.target (neutral B) (-b.val) (v b)

def reflectedLines : OppositeLines D :=
  let h (b : SimpleIndex D) := reflected_root (pinned_positive (C := C) b)
    (D.hasDualCoroot b.val b.property).choose_spec
  ⟨fun b => reflectedLine (h b).choose (C.pin b.val),fun b => (h b).choose_spec.2⟩

variable (V : OppositeLines D) (P : GLPoints m ℂ) (c : SimpleIndex D → ℂˣ)

def GramEquations : Prop :=
  (∀ i : Fin r, D.target.t (Pi.mulSingle i rotation) ∈ isometries P.val) ∧
  ∀ b : SimpleIndex D, star (C.pin b.val 1).val * P.val = P.val * (V.v b (c b)).val

theorem gram_line_one (h : GramEquations C V P c) (b : SimpleIndex D) :
    adjRoot P (C.pin b.val) 1 = V.v b (c b) := by
  have e := adjRoot_eq P (C.pin b.val) 1
  rw [star_one,h.2 b] at e
  exact mul_left_cancel (a := P) (Units.ext e.symm)

theorem gram_line_all (h : GramEquations C V P c) (b : SimpleIndex D) (z : ℂ) :
    adjRoot P (C.pin b.val) z = V.v b (z * c b) := by
  have hv := V.root b
  have hu := pinned_positive (C := C) b
  by_cases hz : z = 0
  · simp [hz,adjRoot,hu.2.1,hv.2.1]
  obtain ⟨t,e⟩ := weight_onto hv.1 (Units.mk0 z hz)
  have k := adjRoot_weight P hu h.1 t 1
  rw [gram_line_one C V P c h,hv.2.2.2.2.2.2,e,Units.val_mk0,mul_one] at k
  exact k.symm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOppositeGram

section SourceOppositeRange
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

variable (V : OppositeLines D) (P : GLPoints m ℂ) (c : SimpleIndex D → ℂˣ)

def pinLower : Subgroup (GLPoints m ℂ) :=
  Subgroup.closure {x | ∃ (b : SimpleIndex D) (z : ℂ), V.v b z = x}

theorem gram_range (h : GramEquations C V P c) (x : GLPoints m ℂ) :
    x ∈ pinLower V ↔ ∃ a ∈ pinUpper C, gramAdj P a = x := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨b,z,rfl⟩ := hy
      let w := z / (c b : ℂ)
      refine ⟨C.pin b.val (star w),Subgroup.subset_closure ⟨b,star w,rfl⟩,?_⟩
      change adjRoot P (C.pin b.val) w = _
      rw [gram_line_all C V P c h,show w * (c b : ℂ) = z from div_mul_cancel₀ _ (c b).ne_zero]
    | one => exact ⟨1,(pinUpper C).one_mem,by simp [gramAdj]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,ha,rfl⟩ := hx
      obtain ⟨b,hb,rfl⟩ := hy
      exact ⟨b*a,(pinUpper C).mul_mem hb ha,gramAdj_mul P b a⟩
    | inv x _ hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      exact ⟨a⁻¹,(pinUpper C).inv_mem ha,gramAdj_inv P a⟩
  · rintro ⟨a,ha,rfl⟩
    induction ha using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨b,z,rfl⟩ := hy
      have e := gram_line_all C V P c h b (star z)
      unfold adjRoot at e
      rw [star_star] at e
      exact Subgroup.subset_closure ⟨b,_,e.symm⟩
    | one => simp [gramAdj]
    | mul x y _ _ hx hy => rw [gramAdj_mul]; exact (pinLower V).mul_mem hy hx
    | inv x _ hx => rw [gramAdj_inv]; exact (pinLower V).inv_mem hx

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOppositeRange

section SourceOppositeCell
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

variable (V : OppositeLines D)

def RootCell : Prop :=
  ∃ p : Reg m ℂ, (∃ y ∈ neutral B, MvPolynomial.eval (entriesInv y) p ≠ 0) ∧
    ∀ x ∈ neutral B, MvPolynomial.eval (entriesInv x) p ≠ 0 →
      ∃ a ∈ pinLower V, ∃ t, ∃ b ∈ pinUpper C, x = a * D.target.t t * b

def rootOpenPin (P : GLPoints m ℂ) (c : SimpleIndex D → ℂˣ)
    (hp : P.val.PosDef) (h : GramEquations C V P c) (hc : RootCell C V) : OpenPin C where
  P := P
  positive := hp
  torus := h.1
  inside := fun b => by
    rw [gram_line_one C V P c h]
    exact (V.root b).2.2.2.1 _
  cell := by
    obtain ⟨p,hp',hf⟩ := hc
    refine ⟨p,hp',?_⟩
    intro x hx e
    obtain ⟨a,ha,t,b,hb,rfl⟩ := hf x hx e
    obtain ⟨y,hy,rfl⟩ := (gram_range C V P c h a).mp ha
    exact ⟨y,hy,t,b,hb,rfl⟩

theorem open_pin_iff_gram : Nonempty (OpenPin C) ↔
    ∃ W : OppositeLines D, RootCell C W ∧ ∃ P : GLPoints m ℂ, P.val.PosDef ∧
      ∃ c, GramEquations C W P c := by
  constructor
  · rintro ⟨A⟩
    let W : OppositeLines D := ⟨fun b => adjRoot A.P (C.pin b.val),
      fun b => adjRoot_map A.P (pinned_positive (C := C) b) A.torus (A.inside b)⟩
    have h : GramEquations C W A.P 1 := by
      refine ⟨A.torus,?_⟩
      intro b
      simpa only [star_one,Pi.one_apply,Units.val_one,W] using adjRoot_eq A.P (C.pin b.val) 1
    refine ⟨W,?_,A.P,A.positive,1,h⟩
    obtain ⟨p,hp,hc⟩ := A.cell
    refine ⟨p,hp,?_⟩
    intro x hx e
    obtain ⟨y,hy,t,b,hb,rfl⟩ := hc x hx e
    exact ⟨_,(gram_range C W A.P 1 h _).mpr ⟨y,hy,rfl⟩,t,b,hb,rfl⟩
  · rintro ⟨W,hc,P,hp,c,h⟩
    exact ⟨rootOpenPin C W P c hp h hc⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOppositeCell

section SourcePhaseSeparation
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix hiding zpow_sub
open scoped ComplexOrder
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

def Phase (t : SplitPoints r ℂ) : Prop := ∀ a : Weight r, ‖(wtEval a t : ℂ)‖ = 1

theorem phase_sep (a b : Weight r) (h : a ≠ b) :
    ∃ t : SplitPoints r ℂ, Phase t ∧ star (wtEval a t : ℂ) * (wtEval b t : ℂ) = -1 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr h.symm)
  change (b-a) i ≠ 0 at hi
  obtain ⟨u,hu⟩ := unit_power ((b-a) i) hi (-1)
  have hu' : ‖(u : ℂ)‖ = 1 := by
    have e : (u : ℂ) ^ ((b-a) i) = -1 := by
      simpa using congrArg (fun x : ℂˣ => (x : ℂ)) hu
    have e' := congrArg (fun x : ℂ => ‖x‖) e
    simp only [norm_zpow,norm_neg,norm_one] at e'
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Int.natAbs_pos.mpr hi).ne').mp
    rcases le_total ((b-a) i) 0 with l|l
    · rw [zpow_eq_inv_pow_natAbs _ l,inv_pow,inv_eq_one] at e'
      exact e'
    · rw [← zpow_natCast,Int.natCast_natAbs,abs_of_nonneg l,e']
  let t := lattice u (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
  have k (d : Weight r) : wtEval d t = u ^ d i := by
    simp [wtEval,t,lattice,Pi.single_apply,apply_ite]
  have p : Phase t := by
    intro d
    rw [k]
    simp [norm_zpow,hu']
  refine ⟨t,p,?_⟩
  rw [Complex.star_def,← Complex.inv_eq_conj (p a),k,k,mul_comm]
  rw [Pi.sub_apply,zpow_sub] at hu
  simpa using congrArg (fun x : ℂˣ => (x : ℂ)) hu

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePhaseSeparation

section SourcePhaseBlock
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable (A : TorusCoefficients T)

theorem TorusCoefficients.left_eigen (t : SplitPoints r ℂ) (i j : Fin m)
    (a : Weight r) (ha : a ∈ A.support) :
    ((T.t t).val * A.coeff a) i j = A.coeff a i j * weightCharacter ℂ a t := by
  let f := fun b : Weight r => ((T.t t).val * A.coeff b) i j -
    A.coeff b i j * weightCharacter ℂ b t
  have hi := (linearIndependent_monoidHom (SplitPoints r ℂ) ℂ).comp _
    (character_injective (r := r))
  apply sub_eq_zero.mp
  refine linearIndependent_iff'.mp hi A.support f ?_ a ha
  funext s
  simp only [Finset.sum_apply,Function.comp_apply,Pi.smul_apply,smul_eq_mul,
    Pi.zero_apply,f,sub_mul,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  calc
    _ = (T.t t * T.t s).val i j := by
      simp only [Units.val_mul,Matrix.mul_apply,A.expand s,Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro b _
      ring
    _ = _ := by rw [← map_mul,A.expand]; simp only [map_mul,mul_assoc]

def blockForm (P X Y : Square m) := Xᴴ * P * Y

theorem TorusCoefficients.block_phase (P : Square m) (a b : ↥A.support) (t : SplitPoints r ℂ) :
    blockForm ((T.t t).valᴴ * P * (T.t t).val) (A.coeff a) (A.coeff b) =
      (star (wtEval a.val t : ℂ) * (wtEval b.val t : ℂ)) •
        blockForm P (A.coeff a) (A.coeff b) := by
  have e (w : ↥A.support) :
      (T.t t).val * A.coeff w = (wtEval w.val t : ℂ) • A.coeff w := by
    ext i j
    exact (A.left_eigen t i j w w.property).trans (mul_comm _ _)
  unfold blockForm
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← conjTranspose_mul,Matrix.mul_assoc _ (T.t t).val,
    e,e,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePhaseBlock

section SourcePhaseElimination
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable (A : TorusCoefficients T)

theorem TorusCoefficients.kill_blocks (S : Square m → Prop) (hs : ∃ P, S P)
    (hadd : ∀ P t, S P → Phase t → S (P + (T.t t).valᴴ * P * (T.t t).val))
    (I : Finset (↥A.support × ↥A.support)) :
    ∃ P, S P ∧ ∀ p ∈ I, p.1 ≠ p.2 → blockForm P (A.coeff p.1) (A.coeff p.2) = 0 := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨P,h⟩ := hs
    exact ⟨P,h,by simp⟩
  | @insert p I _ ih =>
    obtain ⟨P,hP,h⟩ := ih
    by_cases e : p.1 = p.2
    · refine ⟨P,hP,?_⟩
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl|h'
      · exact fun hn => (hn e).elim
      · exact h q h'
    obtain ⟨t,ht,he⟩ := phase_sep p.1.val p.2.val (fun eq => e (Subtype.ext eq))
    refine ⟨_,hadd P t hP ht,?_⟩
    intro q hq hn
    have hsum (X Y M : Square m) : blockForm (P+M) X Y = blockForm P X Y + blockForm M X Y := by
      simp only [blockForm,Matrix.mul_add,Matrix.add_mul]
    rw [hsum,A.block_phase]
    rcases Finset.mem_insert.mp hq with rfl|h'
    · rw [he]; simp
    · simp [h q h' hn]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePhaseElimination

section SourcePhaseFixed
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}

variable (A : TorusCoefficients T)

theorem TorusCoefficients.block_ext (P Q : Square m)
    (h : ∀ a b : ↥A.support, blockForm P (A.coeff a) (A.coeff b) =
      blockForm Q (A.coeff a) (A.coeff b)) : P = Q := by
  have e : (∑ a : ↥A.support, A.coeff a) = 1 := by
    ext i j
    rw [Matrix.sum_apply,← A.total,← Finset.sum_attach A.support]
    rfl
  calc
    P = (∑ a : ↥A.support, A.coeff a)ᴴ * P * (∑ a : ↥A.support, A.coeff a) := by rw [e]; simp
    _ = (∑ a : ↥A.support, A.coeff a)ᴴ * Q * (∑ a : ↥A.support, A.coeff a) := by
      rw [conjTranspose_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => h a b
    _ = Q := by rw [e]; simp

theorem phase_fixed (T : TorusChart r J) (S : Square m → Prop) (hs : ∃ P, S P)
    (hadd : ∀ P t, S P → Phase t → S (P + (T.t t).valᴴ * P * (T.t t).val)) :
    ∃ P, S P ∧ ∀ t, Phase t → T.t t ∈ isometries P := by
  let A := torusCoefficients T
  obtain ⟨P,hP,h⟩ := A.kill_blocks S hs hadd Finset.univ
  refine ⟨P,hP,?_⟩
  intro t ht
  apply A.block_ext
  intro a b
  rw [star_eq_conjTranspose,A.block_phase]
  by_cases e : a = b
  · subst b
    rw [Complex.star_def,← Complex.inv_eq_conj (ht _),inv_mul_cancel₀ (wtEval a.val t).ne_zero,one_smul]
  · rw [h (a,b) (Finset.mem_univ _) e,smul_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePhaseFixed

section SourcePhaseLine
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Polynomial
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b a : Weight r} {u : ℂ → GLPoints m ℂ}

variable {v : ℂ → GLPoints m ℂ} (H : Square m) (c : ℂ)

theorem line_natural (hu : RootMap T J b u) (hv : RootMap T J (-b) v)
    (he : star (u 1).val * H = H * (v c).val) (n : ℕ) :
    star (u n).val * H = H * (v ((n : ℂ)*c)).val := by
  induction n with
  | zero => simp [hu.2.1,hv.2.1]
  | succ n ih =>
    rw [Nat.cast_succ,hu.2.2.1,Units.val_mul,star_mul,mul_assoc,ih,← mul_assoc,he, add_mul,
      one_mul,add_comm ((n : ℂ)*c),hv.2.2.1,Units.val_mul,mul_assoc]

theorem line_extend (hu : RootMap T J b u) (hv : RootMap T J (-b) v)
    (he : star (u 1).val * H = H * (v c).val) (x : ℂ) :
    star (u x).val * H = H * (v (star x * c)).val := by
  choose p h using hu.2.2.2.2.1
  choose q k using hv.2.2.2.2.1
  apply Matrix.ext
  intro i j
  let f := ∑ l, (p l i).map (starRingEnd ℂ) * C (H l j)
  let g := ∑ l, C (H i l) * (q l j).comp (X * C c)
  have hf (z : ℂ) : (star (u z).val * H) i j = f.eval (star z) := by
    simp [f,Matrix.mul_apply,h,eval_finsetSum]
  have hg (z : ℂ) : (H * (v (z*c)).val) i j = g.eval z := by
    simp [g,Matrix.mul_apply,k,eval_finsetSum,eval_comp,mul_comm c z]
  have e : f = g := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n,rfl⟩
    change f.eval (n : ℂ) = g.eval (n : ℂ)
    simpa only [hf,hg,star_natCast] using
      congrArg (fun M : Square m => M i j) (line_natural H c hu hv he n)
  rw [hf,hg,e]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePhaseLine

section SourcePhaseTransport
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Polynomial
variable {m r : ℕ} {J : Subgroup (GLPoints m ℂ)}
  {T : TorusChart r J} {b a : Weight r} {u : ℂ → GLPoints m ℂ}

variable {v : ℂ → GLPoints m ℂ} (H : Square m) (c : ℂ)

theorem line_phase (hu : RootMap T J b u) (hv : RootMap T J (-b) v)
    (he : star (u 1).val * H = H * (v c).val) (t : SplitPoints r ℂ) (ht : Phase t) :
    star (u 1).val * ((T.t t).valᴴ * H * (T.t t).val) =
      ((T.t t).valᴴ * H * (T.t t).val) * (v c).val := by
  have k := hu.2.2.2.2.2.2 t 1
  rw [mul_one] at k
  have f : (T.t t).val * (u 1).val = (u (wtEval b t)).val * (T.t t).val :=
    congrArg Units.val (mul_inv_eq_iff_eq_mul.mp k)
  have g : (T.t t).val * (v c).val = (v ((wtEval (-b) t : ℂ)*c)).val * (T.t t).val :=
    congrArg Units.val (mul_inv_eq_iff_eq_mul.mp (hv.2.2.2.2.2.2 t c))
  have e := line_extend H c hu hv he (wtEval b t)
  rw [show star (wtEval b t : ℂ) = (wtEval (-b) t : ℂ) by
    rw [Complex.star_def,← Complex.inv_eq_conj (ht _)]
    simp [wtEval,Finset.prod_inv_distrib]] at e
  rw [← star_eq_conjTranspose,← mul_assoc,← mul_assoc,← star_mul,f,star_mul,
    mul_assoc _ (star _),e]
  simp only [mul_assoc,g]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePhaseTransport

section SourceRootMetric
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

variable (V : OppositeLines D) (c : SimpleIndex D → ℂˣ)

def RootMetric (H : Square m) : Prop :=
  H.PosDef ∧ ∀ b : SimpleIndex D, star (C.pin b.val 1).val * H = H * (V.v b (c b)).val

theorem root_metric_average (H : Square m) (h : RootMetric C V c H) :
    ∃ P : GLPoints m ℂ, P.val.PosDef ∧ GramEquations C V P c := by
  have hadd (Q : Square m) (t : SplitPoints r ℂ) (hq : RootMetric C V c Q) (ht : Phase t) :
      RootMetric C V c (Q + (D.target.t t).valᴴ * Q * (D.target.t t).val) := by
    constructor
    · apply hq.1.add
      apply hq.1.conjTranspose_mul_mul_same
      intro x y e
      simpa [Matrix.mulVec_mulVec] using congrArg (fun z => ((D.target.t t)⁻¹).val *ᵥ z) e
    · intro b
      rw [Matrix.mul_add,Matrix.add_mul,hq.2 b,
        line_phase Q (c b) (pinned_positive (C := C) b) (V.root b) (hq.2 b) t ht]
  obtain ⟨Q,hq,ht⟩ := phase_fixed D.target (RootMetric C V c) ⟨H,h⟩ hadd
  obtain ⟨P,rfl⟩ := hq.1.isUnit
  refine ⟨P,hq.1,?_,hq.2⟩
  intro i
  apply ht
  intro a
  have he : (Pi.mulSingle i rotation : SplitPoints r ℂ) =
      lattice rotation (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) := by
    funext j
    by_cases e : j = i <;> simp [lattice,e]
  rw [he]
  exact rotation_weight a _

theorem open_pin_iff_metric : Nonempty (OpenPin C) ↔
    ∃ W : OppositeLines D, RootCell C W ∧ ∃ d H, RootMetric C W d H := by
  rw [open_pin_iff_gram]
  constructor
  · rintro ⟨W,hc,P,hp,d,h⟩
    exact ⟨W,hc,d,P.val,hp,h.2⟩
  · rintro ⟨W,hc,d,H,h⟩
    obtain ⟨P,hp,hg⟩ := root_metric_average C W d H h
    exact ⟨W,hc,P,hp,d,hg⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootMetric

section SourceOppositeDerivative
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow

theorem opposite_derivative {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (Y E N : Module.End ℂ V) (hne : E ≠ 0)
    (h : ∀ z, ∃ c : ℂˣ, conjMap (exponentialUnit Y z) E = (c : ℂ) • E ∧
      conjMap (exponentialUnit Y z) N = (↑c⁻¹ : ℂ) • N)
    (d : ℂ) (hd : Y * E - E * Y = d • E) :
    Y * N - N * Y = (-d) • N := by
  obtain ⟨l,hl⟩ := not_forall.mp (mt (Module.forall_dual_apply_eq_zero_iff ℂ E).mp hne)
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro k
  have e : (fun z => l (conjMap (exponentialUnit Y z) E) * k (conjMap (exponentialUnit Y z) N)) =
      fun _ => l E * k N := by
    funext z
    obtain ⟨c,a,b⟩ := h z
    rw [a,b,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_mul_mul_comm,Units.mul_inv,one_mul]
  have a := ((conjugation_velocity Y E) l).mul ((conjugation_velocity Y N) k)
  have q := a.unique (e.symm ▸ (hasDerivAt_const (0 : ℂ) (l E * k N)))
  have z : exponentialUnit Y 0 = 1 := Units.ext (expLine_zero Y)
  have u (X : Module.End ℂ V) : conjMap (exponentialUnit Y 0) X = X := by
    rw [z]
    change (1 : Module.End ℂ V) * X * ((1 : (Module.End ℂ V)ˣ)⁻¹).val = X
    simp
  simp only [u,hd,map_smul,smul_eq_mul] at q
  rw [map_sub,map_smul,smul_eq_mul]
  apply mul_left_cancel₀ hl
  linear_combination q

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOppositeDerivative

section SourceOppositeWeight
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

theorem opposite_bracket_weight (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v) (hw : RootMap T (neutral B) (-b) w)
    (d : ℂ) (hd : let Y := velocity u * velocity v - velocity v * velocity u
                  Y * velocity u - velocity u * Y = d • velocity u) :
    let Y := velocity u * velocity v - velocity v * velocity u
    Y * velocity w - velocity w * Y = (-d) • velocity w := by
  dsimp only at hd ⊢
  apply Matrix.toLinAlgEquiv'.injective
  simp only [map_sub,map_mul,map_smul]
  apply opposite_derivative
  · exact (map_ne_zero_iff _ Matrix.toLinAlgEquiv'.injective).mpr (velocity_nonzero hu)
  · intro z
    obtain ⟨t,e⟩ := exp_in_torus (pair_tangent hu hv) (fixed_bracket hu hv) z
    refine ⟨wtEval b t,?_,?_⟩
    · rw [← e]
      exact lin_weight hu t
    · rw [← e]
      simpa only [show wtEval (-b) t = (wtEval b t)⁻¹ by simp [wtEval,Finset.prod_inv_distrib]]
        using lin_weight hw t
  · simpa only [map_sub,map_mul,map_smul] using congrArg Matrix.toLinAlgEquiv' hd

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceOppositeWeight

section SourceRootTraceScale
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

theorem root_trace_scale (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v)
    (ht : LinearMap.trace ℂ _ (lin (velocity u) * lin (velocity v)) ≠ 0) :
    ∃ d : ℂ, d ≠ 0 ∧
      let Y := velocity u * velocity v - velocity v * velocity u
      Y * velocity u - velocity u * Y = d • velocity u := by
  obtain ⟨d,hd⟩ := root_bracket_line hu hv
  refine ⟨d,?_,hd⟩
  rintro rfl
  rw [zero_smul,sub_eq_zero] at hd
  apply ht
  apply Conjectures.GeneralizedRamanujan.NilpotentDoubleTrace
  · exact (velocity_nilpotent hu).map (Matrix.toLinAlgEquiv' (R := ℂ))
  · simpa only [map_mul,map_sub] using congrArg Matrix.toLinAlgEquiv' hd.symm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootTraceScale

section SourceRootSlTriple
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

theorem root_sl2 (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v)
    (scale : ∃ d : ℂ, d ≠ 0 ∧
      let Y := velocity u * velocity v - velocity v * velocity u
      Y * velocity u - velocity u * Y = d • velocity u) :
    ∃ a : ℂ, IsSl2Triple ⁅velocity u, a • velocity v⁆ (velocity u) (a • velocity v) ∧
      ∀ w, RootMap T (neutral B) (-b) w →
        ⁅⁅velocity u, a • velocity v⁆, velocity w⁆ = (-2 : ℂ) • velocity w := by
  obtain ⟨d,hn,hd⟩ := scale
  let a := 2 / d
  have ha : a * d = 2 := div_mul_cancel₀ _ hn
  have he : ⁅⁅velocity u, a • velocity v⁆, velocity u⁆ = (2 : ℂ) • velocity u := by
    rw [lie_smul,smul_lie,LieRing.of_associative_ring_bracket,
      LieRing.of_associative_ring_bracket,hd,smul_smul,ha]
  have hw (w) (h : RootMap T (neutral B) (-b) w) :
      ⁅⁅velocity u, a • velocity v⁆, velocity w⁆ = (-2 : ℂ) • velocity w := by
    rw [lie_smul,smul_lie,LieRing.of_associative_ring_bracket,
      LieRing.of_associative_ring_bracket,opposite_bracket_weight hu hv h d hd,smul_smul,mul_neg,ha]
  refine ⟨a,⟨?_,rfl,by rw [he,two_smul,two_smul],?_⟩,hw⟩
  · intro e
    rw [e,zero_lie] at he
    exact (smul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (velocity_nonzero hu)) he.symm
  · rw [lie_smul,hw v hv,neg_smul,two_smul,two_smul,smul_neg,smul_add]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootSlTriple

section SourceTraceUniqueVelocity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

def OppositeCriterion : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [Module.Finite ℂ L] (h e f : L),
    IsSl2Triple h e f → ∀ (x : L) (c : ℂ), ⁅h, x⁆ = (-2 : ℂ) • x →
    (x = c • f ↔ ⁅e, ⁅e, x⁆⁆ = (-2 * c : ℂ) • e)

theorem scale_unique_velocity (crit : OppositeCriterion) (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v) (hw : RootMap T (neutral B) (-b) w)
    (scale : ∃ d : ℂ, d ≠ 0 ∧
      let Y := velocity u * velocity v - velocity v * velocity u
      Y * velocity u - velocity u * Y = d • velocity u) :
    ∃ a : ℂˣ, velocity w = (a : ℂ) • velocity v := by
  obtain ⟨k,hk,he⟩ := root_sl2 hu hv scale
  obtain ⟨c,hc⟩ := root_bracket_line hu hw
  have e : velocity w = (c/2) • k • velocity v := by
    apply (crit _ _ _ _ hk _ _ (he w hw)).mpr
    rw [← lie_skew,LieRing.of_associative_ring_bracket,LieRing.of_associative_ring_bracket,
      hc,show -2 * (c / 2) = -c by ring,neg_smul]
  rw [smul_smul] at e
  have hn : c/2*k ≠ 0 := by
    intro h
    rw [h,zero_smul] at e
    exact velocity_nonzero hw e
  exact ⟨Units.mk0 _ hn,e⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceTraceUniqueVelocity

section SourceRootLineUnique
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

open scoped Matrix.Norms.Operator
theorem line_derivative_right (hu : RootMap T (neutral B) b u) (t : ℂ) :
    HasDerivAt (fun z => (u z).val) ((u t).val * velocity u) t := by
  have a := (show HasDerivAt (fun z => (u z).val) (velocity u) (t-t) by
    simpa using velocity_deriv hu).comp_sub_const t t
  have e (x : ℂ) : (u t).val * (u (x-t)).val = (u x).val := by
    rw [← Units.val_mul,← hu.2.2.1,add_sub_cancel]
  simpa only [e] using! a.const_mul (u t).val

theorem line_derivative_left (hu : RootMap T (neutral B) b u) (t : ℂ) :
    HasDerivAt (fun z => (u z).val) (velocity u * (u t).val) t := by
  have a := (show HasDerivAt (fun z => (u z).val) (velocity u) (t-t) by
    simpa using velocity_deriv hu).comp_sub_const t t
  have e (x : ℂ) : (u (x-t)).val * (u t).val = (u x).val := by
    rw [← Units.val_mul,← hu.2.2.1,sub_add_cancel]
  simpa only [e] using! a.mul_const (u t).val

theorem line_unique (hv : RootMap T (neutral B) b v) (hw : RootMap T (neutral B) b w)
    (a : ℂ) (e : velocity w = a • velocity v) (z : ℂ) : w z = v (a*z) := by
  let f := fun x : ℂ => (w x).val * (v (-a*x)).val
  have hd (x : ℂ) : HasDerivAt f 0 x := by
    have h := (line_derivative_left hv (-a*x)).scomp x ((hasDerivAt_id' x).const_mul (-a))
    have k := (line_derivative_right hw x).mul h
    simpa only [f,Function.comp_def,Pi.mul_def,e,mul_one,neg_smul,mul_neg,
      mul_smul_comm,smul_mul_assoc,mul_assoc,add_neg_cancel] using! k
  have eq := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) z 0
  have he : w z * v (-a*z) = 1 := Units.ext (by simpa [f,hw.2.1,hv.2.1] using eq)
  apply mul_right_cancel (b := v (-a*z))
  rw [he,← hv.2.2.1,neg_mul,add_neg_cancel,hv.2.1]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRootLineUnique

section SourceAdjointLineUnique
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

open scoped ComplexOrder

theorem trace_line_unique (crit : OppositeCriterion) (hu : RootMap T (neutral B) b u)
    (hv : RootMap T (neutral B) (-b) v) (hw : RootMap T (neutral B) (-b) w)
    (ht : LinearMap.trace ℂ _ (lin (velocity u) * lin (velocity v)) ≠ 0) :
    ∃ a : ℂˣ, ∀ z, w z = v ((a : ℂ)*z) := by
  obtain ⟨a,e⟩ := scale_unique_velocity crit hu hv hw (root_trace_scale hu hv ht)
  exact ⟨a,line_unique hv hw _ e⟩

theorem adjoint_line_unique (crit : OppositeCriterion) (hu : RootMap T (neutral B) b u)
    (P : GLPoints m ℂ) (hp : P.val.PosDef)
    (hv : RootMap T (neutral B) (-b) (adjRoot P u)) (hw : RootMap T (neutral B) (-b) w) :
    ∃ a : ℂˣ, ∀ z, w z = adjRoot P u ((a : ℂ)*z) := by
  obtain ⟨Q,e⟩ := gram_basis hp
  have he := adjRoot_pair P hu hv
  rw [e] at he
  obtain ⟨d,hd⟩ := root_bracket_line hu hv
  have pos : PositiveCoefficient := Conjectures.GeneralizedRamanujan.AdjointBracketPositive
  obtain ⟨x,hx,rfl⟩ := pos m Q _ _ d (velocity_nonzero hu) (velocity_nilpotent hu) he hd
  obtain ⟨a,ha⟩ := scale_unique_velocity crit hu hv hw ⟨(x : ℂ),by exact_mod_cast hx.ne',hd⟩
  exact ⟨a,line_unique hv hw _ ha⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceAdjointLineUnique

section SourceFixedOpposite
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

theorem pin_gram_any (crit : OppositeCriterion) (A : OpenPin C) (W : OppositeLines D) :
    ∃ c, GramEquations C W A.P c := by
  have e (b : SimpleIndex D) := adjoint_line_unique crit (pinned_positive (C := C) b) A.P
    A.positive (adjRoot_map A.P (pinned_positive (C := C) b) A.torus (A.inside b)) (W.root b)
  choose a ha using e
  refine ⟨fun b => (a b)⁻¹,A.torus,?_⟩
  intro b
  rw [ha b,Units.mul_inv]
  simpa only [star_one] using adjRoot_eq A.P (C.pin b.val) 1

theorem pin_cell_any (crit : OppositeCriterion) (A : OpenPin C) (W : OppositeLines D) :
    RootCell C W := by
  obtain ⟨c,h⟩ := pin_gram_any C crit A W
  obtain ⟨p,hp,hc⟩ := A.cell
  refine ⟨p,hp,?_⟩
  intro x hx e
  obtain ⟨y,hy,t,b,hb,rfl⟩ := hc x hx e
  exact ⟨_,(gram_range C W A.P c h _).mpr ⟨y,hy,rfl⟩,t,b,hb,rfl⟩

theorem open_pin_fixed (crit : OppositeCriterion) (W : OppositeLines D) :
    Nonempty (OpenPin C) ↔ RootCell C W ∧ ∃ d H, RootMetric C W d H := by
  constructor
  · rintro ⟨A⟩
    obtain ⟨c,h⟩ := pin_gram_any C crit A W
    exact ⟨pin_cell_any C crit A W,c,A.P.val,A.positive,h.2⟩
  · exact fun h => (open_pin_iff_metric C).mpr ⟨W,h⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceFixedOpposite

section SourceReflectedCommunity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

theorem community_criterion : OppositeCriterion :=
  Conjectures.GeneralizedRamanujan.OppositeLineRigidity

theorem reflected_open_pin : Nonempty (OpenPin C) ↔
    RootCell C (reflectedLines C) ∧ ∃ d H, RootMetric C (reflectedLines C) d H :=
  open_pin_fixed C community_criterion (reflectedLines C)

theorem trace_unique_line {u v w : ℂ → GLPoints m ℂ} {b : Weight r}
    (hu : RootMap D.target (neutral B) b u)
    (hv : RootMap D.target (neutral B) (-b) v) (hw : RootMap D.target (neutral B) (-b) w)
    (ht : LinearMap.trace ℂ _ (lin (velocity u) * lin (velocity v)) ≠ 0) :
    ∃ a : ℂˣ, ∀ z, w z = v ((a : ℂ)*z) :=
  trace_line_unique community_criterion hu hv hw ht

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReflectedCommunity

section SourceSeparateRootChoices
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

def MetricExists (W : OppositeLines D) := ∃ d H, RootMetric C W d H

theorem metric_transfer (W V : OppositeLines D) (h : MetricExists C W) : MetricExists C V := by
  obtain ⟨d,H,h⟩ := h
  obtain ⟨P,hp,he⟩ := root_metric_average C W d H h
  have hv (b : SimpleIndex D) := pinned_positive (C := C) b
  have ha (b : SimpleIndex D) : RootMap D.target (neutral B) (-b.val) (adjRoot P (C.pin b.val)) := by
    apply adjRoot_map P (hv b) he.1
    rw [gram_line_one C W P d he]
    exact (W.root b).2.2.2.1 _
  choose a e using fun b => adjoint_line_unique community_criterion (hv b) P hp (ha b) (V.root b)
  refine ⟨fun b => (a b)⁻¹,P.val,hp,?_⟩
  intro b
  rw [e b,Units.mul_inv]
  simpa only [star_one] using adjRoot_eq P (C.pin b.val) 1

theorem separate_open_pin : Nonempty (OpenPin C) ↔
    (∃ W : OppositeLines D, RootCell C W) ∧ ∃ V, MetricExists C V := by
  constructor
  · intro h
    obtain ⟨W,hc,hm⟩ := (open_pin_iff_metric C).mp h
    exact ⟨⟨W,hc⟩,W,hm⟩
  · rintro ⟨⟨W,hc⟩,V,hm⟩
    exact (open_pin_fixed C community_criterion W).mpr ⟨hc,metric_transfer C V W hm⟩

def separatePin (cell : ∃ W, RootCell C W) (metric : ∃ V, MetricExists C V) : OpenPin C :=
  Classical.choice ((separate_open_pin C).mpr ⟨cell,metric⟩)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSeparateRootChoices

section SourcePositiveLineUnique
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration PolynomialFlow
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v w : ℂ → GLPoints m ℂ}

open scoped ComplexOrder

theorem adjRoot_involution (P : GLPoints m ℂ) (hp : P.val.PosDef) (u : ℂ → GLPoints m ℂ) :
    adjRoot P (adjRoot P u) = u := by
  have hs : star P = P := Units.ext hp.isHermitian
  funext z
  unfold adjRoot
  rw [star_star,star_mul,star_mul,star_star,star_inv,hs]
  group

theorem positive_line_unique (hu : RootMap T (neutral B) b u)
    (P : GLPoints m ℂ) (hp : P.val.PosDef)
    (hv : RootMap T (neutral B) (-b) (adjRoot P u)) (hw : RootMap T (neutral B) b w) :
    ∃ a : ℂˣ, ∀ z, w z = u ((a : ℂ)*z) := by
  have h : RootMap T (neutral B) (- -b) (adjRoot P (adjRoot P u)) := by
    rw [neg_neg,adjRoot_involution P hp]
    exact hu
  have k := adjoint_line_unique community_criterion hv P hp h (w := w) (by rwa [neg_neg])
  rwa [adjRoot_involution P hp] at k

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePositiveLineUnique

section SourcePinGenerates
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

theorem pin_generates (P : GLPoints m ℂ) (hp : P.val.PosDef)
    (hv : ∀ b : SimpleIndex D, RootMap D.target (neutral B) (-b.val) (adjRoot P (C.pin b.val)))
    (L : Subgroup (GLPoints m ℂ)) (ht : D.target.t.range ≤ L)
    (hu : ∀ b : SimpleIndex D, C.pin b.val 1 ∈ L)
    (ha : ∀ b : SimpleIndex D, adjRoot P (C.pin b.val) 1 ∈ L) :
    Subgroup.closure D.simpleGenerators ≤ L := by
  rw [Subgroup.closure_le]
  rintro _ (h|⟨b,w,z,hb,h,rfl⟩)
  · exact ht h
  let i : SimpleIndex D := ⟨b,hb⟩
  have k := pinned_positive (C := C) i
  rcases h with h|h
  · obtain ⟨a,e⟩ := positive_line_unique k P hp (hv i) h
    rw [e]
    exact root_line k (fun t => ht ⟨t,rfl⟩) ⟨1,one_ne_zero,hu i⟩ _
  · obtain ⟨a,e⟩ := adjoint_line_unique community_criterion k P hp (hv i) h
    rw [e]
    exact root_line (hv i) (fun t => ht ⟨t,rfl⟩) ⟨1,one_ne_zero,ha i⟩ _

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePinGenerates

section SourceGeneratedPin
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

def generatedPin (hg : neutral B ≤ Subgroup.closure D.simpleGenerators)
    (hm : ∃ W, MetricExists C W) : CompactPin C := by
  let W := hm.choose
  let d := hm.choose_spec.choose
  let H := hm.choose_spec.choose_spec.choose
  have h : RootMetric C W d H := hm.choose_spec.choose_spec.choose_spec
  let q := root_metric_average C W d H h
  let P := q.choose
  have hp : P.val.PosDef := q.choose_spec.1
  have e : GramEquations C W P d := q.choose_spec.2
  have ha (b : SimpleIndex D) : adjRoot P (C.pin b.val) 1 ∈ neutral B := by
    rw [gram_line_one C W P d e]
    exact (W.root b).2.2.2.1 _
  exact ⟨P,hp,e.1,ha,fun L ht hu hv => hg.trans (pin_generates C P hp
    (fun b => adjRoot_map P (pinned_positive (C := C) b) e.1 (ha b)) L ht hu hv)⟩

theorem compact_pin_iff : Nonempty (CompactPin C) ↔
    neutral B ≤ Subgroup.closure D.simpleGenerators ∧ ∃ W, MetricExists C W := by
  constructor
  · rintro ⟨A⟩
    let W : OppositeLines D := ⟨fun b => adjRoot A.P (C.pin b.val),A.lower⟩
    refine ⟨A.hgen,W,1,A.P.val,A.positive,?_⟩
    intro b
    simpa only [star_one,Pi.one_apply,Units.val_one,W] using adjRoot_eq A.P (C.pin b.val) 1
  · exact fun h => ⟨generatedPin C h.1 h.2⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceGeneratedPin

section SourceSimpleWord
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

inductive SimpleWord (D : BasedDual G B r) (S : Type) [CommRing S] [Algebra ℂ S]
    : (Params ℂ S → GLPoints m ℂ) → Prop where
  | torus (t : Fin r → Sˣ) : SimpleWord D S (fun g => D.target.t (torusParam t g))
  | root (b : SimpleIndex D) (u : ℂ → GLPoints m ℂ)
      (h : RootMap D.target (neutral B) b.val u ∨ RootMap D.target (neutral B) (-b.val) u)
      (a : S) : SimpleWord D S (fun g => u (g a))
  | mul {u v} : SimpleWord D S u → SimpleWord D S v → SimpleWord D S (fun g => u g * v g)
  | inv {u} : SimpleWord D S u → SimpleWord D S (fun g => (u g)⁻¹)

variable {u : Params ℂ S → GLPoints m ℂ}

theorem SimpleWord.regular (h : SimpleWord D S u) : RegularFamily u := by
  induction h with
  | torus t => exact regular_torus D.target t
  | root b v hv a => exact hv.elim (fun k => regular_root k a) (fun k => regular_root k a)
  | mul _ _ a b => exact regular_mul a b
  | inv _ a => exact regular_inv a

theorem SimpleWord.generated (h : SimpleWord D S u) (g : Params ℂ S) :
    u g ∈ Subgroup.closure D.simpleGenerators := by
  induction h with
  | torus t => exact Subgroup.subset_closure (Or.inl ⟨_,rfl⟩)
  | root b v hv a =>
    exact Subgroup.subset_closure (Or.inr ⟨_,_,g a,b.property,hv,rfl⟩)
  | mul _ _ a b => exact Subgroup.mul_mem _ a b
  | inv _ a => exact Subgroup.inv_mem _ a

theorem simple_inside (D : BasedDual G B r) : Subgroup.closure D.simpleGenerators ≤ neutral B := by
  rw [Subgroup.closure_le]
  rintro _ (h|⟨b,v,z,_,h,rfl⟩)
  · exact D.target.inside h
  · exact h.elim (fun k => k.2.2.2.1 z) (fun k => k.2.2.2.1 z)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSimpleWord

section SourceDenseSimpleWord
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable [IsDomain S] [Algebra.FiniteType ℂ S]

theorem SimpleWord.quotients {u : Params ℂ S → GLPoints m ℂ}
    (h : SimpleWord D S u) (hd : DenseFamily (neutral B) u)
    (x : GLPoints m ℂ) (hx : x ∈ neutral B) : ∃ a b, x = u a * (u b)⁻¹ :=
  dense_family_quotients D.red.2.1 h.regular (fun g => simple_inside D (h.generated g)) hd x hx

def DenseSimpleWord (D : BasedDual G B r) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A) (_ : IsDomain A)
    (_ : Algebra.FiniteType ℂ A) (u : Params ℂ A → GLPoints m ℂ),
    SimpleWord D A u ∧ DenseFamily (neutral B) u

theorem DenseSimpleWord.generates (h : DenseSimpleWord D) :
    neutral B ≤ Subgroup.closure D.simpleGenerators := by
  obtain ⟨A,_,_,_,_,u,hu,hd⟩ := h
  intro x hx
  obtain ⟨a,b,rfl⟩ := hu.quotients hd x hx
  exact Subgroup.mul_mem _ (hu.generated a) (Subgroup.inv_mem _ (hu.generated b))

def densePin (C : PinnedAction D) (h : DenseSimpleWord D) (hm : ∃ W, MetricExists C W) :
    CompactPin C := generatedPin C h.generates hm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceDenseSimpleWord

section SourceWordLaurent
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable {A : Type} [CommRing A] [Algebra ℂ A]

theorem SimpleWord.pull {u : Params ℂ S → GLPoints m ℂ} (h : SimpleWord D S u)
    (i : S →ₐ[ℂ] A) : SimpleWord D A (fun g => u (g.comp i)) := by
  induction h with
  | torus t =>
    have e (g : Params ℂ A) : torusParam t (g.comp i) =
        torusParam (fun j => Units.map i.toMonoidHom (t j)) g := by
      funext j
      apply Units.ext
      rfl
    simp_rw [e]
    exact .torus _
  | root b v hv a => exact .root b v hv (i a)
  | mul _ _ p q => exact .mul p q
  | inv _ p => exact .inv p

open LaurentPolynomial

def laurentIncl : S →ₐ[ℂ] LaurentPolynomial S :=
  { LaurentPolynomial.C with commutes' := fun _ => rfl }

def extendPoint (g : Params ℂ S) (z : ℂˣ) : Params ℂ (LaurentPolynomial S) :=
  { LaurentPolynomial.eval₂ g.toRingHom z with
    commutes' := fun x => by
      exact (LaurentPolynomial.eval₂_C g.toRingHom z (algebraMap ℂ S x)).trans (g.commutes x) }

theorem extend_restrict (g : Params ℂ S) (z : ℂˣ) :
    (extendPoint g z).comp laurentIncl = g := by
  ext a
  exact LaurentPolynomial.eval₂_C g.toRingHom z a

def laurentVar (S : Type) [CommRing S] : (LaurentPolynomial S)ˣ :=
  ⟨T 1,T (-1),by rw [← T_add,add_neg_cancel,T_zero],by rw [← T_add,neg_add_cancel,T_zero]⟩

theorem extend_var (g : Params ℂ S) (z : ℂˣ) :
    extendPoint g z (laurentVar S).val = (z : ℂ) := by
  change LaurentPolynomial.eval₂ g.toRingHom z (T 1) = _
  simpa only [zpow_one] using LaurentPolynomial.eval₂_T g.toRingHom z 1

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordLaurent

section SourceWordIdeal
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

structure WordData (D : BasedDual G B r) where
  A : Type
  [ring : CommRing A]
  [alg : Algebra ℂ A]
  [domain : IsDomain A]
  [finite : Algebra.FiniteType ℂ A]
  u : Params ℂ A → GLPoints m ℂ
  word : SimpleWord D A u
  anchor : ∃ g, u g = 1

instance (q : WordData D) : CommRing q.A := q.ring
instance (q : WordData D) : Algebra ℂ q.A := q.alg
instance (q : WordData D) : IsDomain q.A := q.domain
instance (q : WordData D) : Algebra.FiniteType ℂ q.A := q.finite

def trivialWord (D : BasedDual G B r) : WordData D where
  A := ℂ
  u := fun _ => 1
  word := by
    have e (g : Params ℂ ℂ) : torusParam (1 : Fin r → ℂˣ) g = 1 := by
      funext i
      simp [torusParam]
    have h := SimpleWord.torus (S := ℂ) (D := D) 1
    simpa only [e,map_one] using h
  anchor := ⟨AlgHom.id ℂ ℂ,rfl⟩

variable (W : WordData D)

def WordData.ideal : Ideal (Reg m ℂ) :=
  RingHom.ker (regular_coordinates W.word.regular).choose

instance WordData.prime : W.ideal.IsPrime :=
  RingHom.ker_isPrime (regular_coordinates W.word.regular).choose

theorem WordData.mem (p : Reg m ℂ) : p ∈ W.ideal ↔
    ∀ g, MvPolynomial.eval (entriesInv (W.u g)) p = 0 := by
  let f := (regular_coordinates W.word.regular).choose
  have e (g : Params ℂ W.A) : g (f p) = MvPolynomial.eval (entriesInv (W.u g)) p := by
    simpa only [AlgHom.comp_apply,pointEval,MvPolynomial.aeval_eq_eval,f] using
      DFunLike.congr_fun ((regular_coordinates W.word.regular).choose_spec g) p
  change f p = 0 ↔ _
  simp_rw [← e]
  exact ⟨fun h g => by rw [h,map_zero],detect_points _⟩

theorem minimal_word (D : BasedDual G B r) :
    ∃ W : WordData D, ∀ V : WordData D, V.ideal ≤ W.ideal → W.ideal ≤ V.ideal := by
  obtain ⟨_,⟨W,rfl⟩,h⟩ := wellFounded_lt.has_min
    (Set.range fun W : WordData D => W.ideal.height) ⟨_,trivialWord D,rfl⟩
  refine ⟨W,fun V he => ?_⟩
  by_contra hn
  exact h _ ⟨V,rfl⟩ (Ideal.height_strict_mono_of_isPrime (lt_of_le_not_ge he hn))

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordIdeal

section SourceWordShift
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

variable (W : WordData D)

def WordData.attachLeft (v : Params ℂ (LaurentPolynomial W.A) → GLPoints m ℂ)
    (h : SimpleWord D (LaurentPolynomial W.A) v)
    (e : ∀ g : Params ℂ W.A, v (extendPoint g 1) = 1) : WordData D where
  A := LaurentPolynomial W.A
  finite := Algebra.FiniteType.trans W.finite (by infer_instance)
  u := fun g => v g * W.u (g.comp laurentIncl)
  word := .mul h (W.word.pull laurentIncl)
  anchor := by
    obtain ⟨g,hg⟩ := W.anchor
    exact ⟨extendPoint g 1,by rw [e,extend_restrict,hg,one_mul]⟩

def WordData.stable (x : GLPoints m ℂ) : Prop :=
  ∀ p ∈ W.ideal, MvPolynomial.bind₁ (leftSlots x) p ∈ W.ideal

theorem WordData.shift (hm : ∀ V : WordData D, V.ideal ≤ W.ideal → W.ideal ≤ V.ideal)
    (v : Params ℂ (LaurentPolynomial W.A) → GLPoints m ℂ)
    (h : SimpleWord D (LaurentPolynomial W.A) v)
    (e : ∀ g : Params ℂ W.A, v (extendPoint g 1) = 1)
    (x : GLPoints m ℂ) (z : ℂˣ) (ex : ∀ g : Params ℂ W.A, v (extendPoint g z) = x) :
    W.stable x := by
  let V := W.attachLeft v h e
  have sub : V.ideal ≤ W.ideal := by
    intro p hp
    rw [W.mem]
    intro g
    have a := (V.mem p).mp hp (extendPoint g 1)
    change MvPolynomial.eval (entriesInv (v (extendPoint g 1) *
      W.u ((extendPoint g 1).comp laurentIncl))) p = 0 at a
    rwa [e,extend_restrict,one_mul] at a
  intro p hp
  rw [W.mem]
  intro g
  rw [eval_leftShift]
  have a := (V.mem p).mp (hm V sub hp) (extendPoint g z)
  change MvPolynomial.eval (entriesInv (v (extendPoint g z) *
    W.u ((extendPoint g z).comp laurentIncl))) p = 0 at a
  rwa [ex,extend_restrict] at a

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordShift

section SourceWordAxes
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]
variable (W : WordData D)
  (hm : ∀ V : WordData D, V.ideal ≤ W.ideal → W.ideal ≤ V.ideal)

include hm in
theorem WordData.root_shift (b : SimpleIndex D) (u : ℂ → GLPoints m ℂ)
    (h : RootMap D.target (neutral B) b.val u ∨ RootMap D.target (neutral B) (-b.val) u)
    (z : ℂ) : W.stable (u z) := by
  let a := ((laurentVar W.A).val - 1) * algebraMap ℂ (LaurentPolynomial W.A) z
  have k (g : Params ℂ W.A) (t : ℂˣ) : extendPoint g t a = ((t : ℂ)-1)*z := by
    unfold a
    rw [map_mul,map_sub,map_one,extend_var,AlgHom.commutes]
    rfl
  refine W.shift hm (fun g => u (g a)) (.root b u h a) ?_ _ (Units.mk0 2 (by norm_num)) ?_
  · intro g
    rw [k,Units.val_one,sub_self,zero_mul]
    exact h.elim (fun j => j.2.1) (fun j => j.2.1)
  · intro g
    rw [k,Units.val_mk0,show (2 : ℂ) - 1 = 1 by norm_num,one_mul]

include hm in
theorem WordData.axis_shift (i : Fin r) (z : ℂˣ) :
    W.stable (D.target.t (Pi.mulSingle i z)) := by
  let t : Fin r → (LaurentPolynomial W.A)ˣ := Pi.mulSingle i (laurentVar W.A)
  have e (g : Params ℂ W.A) (a : ℂˣ) : torusParam t (extendPoint g a) = Pi.mulSingle i a := by
    funext j
    by_cases h : j = i
    · subst j
      apply Units.ext
      simp only [torusParam,t,Pi.mulSingle_eq_same]
      exact extend_var g a
    · simp [torusParam,t,Pi.mulSingle_eq_of_ne h]
  refine W.shift hm _ (.torus t) ?_ _ z ?_
  · intro g
    rw [e,Pi.mulSingle_one,map_one]
  · intro g
    rw [e]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordAxes

section SourceWordStable
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]
variable (W : WordData D)
  (hm : ∀ V : WordData D, V.ideal ≤ W.ideal → W.ideal ≤ V.ideal)

theorem WordData.stable_one : W.stable 1 := by
  intro p hp
  rw [W.mem]
  intro g
  rw [eval_leftShift,one_mul]
  exact (W.mem _).mp hp g

theorem WordData.stable_mul {x y : GLPoints m ℂ} (hx : W.stable x) (hy : W.stable y) :
    W.stable (x*y) := by
  intro p hp
  have h := hy _ (hx p hp)
  rw [W.mem] at h ⊢
  intro g
  simpa only [eval_leftShift,mul_assoc] using h g

include hm in
theorem WordData.torus_shift (t : SplitPoints r ℂ) : W.stable (D.target.t t) := by
  let M : Submonoid (SplitPoints r ℂ) := {
    carrier := {a | W.stable (D.target.t a)}
    one_mem' := by change W.stable (D.target.t 1); rw [map_one]; exact W.stable_one
    mul_mem' := by
      intro x y hx hy
      change W.stable (D.target.t (x*y))
      rw [map_mul]
      exact W.stable_mul hx hy }
  change t ∈ M
  rw [← Finset.univ_prod_mulSingle t]
  exact M.prod_mem fun i _ => W.axis_shift hm i (t i)

include hm in
theorem WordData.simple_shift (x : GLPoints m ℂ) (hx : x ∈ D.simpleGenerators) :
    W.stable x ∧ W.stable x⁻¹ := by
  rcases hx with ⟨t,rfl⟩|⟨b,u,z,hb,hu,rfl⟩
  · rw [← map_inv]
    exact ⟨W.torus_shift hm t,W.torus_shift hm t⁻¹⟩
  · have e : (u z)⁻¹ = u (-z) := by
      apply inv_eq_of_mul_eq_one_right
      rcases hu with h|h <;> rw [← h.2.2.1,add_neg_cancel,h.2.1]
    rw [e]
    exact ⟨W.root_shift hm ⟨b,hb⟩ u hu z,W.root_shift hm ⟨b,hb⟩ u hu (-z)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceWordStable

section SourceSimpleDense
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]
variable (W : WordData D)
  (hm : ∀ V : WordData D, V.ideal ≤ W.ideal → W.ideal ≤ V.ideal)

include hm in
theorem WordData.detect (x : GLPoints m ℂ) (hx : x ∈ Subgroup.closure D.simpleGenerators) :
    ∀ p ∈ W.ideal, MvPolynomial.eval (entriesInv x) p = 0 := by
  induction hx using Subgroup.closure_induction_left with
  | one =>
    obtain ⟨g,e⟩ := W.anchor
    intro p hp
    rw [← e]
    exact (W.mem p).mp hp g
  | mul_left a ha y _ ih =>
    intro p hp
    rw [← eval_leftShift]
    exact ih _ ((W.simple_shift hm a ha).1 p hp)
  | inv_mul_cancel a ha y _ ih =>
    intro p hp
    rw [← eval_leftShift]
    exact ih _ ((W.simple_shift hm a ha).2 p hp)

def SimpleDense (D : BasedDual G B r) : Prop :=
  ∀ p : Reg m ℂ, (∀ y ∈ Subgroup.closure D.simpleGenerators,
    MvPolynomial.eval (entriesInv y) p = 0) →
      ∀ x ∈ neutral B, MvPolynomial.eval (entriesInv x) p = 0

theorem SimpleDense.finite_word (h : SimpleDense D) : DenseSimpleWord D := by
  obtain ⟨V,hv⟩ := minimal_word D
  refine ⟨V.A,V.ring,V.alg,V.domain,V.finite,V.u,V.word,?_⟩
  intro p hp
  exact h p fun y hy => V.detect hv y hy p ((V.mem p).mpr hp)

theorem simple_dense_iff (D : BasedDual G B r) :
    SimpleDense D ↔ neutral B ≤ Subgroup.closure D.simpleGenerators := by
  constructor
  · exact fun h => h.finite_word.generates
  · exact fun h p hp x hx => hp x (h hx)

theorem compact_dense_iff (C : PinnedAction D) :
    Nonempty (CompactPin C) ↔ SimpleDense D ∧ ∃ V, MetricExists C V := by
  rw [compact_pin_iff,simple_dense_iff]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSimpleDense
