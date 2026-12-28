import Mathlib

namespace H42

open LinearMap (BilinForm)

private theorem splitPlane {F E:Type} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] [Nontrivial E] (B:BilinForm F E)
    (ha:∀ x,B x x=0) (hn:∀ x,(∀ y,B x y=0) → x=0) :
    ∃ (x y:E) (W:Submodule F E), B x y=1 ∧
      (∀ z:W, B x z=0 ∧ B y z=0) ∧
      (∀ z:W, (∀ w:W, B z w=0) → z=0) ∧
      Module.finrank F E=2+Module.finrank F W := by
  obtain ⟨x,hx⟩ := exists_ne (0:E)
  have h : ∃ z:E,B x z≠0 := by
    by_contra! hh
    exact hx (hn _ hh)
  obtain ⟨z,hz⟩ := h
  let y := (B x z)⁻¹ • z
  have hxy : B x y=1 := by rw [show y=_ from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ hz]
  have hs : LinearMap.IsAlt B := ha
  have hyx : B y x = -1 := by rw [← hs.neg x y,hxy]
  let T := (B x).prod (B y)
  let W := LinearMap.ker T
  let S := fun a b:F => a • y - b • x
  have ht (a b:F) : T (S a b) = (a,b) := by
    ext <;> simp [T,S,hxy,hyx,ha]
  have hm (w:W) : B x w=0 ∧ B y w=0 := by
    have hw := LinearMap.mem_ker.mp w.property
    exact ⟨congrArg Prod.fst hw,congrArg Prod.snd hw⟩
  refine ⟨x,y,W,hxy,hm,?_,?_⟩
  · intro v hv
    apply Subtype.ext
    apply hn
    intro w
    have hmem : w-S (T w).1 (T w).2 ∈ W := by
      rw [show W=LinearMap.ker T from rfl,LinearMap.mem_ker,map_sub,ht,Prod.mk.eta,sub_self]
    have h := hv ⟨_,hmem⟩
    change B v.val (w-S (T w).1 (T w).2) = 0 at h
    have hvx := (hs.neg x v.val).symm.trans (by rw [(hm v).1,neg_zero])
    have hvy := (hs.neg y v.val).symm.trans (by rw [(hm v).2,neg_zero])
    simpa [S,hvx,hvy] using h
  · have hsur : Function.Surjective T := fun a => ⟨_,ht a.1 a.2⟩
    have he := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsur,finrank_top,Module.finrank_prod,
      Module.finrank_self,one_add_one_eq_two] at he
    exact he.symm

theorem planes {F:Type} [Field F] (k:ℕ)
    (E:Type) [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (B:BilinForm F E) (ha:∀ x,B x x=0) (hn:∀ x,(∀ y,B x y=0) → x=0)
    (hk:Module.finrank F E ≤ k) :
    ∃ m:ℕ, Module.finrank F E=m+m ∧ ∃ a b:Fin m → E,
      ∀ i j, B (a i) (a j)=0 ∧ B (b i) (b j)=0 ∧ B (a i) (b j)=if i=j then 1 else 0 := by
  induction k using Nat.strong_induction_on generalizing E with
  | ind k ih =>
    cases subsingleton_or_nontrivial E with
    | inl hs =>
      exact ⟨0,Module.finrank_zero_of_subsingleton,Fin.elim0,Fin.elim0,fun i => Fin.elim0 i⟩
    | inr hE =>
      obtain ⟨x,y,W,hxy,hw,hn',hd⟩ := splitPlane B ha hn
      obtain ⟨m,hm,a,b,hab⟩ := ih (Module.finrank F W) (by omega) W
        (B.compl₁₂ W.subtype W.subtype) (fun z => ha z) hn' le_rfl
      refine ⟨m+1,by omega,Fin.cons x (fun i => (a i).val),Fin.cons y (fun i => (b i).val),?_⟩
      intro i j
      have hs : LinearMap.IsAlt B := ha
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp [hxy,ha]
        | succ j => simpa [Ne.symm (Fin.succ_ne_zero j)] using And.intro (hw (a j)).1 (And.intro (hw (b j)).2 (hw (b j)).1)
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero,Fin.cons_succ,Fin.succ_ne_zero,↓reduceIte]
          rw [← hs.neg x,← hs.neg y,← hs.neg y,(hw (a i)).1,(hw (b i)).2,(hw (a i)).2,neg_zero]
          exact ⟨rfl,rfl,rfl⟩
        | succ j => simpa using hab i j

theorem dirac : (∀ (X G:Type) [MeasurableSpace X] [Group G] (act:G → X → X) (z:X),
   (∀ g,Measurable (act g)) → (∀ g,act g z=z) →
   ∀ g,MeasureTheory.MeasurePreserving (act g)
     (MeasureTheory.Measure.dirac z) (MeasureTheory.Measure.dirac z)) := by
  intro X G _ _ act z hm hz g
  exact ⟨hm g,by rw [MeasureTheory.Measure.map_dirac' (hm g),hz]⟩

theorem lie (F:Type) [Field F] : (∀ (E:Type) [AddCommGroup E] [Module F E] [FiniteDimensional F E]
   (br:E →ₗ[F] E →ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F),
   (∀ A,br A A=0) →
   (∀ A X Y,br A (br X Y)=br (br A X) Y+br X (br A Y)) →
   (∀ X Y,B X Y=B Y X) →
   (∀ X,(∀ Y,B X Y=0) → X=0) →
   (∀ A X Y,B (br A X) Y+B X (br A Y)=0) →
   ∀ Z:E,
   let T := LinearMap.range (br.flip Z)
   (∃! ω:T →ₗ[F] T →ₗ[F] F,
     (∀ A C:E,ω ⟨br A Z,⟨A,rfl⟩⟩ ⟨br C Z,⟨C,rfl⟩⟩=B Z (br A C)) ∧
     (∀ u:T,ω u u=0) ∧ (∀ u:T,(∀ v:T,ω u v=0) → u=0)) ∧
   Even (Module.finrank F T) ∧
   ∀ g:E ≃ₗ[F] E,
   (∀ A C,g (br A C)=br (g A) (g C)) →
   (∀ A C,B (g A) (g C)=B A C) →
   ∀ A C,B (g Z) (br (g A) (g C))=B Z (br A C)) := by
  intro E _ _ _ br B ha _hj hs hn hi Z T
  let q : E →ₗ[F] T := (br.flip Z).rangeRestrict
  obtain ⟨s,hq⟩ := q.exists_rightInverse_of_surjective (br.flip Z).range_rangeRestrict
  have hr (u:T) : q (s u) = u := LinearMap.congr_fun hq u
  let ω := B.compl₁₂ s T.subtype
  have hb : LinearMap.IsAlt br := ha
  have hB (A C:E) : B A (br C Z) = B Z (br A C) := by
    rw [eq_neg_of_add_eq_zero_right (hi C A Z),hs _ Z,← hb.neg A C,map_neg,neg_neg]
  have hc (u:T) (C:E) : ω u (q C) = -B u.val C := by
    change B (s u) (br C Z) = _
    rw [hB,eq_neg_of_add_eq_zero_right (hi (s u) Z C)]
    exact congrArg (fun v:T => -B v.val C) (hr u)
  have he (A C:E) : ω (q A) (q C) = B Z (br A C) :=
    (hc (q A) C).trans (eq_neg_of_add_eq_zero_right (hi A Z C)).symm
  have halt (u:T) : ω u u = 0 := by
    rw [← hr u,he,ha,map_zero]
  have hnd (u:T) (h:∀ w:T,ω u w=0) : u=0 := by
    apply Subtype.ext
    apply hn
    intro C
    exact neg_eq_zero.mp ((hc u C).symm.trans (h _))
  refine ⟨⟨ω,⟨he,halt,hnd⟩,?_⟩,?_,?_⟩
  · intro ω' hω
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro w
    rw [← hr u,← hr w,he]
    exact hω.1 _ _
  · obtain ⟨m,hm,_⟩ := planes _ T ω halt hnd le_rfl
    exact ⟨m,hm⟩
  · intro g hg hg' A C
    rw [← hg,hg']

end H42

namespace H42

lemma alt {F ι:Type} [Field F] [Fintype ι] [DecidableEq ι]
    (A:Matrix ι ι F) (hd:∀ i,A i i=0) (hs:∀ i j,A i j= -A j i) :
    ∀ x,A.toBilin' x x=0 := by
  have skew (x y:ι → F) : A.toBilin' x y = - A.toBilin' y x := by
    rw [Matrix.toBilin'_apply,Matrix.toBilin'_apply,Finset.sum_comm,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs i j]
    ring
  have hadd (x y:ι → F) (hx:A.toBilin' x x=0) (hy:A.toBilin' y y=0) :
      A.toBilin' (x+y) (x+y)=0 := by
    simp only [map_add,LinearMap.add_apply,hx,hy,skew y x,zero_add,add_zero,neg_add_cancel]
  intro x
  have h (s:Finset ι) :
      A.toBilin' (∑ i∈s,Pi.single i (x i)) (∑ i∈s,Pi.single i (x i))=0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      apply hadd _ _ _ ih
      simp [Matrix.toBilin'_apply,Pi.single_apply,hd]
  simpa only [Finset.univ_sum_single] using h Finset.univ

private lemma nd {F:Type} [Field F] {m:ℕ}
    (W:Matrix (Fin (m+m)) (Fin (m+m)) F)
    (h:∀ i j:Fin m, W (Fin.castAdd m i) (Fin.castAdd m j)=0 ∧
      W (Fin.natAdd m i) (Fin.natAdd m j)=0 ∧
      W (Fin.castAdd m i) (Fin.natAdd m j)=(if i=j then 1 else 0) ∧
      W (Fin.natAdd m i) (Fin.castAdd m j)= -(if i=j then 1 else 0)) : W.det≠0 := by
  have left (x:Fin (m+m) → F) (i:Fin m) :
      W.mulVec x (Fin.castAdd m i) = x (Fin.natAdd m i) := by
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_add]
    simp only [fun j => (h i j).1,fun j => (h i j).2.2.1]
    simp
  have right (x:Fin (m+m) → F) (i:Fin m) :
      W.mulVec x (Fin.natAdd m i) = -x (Fin.castAdd m i) := by
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_add]
    simp only [fun j => (h i j).2.1,fun j => (h i j).2.2.2]
    simp
  apply isUnit_iff_ne_zero.mp
  apply W.isUnit_iff_isUnit_det.mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  funext k
  refine Fin.addCases ?_ ?_ k
  · exact fun i => neg_injective ((right x i).symm.trans ((congrFun he _).trans (right y i)))
  · exact fun i => (left x i).symm.trans ((congrFun he _).trans (left y i))

theorem standard {F:Type} [Field F] {m:ℕ}
    (A : Matrix (Fin (m+m)) (Fin (m+m)) F) (hd:∀ i,A i i=0)
    (hs:∀ i j,A i j= -A j i) (h:A.det≠0) :
    ∃ Q : Matrix (Fin (m+m)) (Fin (m+m)) F, Q.det≠0 ∧
      ∀ i j:Fin m, (Q.transpose*A*Q) (Fin.castAdd m i) (Fin.castAdd m j)=0 ∧
      (Q.transpose*A*Q) (Fin.natAdd m i) (Fin.natAdd m j)=0 ∧
      (Q.transpose*A*Q) (Fin.castAdd m i) (Fin.natAdd m j)=(if i=j then 1 else 0) ∧
      (Q.transpose*A*Q) (Fin.natAdd m i) (Fin.castAdd m j)= -(if i=j then 1 else 0) := by
  have hn := (Matrix.nondegenerate_of_det_ne_zero h).toBilin'
  have hAlt : LinearMap.IsAlt A.toBilin' := alt A hd hs
  obtain ⟨k,hk,a,b,hab⟩ := planes _ _ A.toBilin' hAlt hn.1 le_rfl
  have he : k = m := by simp at hk; omega
  subst k
  let c := Fin.append a b
  let Q : Matrix (Fin (m+m)) (Fin (m+m)) F := fun i j => c j i
  let W := Q.transpose*A*Q
  have hw (i j:Fin (m+m)) : W i j = A.toBilin' (c i) (c j) := by
    unfold W
    rw [Matrix.mul_assoc,Matrix.toBilin'_apply',Matrix.mul_apply]
    rfl
  have hc (i j:Fin m) : W (Fin.castAdd m i) (Fin.castAdd m j)=0 ∧
      W (Fin.natAdd m i) (Fin.natAdd m j)=0 ∧
      W (Fin.castAdd m i) (Fin.natAdd m j)=(if i=j then 1 else 0) ∧
      W (Fin.natAdd m i) (Fin.castAdd m j)= -(if i=j then 1 else 0) := by
    simp only [hw,c,Fin.append_left,Fin.append_right]
    exact ⟨(hab i j).1,(hab i j).2.1,(hab i j).2.2,by
      rw [← hAlt.neg,(hab j i).2.2]; simp only [eq_comm (a:=i) (b:=j)]⟩
  refine ⟨Q,?_,hc⟩
  have hn' := nd W hc
  intro hq
  unfold W at hn'
  rw [Matrix.det_mul,hq,mul_zero] at hn'
  exact hn' rfl

end H42

namespace H42
open Matrix

variable {F : Type} [Field F] {m : ℕ}

theorem singular (A : Matrix (Fin (m+m)) (Fin (m+m)) F) (ha : A.det = 0) :
    ∃ (Q : Matrix (Fin (m+m)) (Fin (m+m)) F) (i : Fin (m+m)),
      Q.det ≠ 0 ∧ ∀ j, (Q.transpose*A*Q) j i = 0 := by
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ha
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  let Q := (1 : Matrix (Fin (m+m)) (Fin (m+m)) F).updateCol i v
  refine ⟨Q,i,?_,?_⟩
  · unfold Q
    rw [← Matrix.cramer_apply, Matrix.cramer_one]
    exact hi
  · intro j
    have hq : (fun k => Q k i) = v := funext fun _ => Matrix.updateCol_self
    rw [Matrix.mul_apply]
    change ((Q.transpose * A).mulVec (fun k => Q k i)) j = 0
    rw [hq, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
    rfl

theorem standDet (A : Matrix (Fin (m+m)) (Fin (m+m)) F)
    (h : ∀ i j : Fin m, A (Fin.castAdd m i) (Fin.castAdd m j) = 0 ∧
      A (Fin.natAdd m i) (Fin.natAdd m j) = 0 ∧
      A (Fin.castAdd m i) (Fin.natAdd m j) = (if i=j then 1 else 0) ∧
      A (Fin.natAdd m i) (Fin.castAdd m j) = -(if i=j then 1 else 0)) :
    A.det = 1 := by
  let I : Matrix (Fin m) (Fin m) F := 1
  let e : Fin m ⊕ Fin m ≃ Fin (m+m) := finSumFinEquiv
  have he : A.submatrix e e = Matrix.fromBlocks 0 I (-I) 0 := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => exact (h i j).1
      | inr j => simpa [I,e,Matrix.one_apply] using (h i j).2.2.1
    | inr i =>
      cases j with
      | inl j => simpa [I,e,Matrix.one_apply] using (h i j).2.2.2
      | inr j => exact (h i j).2.1
  have hd : Matrix.fromBlocks 0 I (-I) 0 =
      Matrix.fromBlocks I I 0 I * Matrix.fromBlocks I 0 (-I) I *
      Matrix.fromBlocks I I 0 I := by
    simp [Matrix.fromBlocks_multiply,I]
  rw [← Matrix.det_submatrix_equiv_self e,he,hd,Matrix.det_mul,Matrix.det_mul,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_fromBlocks_zero₁₂]
  simp [I]

end H42

namespace H42
open Equiv Equiv.Perm Finset
noncomputable section
variable {m : ℕ} {F : Type} [Field F]
abbrev IX (m : ℕ) := Fin (m+m)
abbrev L (i : Fin m) : IX m := Fin.castAdd m i
abbrev R (i : Fin m) : IX m := Fin.natAdd m i

theorem splitIx (x : IX m) : ∃ i : Fin m, x = L i ∨ x = R i := by
  refine Fin.addCases (fun i => ⟨i,Or.inl rfl⟩) (fun i => ⟨i,Or.inr rfl⟩) x

theorem LneR (i j : Fin m) : L i ≠ R j := by
  intro h
  have he := congrArg Fin.val h
  simp [L,R] at he
  omega

def sw (m : ℕ) : Perm (IX m) := finSumFinEquiv.permCongr (Equiv.sumComm _ _)

@[simp] theorem swL (i : Fin m) : sw m (L i) = R i := by
  rw [sw, Equiv.permCongr_apply, show L i = (finSumFinEquiv (Sum.inl i) : IX m) from rfl,
    Equiv.symm_apply_apply]
  rfl

@[simp] theorem swR (i : Fin m) : sw m (R i) = L i := by
  rw [sw, Equiv.permCongr_apply, show R i = (finSumFinEquiv (Sum.inr i) : IX m) from rfl,
    Equiv.symm_apply_apply]
  rfl

def mate (σ : Perm (IX m)) : Perm (IX m) := σ * sw m * σ⁻¹

@[simp] theorem mateL (σ : Perm (IX m)) (i : Fin m) :
    mate σ (σ (L i)) = σ (R i) := by simp only [mate, Perm.mul_apply, show σ⁻¹ (σ (L i)) = L i from σ.symm_apply_apply _, swL]

@[simp] theorem mateR (σ : Perm (IX m)) (i : Fin m) :
    mate σ (σ (R i)) = σ (L i) := by simp only [mate, Perm.mul_apply, show σ⁻¹ (σ (R i)) = R i from σ.symm_apply_apply _, swR]

theorem mateMul (π σ : Perm (IX m)) :
    mate (π*σ) = π * mate σ * π⁻¹ := by simp [mate,mul_assoc]

theorem mateEq {σ τ : Perm (IX m)}
    (h : ∀ i : Fin m, mate σ (τ (L i)) = τ (R i) ∧ mate σ (τ (R i)) = τ (L i)) :
    mate τ = mate σ := by
  ext x : 1
  obtain ⟨y,rfl⟩ := τ.surjective x
  obtain ⟨i,rfl|rfl⟩ := splitIx y
  · exact (mateL τ i).trans (h i).1.symm
  · exact (mateR τ i).trans (h i).2.symm

open scoped Classical in
def mats (m : ℕ) := univ.filter fun σ : Perm (IX m) =>
  (∀ i : Fin m, σ (L i) < σ (R i)) ∧ StrictMono (fun i => σ (L i))

theorem memMats {σ : Perm (IX m)} : σ ∈ mats m ↔
    (∀ i : Fin m, σ (L i) < σ (R i)) ∧ StrictMono (fun i => σ (L i)) :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem rng {σ : Perm (IX m)} (h : σ ∈ mats m) :
    Set.range (fun i => σ (L i)) = {x | x < mate σ x} := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    change σ (L i) < mate σ _
    rw [mateL]
    exact (memMats.mp h).1 i
  · obtain ⟨y,rfl⟩ := σ.surjective x
    obtain ⟨i,rfl|rfl⟩ := splitIx y
    · exact fun _ => ⟨i,rfl⟩
    · intro hi
      change σ (R i) < mate σ _ at hi
      rw [mateR] at hi
      exact (lt_asymm hi ((memMats.mp h).1 i)).elim

theorem matsExt {σ τ : Perm (IX m)} (hs : σ ∈ mats m) (ht : τ ∈ mats m)
    (h : mate σ = mate τ) : σ = τ := by
  have eq := (memMats.mp hs).2.eq_of_range_eq (memMats.mp ht).2
    (by rw [rng hs,rng ht,h])
  ext x : 1
  obtain ⟨i,rfl|rfl⟩ := splitIx x
  · exact congrFun eq i
  · rw [← mateL, ← mateL τ, h, show σ (L i) = τ (L i) from congrFun eq i]

def term (A : Matrix (IX m) (IX m) F) (σ : Perm (IX m)) : F :=
  (((sign σ : ℤˣ) : ℤ) : F) * ∏ i : Fin m, A (σ (L i)) (σ (R i))

def blk (p : Perm (Fin m)) : Perm (IX m) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr p p)

@[simp] theorem blkL (p : Perm (Fin m)) (i : Fin m) : blk p (L i) = L (p i) := by
  rw [blk, Equiv.permCongr_apply, show L i = (finSumFinEquiv (Sum.inl i) : IX m) from rfl,
    Equiv.symm_apply_apply]
  rfl

@[simp] theorem blkR (p : Perm (Fin m)) (i : Fin m) : blk p (R i) = R (p i) := by
  rw [blk, Equiv.permCongr_apply, show R i = (finSumFinEquiv (Sum.inr i) : IX m) from rfl,
    Equiv.symm_apply_apply]
  rfl

theorem termBlk (A : Matrix (IX m) (IX m) F) (σ : Perm (IX m)) (p : Perm (Fin m)) :
    term A (σ*blk p) = term A σ := by
  have h : sign (blk p) = 1 := by
    rw [blk, sign_permCongr, sign_sumCongr,Int.units_mul_self]
  simp only [term,Perm.sign_mul,h,mul_one,Perm.mul_apply,blkL,blkR]
  rw [Equiv.prod_comp p (fun i => A (σ (L i)) (σ (R i)))]

theorem termFlip (A : Matrix (IX m) (IX m) F) (σ : Perm (IX m)) (i : Fin m)
    (hs : ∀ a b, A a b = -A b a) : term A (σ*swap (L i) (R i)) = term A σ := by
  unfold term
  rw [Perm.sign_mul,sign_swap (LneR i i),prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i),
    prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i) (fun j => A (σ (L j)) (σ (R j)))]
  have h (j : Fin m) (hj : j ∈ univ \ {i}) :
      A ((σ * swap (L i) (R i)) (L j)) ((σ * swap (L i) (R i)) (R j)) =
      A (σ (L j)) (σ (R j)) := by
    have hn : j ≠ i := by simpa using hj
    rw [Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne
      ((Fin.castAdd_injective m m).ne hn) (LneR j i),
      Equiv.swap_apply_of_ne_of_ne (LneR i j).symm ((Fin.natAdd_injective m m).ne hn)]
  rw [prod_congr rfl h, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_left,Equiv.swap_apply_right,
    hs (σ (R i))]
  simp
end
end H42

namespace H42
open Equiv Equiv.Perm Finset
noncomputable section
variable {m : ℕ} {F : Type} [Field F]

theorem repAux (A : Matrix (IX m) (IX m) F) (hs : ∀ a b, A a b = -A b a)
    (s : Finset (Fin m)) (σ : Perm (IX m)) (hc : ∀ i ∉ s, σ (L i) < σ (R i)) :
    ∃ τ ∈ mats m, mate τ = mate σ ∧ term A τ = term A σ := by
  induction s using Finset.induction_on generalizing σ with
  | empty =>
    let f : Fin m → IX m := fun i => σ (L i)
    let p := Tuple.sort f
    refine ⟨σ * blk p,memMats.mpr ⟨?_,?_⟩,mateEq ?_,termBlk A σ p⟩
    · intro i
      simp only [Perm.mul_apply,blkL,blkR]
      exact hc _ (notMem_empty _)
    · simp only [Perm.mul_apply,blkL]
      exact (Tuple.monotone_sort f).strictMono_of_injective
        ((σ.injective.comp (Fin.castAdd_injective m m)).comp p.injective)
    · intro i
      simp only [Perm.mul_apply,blkL,blkR,mateL,mateR,and_self]
  | @insert i s hi ih =>
    by_cases h : σ (L i) < σ (R i)
    · apply ih σ
      intro j hj
      by_cases e : j = i
      · exact e.symm ▸ h
      exact hc j (by simp [hj,e])
    let τ := σ * swap (L i) (R i)
    have hj (j : Fin m) (he : j ≠ i) : τ (L j) = σ (L j) ∧ τ (R j) = σ (R j) := by
      simp only [τ,Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne
        ((Fin.castAdd_injective m m).ne he) (LneR j i),
        Equiv.swap_apply_of_ne_of_ne (LneR i j).symm ((Fin.natAdd_injective m m).ne he),
        and_self]
    have ht : mate τ = mate σ := by
      apply mateEq
      intro j
      by_cases he : j = i
      · subst j
        simp only [τ,Perm.mul_apply,swap_apply_left,swap_apply_right,mateL,mateR,and_self]
      rw [(hj _ he).1,(hj _ he).2,mateL,mateR]
      trivial
    obtain ⟨ρ,hρ,h₁,h₂⟩ := ih τ (by
      intro j hnot
      by_cases he : j = i
      · subst j
        simp only [τ,Perm.mul_apply,swap_apply_left,swap_apply_right]
        exact lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne (LneR i i).symm)
      rw [(hj _ he).1,(hj _ he).2]
      exact hc j (by simp [he,hnot]))
    exact ⟨ρ,hρ,h₁.trans ht,h₂.trans (termFlip A σ i hs)⟩

theorem repExists (σ : Perm (IX m)) : ∃ τ ∈ mats m, mate τ = mate σ := by
  obtain ⟨τ,ht,h,_⟩ := repAux (0 : Matrix (IX m) (IX m) ℚ) (by simp) univ σ (by simp)
  exact ⟨τ,ht,h⟩

def rep (σ : Perm (IX m)) := (repExists σ).choose

theorem repMem (σ : Perm (IX m)) : rep σ ∈ mats m := (repExists σ).choose_spec.1

theorem repMate (σ : Perm (IX m)) : mate (rep σ) = mate σ := (repExists σ).choose_spec.2

theorem repTerm (A : Matrix (IX m) (IX m) F) (hs : ∀ a b, A a b = -A b a)
    (σ : Perm (IX m)) : term A (rep σ) = term A σ := by
  obtain ⟨τ,ht,h,h'⟩ := repAux A hs univ σ (by simp)
  rw [matsExt (repMem σ) ht ((repMate σ).trans h.symm)]
  exact h'

theorem repSwap (σ : Perm (IX m)) (h : σ ∈ mats m) (a b : IX m) :
    rep (swap a b * rep (swap a b * σ)) = σ := by
  apply matsExt (repMem _) h
  rw [repMate,mateMul,repMate,← mateMul,← mul_assoc,Equiv.swap_mul_self,one_mul]

theorem pairedSwap {σ : Perm (IX m)} {a b : IX m} (hne : a ≠ b)
    (h : rep (swap a b * σ) = σ) : mate σ a = b := by
  have he : mate σ = mate (swap a b * σ) := (congrArg mate h.symm).trans (repMate (swap a b * σ))
  rw [mateMul] at he
  have hh : mate σ a = swap a b (mate σ b) := by
    have hj := DFunLike.congr_fun he a
    simpa only [Perm.mul_apply,Equiv.swap_inv,Equiv.swap_apply_left] using hj
  by_cases h₁ : mate σ b = a
  · rw [hh,h₁,Equiv.swap_apply_left]
  by_cases h₂ : mate σ b = b
  · rw [h₂,Equiv.swap_apply_right] at hh
    obtain ⟨x,hx⟩ := σ.surjective a
    obtain ⟨i,rfl|rfl⟩ := splitIx x
    · rw [← hx,mateL] at hh
      exact ((σ.injective.ne (LneR i i).symm) hh).elim
    · rw [← hx,mateR] at hh
      exact ((σ.injective.ne (LneR i i)) hh).elim
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at hh
  exact (hne ((mate σ).injective hh)).elim

end
end H42

namespace H42
open Equiv Equiv.Perm Finset
noncomputable section
variable {m : ℕ} {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable (B : LinearMap.BilinForm F V)

def gram (v : IX m → V) : Matrix (IX m) (IX m) F := fun i j => B (v i) (v j)

def signIn (F : Type) [Field F] (σ : Perm (IX m)) : F := (((sign σ : ℤˣ) : ℤ) : F)

theorem termLin (v : IX m → V) (σ : Perm (IX m)) (k : IX m) [DecidableEq (IX m)] :
    ∃ f : V →ₗ[F] F, ∀ x, term (gram B (Function.update v k x)) σ = f x := by
  obtain ⟨r,rfl⟩ := σ.surjective k
  obtain ⟨i,hi⟩ := splitIx r
  let a : F := signIn F σ *
    ∏ j ∈ univ \ {i}, B (v (σ (L j))) (v (σ (R j)))
  have he (x : V) :
      term (gram B (Function.update v (σ r) x)) σ =
      a * B (Function.update v (σ r) x (σ (L i))) (Function.update v (σ r) x (σ (R i))) := by
    unfold term
    rw [prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)]
    have h (j : Fin m) (hj : j ∈ univ \ {i}) :
        gram B (Function.update v (σ r) x) (σ (L j)) (σ (R j)) =
        B (v (σ (L j))) (v (σ (R j))) := by
      have hn : j ≠ i := by simpa using hj
      have hl : L j ≠ r := by
        rcases hi with rfl|rfl
        · exact (Fin.castAdd_injective m m).ne hn
        · exact LneR _ _
      have hr : R j ≠ r := by
        rcases hi with rfl|rfl
        · exact (LneR _ _).symm
        · exact (Fin.natAdd_injective m m).ne hn
      unfold gram
      rw [Function.update_of_ne (σ.injective.ne hl),Function.update_of_ne (σ.injective.ne hr)]
    rw [prod_congr rfl h]
    unfold a gram signIn
    ring
  rcases hi with rfl|rfl
  · refine ⟨a • B.flip (v (σ (R i))), fun x => ?_⟩
    rw [he, Function.update_self, Function.update_of_ne (σ.injective.ne (LneR i i).symm)]
    rfl
  · refine ⟨a • B (v (σ (L i))), fun x => ?_⟩
    rw [he, Function.update_self, Function.update_of_ne (σ.injective.ne (LneR i i))]
    rfl

theorem termSwap (v : IX m → V) (σ : Perm (IX m)) {a b : IX m}
    (he : v a = v b) (hn : a ≠ b) :
    term (gram B v) (swap a b * σ) = - term (gram B v) σ := by
  have hh (i : IX m) : v (swap a b i) = v i := by
    rw [Equiv.swap_apply_def]
    split_ifs with h k
    · exact he.symm.trans (congrArg v h.symm)
    · exact he.trans (congrArg v k.symm)
    · rfl
  simp only [term,gram,Perm.sign_mul,sign_swap hn,Perm.mul_apply,hh]
  simp

theorem termZero (ha : ∀ x, B x x = 0) (v : IX m → V) (σ : Perm (IX m)) {a b : IX m}
    (he : v a = v b) (hp : mate σ a = b) : term (gram B v) σ = 0 := by
  obtain ⟨x,rfl⟩ := σ.surjective a
  obtain ⟨i,rfl|rfl⟩ := splitIx x
  · rw [mateL] at hp
    rw [← hp] at he
    unfold term
    rw [prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)]
    unfold gram
    rw [he,ha,zero_mul,mul_zero]
  · rw [mateR] at hp
    rw [← hp] at he
    unfold term
    rw [prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i)]
    unfold gram
    rw [he,ha,zero_mul,mul_zero]

def form (m : ℕ) (ha : ∀ x, B x x = 0) : V [⋀^(IX m)]→ₗ[F] F where
  toFun v := ∑ σ ∈ mats m, term (gram B v) σ
  map_update_add' := by
    intro inst v i x y
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro σ _
    obtain ⟨f,hf⟩ := termLin B v σ i
    rw [hf,hf,hf,map_add]
  map_update_smul' := by
    intro inst v i c x
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro σ _
    obtain ⟨f,hf⟩ := termLin B v σ i
    rw [hf,hf,map_smul]
    rfl
  map_eq_zero_of_eq' := by
    intro v a b he hn
    have hs (i j : IX m) : gram B v i j = - gram B v j i := by
      have hz := ha (v i + v j)
      simp only [map_add,LinearMap.add_apply,ha,zero_add,add_zero] at hz
      unfold gram
      exact eq_neg_of_add_eq_zero_right hz
    apply sum_involution (fun σ _ => rep (swap a b * σ))
    · intro σ _
      rw [repTerm _ hs,termSwap B v σ he hn,add_neg_cancel]
    · intro σ _ nz h
      exact nz (termZero B ha v σ he (pairedSwap hn h))
    · exact fun σ h => repSwap σ h a b
    · exact fun _ _ => repMem _

end
end H42

namespace H42
open Finset
variable {m : ℕ} {F : Type} [Field F]

theorem changeSum (A : Matrix (IX m) (IX m) F)
    (hd : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i)
    (Q : Matrix (IX m) (IX m) F) :
    (∑ σ ∈ mats m, term (Q.transpose*A*Q) σ) = Q.det * ∑ σ ∈ mats m,term A σ := by
  let v : IX m → IX m → F := fun i j => Q j i
  let e := Pi.basisFun F (IX m)
  have h1 : gram A.toBilin' v = Q.transpose*A*Q := by
    ext i j
    unfold gram v
    simp only [Matrix.toBilin'_apply, Matrix.mul_apply, Matrix.transpose_apply,Finset.sum_mul]
    rw [sum_comm]
  have h2 : gram A.toBilin' e = A := by
    ext i j
    simp [gram, e, Pi.basisFun_apply,Matrix.toBilin'_apply, Pi.single_apply]
  have h3 : e.toMatrix v = Q := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    exact Pi.basisFun_repr F _ _ _
  let f := form A.toBilin' m (alt A hd hs)
  have he : f v = Q.det * f e := by
    calc
      f v = (f e • e.det) v := DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det e f) v
      _ = f e * (e.toMatrix v).det := by rw [smul_apply,smul_eq_mul,Module.Basis.det_apply]
      _ = _ := by rw [h3,mul_comm]
  change (∑ σ ∈ mats m, term (gram A.toBilin' v) σ) =
    Q.det * ∑ σ ∈ mats m, term (gram A.toBilin' e) σ at he
  rwa [h1,h2] at he

end H42

namespace H42

noncomputable def pf {m:ℕ} {F:Type} [Field F] (A : Matrix (IX m) (IX m) F) : F :=
  (-1:F)^(m*(m-1)/2) * ∑ σ ∈ mats m, term A σ

private theorem oneMats (m:ℕ) : (1:Equiv.Perm (IX m)) ∈ mats m := by
  refine memMats.mpr ⟨?_,?_⟩
  · intro i
    change i.val < m+i.val
    omega
  · intro i j h
    exact h

private theorem pfStand {m:ℕ} {F:Type} [Field F] (A : Matrix (IX m) (IX m) F)
    (h : ∀ i j:Fin m, A (L i) (L j)=0 ∧ A (R i) (R j)=0 ∧
      A (L i) (R j)=(if i=j then 1 else 0) ∧ A (R i) (L j)= -(if i=j then 1 else 0)) :
    pf A ^ 2 = 1 := by
  have hh (x y:IX m) (hxy:A x y≠0) :
      mate 1 x=y ∧ mate 1 y=x := by
    obtain ⟨i,rfl|rfl⟩ := splitIx x
    · obtain ⟨j,rfl|rfl⟩ := splitIx y
      · exact (hxy (h i j).1).elim
      · have hij : i=j := by
          by_contra hn
          exact hxy ((h i j).2.2.1.trans (ite_eq_right hn))
        subst j
        simp only [mate,one_mul,inv_one,mul_one,swR,swL,and_self]
    · obtain ⟨j,rfl|rfl⟩ := splitIx y
      · have hij : i=j := by
          by_contra hn
          exact hxy ((h i j).2.2.2.trans (by rw [ite_eq_right hn,neg_zero]))
        subst j
        simp only [mate,one_mul,inv_one,mul_one,swR,swL,and_self]
      · exact (hxy (h i j).2.1).elim
  have hone : term A 1 = 1 := by
    have hd (i:Fin m) : A (L i) (R i)=1 := (h i i).2.2.1.trans (ite_eq_left rfl)
    simp only [term,Equiv.Perm.one_apply,hd,Finset.prod_const_one,mul_one]
    simp
  have hz (σ:Equiv.Perm (IX m)) (hσ:σ∈mats m) (hne:σ≠1) : term A σ=0 := by
    by_contra hterm
    apply hne
    apply matsExt hσ (oneMats m)
    apply mateEq
    intro i
    apply hh
    intro hzero
    apply hterm
    unfold term
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero,mul_zero]
  rw [pf,Finset.sum_eq_single_of_mem 1 (oneMats m) hz,hone,mul_one,
    ← pow_mul,mul_comm _ 2,pow_mul,neg_sq,one_pow,one_pow]

private theorem pfNull {m:ℕ} {F:Type} [Field F] (A : Matrix (IX m) (IX m) F)
    (h:∀ i j,A i j= -A j i) (i:IX m) (hi:∀ j,A j i=0) : pf A = 0 := by
  unfold pf
  suffices (∑ σ∈mats m,term A σ) = 0 by rw [this,mul_zero]
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨x,rfl⟩ := σ.surjective i
  obtain ⟨j,rfl|rfl⟩ := splitIx x
  · have hz : A (σ (L j)) (σ (R j))=0 := by rw [h,hi,neg_zero]
    unfold term
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hz,mul_zero]
  · unfold term
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (hi _),mul_zero]

theorem pfSquare {m:ℕ} {F:Type} [Field F] (A : Matrix (IX m) (IX m) F)
    (hd:∀ i,A i i=0) (hs:∀ i j,A i j= - A j i)
    (ht : ∀ Q : Matrix (IX m) (IX m) F, pf (Q.transpose*A*Q) = Q.det*pf A) :
    pf A ^ 2 = A.det := by
  by_cases ha:A.det=0
  · obtain ⟨Q,i,hQ,hzero⟩ := singular A ha
    let W := Q.transpose*A*Q
    have hw : W.transpose = -W := by
      have he : A.transpose = -A := Matrix.ext (fun i j => hs j i)
      simp only [W,Matrix.transpose_mul,Matrix.transpose_transpose,he,Matrix.mul_neg,
        Matrix.neg_mul,mul_assoc]
    have hk (i j:IX m) : W i j = -W j i :=
      congrArg (fun X:Matrix (IX m) (IX m) F => X j i) hw
    have hpf := pfNull W hk i hzero
    have hA : pf A=0 := (mul_eq_zero.mp ((ht Q).symm.trans hpf)).resolve_left hQ
    rw [hA,ha,zero_pow (by decide : 2≠0)]
  · obtain ⟨Q,hQ,h⟩ := standard A hd hs ha
    have hpf := pfStand (Q.transpose*A*Q) h
    have hdet := standDet (Q.transpose*A*Q) h
    rw [ht,mul_pow] at hpf
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,mul_right_comm,← sq] at hdet
    exact mul_left_cancel₀ (pow_ne_zero 2 hQ) (hpf.trans hdet.symm)

end H42

namespace HC25
open Set MeasureTheory Metric TopologicalSpace

theorem glueMeas {E G : Type} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure E) (ν : Measure G) (e : OpenPartialHomeomorph E G) (B : Set E)
    (hb : B ⊆ e.source)
    (h : ∀ x ∈ B, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ U ⊆ B ∧
      ∀ S : Set E, MeasurableSet S → S ⊆ U → ν (e '' S) = μ S)
    (S : Set E) (hs : MeasurableSet S) (hsub : S ⊆ B) : ν (e '' S) = μ S := by
  classical
  let ρ := (ν.restrict e.target).map e.symm
  have hr (T : Set E) (ht : MeasurableSet T) (htb : T ⊆ e.source) :
      ρ T = ν (e '' T) := by
    have hm : AEMeasurable e.symm (ν.restrict e.target) :=
      e.continuousOn_symm.aemeasurable e.open_target.measurableSet
    unfold ρ
    rw [Measure.map_apply_of_aemeasurable hm ht,
      Measure.restrict_apply' e.open_target.measurableSet,inter_comm,
      e.image_eq_target_inter_inv_preimage htb]
  choose U ho hu he hm using fun x : B => h x x.property
  have ha : (⋃ x : B, U x) = B := by
    exact Subset.antisymm (iUnion_subset he) fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu _⟩
  obtain ⟨L,hL,hU⟩ := isOpen_iUnion_countable U ho
  have heq : ρ.restrict B = μ.restrict B := by
    rw [← ha,← hU,Measure.restrict_biUnion_congr hL]
    intro i _
    ext T ht
    rw [Measure.restrict_apply ht, Measure.restrict_apply ht]
    have ht' := ht.inter (ho i).measurableSet
    exact (hr _ ht' (inter_subset_right.trans ((he i).trans hb))).trans
      (hm i _ ht' inter_subset_right)
  have hh : ρ.restrict B S = μ.restrict B S := by rw [heq]
  rwa [Measure.restrict_apply hs,Measure.restrict_apply hs,inter_eq_self_of_subset_left hsub,
    hr S hs (hsub.trans hb)] at hh

theorem ballExt {E : Type} [MetricSpace E] [ProperSpace E] [IsUltrametricDist E]
    [MeasurableSpace E] [BorelSpace E] (μ ρ : Measure E) [IsFiniteMeasureOnCompacts μ]
    (x : E) (r : ℝ) (hr : 0 < r)
    (h : ∀ y ∈ ball x r, ∀ s : ℝ, 0 < s → s ≤ r → μ (ball y s) = ρ (ball y s)) :
    μ.restrict (ball x r) = ρ.restrict (ball x r) := by
  have : IsFiniteMeasure (μ.restrict (ball x r)) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let C : Set (Set E) := {S | ∃ (y : E) (t : ℝ), 0 < t ∧ S = ball y t}
  have hc : IsTopologicalBasis C := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · rintro _ ⟨y,t,_,rfl⟩
      exact isOpen_ball
    intro y V hy hv
    obtain ⟨t,ht,ht'⟩ := Metric.isOpen_iff.mp hv y hy
    exact ⟨_,⟨y,t,ht,rfl⟩,mem_ball_self ht,ht'⟩
  have hp : IsPiSystem C := by
    rintro _ ⟨y,t,ht,rfl⟩ _ ⟨z,u,hu,rfl⟩ hn
    rcases IsUltrametricDist.ball_subset_trichotomy y z t u with h|h|h
    · exact ⟨y,t,ht,inter_eq_self_of_subset_left h⟩
    · exact ⟨z,u,hu,inter_eq_self_of_subset_right h⟩
    exact (hn.ne_empty (disjoint_iff_inter_eq_empty.mp h)).elim
  apply ext_of_generate_finite C (BorelSpace.measurable_eq.trans hc.borel_eq_generateFrom) hp
  · rintro _ ⟨y,s,hs,rfl⟩
    rw [Measure.restrict_apply measurableSet_ball,Measure.restrict_apply measurableSet_ball]
    rcases (ball y s ∩ ball x r).eq_empty_or_nonempty with he|⟨z,hy,hx⟩
    · rw [he,measure_empty,measure_empty]
    rw [IsUltrametricDist.ball_eq_of_mem hy, IsUltrametricDist.ball_eq_of_mem hx]
    rcases le_total s r with hsr|hrs
    · rw [inter_eq_self_of_subset_left (ball_subset_ball hsr)]
      exact h z hx s hs hsr
    rw [inter_eq_self_of_subset_right (ball_subset_ball hrs)]
    exact h z hx r hr le_rfl
  · simp only [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact h x (mem_ball_self hr) r hr le_rfl

theorem iso {E : Type} [NormedAddCommGroup E] [ProperSpace E] [IsUltrametricDist E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (e : OpenPartialHomeomorph E E) (B : Set E) (ho : IsOpen B) (hb : B ⊆ e.source)
    (hi : ∀ x ∈ B, ∀ y ∈ B, dist (e x) (e y) = dist x y)
    (S : Set E) (hs : MeasurableSet S) (hsub : S ⊆ B) : μ (e '' S) = μ S := by
  let ρ := (μ.restrict e.target).map e.symm
  have hr (T : Set E) (ht : MeasurableSet T) (htb : T ⊆ B) :
      ρ T = μ (e '' T) := by
    have hm : AEMeasurable e.symm (μ.restrict e.target) :=
      e.continuousOn_symm.aemeasurable e.open_target.measurableSet
    unfold ρ
    rw [Measure.map_apply_of_aemeasurable hm ht,Measure.restrict_apply' e.open_target.measurableSet,
      inter_comm,e.image_eq_target_inter_inv_preimage (htb.trans hb)]
  refine glueMeas μ μ e B hb ?_ S hs hsub
  intro x hx
  obtain ⟨a,ha,ha'⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨b,hb',hb''⟩ := Metric.isOpen_iff.mp (e.isOpen_image_of_subset_source ho hb) (e x)
    (mem_image_of_mem _ hx)
  let r := min a b
  have h0 : 0 < r := lt_min ha hb'
  have h1 : ball x r ⊆ B := (ball_subset_ball (min_le_left a b)).trans ha'
  have h2 : ball (e x) r ⊆ e '' B := (ball_subset_ball (min_le_right a b)).trans hb''
  refine ⟨ball x r,isOpen_ball,mem_ball_self h0,h1,?_⟩
  have h3 : μ.restrict (ball x r) = ρ.restrict (ball x r) := by
    apply ballExt μ ρ x r h0
    intro y hy s _ hsr
    have h4 : ball y s ⊆ B := (ball_subset_ball hsr).trans
      ((IsUltrametricDist.ball_eq_of_mem hy).symm.subset.trans h1)
    have hey : e y ∈ ball (e x) r := by
      rw [mem_ball,hi _ (h1 hy) _ hx]
      exact hy
    have h5 : ball (e y) s ⊆ e '' B := (ball_subset_ball hsr).trans
      ((IsUltrametricDist.ball_eq_of_mem hey).symm.subset.trans h2)
    have he : e '' ball y s = ball (e y) s := by
      ext z
      constructor
      · rintro ⟨z,hz,rfl⟩
        rw [mem_ball,hi _ (h4 hz) _ (h1 hy)]
        exact hz
      intro hz
      obtain ⟨w,hw,rfl⟩ := h5 hz
      rw [mem_ball,hi _ hw _ (h1 hy)] at hz
      exact ⟨w,hz,rfl⟩
    rw [hr _ measurableSet_ball h4,he]
    have htr : (fun z => (e y - y) + z) ⁻¹' ball (e y) s = ball y s := by
      ext z
      change dist (e y - y + z) (e y) < s ↔ dist z y < s
      exact iff_of_eq (congrArg (· < s) (by simpa using dist_add_left (e y - y) z y))
    rw [← htr, measure_preimage_add]
  intro T ht hT
  have heq : μ.restrict (ball x r) T = ρ.restrict (ball x r) T := by rw [h3]
  rw [Measure.restrict_apply ht,Measure.restrict_apply ht,inter_eq_self_of_subset_left hT,
    hr _ ht (hT.trans h1)] at heq
  exact heq.symm
end HC25

namespace H42
open Set MeasureTheory Metric Filter
open scoped Topology NNReal

section
variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]

theorem imageMeas (e : OpenPartialHomeomorph V V) {S : Set V}
    (hs : MeasurableSet S) (hsub : S ⊆ e.source) : MeasurableSet (e '' S) := by
  classical
  rw [e.image_eq_target_inter_inv_preimage hsub]
  have hm := e.symm.continuousOn.measurable_piecewise continuous_zero.continuousOn
    e.open_target.measurableSet
  have hh := e.open_target.measurableSet.inter (hm hs)
  convert hh using 1
  ext x
  by_cases hx : x ∈ e.target <;> simp [hx, Set.piecewise]

private theorem weighted (ν : Measure V) (e : OpenPartialHomeomorph V V)
    (f h : V → ℝ) (hh : ContinuousOn h e.target) {c : ENNReal} (hc : c ≠ ⊤)
    {S : Set V} (hs : MeasurableSet S) (hsub : S ⊆ e.source)
    (hd : ∀ x ∈ S, ENNReal.ofReal (f x) = c * ENNReal.ofReal (h (e x)))
    (hscale : ∀ T : Set V, MeasurableSet T → T ⊆ S → ν (e '' T) = c * ν T) :
    (∫⁻ x in S, ENNReal.ofReal (f x) ∂ν) = ∫⁻ x in e '' S, ENNReal.ofReal (h x) ∂ν := by
  classical
  have he := e.continuousOn.mono hsub
  have ha : AEMeasurable e (ν.restrict S) := he.aemeasurable hs
  have hmap : ν.restrict (e '' S) = c • (ν.restrict S).map e := by
    ext T ht
    have hT : MeasurableSet (e ⁻¹' T ∩ S) := by
      have hm := he.measurable_piecewise continuous_zero.continuousOn hs
      convert (hm ht).inter hs using 1
      ext y
      by_cases hy : y ∈ S <;> simp [hy]
    rw [Measure.restrict_apply ht, smul_apply, Measure.map_apply_of_aemeasurable ha ht,
      Measure.restrict_apply' hs, ← image_preimage_inter]
    exact hscale _ hT inter_subset_right
  let H := fun x => ENNReal.ofReal (e.target.piecewise h 0 x)
  have hH : Measurable H :=
    (hh.measurable_piecewise continuous_zero.continuousOn e.open_target.measurableSet).ennreal_ofReal
  have h1 : ∀ x ∈ S, H (e x) = ENNReal.ofReal (h (e x)) := by
    intro x hx
    simp [H, Set.piecewise, e.map_source (hsub hx)]
  have h2 : Set.EqOn H (fun x => ENNReal.ofReal (h x)) (e '' S) := by
    rintro _ ⟨x,hx,rfl⟩
    exact h1 x hx
  have h3 : Set.EqOn (fun x => ENNReal.ofReal (f x)) (fun x => c * H (e x)) S :=
    fun x hx => (hd x hx).trans (congrArg (c * ·) (h1 x hx).symm)
  rw [setLIntegral_congr_fun hs h3, ← setLIntegral_congr_fun (imageMeas e hs hsub) h2,
    hmap, lintegral_smul_measure, lintegral_map' hH.aemeasurable ha, lintegral_const_mul' _ _ hc]
  rfl

variable [ProperSpace V] [IsUltrametricDist V] {F : Type} [NontriviallyNormedField F]
  [NormedSpace F V]

private theorem scaleAt (ν : Measure V) [ν.IsAddHaarMeasure]
    (hl : ∀ (A:V ≃L[F] V) (S:Set V), MeasurableSet S →
      ν (A '' S)=ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖*ν S)
    (e : OpenPartialHomeomorph V V) (x : V) (hx : x ∈ e.source)
    (A : V ≃L[F] V) (ha : HasStrictFDerivAt e A.toContinuousLinearMap x) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ e.source ∧ ∀ S : Set V, MeasurableSet S → S ⊆ ball x r →
      ν (e '' S) = ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖ * ν S := by
  let g := e.trans A.symm.toHomeomorph.toOpenPartialHomeomorph
  have hg : HasStrictFDerivAt g (ContinuousLinearMap.id F V) x := by
    have hh := A.symm.hasStrictFDerivAt.comp x ha
    have he : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
        ContinuousLinearMap.id F V := by
      ext z
      exact A.symm_apply_apply z
    rw [he] at hh
    exact hh
  obtain ⟨U,hu,h⟩ := hg.approximates_deriv_on_nhds (c := 1/2) (Or.inr (by norm_num))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hu (e.open_source.mem_nhds hx))
  have hb : ball x r ⊆ g.source := fun y hy => ⟨(hr' hy).2,trivial⟩
  have hi : ∀ y ∈ ball x r, ∀ z ∈ ball x r, dist (g y) (g z) = dist y z := by
    intro y hy z hz
    by_cases he : y = z
    · simp [he]
    rw [dist_eq_norm, dist_eq_norm]
    have hlt : ‖g y - g z - (y - z)‖ < ‖y - z‖ := by
      refine (h y (hr' hy).1 z (hr' hz).1).trans_lt ?_
      have hp : 0 < ‖y - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
      norm_num
      linarith
    rw [sub_eq_add_neg _ (y-z)] at hlt
    have h' : ‖g y - g z + -(y-z)‖ < max ‖g y - g z‖ ‖-(y-z)‖ := by
      rw [norm_neg]
      exact hlt.trans_le (le_max_right _ _)
    simpa only [norm_neg] using IsUltrametricDist.norm_eq_of_add_norm_lt_max h'
  refine ⟨r,hr,fun y hy => (hr' hy).2,?_⟩
  intro S hs hsub
  have heq : A '' (g '' S) = e '' S := by
    rw [Set.image_image]
    exact Set.image_congr fun y _ => A.apply_symm_apply (e y)
  rw [← heq, hl A _ (imageMeas g hs (hsub.trans hb)),
    HC25.iso ν g _ isOpen_ball hb hi S hs hsub]

private theorem transform (ν : Measure V) [ν.IsAddHaarMeasure]
    (hl : ∀ (A:V ≃L[F] V) (S:Set V), MeasurableSet S →
      ν (A '' S)=ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖*ν S)
    (e : OpenPartialHomeomorph V V) (f h : V → ℝ)
    (hh : ContinuousOn h e.target)
    (hd : ∀ x ∈ e.source, ∃ A:V ≃L[F] V, HasStrictFDerivAt e A.toContinuousLinearMap x ∧
      f x = ‖LinearMap.det A.toLinearMap‖ * h (e x))
    (S : Set V) (hs : MeasurableSet S) (hsub : S ⊆ e.source) :
    (∫⁻ x in S, ENNReal.ofReal (f x) ∂ν) = ∫⁻ x in e '' S, ENNReal.ofReal (h x) ∂ν := by
  rw [← withDensity_apply _ hs, ← withDensity_apply _ (imageMeas e hs hsub)]
  symm
  refine HC25.glueMeas _ _ e e.source Subset.rfl ?_ S hs hsub
  intro x hx
  obtain ⟨A,ha,_⟩ := hd x hx
  obtain ⟨r,hr,hu,hm⟩ := scaleAt ν hl e x hx A ha
  refine ⟨ball x r,isOpen_ball,mem_ball_self hr,hu,?_⟩
  intro T ht hT
  have hte := hT.trans hu
  rw [withDensity_apply _ (imageMeas e ht hte), withDensity_apply _ ht]
  symm
  refine weighted ν e f h hh (c := ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖)
    ENNReal.ofReal_ne_top ht hte ?_ (fun W hw hW => hm W hw (hW.trans hT))
  intro y hy
  obtain ⟨B,hb,he⟩ := hd y (hte hy)
  obtain ⟨s,hs',_,hm'⟩ := scaleAt ν hl e y (hte hy) B hb
  obtain ⟨t,ht',htu⟩ := Metric.isOpen_iff.mp isOpen_ball y (hT hy)
  let w := min s t
  have hw : 0 < w := lt_min hs' ht'
  have h1 := hm' (ball y w) measurableSet_ball (ball_subset_ball (min_le_left _ _))
  have h2 := hm (ball y w) measurableSet_ball ((ball_subset_ball (min_le_right _ _)).trans htu)
  have heq := (ENNReal.mul_left_inj (measure_ball_pos ν y hw).ne'
    measure_ball_lt_top.ne).mp (h1.symm.trans h2)
  rw [he,ENNReal.ofReal_mul (norm_nonneg _),heq]
end

theorem volumeChange (F : Type) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
    [ProperSpace F] [SecondCountableTopology F] (d : ℕ) :
    let V := Fin d → F
    letI : MeasurableSpace V := borel V
    letI : BorelSpace V := ⟨rfl⟩
    ∀ (ν:Measure V) [ν.IsAddHaarMeasure],
      (∀ (A:V ≃L[F] V) (S:Set V), MeasurableSet S →
        ν (A '' S)=ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖*ν S) →
      ∀ (e : OpenPartialHomeomorph V V) (f h : V → ℝ),
      ContinuousOn f e.source → ContinuousOn h e.target →
      (∀ x ∈ e.source, ∃ A:V ≃L[F] V, HasStrictFDerivAt e A.toContinuousLinearMap x ∧
        f x = ‖LinearMap.det A.toLinearMap‖ * h (e x)) →
      ∀ S : Set V, MeasurableSet S → S ⊆ e.source →
      (∫⁻ x in S, ENNReal.ofReal (f x) ∂ν) = ∫⁻ x in e '' S, ENNReal.ofReal (h x) ∂ν := by
  intro V
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  intro ν _ hl e f h _ hh hd
  exact transform ν hl e f h hh hd
end H42

namespace H42
open Set MeasureTheory

private theorem mImage {E O : Type} [TopologicalSpace E] [TopologicalSpace O]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace O] [BorelSpace O]
    (c : OpenPartialHomeomorph E O) {S : Set E} (hS : MeasurableSet S)
    (h : S ⊆ c.source) : MeasurableSet (c '' S) := by
  rw [c.image_eq_target_inter_inv_preimage h, ← Subtype.image_preimage_coe]
  apply (MeasurableEmbedding.subtype_coe c.open_target.measurableSet).measurableSet_image'
  exact (continuousOn_iff_continuous_domRestrict.mp c.continuousOn_symm).measurable hS

private theorem coverExt {O I : Type} [TopologicalSpace O] [SecondCountableTopology O]
    [MeasurableSpace O] [BorelSpace O] (U : I → Set O)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) {μ ν : Measure O}
    (he : ∀ i (S : Set O), MeasurableSet S → S ⊆ U i → μ S = ν S) : μ = ν := by
  obtain ⟨J,hJ,hcov⟩ := isLindelof_univ.elim_countable_subcover U ho
    (fun x _ => mem_iUnion.mpr (hc x))
  have heq : μ.restrict (⋃ i ∈ J, U i) = ν.restrict (⋃ i ∈ J, U i) := by
    apply (Measure.restrict_biUnion_congr hJ).mpr
    intro i _
    apply Measure.ext
    intro S hS
    rw [Measure.restrict_apply hS,Measure.restrict_apply hS]
    exact he i _ (hS.inter (ho i).measurableSet) inter_subset_right
  simpa [univ_subset_iff.mp hcov] using heq

private theorem paste {O I : Type} [TopologicalSpace O] [SecondCountableTopology O]
    [MeasurableSpace O] [BorelSpace O] (U : I → Set O)
    (ho : ∀ i, IsOpen (U i)) (hc : ∀ x, ∃ i, x ∈ U i) (ν : I → Measure O)
    (he : ∀ i j (S : Set O), MeasurableSet S → S ⊆ U i → S ⊆ U j →
      ν i S = ν j S) :
    ∃ μ : Measure O, ∀ i (S : Set O), MeasurableSet S → S ⊆ U i → μ S = ν i S := by
  cases isEmpty_or_nonempty I with
  | inl e => exact ⟨0,fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover U ho
      (fun x _ => mem_iUnion.mpr (hc x))
    let D := disjointed (fun n => U (f n))
    have hd : ∀ n, MeasurableSet (D n) :=
      MeasurableSet.disjointed (f:=fun n => U (f n)) (fun n => (ho (f n)).measurableSet)
    have hsum (i : I) : ν i = Measure.sum (fun n => (ν i).restrict (D n)) := by
      rw [← Measure.restrict_iUnion (disjoint_disjointed _) hd]
      rw [iUnion_disjointed, univ_subset_iff.mp hf, Measure.restrict_univ]
    refine ⟨Measure.sum (fun n => (ν (f n)).restrict (D n)),?_⟩
    intro i S hS hi
    conv_rhs => rw [hsum i]
    rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS]
    apply tsum_congr
    intro n
    rw [Measure.restrict_apply hS, Measure.restrict_apply hS]
    exact he _ _ _ (hS.inter (hd n))
      (inter_subset_right.trans (disjointed_subset (fun n => U (f n)) n))
      (inter_subset_left.trans hi)

theorem glue {E : Type} [TopologicalSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (O G I : Type)
    [TopologicalSpace O] [T2Space O] [SecondCountableTopology O]
    [MeasurableSpace O] [BorelSpace O] [Group G]
    (c : I → OpenPartialHomeomorph E O) (act : G → O ≃ₜ O) (ρ : I → Measure E)
    (hcover : ∀ z : O, ∃ i, z ∈ (c i).target)
    (h1 : ∀ z : O, act 1 z = z) (hmul : ∀ g h z, act (g*h) z = act g (act h z))
    (hfin : ∀ i x, x ∈ (c i).source → ∃ U : Set E, U ∈ nhds x ∧ ρ i U < ⊤)
    (hpos : ∀ i (U : Set E), IsOpen U → U.Nonempty → U ⊆ (c i).source → 0 < ρ i U)
    (htrans : ∀ g i j (S : Set E), MeasurableSet S → S ⊆ (c i).source →
      act g '' (c i '' S) ⊆ (c j).target →
      ρ i S = ρ j ((c j).symm '' (act g '' (c i '' S)))) :
    ∃! μ : Measure O,
      (∀ i (S : Set E), MeasurableSet S → S ⊆ (c i).source → μ (c i '' S) = ρ i S) ∧
      IsLocallyFiniteMeasure μ ∧
      (∀ U : Set O, IsOpen U → U.Nonempty → 0 < μ U) ∧
      ∀ g : G, MeasurePreserving (act g) μ μ := by
  classical
  let ν := fun i => Measure.map (c i) ((ρ i).restrict (c i).source)
  have ha (i : I) (T : Set O) (hT : MeasurableSet T) (hi : T ⊆ (c i).target) :
      ν i T = ρ i ((c i).symm '' T) := by
    unfold ν
    rw [Measure.map_apply_of_aemeasurable
      ((c i).continuousOn.aemeasurable (c i).open_source.measurableSet) hT,
      Measure.restrict_apply' (c i).open_source.measurableSet,
      (c i).symm_image_eq_source_inter_preimage hi, inter_comm]
  have hback (i : I) (T : Set O) (hT : MeasurableSet T) (hi : T ⊆ (c i).target) :
      MeasurableSet ((c i).symm '' T) ∧ (c i).symm '' T ⊆ (c i).source ∧
      c i '' ((c i).symm '' T) = T :=
    ⟨mImage (c i).symm hT hi, (c i).mapsTo_symm.mono_left hi |>.image_subset,
      (c i).image_symm_image_of_subset_target hi⟩
  have hr (g : G) (i j : I) (T : Set O) (hT : MeasurableSet T)
      (hi : T ⊆ (c i).target) (hj : act g '' T ⊆ (c j).target) :
      ρ i ((c i).symm '' T) = ρ j ((c j).symm '' (act g '' T)) := by
    obtain ⟨hm,hu,he⟩ := hback i T hT hi
    have hh := htrans g i j _ hm hu (by rw [he]; exact hj)
    rw [he] at hh
    exact hh
  have hco (i j : I) (T : Set O) (hT : MeasurableSet T) (hi : T ⊆ (c i).target)
      (hj : T ⊆ (c j).target) : ν i T = ν j T := by
    rw [ha _ _ hT hi, ha _ _ hT hj]
    have hid : act 1 '' T = T := by
      rw [show (act 1 : O → O) = id from funext h1, image_id]
    simpa only [hid] using hr 1 i j T hT hi (hid.symm ▸ hj)
  obtain ⟨μ,hμ⟩ := paste (fun i => (c i).target) (fun i => (c i).open_target) hcover ν hco
  have he (i : I) (T : Set O) (hT : MeasurableSet T) (hi : T ⊆ (c i).target) :
      μ T = ρ i ((c i).symm '' T) := (hμ i T hT hi).trans (ha i T hT hi)
  have hc (i : I) (S : Set E) (hS : MeasurableSet S) (hi : S ⊆ (c i).source) :
      μ (c i '' S) = ρ i S := by
    rw [he _ _ (mImage (c i) hS hi) ((c i).mapsTo.mono_left hi).image_subset]
    exact congrArg (ρ i) ((c i).symm_image_image_of_subset_source hi)
  refine ⟨μ,⟨hc,⟨?_⟩,?_,?_⟩,?_⟩
  · intro z
    obtain ⟨i,hi⟩ := hcover z
    have hx := (c i).mapsTo_symm hi
    obtain ⟨U,hU,hu⟩ := hfin i _ hx
    obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp
      (Filter.inter_mem hU ((c i).open_source.mem_nhds hx))
    have hs := hV.trans inter_subset_right
    refine ⟨c i '' V, ((c i).isOpen_image_of_subset_source hVo hs).mem_nhds
      ⟨_,hxV,(c i).right_inv hi⟩,?_⟩
    rw [hc i V hVo.measurableSet hs]
    exact (measure_mono (hV.trans inter_subset_left)).trans_lt hu
  · rintro U hU ⟨z,hz⟩
    obtain ⟨i,hi⟩ := hcover z
    have hu := hU.inter (c i).open_target
    apply lt_of_lt_of_le _ (measure_mono (μ:=μ) (inter_subset_left (s:=U) (t:=(c i).target)))
    rw [he i _ hu.measurableSet inter_subset_right]
    exact hpos i _ ((c i).isOpen_image_symm_of_subset_target hu inter_subset_right)
      (Set.Nonempty.image _ ⟨z,hz,hi⟩) ((c i).mapsTo_symm.mono_left inter_subset_right).image_subset
  · intro g
    have hm := (act g).continuous.measurable
    refine ⟨hm,?_⟩
    apply coverExt (fun ij : I × I =>
      (act g⁻¹) ⁻¹' (c ij.1).target ∩ (c ij.2).target)
    · intro ij
      exact ((c ij.1).open_target.preimage (act g⁻¹).continuous).inter (c ij.2).open_target
    · intro z
      obtain ⟨i,hi⟩ := hcover (act g⁻¹ z)
      obtain ⟨j,hj⟩ := hcover z
      exact ⟨(i,j),hi,hj⟩
    · rintro ⟨i,j⟩ S hS hs
      have hi : act g ⁻¹' S ⊆ (c i).target := by
        intro z hz
        have hh : act g⁻¹ (act g z) ∈ (c i).target := (hs hz).1
        rwa [← hmul,inv_mul_cancel,h1] at hh
      have hj : S ⊆ (c j).target := hs.trans inter_subset_right
      have hi' := image_preimage_eq S (act g).surjective
      rw [Measure.map_apply hm hS, he i _ (hm hS) hi, he j S hS hj]
      simpa only [hi'] using hr g i j _ (hm hS) hi (by rw [hi']; exact hj)
  · intro μ' hμ'
    apply coverExt (fun i => (c i).target) (fun i => (c i).open_target) hcover
    intro i S hS hi
    obtain ⟨hm,hu,hh⟩ := hback i S hS hi
    rw [he i S hS hi, ← hμ'.1 _ _ hm hu, hh]

end H42

namespace H42
open MeasureTheory Set Metric Filter
open scoped Topology

theorem volume (F:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] (m:ℕ) :
 let V := Fin (m+m) → F
 letI : MeasurableSpace V := borel V
 letI : BorelSpace V := ⟨rfl⟩
 let N := Fin (m+m)
 ∀ (pf : Matrix N N F → F),
 (∀ (X : Type) [TopologicalSpace X] (J : X → Matrix N N F) (U : Set X),
    (∀ a b, ContinuousOn (fun x => J x a b) U) → ContinuousOn (fun x => pf (J x)) U) →
 (∀ A:Matrix N N F,
   (∀ i,A i i=0) → (∀ i j,A i j= -A j i) →
   pf A^2=Matrix.det A ∧
   ∀ Q:Matrix N N F,pf (Q.transpose*A*Q)=Matrix.det Q*pf A) →
 (0< m → ∀ (O G I:Type) [TopologicalSpace O] [T2Space O]
   [SecondCountableTopology O] [MeasurableSpace O] [BorelSpace O] [Group G]
   (c:I → OpenPartialHomeomorph V O) (act:G → O ≃ₜ O)
   (J:I → V → Matrix N N F)
   (ν:MeasureTheory.Measure V) [ν.IsAddHaarMeasure],
   (∀ z:O,∃ i,z∈(c i).target) →
   (∀ z:O,act 1 z=z) → (∀ g h z,act (g*h) z=act g (act h z)) →
   (∀ i a b,ContinuousOn (fun x => J i x a b) (c i).source) →
   (∀ i x,x∈(c i).source →
     (∀ a,J i x a a=0) ∧ (∀ a b,J i x a b= -J i x b a) ∧ Matrix.det (J i x)≠0) →
   (∀ (A:V ≃L[F] V) (S:Set V),MeasurableSet S →
     ν (A '' S)=ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖*ν S) →
   (∀ g i j x,x∈(c i).source → act g (c i x)∈(c j).target →
     ∃ A:V ≃L[F] V,
       HasStrictFDerivAt ((c j).symm ∘ act g ∘ c i) A.toContinuousLinearMap x ∧
       J i x=(LinearMap.toMatrix' A.toLinearMap).transpose*
         J j ((c j).symm (act g (c i x)))*(LinearMap.toMatrix' A.toLinearMap)) →
   ∃! μ:MeasureTheory.Measure O,
     (∀ i (S:Set V),MeasurableSet S → S⊆(c i).source →
       μ (c i '' S)=∫⁻ x in S,ENNReal.ofReal ‖pf (J i x)‖ ∂ν) ∧
     MeasureTheory.IsLocallyFiniteMeasure μ ∧
     (∀ U:Set O,IsOpen U → U.Nonempty → 0<μ U) ∧
     ∀ g:G,MeasureTheory.MeasurePreserving (act g) μ μ)  := by
  classical
  intro V
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  intro N pf hcont hpf _ O G I _ _ _ _ _ _ c act J ν _ hcover h1 hmul hJ hsk hl hder
  let f := fun i x => ‖pf (J i x)‖
  let ρ := fun i => ν.withDensity (fun x => ENNReal.ofReal (f i x))
  have hc (i : I) : ContinuousOn (f i) (c i).source :=
    (hcont V (J i) _ (hJ i)).norm
  have hp (i : I) (x : V) (hx : x ∈ (c i).source) : 0 < f i x := by
    obtain ⟨ha,hb,hd⟩ := hsk i x hx
    apply norm_pos_iff.mpr
    intro hz
    apply hd
    rw [← (hpf _ ha hb).1,hz]
    norm_num
  have hlocal (i : I) (x : V) (hx : x ∈ (c i).source) (U : Set V) (hu : U ∈ 𝓝 x) :
      ∃ T : Set V, T ∈ 𝓝 x ∧ T ⊆ U ∧ 0 < ρ i T ∧ ρ i T < ⊤ := by
    have ht := (hc i).continuousAt ((c i).open_source.mem_nhds hx)
    have hx' := hp i x hx
    have ho := Ioo_mem_nhds (show f i x / 2 < f i x by linarith)
      (show f i x < f i x + 1 by linarith)
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hu (ht.preimage_mem_nhds ho))
    refine ⟨ball x r,ball_mem_nhds _ hr,fun y hy => (hb hy).1,?_⟩
    unfold ρ
    rw [withDensity_apply _ measurableSet_ball]
    constructor
    · have h := setLIntegral_mono' (μ := ν) measurableSet_ball
        (f := fun _ => ENNReal.ofReal (f i x / 2))
        (g := fun y => ENNReal.ofReal (f i y))
        (fun y hy => ENNReal.ofReal_le_ofReal (hb hy).2.1.le)
      rw [setLIntegral_const] at h
      exact (pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (show 0 < f i x / 2 by linarith)).ne' (measure_ball_pos ν x hr).ne')).trans_le h
    have h := setLIntegral_mono' (μ := ν) measurableSet_ball
      (f := fun y => ENNReal.ofReal (f i y))
      (g := fun _ => ENNReal.ofReal (f i x + 1))
      (fun y hy => ENNReal.ofReal_le_ofReal (hb hy).2.2.le)
    rw [setLIntegral_const] at h
    exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have hfin (i : I) (x : V) (hx : x ∈ (c i).source) :
      ∃ U : Set V, U ∈ 𝓝 x ∧ ρ i U < ⊤ := by
    obtain ⟨T,ht,_,_,hf⟩ := hlocal i x hx univ univ_mem
    exact ⟨T,ht,hf⟩
  have hpos (i : I) (U : Set V) (hu : IsOpen U) (hn : U.Nonempty)
      (hs : U ⊆ (c i).source) : 0 < ρ i U := by
    obtain ⟨x,hx⟩ := hn
    obtain ⟨T,_,ht,hp',_⟩ := hlocal i x (hs hx) U (hu.mem_nhds hx)
    exact hp'.trans_le (measure_mono ht)
  have htrans (g : G) (i j : I) (S : Set V) (hs : MeasurableSet S)
      (hi : S ⊆ (c i).source) (hj : act g '' (c i '' S) ⊆ (c j).target) :
      ρ i S = ρ j ((c j).symm '' (act g '' (c i '' S))) := by
    let e := ((c i).trans (act g).toOpenPartialHomeomorph).trans (c j).symm
    have hu : S ⊆ e.source := by
      intro x hx
      exact ⟨⟨hi hx,trivial⟩,hj ⟨c i x,⟨x,hx,rfl⟩,rfl⟩⟩
    have hsub : e.source ⊆ (c i).source := fun _ hx => hx.1.1
    have hsub' : e.target ⊆ (c j).source := fun _ hx => hx.1
    have he : (c j).symm '' (act g '' (c i '' S)) = e '' S := by
      rw [Set.image_image,Set.image_image]
      rfl
    unfold ρ
    rw [he,withDensity_apply _ hs,withDensity_apply _ (imageMeas e hs hu)]
    refine H42.volumeChange F (m+m) ν hl e (f i) (f j) ((hc i).mono hsub)
      ((hc j).mono hsub') ?_ S hs hu
    intro x hx
    obtain ⟨A,ha,hb⟩ := hder g i j x (hsub hx) hx.2
    refine ⟨A,ha,?_⟩
    obtain ⟨ha',hb',_⟩ := hsk j (e x) (hsub' (e.map_source hx))
    change J i x = (LinearMap.toMatrix' A.toLinearMap).transpose * J j (e x) *
      (LinearMap.toMatrix' A.toLinearMap) at hb
    unfold f
    rw [hb,(hpf _ ha' hb').2,LinearMap.det_toMatrix',norm_mul]
  have hex := glue O G I c act ρ hcover h1 hmul hfin hpos htrans
  simpa only [ρ,f,withDensity_apply'] using hex

end H42

namespace H42

theorem pfAll {F : Type} [Field F] {m : ℕ} (A : Matrix (IX m) (IX m) F)
    (hd : ∀ i, A i i = 0) (hs : ∀ i j, A i j = -A j i) :
    pf A ^ 2 = A.det ∧ ∀ Q : Matrix (IX m) (IX m) F, pf (Q.transpose*A*Q) = Q.det * pf A := by
  suffices ht : ∀ Q : Matrix (IX m) (IX m) F, pf (Q.transpose*A*Q) = Q.det * pf A from
    ⟨pfSquare A hd hs ht, ht⟩
  intro Q
  unfold pf
  rw [changeSum A hd hs Q,mul_left_comm]

theorem pfCont {F : Type} [NontriviallyNormedField F] {m : ℕ}
    (X : Type) [TopologicalSpace X] (J : X → Matrix (IX m) (IX m) F) (U : Set X)
    (h : ∀ a b, ContinuousOn (fun x => J x a b) U) : ContinuousOn (fun x => pf (J x)) U := by
  unfold pf term
  apply continuousOn_const.mul
  apply continuousOn_finsetSum
  intro σ _
  apply continuousOn_const.mul
  apply continuousOn_finsetProd
  exact fun i _ => h _ _

end H42

theorem Conjectures.EdgePublic.HcRationalOrbitPfaffianVolume : (by
  classical
  exact (∀ (F:Type) [NontriviallyNormedField F] [CompleteSpace F]
 [IsUltrametricDist F] [ProperSpace F] [SecondCountableTopology F] (m:ℕ),
 let V := Fin (m+m) → F
 letI : MeasurableSpace V := borel V
 letI : BorelSpace V := ⟨rfl⟩
 let N := Fin (m+m)
 let pairs := fun (σ:Equiv.Perm N) (i:Fin m) =>
   (σ (Fin.castAdd m i),σ (Fin.natAdd m i))
 let matchings := Finset.univ.filter (fun σ:Equiv.Perm N =>
   (∀ i, (pairs σ i).1<(pairs σ i).2) ∧ StrictMono (fun i => (pairs σ i).1))
 let pf := fun A:Matrix N N F => (-1:F)^(m*(m-1)/2)*
   ∑ σ∈matchings, (((Equiv.Perm.sign σ:ℤˣ):ℤ):F)*∏ i, A (pairs σ i).1 (pairs σ i).2
 (∀ (E:Type) [AddCommGroup E] [Module F E] [FiniteDimensional F E]
   (br:E →ₗ[F] E →ₗ[F] E) (B:E →ₗ[F] E →ₗ[F] F),
   (∀ A,br A A=0) →
   (∀ A X Y,br A (br X Y)=br (br A X) Y+br X (br A Y)) →
   (∀ X Y,B X Y=B Y X) →
   (∀ X,(∀ Y,B X Y=0) → X=0) →
   (∀ A X Y,B (br A X) Y+B X (br A Y)=0) →
   ∀ Z:E,
   let T := LinearMap.range (br.flip Z)
   (∃! ω:T →ₗ[F] T →ₗ[F] F,
     (∀ A C:E,ω ⟨br A Z,⟨A,rfl⟩⟩ ⟨br C Z,⟨C,rfl⟩⟩=B Z (br A C)) ∧
     (∀ u:T,ω u u=0) ∧ (∀ u:T,(∀ v:T,ω u v=0) → u=0)) ∧
   Even (Module.finrank F T) ∧
   ∀ g:E ≃ₗ[F] E,
   (∀ A C,g (br A C)=br (g A) (g C)) →
   (∀ A C,B (g A) (g C)=B A C) →
   ∀ A C,B (g Z) (br (g A) (g C))=B Z (br A C)) ∧
 (∀ A:Matrix N N F,
   (∀ i,A i i=0) → (∀ i j,A i j= -A j i) →
   pf A^2=Matrix.det A ∧
   ∀ Q:Matrix N N F,pf (Q.transpose*A*Q)=Matrix.det Q*pf A) ∧
 (0< m → ∀ (O G I:Type) [TopologicalSpace O] [T2Space O]
   [SecondCountableTopology O] [MeasurableSpace O] [BorelSpace O] [Group G]
   (c:I → OpenPartialHomeomorph V O) (act:G → O ≃ₜ O)
   (J:I → V → Matrix N N F)
   (ν:MeasureTheory.Measure V) [ν.IsAddHaarMeasure],
   (∀ z:O,∃ i,z∈(c i).target) →
   (∀ z:O,act 1 z=z) → (∀ g h z,act (g*h) z=act g (act h z)) →
   (∀ i a b,ContinuousOn (fun x => J i x a b) (c i).source) →
   (∀ i x,x∈(c i).source →
     (∀ a,J i x a a=0) ∧ (∀ a b,J i x a b= -J i x b a) ∧ Matrix.det (J i x)≠0) →
   (∀ (A:V ≃L[F] V) (S:Set V),MeasurableSet S →
     ν (A '' S)=ENNReal.ofReal ‖LinearMap.det A.toLinearMap‖*ν S) →
   (∀ g i j x,x∈(c i).source → act g (c i x)∈(c j).target →
     ∃ A:V ≃L[F] V,
       HasStrictFDerivAt ((c j).symm ∘ act g ∘ c i) A.toContinuousLinearMap x ∧
       J i x=(LinearMap.toMatrix' A.toLinearMap).transpose*
         J j ((c j).symm (act g (c i x)))*(LinearMap.toMatrix' A.toLinearMap)) →
   ∃! μ:MeasureTheory.Measure O,
     (∀ i (S:Set V),MeasurableSet S → S⊆(c i).source →
       μ (c i '' S)=∫⁻ x in S,ENNReal.ofReal ‖pf (J i x)‖ ∂ν) ∧
     MeasureTheory.IsLocallyFiniteMeasure μ ∧
     (∀ U:Set O,IsOpen U → U.Nonempty → 0<μ U) ∧
     ∀ g:G,MeasureTheory.MeasurePreserving (act g) μ μ) ∧
 (∀ (X G:Type) [MeasurableSpace X] [Group G] (act:G → X → X) (z:X),
   (∀ g,Measurable (act g)) → (∀ g,act g z=z) →
   ∀ g,MeasureTheory.MeasurePreserving (act g)
     (MeasureTheory.Measure.dirac z) (MeasureTheory.Measure.dirac z)))) := by
  classical
  intro F _ _ _ _ _ m
  exact ⟨H42.lie F, H42.pfAll, H42.volume F m H42.pf H42.pfCont H42.pfAll, H42.dirac⟩
