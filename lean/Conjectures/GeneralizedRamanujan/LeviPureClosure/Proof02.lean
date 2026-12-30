import Conjectures.GeneralizedRamanujan.LeviPureClosure.Proof01

section SourceNonconstantJet
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {A : Type} [CommRing A] [Algebra K A]

variable [IsAlgClosed K] [CharZero K] [IsDomain A] [Algebra.FiniteType K A]

theorem nonconstant_jet (a u : A) (ha : ∀ c : K, algebraMap K A c ≠ a) (hu : u ≠ 0) :
    ∃ e : A →ₐ[K] DualNumber K, (e a).snd = 1 ∧ (e u).fst ≠ 0 := by
  let E := FractionRing A
  have : Algebra.EssFiniteType A E :=
    Algebra.EssFiniteType.of_isLocalization _ (nonZeroDivisors A)
  have : Algebra.EssFiniteType K E := Algebra.EssFiniteType.comp K A E
  let i : A →ₐ[K] E := IsScalarTower.toAlgHom K A E
  have hinj : Function.Injective i := IsFractionRing.injective A E
  have h : Transcendental K (i a) := by
    intro h
    let v : integralClosure K E := ⟨i a,h.isIntegral⟩
    obtain ⟨c,hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)).2 v
    apply ha c
    apply hinj
    rw [i.commutes]
    exact congrArg Subtype.val hc
  obtain ⟨d,hd,k⟩ := field_jet _ h
  apply specialize_nonzero (d.comp i) a u k
  rw [AlgHom.comp_apply,hd]
  exact (map_ne_zero_iff i hinj).mpr hu

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceNonconstantJet

section SourceProportionalJets
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open TrivSqZeroExt
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {A : Type} [CommRing A] [Algebra K A]

theorem quotient_test (b q : DualNumber K) (hb : b.fst ≠ 0) (hq : q.snd = 1) :
    (b*q).snd * b.fst ≠ (b*q).fst * b.snd := by
  change (b.fst * q.snd + b.snd * q.fst) * b.fst ≠ b.fst * q.fst * b.snd
  rw [hq]
  intro h
  apply mul_ne_zero hb hb
  linear_combination h

theorem proportional_of_jets [IsAlgClosed K] [CharZero K] [IsDomain A] [Algebra.FiniteType K A]
    (a b : A) (hb : b ≠ 0)
    (h : ∀ d : A →ₐ[K] DualNumber K, (d b).fst ≠ 0 →
      (d a).snd * (d b).fst = (d a).fst * (d b).snd) :
    ∃ c : K, a = b * algebraMap K A c := by
  let B := Localization.Away b
  have : IsDomain B := Localization.Away.isDomain hb
  have : Algebra.FiniteType K B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let i := IsScalarTower.toAlgHom K A B
  have inj : Function.Injective i := IsLocalization.injective B
    (powers_le_nonZeroDivisors_of_noZeroDivisors hb)
  let q := IsLocalization.Away.invSelf b (S := B) * i a
  have e : i a = i b * q := by
    change i a = algebraMap A B b * _
    unfold q
    rw [← mul_assoc,IsLocalization.Away.mul_invSelf,one_mul]
  by_contra! hn
  have nc (c : K) : algebraMap K B c ≠ q := by
    intro k
    apply hn c
    apply inj
    rw [map_mul,i.commutes,k,← e]
  obtain ⟨d,hd,he⟩ := nonconstant_jet q (i b) nc ((map_ne_zero_iff i inj).mpr hb)
  have t := h (d.comp i) he
  rw [AlgHom.comp_apply,AlgHom.comp_apply,e,map_mul] at t
  exact quotient_test (d (i b)) (d q) he hd t

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceProportionalJets

section SourceSeparatedKernel
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {A X : Type} [CommRing A] [Algebra ℂ A] (ev : X → A →ₐ[ℂ] ℂ)

inductive Separated : ℕ → (X → A) → Prop where
  | zero : Separated 0 (fun _ => 0)
  | step {n : ℕ} {f : X → A} (a b : A) (h : Separated n f) :
      Separated (n+1) (fun y => (ev y b) • a + f y)

variable {ev} {n : ℕ} {f : X → A}

theorem Separated.flip (h : Separated ev n f) (x : X) :
    ∃ q : A, ∀ y, ev x (f y) = ev y q := by
  induction h with
  | zero => exact ⟨0,fun _ => by simp⟩
  | @step n f a b _ ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨(ev x a) • b + q,?_⟩
    intro y
    rw [map_add,map_add,map_smul,map_smul,hq,smul_eq_mul,smul_eq_mul,mul_comm]

theorem Separated.applyLinear (h : Separated ev n f) (l : A →ₗ[ℂ] A) :
    Separated ev n (fun y => l (f y)) := by
  induction h with
  | zero =>
    simp only [map_zero]
    exact .zero
  | step a b _ ih =>
    simp only [map_add,map_smul]
    exact .step _ _ ih

theorem Separated.pointwise_zero [IsDomain A] (h : Separated ev n f)
    (det : ∀ p : A, (∀ x, ev x p = 0) → p = 0)
    (a : A) (ha : a ≠ 0) (d : ∀ y, ev y (f y) = 0)
    (line : ∀ y, ∃ c : ℂ, f y = a * algebraMap ℂ A c) : ∀ y, f y = 0 := by
  intro y
  apply det
  intro x
  obtain ⟨q,hq⟩ := h.flip x
  have e : a * q = 0 := by
    apply det
    intro z
    obtain ⟨c,hc⟩ := line z
    have k := d z
    rw [hc,map_mul,AlgHom.commutes,show algebraMap ℂ ℂ c = c from rfl] at k
    rw [map_mul,← hq,hc,map_mul,AlgHom.commutes,show algebraMap ℂ ℂ c = c from rfl,
      mul_left_comm,k,mul_zero]
  rw [hq,(mul_eq_zero.mp e).resolve_left ha,map_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceSeparatedKernel

section SourceFiniteSeparated
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {A X : Type} [CommRing A] [Algebra ℂ A] (ev : X → A →ₐ[ℂ] ℂ)

def FiniteSum (f : X → A) : Prop := ∃ n, Separated ev n f

theorem tensor_piece (a b : A) : FiniteSum ev (fun y => ev y b • a) := by
  refine ⟨1,?_⟩
  simpa only [add_zero] using Separated.step a b (Separated.zero (ev := ev))

theorem tensor_const (a : A) : FiniteSum ev (fun _ => a) := by
  simpa only [map_one,one_smul] using tensor_piece ev a 1

variable {ev} {f g : X → A}

theorem FiniteSum.add (h : FiniteSum ev f) (k : FiniteSum ev g) :
    FiniteSum ev (fun x => f x + g x) := by
  obtain ⟨n,h⟩ := h
  induction h with
  | zero => simpa only [zero_add] using k
  | step a b _ ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨m+1,?_⟩
    simp only [add_assoc]
    exact .step a b hm

theorem FiniteSum.piece_mul (a b : A) (h : FiniteSum ev f) :
    FiniteSum ev (fun x => ev x b • a * f x) := by
  obtain ⟨n,h⟩ := h
  induction h with
  | zero => simpa only [mul_zero] using tensor_const ev (0 : A)
  | @step n g c d _ ih =>
    simp only [mul_add]
    apply FiniteSum.add _ ih
    simpa only [map_mul,← smul_smul,smul_mul_assoc,mul_smul_comm] using tensor_piece ev (a*c) (d*b)

theorem FiniteSum.mul (h : FiniteSum ev f) (k : FiniteSum ev g) :
    FiniteSum ev (fun x => f x * g x) := by
  obtain ⟨n,h⟩ := h
  induction h with
  | zero => simpa only [zero_mul] using tensor_const ev (0 : A)
  | step a b _ ih =>
    simp only [add_mul]
    exact (k.piece_mul a b).add ih

theorem FiniteSum.sum {ι : Type} (s : Finset ι) (f : ι → X → A)
    (h : ∀ i, FiniteSum ev (f i)) : FiniteSum ev (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tensor_const ev (0 : A)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceFiniteSeparated

section SourceEnoughDirections
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {A X : Type} [CommRing A] [Algebra ℂ A] (ev : X → A →ₐ[ℂ] ℂ)

def Along (R : X → X → Prop) (l : A →ₗ[ℂ] A) : Prop :=
  ∀ (y : X) (p : A), (∀ x, R x y → ev x p = 0) → ∀ x, R x y → ev x (l p) = 0

def EnoughDirections (R : X → X → Prop) : Prop :=
  ∀ d : A →ₐ[ℂ] DualNumber ℂ, ∃ (x : X) (l : A →ₗ[ℂ] A), Along ev R l ∧
    (∀ p, (d p).fst = ev x p) ∧ ∀ p, (d p).snd = ev x (l p)

def eliminateLine (a : A) (l : A →ₗ[ℂ] A) : A →ₗ[ℂ] A :=
  a • l - l a • LinearMap.id

theorem eliminate_apply (a p : A) (l : A →ₗ[ℂ] A) :
    eliminateLine a l p = a * l p - l a * p := rfl

variable {ev} {R : X → X → Prop}

theorem Along.eliminate (a : A) {l : A →ₗ[ℂ] A} (h : Along ev R l) :
    Along ev R (eliminateLine a l) := by
  intro y p hp x hx
  rw [eliminate_apply,map_sub,map_mul,map_mul,h y p hp x hx,hp x hx,mul_zero,mul_zero,sub_self]

theorem EnoughDirections.ratio [IsDomain A] [Algebra.FiniteType ℂ A] (hd : EnoughDirections ev R)
    (p a : A) (ha : a ≠ 0)
    (h : ∀ l : A →ₗ[ℂ] A, Along ev R l → eliminateLine a l p = 0) :
    ∃ c : ℂ, p = a * algebraMap ℂ A c := by
  apply proportional_of_jets p a ha
  intro d _
  obtain ⟨x,l,hl,hf,hs⟩ := hd d
  have e := h l hl
  rw [eliminate_apply,sub_eq_zero] at e
  rw [hs,hf,hf,hs,mul_comm,← map_mul,e,map_mul,mul_comm]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceEnoughDirections

section SourceJetRigidity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {A X : Type} [CommRing A] [Algebra ℂ A] (ev : X → A →ₐ[ℂ] ℂ)

variable {ev} {R : X → X → Prop}

theorem EnoughDirections.rigidity [IsDomain A] [Algebra.FiniteType ℂ A]
    (hd : EnoughDirections ev R) (det : ∀ p : A, (∀ x, ev x p = 0) → p = 0)
    (hr : ∀ x, R x x) (n : ℕ) (f : X → A) (h : Separated ev n f)
    (hz : ∀ y x, R x y → ev x (f y) = 0) : ∀ y, f y = 0 := by
  induction n generalizing f with
  | zero =>
    cases h
    exact fun _ => rfl
  | succ n ih =>
    cases h with
    | @step _ g a b hg =>
      by_cases ha : a = 0
      · simp only [ha,smul_zero,zero_add] at hz ⊢
        exact ih g hg hz
      apply (Separated.step a b hg).pointwise_zero det a ha (fun y => hz y y (hr y))
      intro y
      apply hd.ratio _ _ ha
      intro l hl
      have k (z : X) : eliminateLine a l (ev z b • a + g z) = eliminateLine a l (g z) := by
        rw [map_add,map_smul,show eliminateLine a l a = 0 by
          rw [eliminate_apply,mul_comm,sub_self],smul_zero,zero_add]
      rw [k]
      apply ih _ (hg.applyLinear (eliminateLine a l)) _ y
      intro w x hx
      rw [← k]
      exact hl.eliminate a w _ (hz w) x hx

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceJetRigidity

section SourcePrincipalOpenGeneration
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {m : ℕ} {K : Type} [Field K]

def leftSlots (a : MatGroup m K) (i : MatrixSlot m) : Reg m K :=
  if i.1 then ∑ j, C (a.val i.2.1 j) * X (true,j,i.2.2)
  else ∑ j, X (false,i.2.1,j) * C ((a⁻¹).val j i.2.2)

theorem eval_leftSlots (a x : MatGroup m K) (i : MatrixSlot m) :
    eval (entriesInv x) (leftSlots a i) = entriesInv (a*x) i := by
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [entriesInv,leftSlots,Matrix.mul_apply]

theorem eval_leftShift (a x : MatGroup m K) (p : Reg m K) :
    eval (entriesInv x) (bind₁ (leftSlots a) p) = eval (entriesInv (a*x)) p := by
  have h := aeval_bind₁ (entriesInv x) (leftSlots a) p
  simpa only [aeval_eq_eval,eval_leftSlots] using h

theorem open_quotients {J : Subgroup (MatGroup m K)} (hj : ZIrreducible J)
    (p : Reg m K) (hp : ∃ y ∈ J, eval (entriesInv y) p ≠ 0) (a : MatGroup m K) (ha : a ∈ J) :
    ∃ x ∈ J, ∃ y ∈ J, eval (entriesInv x) p ≠ 0 ∧ eval (entriesInv y) p ≠ 0 ∧ a = x*y⁻¹ := by
  have hq : ∃ y ∈ J, eval (entriesInv y) (bind₁ (leftSlots a) p) ≠ 0 := by
    obtain ⟨y,hy,e⟩ := hp
    exact ⟨a⁻¹*y,J.mul_mem (J.inv_mem ha) hy,by rw [eval_leftShift,mul_inv_cancel_left]; exact e⟩
  obtain ⟨y,hy,ey,ex⟩ := hj p _ hp hq
  rw [eval_leftShift] at ex
  exact ⟨a*y,J.mul_mem ha hy,y,hy,ex,ey,(mul_inv_cancel_right _ _).symm⟩

theorem generate_of_open {J L : Subgroup (MatGroup m K)} (hj : ZIrreducible J)
    (p : Reg m K) (hp : ∃ y ∈ J, eval (entriesInv y) p ≠ 0)
    (h : ∀ x ∈ J, eval (entriesInv x) p ≠ 0 → x ∈ L) : J ≤ L := by
  intro a ha
  obtain ⟨x,hx,y,hy,ex,ey,e⟩ := open_quotients hj p hp a ha
  rw [e]
  exact L.mul_mem (h x hx ex) (L.inv_mem (h y hy ey))

end
end ResearchSupport.Defs.Ramanujan.C3
end SourcePrincipalOpenGeneration

section SourcePointPatch
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open PrimeSpectrum
variable {K A S : Type} [Field K] [CommRing A] [CommRing S]
    [Algebra K A] [Algebra K S] [Algebra.FiniteType K S]

theorem point_patch [IsAlgClosed K] [IsNoetherianRing A] [IsDomain S] (f : A →ₐ[K] S) :
    ∃ p : A, f p ≠ 0 ∧ ∀ y : A →ₐ[K] K, RingHom.ker f ≤ RingHom.ker y →
      y p ≠ 0 → ∃ g : S →ₐ[K] K, g.comp f = y := by
  obtain ⟨p,hp,h⟩ := prime_patch f
  refine ⟨p,hp,?_⟩
  intro y hy he
  obtain ⟨z,hz⟩ := h ⟨RingHom.ker y,RingHom.ker_isPrime y⟩ hy he
  obtain ⟨g,hg⟩ := point_over_prime (K := K) z
  refine ⟨g,?_⟩
  have k : RingHom.ker y = Ideal.comap f.toRingHom z.asIdeal :=
    congrArg PrimeSpectrum.asIdeal hz.symm
  ext x
  have e : x - algebraMap K A (y x) ∈ RingHom.ker y := by
    rw [RingHom.mem_ker,map_sub,y.commutes,show algebraMap K K (y x) = y x from rfl,sub_self]
  rw [k] at e
  have a : g (f (x - algebraMap K A (y x))) = 0 := hg e
  simpa only [map_sub,f.commutes,g.commutes,show algebraMap K K (y x) = y x from rfl,sub_eq_zero,AlgHom.comp_apply] using a

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourcePointPatch

section SourceMatrixImageOpen
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open PrimeSpectrum

open MvPolynomial
variable {K S : Type} [Field K] [IsAlgClosed K] [CommRing S] [Algebra K S]
    [Algebra.FiniteType K S] [IsDomain S] {m : ℕ}

def pointEval (x : MatGroup m K) : Reg m K →ₐ[K] K := aeval (entriesInv x)

omit [IsAlgClosed K] in
theorem pointEval_injective : Function.Injective (pointEval (K := K) (m := m)) := by
  intro x y h
  apply Units.ext
  ext i j
  have k := DFunLike.congr_fun h (X (true,i,j))
  simpa [pointEval,entriesInv] using k

theorem matrix_image_open (J : Subgroup (MatGroup m K)) (f : Reg m K →ₐ[K] S)
    (hd : ∀ p : Reg m K, (∀ g : S →ₐ[K] K, g (f p) = 0) →
      ∀ x ∈ J, eval (entriesInv x) p = 0)
    (hi : ∀ p : Reg m K, (∀ x ∈ J, eval (entriesInv x) p = 0) → f p = 0) :
    ∃ p : Reg m K, (∃ x ∈ J, eval (entriesInv x) p ≠ 0) ∧
      ∀ x ∈ J, eval (entriesInv x) p ≠ 0 → ∃ g : S →ₐ[K] K, g.comp f = pointEval x := by
  obtain ⟨p,hp,h⟩ := point_patch f
  refine ⟨p,?_,?_⟩
  · by_contra! hn
    exact hp (hi p hn)
  intro x hx he
  refine h (pointEval x) ?_ ?_
  · intro q hq
    rw [RingHom.mem_ker] at hq ⊢
    simpa only [pointEval,aeval_eq_eval] using hd q (by simp [hq]) x hx
  · simpa only [pointEval,aeval_eq_eval] using he

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceMatrixImageOpen

section SourceDetectPoints
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open PrimeSpectrum

variable {K S : Type} [Field K] [IsAlgClosed K] [CommRing S] [Algebra K S]
    [Algebra.FiniteType K S] [IsDomain S]

theorem detect_points (x : S) (h : ∀ g : S →ₐ[K] K, g x = 0) : x = 0 := by
  have hj : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := K)
  obtain ⟨M,hm,e⟩ := isJacobsonRing_iff_sInf_maximal.mp hj
    (inferInstance : (⊥ : Ideal S).IsPrime)
  change x ∈ (⊥ : Ideal S)
  rw [e,Ideal.mem_sInf]
  intro I hi
  rcases hm I hi with k|rfl
  · obtain ⟨g,hg⟩ := point_over_prime (K := K) ⟨I,k.isPrime⟩
    have he : I = RingHom.ker g := k.eq_of_le (RingHom.ker_isPrime g).ne_top hg
    rw [he]
    exact h g
  · exact Submodule.mem_top

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceDetectPoints

section SourceDenseFamily
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {K S : Type} [Field K] [CommRing S] [Algebra K S] {m : ℕ}

abbrev Params (K S : Type) [Field K] [CommRing S] [Algebra K S] := S →ₐ[K] K

def RegularFamily (u : Params K S → MatGroup m K) : Prop :=
  ∀ i : MatrixSlot m, ∃ a : S, ∀ g, entriesInv (u g) i = g a

def DenseFamily (J : Subgroup (MatGroup m K)) (u : Params K S → MatGroup m K) : Prop :=
  ∀ p : Reg m K, (∀ g, eval (entriesInv (u g)) p = 0) → ∀ x ∈ J, eval (entriesInv x) p = 0

theorem regular_coordinates {u : Params K S → MatGroup m K} (h : RegularFamily u) :
    ∃ f : Reg m K →ₐ[K] S, ∀ g : Params K S, g.comp f = pointEval (u g) := by
  choose a ha using h
  refine ⟨aeval a,?_⟩
  intro g
  ext i
  simp only [AlgHom.comp_apply,pointEval,aeval_X,ha]

variable [IsAlgClosed K] [Algebra.FiniteType K S] [IsDomain S]

theorem dense_family_open {J : Subgroup (MatGroup m K)} {u : Params K S → MatGroup m K}
    (hr : RegularFamily u) (hi : ∀ g, u g ∈ J) (hd : DenseFamily J u) :
    ∃ p : Reg m K, (∃ x ∈ J, eval (entriesInv x) p ≠ 0) ∧
      ∀ x ∈ J, eval (entriesInv x) p ≠ 0 → ∃ g, u g = x := by
  obtain ⟨f,hf⟩ := regular_coordinates hr
  have e (g : Params K S) (p : Reg m K) :
      g (f p) = eval (entriesInv (u g)) p := by
    simpa only [AlgHom.comp_apply,pointEval,aeval_eq_eval] using DFunLike.congr_fun (hf g) p
  obtain ⟨p,hp,h⟩ := matrix_image_open J f
    (fun q hq => hd q (fun g => (e g q).symm.trans (hq g)))
    (fun q hq => detect_points (K := K) _ (fun g => (e g q).trans (hq _ (hi g))))
  refine ⟨p,hp,?_⟩
  intro x hx he
  obtain ⟨g,hg⟩ := h x hx he
  exact ⟨g,pointEval_injective ((hf g).symm.trans hg)⟩

theorem dense_family_quotients {J : Subgroup (MatGroup m K)} (hj : ZIrreducible J)
    {u : Params K S → MatGroup m K} (hr : RegularFamily u) (hi : ∀ g, u g ∈ J)
    (hd : DenseFamily J u) (x : MatGroup m K) (hx : x ∈ J) :
    ∃ a b, x = u a * (u b)⁻¹ := by
  obtain ⟨p,hp,h⟩ := dense_family_open hr hi hd
  obtain ⟨y,hy,z,hz,ey,ez,e⟩ := open_quotients hj p hp x hx
  obtain ⟨a,rfl⟩ := h y hy ey
  obtain ⟨b,rfl⟩ := h z hz ez
  exact ⟨a,b,e⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceDenseFamily

section SourceRegularFamilies
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {K S : Type} [Field K] [CommRing S] [Algebra K S] {m : ℕ}

variable {u v : Params K S → MatGroup m K}

theorem regular_entry (h : RegularFamily u) (i j : Fin m) :
    ∃ a : S, ∀ g, (u g).val i j = g a := h (true,i,j)

theorem regular_inv (h : RegularFamily u) : RegularFamily (fun g => (u g)⁻¹) := by
  rintro ⟨b,i,j⟩
  cases b
  · simpa only [entriesInv,Bool.false_eq_true,ite_false,inv_inv] using regular_entry h i j
  · exact h (false,i,j)

theorem regular_mul_entry (hu : RegularFamily u) (hv : RegularFamily v) (i j : Fin m) :
    ∃ a : S, ∀ g, (u g * v g).val i j = g a := by
  choose x hx using regular_entry hu i
  choose y hy using fun k => regular_entry hv k j
  refine ⟨∑ k, x k * y k,?_⟩
  intro g
  simp only [Units.val_mul,Matrix.mul_apply,hx,hy,map_sum,map_mul]

theorem regular_mul (hu : RegularFamily u) (hv : RegularFamily v) :
    RegularFamily (fun g => u g * v g) := by
  rintro ⟨b,i,j⟩
  cases b
  · simpa only [entriesInv,Bool.false_eq_true,ite_false,mul_inv_rev] using
      regular_mul_entry (regular_inv hv) (regular_inv hu) i j
  · exact regular_mul_entry hu hv i j

theorem regular_constant (x : MatGroup m K) : RegularFamily (S := S) (fun _ => x) := by
  intro i
  exact ⟨algebraMap K S (entriesInv x i),fun g => (g.commutes _).symm⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRegularFamilies

section SourceRegularRoot
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {K S : Type} [Field K] [CommRing S] [Algebra K S] {m : ℕ}

variable {r : ℕ} {J L : Subgroup (GLPoints m K)} {T : TorusChart r J}
  {b : Weight r} {u : K → GLPoints m K}

theorem regular_root_entry (h : RootMap T L b u) (a : S) (i j : Fin m) :
    ∃ c : S, ∀ g : Params K S, (u (g a)).val i j = g c := by
  obtain ⟨p,hp⟩ := h.2.2.2.2.1 i j
  refine ⟨Polynomial.aeval a p,?_⟩
  intro g
  rw [hp,← Polynomial.aeval_algHom_apply,Polynomial.aeval_def,Algebra.algebraMap_self,Polynomial.eval₂_id]

theorem regular_root (h : RootMap T L b u) (a : S) :
    RegularFamily (fun g : Params K S => u (g a)) := by
  rintro ⟨d,i,j⟩
  cases d
  · have e (x : K) : (u x)⁻¹ = u (-x) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← h.2.2.1,add_neg_cancel,h.2.1]
    simpa only [entriesInv,Bool.false_eq_true,ite_false,e,map_neg] using regular_root_entry h (-a) i j
  · exact regular_root_entry h a i j

def torusParam (t : Fin r → Sˣ) (g : Params K S) : SplitPoints r K :=
  fun i => Units.map g.toMonoidHom (t i)

theorem weight_param (t : Fin r → Sˣ) (g : Params K S) (a : Weight r) :
    (wtEval a (torusParam t g) : K) = g ((∏ i, t i ^ a i : Sˣ) : S) := by
  have e := map_prod (Units.map g.toMonoidHom) (fun i => t i ^ a i) Finset.univ
  simp only [map_zpow] at e
  exact congrArg Units.val e.symm

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRegularRoot

section SourceRegularTorus
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {K S : Type} [Field K] [CommRing S] [Algebra K S] {m : ℕ}

variable {r : ℕ} {J : Subgroup (GLPoints m K)} (T : TorusChart r J)

theorem regular_torus_entry (t : Fin r → Sˣ) (i j : Fin m) :
    ∃ c : S, ∀ g : Params K S, (T.t (torusParam t g)).val i j = g c := by
  obtain ⟨s,c,h⟩ := T.regular i j
  refine ⟨∑ a ∈ s, algebraMap K S (c a) * ((∏ l, t l ^ a l : Sˣ) : S),?_⟩
  intro g
  dsimp only at h
  rw [h,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_mul,g.commutes,weight_param]
  rfl

theorem regular_torus (t : Fin r → Sˣ) :
    RegularFamily (fun g : Params K S => T.t (torusParam t g)) := by
  rintro ⟨d,i,j⟩
  cases d
  · have e (g : Params K S) : (T.t (torusParam t g))⁻¹ = T.t (torusParam t⁻¹ g) := by
      rw [← map_inv]
      congr 1
    simpa only [entriesInv,Bool.false_eq_true,ite_false,e] using regular_torus_entry T t⁻¹ i j
  · exact regular_torus_entry T t i j

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRegularTorus

section SourceRankOneBound
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix MvPolynomial
variable {m : ℕ}

theorem zclosed_complex {H : Subgroup (MatGroup m ℂ)} (h : ZClosed H) :
    IsClosed (H : Set (MatGroup m ℂ)) := by
  have hc : Continuous (entriesInv (K := ℂ) (n := m)) := by
    apply continuous_pi
    rintro ⟨b,i,j⟩
    cases b <;> simp only [entriesInv,Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  apply isClosed_of_closure_subset
  intro x hx
  apply h x
  intro p hp
  exact closure_minimal (show (H : Set (MatGroup m ℂ)) ⊆
      {y | eval (entriesInv y) p = 0} from fun y hy => hp y hy)
    (isClosed_eq ((MvPolynomial.continuous_eval p).comp hc) continuous_const) hx

theorem compact_bound (S : Subgroup (MatGroup m ℂ)) (R : ℝ)
    (h : ∀ g ∈ S, ∀ i j, ‖g.val i j‖ ≤ R) :
    CompactSpace S.topologicalClosure := by
  let K : Set (Matrix (Fin m) (Fin m) ℂ) := {M | ∀ i j, M i j ∈ Metric.closedBall 0 R}
  have hk : IsCompact K := isCompact_pi_infinite (fun _ =>
    isCompact_pi_infinite (fun _ => isCompact_closedBall (0 : ℂ) R))
  have hm (g : MatGroup m ℂ) (hg : g ∈ S) : g.val ∈ K :=
    fun i j => by simpa [Metric.mem_closedBall] using h g hg i j
  have hp := Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hk.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hk))
  apply isCompact_iff_compactSpace.mp
  apply hp.of_isClosed_subset S.isClosed_topologicalClosure
  exact closure_minimal (fun g hg => ⟨hm g hg,hm g⁻¹ (S.inv_mem hg)⟩) hp.isClosed

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneBound

section SourceRankOneFactor
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix
abbrev RankOne := SpecialLinearGroup (Fin 2) ℂ

def turnA : RankOne :=
  ⟨!![3/5,-4/5;4/5,3/5], by norm_num [det_fin_two]⟩

def turnB : RankOne :=
  ⟨!![4/5,3/5;-3/5,4/5], by norm_num [det_fin_two]⟩

def stretch : RankOne :=
  ⟨!![3/4,0;0,4/3], by norm_num [det_fin_two]⟩

def upper (x : ℂ) : RankOne :=
  ⟨!![1,x;0,1], by simp [det_fin_two]⟩

theorem upper_factor : turnA * stretch * turnB = upper (-7/12) := by
  apply Subtype.ext
  change (turnA.val * stretch.val) * turnB.val = (upper _).val
  norm_num [turnA,turnB,stretch,upper,Matrix.mul_fin_two]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceRankOneFactor

section SourceFiniteDifferences
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
namespace Averaging

def differences (J : Subgroup Aˣ) (W : Submodule ℂ (regularTuples G n)) :
    Submodule ℂ (regularTuples G n) :=
  Submodule.span ℂ {z | ∃ a : G, a.val ∈ J ∧ ∃ f ∈ W, doubleShift a 1 f - f = z}

theorem diff_mono {U W : Submodule ℂ (regularTuples G n)} (h : U ≤ W) :
    differences J U ≤ differences J W := by
  apply Submodule.span_mono
  rintro _ ⟨a,ha,f,hf,rfl⟩
  exact ⟨a,ha,f,h hf,rfl⟩

theorem stable_sup {U W : Submodule ℂ (regularTuples G n)}
    (hu : DoubleStable J U) (hw : DoubleStable J W) : DoubleStable J (U ⊔ W) := by
  intro a b ha hb f hf
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hf
  exact Submodule.mem_sup.mpr ⟨_,hu a b ha hb x hx,_,hw a b ha hb y hy,rfl⟩

theorem finite_differences [Module.Finite ℂ A] (z : regularTuples G n)
    (hz : z ∈ differences J ⊤) :
    ∃ W : Submodule ℂ (regularTuples G n), Module.Finite ℂ W ∧ DoubleStable J W ∧
      z ∈ differences J W := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,ha,f,_,rfl⟩ := hz
    exact ⟨doubleSpan f,finite_doubleSpan f,stable_doubleSpan f,
      Submodule.subset_span ⟨a,ha,f,mem_doubleSpan f,rfl⟩⟩
  | zero =>
    exact ⟨doubleSpan 1,finite_doubleSpan _,stable_doubleSpan _,Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨U,hu,su,ux⟩ := hx
    obtain ⟨W,hw,sw,wy⟩ := hy
    exact ⟨U ⊔ W,inferInstance,stable_sup su sw,Submodule.add_mem _
      (diff_mono le_sup_left ux) (diff_mono le_sup_right wy)⟩
  | smul c x _ hx =>
    obtain ⟨W,hw,sw,wx⟩ := hx
    exact ⟨W,hw,sw,Submodule.smul_mem _ c wx⟩

end Averaging
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFiniteDifferences

section SourceConstantNotDifference
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
namespace Averaging

theorem one_not_diff [Module.Finite ℂ A] (hd : SplitFiniteTranslations G J n) :
    (1 : regularTuples G n) ∉ differences J ⊤ := by
  intro h
  obtain ⟨W,hw,hs,hz⟩ := finite_differences _ h
  let U := Submodule.span ℂ ({1} : Set (regularTuples G n))
  have hle : differences J W ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,f,hf,rfl⟩
    exact W.sub_mem (hs a 1 ha J.one_mem f hf) hf
  have h1 : (1 : regularTuples G n) ∈ U := Submodule.subset_span (Set.mem_singleton _)
  have hu : U ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hle hz))
  have fixed (a b : G) (f : regularTuples G n) (hf : f ∈ U) : doubleShift a b f = f := by
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hf
    rfl
  obtain ⟨V,hv,dis,e⟩ := hd W hw hs U hu (fun a b _ _ f hf => (fixed a b f hf).symm ▸ hf)
  have hsub : differences J W ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,f,hf,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (show f ∈ U ⊔ V by rw [e]; exact hf)
    change doubleShift a 1 x + doubleShift a 1 y - (x+y) ∈ V
    rw [fixed a 1 x hx,add_sub_add_left_eq_sub]
    exact V.sub_mem (hv a 1 ha J.one_mem y hy) hy
  exact one_ne_zero (Submodule.disjoint_def.mp dis _ h1 (hsub hz))

theorem separate_one {E : Type} [AddCommGroup E] [Module ℂ E]
    {U : Submodule ℂ E} {x : E} (h : x ∉ U) :
    ∃ l : Module.Dual ℂ E, l x = 1 ∧ ∀ y ∈ U, l y = 0 := by
  obtain ⟨f,hf,e⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine ⟨(f x)⁻¹ • f,by simp [hf],fun y hy => ?_⟩
  have hv : f y ∈ Submodule.map f U := ⟨_,hy,rfl⟩
  rw [e,Submodule.mem_bot] at hv
  simp [hv]

theorem invariant_average [Module.Finite ℂ A] (hd : SplitFiniteTranslations G J n) :
    ∃ m : Module.Dual ℂ (regularTuples G n), m 1 = 1 ∧
      ∀ a : G, a.val ∈ J → ∀ f, m (doubleShift a 1 f) = m f := by
  obtain ⟨l,hl,e⟩ := separate_one (one_not_diff hd)
  refine ⟨l,hl,fun a ha f => ?_⟩
  rw [← sub_eq_zero,← map_sub]
  exact e _ (Submodule.subset_span ⟨a,ha,f,Submodule.mem_top,rfl⟩)

end Averaging
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceConstantNotDifference

section SourceAverageCoordinates
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
namespace Averaging

def MatrixRead (f : (Fin 1 → G) → A) : Prop :=
  ∀ l : Module.Dual ℂ A, (fun x => l (f x)) ∈ regularTuples G 1

theorem matrix_const (a : A) : MatrixRead (G := G) (fun _ => a) :=
  fun l => (regularTuples G 1).algebraMap_mem (l a)

theorem matrix_direct : MatrixRead (G := G) (fun x => (x 0).val.val) := by
  intro l
  exact ⟨MvPolynomial.X (0,true,l),funext fun x => MvPolynomial.eval_X _⟩

theorem matrix_inverse : MatrixRead (G := G) (fun x => ((x 0).val⁻¹).val) := by
  intro l
  exact ⟨MvPolynomial.X (0,false,l),funext fun x => MvPolynomial.eval_X _⟩

theorem MatrixRead.linear {f : (Fin 1 → G) → A} (hf : MatrixRead f) (P : A →ₗ[ℂ] A) :
    MatrixRead (fun x => P (f x)) := fun l => hf (l.comp P)

theorem MatrixRead.mul [Module.Finite ℂ A] {f g : (Fin 1 → G) → A}
    (hf : MatrixRead f) (hg : MatrixRead g) : MatrixRead (fun x => f x * g x) := by
  intro l
  let b := Module.finBasis ℂ A
  have e : (fun x => l (f x * g x)) = ∑ i, (fun x => b.coord i (f x)) *
      (fun x => l (b i * g x)) := by
    funext x
    rw [Finset.sum_apply]
    simpa only [Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,Pi.mul_apply,
      Module.Basis.coord_apply] using congrArg (fun y => l (y * g x)) (b.sum_repr (f x)).symm
  rw [e]
  exact Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (hf _) (hg (l.comp (LinearMap.mulLeft ℂ (b i))))

end Averaging
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceAverageCoordinates

section SourceAverageProjection
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
namespace Averaging

open Integration

def averagedRead [Module.Finite ℂ A] (G : Subgroup Aˣ) (P : A →ₗ[ℂ] A)
    (l : Module.Dual ℂ A) : A →ₗ[ℂ] regularTuples G 1 where
  toFun Y := ⟨fun x => l (conjMap (x 0).val (P (conjMap ((x 0).val⁻¹) Y))), by
    simp only [conj_apply,inv_inv]
    exact (matrix_direct.mul (((matrix_inverse.mul (matrix_const Y)).mul matrix_direct).linear P)).mul
      matrix_inverse l⟩
  map_add' := by
    intro X Y
    apply Subtype.ext
    funext x
    simp
  map_smul' := by
    intro c X
    apply Subtype.ext
    funext x
    simp

theorem lin_projection {E : Type} [AddCommGroup E] [Module ℂ E] (L : Submodule ℂ E) :
    ∃ P : E →ₗ[ℂ] E, (∀ x, P x ∈ L) ∧ ∀ x ∈ L, P x = x := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective L.subtype (LinearMap.ker_eq_bot.mpr L.injective_subtype)
  refine ⟨L.subtype.comp g,fun x => (g x).property,fun x hx => ?_⟩
  exact congrArg Subtype.val (DFunLike.congr_fun hg (⟨x,hx⟩ : L))

end Averaging
end
end ResearchSupport.Defs.Ramanujan.C3
end SourceAverageProjection

section SourceFixedArityConjugacy
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}
    {Γ : Type} [Group Γ] (σ τ : Γ →* G) [Module.Finite ℂ A]

theorem fixed_arity_conjugacy (h : J ≤ G)
    (hp : HasTuplePoints G (2 * finrank ℂ A))
    (hd : SplitFiniteTranslations G J (2 * finrank ℂ A))
    (hs : ClosedSpanningTuples σ J) (ht : ClosedSpanningTuples τ J)
    (he : ∀ w : ExcursionWord Γ G J, w.arity = 2 * finrank ℂ A →
      jointValue σ w = jointValue τ w) :
    ∃ a : G, a.val ∈ J ∧ ∀ w, a * σ w * a⁻¹ = τ w := by
  obtain ⟨n,t,hn,hσ,hτ,hf⟩ := finite_transport_test σ τ
  let N := 2 * finrank ℂ A
  let r : Fin N → Γ := fun i => if hi : i.val < n then t ⟨i.val,hi⟩ else 1
  have hr (i : Fin n) : r (Fin.castLE hn i) = t i := by simp [r,i.isLt]
  have inc (f : Γ → A) : span ℂ (Set.range fun i => f (t i)) ≤
      span ℂ (Set.range fun i => f (r i)) := by
    apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.castLE hn i,congrArg f (hr i)⟩
  have hy : τ ∘ r ∈ doubleOrbit J (σ ∘ r) := by
    by_contra hc
    obtain ⟨f,hx,hy⟩ := finite_invariant_separator hp hd
      (hs N le_rfl r (fun x => inc (fun w => (σ w).val.val) (hσ x)))
      (ht N le_rfl r (fun x => inc (fun w => (τ w).val.val) (hτ x))) hc
    have e := he (wordOfTest h f r) rfl
    rw [wordOfTest_value,wordOfTest_value] at e
    exact zero_ne_one (hx.symm.trans (e.trans hy))
  obtain ⟨a,b,ha,_,hab⟩ := hy
  refine ⟨a,ha,fun w => Subtype.ext ((hf a.val b.val ?_).2 w)⟩
  intro i
  rw [← hr i]
  exact congrArg Subtype.val (hab (Fin.castLE hn i))

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceFixedArityConjugacy

section SourceUnitExponentZero
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section

theorem unit_exponent_zero {K : Type} [Field K] [Infinite K] (n : ℤ)
    (h : ∀ z : Kˣ, z ^ n = 1) : n = 0 := by
  by_contra hn
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  let f : Kˣ → rootsOfUnity n.natAbs K := fun z =>
    ⟨z,(mem_rootsOfUnity _ _).mpr (pow_natAbs_eq_one.mpr (h z))⟩
  have hi : Function.Injective f := fun _ _ e => congrArg Subtype.val e
  have := Finite.of_injective f hi
  have hf := (Set.finite_range (fun z : Kˣ => z.val)).insert 0
  apply Set.infinite_univ (α := K)
  apply hf.subset
  intro x _
  by_cases hx : x = 0
  · exact Or.inl hx
  exact Or.inr ⟨Units.mk0 x hx,rfl⟩

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceUnitExponentZero

section SourceDegreeCoroot
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (v : Ramanujan.Place F)

theorem DualDegreeData.coroot_pair (a b : Weight r) (hab : CorootOf D.source a b)
    (i : Fin d.d) : pairing (d.a i) b = 0 := by
  obtain ⟨hp,g,hg,hr⟩ := hab
  suffices 2 * pairing (d.a i) b = 0 by omega
  apply unit_exponent_zero (K := AlgebraicClosure F)
  intro z
  let t := coEval b z
  have et : t * coEval b (wtEval a t)⁻¹ = coEval b z⁻¹ := by
    unfold t
    rw [eval_pair,hp]
    funext j
    simp only [Pi.mul_apply,coEval,← mul_zpow]
    congr 1
    group
  let l : G.group.geom := ⟨D.source.t t,D.source.inside ⟨_,rfl⟩⟩
  let y : G.group.geom := ⟨D.source.t (coEval b z⁻¹),D.source.inside ⟨_,rfl⟩⟩
  let g' : G.group.geom := ⟨g,hg⟩
  have ey : g' * l * g'⁻¹ = y := Subtype.ext ((hr t).trans (congrArg D.source.t et))
  let χ := (d.c i).χ (AlgebraicClosure F)
  have eq : χ y = χ l := by rw [← ey,map_mul,map_mul,map_inv,mul_comm (χ g'),mul_inv_cancel_right]
  have ep : z⁻¹ ^ pairing (d.a i) b = z ^ pairing (d.a i) b := by
    rw [← eval_pair,← eval_pair,← d.restricts,← d.restricts]
    exact eq
  rw [inv_zpow] at ep
  rw [two_mul,zpow_add]
  exact inv_eq_iff_mul_eq_one.mp ep

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDegreeCoroot

section SourceDegreePin
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (v : Ramanujan.Place F)

theorem DualDegreeData.simple_value (b : Weight r) (hb : SimpleWeight D.target D.borel b) :
    wtEval b (∏ i, coEval (d.a i) (d.z i)) = 1 := by
  obtain ⟨a,ha⟩ := D.hasDualCoroot b hb
  have hc := ((D.reversed a b).mpr ⟨hb,ha⟩).2
  let w : SplitPoints r ℂ →* ℂˣ := {
    toFun := wtEval b
    map_one' := by simp [wtEval]
    map_mul' := by intro x y; simp [wtEval,mul_zpow,Finset.prod_mul_distrib] }
  change w (∏ i, _) = 1
  rw [map_prod]
  apply Finset.prod_eq_one
  intro i _
  change wtEval b (coEval (d.a i) _) = 1
  rw [eval_pair,pairing_comm,d.coroot_pair a b hc i,zpow_zero]

theorem DualDegreeData.pin_commute (C : PinnedAction D) (b : Weight r)
    (hb : SimpleWeight D.target D.borel b) (z : ℂ) :
    Commute d.element (asGL m (C.pin b z)) := by
  unfold DualDegreeData.element
  refine Commute.map ?_ (asGL m)
  apply mul_inv_eq_iff_eq_mul.mp
  rw [(C.pinned b hb).2.2.2.2.2.2,d.simple_value b hb,Units.val_one,one_mul]

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDegreePin

section SourceDegreeNeutral
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open MvPolynomial
variable {F : Type} [Field F] {n m r : ℕ}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  {η : G.group.adelic →* ℂˣ} (d : DualDegreeData k D η)
  (C : PinnedAction D)

def BasedDual.simpleGenerators (D : BasedDual G B r) : Set (GLPoints m ℂ) :=
  {x | x ∈ D.target.t.range ∨
    ∃ (b : Weight r) (u : ℂ → GLPoints m ℂ) (z : ℂ), SimpleWeight D.target D.borel b ∧
      (RootMap D.target (neutral B) b u ∨ RootMap D.target (neutral B) (-b) u) ∧ u z = x}

theorem DualDegreeData.neutral_commute
    (hgen : neutral B ≤ Subgroup.closure D.simpleGenerators)
    (x : (Module.End ℂ (Fin m → ℂ))ˣ) (hx : x ∈ B.J) : Commute d.element x := by
  let t := ∏ i, coEval (d.a i) (d.z i)
  have h : Subgroup.closure D.simpleGenerators ≤ Subgroup.centralizer {D.target.t t} := by
    rw [Subgroup.closure_le]
    intro y hy
    apply Subgroup.mem_centralizer_iff.mpr
    intro z' hz'
    rw [show z' = D.target.t t from hz']
    rcases hy with ⟨z,rfl⟩|⟨b,u,z,hb,hu,rfl⟩
    · exact ((Commute.all t z).map D.target.t).eq
    have he : wtEval b t = 1 := d.simple_value b hb
    apply mul_inv_eq_iff_eq_mul.mp
    rcases hu with hu|hu
    · rw [hu.2.2.2.2.2.2,he,Units.val_one,one_mul]
    · have hn : wtEval (-b) t = 1 := by
        simpa [wtEval,Finset.prod_inv_distrib] using congrArg Inv.inv he
      rw [hu.2.2.2.2.2.2,hn,Units.val_one,one_mul]
  have hy : (asGL m).symm x ∈ neutral B := by
    change asGL m ((asGL m).symm x) ∈ B.J
    rwa [MulEquiv.apply_symm_apply]
  have hc : Commute (D.target.t t) ((asGL m).symm x) :=
    Subgroup.mem_centralizer_iff.mp (h (hgen hy)) _ rfl
  have e := hc.map (asGL m)
  rw [MulEquiv.apply_symm_apply] at e
  exact e

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceDegreeNeutral

section SourceWeightSpan
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

def weightCharacter (K : Type) [Field K] (a : Weight r) : SplitPoints r K →* K where
  toFun t := (wtEval a t : K)
  map_one' := by simp [wtEval]
  map_mul' := by intro x y; simp [wtEval,mul_zpow,Finset.prod_mul_distrib]

def weightSpan (K : Type) [Field K] (r : ℕ) : Submodule K (SplitPoints r K → K) :=
  span K (Set.range (fun a : Weight r => ⇑(weightCharacter K a)))

theorem weightSpan.one : (1 : SplitPoints r K → K) ∈ weightSpan K r := by
  apply subset_span
  refine ⟨0,?_⟩
  funext t
  simp [weightCharacter,wtEval]

theorem weightSpan.mul {f g : SplitPoints r K → K}
    (hf : f ∈ weightSpan K r) (hg : g ∈ weightSpan K r) : f * g ∈ weightSpan K r := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    refine subset_span ⟨a+b,?_⟩
    funext t
    simp [weightCharacter,wtEval,zpow_add,Finset.prod_mul_distrib]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul_left a _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h
  | smul_right a _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeightSpan

section SourceWeightCharacter
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

theorem weightSpan.character (χ : SplitPoints r K →* K)
    (h : ⇑χ ∈ weightSpan K r) : ∃ a : Weight r, weightCharacter K a = χ := by
  let f : (SplitPoints r K →* K) → (SplitPoints r K → K) := fun u => ⇑u
  let S := Set.range (weightCharacter (r := r) K)
  have hi : LinearIndependent K f := linearIndependent_monoidHom _ _
  have hm : f χ ∈ span K (f '' S) := by
    unfold S
    rw [← Set.range_comp]
    exact h
  exact ((hi.linearIndepOn S).mem_span_iff.mp hm) (hi.linearIndepOn _)

theorem LaurentCoord.span_mem {f : SplitPoints r K → K} (h : LaurentCoord f) :
    f ∈ weightSpan K r := by
  obtain ⟨s,c,hc⟩ := h
  have he : f = ∑ a ∈ s, c a • ⇑(weightCharacter K a) := by
    funext t
    rw [hc,Finset.sum_apply]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (subset_span ⟨a,rfl⟩)

theorem LaurentCoord.inv_mem {f : SplitPoints r K → K} (h : LaurentCoord f) :
    (fun t => f t⁻¹) ∈ weightSpan K r := by
  obtain ⟨s,c,hc⟩ := h
  have he : (fun t => f t⁻¹) = ∑ a ∈ s, c a • ⇑(weightCharacter K (-a)) := by
    funext t
    rw [Finset.sum_apply,hc]
    simp [weightCharacter,wtEval]
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (subset_span ⟨-a,rfl⟩)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceWeightCharacter

section SourceTorusRegularSpan
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

open MvPolynomial
variable {n : ℕ} {H : Subgroup (GLPoints n K)} (T : TorusChart r H)

theorem TorusChart.entries_span (i : MatrixSlot n) :
    (fun t => entriesInv (T.t t) i) ∈ weightSpan K r := by
  rcases i with ⟨b,j,l⟩
  cases b
  · simpa only [entriesInv,Bool.false_eq_true,ite_false,map_inv] using (T.regular j l).inv_mem
  · exact (T.regular j l).span_mem

theorem TorusChart.regular_span {F : Type} [Field F] (φ : F →+* K) (p : Reg n F) :
    (fun t => eval₂ φ (entriesInv (T.t t)) p) ∈ weightSpan K r := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂_C]
    have he : (fun _ : SplitPoints r K => φ a) = φ a • (1 : SplitPoints r K → K) := by
      ext; simp
    rw [he]
    exact Submodule.smul_mem _ _ weightSpan.one
  | add p q hp hq =>
    simp only [eval₂_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    simp only [eval₂_mul,eval₂_X]
    exact weightSpan.mul hp (T.entries_span i)

end
end ResearchSupport.Defs.Ramanujan.C3
end SourceTorusRegularSpan

section SourceReynoldsMean
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module MeasureTheory TopologicalSpace
variable {C V : Type} [TopologicalSpace C] [CompactSpace C] [MeasurableSpace C]
    [BorelSpace C] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (μ : Measure C) [IsProbabilityMeasure μ] (F : C → Module.End ℂ V)

def Weak (F : C → Module.End ℂ V) : Prop :=
  ∀ (x : V) (l : Dual ℂ V), Continuous (fun a => l (F a x))

omit [CompactSpace C] [MeasurableSpace C] [BorelSpace C] in
theorem weak_comp {D : C → Module.End ℂ V} (h : Weak F) (hd : Weak D) :
    Weak (fun a => (F a).comp (D a)) := by
  intro x l
  let b := Module.finBasis ℂ V
  have e (a : C) : l (F a (D a x)) =
      ∑ i, b.coord i (D a x) * l (F a (b i)) := by
    conv => lhs; rw [← b.sum_repr (D a x)]
    simp only [map_sum, map_smul, Basis.coord_apply,smul_eq_mul]
  exact (continuous_finsetSum _ fun i _ => (hd x (b.coord i)).mul (h (b i) l)).congr
    (fun a => (e a).symm)

variable (h : Weak F)
omit [FiniteDimensional ℂ V] in
include h in
theorem coeff_integrable (x : V) (l : Dual ℂ V) :
    Integrable (fun a => l (F a x)) μ :=
  (h x l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def meanDual (h : Weak F) (x : V) : Dual ℂ (Dual ℂ V) where
  toFun l := ∫ a, l (F a x) ∂μ
  map_add' l m := integral_add (coeff_integrable μ F h x l) (coeff_integrable μ F h x m)
  map_smul' c l := integral_smul c (fun a => l (F a x))

def mean (h : Weak F) : Module.End ℂ V :=
  (Module.evalEquiv ℂ V).symm.toLinearMap.comp ({
    toFun := meanDual μ F h
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro l
      change (∫ a, l (F a (x+y)) ∂μ) = (∫ a, l (F a x) ∂μ) + ∫ a, l (F a y) ∂μ
      simp only [map_add]
      exact integral_add (coeff_integrable μ F h x l) (coeff_integrable μ F h y l)
    map_smul' := by
      intro c x
      apply LinearMap.ext
      intro l
      change (∫ a, l (F a (c • x)) ∂μ) = c • ∫ a, l (F a x) ∂μ
      simp only [map_smul]
      exact integral_smul _ _ } : V →ₗ[ℂ] Dual ℂ (Dual ℂ V))

theorem mean_apply (h : Weak F) (x : V) (l : Dual ℂ V) :
    l (mean μ F h x) = ∫ a, l (F a x) ∂μ :=
  Module.apply_evalEquiv_symm_apply ℂ V l (meanDual μ F h x)

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsMean

section SourceReynoldsProjection
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module MeasureTheory TopologicalSpace
variable {C V : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
  [CompactSpace C] [MeasurableSpace C] [BorelSpace C]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (μ : Measure C) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  (ρ : C →* Module.End ℂ V) (P : Module.End ℂ V)

def conjugates (a : C) := (ρ a).comp (P.comp (ρ a⁻¹))

omit [CompactSpace C] [MeasurableSpace C] [BorelSpace C] in
theorem weak_conjugates (h : Weak ρ) : Weak (conjugates ρ P) :=
  weak_comp ρ h (fun x l => (h x (l.comp P)).comp continuous_inv)

omit [IsTopologicalGroup C] [μ.IsMulLeftInvariant] in
theorem mean_projects (U : Submodule ℂ V) (hs : ∀ a x, x ∈ U → ρ a x ∈ U)
    (hp : ∀ x, P x ∈ U) (hf : ∀ x ∈ U, P x = x) (hc : Weak (conjugates ρ P)) :
    (∀ x, mean μ _ hc x ∈ U) ∧ ∀ x ∈ U, mean μ _ hc x = x := by
  constructor
  · intro x
    by_contra hn
    obtain ⟨l,hl,hz⟩ := Averaging.separate_one hn
    rw [mean_apply] at hl
    have e (a : C) : l (conjugates ρ P a x) = 0 := hz _ (hs a _ (hp _))
    simp [e] at hl
  intro x hx
  apply (Module.evalEquiv ℂ V).injective
  apply LinearMap.ext
  intro l
  change l (mean μ _ hc x) = l x
  have e (a : C) : conjugates ρ P a x = x := by
    change ρ a (P (ρ a⁻¹ x)) = x
    rw [hf _ (hs _ _ hx),← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one]
    rfl
  rw [mean_apply]
  simp [e]

theorem mean_equivariant (hc : Weak (conjugates ρ P)) (g : C) (x : V) :
    mean μ _ hc (ρ g x) = ρ g (mean μ _ hc x) := by
  apply (Module.evalEquiv ℂ V).injective
  apply LinearMap.ext
  intro l
  change l (mean μ _ hc (ρ g x)) = (l.comp (ρ g)) (mean μ _ hc x)
  rw [mean_apply,mean_apply,← integral_mul_left_eq_self _ g]
  apply integral_congr_ae
  filter_upwards with a
  change l (ρ (g*a) (P (ρ (g*a)⁻¹ (ρ g x)))) = l (ρ g (ρ a (P (ρ a⁻¹ x))))
  have he : ρ (g*a)⁻¹ (ρ g x) = ρ a⁻¹ x := by
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
  rw [he,map_mul,mul_apply_eq_comp]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsProjection

section SourceReynoldsCompact
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module MeasureTheory TopologicalSpace
variable {C V : Type} [Group C] [TopologicalSpace C] [IsTopologicalGroup C]
  [CompactSpace C] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem compact_complement (ρ : C →* Module.End ℂ V) (h : Weak ρ)
    (U : Submodule ℂ V) (hs : ∀ a x, x ∈ U → ρ a x ∈ U) :
    ∃ W : Submodule ℂ V, IsCompl U W ∧ ∀ a x, x ∈ W → ρ a x ∈ W := by
  let _ := borel C
  have : BorelSpace C := ⟨rfl⟩
  let μ := Measure.haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts C)
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  obtain ⟨P,hp,hf⟩ := Averaging.lin_projection U
  have hc := weak_conjugates ρ P h
  let T := mean μ _ hc
  obtain ⟨hr,hi⟩ := mean_projects μ ρ P U hs hp hf hc
  refine ⟨LinearMap.ker T,⟨Submodule.disjoint_def.mpr ?_,codisjoint_iff.mpr ?_⟩,?_⟩
  · intro x hx h0
    exact (hi x hx).symm.trans h0
  · apply top_unique
    intro x _
    refine Submodule.mem_sup.mpr ⟨T x,hr x,x - T x,?_,add_sub_cancel _ _⟩
    rw [LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr (hi _ (hr x)).symm
  · intro a x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact (mean_equivariant μ ρ P hc a x).trans (by change ρ a (T x) = 0; rw [hx,map_zero])

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsCompact

section SourceReynoldsRead
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
local instance (W : Submodule ℂ (regularTuples G n)) : AddCommGroup W := Submodule.addCommGroup W

def readAt (W : Submodule ℂ (regularTuples G n)) (t : Fin n → G) : Dual ℂ W :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n → G => ℂ) t).comp
    ((regularTuples G n).val.toLinearMap.comp W.subtype)

theorem span_dual {X V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (l : X → Dual ℂ V) (hl : ∀ v, (∀ x, l x v = 0) → v = 0) :
    Submodule.span ℂ (Set.range l) = ⊤ := by
  let U := Submodule.span ℂ (Set.range l)
  have hz : U.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    exact hl g (fun x => ((Submodule.mem_dualCoannihilator g).mp hg) _
      (Submodule.subset_span (Set.mem_range_self x)))
  change U = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := U),hz]
  simp

theorem read_span (W : Submodule ℂ (regularTuples G n)) [FiniteDimensional ℂ W] :
    Submodule.span ℂ (Set.range (readAt W)) = ⊤ :=
  span_dual (V := ↥W) (readAt W) (fun _ h => Subtype.ext (Subtype.ext (funext h)))

variable [Module.Finite ℂ A]
theorem regular_shift (f : regularTuples G n) (t : Fin n → G) :
    (fun g : Fin 2 → G => (doubleShift (g 0)⁻¹ (g 1) f).val t) ∈ regularTuples G 2 := by
  let s := fun (g : Fin 2 → G) i => (g 0)⁻¹ * t i * g 1
  have hs (i : Fin n) : RegularSlot (fun g => s g i) := by
    have hc : RegularSlot (fun _ : Fin 2 → G => t i) :=
      ⟨fun l => (regularTuples G 2).algebraMap_mem (l (t i).val.val),
       fun l => (regularTuples G 2).algebraMap_mem (l ((t i).val⁻¹).val)⟩
    exact (((RegularSlot.coord 0).inv).mul hc).mul (RegularSlot.coord 1)
  change f.val ∘ s ∈ regularTuples G 2
  obtain ⟨p,hp⟩ := f.property
  rw [← hp]
  exact regular_substitute hs p

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsRead

section SourceReynoldsShift
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

abbrev inside (G J : Subgroup Aˣ) := J.comap G.subtype

def shiftPair {W : Submodule ℂ (regularTuples G n)} (hs : DoubleStable J W) :
    (Fin 2 → inside G J) →* Module.End ℂ W where
  toFun a := {
    toFun x := ⟨doubleShift (a 0).val⁻¹ (a 1).val x.val,
      hs _ _ (J.inv_mem (a 0).property) (a 1).property _ x.property⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    funext t
    change x.val.val (fun i => (1 : G)⁻¹ * t i * 1) = x.val.val t
    simp
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    funext t
    change x.val.val (fun i => ((a 0).val * (b 0).val)⁻¹ * t i * ((a 1).val * (b 1).val)) =
      x.val.val (fun i => (b 0).val⁻¹ * ((a 0).val⁻¹ * t i * (a 1).val) * (b 1).val)
    simp only [mul_inv_rev,mul_assoc]

variable [Module.Finite ℂ A]

theorem shift_coeff {W : Submodule ℂ (regularTuples G n)} [FiniteDimensional ℂ W]
    (hs : DoubleStable J W) (x : W) (l : Dual ℂ W) :
    ∃ f : regularTuples G 2, ∀ a : Fin 2 → inside G J,
      f.val (fun i => (a i).val) = l (shiftPair hs a x) := by
  have hl : l ∈ Submodule.span ℂ (Set.range (readAt W)) := by rw [read_span]; trivial
  induction hl using Submodule.span_induction with
  | mem m h =>
    obtain ⟨t,rfl⟩ := h
    exact ⟨⟨_,regular_shift x.val t⟩,fun a => rfl⟩
  | zero => exact ⟨0, fun _ => rfl⟩
  | add u v _ _ hu hv =>
    obtain ⟨f,hf⟩ := hu
    obtain ⟨g,hg⟩ := hv
    exact ⟨f+g,fun a => congrArg₂ (· + ·) (hf a) (hg a)⟩
  | smul c u _ hu =>
    obtain ⟨f,hf⟩ := hu
    exact ⟨c • f,fun a => congrArg (c • ·) (hf a)⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsShift

section SourceReynoldsDensity
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
local instance (W : Submodule ℂ (regularTuples G n)) : AddCommGroup W := Submodule.addCommGroup W

structure CompactForm (G J : Subgroup Aˣ) where
  C : Type
  [grp : Group C]
  [top : TopologicalSpace C]
  [tg : IsTopologicalGroup C]
  [compact : CompactSpace C]
  incl : C →* inside G J
  continuous : ∀ f : regularTuples G 2,
    Continuous (fun a : Fin 2 → C => f.val (fun i => (incl (a i)).val))
  dense : ∀ f : regularTuples G 2, (∀ a : Fin 2 → C, f.val (fun i => (incl (a i)).val) = 0) →
    ∀ a : Fin 2 → inside G J, f.val (fun i => (a i).val) = 0

instance (q : CompactForm G J) : Group q.C := q.grp
instance (q : CompactForm G J) : TopologicalSpace q.C := q.top
instance (q : CompactForm G J) : IsTopologicalGroup q.C := q.tg
instance (q : CompactForm G J) : CompactSpace q.C := q.compact
variable (D : CompactForm G J)

def pairMap : (Fin 2 → D.C) →* (Fin 2 → inside G J) where
  toFun a i := D.incl (a i)
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

variable [Module.Finite ℂ A] {W : Submodule ℂ (regularTuples G n)} [FiniteDimensional ℂ W]
  (hs : DoubleStable J W)

theorem weak_shift : Weak (V := ↥W) (C := Fin 2 → D.C) (fun a => shiftPair hs (pairMap D a)) := by
  intro x l
  obtain ⟨f,hf⟩ := shift_coeff hs x l
  exact (D.continuous f).congr fun a => hf (pairMap D a)

theorem stable_extension (V : Submodule ℂ W)
    (h : ∀ a x, x ∈ V → shiftPair hs (pairMap D a) x ∈ V) :
    ∀ a x, x ∈ V → shiftPair hs a x ∈ V := by
  intro a x hx
  by_contra hn
  obtain ⟨l,hl,hz⟩ := Averaging.separate_one (E := ↥W) (U := V) (x := shiftPair hs a x) hn
  obtain ⟨f,hf⟩ := shift_coeff hs x l
  have he := D.dense f (fun b => (hf (pairMap D b)).trans (hz _ (h b x hx))) a
  exact one_ne_zero (hl.symm.trans ((hf a).symm.trans he))

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsDensity

section SourceReynoldsLift
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

theorem lift_complement {E : Type} [AddCommGroup E] [Module ℂ E]
    (W U : Submodule ℂ E) (h : U ≤ W) (V : Submodule ℂ W)
    (hv : IsCompl (U.comap W.subtype) V) :
    Disjoint U (V.map W.subtype) ∧ U ⊔ V.map W.subtype = W := by
  constructor
  · apply Submodule.disjoint_def.mpr
    rintro _ hx ⟨x,hx',rfl⟩
    exact congrArg Subtype.val (Submodule.disjoint_def.mp hv.disjoint x hx hx')
  · apply le_antisymm (sup_le h ?_)
    · intro x hx
      have htop : (⟨x,hx⟩ : W) ∈ U.comap W.subtype ⊔ V := by
        rw [hv.sup_eq_top]; trivial
      obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp htop
      exact Submodule.mem_sup.mpr ⟨a.val,ha,b.val,⟨b,hb,rfl⟩,congrArg Subtype.val he⟩
    · rintro _ ⟨x,_,rfl⟩
      exact x.property

theorem lift_stable {W : Submodule ℂ (regularTuples G n)} (hs : DoubleStable J W)
    (V : Submodule ℂ W) (hv : ∀ a x, x ∈ V → shiftPair hs a x ∈ V) :
    DoubleStable J (V.map W.subtype) := by
  rintro a b ha hb _ ⟨x,hx,rfl⟩
  let g : Fin 2 → inside G J := ![⟨a⁻¹,J.inv_mem ha⟩,⟨b,hb⟩]
  refine ⟨_,hv g x hx,?_⟩
  change doubleShift (a⁻¹)⁻¹ b x.val = doubleShift a b x.val
  rw [inv_inv]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsLift

section SourceReynoldsSplitting
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
local instance (W : Submodule ℂ (regularTuples G n)) : AddCommGroup W := Submodule.addCommGroup W

variable [Module.Finite ℂ A]

theorem CompactForm.split (D : CompactForm G J) (n : ℕ) :
    SplitFiniteTranslations G J n := by
  intro W hw hs U hu hU
  let T := (shiftPair hs).comp (pairMap D)
  let U' := U.comap W.subtype
  have hstable (a : Fin 2 → D.C) (x : W) (hx : x ∈ U') : T a x ∈ U' :=
    hU _ _ (J.inv_mem (D.incl (a 0)).property) (D.incl (a 1)).property _ hx
  obtain ⟨V,hv,hsV⟩ := compact_complement (V := ↥W) T (weak_shift D hs) U' hstable
  exact ⟨V.map W.subtype,lift_stable hs V (stable_extension D hs V hsV),
    lift_complement W U hu V hv⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsSplitting

section SourceReynoldsPairs
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

variable {C : Type} [Group C] (u : C →* inside G J)

def DenseImage (u : C →* inside G J) : Prop :=
  ∀ f : regularTuples G 1, (∀ c, f.val (fun _ => (u c).val) = 0) →
    ∀ a : inside G J, f.val (fun _ => a.val) = 0

theorem slot_const (g : G) : RegularSlot (fun _ : Fin 1 → G => g) :=
  ⟨fun l => (regularTuples G 1).algebraMap_mem (l g.val.val),
   fun l => (regularTuples G 1).algebraMap_mem (l (g.val⁻¹).val)⟩

theorem dense_pairs (hd : DenseImage u) (f : regularTuples G 2)
    (h : ∀ a : Fin 2 → C, f.val (fun i => (u (a i)).val) = 0) :
    ∀ a : Fin 2 → inside G J, f.val (fun i => (a i).val) = 0 := by
  have step (s : (Fin 1 → G) → Fin 2 → G) (hs : ∀ i, RegularSlot (fun t => s t i))
      (h0 : ∀ c, f.val (s (fun _ => (u c).val)) = 0) :
      ∀ a : inside G J, f.val (s (fun _ => a.val)) = 0 := by
    have hm : f.val ∘ s ∈ regularTuples G 1 := by
      obtain ⟨p,hp⟩ := f.property
      rw [← hp]
      exact regular_substitute hs p
    exact hd ⟨_,hm⟩ h0
  have e (a : inside G J) (b : C) : f.val ![a.val,(u b).val] = 0 := by
    apply step (fun t => ![t 0,(u b).val]) _ _ a
    · intro i
      fin_cases i
      · exact RegularSlot.coord 0
      · exact slot_const _
    · intro c
      convert h ![c,b] using 2
      funext i
      fin_cases i <;> rfl
  intro a
  have he : (fun i => (a i).val) = ![(a 0).val,(a 1).val] := by funext i; fin_cases i <;> rfl
  rw [he]
  apply step (fun t => ![(a 0).val,t 0]) _ (e (a 0)) (a 1)
  intro i
  fin_cases i
  · exact slot_const _
  · exact RegularSlot.coord 0

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsPairs

section SourceReynoldsContinuous
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

variable {C : Type} [Group C] (u : C →* inside G J)

variable [TopologicalSpace C] [IsTopologicalGroup C] [CompactSpace C]
  (hc : ∀ l : A →ₗ[ℂ] ℂ, Continuous (fun a => l (u a).val.val.val))

omit [CompactSpace C] in
include hc in
theorem continuous_on_form (f : regularTuples G n) :
    Continuous (fun a : Fin n → C => f.val (fun i => (u (a i)).val)) := by
  obtain ⟨p,hp⟩ := f.property
  rw [← hp]
  let vars (a : Fin n → C) (z : Fin n × Bool × (A →ₗ[ℂ] ℂ)) :=
    z.2.2 (if z.2.1 then (u (a z.1)).val.val.val else ((u (a z.1)).val.val⁻¹).val)
  have h : Continuous vars := by
    apply continuous_pi
    rintro ⟨i,b,l⟩
    cases b
    · apply ((hc l).comp (continuous_apply i).inv).congr
      intro a
      change l (u (a i)⁻¹).val.val.val = l ((u (a i)).val.val⁻¹).val
      rw [map_inv]
      rfl
    · exact (hc l).comp (continuous_apply i)
  exact (MvPolynomial.continuous_eval p).comp h

def compactOfDense (hc : ∀ l : A →ₗ[ℂ] ℂ, Continuous (fun a => l (u a).val.val.val))
    (hd : DenseImage u) : CompactForm G J where
  C := C
  incl := u
  continuous := continuous_on_form u hc
  dense := dense_pairs u hd

include hc in
theorem split_of_dense [Module.Finite ℂ A] (hd : DenseImage u) (n : ℕ) :
    SplitFiniteTranslations G J n :=
  (compactOfDense u hc hd).split n

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsContinuous

section SourceReynoldsClosure
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}

variable {C : Type} [Group C] (u : C →* inside G J)

def regularClosure (u : C →* inside G J) : Subgroup G where
  carrier := {g | ∀ f : regularTuples G 1, (∀ c, f.val (fun _ => (u c).val) = 0) →
    f.val (fun _ => g) = 0}
  one_mem' := by
    intro f h
    have e := h 1
    rw [map_one] at e
    exact e
  mul_mem' := by
    intro a b ha hb f h
    have he (c : C) : f.val (fun _ => (u c).val * b) = 0 := by
      have h0 (d : C) : (doubleShift (u c).val 1 f).val (fun _ => (u d).val) = 0 := by
        change f.val (fun _ => (u c).val * (u d).val * 1) = 0
        have e := h (c*d)
        rw [map_mul] at e
        simp only [mul_one]
        exact e
      have hh := hb _ h0
      change f.val (fun _ => (u c).val * b * 1) = 0 at hh
      simpa only [mul_one] using hh
    have h1 (c : C) : (doubleShift 1 b f).val (fun _ => (u c).val) = 0 := by
      change f.val (fun _ => 1 * (u c).val * b) = 0
      simpa only [one_mul] using he c
    have hh := ha _ h1
    change f.val (fun _ => 1 * a * b) = 0 at hh
    simpa only [one_mul] using hh
  inv_mem' := by
    intro a ha f h
    let s := fun t : Fin 1 → G => fun i => (t i)⁻¹
    have hm : f.val ∘ s ∈ regularTuples G 1 := by
      obtain ⟨p,hp⟩ := f.property
      rw [← hp]
      exact regular_substitute (fun i => (RegularSlot.coord i).inv) p
    apply ha ⟨_,hm⟩
    intro c
    change f.val (fun _ => (u c).val⁻¹) = 0
    have e := h c⁻¹
    rw [map_inv] at e
    exact e

theorem dense_iff_closure :
    DenseImage u ↔ inside G J ≤ regularClosure u := by
  constructor
  · intro hd a ha f hf
    exact hd f hf ⟨a,ha⟩
  · intro hd f hf a
    exact hd a.property f hf

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsClosure

section SourceReynoldsGenerators
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} (D : BasedDual G B r)
  {C : Type} [Group C] (u : C →* inside B.G B.J)

def inClosure (x : GLPoints m ℂ) : Prop :=
  asGL m x ∈ (regularClosure u).map B.G.subtype

theorem dense_of_generators (hgen : neutral B ≤ Subgroup.closure D.simpleGenerators)
    (hg : ∀ x ∈ D.simpleGenerators, inClosure (B := B) u x) :
    DenseImage u := by
  have h : Subgroup.closure D.simpleGenerators ≤
      ((regularClosure u).map B.G.subtype).comap (asGL m).toMonoidHom :=
    by rw [Subgroup.closure_le]; exact fun x hx => hg x hx
  apply (dense_iff_closure u).mpr
  intro a ha
  let z := (asGL m).symm a.val
  have he : asGL m z = a.val := (asGL m).apply_symm_apply a.val
  have hz : z ∈ neutral B := by
    change asGL m z ∈ B.J
    rw [he]
    exact ha
  have hc : asGL m z ∈ (regularClosure u).map B.G.subtype := h (hgen hz)
  rw [he] at hc
  obtain ⟨b,hb,hba⟩ := hc
  exact (show b = a from Subtype.ext hba) ▸ hb

structure GeneratingCompact (D : BasedDual G B r) where
  C : Type
  [grp : Group C]
  [top : TopologicalSpace C]
  [tg : IsTopologicalGroup C]
  [compact : CompactSpace C]
  incl : C →* inside B.G B.J
  continuous : ∀ l : Module.End ℂ (Fin m → ℂ) →ₗ[ℂ] ℂ, Continuous (fun a => l (incl a).val.val.val)
  generators : ∀ x ∈ D.simpleGenerators, inClosure (B := B) incl x

instance (q : GeneratingCompact D) : Group q.C := q.grp
instance (q : GeneratingCompact D) : TopologicalSpace q.C := q.top
instance (q : GeneratingCompact D) : IsTopologicalGroup q.C := q.tg
instance (q : GeneratingCompact D) : CompactSpace q.C := q.compact

theorem GeneratingCompact.split {D : BasedDual G B r} (U : GeneratingCompact D)
    (hgen : neutral B ≤ Subgroup.closure D.simpleGenerators) (d : ℕ) :
    SplitFiniteTranslations B.G B.J d :=
  split_of_dense U.incl U.continuous (dense_of_generators D U.incl hgen U.generators) d

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsGenerators

section SourceReynoldsLattice
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {r : ℕ}

def lattice (z : ℂˣ) : Multiplicative (Weight r) →* SplitPoints r ℂ where
  toFun s i := z ^ (s.toAdd i)
  map_one' := by ext i; simp
  map_mul' := by intro s t; ext i; simp [zpow_add]

theorem lattice_dense (z : ℂˣ) (hz : Function.Injective (fun n : ℤ => z ^ n))
    {f : SplitPoints r ℂ → ℂ} (hf : f ∈ weightSpan ℂ r)
    (h : ∀ s, f (lattice z s) = 0) : f = 0 := by
  let χ := fun a : Weight r => (weightCharacter ℂ a).comp (lattice z)
  have hi : Function.Injective χ := by
    intro a b e
    funext i
    apply hz
    apply Units.ext
    have he := DFunLike.congr_fun e (Multiplicative.ofAdd (Pi.single i (1 : ℤ)))
    simpa [χ,weightCharacter,wtEval,lattice,Pi.single_apply,apply_ite] using he
  have hl := (linearIndependent_monoidHom (Multiplicative (Weight r)) ℂ).comp χ hi
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  have he : c = 0 := by
    apply linearIndependent_iff.mp hl
    funext s
    simpa only [χ,Function.comp_apply,MonoidHom.comp_apply,Finsupp.linearCombination_apply,Finsupp.sum,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using h s
  rw [he,Finsupp.sum_zero_index]

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsLattice

section SourceReynoldsCoordinates
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module MvPolynomial
variable {m r : ℕ} {H : Subgroup (GLPoints m ℂ)} (T : TorusChart r H)

theorem torus_linear (b : Bool) (l : Dual ℂ (End ℂ (Fin m → ℂ))) :
    (fun t => l (if b then (asGL m (T.t t)).val else ((asGL m (T.t t))⁻¹).val))
      ∈ weightSpan ℂ r := by
  let e : Fin m × Fin m → Dual ℂ (Matrix (Fin m) (Fin m) ℂ) :=
    fun i => ⟨⟨fun M => M i.1 i.2,by intros; rfl⟩,by intros; rfl⟩
  have hs := span_dual e (fun _ h => Matrix.ext fun i j => h (i,j))
  let d := l.comp Matrix.toLinAlgEquiv'.toLinearMap
  have hd : d ∈ Submodule.span ℂ (Set.range e) := hs.symm ▸ Submodule.mem_top
  have h : (fun t => d (if b then (T.t t).val else ((T.t t)⁻¹).val)) ∈ weightSpan ℂ r := by
    clear_value d
    induction hd using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      have h := T.entries_span (b,i)
      cases b <;> exact h
    | zero => exact (weightSpan ℂ r).zero_mem
    | add _ _ _ _ h k => exact add_mem h k
    | smul a _ _ h => exact Submodule.smul_mem _ a h
  cases b <;> exact h

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsCoordinates

section SourceReynoldsTorus
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Module MvPolynomial
variable {F : Type} [Field F] {m r : ℕ} {B : MatrixFrame F m} (T : TorusChart r (neutral B))

def torusPoint (t : SplitPoints r ℂ) : B.G :=
  ⟨asGL m (T.t t), B.sub (T.inside ⟨t,rfl⟩)⟩

theorem torus_regular (f : regularTuples B.G 1) :
    (fun t => f.val (fun _ => torusPoint T t)) ∈ weightSpan ℂ r := by
  obtain ⟨_,p,rfl⟩ := f
  change (fun t => eval (fun i : Fin 1 × Bool × Dual ℂ (End ℂ (Fin m → ℂ)) =>
    i.2.2 (if i.2.1 then (asGL m (T.t t)).val else ((asGL m (T.t t))⁻¹).val)) p)
      ∈ weightSpan ℂ r
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    rw [show (fun _ : SplitPoints r ℂ => a) = a • (1 : SplitPoints r ℂ → ℂ) by ext; simp]
    exact (weightSpan ℂ r).smul_mem a weightSpan.one
  | add p q hp hq =>
    simp only [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul,eval_X]
    exact weightSpan.mul hp (torus_linear T i.2.1 i.2.2)

variable {C : Type} [Group C] (u : C →* inside B.G B.J)

theorem torus_closure (z : ℂˣ) (hz : Function.Injective (fun n : ℤ => z ^ n))
    (h : ∀ s, inClosure (B := B) u (T.t (lattice z s))) (t : SplitPoints r ℂ) :
    inClosure (B := B) u (T.t t) := by
  refine ⟨torusPoint T t,?_,rfl⟩
  intro f hf
  apply congrFun (lattice_dense z hz (torus_regular T f) ?_) t
  intro s
  obtain ⟨a,ha,e⟩ := h s
  have ea : a = torusPoint T (lattice z s) := Subtype.ext e
  rw [← ea]
  exact ha f hf

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsTorus

section SourceReynoldsRoot
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
variable {r m : ℕ}

theorem unit_power (n : ℤ) (hn : n ≠ 0) (x : ℂˣ) : ∃ u : ℂˣ, u ^ n = x := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) (Int.natAbs_pos.mpr hn)
  have h : z ≠ 0 := by
    intro e
    rw [e,zero_pow (Int.natAbs_pos.mpr hn).ne'] at hz
    exact x.ne_zero hz.symm
  let u := Units.mk0 z h
  have hu : u ^ n.natAbs = x := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hz)
  rcases le_total n 0 with e|e
  · exact ⟨u⁻¹,by rw [zpow_eq_inv_pow_natAbs _ e,inv_inv,hu]⟩
  · exact ⟨u,by simpa only [← zpow_natCast,Int.natCast_natAbs,abs_of_nonneg e] using hu⟩

theorem weight_onto {a : Weight r} (ha : a ≠ 0) (x : ℂˣ) :
    ∃ t : SplitPoints r ℂ, wtEval a t = x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨u,hu⟩ := unit_power (a i) hi x
  exact ⟨lattice u (Multiplicative.ofAdd (Pi.single i (1 : ℤ))),
    by simp [wtEval,lattice,Pi.single_apply,apply_ite,hu]⟩

theorem root_line {H L : Subgroup (GLPoints m ℂ)} {T : TorusChart r H}
    {a : Weight r} {v : ℂ → GLPoints m ℂ} (hv : RootMap T H a v)
    (ht : ∀ t, T.t t ∈ L) (hp : ∃ x : ℂ, x ≠ 0 ∧ v x ∈ L) (y : ℂ) : v y ∈ L := by
  obtain ⟨x,hx,h⟩ := hp
  by_cases hy : y = 0
  · rw [hy,hv.2.1]; exact L.one_mem
  obtain ⟨t,e⟩ := weight_onto hv.1 (Units.mk0 (y/x) (div_ne_zero hy hx))
  have hh := L.mul_mem (L.mul_mem (ht t) h) (L.inv_mem (ht t))
  rw [hv.2.2.2.2.2.2,e,Units.val_mk0,div_mul_cancel₀ _ hx] at hh
  exact hh

end
end ResearchSupport.Defs.Ramanujan.C3.Reynolds
end SourceReynoldsRoot
