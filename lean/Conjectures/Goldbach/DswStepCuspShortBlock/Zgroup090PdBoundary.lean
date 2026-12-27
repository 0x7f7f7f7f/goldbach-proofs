import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup089PdEntries
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup088PdCohomology
import Mathlib.LinearAlgebra.Dual.Lemmas
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup083PdKoszul

section zPdBoundary

/- Adapted from Boundary.lean, F3bgcWeilTwoFullModulusMoment by @zhengjieji,
   Goldbach 5827b4f858 (Apache-2.0). Generalized to arbitrary odd primes. -/
open FullMoment

namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r : Radius}

/- A coefficient formula for each column of the original Dwork connection.
   Only summability uses the radius. Thus restriction of a block works
   between any two radii on which the two connections are defined. -/
def postDown (r : Radius) (i : I) (t : Prop) : Op pz I r :=
  if t then 1 else down pz r i

def entryAt (r : Radius) (i : I) (t : Prop) (v u : Index I) : Op pz I r →L[K] K :=
  (WeightedC0.coordCLM (p := pz) (w := rad pz r) v).comp ((postDown r i t).comp
    (ContinuousLinearMap.apply K (TSeries pz I r) (basic pz r u)))

def lowered (i : I) (t : Prop) (u : Index I) : Index I :=
  if t then u else u - coord i

def entryDelta (i : I) (t : Prop) (v u : Index I) : K :=
  if v = lowered i t u then 1 else 0

lemma postDown_basic (r : Radius) (i : I) (t : Prop) (v u : Index I) :
    postDown r i t (basic pz r u) v = entryDelta i t v u := by
  by_cases ht : t <;>
    simp only [postDown, ht, ite_true, ite_false, one_apply_eq_self, down_basis, entryDelta,
      lowered] <;> rw [basic, WeightedC0.single_apply]

lemma entryAt_mov (r : Radius) (i : I) (t : Prop) (v u m : Index I) :
    entryAt r i t v u (mov pz r m) = entryDelta i t v (u + m) := by
  change postDown r i t (mov pz r m (basic pz r u)) v = _
  rw [mov_basic, postDown_basic]

lemma entryAt_shift (r : Radius) (i : I) (t : Prop) (v u : Index I) (T : Finset I) :
    entryAt r i t v u (shiftE pz r T i) =
      ((u i : K) + half pz T i) * entryDelta i t v u := by
  let f := (WeightedC0.coordCLM (p := pz) (w := rad pz r) v).comp (postDown r i t)
  change f (shiftE pz r T i (basic pz r u)) = _
  rw [shiftE, add_apply, smul_apply, one_apply_eq_self, E_basic, map_add, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, ← add_mul]
  exact congrArg (fun z => ((u i : K) + half pz T i) * z) (postDown_basic r i t v u)

def etaEntry (i : I) (t : Prop) (v u : Index I) (a : K) (m : Index I) : K :=
  ∑' l : ℕ, (dworkEtaCoeff pz l * a^(pz^l)) * entryDelta i t v (u + (pz^l : ℕ) • m)

lemma entryAt_eta (i : I) (t : Prop) (v u : Index I) (a : K) (m : Index I)
    (ha : ‖a‖ ≤ 1) (hm : good pz r (total m)) :
    entryAt r i t v u (eta r a m) = etaEntry i t v u a m := by
  let f := entryAt r i t v u
  have hh : HasSum (fun l => f (tailOp r a m (dworkEtaCoeff pz) l)) (f (eta r a m)) :=
    (eta_sum ha hm).hasSum.map f.toLinearMap.toAddMonoidHom f.continuous
  refine Eq.trans hh.tsum_eq.symm (tsum_congr fun l => ?_)
  unfold f
  rw [tailOp, map_smul, smul_eq_mul, entryAt_mov]

def derivEntry (i : I) (t : Prop) (v u : Index I) (T : Finset I) (a : J → K) (W : J → Index I) : K :=
  ((u i : K) + half pz T i) * entryDelta i t v u +
    ∑ j, (W j i : K) * etaEntry i t v u (a j) (W j)

lemma entryAt_twisted (i : I) (t : Prop) (v u : Index I) (T : Finset I)
    (a : J → K) (W : J → Index I) (h : supported pz r W univ a) :
    entryAt r i t v u (twistedE r T a W i) = derivEntry i t v u T a W := by
  rw [twistedE, connection, map_add, entryAt_shift, map_sum, derivEntry]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, entryAt_eta i t v u _ _ (h.1 j (mem_univ _)) (h.2 j (mem_univ _))]

theorem deriv_entry (i : I) (v u : Index I) (T : Finset I)
    (a : J → K) (W : J → Index I) (h : supported pz r W univ a) :
    matrixEntry (Action.deriv r T a W i) v u = derivEntry i (i ∈ T) v u T a W := by
  rw [← entryAt_twisted i _ _ _ _ _ _ h]
  change Action.deriv r T a W i (basic pz r u) v =
    postDown r i (i ∈ T) (twistedE r T a W i (basic pz r u)) v
  by_cases hi : i ∈ T
  · rw [Action.deriv, ite_eq_left hi, postDown, ite_eq_left hi, one_apply_eq_self]
  rw [Action.deriv, ite_eq_right hi, postDown, ite_eq_right hi, mul_apply_eq_comp]

theorem etaEntry_zero (i : I) (v u : Index I) (a : K) (m : Index I) (hv : v i = 0)
    (hm : m i ≠ 0) : etaEntry i True v u a m = 0 := by
  unfold etaEntry
  refine Eq.trans (tsum_congr fun l => show _ = (0 : K) from ?_) tsum_zero
  have hne : v ≠ u + (pz^l : ℕ) • m := by
    intro he
    have h := congrFun he i
    simp only [hv, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    have hh : 0 < (pz^l : ℕ) * m i := by have := pprime.pos; positivity
    omega
  rw [entryDelta, lowered, ite_eq_left trivial, ite_eq_right hne, mul_zero]

theorem twistedE_entry_zero (i : I) (v u : Index I) (T : Finset I)
    (a : J → K) (W : J → Index I) (h : supported pz r W univ a)
    (hi : i ∉ T) (hv : v i = 0) :
    matrixEntry (twistedE r T a W i) v u = 0 := by
  have he : matrixEntry (twistedE r T a W i) v u = entryAt r i True v u (twistedE r T a W i) := by
    change twistedE r T a W i (basic pz r u) v =
      postDown r i True (twistedE r T a W i (basic pz r u)) v
    rw [postDown, ite_eq_left trivial, one_apply_eq_self]
  rw [he, entryAt_twisted i True _ _ _ _ _ h, derivEntry]
  refine Eq.trans (congrArg₂ (· + ·) (show _ = (0 : K) from ?_)
    (sum_eq_zero fun j _ => ?_)) (zero_add _)
  · by_cases hu : v = u
    · subst u
      simp [half, hi, hv]
    simp [entryDelta, lowered, hu]
  by_cases hj : W j i = 0
  · simp [hj]
  rw [etaEntry_zero i v u _ _ hv hj, mul_zero]


end
end DSWBlock.Phase.Germ

namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {k : ℕ} {r : Radius}
    {l : Dual I r} {L : Dual (Option (Fin k × I)) r}

theorem faceBoundary (h : ∀ u, L (basic pz r u) = faceValue k l u)
    (F : Op pz I r) (G : Op pz (Option (Fin k × I)) r) (i : Fin k)
    (hf : ∀ x, l (F x) = 0)
    (hg : ∀ (v u : Index (Option (Fin k × I))), v none = 0 →
      matrixEntry G v u =
        if u none = 0 ∧ ∀ j : Fin k, j ≠ i → rowOf (rest v) j = rowOf (rest u) j then
          matrixEntry F (rowOf (rest v) i) (rowOf (rest u) i) else 0) :
    ∀ x, L (G x) = 0 := by
  suffices H : L.comp G = 0 by
    exact fun x => DFunLike.congr_fun H x
  apply dual_ext
  intro u
  change L (G (basic pz r u)) = 0
  by_cases hu : u none = 0
  · let a (j : Fin k) := if j = i then F (basic pz r (rowOf (rest u) i))
      else basic pz r (rowOf (rest u) j)
    have ha (v : Fin k → Index I) : G (basic pz r u) (faceIndex v) = ∏ j, a j (v j) := by
      change matrixEntry G (faceIndex v) u = _
      rw [hg (faceIndex v) u rfl]
      by_cases hv : ∀ j : Fin k, j ≠ i → rowOf (rest (faceIndex v)) j = rowOf (rest u) j
      · rw [ite_eq_left ⟨hu, hv⟩, prod_eq_single_of_mem i (mem_univ _)]
        · rw [show a i = F (basic pz r (rowOf (rest u) i)) from ite_eq_left rfl]
          rfl
        intro j _ hj
        have hj' : v j = rowOf (rest u) j := hv j hj
        rw [show a j = basic pz r (rowOf (rest u) j) from ite_eq_right hj,
          basic, WeightedC0.single_apply, ite_eq_left hj']
      rw [ite_eq_right (fun he => hv he.2)]
      obtain ⟨j,hj⟩ := not_forall.mp hv
      obtain ⟨hj,hj'⟩ := not_imp.mp hj
      symm
      apply prod_eq_zero (mem_univ j)
      rw [show a j = basic pz r (rowOf (rest u) j) from ite_eq_right hj,
          basic, WeightedC0.single_apply, ite_eq_right (show v j ≠ rowOf (rest u) j from hj')]
    rw [faceTensor h _ a ha]
    exact prod_eq_zero (mem_univ i) (by simp [a, hf])
  refine faceZero h _ fun v => ?_
  exact (hg (faceIndex v) u rfl).trans (ite_eq_right (fun he => hu he.1))

theorem faceBoundary_zero (h : ∀ u, L (basic pz r u) = faceValue k l u)
    (G : Op pz (Option (Fin k × I)) r)
    (hg : ∀ (v u : Index (Option (Fin k × I))), v none = 0 →
      matrixEntry G v u = 0) : ∀ x, L (G x) = 0 := by
  suffices H : L.comp G = 0 by
    exact fun x => DFunLike.congr_fun H x
  apply dual_ext
  intro u
  exact faceZero h _ fun v => hg (faceIndex v) u rfl


end
end DSWBlock.Phase.Germ

namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
noncomputable section

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A] {d : ℕ} {r : Radius}

def padA (A : Type) (a : J → FF pz d 1) : J ⊕ A → FF pz d 1 :=
  Sum.elim a (fun _ => 0)
def padW (W : J → Index I) (V : A → Index I) : J ⊕ A → Index I := Sum.elim W V

variable (a : J → FF pz d 1) (W : J → Index I) (V : A → Index I)

lemma split_zero (d : ℕ) : Expansion.split pz d 0 = 1 := by
  unfold Expansion.split
  exact prod_eq_one fun i _ => by rw [zero_pow (pow_ne_zero i pprime.ne_zero), dworkTheta_zero]

theorem pad_split (x : I → K) :
    (∏ j, Expansion.split pz d (lift pz d 1 (padA A a j) * mon (padW W V j) x)) =
      ∏ j, Expansion.split pz d (lift pz d 1 (a j) * mon (W j) x) := by
  rw [Fintype.prod_sum_type]
  simp [padA, padW, split_zero]

lemma eta_zero (r : Radius) (m : Index I) : eta r (0 : K) m = 0 := by
  unfold eta
  refine Eq.trans (tsum_congr fun n => show _ = (0 : Op pz I r) from ?_) tsum_zero
  rw [tailOp, zero_pow (pow_ne_zero _ pprime.ne_zero), mul_zero, zero_smul]

theorem pad_twistedE (r : Radius) (T : Finset I) (i : I) :
    twistedE r T (fun j => lift pz d 1 (padA A a j)) (padW W V) i =
      twistedE r T (fun j => lift pz d 1 (a j)) W i := by
  rw [twistedE, twistedE, connection, connection, Fintype.sum_sum_type]
  simp [padA, padW, eta_zero]

theorem pad_deriv (r : Radius) (T : Finset I) (i : I) :
    Action.deriv r T (fun j => lift pz d 1 (padA A a j)) (padW W V) i =
      Action.deriv r T (fun j => lift pz d 1 (a j)) W i := by
  rw [Action.deriv, Action.deriv, pad_twistedE]

theorem pad_arrow (r : Radius) (T : Finset I) (c : Finset I → I → K) (U S : Finset I) :
    arrow pz (fun j => lift pz d 1 (padA A a j)) (padW W V) r T c U S =
      arrow pz (fun j => lift pz d 1 (a j)) W r T c U S := by
  simp only [arrow, pad_deriv]

theorem pad_logArrow (r : Radius) (T : Finset I) (h : I) (e : Forms.Order I)
    (U S : Finset I) :
    Realization.logArrow r T h (fun j => lift pz d 1 (padA A a j)) (padW W V) e U S =
      Realization.logArrow r T h (fun j => lift pz d 1 (a j)) W e U S := by
  simp only [Realization.logArrow, pad_deriv]

namespace Realization

variable {a W V} {hd : 0 < d}
    (R : Realization hd (padA A a) (padW W V) r)

def trim : Realization hd a W r where
  e := R.e
  goodDeg j := R.goodDeg (.inl j)
  realizes := by
    refine ⟨R.realizes.1, fun x hx => ?_⟩
    rw [R.realizes.2 x hx, pad_split]
  comm := by
    intro T c U S
    simpa only [pad_arrow] using R.comm T c U S

theorem trim_op (T : Finset I) : R.trim.op T = R.op T := rfl
theorem trim_logOp (T : Finset I) (h : I) : R.trim.logOp T h = R.logOp T h := rfl

end Realization


end
end DSWBlock.Phase.Germ
namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action
open scoped Classical
noncomputable section
variable {I J A : Type} {d : ℕ}

variable [Fintype I] [Fintype J]

def phaseForm (a : J → K) (W : J → Index I) : MvPolynomial I K :=
  ∑ j, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (W j)) (a j)

def extraIndices (D : MvPolynomial I K) (j : ↥D.support) : Index I := j.val

def extraCoeffs (a : J → FF pz d 1) (D : MvPolynomial I K) : J ⊕ ↥D.support → K :=
  Sum.elim (fun j => lift pz d 1 (a j)) (fun j => D.coeff j.val)

lemma phaseForm_extra (a : J → FF pz d 1) (W : J → Index I) (D : MvPolynomial I K) :
    phaseForm (extraCoeffs a D) (padW W (extraIndices D)) =
      phaseForm (fun j => lift pz d 1 (a j)) W + D := by
  rw [phaseForm, Fintype.sum_sum_type]
  congr 1
  have hh : D = ∑ j : ↥D.support, MvPolynomial.monomial j.val (D.coeff j.val) := by
    rw [← Finset.attach_eq_univ, sum_attach (f := fun m => MvPolynomial.monomial m (D.coeff m))]
    exact D.as_sum
  refine Eq.trans ?_ hh.symm
  refine sum_congr rfl fun j _ => ?_
  change MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (extraIndices D j)) _ = _
  rw [show Finsupp.equivFunOnFinite.symm (extraIndices D j) = j.val by ext; rfl]
  rfl

omit [Fintype I] [Fintype J] in
theorem pad_near_coeffs (a : J → FF pz d 1) (D : MvPolynomial I K) (h : ∀ m, ‖D.coeff m‖ < 1) :
    ∀ j, ‖lift pz d 1 (padA (↥D.support) a j) - extraCoeffs a D j‖ < 1 := by
  rintro (j|j)
  · simp [padA, extraCoeffs]
  simpa [padA, extraCoeffs] using h j.val

theorem pad_realization (hd : 0 < d) (a : J → FF pz d 1) (W : J → Index I)
    (D : MvPolynomial I K) (h : ∀ m, ‖D.coeff m‖ < 1) :
    ∃ r, Nonempty (Realization hd (padA (↥D.support) a) (padW W (extraIndices D)) r) ∧
      near r (fun j => lift pz d 1 (padA (↥D.support) a j))
        (extraCoeffs a D) (padW W (extraIndices D)) :=
  realization_near hd _ _ _ (pad_near_coeffs a D h)

theorem phaseForm_test (a : J → K) (W : J → Index I) (F : Index I → K)
    (s : Finset (Index I)) (h : ∀ j, W j ∈ s) :
    (∑ m ∈ s, (phaseForm a W).coeff (Finsupp.equivFunOnFinite.symm m) * F m) =
      ∑ j, a j * F (W j) := by
  simp only [phaseForm, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    Equiv.apply_eq_iff_eq, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, h, ite_true]

theorem phaseForm_congr [Fintype A] {a : J → K} {W : J → Index I}
    {b : A → K} {V : A → Index I} (he : phaseForm a W = phaseForm b V) (F : Index I → K) :
    (∑ j, a j * F (W j)) = ∑ j, b j * F (V j) := by
  let s := univ.image W ∪ univ.image V
  rw [← phaseForm_test a W F s (fun j => mem_union_left _ (mem_image_of_mem _ (mem_univ j))),
    ← phaseForm_test b V F s (fun j => mem_union_right _ (mem_image_of_mem _ (mem_univ j))), he]

end
end DSWBlock.Phase.Germ

end zPdBoundary

section zPdWitness

/- Adapted from Witness.lean, F3bgcWeilTwoFullModulusMoment by @zhengjieji,
   Goldbach 5827b4f858 (Apache-2.0). Generalized to arbitrary odd primes. -/
open FullMoment

namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Dwork Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {X : Finset I → Type} {w : ∀ s, X s → PosReal}
    {U P : FredFamily w} {M : Entries w} {z : K} {k d : ℕ}

def KillsTop (M : Entries w) (d : ℕ) (l : space w univ →L[K] K) : Prop :=
  ∀ s : Level I d, ∀ x, l (M univ s.val x) = 0

def Witness (U : FredFamily w) (M : Entries w) (z : K) (d : ℕ) : Prop :=
  ∃ l : space w univ →L[K] K, l ≠ 0 ∧ (∀ x, z * l (U univ x) = l x) ∧ KillsTop M d l

theorem left_reduce (h : Commutes U M) (l : space w univ →L[K] K)
    (hl : l ≠ 0) (hm : KillsTop M d l)
    (hp : ∀ x, l (((1 - z • U univ)^k) x) = 0) : Witness U M z d := by
  induction k generalizing l with
  | zero =>
    exfalso
    apply hl
    ext x
    simpa using hp x
  | succ k ih =>
    by_cases hh : l.comp (1 - z • U univ) = 0
    · refine ⟨l,hl,fun x => ?_,hm⟩
      have he := DFunLike.congr_fun hh x
      change l ((1 - z • U univ) x) = 0 at he
      rw [sub_apply,one_apply_eq_self,smul_apply,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
      exact he.symm
    apply ih _ hh
    · intro t x
      change l ((1 - z • U univ) (M univ t.val x)) = 0
      rw [sub_apply,one_apply_eq_self,smul_apply, ← h univ t.val x,
        map_sub,map_smul,hm t,hm t,smul_zero,sub_zero]
    · intro x
      have he := hp x
      rw [pow_succ',mul_apply_eq_comp] at he
      exact he

omit [BasePrime] in
lemma top_unique (hn : Fintype.card I = d+1) (s : Level I (d+1)) :
    s = ⟨univ,card_univ.trans hn⟩ :=
  Subtype.ext (eq_univ_of_card s.val (s.property.trans hn.symm))

theorem dual_of_top {A : Finset I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ i, FiniteDimensional K (A i)] (N : ∀ t s, A s →ₗ[K] A t)
    (hn : Fintype.card I = d+1) (hh : 0 < Coh.hdim (matrixD N) (d+1)) :
    ∃ f : A univ →ₗ[K] K, f ≠ 0 ∧ ∀ s : Level I d, ∀ x, f (N univ s.val x) = 0 := by
  let t : Level I (d+1) := ⟨univ,card_univ.trans hn⟩
  let B := LinearMap.range ((LinearMap.proj t).comp (matrixD N d))
  have hb : B < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    have hs : Function.Surjective (matrixD N d) := by
      intro y
      obtain ⟨x,hx⟩ := (LinearMap.range_eq_top.mp h) (y t)
      refine ⟨x,funext fun s => ?_⟩
      rw [show s = t from top_unique hn s]
      exact hx
    have hz := Coh.hdim_at_exact (D := matrixD N) (d := d+1) (fun x _ => hs x)
    omega
  obtain ⟨f,hf,hb'⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hb inferInstance
  refine ⟨f,hf,fun s x => ?_⟩
  have hm : N univ s.val x ∈ B := by
    refine ⟨Pi.single s x,?_⟩
    change matrixD N d (Pi.single s x) t = N univ s.val x
    rw [matrixD_apply, sum_eq_single s]
    · rw [Pi.single_eq_same]
    · intro u _ hu
      rw [Pi.single_eq_of_ne hu,map_zero]
    · simp
  have hy : f (N univ s.val x) ∈ (⊥ : Submodule K K) := by
    rw [← hb']
    exact Submodule.mem_map_of_mem hm
  exact hy

theorem top_witness (h : Commutes U M) (g : Splits U P z k)
    [∀ s, FiniteDimensional K (genEigenspace (U s) z k)]
    (hn : Fintype.card I = d+1) (hh : 0 < Coh.hdim (restrictD h z k) (d+1)) :
    Witness U M z d := by
  obtain ⟨f,hf,hkill⟩ := dual_of_top (restrictEntry h z k) hn hh
  let p (s) := (P s).codRestrict (genEigenspace (U s) z k) (g s).lands
  let l := f.toContinuousLinearMap.comp (p univ)
  refine left_reduce (k := k) h l ?_ ?_ ?_
  · intro hz
    apply hf
    ext x
    have he : p univ x.val = x := Subtype.ext ((g univ).fixes _ x.property)
    have hx : f (p univ x.val) = 0 := DFunLike.congr_fun hz x.val
    rwa [he] at hx
  · intro t y
    have he : p univ (M univ t.val y) = restrictEntry h z k univ t.val (p t.val y) :=
      Subtype.ext (((g t.val).intertwine_pow (g univ) _ _ z k rfl rfl
        (M univ t.val) (h univ t.val) y).symm)
    change f (p univ _) = 0
    rw [he,hkill t]
  · intro x
    have he : p univ (((1 - z • U univ)^k) x) = 0 := Subtype.ext ((g univ).kills x)
    change f (p univ _) = 0
    rw [he,map_zero]

end
end DSWBlock.Phase.Germ

namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Dwork Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {X : Finset I → Type} {w : ∀ s, X s → PosReal}
    {U P : FredFamily w} {M : Entries w} {z : K} {k d : ℕ}

theorem Witness.top (h : Commutes U M) (g : Splits U P z k)
    [∀ s, FiniteDimensional K (genEigenspace (U s) z k)]
    (hn : Fintype.card I = d+1) (hk : 1 ≤ k) (hw : Witness U M z d) :
    0 < Coh.hdim (restrictD h z k) (d+1) := by
  obtain ⟨l,hl,he,hm⟩ := hw
  have ht : restrictD h z k (d+1) = 0 := hn ▸ Coh.graded_top K _ (restrictD h z k)
  rw [Coh.hdim,Coh.boundaries,ht,LinearMap.ker_zero]
  apply Nat.sub_pos_of_lt
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_top_iff_ne_top.mpr
  intro hh
  apply hl
  ext x
  let t : Level I (d+1) := ⟨univ,card_univ.trans hn⟩
  let a : genEigenspace (U t.val) z k := ⟨P univ x,(g univ).lands x⟩
  have hs := LinearMap.range_eq_top.mp hh
  obtain ⟨y,hy⟩ := hs (Pi.single t a)
  have hp : (∑ s : Level I d, M univ s.val (y s).val) = P univ x := by
    have hy' := congrFun hy t
    rw [Pi.single_eq_same,restrictD,matrixD_apply] at hy'
    have hv := congrArg Subtype.val hy'
    rw [Submodule.coe_sum] at hv
    exact hv
  have hproj : l (P univ x) = l x := (g univ).eigenfunctional hk l.toLinearMap he x
  change l x = 0
  rw [← hproj,← hp,map_sum]
  exact sum_eq_zero fun s _ => hm s _

end
end DSWBlock.Phase.Germ

namespace DSWBlock.Phase.Forms
variable [BasePrime]
open Dwork Finset DSWBlock.Phase.Germ TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r : Radius}
    {T R : Finset I} {b : J → K} {W : J → Index I} {e : Order I}
    {U : FredFamily (weights I r)} {z : K} {d k : ℕ}

def ClearBelow (T R : Finset I) (b : J → K) (W : J → Index I)
    (e : Order I) (d : ℕ) : Prop :=
  ∀ n < d, daggerCycles T R b W e n ≤ daggerBoundaries T R b W e n

lemma Compatible.exactBelow (hc : Compatible U T R b W e) (hg : Gains U)
    {P : FredFamily (weights I r)} (hs : Splits U P z k)
    (h : ClearBelow T R b W e d) : ∀ n < d, Coh.ExactAt (spectralDiff hc z k) n :=
  fun n hn => spectral_exact hc hg hs n (h n hn)

theorem Compatible.two_witness (hc : Compatible U T R b W e) (hg : Gains U)
    (hu : ∀ s, IsNuclear (U s)) (hz : z ≠ 0)
    (hn : Fintype.card I = d+1) (h : ClearBelow T R b W e d)
    (hp : 0 < (-1 : ℤ)^(d+1) * wedgeWeight U z) :
    Witness U (entries r T R b W e) z d := by
  obtain ⟨m,hm⟩ := wedge_splits U hu {z} (by simpa using hz)
  obtain ⟨Q,g,hh⟩ := hm m le_rfl
  obtain ⟨hf,hr⟩ := hh z (mem_singleton_self z)
  have hs := g ⟨z,mem_singleton_self z⟩
  have hex := hc.exactBelow hg hs h
  have he := wedge_top_two (spectral_squared hc z m) hn hex
  refine top_witness hc.commutes hs hn ?_
  rw [hr,he] at hp
  change 0 < Coh.hdim (spectralDiff hc z m) (d+1)
  omega

theorem Compatible.one_sign (hc : Compatible U T R b W e) (hg : Gains U)
    (hu : ∀ s, IsNuclear (U s)) (hz : z ≠ 0)
    (hn : Fintype.card I = d+1) (h : ClearBelow T R b W e (d+1)) :
    0 ≤ (-1 : ℤ)^(d+1) * wedgeWeight U z ∧
    (Witness U (entries r T R b W e) z d → 0 < (-1 : ℤ)^(d+1) * wedgeWeight U z) := by
  obtain ⟨m,hm⟩ := wedge_splits U hu {z} (by simpa using hz)
  obtain ⟨Q,g,hh⟩ := hm (m+1) (Nat.le_succ _)
  obtain ⟨hf,hr⟩ := hh z (mem_singleton_self z)
  have hs := g ⟨z,mem_singleton_self z⟩
  have hex := hc.exactBelow hg hs (d := Fintype.card I) (by rwa [hn])
  have he := wedge_top (spectral_squared hc z (m+1)) hex
  rw [hn] at he
  rw [hr,he]
  refine ⟨by positivity,fun hw => ?_⟩
  have hpos := Witness.top hc.commutes hs hn (Nat.succ_pos _) hw
  exact Nat.cast_pos.mpr hpos

end
end DSWBlock.Phase.Forms

namespace DSWBlock.Phase.Germ
variable [BasePrime]
open Dwork Finset TgfqtLongProof TgfqtLongProof.EvalSum
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r : Radius} {d : ℕ} {z : K}

def DirWitness (F : Op pz I r) (D : I → Op pz I r) (z : K) : Prop :=
  ∃ l : Dual I r, l ≠ 0 ∧ (∀ x, z * l (F x) = l x) ∧ ∀ i x, l (D i x) = 0

lemma DirWitness.pull {F G : Op pz I r} {D E : I → Op pz I r}
    (w : DirWitness G E z) (A : (Op pz I r)ˣ)
    (h : G * A.val = A.val * F) (hd : ∀ i, E i * A.val = A.val * D i) :
    DirWitness F D z := by
  obtain ⟨l,hl,hf,hk⟩ := w
  refine ⟨l.comp A.val,?_,fun x => ?_,fun i x => ?_⟩
  · intro he
    apply hl
    ext x
    have hh : l ((A.val * (A⁻¹).val) x) = 0 := DFunLike.congr_fun he ((A⁻¹).val x)
    rw [Units.mul_inv,one_apply_eq_self] at hh
    exact hh
  · change z * l ((A.val * F) x) = l (A.val x)
    rw [← h]
    exact hf _
  · change l ((A.val * D i) x) = 0
    rw [← hd]
    exact hk _ _

lemma dir_iff {F G : Op pz I r} {D E : I → Op pz I r} (A : (Op pz I r)ˣ)
    (h : G * A.val = A.val * F) (hd : ∀ i, E i * A.val = A.val * D i) :
    DirWitness G E z ↔ DirWitness F D z := by
  refine ⟨fun w => w.pull A h hd,fun w => w.pull A⁻¹ ?_ ?_⟩
  · apply A.isUnit.mul_left_inj.mp
    rw [mul_assoc, Units.inv_mul,mul_one,mul_assoc,h,← mul_assoc, Units.inv_mul,one_mul]
  · intro i
    apply A.isUnit.mul_left_inj.mp
    rw [mul_assoc, Units.inv_mul,mul_one,mul_assoc,hd i,← mul_assoc, Units.inv_mul,one_mul]

lemma dirs_iff {U : wedgeOp I r} {T R : Finset I} {a : J → K} {W : J → Index I}
    {e : Forms.Order I} (hn : Fintype.card I = d+1) :
    Witness U (Forms.entries r T R a W e) z d ↔
      DirWitness (U univ) (Forms.mixed r T R a W) z := by
  constructor
  · rintro ⟨l,hl,hf,hk⟩
    refine ⟨l,hl,hf,fun i x => ?_⟩
    let s := (univ : Finset I).erase i
    have hs : s.card = d := by simp [s,card_erase_of_mem,hn]
    have he : Forms.coeff r T R a W e univ s =
        Forms.sign e s i • Forms.mixed r T R a W i := by
      rw [Forms.coeff,sum_eq_single_of_mem i (mem_univ i)]
      · rw [ite_eq_left]
        exact ⟨notMem_erase _ _,(insert_erase (mem_univ i)).symm⟩
      · intro j _ hj
        exact ite_eq_right fun h => h.1 (mem_erase.mpr ⟨hj,mem_univ _⟩)
    have h : l (Forms.coeff r T R a W e univ s x) = 0 := hk ⟨s,hs⟩ x
    rw [he, smul_apply,map_smul,smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · rintro ⟨l,hl,hf,hk⟩
    refine ⟨l,hl,hf,fun s x => ?_⟩
    change l (Forms.coeff r T R a W e univ s.val x) = 0
    rw [Forms.coeff, linearFamilySum_apply,map_sum]
    refine sum_eq_zero fun i _ => ?_
    split
    · rw [smul_apply,map_smul,hk,smul_zero]
    · simp

variable {m : ℕ} {hm : 0 < m} {a : J → FF pz m 1} {W : J → Index I}
    (R : Realization hm a W r) (T : Finset I) (h : I)
    {b : J → K} (hb : Action.near r (fun j => lift pz m 1 (a j)) b W)
    {e : Forms.Order I}

theorem six_dirs (hn : Fintype.card I = d+1) :
    Witness (R.conjugated T hb) (Forms.entries r T ∅ b W e) z d ↔
      DirWitness (R.op T univ) (Action.deriv r T (Realization.liftA a) W) z := by
  rw [dirs_iff hn]
  refine dir_iff (R.gauge hb) (R.conjugated_mul T hb univ) (fun i => ?_)
  rw [Forms.mixed,ite_eq_right (notMem_empty i)]
  exact R.gauge_dir T hb i

theorem log_dirs (hn : Fintype.card I = d+1) (hh : h ∉ T) :
    Witness (R.logConjugated T h hb) (Forms.entries r T {h} b W e) z d ↔
      DirWitness (R.logOp T h univ)
        (fun i => Realization.logDir h i (Action.deriv r T (Realization.liftA a) W i)) z := by
  rw [dirs_iff hn]
  exact dir_iff (R.gauge hb) (R.logConjugated_mul T h hb univ) (R.gauge_logDir T h hb hh)

end
end DSWBlock.Phase.Germ

end zPdWitness

section zPdRawCut

/- Adapted from Auxiliary, Mixed, F3bgcWeilTwoFullModulusMoment by @zhengjieji,
   Goldbach 5827b4f858 (Apache-2.0). Generalized to arbitrary odd primes. -/
open FullMoment
noncomputable section
open scoped Classical
variable [DSWBlock.Phase.BasePrime]
namespace DSWBlock.Phase.Forms
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset DSWBlock.Phase.Germ
variable {I J : Type} [Fintype I] [Fintype J]
lemma rawMixed_oc (T R : Finset I) (b : J → K) (W : J → Index I) (i : I)
    {f : PowerSeriesCoeffs I} (hf : Affine.OC total f) :
    Affine.OC total (rawMixed T R b W i f) := by
  obtain ⟨r,x,hx⟩ := exists_series hf
  have he : (fun u => mixed r T R b W i x u) = rawMixed T R b W i f := by
    funext u
    rw [rawMixed_compat,funext hx]
  rw [← he]
  exact weighted_OC _
end DSWBlock.Phase.Forms
namespace DSWBlock.Phase.Forms.Koszul
open TgfqtLongProof.EvalSum TgfqtLongProof.EvalSum.Action Dwork Finset DSWBlock.Phase.Germ
open scoped Classical
noncomputable section

def oc {X : Type} (w : X → ℕ) : Submodule K (X → K) where
  carrier := {f | Affine.OC w f}; add_mem' := fun {_ _} hf hg => Affine.OC.add hf hg
  zero_mem' := Affine.OC.zero w
  smul_mem' c f hf := by
    obtain ⟨ρ,C,h0,h1,hC,h⟩ := hf
    refine ⟨ρ,‖c‖*C,h0,h1,by positivity,fun i => ?_⟩
    rw [Pi.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

abbrev OCV (I : Type) [Fintype I] := ↥(oc (total (I := I)))

variable {I J : Type} [Fintype I] [Fintype J] {d : ℕ}

def direction (T R : Finset I) (b : J → K) (W : J → Index I) (i : I) :
    Module.End K (OCV I) :=
  (rawMixed T R b W i).restrict (fun _ hf => rawMixed_oc T R b W i hf)

def cut (d : ℕ) : Sheet I (OCV I) →ₗ[K] Raw I d where
  toFun x s := (x s.val).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma cut_oc (d : ℕ) (x : Sheet I (OCV I)) : OCForms I d (cut d x) :=
  fun s => (x s.val).property

def fill {x : Raw I d} (hx : OCForms I d x) : Sheet I (OCV I) :=
  fun s => if h : s.card = d then ⟨x ⟨s,h⟩,hx ⟨s,h⟩⟩ else 0

lemma cut_fill {x : Raw I d} (hx : OCForms I d x) : cut d (fill hx) = x := by
  funext s
  change (fill hx s.val).val = _
  rw [fill,dite_eq_left s.property]

variable (T R : Finset I) (b : J → K) (W : J → Index I) (e : Order I)

lemma cut_delta (d : ℕ) (x : Sheet I (OCV I)) :
    rawDiff T R b W e d (cut d x) = cut (d+1) (delta e (direction T R b W) x) := by
  funext s
  rw [rawDiff,matrixD_apply]
  change _ = (oc total).subtype (delta e (direction T R b W) x s.val)
  rw [delta_apply,map_sum]
  simp only [rawCoeff,LinearMap.sum_apply]
  rw [sum_comm]
  refine Eq.trans (sum_subset (subset_univ s.val) ?_).symm ?_
  · intro i _ hi
    refine sum_eq_zero fun t _ => ?_
    have hn : ¬(i ∉ t.val ∧ s.val = insert i t.val) := fun h =>
      hi (h.2.symm ▸ mem_insert_self i t.val)
    rw [ite_eq_right hn,LinearMap.zero_apply]
  · refine sum_congr rfl fun i hi => ?_
    let t : Level I d := ⟨s.val.erase i,by rw [card_erase_of_mem hi,s.property,Nat.add_sub_cancel]⟩
    rw [sum_eq_single_of_mem t (mem_univ t)]
    · rw [ite_eq_left (show i ∉ t.val ∧ s.val = insert i t.val from
        ⟨notMem_erase i s.val,(insert_erase hi).symm⟩)]
      rfl
    · intro u _ hu
      have hn : ¬(i ∉ u.val ∧ s.val = insert i u.val) := by
        rintro ⟨h1,h2⟩
        apply hu
        apply Subtype.ext
        change u.val = s.val.erase i
        rw [h2,erase_insert h1]
      rw [ite_eq_right hn,LinearMap.zero_apply]

theorem direction_flat : Flat e univ (direction T R b W) := by
  intro x s _
  obtain hd|⟨d,hd⟩ := Nat.lt_or_ge s.card 2 |>.imp_right Nat.exists_eq_add_of_le'
  · rw [delta_apply]
    refine sum_eq_zero fun i hi => ?_
    have h0 : s.erase i = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hi];omega)
    rw [h0,delta_apply,sum_empty,map_zero,smul_zero]
  · have h := rawDiff_squared (T := T) (R := R) (b := b) (W := W) (e := e) (cut_oc d x)
    rw [cut_delta,cut_delta] at h
    exact Subtype.ext (congrFun h ⟨s,hd⟩)

variable {T R b W e}

theorem cut_boundary {x : Sheet I (OCV I)} (hx : Boundary e univ (direction T R b W) d x) :
    cut d x ∈ daggerBoundaries T R b W e d := by
  obtain ⟨y,hy⟩ := hx
  cases d with
  | zero =>
    rw [daggerBoundaries_zero,Submodule.mem_bot]
    funext s
    change (x s.val).val = 0
    rw [← hy s.val (subset_univ s.val) s.property,delta_apply,card_eq_zero.mp s.property,sum_empty]
    rfl
  | succ d =>
    refine (daggerBoundaries_succ_iff _).mpr ⟨cut d y,cut_oc d y,?_⟩
    rw [cut_delta]
    exact funext fun s => congrArg Subtype.val (hy s.val (subset_univ s.val) s.property)

theorem fill_closed {x : Raw I d} (hx : OCForms I d x) (hc : rawDiff T R b W e d x = 0) :
    Closed e univ (direction T R b W) d (fill hx) := by
  intro s _ hs
  have hh := cut_delta T R b W e d (fill hx)
  rw [cut_fill,hc] at hh
  exact Subtype.ext (congrFun hh.symm ⟨s,hs⟩)

theorem Clear.below {m : ℕ} (h : Clear e univ (direction T R b W) m) :
    ClearBelow T R b W e m := by
  intro d hd x hx
  obtain ⟨hoc,hx⟩ := (daggerCycles_iff x).mp hx
  have ht := cut_boundary (h d hd _ (fill_closed hoc hx))
  rwa [cut_fill] at ht

end
end DSWBlock.Phase.Forms.Koszul

end

end zPdRawCut
