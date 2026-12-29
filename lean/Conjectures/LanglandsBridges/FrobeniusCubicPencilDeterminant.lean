import Mathlib

/-!
The Frobenius squares cover the ground field. A Nullstellensatz argument
then gives surjectivity of u ↦ M(u)y for every nonzero y over every extension.

Take 2n independent coordinates for the ends of a pencil. At a root t,
normalize a kernel vector y of M(w), with w = u + tv. Its entries cost at
most h−1 parameters and the equations on w leave at most n−h more.
A zero coordinate of y would lower the count further, so the adjugate is
nonzero. Differentiating the adjugate identity shows that a repeated root
would give another nonzero linear relation on v. Both possibilities
contradict independence. The resultant detects the resulting open set.

For irreducibility, interpolate kernels and right inverses, using an
adjugate to keep the interpolated matrices singular. A factor vanishing
on the singular locus has degree at least h by restriction to a good line.
-/

namespace FPC
noncomputable section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {h n : ℕ}

def mat (M : Fin h → Fin h → Fin n → k) (u : Fin n → k) :
    Matrix (Fin h) (Fin h) k :=
  Matrix.of fun i j => ∑ l, M i j l * u l

def emat (M : Fin h → Fin h → Fin n → k) (y : Fin h → k) :
    Matrix (Fin h) (Fin n) k :=
  Matrix.of fun i l => ∑ j, M i j l * y j

def extend (K : Type) [Field K] [Algebra k K] (M : Fin h → Fin h → Fin n → k) :
    Fin h → Fin h → Fin n → K := fun i j l => algebraMap k K (M i j l)

def pencilMat (M : Fin h → Fin h → Fin n → k) (u v : Fin n → k) :
    Matrix (Fin h) (Fin h) (Polynomial k) :=
  Matrix.of (fun i j : Fin h => ∑ l : Fin n, Polynomial.C (M i j l) *
    (Polynomial.C (u l) + Polynomial.X * Polynomial.C (v l)))

def pencil (M : Fin h → Fin h → Fin n → k) (u v : Fin n → k) : Polynomial k :=
  (pencilMat M u v).det

def poly (M : Fin h → Fin h → Fin n → k) : MvPolynomial (Fin n) k :=
  (Matrix.of (fun i j : Fin h =>
    ∑ l : Fin n, MvPolynomial.C (M i j l) *
      (MvPolynomial.X l : MvPolynomial (Fin n) k))).det

def OpenPencils (M : Fin h → Fin h → Fin n → k) : Prop :=
  let val := fun (P : MvPolynomial (Fin n ⊕ Fin n) k)
      (u v : Fin n → k) => MvPolynomial.eval (Sum.elim u v) P
  ∃ P : MvPolynomial (Fin n ⊕ Fin n) k,
    (∃ u v, val P u v ≠ 0) ∧
    ∀ u v, (val P u v ≠ 0 →
      v ≠ 0 ∧ (pencil M u v).natDegree = h ∧
      ∃ S : Finset k, S.card = h ∧ ∀ t : k,
        (t ∈ S ↔ (pencil M u v).eval t = 0) ∧
        (t ∈ S → (pencil M u v).derivative.eval t ≠ 0))

end
end FPC

namespace FPC
variable {k : Type} [Field k] {h n : ℕ}

lemma emat_mulVec (M : Fin h → Fin h → Fin n → k) (y : Fin h → k) (u : Fin n → k) :
    (emat M y).mulVec u = (mat M u).mulVec y := by
  funext i
  simp only [Matrix.mulVec, dotProduct, emat, mat, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => mul_right_comm _ _ _

lemma pencil_eval (M : Fin h → Fin h → Fin n → k) (u v : Fin n → k) (t : k) :
    (pencil M u v).eval t = (mat M (u + t • v)).det := by
  change Polynomial.evalRingHom t (pencilMat M u v).det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  change Polynomial.eval t (pencilMat M u v i j) = _
  simp [pencilMat, mat, Polynomial.eval_finsetSum, mul_comm t]

lemma poly_eval (M : Fin h → Fin h → Fin n → k) (u : Fin n → k) :
    MvPolynomial.eval u (poly M) = (mat M u).det := by
  rw [poly, RingHom.map_det]
  congr 1
  ext i j
  change MvPolynomial.eval u (∑ l, MvPolynomial.C (M i j l) * MvPolynomial.X l) = _
  simp [mat]

end FPC

namespace FPC
open Polynomial
variable {k : Type} [Field k] {h n : ℕ} (M : Fin h → Fin h → Fin n → k) (u v : Fin n → k)

lemma pencil_eq_det : pencil M u v =
    ((X : Polynomial k) • (mat M v).map C + (mat M u).map C).det := by
  unfold pencil
  congr 1
  apply Matrix.ext
  intro i j
  simp only [pencilMat, mat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

lemma pencil_coeff : (pencil M u v).coeff h = (mat M v).det := by
  rw [pencil_eq_det]
  simpa only [Fintype.card_fin] using coeff_det_X_add_C_card (mat M v) (mat M u)

lemma pencil_natDegree_le : (pencil M u v).natDegree ≤ h := by
  rw [pencil_eq_det]
  simpa only [Fintype.card_fin] using natDegree_det_X_add_C_le (mat M v) (mat M u)

end FPC

namespace FPC
open Polynomial

section
variable {k : Type} [Field k] {h n : ℕ}

noncomputable def assay {R : Type} [CommRing R] (h : ℕ) (p : R[X]) : R :=
  p.coeff h * resultant p p.derivative h h

lemma map_assay {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (p : R[X]) :
    f (assay h p) = assay h (p.map f) := by
  rw [assay,assay,map_mul,coeff_map,derivative_map,resultant_map_map]

lemma assay_ne_iff [IsAlgClosed k] (hh : 0 < h) (p : k[X]) (hle : p.natDegree ≤ h) :
    assay h p ≠ 0 ↔ p.natDegree = h ∧ ∀ t : k, p.eval t = 0 → p.derivative.eval t ≠ 0 := by
  have eq (hd : p.natDegree = h) :
      resultant p p.derivative h h =
        p.leadingCoeff ^ h * (p.roots.map p.derivative.eval).prod := by
    rw [← hd, resultant_eq_prod_eval p _ _ ((natDegree_derivative_le _).trans (Nat.sub_le _ _))
      (IsAlgClosed.splits _)]
  have nz (hd : p.natDegree = h) : p ≠ 0 := by
    rintro rfl
    simp only [natDegree_zero] at hd
    omega
  rw [assay,mul_ne_zero_iff]
  constructor
  · rintro ⟨ha,hb⟩
    have hd := natDegree_eq_of_le_of_coeff_ne_zero hle ha
    rw [eq hd] at hb
    refine ⟨hd,fun t ht he => (mul_ne_zero_iff.mp hb).2 ?_⟩
    exact Multiset.prod_eq_zero_iff.mpr (Multiset.mem_map.mpr
      ⟨t,(mem_roots (nz hd)).mpr ht,he⟩)
  · rintro ⟨hd,hs⟩
    have hl := leadingCoeff_ne_zero.mpr (nz hd)
    refine ⟨by rw [← hd,coeff_natDegree]; exact hl,?_⟩
    rw [eq hd]
    apply mul_ne_zero (pow_ne_zero _ hl)
    apply Multiset.prod_ne_zero
    intro hi
    obtain ⟨t,ht,he⟩ := Multiset.mem_map.mp hi
    exact hs t ((mem_roots (nz hd)).mp ht) he

lemma listRoots [IsAlgClosed k] (p : k[X]) (hh : 0 < h) (hd : p.natDegree = h)
    (hs : ∀ t : k, p.eval t = 0 → p.derivative.eval t ≠ 0) :
    ∃ S : Finset k, S.card = h ∧ ∀ t : k,
      (t ∈ S ↔ p.eval t = 0) ∧ (t ∈ S → p.derivative.eval t ≠ 0) := by
  classical
  have nz : p ≠ 0 := by
    rintro rfl
    simp only [natDegree_zero] at hd
    omega
  have hsep : p.Separable := by
    rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k]
    intro t
    simp only [coe_aeval_eq_eval]
    exact or_iff_not_imp_left.mpr fun ht => hs t (not_ne_iff.mp ht)
  refine ⟨p.roots.toFinset,?_,fun t => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots,hd]
  · have ht : t ∈ p.roots.toFinset ↔ p.eval t = 0 :=
      Multiset.mem_toFinset.trans (mem_roots nz)
    exact ⟨ht,fun g => hs t (ht.mp g)⟩

noncomputable def pencilModel (M : Fin h → Fin h → Fin n → k) :
    Polynomial (MvPolynomial (Fin n ⊕ Fin n) k) :=
  (Matrix.of fun i j : Fin h => ∑ l : Fin n, C (MvPolynomial.C (M i j l)) *
    (C (MvPolynomial.X (Sum.inl l)) + X * C (MvPolynomial.X (Sum.inr l)))).det

lemma pencil_map (M : Fin h → Fin h → Fin n → k) {K : Type} [Field K]
    (f : MvPolynomial (Fin n ⊕ Fin n) k →+* K)
    (L : Fin h → Fin h → Fin n → K) (u v : Fin n → K)
    (hM : ∀ i j l, f (MvPolynomial.C (M i j l)) = L i j l)
    (hu : ∀ l, f (MvPolynomial.X (Sum.inl l)) = u l)
    (hv : ∀ l, f (MvPolynomial.X (Sum.inr l)) = v l) :
    (pencilModel M).map f = pencil L u v := by
  unfold pencilModel pencil
  change (mapRingHom f) _ = _
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change Polynomial.map f (∑ l, C (MvPolynomial.C (M i j l)) *
    (C (MvPolynomial.X (Sum.inl l)) + X * C (MvPolynomial.X (Sum.inr l)))) = _
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_add, map_C, map_X,
    hM,hu,hv,pencilMat,Matrix.of_apply]

lemma nonzero_slope (M : Fin h → Fin h → Fin n → k) (u v : Fin n → k) (hh : 0 < h)
    (hd : (pencil M u v).natDegree = h) : v ≠ 0 := by
  rintro rfl
  have hv : mat M 0 = 0 := by
    ext i j
    simp [mat]
  let _ : Nonempty (Fin h) := ⟨⟨0,hh⟩⟩
  have hp : pencil M u 0 ≠ 0 := by
    intro he
    rw [he,natDegree_zero] at hd
    omega
  have h0 := pencil_coeff M u 0
  rw [hv, Matrix.det_zero] at h0
  apply leadingCoeff_ne_zero.mpr hp
  rw [← coeff_natDegree,hd,h0]
end

theorem goodOpen {k : Type} [Field k] [IsAlgClosed k] {h n : ℕ} (hh : 0 < h)
    (M : Fin h → Fin h → Fin n → k)
    (K : Type) [Field K] [IsAlgClosed K] [Algebra k K]
    (u v : Fin n → K)
    (hdeg : (pencil (extend K M) u v).natDegree = h)
    (hs : ∀ t : K, (pencil (extend K M) u v).eval t = 0 →
      (pencil (extend K M) u v).derivative.eval t ≠ 0) :
    OpenPencils M := by
  classical
  let P := assay h (pencilModel M)
  have hp : P ≠ 0 := by
    let f := MvPolynomial.eval₂Hom (algebraMap k K) (Sum.elim u v)
    have hP : f P ≠ 0 := by
      unfold P
      rw [map_assay, pencil_map M f (extend K M) u v]
      · exact (assay_ne_iff hh _ (pencil_natDegree_le _ _ _)).mpr ⟨hdeg,hs⟩
      · exact fun i j l => MvPolynomial.eval₂Hom_C _ _ _
      · exact fun l => MvPolynomial.eval₂Hom_X' _ _ _
      · exact fun l => MvPolynomial.eval₂Hom_X' _ _ _
    intro h
    exact hP (h ▸ map_zero f)
  refine ⟨P,?_,?_⟩
  · by_contra! h
    apply hp
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    have hx : x = Sum.elim (fun i => x (Sum.inl i)) (fun i => x (Sum.inr i)) := by
      funext i
      cases i <;> rfl
    conv => lhs; rw [hx]
    exact h _ _
  · intro a b hab
    change MvPolynomial.eval (Sum.elim a b) (assay _ _) ≠ 0 at hab
    rw [map_assay, pencil_map M _ M a b] at hab
    · obtain ⟨hd,hs'⟩ := (assay_ne_iff hh _ (pencil_natDegree_le _ _ _)).mp hab
      exact ⟨nonzero_slope M a b hh hd,hd,listRoots _ hh hd hs'⟩
    · exact fun _ _ _ => MvPolynomial.eval_C _
    · exact fun _ => MvPolynomial.eval_X _
    · exact fun _ => MvPolynomial.eval_X _

end FPC

namespace FPC
open MvPolynomial Matrix
variable {k K : Type} [Field k] [Field K] [Algebra k K] {h n : ℕ}

def Detects (M : Fin h → Fin h → Fin n → k) : Prop :=
  ∀ x y : Fin h → k, x ≠ 0 → y ≠ 0 →
    ∃ l, (∑ i, ∑ j, x i * y j ^ 2 * M i j l) ≠ 0

def Regular (M : Fin h → Fin h → Fin n → k) : Prop :=
  ∀ y : Fin h → k, y ≠ 0 → Function.Surjective (emat M y).mulVec

lemma bilinear_detects [IsAlgClosed k] {M : Fin h → Fin h → Fin n → k}
    (hm : Detects M) (x y : Fin h → k)
    (he : ∀ l, (∑ i, ∑ j, x i * y j * M i j l) = 0) : x = 0 ∨ y = 0 := by
  by_contra! hn
  choose z hz using fun j => IsAlgClosed.exists_pow_nat_eq (y j) (n := 2) (by decide)
  have hnz : z ≠ 0 := by
    intro h0
    apply hn.2
    funext j
    rw [← hz, h0]
    simp
  obtain ⟨l, hl⟩ := hm x z hn.1 hnz
  exact hl (by simp_rw [hz]; exact he l)

-- The absence of generalized zero entries persists over any extension field.
lemma regular_extend [IsAlgClosed k] {M : Fin h → Fin h → Fin n → k}
    (hm : Detects M) (K : Type) [Field K] [Algebra k K] :
    Regular (extend K M) := by
  classical
  let f (l : Fin n) : MvPolynomial (Fin h ⊕ Fin h) k :=
    ∑ i, ∑ j, X (.inl i) * X (.inr j) * C (M i j l)
  let L := Ideal.span (Set.range f)
  have hx (i j : Fin h) : X (.inl i) * X (.inr j) ∈ L.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    apply mem_vanishingIdeal_iff.mpr
    intro x h
    have hz (l : Fin n) : (∑ a, ∑ b, x (.inl a) * x (.inr b) * M a b l) = 0 := by
      have hv := mem_zeroLocus_iff.mp h (f l) (Ideal.subset_span (Set.mem_range_self l))
      simpa [f] using hv
    rw [map_mul, aeval_X, aeval_X]
    rcases bilinear_detects hm (fun a => x (.inl a)) (fun b => x (.inr b)) hz with ha | hb
    · exact mul_eq_zero.mpr (.inl (congrFun ha i))
    · exact mul_eq_zero.mpr (.inr (congrFun hb j))
  intro y hy
  apply LinearIndependent.mulVec_surjective
  apply Matrix.vecMul_injective_iff.mp
  apply (LinearMap.ker_eq_bot (f := (emat (extend K M) y).vecMulLinear)).mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x he
  let φ : MvPolynomial (Fin h ⊕ Fin h) k →ₐ[k] K := aeval (Sum.elim x y)
  have hsub : L ≤ RingHom.ker φ := by
    apply Ideal.span_le.mpr
    rintro _ ⟨l,rfl⟩
    apply RingHom.mem_ker.mpr
    have hv := congrFun he l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, emat, Matrix.of_apply,
      extend, Finset.mul_sum, Pi.zero_apply] at hv
    simp only [φ, f, map_sum, map_mul, aeval_X, aeval_C, Sum.elim_inl, Sum.elim_inr]
    convert hv using 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  funext i
  obtain ⟨d, hd⟩ := hx i j
  have hzero := RingHom.mem_ker.mp (hsub hd)
  rw [map_pow] at hzero
  have hz := eq_zero_of_pow_eq_zero hzero
  simp only [φ, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr] at hz
  exact (mul_eq_zero.mp hz).resolve_right hj

end FPC

namespace FPC
open Matrix Module
variable {k K I J : Type} [Field k] [Field K] [Algebra k K]

-- The algebraic matroid counts independent coordinates in a generated field.
theorem card_le_of_adjoin {z : I → K} [Fintype I] (hz : AlgebraicIndependent k z)
    {H : Finset K} (hmem : ∀ i, z i ∈ IntermediateField.adjoin k (H : Set K)) :
    Fintype.card I ≤ H.card := by
  classical
  let M := AlgebraicIndependent.matroid k K
  have hi : M.Indep (Set.range z) :=
    AlgebraicIndependent.matroid_indep_iff.mpr hz.to_subtype_range
  have hc : Set.range z ⊆ M.closure (H : Set K) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact (Subalgebra.mem_algebraicClosure _ _).mpr
      (IntermediateField.isAlgebraic_adjoin_iff.mp
        (isAlgebraic_algebraMap (A := K)
          (⟨z i, hmem i⟩ : IntermediateField.adjoin k (H : Set K))))
  have h := hi.encard_le_eRk_of_subset hc
  rw [M.eRk_closure_eq] at h
  have hl := h.trans (M.eRk_le_encard _)
  rw [hz.injective.encard_range, ENat.card_eq_coe_fintype_card,
    Set.encard_coe_eq_coe_finsetCard] at hl
  exact_mod_cast hl

-- Independent linear equations on the parameter tuple lower its span dimension.
theorem parameter_rank [Fintype I] [Fintype J] (M : Matrix I J k)
    (hs : Function.Surjective M.mulVec) (p : J → K)
    (hp : (M.map (algebraMap k K)).mulVec p = 0) :
    finrank k (Submodule.span k (Set.range p)) + Fintype.card I ≤ Fintype.card J := by
  let f := Fintype.linearCombination k p
  have hle : Submodule.span k (Set.range M.row) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    simp only [f, Fintype.linearCombination_apply, Matrix.row_apply, Algebra.smul_def]
    exact congrFun hp i
  have h := Submodule.finrank_mono hle
  rw [← M.rank_eq_finrank_span_row, Matrix.mulVec_surjective_iff_rank_eq_card.mp hs] at h
  rw [← Fintype.range_linearCombination, ← Module.finrank_pi k (ι := J)]
  exact (Nat.add_le_add_left h _).trans_eq f.finrank_range_add_finrank_ker


noncomputable section

def gen (k : Type) [Field k] [Algebra k K] (P : Finset K) :=
  IntermediateField.adjoin k (P : Set K)

lemma in_gen {z : K} {P : Finset K} (hz : z ∈ P) : z ∈ gen k P :=
  IntermediateField.subset_adjoin k (P : Set K) hz

lemma gen_mono {P Q : Finset K} (h : P ⊆ Q) : gen k P ≤ gen k Q :=
  IntermediateField.adjoin_le_iff.mpr (fun _ hx => in_gen (h hx))

open scoped Classical

theorem compress [Fintype I] [Fintype J] (P : Finset K)
    (M : Matrix I J (gen k P)) (hs : Function.Surjective M.mulVec) (p : J → K)
    (hp : (M.map (algebraMap (gen k P) K)).mulVec p = 0) :
    ∃ T : Finset K, T.card + Fintype.card I ≤ Fintype.card J ∧
      ∀ j, p j ∈ gen k (P ∪ T) := by
  have : Module.Finite (gen k P) (Submodule.span (gen k P) (Set.range p)) := by
    rw [← Fintype.range_linearCombination]
    infer_instance
  obtain ⟨T, _, hcard, heq, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn (gen k P) (Set.range p)
  refine ⟨T, hcard.symm ▸ parameter_rank M hs p hp, ?_⟩
  intro j
  have hmem : p j ∈ Submodule.span (gen k P) (T : Set K) :=
    heq.symm ▸ Submodule.subset_span (Set.mem_range_self j)
  let G := gen k (P ∪ T)
  refine Submodule.span_induction (p := fun x _ => x ∈ G) ?_ G.zero_mem ?_ ?_ hmem
  · intro x hx
    exact in_gen (Finset.mem_union.mpr (.inr hx))
  · exact fun _ _ _ _ hx hy => G.add_mem hx hy
  · intro a x _ hx
    rw [Algebra.smul_def]
    exact G.mul_mem (gen_mono (Finset.subset_union_left (s₁ := P) (s₂ := T)) a.property) hx

variable {h n : ℕ}

theorem param_coordinates {M : Fin h → Fin h → Fin n → k} [IsAlgClosed k]
    (hm : Detects M) (w : Fin n → K) (y : Fin h → K) (i : Fin h)
    (hyi : y i = 1) (hy : (mat (extend K M) w).mulVec y = 0) :
    ∃ G : Finset K, G.card + 1 ≤ n ∧
      (∀ j, y j = 0 → G.card + 2 ≤ n) ∧
      (∀ j, y j ∈ gen k G) ∧ ∀ l, w l ∈ gen k G := by
  classical
  let s := (Finset.univ.erase i).filter (fun j => y j ≠ 0)
  let P := s.image y
  have hmem (j : Fin h) : y j ∈ gen k P := by
    by_cases h : j = i
    · rw [h, hyi]; exact (gen k P).one_mem
    by_cases hz : y j = 0
    · rw [hz]; exact (gen k P).zero_mem
    exact in_gen (Finset.mem_image_of_mem y
      (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩, hz⟩))
  let y' : Fin h → gen k P := fun j => ⟨y j, hmem j⟩
  have hn : y' ≠ 0 := by
    intro h
    have hz : y i = 0 := congrArg Subtype.val (congrFun h i)
    exact one_ne_zero (hyi.symm.trans hz)
  let A := emat (extend (gen k P) M) y'
  have hA : Function.Surjective A.mulVec := regular_extend hm (gen k P) y' hn
  have eq : A.map (algebraMap (gen k P) K) = emat (extend K M) y := by
    ext i j
    simp only [Matrix.map_apply, A, emat, extend, Matrix.of_apply, map_sum, map_mul,
      ← IsScalarTower.algebraMap_apply k (gen k P) K]
    rfl
  have he : (A.map (algebraMap (gen k P) K)).mulVec w = 0 := by
    rw [eq, emat_mulVec]
    exact hy
  obtain ⟨T, ht, hw⟩ := compress P A hA w he
  rw [Fintype.card_fin, Fintype.card_fin] at ht
  have hP : P.card ≤ s.card := Finset.card_image_le
  have hu := Finset.card_union_le P T
  have hs : s.card + 1 ≤ h := by
    have ha : s ⊆ Finset.univ.erase i := Finset.filter_subset _ _
    have hc := Finset.card_erase_add_one (Finset.mem_univ i)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    exact (Nat.add_le_add_right (Finset.card_le_card ha) 1).trans_eq hc
  refine ⟨P ∪ T, by omega, ?_, fun j => gen_mono Finset.subset_union_left (hmem j), hw⟩
  intro j hj
  have hne : j ≠ i := by
    rintro rfl
    exact one_ne_zero (hyi.symm.trans hj)
  have hj' := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  have hsub : s ⊆ (Finset.univ.erase i).erase j := by
    intro l hl
    obtain ⟨hl, hn⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ hj), hl⟩
  have hc := Finset.card_erase_add_one hj'
  have hc' := Finset.card_erase_add_one (Finset.mem_univ i)
  rw [Finset.card_univ, Fintype.card_fin] at hc'
  have := Finset.card_le_card hsub
  omega

end
end FPC

namespace FPC
open Matrix Polynomial
variable {k : Type} [Field k] {h n : ℕ}

-- Replacing one column by a vector detected by the left kernel gives a
-- nonsingular matrix when every nonzero kernel vector uses that column.
lemma adj_nonzero (A : Matrix (Fin h) (Fin h) k) (hd : A.det = 0) (i : Fin h)
    (hker : ∀ z : Fin h → k, z ≠ 0 → A.mulVec z = 0 → z i ≠ 0) :
    A.adjugate ≠ 0 := by
  obtain ⟨x, hx, he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  let b : Fin h → k := Pi.single j 1
  intro hz
  have hu : (A.updateCol i b).det = 0 := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, hz, Matrix.zero_mulVec]
    rfl
  obtain ⟨z, hn, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hu
  have hzero : z i = 0 := by
    have ht := congrArg (fun y => x ⬝ᵥ y) hv
    change x ⬝ᵥ ((A.updateCol i b).mulVec z) = x ⬝ᵥ (0 : Fin h → k) at ht
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_updateCol, he, dotProduct_zero,
      show x ⬝ᵥ b = x j by rw [show b = Pi.single j (1 : k) by rfl, dotProduct_single, mul_one],
      ← Pi.single, single_dotProduct] at ht
    exact (mul_eq_zero.mp ht).resolve_left hj
  apply hker z hn _ hzero
  funext a
  have hz' : A.mulVec z a = (A.updateCol i b).mulVec z a := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : l = i
    · rw [hl, hzero, mul_zero, mul_zero]
    · rw [Matrix.updateCol_ne hl]
  exact hz'.trans (congrFun hv a)

lemma eval_pencil_matrix (M : Fin h → Fin h → Fin n → k) (u v : Fin n → k) (t : k) :
    (evalRingHom t).mapMatrix (pencilMat M u v) = mat M (u + t • v) := by
  ext i j
  change Polynomial.eval t (pencilMat M u v i j) = _
  simp [pencilMat, mat, Polynomial.eval_finsetSum, mul_comm t]

lemma deriv_pencil_matrix (M : Fin h → Fin h → Fin n → k) (u v : Fin n → k) (t : k) :
    (pencilMat M u v).map (fun p => p.derivative.eval t) = mat M v := by
  ext i j
  simp [pencilMat, mat, Polynomial.eval_finsetSum]

lemma deriv_matrix_mul (A B : Matrix (Fin h) (Fin h) (Polynomial k)) (t : k) :
    (A * B).map (fun p => p.derivative.eval t) =
      A.map (fun p => p.derivative.eval t) * (evalRingHom t).mapMatrix B +
      (evalRingHom t).mapMatrix A * B.map (fun p => p.derivative.eval t) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply,
    Polynomial.derivative_sum, Polynomial.derivative_mul, Polynomial.eval_finsetSum,
    Polynomial.eval_add, Polynomial.eval_mul, Finset.sum_add_distrib]
  rfl

-- Differentiate adj(A) A = det(A) I and apply the result to the kernel.
lemma repeated_constraint (M : Fin h → Fin h → Fin n → k)
    (u v : Fin n → k) (t : k) (y : Fin h → k)
    (hy : (mat M (u + t • v)).mulVec y = 0)
    (hd : (pencil M u v).derivative.eval t = 0) :
    ((mat M (u + t • v)).adjugate * emat M y).mulVec v = 0 := by
  let A := pencilMat M u v
  have hm : (A.adjugate * A).map (fun p => p.derivative.eval t) = 0 := by
    rw [Matrix.adjugate_mul]
    ext i j
    change A.det.derivative.eval t = 0 at hd
    by_cases hij : i = j <;> simp [hij, hd]
  rw [deriv_matrix_mul, RingHom.map_adjugate, show A = pencilMat M u v from rfl,
    eval_pencil_matrix, deriv_pencil_matrix] at hm
  have he := congrArg (fun C => Matrix.mulVec C y) hm
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero,
    Matrix.zero_mulVec, zero_add] at he
  rw [← Matrix.mulVec_mulVec, emat_mulVec]
  exact he

end FPC

namespace FPC
open Matrix
open scoped Classical
variable {k K : Type} [Field k] [Field K] [Algebra k K] {h n : ℕ}

lemma one_relation (G : Finset K) (A : Matrix (Fin h) (Fin n) (gen k G))
    (hn : A ≠ 0) (v : Fin n → K) (hv : (A.map (algebraMap (gen k G) K)).mulVec v = 0) :
    ∃ T : Finset K, T.card + 1 ≤ n ∧ ∀ l, v l ∈ gen k (G ∪ T) := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! hz
    exact hn (Matrix.ext fun i j => hz i j)
  let L := A.submatrix (fun _ : Fin 1 => i) id
  have hs : Function.Surjective L.mulVec := by
    intro t
    refine ⟨Pi.single j (t 0 / A i j), ?_⟩
    funext a
    have he : a = 0 := Subsingleton.elim _ _
    rw [he]
    change (fun l => A i l) ⬝ᵥ Pi.single j (t 0 / A i j) = t 0
    rw [dotProduct_single]
    exact mul_div_cancel₀ _ hij
  have he : (L.map (algebraMap (gen k G) K)).mulVec v = 0 :=
    funext fun _ => congrFun hv i
  simpa only [Fintype.card_fin] using compress G L hs v he

lemma extra_relation {M : Fin h → Fin h → Fin n → k} [IsAlgClosed k]
    (hm : Detects M) (w v : Fin n → K) (y : Fin h → K)
    (hy : y ≠ 0) (hadj : (mat (extend K M) w).adjugate ≠ 0)
    (he : ((mat (extend K M) w).adjugate * emat (extend K M) y).mulVec v = 0)
    (G : Finset K) (hw : ∀ l, w l ∈ gen k G) (hym : ∀ i, y i ∈ gen k G) :
    ∃ T : Finset K, T.card + 1 ≤ n ∧ ∀ l, v l ∈ gen k (G ∪ T) := by
  let w' : Fin n → gen k G := fun l => ⟨w l, hw l⟩
  let y' : Fin h → gen k G := fun i => ⟨y i, hym i⟩
  let A := mat (extend (gen k G) M) w'
  let C := emat (extend (gen k G) M) y'
  let φ := algebraMap (gen k G) K
  have hA : φ.mapMatrix A = mat (extend K M) w := by
    ext i j
    change φ (A i j) = _
    simp only [φ, A, mat, extend, Matrix.of_apply, map_sum, map_mul,
      ← IsScalarTower.algebraMap_apply k (gen k G) K]
    rfl
  have hC : C.map φ = emat (extend K M) y := by
    ext i j
    simp only [φ, Matrix.map_apply, C, emat, extend, Matrix.of_apply, map_sum, map_mul,
      ← IsScalarTower.algebraMap_apply k (gen k G) K]
    rfl
  have hAC : (A.adjugate * C).map φ =
      (mat (extend K M) w).adjugate * emat (extend K M) y := by
    rw [Matrix.map_mul, hC]
    have ha : A.adjugate.map φ = (mat (extend K M) w).adjugate :=
      (φ.map_adjugate A).trans (congrArg Matrix.adjugate hA)
    rw [ha]
  have hn : A.adjugate * C ≠ 0 := by
    intro h
    have hzero : (mat (extend K M) w).adjugate * emat (extend K M) y = 0 := by
      rw [← hAC, h]
      ext
      simp
    apply hadj
    apply Matrix.mulVec_injective
    funext z
    obtain ⟨u, rfl⟩ := regular_extend hm K y hy z
    rw [Matrix.mulVec_mulVec, hzero, Matrix.zero_mulVec, Matrix.zero_mulVec]
  apply one_relation G (A.adjugate * C) hn v
  exact hAC.symm ▸ he

end FPC

namespace FPC
open Matrix
open scoped Classical
variable {k K : Type} [Field k] [Field K] [Algebra k K] {h n : ℕ}

lemma normalized_vector (A : Matrix (Fin h) (Fin h) K) (y : Fin h → K)
    (hy : y ≠ 0) (he : A.mulVec y = 0) :
    ∃ (z : Fin h → K) (i : Fin h), z i = 1 ∧ A.mulVec z = 0 ∧
      ∀ j, y j = 0 → z j = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  refine ⟨(y i)⁻¹ • y, i, inv_mul_cancel₀ hi, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, he, smul_zero]
  · intro j hj
    simp [hj]

lemma count_line {u v : Fin n → K}
    (hind : AlgebraicIndependent k (Sum.elim u v))
    (t : K) (G T : Finset K) (hw : ∀ i, (u + t • v) i ∈ gen k G)
    (hv : ∀ i, v i ∈ gen k (G ∪ T)) :
    n + n ≤ G.card + T.card + 1 := by
  let S := insert t (G ∪ T)
  let L := gen k S
  have hsub : gen k (G ∪ T) ≤ L := gen_mono (Finset.subset_insert _ _)
  have hsub' : gen k G ≤ L := (gen_mono Finset.subset_union_left).trans hsub
  have ht : t ∈ L := in_gen (Finset.mem_insert_self _ _)
  have h : ∀ i, Sum.elim u v i ∈ L := by
    rintro (i | i)
    · have he : (u + t • v) i - t * v i = u i := add_sub_cancel_right _ _
      change u i ∈ L
      rw [← he]
      exact L.sub_mem (hsub' (hw i)) (L.mul_mem ht (hsub (hv i)))
    · exact hsub (hv i)
  have hc := card_le_of_adjoin hind (H := S) h
  rw [Fintype.card_sum, Fintype.card_fin] at hc
  exact hc.trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) 1))

lemma direction_cap (k : Type) [Field k] [Algebra k K] (v : Fin n → K)
    (G : Finset K) :
    ∃ T : Finset K, T.card ≤ n ∧ ∀ i, v i ∈ gen k (G ∪ T) := by
  refine ⟨Finset.univ.image v, ?_, fun i => in_gen
    (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))))⟩
  exact Finset.card_image_le.trans_eq (Finset.card_univ.trans (Fintype.card_fin _))

variable [IsAlgClosed k] {M : Fin h → Fin h → Fin n → k}

lemma direction_nonsingular (hm : Detects M) (v : Fin n → K)
    (hind : AlgebraicIndependent k v) : (mat (extend K M) v).det ≠ 0 := by
  intro hd
  obtain ⟨y, hy, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨z, i, hz, hz', _⟩ := normalized_vector _ y hy he
  obtain ⟨G, hg, _, _, hv⟩ := param_coordinates hm v z i hz hz'
  have h := card_le_of_adjoin hind (H := G) hv
  rw [Fintype.card_fin] at h
  omega

-- At every root of a generic pencil, every nonzero kernel vector has
-- full support. A missing coordinate would lose a second parameter.
lemma no_missing_entry (hm : Detects M) {u v : Fin n → K}
    (hind : AlgebraicIndependent k (Sum.elim u v)) (t : K)
    (y : Fin h → K) (hy : y ≠ 0) (he : (mat (extend K M) (u + t • v)).mulVec y = 0)
    (j : Fin h) : y j ≠ 0 := by
  intro hj
  obtain ⟨z, i, hz, hz', hzero⟩ := normalized_vector _ y hy he
  obtain ⟨G, _, hg, _, hw⟩ := param_coordinates hm _ z i hz hz'
  obtain ⟨T, ht, hv⟩ := direction_cap k v G
  have h := count_line hind t G T hw hv
  have h' := hg j (hzero j hj)
  omega

-- A double root gives another nontrivial relation, now on the direction.
lemma generic_simple (hm : Detects M) {u v : Fin n → K}
    (hind : AlgebraicIndependent k (Sum.elim u v))
    (t : K) (ht : (pencil (extend K M) u v).eval t = 0) :
    (pencil (extend K M) u v).derivative.eval t ≠ 0 := by
  intro hd
  rw [pencil_eval] at ht
  obtain ⟨y, hy, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht
  obtain ⟨z, i, hz, hz', _⟩ := normalized_vector _ y hy he
  have hzn : z ≠ 0 := fun h => one_ne_zero (hz.symm.trans (congrFun h i))
  have hadj := adj_nonzero _ ht i (fun q hn hq => no_missing_entry hm hind t q hn hq i)
  obtain ⟨G, hg, _, hmz, hw⟩ := param_coordinates hm _ z i hz hz'
  have hder := repeated_constraint _ _ _ _ _ hz' hd
  obtain ⟨T, hT, hv⟩ := extra_relation hm _ _ z hzn hadj hder G hw hmz
  have h := count_line hind t G T hw hv
  omega

lemma independent_open (hh : 0 < h) (hm : Detects M) [IsAlgClosed K]
    (u v : Fin n → K) (hind : AlgebraicIndependent k (Sum.elim u v)) :
    OpenPencils M := by
  have hvi : AlgebraicIndependent k v :=
    hind.comp (fun i : Fin n => Sum.inr i) (fun _ _ he => Sum.inr.inj he)
  apply goodOpen hh M K u v _ (generic_simple hm hind)
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (pencil_natDegree_le _ _ _)
  rw [pencil_coeff]
  exact direction_nonsingular hm v hvi

lemma generic_open (hh : 0 < h) (hm : Detects M) : OpenPencils M := by
  let I := Fin n ⊕ Fin n
  let A := MvPolynomial I k
  let L := FractionRing A
  let K := AlgebraicClosure L
  let φ := IsScalarTower.toAlgHom k A L
  let ψ := IsScalarTower.toAlgHom k L K
  have hf : Function.Injective φ := IsFractionRing.injective A L
  have hg : Function.Injective ψ := (algebraMap L K).injective
  let x := ψ ∘ (φ ∘ MvPolynomial.X)
  have hx : AlgebraicIndependent k x :=
    ((MvPolynomial.algebraicIndependent_X I k).map' (f := φ) hf).map' (f := ψ) hg
  apply independent_open hh hm (fun i => x (.inl i)) (fun j => x (.inr j))
  convert hx using 1
  funext s
  cases s <;> rfl

end FPC

namespace FPC
noncomputable section

open Matrix
variable {k : Type} [Field k] {h n : ℕ}

/-- Substituting polynomial coordinates gives the determinant of the substituted matrix. -/
private lemma irr_poly_subst (M : Fin h → Fin h → Fin n → k) (w : Fin n → Polynomial k) :
    MvPolynomial.eval₂Hom Polynomial.C w (poly M) =
      (Matrix.of fun i j => ∑ l, Polynomial.C (M i j l) * w l).det := by
  rw [poly, RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change MvPolynomial.eval₂Hom Polynomial.C w
    (∑ l, MvPolynomial.C (M i j l) * MvPolynomial.X l) = _
  simp

private lemma irr_eval_subst (w : Fin n → Polynomial k)
    (p : MvPolynomial (Fin n) k) (t : k) :
    Polynomial.evalRingHom t (MvPolynomial.eval₂Hom Polynomial.C w p) =
      MvPolynomial.eval ((Polynomial.evalRingHom t) ∘ w) p := by
  change Polynomial.evalRingHom t (MvPolynomial.eval₂ Polynomial.C w p) = _
  rw [MvPolynomial.eval₂_comp_left]
  have e : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id k := by
    ext a
    simp
  rw [e, MvPolynomial.eval₂_id]

private lemma irr_subst_degree (w : Fin n → Polynomial k)
    (hw : ∀ i, (w i).natDegree ≤ 1) (p : MvPolynomial (Fin n) k) :
    (MvPolynomial.eval₂Hom Polynomial.C w p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [MvPolynomial.eval₂Hom_monomial]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  unfold Finsupp.prod
  refine (Polynomial.natDegree_prod_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hs))
  apply Finset.sum_le_sum
  intro i _
  rw [Polynomial.natDegree_pow]
  simpa [mul_comm] using Nat.mul_le_mul_left (s i) (hw i)

private lemma irr_poly_degree_le (M : Fin h → Fin h → Fin n → k) :
    (poly M).totalDegree ≤ h := by
  rw [poly, Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hs : ((↑(↑(Equiv.Perm.sign σ) : ℤ) : MvPolynomial (Fin n) k)).totalDegree = 0 := by
    rw [← map_intCast (MvPolynomial.C : k →+* MvPolynomial (Fin n) k)]
    exact MvPolynomial.totalDegree_C _
  rw [hs, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin h, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.of_apply]
      apply MvPolynomial.totalDegree_finsetSum_le
      intro l _
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      simp
    _ = h := by simp

private lemma irr_right_inverse (A : Matrix (Fin h) (Fin n) k)
    (ha : Function.Surjective A.mulVec) : ∃ S : Matrix (Fin n) (Fin h) k, A * S = 1 := by
  choose s hs using fun j : Fin h => ha (Pi.single j 1)
  refine ⟨Matrix.of fun l j => s j l, ?_⟩
  ext i j
  change (A.mulVec (s j)) i = _
  rw [hs, Pi.single_apply, Matrix.one_apply]

private def irr_kernel_vector (A : Matrix (Fin h) (Fin n) (Polynomial k))
    (S : Matrix (Fin n) (Fin h) (Polynomial k)) (u : Fin n → Polynomial k) :
    Fin n → Polynomial k :=
  (A*S).det • u - S *ᵥ ((A*S).adjugate *ᵥ (A *ᵥ u))

private lemma irr_kernel_zero (A : Matrix (Fin h) (Fin n) (Polynomial k))
    (S : Matrix (Fin n) (Fin h) (Polynomial k)) (u : Fin n → Polynomial k) :
    A *ᵥ irr_kernel_vector A S u = 0 := by
  rw [irr_kernel_vector, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec _ A S, Matrix.mulVec_mulVec _ (A*S) (A*S).adjugate,
    Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]

private lemma irr_kernel_eval (A : Matrix (Fin h) (Fin n) (Polynomial k))
    (S : Matrix (Fin n) (Fin h) (Polynomial k)) (u : Fin n → Polynomial k)
    (e : Polynomial k →+* k) (hs : A.map e * S.map e = 1)
    (hu : A.map e *ᵥ (e ∘ u) = 0) :
    e ∘ irr_kernel_vector A S u = e ∘ u := by
  have hm {a b : ℕ} (T : Matrix (Fin a) (Fin b) (Polynomial k))
      (v : Fin b → Polynomial k) : e ∘ (T *ᵥ v) = T.map e *ᵥ (e ∘ v) :=
    funext (e.map_mulVec T v)
  funext i
  simp only [Function.comp_apply, irr_kernel_vector, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, map_sub, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul,
    hs, Matrix.det_one, one_mul, RingHom.map_mulVec, hm, hu, Matrix.mulVec_zero,
    Pi.zero_apply, sub_zero]

private def irr_lerp (x y : k) : Polynomial k :=
  Polynomial.C x + Polynomial.X * Polynomial.C (y - x)

@[simp] private lemma irr_lerp_zero (x y : k) :
    Polynomial.evalRingHom 0 (irr_lerp x y) = x := by simp [irr_lerp]

@[simp] private lemma irr_lerp_one (x y : k) :
    Polynomial.evalRingHom 1 (irr_lerp x y) = y := by simp [irr_lerp]

private def irr_matrix (M : Fin h → Fin h → Fin n → k) (y : Fin h → Polynomial k) :
    Matrix (Fin h) (Fin n) (Polynomial k) :=
  Matrix.of fun i l => ∑ j, Polynomial.C (M i j l) * y j

private lemma irr_matrix_eval (M : Fin h → Fin h → Fin n → k) (y : Fin h → Polynomial k)
    (t : k) :
    (irr_matrix M y).map (Polynomial.evalRingHom t) = emat M (Polynomial.evalRingHom t ∘ y) := by
  ext i l
  change Polynomial.evalRingHom t (∑ j, Polynomial.C (M i j l) * y j) = _
  rw [map_sum]
  simp [emat]

private lemma irr_kernel_singular (M : Fin h → Fin h → Fin n → k)
    (y : Fin h → Polynomial k) (hy : y ≠ 0) (w : Fin n → Polynomial k)
    (hw : irr_matrix M y *ᵥ w = 0) :
    MvPolynomial.eval₂Hom Polynomial.C w (poly M) = 0 := by
  rw [irr_poly_subst]
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨y, hy, ?_⟩
  rw [← hw]
  funext i
  simp only [Matrix.mulVec, dotProduct, irr_matrix, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _

/-- Two singular specializations lie on a polynomial curve of singular specializations.
Interpolate kernel vectors, right inverses and input points separately, then clear the
determinant of the product of the two matrices in the kernel projection. -/
private lemma irr_curve (M : Fin h → Fin h → Fin n → k)
    (hs : ∀ y : Fin h → k, y ≠ 0 → Function.Surjective (emat M y).mulVec)
    (u v : Fin n → k) (hu : (mat M u).det = 0) (hv : (mat M v).det = 0) :
    ∃ w : Fin n → Polynomial k, MvPolynomial.eval₂Hom Polynomial.C w (poly M) = 0 ∧
      (Polynomial.evalRingHom 0) ∘ w = u ∧ (Polynomial.evalRingHom 1) ∘ w = v := by
  obtain ⟨a, ha, hau⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hu
  obtain ⟨b, hb, hbv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hv
  obtain ⟨R, hR⟩ := irr_right_inverse _ (hs a ha)
  obtain ⟨T, hT⟩ := irr_right_inverse _ (hs b hb)
  let y : Fin h → Polynomial k := fun i => irr_lerp (a i) (b i)
  let z : Fin n → Polynomial k := fun i => irr_lerp (u i) (v i)
  let A := irr_matrix M y
  let S : Matrix (Fin n) (Fin h) (Polynomial k) := Matrix.of fun i j => irr_lerp (R i j) (T i j)
  have hya : Polynomial.evalRingHom 0 ∘ y = a := funext fun i => irr_lerp_zero _ _
  have hyb : Polynomial.evalRingHom 1 ∘ y = b := funext fun i => irr_lerp_one _ _
  have hzu : Polynomial.evalRingHom 0 ∘ z = u := funext fun i => irr_lerp_zero _ _
  have hzv : Polynomial.evalRingHom 1 ∘ z = v := funext fun i => irr_lerp_one _ _
  have hAR : A.map (Polynomial.evalRingHom 0) = emat M a := by
    change (irr_matrix M y).map _ = _
    rw [irr_matrix_eval, hya]
  have hAT : A.map (Polynomial.evalRingHom 1) = emat M b := by
    change (irr_matrix M y).map _ = _
    rw [irr_matrix_eval, hyb]
  have hSR : S.map (Polynomial.evalRingHom 0) = R :=
    Matrix.ext fun i j => irr_lerp_zero _ _
  have hST : S.map (Polynomial.evalRingHom 1) = T :=
    Matrix.ext fun i j => irr_lerp_one _ _
  have hy : y ≠ 0 := by
    intro he
    apply ha
    rw [← hya, he]
    funext i
    exact map_zero _
  refine ⟨irr_kernel_vector A S z, irr_kernel_singular M y hy _ (irr_kernel_zero A S z), ?_, ?_⟩
  · refine (irr_kernel_eval A S z _ ?_ ?_).trans hzu
    · rw [hAR, hSR, hR]
    · rw [hAR, hzu, emat_mulVec, hau]
  · refine (irr_kernel_eval A S z _ ?_ ?_).trans hzv
    · rw [hAT, hST, hT]
    · rw [hAT, hzv, emat_mulVec, hbv]

private lemma irr_component (M : Fin h → Fin h → Fin n → k)
    (hs : ∀ y : Fin h → k, y ≠ 0 → Function.Surjective (emat M y).mulVec)
    (p q : MvPolynomial (Fin n) k) (hpq : poly M = p*q) :
    (∀ u, (mat M u).det = 0 → MvPolynomial.eval u p = 0) ∨
    (∀ v, (mat M v).det = 0 → MvPolynomial.eval v q = 0) := by
  by_contra! hno
  obtain ⟨⟨u, hu, hp⟩, ⟨v, hv, hq⟩⟩ := hno
  obtain ⟨w, hw, h0, h1⟩ := irr_curve M hs u v hu hv
  rw [hpq, map_mul, mul_eq_zero] at hw
  rcases hw with hpw | hqw
  · apply hp
    rw [← h0, ← irr_eval_subst, hpw, map_zero]
  · apply hq
    rw [← h1, ← irr_eval_subst, hqw, map_zero]


private lemma irr_constant_unit (q : MvPolynomial (Fin n) k)
    (hq : q ≠ 0) (hd : q.totalDegree = 0) : IsUnit q := by
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd
  have hcoeff : q.coeff 0 ≠ 0 := by
    intro he
    exact hq (hC.trans (by rw [he, map_zero]))
  rw [hC]
  exact (isUnit_iff_ne_zero.mpr hcoeff).map MvPolynomial.C

end

theorem irreducibility {k : Type} [Field k] [IsAlgClosed k] {h n : ℕ} (hh : 0 < h)
    (M : Fin h → Fin h → Fin n → k)
    (hs : ∀ y : Fin h → k, y ≠ 0 → Function.Surjective (emat M y).mulVec)
    (ho : OpenPencils M) :
    Irreducible (poly M) ∧ Squarefree (poly M) ∧ (poly M).totalDegree = h := by
  classical
  obtain ⟨P, ⟨u, v, huv⟩, hopen⟩ := ho
  obtain ⟨_, hdeg, S, hS, hroot⟩ := hopen u v huv
  let w : Fin n → Polynomial k :=
    fun i => Polynomial.C (u i) + Polynomial.X * Polynomial.C (v i)
  let E : MvPolynomial (Fin n) k →+* Polynomial k := MvPolynomial.eval₂Hom Polynomial.C w
  have hw : ∀ i, (w i).natDegree ≤ 1 := by
    intro i
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have hl : E (poly M) = pencil M u v := irr_poly_subst M w
  have hdeg' : (E (poly M)).natDegree = h := by rw [hl, hdeg]
  have hd : (poly M).totalDegree = h :=
    le_antisymm (irr_poly_degree_le M) (hdeg'.ge.trans (irr_subst_degree w hw (poly M)))
  have hne : E (poly M) ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hdeg'
    exact hh.ne hdeg'
  have hpoly : poly M ≠ 0 := fun hz => hne (by rw [hz, map_zero])
  have hnu : ¬IsUnit (poly M) := by
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (hS.symm ▸ hh)
    intro hunit
    have hval := (hunit.map E).map (Polynomial.evalRingHom t)
    apply hval.ne_zero
    rw [hl]
    exact (hroot t).1.mp ht
  -- One pencil of full degree with h distinct roots suffices for the degree comparison.
  have hfactor (p q : MvPolynomial (Fin n) k) (hpq : poly M = p*q)
      (hp : ∀ x, (mat M x).det = 0 → MvPolynomial.eval x p = 0) : IsUnit q := by
    have hEp : E p ≠ 0 := by
      intro he
      exact hne (by rw [hpq, map_mul, he, zero_mul])
    have hSp : S.val ⊆ (E p).roots := by
      intro t ht
      apply (Polynomial.mem_roots hEp).mpr
      change Polynomial.evalRingHom t (MvPolynomial.eval₂Hom Polynomial.C w p) = 0
      rw [irr_eval_subst]
      apply hp
      have hwt : Polynomial.evalRingHom t ∘ w = u + t • v := by
        funext i
        simp [w, mul_comm t]
      rw [hwt, ← pencil_eval]
      exact (hroot t).1.mp ht
    have hbound := (Polynomial.card_le_degree_of_subset_roots hSp).trans
      (irr_subst_degree w hw p)
    rw [hS] at hbound
    have hprod : p*q ≠ 0 := by rw [← hpq]; exact hpoly
    obtain ⟨hp0, hq0⟩ := mul_ne_zero_iff.mp hprod
    have hsum := hd
    rw [hpq, MvPolynomial.totalDegree_mul_of_isDomain hp0 hq0] at hsum
    exact irr_constant_unit q hq0 (by omega)
  have hirr : Irreducible (poly M) := by
    refine ⟨hnu, ?_⟩
    intro p q hpq
    rcases irr_component M hs p q hpq with hp | hq
    · exact Or.inr (hfactor p q hpq hp)
    · exact Or.inl (hfactor q p (hpq.trans (mul_comm p q)) hq)
  exact ⟨hirr, hirr.squarefree, hd⟩

end FPC

theorem Conjectures.LanglandsBridges.FrobeniusCubicPencilDeterminant : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
      (h n : ℕ) (M : Fin h → Fin h → Fin n → k),
      0 < h →
      (∀ x y : Fin h → k, (x ≠ 0 → y ≠ 0 →
        ∃ l, (∑ i, ∑ j, x i * y j ^ 2 * M i j l) ≠ 0)) →
      let d := (Matrix.of (fun i j : Fin h =>
        ∑ l : Fin n, MvPolynomial.C (M i j l) *
          (MvPolynomial.X l : MvPolynomial (Fin n) k))).det
      let pencil := fun u v : Fin n → k =>
        (Matrix.of (fun i j : Fin h => ∑ l : Fin n, Polynomial.C (M i j l) *
          (Polynomial.C (u l) + Polynomial.X * Polynomial.C (v l)))).det
      let val := fun (P : MvPolynomial (Fin n ⊕ Fin n) k)
          (u v : Fin n → k) => MvPolynomial.eval (Sum.elim u v) P
      Irreducible d ∧ Squarefree d ∧ d.totalDegree = h ∧
        ∃ P : MvPolynomial (Fin n ⊕ Fin n) k,
          (∃ u v, val P u v ≠ 0) ∧
          ∀ u v, (val P u v ≠ 0 →
            v ≠ 0 ∧ (pencil u v).natDegree = h ∧
            ∃ S : Finset k, S.card = h ∧ ∀ t : k,
              (t ∈ S ↔ (pencil u v).eval t = 0) ∧
              (t ∈ S → (pencil u v).derivative.eval t ≠ 0))) := by
  classical
  intro k _ _ _ h n M hh hm d pencil val
  have hs : FPC.Regular M := FPC.regular_extend (M := M) hm k
  have ho : FPC.OpenPencils M := FPC.generic_open hh hm
  obtain ⟨hirr, hsq, hdeg⟩ := FPC.irreducibility hh M hs ho
  exact ⟨hirr, hsq, hdeg, ho⟩
