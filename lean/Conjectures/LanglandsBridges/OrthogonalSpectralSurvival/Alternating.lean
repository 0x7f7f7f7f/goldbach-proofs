import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Block
import Conjectures.LanglandsBridges.OrthogonalSpectralSurvival.Branching

/- 显式矩阵单位与交替乘积。特征空间和共轭平均给出全矩阵张成。用对角块将非零性传到过滤对象。 -/

section
noncomputable section
namespace OS

variable {E : Type} [Field E] {L e : ℕ}

def altWord (x y : Fin e → Mat E L) : Mat E L :=
  ∑ σ : Equiv.Perm (Fin e), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) •
    (List.ofFn (fun i : Fin e => y i * x (σ i))).prod

theorem altWord_mul (x y : Fin e → Mat E L) (z : Mat E L) :
    altWord x y * z =
      ∑ σ : Equiv.Perm (Fin e), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) •
        ((List.ofFn (fun i : Fin e => y i * x (σ i))).prod * z) := by
  simp only [altWord, Finset.sum_mul, smul_mul_assoc]

theorem single_path (u : Fin e → Fin L × Fin L) (s t : Fin L) :
    ∃ (y : Fin e → Mat E L) (z : Mat E L), ∀ v : Fin e → Fin L × Fin L,
      (List.ofFn (fun i : Fin e => y i * Matrix.single (v i).1 (v i).2 1)).prod * z =
        if ∀ i, v i = u i then Matrix.single s t 1 else 0 := by
  induction e generalizing s with
  | zero =>
    refine ⟨fun i => i.elim0, Matrix.single s t 1, ?_⟩
    intro v
    simp
  | succ e ih =>
    obtain ⟨y, z, hy⟩ := ih (fun i => u i.succ) (u 0).2
    refine ⟨Fin.cons (Matrix.single s (u 0).1 1) y, z, ?_⟩
    intro v
    rw [List.ofFn_succ, List.prod_cons, mul_assoc]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hy (fun i => v i.succ)]
    simp only [Fin.forall_fin_succ]
    by_cases ht : ∀ i : Fin e, v i.succ = u i.succ
    · rw [ite_eq_left ht, Matrix.single_mul_mul_single, one_mul, mul_one]
      by_cases h : v 0 = u 0
      · simp [h, ht]
      · have hne : ¬ ((v 0).1 = (u 0).1 ∧ (v 0).2 = (u 0).2) :=
          fun h' => h (Prod.ext h'.1 h'.2)
        simp [hne, h]
    · simp [ht]

theorem altWord_single (hle : e ≤ L * L) (s t : Fin L) :
    ∃ (x y : Fin e → Mat E L) (z : Mat E L),
      altWord x y * z = Matrix.single s t 1 := by
  obtain ⟨u⟩ : Nonempty (Fin e ↪ Fin L × Fin L) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hle)
  obtain ⟨y, z, hy⟩ := single_path (E := E) u s t
  refine ⟨fun i => Matrix.single (u i).1 (u i).2 1, y, z, ?_⟩
  rw [altWord_mul, Finset.sum_eq_single (1 : Equiv.Perm (Fin e))]
  · simpa using hy u
  · intro σ _ hσ
    rw [hy (fun i => u (σ i)), ite_eq_right, smul_zero]
    intro h
    exact hσ (Equiv.ext fun i => u.injective (h i))
  · simp

end OS
end
end

section
noncomputable section
namespace OS

variable {E : Type} [Field E] {n L e : ℕ}

def altFirst (y : Fin e → Mat E L) : (Fin e → Mat E L) →ₘₗ[E] Mat E L :=
  ∑ σ : Equiv.Perm (Fin e), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) •
    (((MultilinearMap.mkPiAlgebraFin E e (Mat E L)).compLinearMap
      (fun i => LinearMap.mulLeft E (y i))).domDomCongr σ)

theorem altFirst_apply (x y : Fin e → Mat E L) : altFirst y x = altWord x y := by
  simp only [altFirst, sum_apply, smul_apply, MultilinearMap.domDomCongr_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply,
    LinearMap.mulLeft_apply, altWord]

def altSecond (x : Fin e → Mat E L) : (Fin e → Mat E L) →ₘₗ[E] Mat E L :=
  ∑ σ : Equiv.Perm (Fin e), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) •
    ((MultilinearMap.mkPiAlgebraFin E e (Mat E L)).compLinearMap
      (fun i => LinearMap.mulRight E (x (σ i))))

theorem altSecond_apply (x y : Fin e → Mat E L) : altSecond x y = altWord x y := by
  simp only [altSecond, sum_apply, smul_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, LinearMap.mulRight_apply, altWord]

theorem detect_span (Z : S n →* Mat E L) (hspan : Submodule.span E (Set.range ⇑Z) = ⊤)
    (T : (Fin e → Mat E L) →ₘₗ[E] Mat E L) (x : Fin e → Mat E L) (hx : T x ≠ 0) :
    ∃ u : Fin e → S n, T (fun i => Z (u i)) ≠ 0 := by
  by_contra! h
  have hz : T = 0 := by
    apply MultilinearMap.ext_of_span_eq_top (γ := fun _ => S n)
      (g := fun ⦃_⦄ => ⇑Z) (fun _ => hspan)
    exact h
  exact hx (by rw [hz]; rfl)

theorem detect_span_mul (Z : S n →* Mat E L) (hspan : Submodule.span E (Set.range ⇑Z) = ⊤)
    (T : (Fin e → Mat E L) →ₘₗ[E] Mat E L) (x : Fin e → Mat E L)
    (z X : Mat E L) (hx : T x * z * X ≠ 0) :
    ∃ u : Fin e → S n, T (fun i => Z (u i)) * z * X ≠ 0 := by
  let R := (LinearMap.mulRight E X).comp (LinearMap.mulRight E z)
  exact detect_span Z hspan (R.compMultilinearMap T) x hx

theorem alt_step (Z : S n →* Mat E L) (hle : e ≤ L * L)
    (hspan : Submodule.span E (Set.range ⇑Z) = ⊤)
    (X : Mat E L) (hX : X ≠ 0) :
    ∃ (u v : Fin e → S n) (w : S n),
      altWord (fun i => Z (u i)) (fun i => Z (v i)) * Z w * X ≠ 0 := by
  obtain ⟨t, j, ht⟩ : ∃ t j, X t j ≠ 0 := by
    by_contra! h
    exact hX (Matrix.ext fun t j => h t j)
  obtain ⟨x, y, z, hx⟩ := altWord_single (E := E) hle t t
  have hh : altFirst y x * z * X ≠ 0 := by
    rw [altFirst_apply, hx]
    intro h
    have h' := congrArg (fun M : Mat E L => M t j) h
    exact ht (by simpa using h')
  obtain ⟨u, hu⟩ := detect_span_mul Z hspan (altFirst y) x z X hh
  rw [altFirst_apply, ← altSecond_apply] at hu
  obtain ⟨v, hv⟩ := detect_span_mul Z hspan _ y z X hu
  rw [altSecond_apply] at hv
  refine ⟨u, v, ?_⟩
  by_contra! h
  let A := altWord (fun i => Z (u i)) (fun i => Z (v i))
  let R := (LinearMap.mulRight E X).comp (LinearMap.mulLeft E A)
  have hR : R = 0 := LinearMap.ext_on_range hspan h
  exact hv (DFunLike.congr_fun hR z)

end OS
end
end

section
noncomputable section
namespace OS

theorem alt_nonzero {E : Type} [Field E] [CharZero E] [IsAlgClosed E] {n L e : ℕ}
    (Z : S n →* Mat E L) (hi : Irr Z) (_he : 0 < e) (hle : e ≤ L * L)
    (hspan : Submodule.span E (Set.range ⇑Z) = ⊤) (p : ℕ) :
    ∃ (x y : Fin p → Fin e → S n) (z : Fin p → S n),
      (List.ofFn (fun k : Fin p => ∑ σ : Equiv.Perm (Fin e),
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) •
          ((List.ofFn (fun i : Fin e => Z (y k i) * Z (x k (σ i)))).prod * Z (z k)))).prod ≠ 0 := by
  have : NeZero L := ⟨hi.1.ne'⟩
  induction p with
  | zero =>
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | succ p ih =>
    obtain ⟨x, y, z, h⟩ := ih
    obtain ⟨u, v, w, hw⟩ := alt_step Z hle hspan _ h
    refine ⟨Fin.cons u x, Fin.cons v y, Fin.cons w z, ?_⟩
    rw [altWord_mul] at hw
    rw [List.ofFn_succ, List.prod_cons]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact hw

end OS
end
end

section
noncomputable section
namespace OS

variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E] {n L : ℕ}

-- In an irreducible summand a commuting endomorphism has a nonzero stable eigenspace.
omit [CharZero E] in
theorem schur_scalar (Z : S n →* Mat E L) (hi : Irr Z)
    (A : Mat E L) (ha : ∀ g, A * Z g = Z g * A) : ∃ c : E, A = c • (1 : Mat E L) := by
  have : Nonempty (Fin L) := ⟨⟨0,hi.1⟩⟩
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  have h := hi.2 (Module.End.eigenspace (Matrix.toLin' A) c) (by
    intro g v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change A.mulVec v = c • v at hv
    change A.mulVec ((Z g).mulVec v) = c • (Z g).mulVec v
    rw [Matrix.mulVec_mulVec, ha, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul])
  have ht := h.resolve_left (Module.End.hasEigenvalue_iff.mp hc)
  refine ⟨c,Matrix.ext_iff_mulVec.mpr fun v => ?_⟩
  have hv : v ∈ Module.End.eigenspace (Matrix.toLin' A) c := by rw [ht]; exact Submodule.mem_top
  rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  exact Module.End.mem_eigenspace_iff.mp hv

def conjugateSum (Z : S n →* Mat E L) (A : Mat E L) : Mat E L :=
  ∑ g, Z g * A * Z (g⁻¹)

theorem conjugateSum_eq (Z : S n →* Mat E L) (hi : Irr Z) (A : Mat E L) :
    conjugateSum Z A =
      (((Fintype.card (S n) : E) / (L : E)) * A.trace) • (1 : Mat E L) := by
  have hc (h : S n) : conjugateSum Z A * Z h = Z h * conjugateSum Z A := by
    rw [conjugateSum, Matrix.sum_mul, Matrix.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ ?_
    intro g
    change Z h * (Z g * A * Z (g⁻¹)) = Z (h*g) * A * Z ((h*g)⁻¹) * Z h
    have hh : Z (h⁻¹) * Z h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    simp only [mul_inv_rev, map_mul, Matrix.mul_assoc, hh, Matrix.mul_one]
  obtain ⟨c,hc⟩ := schur_scalar Z hi _ hc
  have ht := congrArg Matrix.trace hc
  have he (g : S n) : (Z g * A * Z (g⁻¹)).trace = A.trace := by
    rw [Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  rw [conjugateSum, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin] at ht
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul] at ht
  rw [hc, div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr hi.1.ne') |>.mpr ht.symm]

theorem matrix_coeff_sum (Z : S n →* Mat E L) (hi : Irr Z) (i j : Fin L) :
    (∑ g, Z (g⁻¹) j i • Z g) =
      ((Fintype.card (S n) : E) / (L : E)) • Matrix.single i j 1 := by
  ext k l
  have h := congrArg (fun A : Mat E L => A k i)
    (conjugateSum_eq Z hi (Matrix.single l j 1))
  have hs (g : S n) :
      (Z g * Matrix.single l j (1 : E) * Z (g⁻¹) : Mat E L) k i = Z (g⁻¹) j i * Z g k l := by
    rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single l]
    · rw [Matrix.single_mul_apply_same, one_mul, mul_comm]
    · intro a _ ha
      rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ ha, mul_zero]
    · simp
  dsimp only [conjugateSum] at h
  rw [Matrix.sum_apply, Matrix.smul_apply] at h
  simp only [hs] at h
  rw [Matrix.sum_apply, Matrix.smul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, h]
  by_cases hlj : l = j
  · subst l
    rw [Matrix.trace_single_eq_same]
    simp [Matrix.one_apply, Matrix.single, eq_comm]
  · rw [Matrix.trace_single_eq_of_ne l j 1 hlj]
    simp [Matrix.single, Ne.symm hlj]

theorem full_span (Z : S n →* Mat E L) (hi : Irr Z) :
    Submodule.span E (Set.range ⇑Z) = ⊤ := by
  let U := Submodule.span E (Set.range ⇑Z)
  let c := (Fintype.card (S n) : E) / (L : E)
  have hc : c ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    (Nat.cast_ne_zero.mpr hi.1.ne')
  have std (i j : Fin L) (x : E) : Matrix.single i j x ∈ U := by
    have h : c • Matrix.single i j (1 : E) ∈ U := by
      unfold c
      rw [← matrix_coeff_sum Z hi]
      exact Submodule.sum_mem U fun g _ => U.smul_mem _ (Submodule.subset_span ⟨g,rfl⟩)
    have h' := U.smul_mem x (U.smul_mem c⁻¹ h)
    rw [inv_smul_smul₀ hc, Matrix.smul_single, smul_eq_mul, mul_one] at h'
    exact h'
  apply top_unique
  intro A _
  rw [Matrix.matrix_eq_sum_single A]
  exact Submodule.sum_mem U fun i _ => Submodule.sum_mem U fun j _ => std i j _
end OS
end
end

section
noncomputable section
namespace OS
namespace Filtered
open Matrix

variable {E : Type} [Field E] {n L : ℕ}
abbrev IX {n : ℕ} (D : Fin (n+1) → ℕ) := Sigma fun a => Fin (D a)
abbrev Big (E : Type) {n : ℕ} (D : Fin (n+1) → ℕ) := Matrix (IX D) (IX D) E
variable {D : Fin (n+1) → ℕ}

def cut (A : Big E D) : Mat E (D 0) := Matrix.of fun i k => A ⟨0,i⟩ ⟨0,k⟩
def Upper (o : Equiv.Perm (Fin (n+1))) (A : Big E D) : Prop :=
  A.BlockTriangular fun i => o i.1

variable {o : Equiv.Perm (Fin (n+1))} {F : Matrix (Fin (D 0)) (Fin L) E}
variable {A B : Big E D} {U V : Mat E L}
theorem cut_mul (hA : Upper o A) (hB : Upper o B) :
    cut (A * B) = cut A * cut B := by
  ext i j
  change (A * B) ⟨0,i⟩ ⟨0,j⟩ = (cut A * cut B) i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rfl
  intro a _ ha
  apply Finset.sum_eq_zero
  intro k _
  have hne : o a ≠ o 0 := o.injective.ne ha
  rcases lt_or_gt_of_ne hne with h | h
  · rw [show A ⟨0,i⟩ ⟨a,k⟩ = 0 from hA h, zero_mul]
  · rw [show B ⟨a,k⟩ ⟨0,j⟩ = 0 from hB h, mul_zero]

structure Rel (o : Equiv.Perm (Fin (n+1))) (F : Matrix (Fin (D 0)) (Fin L) E)
    (A : Big E D) (U : Mat E L) : Prop where
  upper : Upper o A
  intertwine : cut A * F = F * U

theorem Rel.mul (ha : Rel o F A U) (hb : Rel o F B V) :
    Rel o F (A * B) (U * V) := by
  refine ⟨Matrix.BlockTriangular.mul ha.upper hb.upper,?_⟩
  rw [cut_mul ha.upper hb.upper, Matrix.mul_assoc, hb.intertwine, ← Matrix.mul_assoc,
    ha.intertwine, Matrix.mul_assoc]

theorem Rel.one : Rel o F 1 1 := by
  refine ⟨Matrix.blockTriangular_one,?_⟩
  have h : cut (1 : Big E D) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j; simp [cut]
    · simp [cut, Matrix.one_apply, hij]
  rw [h,Matrix.one_mul, Matrix.mul_one]

theorem Rel.smul (h : Rel o F A U) (t : E) : Rel o F (t • A) (t • U) := by
  have he : cut (t • A) = t • cut A := rfl
  refine ⟨?_,?_⟩
  · intro i j hij
    rw [Matrix.smul_apply, show A i j = 0 from h.upper hij, smul_zero]
  · rw [he, Matrix.smul_mul, h.intertwine, Matrix.mul_smul]

theorem Rel.sum {ι : Type} [Fintype ι] {A : ι → Big E D} {U : ι → Mat E L}
    (h : ∀ i, Rel o F (A i) (U i)) : Rel o F (∑ i, A i) (∑ i, U i) := by
  refine ⟨?_,?_⟩
  · intro x y hxy
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun i _ => (h i).upper hxy
  · have he : cut (∑ i, A i) = ∑ i, cut (A i) := by
      ext i j; simp only [cut, of_apply, Matrix.sum_apply]
    rw [he, Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (h i).intertwine

theorem Rel.prod {p : ℕ} {A : Fin p → Big E D} {U : Fin p → Mat E L}
    (h : ∀ i, Rel o F (A i) (U i)) :
    Rel o F (List.ofFn A).prod (List.ofFn U).prod := by
  induction p with
  | zero => simpa only [List.ofFn_zero, List.prod_nil] using (Rel.one (o := o) (F := F))
  | succ p ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    exact (h 0).mul (ih fun i => h i.succ)

end Filtered
end OS
end
end

section
noncomputable section
namespace OS

theorem mult_witness {E : Type} [Field E] {n L d : ℕ}
    (Z : S n →* Mat E L) (B : S n → Mat E d) (h : 0 < Mult Z B) :
    ∃ F : Matrix (Fin d) (Fin L) E, F ≠ 0 ∧ ∀ g, B g * F = F * Z g := by
  by_contra! he
  have hs : Submodule.span E
      {F : Matrix (Fin d) (Fin L) E | ∀ g, B g * F = F * Z g} = ⊥ := by
    refine bot_unique (Submodule.span_le.mpr ?_)
    intro F hf
    rw [SetLike.mem_coe, Submodule.mem_bot]
    by_contra hn
    obtain ⟨g,hg⟩ := he F hn
    exact hg (hf g)
  unfold Mult at h
  rw [hs] at h
  simp at h

namespace Filtered
variable {E Γ : Type} [Field E] [Group Γ] {n L e : ℕ} {D : Fin (n+1) → ℕ}

def word {X : Type} [Fintype X] [DecidableEq X] {H : Type}
    (R : H → Matrix X X E) (x y : Fin e → H) (z : H) : Matrix X X E :=
  ∑ σ : Equiv.Perm (Fin e), (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : E) •
    ((List.ofFn (fun i : Fin e => R (y i) * R (x (σ i)))).prod * R z)

omit [Group Γ] in
theorem relation_word (q : Γ → S n) (s : S n → Γ) (hs : ∀ g, q (s g) = g)
    (J : Γ → Big E D) (Z : S n →* Mat E L)
    (o : Equiv.Perm (Fin (n+1))) (F : Matrix (Fin (D 0)) (Fin L) E)
    (h : ∀ g, Rel o F (J g) (Z (q g))) (x y : Fin e → S n) (z : S n) :
    Rel o F (word J (s ∘ x) (s ∘ y) (s z)) (word Z x y z) := by
  have hr (g : S n) : Rel o F (J (s g)) (Z g) := by simpa only [hs] using h (s g)
  exact Rel.sum fun σ => Rel.smul
    ((Rel.prod fun i => (hr (y i)).mul (hr (x (σ i)))).mul (hr z)) _

theorem abutment [CharZero E] [IsAlgClosed E]
    (q : Γ →* S n) (hq : Function.Surjective q)
    (J : Γ →* Big E D) (o : Equiv.Perm (Fin (n+1))) (A : S n →* Mat E (D 0))
    (hupper : ∀ g, Upper o (J g)) (hdiag : ∀ g, cut (J g) = A (q g))
    (Z : S n →* Mat E L) (hi : Irr Z) (hm : 0 < Mult Z A)
    (he : 0 < e) (hle : e ≤ L * L) (p : ℕ) :
    ∃ (x y : Fin p → Fin e → Γ) (z : Fin p → Γ),
      (List.ofFn (fun k => word J (x k) (y k) (z k))).prod ≠ 0 := by
  classical
  obtain ⟨F,hf,hF⟩ := mult_witness Z A hm
  have hrel (g : Γ) : Rel o F (J g) (Z (q g)) := by
    exact ⟨hupper g, by rw [hdiag, hF]⟩
  obtain ⟨s,hs⟩ := hq.hasRightInverse
  obtain ⟨x,y,z,hz⟩ := alt_nonzero Z hi he hle (full_span Z hi) p
  let V := (List.ofFn (fun k => word Z (x k) (y k) (z k))).prod
  obtain ⟨g,hg⟩ := detect_translate Z hi F hf V hz
  refine ⟨fun k => s ∘ x k, fun k => s ∘ y k, fun k => s (z k), fun hzero => ?_⟩
  have hh := (Rel.prod fun k => relation_word q s hs J Z o F hrel (x k) (y k) (z k)).intertwine
  have hfv : F * V = 0 := by
    rw [hzero] at hh
    have hcut : cut (0 : Big E D) = 0 := rfl
    rw [hcut, Matrix.zero_mul] at hh
    exact hh.symm
  apply hg
  rw [← hF, Matrix.mul_assoc, hfv, Matrix.mul_zero]
end Filtered
end OS
end
end
