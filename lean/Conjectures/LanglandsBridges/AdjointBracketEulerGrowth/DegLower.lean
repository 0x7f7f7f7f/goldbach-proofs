import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegreeDefs
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegCount

/-! The verified normal words give independent ordered pairs. Modulo the
degree-two Lie layer one needs only the strictly triangular pairs. -/

noncomputable section
open scoped Classical
open ACG EIC Module
namespace ABEG.Degree

abbrev Pairs := Σ a : Letter, {b : Letter // ¬ Std a b}

theorem card_pairs : Fintype.card Pairs = 34504 := by
  rw [Fintype.card_sigma, ← ordered_size, ← List.sum_toFinset rowCount alphabetList_nodup,
    alphabetList_toFinset]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.card_subtype, ← alphabetList_toFinset, List.filter_toFinset,
    List.toFinset_card_of_nodup (alphabetList_nodup.filter _)]
  have he : (fun b => decide (¬ Std a b)) = (fun b => !Subeig.checkStd a b) := by
    funext b
    rw [Bool.eq_iff_iff]
    simp [← Subeig.checkStd_iff]
  rw [he]
  rfl

abbrev Triangle (n : ℕ) := Σ i : Fin n, ↥(Finset.Iio i)

theorem card_triangle (n : ℕ) : Fintype.card (Triangle n) = n * (n - 1) / 2 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe, Fin.card_Iio]
  exact (Fin.sum_univ_eq_sum_range (fun j => j) n).trans (Finset.sum_range_id n)

variable {K : Type} [Field K]

theorem comm_one (x y : Alg K) : comm 1 x y = x*y + y*x := by
  rw [comm_apply,pow_one,alg_neg_smul,one_smul,sub_neg_eq_add]

theorem comm_one_symm (x y : Alg K) : comm 1 x y = comm 1 y x := by
  rw [comm_one,comm_one,add_comm]

variable [CharZero K] {f : V8 K →ₗ[K] Space K}

private theorem pair_li (hf : Model K f) :
    LinearIndependent K (fun p : Pairs =>
      letter K (rootVec hf p.1) * letter K (rootVec hf p.2.val)) := by
  let u : Pairs → NormWord 2 :=
    fun p => ⟨[p.1,p.2.val],rfl,by simp [normal,p.2.property]⟩
  have hi : Function.Injective u := by
    rintro ⟨a,b,h⟩ ⟨c,d,k⟩ he
    have eq : [a,b] = [c,d] := congrArg Subtype.val he
    simp only [List.cons.injEq,and_true] at eq
    rcases eq with ⟨rfl,rfl⟩
    rfl
  have hl := (normal_li hf 2).comp u hi
  simpa only [Function.comp_def,u,valWord_cons,valWord_nil,mul_one] using hl

omit [CharZero K] in
private theorem pair_sum (v w : V8 K) :
    letter K v * letter K w + letter K w * letter K v ∈ layers K 1 := by
  rw [← comm_one]
  exact comm_layer 0 v ⟨w,rfl⟩

theorem rank_two (K : Type) [Field K] [CharZero K] : 3876 ≤ finrank K (layers K 1) := by
  obtain ⟨f,hf⟩ := exists_model K
  let b := Fintype.equivFinOfCardEq card_letter
  let v : Letter → Alg K := fun a => letter K (rootVec hf a)
  let w : Triangle 248 → Alg K := fun p => v (b.symm p.1) * v (b.symm p.2.val)
  let W := Submodule.span K (Set.range w)
  let L := layers K 1
  let _ : FiniteDimensional K W :=
    FiniteDimensional.span_of_finite K (Set.finite_range _)
  let _ : FiniteDimensional K L := layer_finite K 1
  have small : finrank K W ≤ 30628 := by
    refine le_trans (finrank_range_le_card (R := K) w) ?_
    rw [card_triangle]
  have hv {a c : Letter} (h : b c < b a) : v a * v c ∈ L ⊔ W := by
    apply (le_sup_right : W ≤ L ⊔ W)
    apply Submodule.subset_span
    refine ⟨⟨b a, b c,Finset.mem_Iio.mpr h⟩,?_⟩
    simp only [w,b.symm_apply_apply]
  have hu (a c : Letter) : v a * v c ∈ L ⊔ W := by
    have hs : v a * v c + v c * v a ∈ L ⊔ W :=
      (le_sup_left : L ≤ L ⊔ W) (pair_sum _ _)
    rcases lt_trichotomy (b c) (b a) with h|h|h
    · exact hv h
    · have e := b.injective h
      subst c
      rw [← two_smul K] at hs
      exact (Submodule.smul_mem_iff _ two_ne_zero).mp hs
    · simpa only [add_sub_cancel_right] using (L ⊔ W).sub_mem hs (hv h)
  have large : 34504 ≤ finrank K (L ⊔ W : Submodule K (Alg K)) := by
    rw [← card_pairs,← finrank_span_eq_card (pair_li hf)]
    apply Submodule.finrank_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact hu _ _
  have he := L.finrank_sup_add_finrank_inf_eq W
  change 3876 ≤ finrank K L
  omega

end ABEG.Degree
