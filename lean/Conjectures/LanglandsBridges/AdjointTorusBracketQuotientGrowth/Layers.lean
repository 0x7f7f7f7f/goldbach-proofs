import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Differential
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.NormalBasis

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

noncomputable section
open scoped Classical
open EIC ACG

namespace ATQ

variable {K : Type} [Field K]

theorem layers_zero (K : Type) [Field K] : layers K 0 = LinearMap.range (letter K) := rfl

theorem layers_succ (K : Type) [Field K] (j : ℕ) :
    layers K (j+1) = Submodule.span K {z | ∃ (v : V8 K) (b : Alg K),
      b ∈ layers K j ∧ z = comm (j+1) (letter K v) b} := rfl

theorem comm_layer (j : ℕ) (v : V8 K) {b : Alg K} (hb : b ∈ layers K j) :
    comm (j+1) (letter K v) b ∈ layers K (j+1) := by
  rw [layers_succ]
  exact Submodule.subset_span ⟨v,b,hb,rfl⟩

theorem layers_gap {j : ℕ} (hj : layers K j = ⊥) {m : ℕ} (hm : j ≤ m) :
    layers K m = ⊥ := by
  induction m, hm using Nat.le_induction with
  | base => exact hj
  | succ m _ ih =>
    rw [layers_succ, eq_bot_iff]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,b,hb,rfl⟩
    rw [ih, Submodule.mem_bot] at hb
    simp [hb]

variable [CharZero K] {f : V8 K →ₗ[K] Space K}

theorem part_le (hf : Model K f) (n : ℕ) (a : EIC.L) : part hf n a ≤ graded hf n := by
  apply Submodule.span_mono
  rintro _ ⟨w,hw,_,rfl⟩
  exact ⟨w,hw,rfl⟩

theorem letter_part (hf : Model K f) (a : Letter) :
    letter K (rootVec hf a) ∈ part hf 1 (wtL a) := by
  apply Submodule.subset_span
  exact ⟨[a],rfl, by rw [weight_cons,weight_nil,add_zero],
    by rw [valWord_cons,valWord_nil,mul_one]⟩

theorem part_mul {hf : Model K f} {i j : ℕ} {a b : EIC.L} {x y : Alg K}
    (hx : x ∈ part hf i a) (hy : y ∈ part hf j b) :
    x*y ∈ part hf (i+j) (a+b) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨w,rfl,rfl,rfl⟩ := hx
    obtain ⟨u,rfl,rfl,rfl⟩ := hy
    exact Submodule.subset_span ⟨w ++ u,List.length_append,weight_append w u,
      (valWord_append hf w u).symm⟩
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul_left _ _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | smul_right _ _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

theorem graded_mul {hf : Model K f} {i j : ℕ} {x y : Alg K}
    (hx : x ∈ graded hf i) (hy : y ∈ graded hf j) :
    x*y ∈ graded hf (i+j) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨w,rfl,rfl⟩ := hx
    obtain ⟨u,rfl,rfl⟩ := hy
    exact Submodule.subset_span ⟨w ++ u,List.length_append,(valWord_append hf w u).symm⟩
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul_left _ _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
  | smul_right _ _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

def pureLayer (hf : Model K f) (j : ℕ) : Set (Alg K) :=
  {x | x ∈ layers K j ∧ ∃ a, x ∈ part hf (j+1) a}

theorem layer_spanned (hf : Model K f) (j : ℕ) :
    layers K j ≤ Submodule.span K (pureLayer hf j) := by
  induction j with
  | zero =>
    rw [layers_zero]
    rintro _ ⟨v,rfl⟩
    rw [letter_expand hf v]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨⟨rootVec hf a,rfl⟩,wtL a,letter_part hf a⟩)
  | succ j ih =>
    rw [layers_succ]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,b,hb,rfl⟩
    have hh (a : Letter) : comm (j+1) (letter K (rootVec hf a)) b ∈
        Submodule.span K (pureLayer hf (j+1)) := by
      apply (show Submodule.span K (pureLayer hf j) ≤
        Submodule.comap (comm (j+1) (letter K (rootVec hf a)))
          (Submodule.span K (pureLayer hf (j+1))) from ?_) (ih hb)
      apply Submodule.span_le.mpr
      rintro x ⟨hx,b,hb⟩
      apply Submodule.subset_span
      refine ⟨comm_layer j _ hx,wtL a + b, ?_⟩
      rw [comm_apply]
      apply Submodule.sub_mem
      · rw [Nat.add_comm (j+1) 1]
        exact part_mul (letter_part hf a) hb
      · rw [add_comm (wtL a)]
        exact Submodule.smul_mem _ _ (part_mul hb (letter_part hf a))
    let T : Alg K →ₗ[K] Alg K :=
      LinearMap.mulRight K b - ((-1:K)^(j+1)) • LinearMap.mulLeft K b
    change T (letter K v) ∈ _
    rw [letter_expand hf v,map_sum]
    apply Submodule.sum_mem
    intro a _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hh a)

theorem layer_le (hf : Model K f) (j : ℕ) : layers K j ≤ graded hf (j+1) := by
  refine (layer_spanned hf j).trans (Submodule.span_le.mpr ?_)
  rintro x ⟨_,a,hx⟩
  exact part_le hf _ _ hx

theorem layer_finite (K : Type) [Field K] [CharZero K] (j : ℕ) :
    FiniteDimensional K (layers K j) := by
  obtain ⟨g,hg⟩ := exists_model K
  let _ := graded_finite hg (j+1)
  exact Submodule.finiteDimensional_of_le (V := Alg K) (K := K)
    (S₁ := layers K j) (S₂ := graded hg (j+1)) (layer_le hg j)

abbrev Idx (K : Type) [Field K] (j : ℕ) := Fin (Module.finrank K (layers K j))

theorem layer_basis (hf : Model K f) (j : ℕ) :
    ∃ (B : Module.Basis (Idx K j) K (layers K j)) (μ : Idx K j → EIC.L),
      ∀ i, (B i).val ∈ part hf (j+1) (μ i) := by
  let s : Set (layers K j) := {x | ∃ a, x.val ∈ part hf (j+1) a}
  have hs : ⊤ ≤ Submodule.span K s := by
    rw [← Submodule.map_le_map_iff_of_injective (layers K j).injective_subtype,
      Submodule.map_subtype_top, Submodule.map_span]
    refine (layer_spanned hf j).trans (Submodule.span_mono ?_)
    rintro x ⟨hx,h⟩
    exact ⟨⟨x,hx⟩,h,rfl⟩
  let b := Module.Basis.ofSpan (K := K) (V := layers K j) (s := s) hs
  let _ := layer_finite K j
  let _ := FiniteDimensional.fintypeBasisIndex (K := K) (V := layers K j) b
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (R := K) (M := layers K j) b).symm
  let B := b.reindex e
  have h (i : Idx K j) : B i ∈ s := Module.Basis.ofSpan_subset (K := K) (V := layers K j) (s := s) hs ⟨e.symm i,(Module.Basis.reindex_apply b e i).symm⟩
  change ∀ i : Idx K j, ∃ a, (B i).val ∈ part hf (j+1) a at h
  choose μ hμ using h
  exact ⟨B, μ, hμ⟩

theorem layer_bound (hf : Model K f) (j : ℕ) :
    Module.finrank K (layers K j) ≤ 248 ^ (j+1) := by
  let _ := graded_finite hf (j+1)
  refine (Submodule.finrank_mono (layer_le hf j)).trans ?_
  let _ := normWord_finite (j+1)
  let _ := Fintype.ofFinite (NormWord (j+1))
  rw [← normal_span, finrank_span_eq_card (normal_li hf (j+1))]
  let e : NormWord (j+1) → List.Vector Letter (j+1) := fun w => ⟨w.val,w.property.1⟩
  have he : Function.Injective e :=
    fun _ _ h => Subtype.ext (congrArg (fun w : List.Vector Letter (j+1) => w.val) h)
  simpa only [card_vector, card_letter] using Fintype.card_le_of_injective e he

end ATQ
