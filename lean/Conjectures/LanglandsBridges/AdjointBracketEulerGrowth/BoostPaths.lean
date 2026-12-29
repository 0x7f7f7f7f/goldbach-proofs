import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.BoostPerron

/-! Split off a single initial letter, as in our proof of Theorem 37.4.
Only paths staying in the core are needed for the lower bound. -/
noncomputable section
open scoped Classical
open ACG EIC
namespace ABEG.Boost

variable (δ : Direction)

local instance words (n : ℕ) : Fintype (NormWord n) := by
  let _ := normWord_finite n
  exact Fintype.ofFinite _

theorem split_cons (g : List Letter → ℝ) (n : ℕ) :
    ∑ w : NormWord (n+1), g w.val = ∑ i : Letter, ∑ w : NormWord n,
      if normal Std (i::w.val) then g (i::w.val) else 0 := by
  let G := fun x : Letter × NormWord n =>
    if normal Std (x.1 :: x.2.val) then g (x.1 :: x.2.val) else 0
  rw [← Fintype.sum_prod_type G]
  unfold G
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun x hx =>
    (⟨x.1 :: x.2.val, by rw [List.length_cons,x.2.property.1],
      (Finset.mem_filter.mp hx).2⟩ : NormWord (n+1))) (fun _ _ => Finset.mem_univ _)
    ?_ ?_ (fun _ _ => rfl)
  · intro x _ y _ h
    have h' : x.1 :: x.2.val = y.1 :: y.2.val := congrArg Subtype.val h
    exact Prod.ext (List.cons.inj h').1 (Subtype.ext (List.cons.inj h').2)
  · rintro ⟨_ | ⟨i,w⟩,h⟩ _
    · simp at h
    · have hw : w.length = n := Nat.succ.inj h.1
      let v : NormWord n := ⟨w,hw,List.IsChain.tail h.2⟩
      exact ⟨(i,v),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩,rfl⟩

def after (s : ℝ) (n : ℕ) (i : Node) : ℝ :=
  ∑ w : NormWord n, if normal Std (i.val::w.val) then tilt δ s (weight w.val) else 0

theorem after_le (s : ℝ) (n : ℕ) (i : Node) : after δ s n i ≤ mass δ s n := by
  refine Finset.sum_le_sum (s := (Finset.univ : Finset (NormWord n))) fun w _ => ?_
  split
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem after_zero (s : ℝ) (i : Node) : after δ s 0 i = 1 := by
  let e : NormWord 0 := ⟨[],rfl,List.isChain_nil⟩
  rw [after, Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · simp [e, normal, weight_nil, tilt]
  · intro w _ hw
    exact (hw (Subtype.ext (List.length_eq_zero_iff.mp w.property.1))).elim

theorem after_step (s : ℝ) (n : ℕ) (i : Node) :
    (tilted δ s).mulVec (after δ s n) i ≤ after δ s (n+1) i := by
  conv_rhs =>
    rw [after, split_cons (fun w => if normal Std (i.val::w) then tilt δ s (weight w) else 0)]
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_le_sum_of_injOn (fun j : Node => j.val) Subtype.val_injective.injOn
    (Finset.subset_univ _) ?_ ?_
  · intro j _
    rw [after, Finset.mul_sum]
    refine Finset.sum_le_sum fun w _ => ?_
    simp only [normal, List.isChain_cons_cons, weight_cons, tilted, graph,
      matN, Matrix.of_apply, y, tilt]
    by_cases h : Std i.val j.val <;>
      by_cases hh : List.IsChain (fun a b => ¬ Std a b) (j.val :: w.val) <;> simp [h,hh,mul_add,Real.exp_add]
  · intro j _ _
    refine Finset.sum_nonneg fun _ _ => ?_
    split
    · split
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · exact le_rfl

theorem paths_lower (s r : ℝ) (hr : R < r) (w : Node → ℝ)
    (hw : ∀ i, 0 < w i) (he : ∀ i, r * w i ≤ (tilted δ s).mulVec w i) (n : ℕ) :
    r ^ n ≤ mass δ s n := by
  let _ : Nonempty Node := ⟨toral 0⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have h (m : ℕ) (i : Node) : r ^ m * w i ≤ after δ s m i * w a := by
    induction m generalizing i with
    | zero =>
      rw [pow_zero, after_zero, one_mul, one_mul]
      exact ha i (Finset.mem_univ _)
    | succ m ih =>
      rw [pow_succ, mul_assoc]
      refine (mul_le_mul_of_nonneg_left (he i) (pow_nonneg (rad_pos.trans hr).le m)).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (after_step δ s m i) (hw a).le)
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih j) (tilted_nn δ _ _ _)
  exact ((mul_le_mul_iff_left₀ (hw a)).mp (h n a)).trans (after_le δ _ _ _)

end ABEG.Boost
