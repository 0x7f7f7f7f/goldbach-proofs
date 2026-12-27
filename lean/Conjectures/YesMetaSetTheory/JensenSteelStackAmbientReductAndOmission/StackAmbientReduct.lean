import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceSigma
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 同一个环境图在实际带主码结构上的限制

先把每个带谓词 Σ₁ 查询的量词限制到载体，用原主码解释谓词原子。
同一个有界式沿环境初等图传递，因而原图的实际限制保留查询真值。
限制图的值域逆图给出传递坍塌，逐点恢复原主码的拉回。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private def js_stack_trace_env_l {n : Nat} (X A : M.Domain)
    (v : Fin n → M.Domain) : Env M (n + 2) :=
  ⟨Fin.cases X (Fin.cases A v), fun _ => X⟩

private theoremₛ js_stack_trace_ambient_sat_l
    {X A c R : M.Domain} (code : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (trans : M.TransitiveSet X)
    {n : Nat} {p : Formula 1 n} {q : Formula 1 (n + 2)}
    (trace : Pr_trace_witness_d (kp_pair_l (ZF.modelsKP Z)) (fun i => i.succ.succ) (.bound 0) (.bound 1) p q)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) code.1.2.1) n) :
    Formula.satisfies ρ p ↔
      Formula.satisfies (js_stack_trace_env_l X A (fun i => (ρ.bound i).val)) q := by
  have context : Pr_trace_env_d (kp_pair_l (ZF.modelsKP Z)) (hs := code) (fun i => i.succ.succ) (.bound 0) (.bound 1)
      ρ (js_stack_trace_env_l X A (fun i => (ρ.bound i).val)) :=
    ⟨trans, fun _ h => h, fun i => ⟨rfl, (ρ.bound i).property⟩, fun _ _ => Iff.rfl⟩
  have read := trace (ZF.modelsKP Z) code trans ρ
  refine ⟨?_, fun h => read.1 _ context h⟩
  intro h
  obtain ⟨L, witnesses⟩ := read.2 h
  exact witnesses _ context (fun x _ => x.property)

/-- 环境逆坍塌同时搬运载体和主码时，带码结构的限制图、实际值域、
    传递坍塌以及坍塌谓词均由原图确定。 -/
theoremₛ js_stack_ambient_reduct_collapse_l
    {ω H U c d R S π B X P Q f V : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U S) (ambient : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H U π)
    (tx : M.TransitiveSet X) (large : Spred_d (kp_pair_l (ZF.modelsKP Z)) f X Q V)
    (bx : Rd_entry_d B X π) (pq : Rd_entry_d P Q π) :
    ∃ e T j Y F, M.TransitiveSet B ∧ ∃ small : Spred_d (kp_pair_l (ZF.modelsKP Z)) e B P T,
      Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) e T f V j small.1 large.1 ∧
        (∀ x y, Rd_entry_d x y j ↔ M.mem x B ∧ Rd_entry_d x y π) ∧
        (∀ y, M.mem y Y ↔ ∃ x, M.mem x B ∧ Rd_entry_d x y π) ∧
        Mc_iso_d Y B F ∧ (∀ x y, Rd_entry_d y x F ↔ Rd_entry_d x y j) ∧
        ∀ x, M.mem x P ↔ ∃ y, M.mem y Q ∧ Rd_entry_d y x F := by
  let left : Env M 1 := ⟨fun _ => B, fun _ => B⟩
  let right : Env M 1 := ⟨fun _ => X, fun _ => X⟩
  have trans := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw th tu source target ambient (Formula.isTransitive .newest)
    (Formula.isTransitive_freeClosed _ rfl) (Formula.isTransitive_delta0 _) left right (fun _ => bx)
  have tb : M.TransitiveSet B := (Formula.satisfies_isTransitive_iff ..).mp
    (trans.mpr ((Formula.satisfies_isTransitive_iff ..).mpr tx))
  have nonempty := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw th tu source target ambient
    (Formula.existsMem (Term.newest : Term 1) .truth)
    (by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed])
    (.existsMem _ .truth) left right (fun _ => bx)
  simp only [Formula.satisfies_existsMem_iff, Formula.satisfies_truth_iff, and_true] at nonempty
  obtain_dep ⟨e, T, small⟩ := spred_exists_l (kp_pair_l (ZF.modelsKP Z)) Z (nonempty.mpr large.1.2.1)
    ((ambient.subset_l Z hw th tu source target pq bx).mpr large.2.1)
  obtainₛ j, restriction := ⟪π ↾ B⟫ using (kp_pair_l (ZF.modelsKP Z))
  have old := fn0_of_function_l (ZF.modelsKP Z)
    (restriction.isSetFunctionFromTo ambient.1.1 (th B (ambient.1.1.input_mem_of_pairMember bx)))
  have into x y (xy : Rd_entry_d x y j) : M.mem y X :=
    (ambient.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw source target ((restriction.2 x y).mp xy).2 bx).mp (old.bound_l xy).1
  have elementary : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) e T f V j small.1 large.1 := by
    refine ⟨⟨fn0_function_l (ZF.modelsKP Z) (old.retarget_l into), fun x y z xz yz =>
      ambient.1.2 x y z ((restriction.2 x z).mp xz).2 ((restriction.2 y z).mp yz).2⟩, ?_⟩
    intro n p closed fragment ρ η images
    obtain ⟨q, bounded, qClosed, trace⟩ := pr_trace_sigma_l (kp_pair_l (ZF.modelsKP Z)) fragment closed
      (fun i : Fin n => i.succ.succ) (.bound 0) (.bound 1) rfl rfl
    let leftEnv := js_stack_trace_env_l B P (fun i => (ρ.bound i).val)
    let rightEnv := js_stack_trace_env_l X Q (fun i => (η.bound i).val)
    have same : ∀ i : Fin (n + 2), Rd_entry_d (leftEnv.bound i) (rightEnv.bound i) π :=
      Fin.cases bx (Fin.cases pq (fun i =>
        ((restriction.2 (ρ.bound i).val (η.bound i).val).mp (images i)).2))
    have query := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw th tu source target ambient q qClosed bounded leftEnv rightEnv same
    exact (js_stack_trace_ambient_sat_l Z small tb trace ρ).trans
      (query.trans (js_stack_trace_ambient_sat_l Z large tx trace η).symm)
  obtain_dep ⟨Y, F, range, collapse, inverse⟩ :=
    (elementary.s0_l (kp_pair_l (ZF.modelsKP Z))).range_collapse_l Z small large
  have values y : M.mem y Y ↔ ∃ x, M.mem x B ∧ Rd_entry_d x y π :=
    (range y).trans (exists_congr fun x => restriction.2 x y)
  refine ⟨e, T, j, Y, F, tb, small, elementary, restriction.2, values, collapse, inverse, fun x => ?_⟩
  constructor
  · intro xp
    obtain_dep ⟨y, _, xy⟩ := elementary.inject.1.2.2 x (small.2.1 x xp)
    have edge := ((restriction.2 x y).mp xy).2
    exact ⟨y, (ambient.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw source target edge pq).mp xp, (inverse x y).mpr xy⟩
  · rintro ⟨y, yq, yx⟩
    have edge := ((restriction.2 x y).mp ((inverse x y).mp yx)).2
    exact (ambient.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw source target edge pq).mpr yq

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
