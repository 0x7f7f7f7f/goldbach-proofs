import Conjectures.YesMetaSetTheory.JensenSteelStackLimitCarrier.StackLimitCarrier

/-! # 补全截点以下的坍塌相合

Jensen–Steel 4.12 的 mini-universe 情形。将联合栈的被动序列和严格较短候选的
共尾性用同一个有界公式拉回。原论证逐个使用较短候选的凝聚来取得在整个
坍塌截止高度以下的相合。在此把局部凝聚结论作为输入，证明如何得到整段相合。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Stacking
universe u
variable {M : Structure.{u}}

private set_predicate Js_cutpoint_table_d / js_cutpoint_table_m (D C G E δ) in M
    satisfies js_cutpoint_table_read_l :=
  ⟪(∀ p ∈ E, p ∈ G ∧ ∃ i ∈ δ, ∃ s ∈ p, ∃ q ∈ s,
      kpair0_sat_l(p, i, q) ∧ ri_valid_sat_l(q)) ∧
    (∀ p ∈ G, ∀ i ∈ δ, ∀ s ∈ p, ∀ q ∈ s,
      (kpair0_sat_l(p, i, q) ∧ ri_valid_sat_l(q)) → p ∈ E) ∧
    (∀ γ ∈ δ, ∃ r ∈ C, ∃ X ∈ D, ∃ η ∈ δ, ∃ P ∈ D, ∃ A ∈ D, ∃ t ∈ D,
      (kpair0_sat_l(t, P, A) ∧ rd_triple0_sat_l(r, X, η, t)) ∧ γ ∈ η ∧
      (∀ p ∈ P, p ∈ E) ∧
      (∀ p ∈ E, ∀ i ∈ η, ∀ s ∈ p, ∀ q ∈ s,
        (kpair0_sat_l(p, i, q) ∧ ri_valid_sat_l(q)) → p ∈ P))⟫

private theoremₛ js_cutpoint_table_delta_l {n} (D C G E δ : Term n) :
    (js_cutpoint_table_m D C G E δ).IsDelta0 := by
  refine .conj (.forallMem _ (.conj (.mem _ _) (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (ri_valid_delta_l _))))))) (.conj ?_ ?_)
  · exact .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (.conj (kpair0_delta_l ..) (ri_valid_delta_l _)) (.mem _ _)))))
  · refine .forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.existsMem _ (.existsMem _ ?_))))))
    refine .conj (.conj (kpair0_delta_l ..) (rd_triple0_delta_l ..)) ?_
    refine .conj (.mem _ _) (.conj (.forallMem _ (.mem _ _)) ?_)
    exact .forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
      (.imp (.conj (kpair0_delta_l ..) (ri_valid_delta_l _)) (.mem _ _)))))

private theoremₛ js_cutpoint_row_witness_l {p i κ F : M.Domain}
    (tag : Rd_triple_d p i κ F) :
    ∃ s, M.mem s p ∧ ∃ q, M.mem q s ∧ KPair_d M p i q ∧ Ri_valid_d q := by
  obtain_dep ⟨q, tail, head⟩ := tag
  obtain_dep ⟨s, hs, qs⟩ := (kpair_union_l M head q).mpr (Or.inr rfl)
  exact ⟨s, hs, q, qs, head, κ, F, tail⟩

private theoremₛ js_cutpoint_table_of_union_l {D C G E δ : M.Domain}
    (trD : M.TransitiveSet D) (cD : M.mem C D)
    (passive : Je_seq_passive_cut_d G δ E)
    (cofinal : ∀ γ, M.mem γ δ → ∃ r X η P A,
      M.mem r C ∧ Rd_quad_d r X η P A ∧ M.mem γ η ∧ M.mem η δ ∧
        Je_seq_passive_cut_d E η P) : Js_cutpoint_table_d D C G E δ := by
  refine ⟨?_, ?_, ?_⟩
  · intro p pe
    obtain_dep ⟨pg, i, iδ, κ, F, tag⟩ := (passive p).mp pe
    exact ⟨pg, i, iδ, js_cutpoint_row_witness_l tag⟩
  · intro p pg i iδ s hs q hq tagged
    obtain_dep ⟨head, κ, F, tail⟩ := tagged
    exact (passive p).mpr ⟨pg, i, iδ, κ, F, q, tail, head⟩
  · intro γ γδ
    obtain_dep ⟨r, X, η, P, A, hr, code, γη, ηδ, cut⟩ := cofinal γ γδ
    have coords := code.mem_l trD (trD C cD r hr)
    obtain_dep ⟨t, top, v, mid, bot⟩ := code
    have tD := (mid.mem_l M trD (bot.mem_l M trD (trD C cD r hr)).2).2
    refine ⟨r, hr, X, coords.1, η, ηδ, P, coords.2.2.1, A, coords.2.2.2,
      t, tD, ⟨top, v, mid, bot⟩, γη, ?_, ?_⟩
    · exact fun p pp => ((cut p).mp pp).1
    · intro p pe i iη s hs q hq tagged
      obtain_dep ⟨head, κ, F, tail⟩ := tagged
      exact (cut p).mpr ⟨pe, i, iη, κ, F, q, tail, head⟩

variable (Z : M.Models ZF)

/-- 原栈序列是原扩张鼠的实际被动截取。把任意坍塌后的行索引送到同一个较短
    候选，并使用该候选凝聚后在 `F` 中的被动截取，得到坍塌后整个截止高度
    以下的相合。两个序列生成同一个实际低段。 -/
theoremₛ js_stack_cutpoint_prefix_of_cofinal_collapse_l
    {ω H U c d R S j D₀ C₀ G₀ E₀ δ₀ D C G E δ F a X : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) c H R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) d U S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d H U j)
    (dd : Rd_entry_d D₀ D j) (cc : Rd_entry_d C₀ C j) (gg : Rd_entry_d G₀ G j)
    (ee : Rd_entry_d E₀ E j) (de : Rd_entry_d δ₀ δ j)
    (trD : M.TransitiveSet D) (cD : M.mem C D)
    (passive : Je_seq_passive_cut_d G δ E)
    (cofinal : ∀ γ, M.mem γ δ → ∃ r Y η P A,
      M.mem r C ∧ Rd_quad_d r Y η P A ∧ M.mem γ η ∧ M.mem η δ ∧
        Je_seq_passive_cut_d E η P)
    (condense : ∀ {r Y η P A}, M.mem r C₀ → Rd_quad_d r Y η P A → M.mem η δ₀ →
      Je_seq_passive_cut_d F η P)
    (oa : M.IsOrdinal a) (lev : Ja_value_d G₀ a X) (height : Ra_height_d δ₀ X)
    (indexedG : Je_seq_indexed_d G₀) (indexedF : Je_seq_indexed_d F) :
    Je_seq_passive_cut_d G₀ δ₀ E₀ ∧ Je_seq_passive_cut_d F δ₀ E₀ ∧
      (∀ i κ B p, M.mem i δ₀ → Rd_triple_d p i κ B → (M.mem p G₀ ↔ M.mem p F)) ∧
      Ja_value_d E₀ a X ∧ Ja_value_d F a X ∧
      ∃ T, Ra_cut_d G₀ X T ∧ Ra_cut_d E₀ X T ∧ Ra_cut_d F X T := by
  let env (D C G E δ : M.Domain) : Env M 5 :=
    ⟨Fin.cases δ (Fin.cases E (Fin.cases G (Fin.cases C (fun _ => D)))), fun _ => δ⟩
  let φ : Formula 1 5 := js_cutpoint_table_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have read (D C G E δ : M.Domain) :
      Formula.satisfies (env D C G E δ) φ ↔ Js_cutpoint_table_d D C G E δ := by
    unfold φ
    rw [js_cutpoint_table_read_l Z.1] <;> rfl
  have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw th tu src dst map φ
    (show φ.FreeClosed from js_cutpoint_table_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl)
    (show φ.IsDelta0 from js_cutpoint_table_delta_l ..) (env D₀ C₀ G₀ E₀ δ₀) (env D C G E δ)
    (Fin.cases de (Fin.cases ee (Fin.cases gg (Fin.cases cc (fun _ => dd)))))
  have table := (read D₀ C₀ G₀ E₀ δ₀).mp (transfer.mpr ((read D C G E δ).mpr
    (js_cutpoint_table_of_union_l trD cD passive cofinal)))
  have cutG : Je_seq_passive_cut_d G₀ δ₀ E₀ := by
    intro p
    constructor
    · intro pe
      obtain_dep ⟨pg, i, iδ, s, hs, q, hq, head, κ, B, tail⟩ := table.1 p pe
      exact ⟨pg, i, iδ, κ, B, q, tail, head⟩
    · rintro ⟨pg, i, iδ, κ, B, tag⟩
      obtain_dep ⟨s, hs, q, hq, head, tail⟩ := js_cutpoint_row_witness_l tag
      exact table.2.1 p pg i iδ s hs q hq ⟨head, tail⟩
  have cutF : Je_seq_passive_cut_d F δ₀ E₀ := by
    intro p
    constructor
    · intro pe
      obtain_dep ⟨_, i, iδ, s, hs, q, hq, head, κ, B, tail⟩ := table.1 p pe
      obtain_dep ⟨r, rC, Y, _, η, ηδ, P, _, A, _, t, _, pair, iη, _, keep⟩ := table.2.2 i iδ
      have cp := condense rC (show Rd_quad_d r Y η P A from ⟨t, pair.1, pair.2⟩) ηδ
      have pp := keep p pe i iη s hs q hq ⟨head, κ, B, tail⟩
      exact ⟨((cp p).mp pp).1, i, iδ, κ, B, q, tail, head⟩
    · rintro ⟨pf, i, iδ, κ, B, tag⟩
      obtain_dep ⟨r, rC, Y, _, η, ηδ, P, _, A, _, t, _, pair, iη, inside, _⟩ := table.2.2 i iδ
      have cp := condense rC (show Rd_quad_d r Y η P A from ⟨t, pair.1, pair.2⟩) ηδ
      exact inside p ((cp p).mpr ⟨pf, i, iη, κ, B, tag⟩)
  have agree (i κ B p : M.Domain) (iδ : M.mem i δ₀) (tag : Rd_triple_d p i κ B) :
      M.mem p G₀ ↔ M.mem p F :=
    ⟨fun pg => ((cutF p).mp ((cutG p).mpr ⟨pg, i, iδ, κ, B, tag⟩)).1,
      fun pf => ((cutG p).mp ((cutF p).mpr ⟨pf, i, iδ, κ, B, tag⟩)).1⟩
  obtain_dep ⟨P, T, pG, _, trace, traceG, traceF, jp, jf⟩ :=
    stacking_shared_passive_prefix_l Z oa lev height (fun _ hi => hi) indexedG indexedF agree
  have eq := Z.1.eq_of_same_members P E₀ (fun p => (pG p).trans (cutG p).symm)
  exact ⟨cutG, cutF, agree, eq ▸ jp, jf, T, traceG, eq ▸ trace, traceF⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
