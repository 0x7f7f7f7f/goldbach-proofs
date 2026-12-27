import Conjectures.YesMetaSetTheory.JensenSteelCoveringFirstCrossingAndPredecessor.CoveringFirstCrossing
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct

/-! # Jensen–Steel 5.8 的最早投射初段

固定首越点图所读出的原模型，并按同一谓词的 Jensen 宏指标查找初段。
初段与有限投射列均由原模型码索引。最小性和回退规则由基模型的分离
和替换给出，输出实际的截点图与原型模型码图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 表中的有限约化行携带 Jensen 宏指标以及实际谓词结构码。 -/
def Js_cover_reduct_row_d (D n b d : M.Domain) : Prop :=
  ∃ row, Rd_entry_d n row D ∧ KPair_d M row b d

/-- 有限投射列的输入证书。第零项是原层的序数高度。第 n+1 项经原第 n
    约化取得，并绑定下一行的第一主码约化。 -/
structure Js_cover_finite_projecta_d (ω A b X F : M.Domain) : Prop where
  graph : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) F ω
  ordinal : ∀ n ρ, Rd_entry_d n ρ F → M.IsOrdinal ρ
  zero : ∀ z ρ, (∀ x, ¬ M.mem x z) → Rd_entry_d z ρ F → Ra_height_d ρ X
  reducts : ∃ D, M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) D ω ∧
    (∀ z, M.mem z ω → (∀ x, ¬ M.mem x z) → ∃ d P R,
      Js_cover_reduct_row_d D z b d ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) d X P R ∧ Ra_cut_d A X P) ∧
    ∀ n j ρ, M.SuccessorOf j n → Rd_entry_d j ρ F →
      ∃ a d Y P R a' e Y' Q S p,
        Js_cover_reduct_row_d D n a d ∧ Js_cover_reduct_row_d D j a' e ∧
        Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y P R ∧ Ra_p1_d (ZF.modelsKP Z) ω d Y ρ p ∧
        Ra_r1_d (ZF.modelsKP Z) ω A a d Y ρ p a' Y' Q e S

set_predicate Js_cover_initial_row_d / js_cover_initial_row_m (L c j p F) in M :=
  ⟪∃ key value, kpair0_sat_l(key, c, j) ∧ rd_entry0_sat_l(key, value, L) ∧
    kpair0_sat_l(value, p, F)⟫

private theoremₛ Js_cover_initial_row_d.unique_l {L c j p F q G : M.Domain}
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) L) (left : Js_cover_initial_row_d L c j p F)
    (right : Js_cover_initial_row_d L c j q G) : p = q ∧ F = G := by
  obtain ⟨k, v, hk, kv, hv⟩ := left
  obtain ⟨k', v', hk', kv', hv'⟩ := right
  have keyEq := kpair_unique_l M Z.1 hk hk'
  subst k'
  have valueEq := fn.2 k v v' kv kv'
  subst v'
  exact kpair_injective_l M hv hv'

/-- `L` 的键是原模型码与初段宏指标。它的值同时保存该初段的模型码
    和该初段的有限投射列。 -/
structure Js_cover_prototype_data_d (ω B Heights L : M.Domain) : Prop where
  heights : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Heights
  levels : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) L
  source : ∀ β c, Rd_entry_d β c B → ∃ A h X R,
    M.IsOrdinal h ∧ Rd_entry_d c h Heights ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ Ja_value_d A h X
  initials : ∀ c A h X R, Rd_entry_d c h Heights → Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R →
    Ja_value_d A h X → ∀ j, M.mem j h → ∃ p Y S F,
      Js_cover_initial_row_d L c j p F ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) p Y S ∧ Ja_value_d A j Y ∧
      Js_cover_finite_projecta_d Z ω A j Y F

/-- 初段的某个有限投射严格小于反射侧的下一基数。 -/
set_predicate Js_cover_low_projectum_d / js_cover_low_projectum_m (ω L c lam j) in M :=
  ⟪∃ p F, Js_cover_initial_row_d(L, c, j, p, F) ∧
    ∃ n ∈ ω, ∃ ρ ∈ lam, rd_entry0_sat_l(n, ρ, F)⟫

variable (ext : Extensional M) in
set_predicate Js_cover_first_projectum_d / js_cover_first_projectum_m (ω L c lam h j) in M using ext :=
  ⟪((j ∈ h ∧ Js_cover_low_projectum_d(ω, L, c, lam, j)) ∨
    Formula.satisfies_extensionalEq_iff_eq(j, h)) ∧
    ∀ r ∈ j, ¬ Js_cover_low_projectum_d(ω, L, c, lam, r)⟫

include Z in
private theoremₛ js_cover_first_projectum_exists_l {ω L c lam h : M.Domain}
    (oh : M.IsOrdinal h) : ∃ j, Js_cover_first_projectum_d ω L c lam h j := by
  obtainₛ S, read := ⟪j ∈ h | Js_cover_low_projectum_d(ω, L, c, lam, j)⟫
  by_cases found : ∃ j, M.mem j S
  · obtain_dep ⟨j, hj, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) found
    obtain ⟨jh, low⟩ := (read j).mp hj
    refine ⟨j, Or.inl ⟨jh, low⟩, ?_⟩
    intro r rj bad
    exact minimal r ((read r).mpr ⟨oh.transitive j jh r rj, bad⟩) rj
  · exact ⟨h, Or.inr rfl, fun r rh low => found ⟨r, (read r).mpr ⟨rh, low⟩⟩⟩

include Z in
private theoremₛ js_cover_first_projectum_unique_l {ω L c lam h j i : M.Domain}
    (oh : M.IsOrdinal h) (left : Js_cover_first_projectum_d ω L c lam h j)
    (right : Js_cover_first_projectum_d ω L c lam h i) : j = i := by
  have ordinal {v : M.Domain} (first : Js_cover_first_projectum_d ω L c lam h v) :=
    first.1.elim (fun low => oh.mem low.1) (fun eq => eq.symm ▸ oh)
  have noEarlier {r v : M.Domain} (rFirst : Js_cover_first_projectum_d ω L c lam h r)
      (vFirst : Js_cover_first_projectum_d ω L c lam h v) (rv : M.mem r v) : False := by
    rcases rFirst.1 with ⟨_, low⟩ | endRow
    · exact vFirst.2 r rv low
    · subst r
      rcases vFirst.1 with ⟨vh, _⟩ | endRow
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) h (oh.transitive v vh h rv)
      · subst v
        exact KP.mem_irrefl_d (ZF.modelsKP Z) h rv
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ordinal left) (ordinal right) with eq | ji | ij
  · exact eq
  · exact (noEarlier left right ji).elim
  · exact (noEarlier right left ij).elim

/-- 两张选择图与首越点图共享同一基数编号。初段图的终端行保存原模型码。 -/
structure Js_cover_prototype_tables_d (ω α B A Heights L J P : M.Domain) : Prop where
  index_graph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) J
  index_domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α J
  index : ∀ β j, Rd_entry_d β j J ↔ M.mem β α ∧ ∃ c lam h,
    Rd_entry_d β c B ∧ Rd_entry_d β lam A ∧ Rd_entry_d c h Heights ∧
    Js_cover_first_projectum_d ω L c lam h j
  model_graph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P
  model_domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α P
  model : ∀ β p, Rd_entry_d β p P ↔ M.mem β α ∧ ∃ j c h,
    Rd_entry_d β j J ∧ Rd_entry_d β c B ∧ Rd_entry_d c h Heights ∧
    ((M.mem j h ∧ ∃ F, Js_cover_initial_row_d L c j p F) ∨ j = h ∧ p = c)

/-- 用同一个首越节点处的原模型码和下一基数构造 `Pβ`，并同时保留最早截点。 -/
theoremₛ Js_cover_cut_tables_d.prototype_tables_l {ω α s t C E N Q H A B Heights L : M.Domain}
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q H A B)
    (data : Js_cover_prototype_data_d Z ω B Heights L) :
    ∃ J P, Js_cover_prototype_tables_d Z ω α B A Heights L J P := by
  obtainₛ _JR, _JRrange, J, indices, indexRows := ⟪β ∈ α ↦ j |
    ∃ c lam h, rd_entry0_sat_l(β, c, B) ∧ rd_entry0_sat_l(β, lam, A) ∧
      rd_entry0_sat_l(c, h, Heights) ∧ Js_cover_first_projectum_d(ω, L, c, lam, h, j)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro β βα
    obtain_dep ⟨c, bc⟩ := (cuts.model_domain β).mp βα
    obtain_dep ⟨lam, next⟩ := (cuts.next_domain β).mp βα
    obtain_dep ⟨_, h, _, _, oh, ch, _, _⟩ := data.source β c bc
    obtain_dep ⟨j, first⟩ := js_cover_first_projectum_exists_l Z
      (ω := ω) (L := L) (c := c) (lam := lam) oh
    exact ⟨j, c, lam, h, bc, next, ch, first⟩
  case unique =>
    rintro β _ j i ⟨c, lam, h, bc, next, ch, first⟩ ⟨c', lam', h', bc', next', ch', first'⟩
    have sourceEq := cuts.model_table.2 β c c' bc bc'
    subst c'
    have cardinalEq := cuts.next_table.2 β lam lam' next next'
    subst lam'
    have heightEq := data.heights.2 c h h' ch ch'
    subst h'
    obtain_dep ⟨_, q, _, _, oq, cq, _, _⟩ := data.source β c bc
    have oh : M.IsOrdinal h := data.heights.2 c q h cq ch ▸ oq
    exact js_cover_first_projectum_unique_l Z oh first first'
  obtainₛ _PR, _PRrange, P, models, modelRows := ⟪β ∈ α ↦ p |
    ∃ j c h, rd_entry0_sat_l(β, j, J) ∧ rd_entry0_sat_l(β, c, B) ∧ rd_entry0_sat_l(c, h, Heights) ∧
      ((j ∈ h ∧ ∃ F, Js_cover_initial_row_d(L, c, j, p, F)) ∨
        j = h ∧ p = c)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro β βα
    obtain_dep ⟨j, jβ⟩ := (indices.2.1 β).mp βα
    obtain_dep ⟨_, c, lam, h, bc, next, ch, first⟩ := (indexRows β j).mp jβ
    rcases first.1 with ⟨jh, p, F, row, _, _, _, _, _⟩ | endRow
    · exact ⟨p, j, c, h, jβ, bc, ch, Or.inl ⟨jh, F, row⟩⟩
    · exact ⟨c, j, c, h, jβ, bc, ch, Or.inr ⟨endRow, rfl⟩⟩
  case unique =>
    rintro β _ p q ⟨j, c, h, bj, bc, ch, left⟩ ⟨j', c', h', bj', bc', ch', right⟩
    have indexEq := indices.1.2 β j j' bj bj'
    subst j'
    have sourceEq := cuts.model_table.2 β c c' bc bc'
    subst c'
    have heightEq := data.heights.2 c h h' ch ch'
    subst h'
    rcases left with ⟨jh, F, f⟩ | ⟨eq, pc⟩
    · rcases right with ⟨_, G, g⟩ | ⟨eq, _⟩
      · exact (f.unique_l Z data.levels g).1
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) h (eq ▸ jh)).elim
    · rcases right with ⟨jh, _⟩ | ⟨_, qc⟩
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) h (eq ▸ jh)).elim
      · exact pc.trans qc.symm
  exact ⟨J, P, indices.1, indices.2.1, indexRows, models.1, models.2.1, modelRows⟩

/-- 每条原型模型行从同一个实际树节点读取。真截点处给出原谓词的初段、
    该初段的实际有限投射列及下降见证。终端处保留原模型并排除所有更早候选。 -/
theoremₛ Js_cover_prototype_tables_d.origin_l
    {ω α s t C E N Q H A B Heights L J P β p : M.Domain}
    (tables : Js_cover_prototype_tables_d Z ω α B A Heights L J P)
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q H A B)
    (data : Js_cover_prototype_data_d Z ω B Heights L) (row : Rd_entry_d β p P) :
    ∃ i c lam A₀ h X R j,
      Rd_entry_d β i H ∧ Rd_entry_d i c Q ∧ Rd_entry_d β lam A ∧
      Rd_entry_d β j J ∧ Rd_entry_d c h Heights ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ Ja_value_d A₀ h X ∧
      Js_cover_first_projectum_d ω L c lam h j ∧
      ((M.mem j h ∧ ∃ Y S F n ρ, Js_cover_initial_row_d L c j p F ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) p Y S ∧
        Ja_value_d A₀ j Y ∧ M.MemberSubset Y X ∧ Js_cover_finite_projecta_d Z ω A₀ j Y F ∧
        M.mem n ω ∧ Rd_entry_d n ρ F ∧ M.mem ρ lam) ∨ j = h ∧ p = c) := by
  obtain_dep ⟨_, j, c, h, bj, bc, ch, read⟩ := (tables.model β p).mp row
  obtain_dep ⟨_, c', lam, h', bc', next, ch', first⟩ := (tables.index β j).mp bj
  have sourceEq := cuts.model_table.2 β c c' bc bc'
  subst c'
  have heightEq := data.heights.2 c h h' ch ch'
  subst h'
  obtain_dep ⟨A₀, h₀, X, R, oh, old, mem, layer⟩ := data.source β c bc
  have originalHeight := data.heights.2 c h h₀ ch old
  subst h₀
  obtain_dep ⟨i, bi, ic⟩ := (cuts.model β c).mp bc
  refine ⟨i, c, lam, A₀, h, X, R, j, bi, ic, next, bj, ch, mem, layer, first, ?_⟩
  rcases read with ⟨jh, F, chosen⟩ | fallback
  · obtain_dep ⟨q, Y, S, G, actual, model, initial, code⟩ := data.initials c A₀ h X R ch mem layer j jh
    obtain ⟨hp, hf⟩ := chosen.unique_l Z data.levels actual
    subst q G
    have low : Js_cover_low_projectum_d ω L c lam j :=
      first.1.elim And.right (fun eq => (KP.mem_irrefl_d (ZF.modelsKP Z) h (eq ▸ jh)).elim)
    obtain_dep ⟨q, G, earlier, n, nw, ρ, lowρ, nρ⟩ := low
    obtain ⟨hp, hf⟩ := chosen.unique_l Z data.levels earlier
    subst q G
    exact Or.inl ⟨jh, Y, S, F, n, ρ, chosen, model, initial,
      ja_value_mono_l (ZF.models_kpi_l Z) (oh.transitive j jh) initial layer, code, nw, nρ, lowρ⟩
  · exact Or.inr fallback

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
