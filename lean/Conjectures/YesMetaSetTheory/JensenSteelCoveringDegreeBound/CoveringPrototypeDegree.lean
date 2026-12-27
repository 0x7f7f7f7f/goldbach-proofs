import Conjectures.YesMetaSetTheory.JensenSteelCoveringPrototypeAndDegree.CoveringPrototypeProjectum

/-! # 原型初段的极限投射和迭代度数

实际有限约化的下一投射包含于当前载体的序数截面。由内部自然数归纳
取得有限投射列的反单调性，然后在原列的实际值域取极限投射。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_reduct_row_unique_l {D n b d a e : M.Domain}
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) D) (left : Js_cover_reduct_row_d D n b d)
    (right : Js_cover_reduct_row_d D n a e) : b = a ∧ d = e := by
  obtain ⟨r, nr, hr⟩ := left
  obtain ⟨t, nt, ht⟩ := right
  have eq := fn.2 n r t nr nt
  subst t
  exact kpair_injective_l M hr ht

private theoremₛ js_cover_projectum_subset_height_l {ω A b X d P R v σ : M.Domain}
    (hw : M.IsOmega ω) (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) d X P R) (layer : Ja_value_d A b X)
    (height : Ra_height_d v X) (small : Ra_pr1_d (ZF.modelsKP Z) ω d X σ) :
    M.MemberSubset σ v := by
  obtain_dep ⟨τ, other, inside⟩ := ra_pr1_exists_l Z hw pred (ja_value_trans_l (ZF.models_kpi_l Z) layer)
  have eq := small.unique_l (ZF.modelsKP Z) other
  intro x hx
  exact (height x).mpr ⟨inside x (eq ▸ hx), small.1.mem hx⟩

/-- 读取相邻两行的实际前一约化，同时保留该载体的高度、第一投射和谓词来源。 -/
theoremₛ Js_cover_finite_projecta_d.successor_reduct_l {ω A b X F n j ρ σ : M.Domain}
    (data : Js_cover_finite_projecta_d Z ω A b X F) (hw : M.IsOmega ω)
    (level : Ja_value_d A b X) (succ : M.SuccessorOf j n)
    (earlier : Rd_entry_d n ρ F) (later : Rd_entry_d j σ F) :
    ∃ a d Y P R p, Ja_value_d A a Y ∧ Ra_height_d ρ Y ∧ Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y P R ∧
      Ra_p1_d (ZF.modelsKP Z) ω d Y σ p ∧ ((a = b ∧ Ra_cut_d A Y P) ∨
        ∃ m a₀ d₀ Y₀ p₀, M.SuccessorOf n m ∧ Ra_r1_d (ZF.modelsKP Z) ω A a₀ d₀ Y₀ ρ p₀ a Y P d R) := by
  have nw := (data.graph.2.2 n).mpr ⟨ρ, earlier⟩
  obtain_dep ⟨D, trace, base, steps⟩ := data.reducts
  obtain_dep ⟨a, d, Y, P, R, _, _, _, _, _, p, row, _, pred, param, _⟩ := steps n j σ succ later
  by_cases inhabited : ∃ x, M.mem x n
  · obtain_dep ⟨m, _, predSucc⟩ := hw.exists_predecessor_of_mem_of_nonempty Z nw inhabited
    obtain_dep ⟨a₀, d₀, Y₀, _, _, a', e, Y', Q, S, p₀, _, priorRow, _, _, prior⟩ :=
      steps m n ρ predSucc earlier
    obtain ⟨sameIndex, sameCode⟩ := js_cover_reduct_row_unique_l Z trace.2.1 priorRow row
    subst a d
    obtain ⟨sameCarrier, sameRelation⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) prior.model.1 pred.1
    subst Y R
    have samePredicate : P = Q := Z.1.eq_of_same_members P Q (fun x =>
      (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred x x).1.symm.trans (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) prior.model x x).1)
    subst P
    exact ⟨a', e, Y', Q, S, p, prior.level, prior.height, pred, param,
      .inr ⟨m, a₀, d₀, Y₀, p₀, predSucc, prior⟩⟩
  · have empty : ∀ x, ¬ M.mem x n := fun x hn => inhabited ⟨x, hn⟩
    obtain_dep ⟨e, Q, S, baseRow, basePred, baseCut⟩ := base n nw empty
    obtain ⟨sameIndex, sameCode⟩ := js_cover_reduct_row_unique_l Z trace.2.1 baseRow row
    subst a d
    obtain ⟨sameCarrier, sameRelation⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) basePred.1 pred.1
    subst Y R
    have samePredicate : P = Q := Z.1.eq_of_same_members P Q (fun x =>
      (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred x x).1.symm.trans (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) basePred x x).1)
    subst P
    exact ⟨b, e, X, Q, S, p, level, data.zero n ρ empty earlier, pred, param, .inl ⟨rfl, baseCut⟩⟩

/-- 下一项取自同一有限约化列的实际前一载体。 -/
theoremₛ Js_cover_finite_projecta_d.successor_subset_l {ω A b X F n j ρ σ : M.Domain}
    (data : Js_cover_finite_projecta_d Z ω A b X F) (hw : M.IsOmega ω)
    (level : Ja_value_d A b X) (succ : M.SuccessorOf j n)
    (earlier : Rd_entry_d n ρ F) (later : Rd_entry_d j σ F) : M.MemberSubset σ ρ := by
  obtain_dep ⟨_, _, _, _, _, _, lev, height, pred, param, _⟩ :=
    data.successor_reduct_l Z hw level succ earlier later
  exact js_cover_projectum_subset_height_l Z hw pred lev height param.1

private set_predicate Js_cover_projecta_ordered_d / js_cover_projecta_ordered_m (F j) in M :=
  ⟪∀ i ∈ j, ∀ p q, rd_entry0_sat_l(i, p, F) ∧ rd_entry0_sat_l(j, q, F) → q ⊆ p⟫

/-- 反单调性由实际后继约化和内部 ω 归纳推出。 -/
theoremₛ Js_cover_finite_projecta_d.antitone_l {ω A b X F : M.Domain}
    (data : Js_cover_finite_projecta_d Z ω A b X F) (hw : M.IsOmega ω) (level : Ja_value_d A b X) :
    ∀ i j p q, M.mem i j → Rd_entry_d i p F → Rd_entry_d j q F → M.MemberSubset q p := by
  have ind : ∀ j, M.mem j ω → Js_cover_projecta_ordered_d F j := by
    apply hw.induction (fun j => Js_cover_projecta_ordered_d F j)
    · obtainₛ U, read := ⟪j ∈ ω | Js_cover_projecta_ordered_d(F, j)⟫
      exact ⟨U, read⟩
    · intro z empty i iz
      exact (empty i iz).elim
    · intro n nw ih j succ i ij p q pq
      obtain_dep ⟨r, nr⟩ := (data.graph.2.2 n).mp nw
      have upper := data.successor_subset_l Z hw level succ nr pq.2
      rcases (succ i).mp ij with earlier | same
      · exact fun x xq => ih i earlier p r ⟨pq.1, nr⟩ x (upper x xq)
      · have eq := Z.1.eq_of_same_members i n same
        subst i
        have valueEq := data.graph.2.1.2 n p r pq.1 nr
        exact valueEq.symm ▸ upper
  intro i j p q ij ip jq
  exact ind j ((data.graph.2.2 j).mpr ⟨q, jq⟩) i ij p q ⟨ip, jq⟩

/-- 极限投射是实际非空有限投射值域的最小序数。 -/
def Js_cover_omega_projectum_d (ω F μ : M.Domain) : Prop :=
  (∃ n, M.mem n ω ∧ Rd_entry_d n μ F) ∧
    ∀ n ρ, Rd_entry_d n ρ F → M.MemberSubset μ ρ

theoremₛ Js_cover_finite_projecta_d.omega_projectum_l {ω A b X F : M.Domain}
    (data : Js_cover_finite_projecta_d Z ω A b X F) (hw : M.IsOmega ω) :
    ∃ μ, M.IsOrdinal μ ∧ Js_cover_omega_projectum_d ω F μ := by
  obtainₛ U, range := ⟪ranₛ(F)⟫ using (kp_pair_l (ZF.modelsKP Z)) via data.graph.2.1, data.graph.2.2
  obtain_dep ⟨z, _, zw⟩ := hw.1.1
  obtain_dep ⟨p, zp⟩ := (data.graph.2.2 z).mp zw
  obtain_dep ⟨μ, hμ, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨p, (range p).mpr ⟨z, zp⟩⟩
  obtain_dep ⟨n, hn⟩ := (range μ).mp hμ
  have oμ := data.ordinal n μ hn
  refine ⟨μ, oμ, ⟨n, (data.graph.2.2 n).mpr ⟨μ, hn⟩, hn⟩, ?_⟩
  intro i ρ row
  have oρ := data.ordinal i ρ row
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oμ oρ with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact oρ.transitive μ lt
  · exact (least ρ ((range ρ).mpr ⟨i, row⟩) gt).elim

theoremₛ Js_cover_finite_projecta_d.omega_projectum_low_iff_l {ω A b X F μ lam : M.Domain}
    (data : Js_cover_finite_projecta_d Z ω A b X F) (lowest : Js_cover_omega_projectum_d ω F μ)
    (olam : M.IsOrdinal lam) :
    M.mem μ lam ↔ ∃ n, M.mem n ω ∧ ∃ ρ, M.mem ρ lam ∧ Rd_entry_d n ρ F := by
  obtain ⟨n, nw, row⟩ := lowest.1
  constructor
  · exact fun h => ⟨n, nw, μ, h, row⟩
  · rintro ⟨j, _, ρ, low, jρ⟩
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (data.ordinal n μ row) (data.ordinal j ρ jρ) with eq | lt | gt
    · exact eq.symm ▸ low
    · exact olam.transitive ρ low μ lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) ρ (lowest.2 j ρ jρ ρ gt)).elim

private set_predicate Js_cover_degree_failure_d / js_cover_degree_failure_m (F lam j) in M :=
  ⟪∃ ρ, rd_entry0_sat_l(j, ρ, F) ∧ lam ∉ ρ⟫

/-- 最大许可度数保留极限读回，或记录首个失败项及其前驱。 -/
def Js_cover_largest_degree_d (ω F μ lam degree : M.Domain) : Prop :=
  (degree = ω ∧ M.mem lam μ) ∨
    (¬ M.mem lam μ ∧ ∃ j p q, M.mem degree ω ∧ M.mem j ω ∧
      M.SuccessorOf j degree ∧ Rd_entry_d degree p F ∧ Rd_entry_d j q F ∧
      M.mem lam p ∧ ¬ M.mem lam q ∧
      ∀ i ρ, M.mem degree i → Rd_entry_d i ρ F → ¬ M.mem lam ρ)

/-- 一旦零度满足原文的严格界，最大许可度数由同一投射列给出。有限度
    是首个失败自然数的前驱，并保留夹住下一基数的两条投射行。 -/
theoremₛ Js_cover_finite_projecta_d.largest_degree_l {ω A b X F μ lam : M.Domain}
    (data : Js_cover_finite_projecta_d Z ω A b X F) (hw : M.IsOmega ω) (level : Ja_value_d A b X)
    (lowest : Js_cover_omega_projectum_d ω F μ)
    (zeroLarge : ∀ z ρ, (∀ x, ¬ M.mem x z) → Rd_entry_d z ρ F → M.mem lam ρ) :
    ∃ degree, Js_cover_largest_degree_d ω F μ lam degree := by
  by_cases atOmega : M.mem lam μ
  · exact ⟨ω, Or.inl ⟨rfl, atOmega⟩⟩
  · obtainₛ D, read := ⟪j ∈ ω | Js_cover_degree_failure_d(F, lam, j)⟫
    obtain_dep ⟨m, mw, mμ⟩ := lowest.1
    obtain_dep ⟨j, jD, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) ⟨m, (read m).mpr ⟨mw, μ, mμ, atOmega⟩⟩
    obtain_dep ⟨jw, q, jq, notLarge⟩ := (read j).mp jD
    have nonzero : ∃ x, M.mem x j := by
      apply Classical.byContradiction
      intro empty
      exact notLarge (zeroLarge j q (fun x xj => empty ⟨x, xj⟩) jq)
    obtain_dep ⟨n, nw, succ⟩ := hw.exists_predecessor_of_mem_of_nonempty Z jw nonzero
    obtain_dep ⟨p, np⟩ := (data.graph.2.2 n).mp nw
    have large : M.mem lam p := by
      apply Classical.byContradiction
      intro low
      exact minimal n ((read n).mpr ⟨nw, p, np, low⟩) succ.predecessor_mem
    refine ⟨n, Or.inr ⟨atOmega, j, p, q, nw, jw, succ, np, jq, large, notLarge, ?_⟩⟩
    intro i ρ ni iρ elig
    have iw := (data.graph.2.2 i).mpr ⟨ρ, iρ⟩
    have ow := hw.isOrdinal (ZF.modelsKP Z)
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (ow.mem iw) (ow.mem jw) with eq | lt | gt
    · subst i
      exact notLarge (data.graph.2.1.2 j ρ q iρ jq ▸ elig)
    · rcases (succ i).mp lt with lower | eq
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) n ((ow.mem nw).transitive i lower n ni)
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) n (Z.1.eq_of_same_members i n eq ▸ ni)
    · exact notLarge (data.antitone_l Z hw level j i q ρ gt jq iρ lam elig)

/-- 在实际选中的真初段上，`ρ_ω` 严格低于同一条下一基数行。在零度满足
    严格界时，最大许可度数也由同一张有限投射图给出。 -/
theoremₛ Js_cover_prototype_tables_d.proper_projectum_l
    {ω α s t C E N Q H A B Heights L J P β p : M.Domain}
    (tables : Js_cover_prototype_tables_d Z ω α B A Heights L J P)
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q H A B)
    (data : Js_cover_prototype_data_d Z ω B Heights L)
    (hw : M.IsOmega ω) (row : Rd_entry_d β p P)
    (cardinals : ∀ lam, Rd_entry_d β lam A → M.IsOrdinal lam) :
    ∃ i c lam A₀ j, Rd_entry_d β i H ∧ Rd_entry_d i c Q ∧ Rd_entry_d β lam A ∧ Rd_entry_d β j J ∧
      (∀ v q G V ν, M.mem v j → Js_cover_initial_row_d L c v q G →
        Js_cover_finite_projecta_d Z ω A₀ v V G → Js_cover_omega_projectum_d ω G ν → ¬ M.mem ν lam) ∧
      ((∃ Y S F μ, Js_cover_initial_row_d L c j p F ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) p Y S ∧
        Ja_value_d A₀ j Y ∧ Js_cover_finite_projecta_d Z ω A₀ j Y F ∧
        Js_cover_omega_projectum_d ω F μ ∧ M.mem μ lam ∧
        ((∀ z ρ, (∀ x, ¬ M.mem x z) → Rd_entry_d z ρ F → M.mem lam ρ) →
          ∃ degree, Js_cover_largest_degree_d ω F μ lam degree)) ∨
      ∃ h, j = h ∧ Rd_entry_d c h Heights ∧ p = c ∧
        ∀ v, M.mem v h → ¬ Js_cover_low_projectum_d ω L c lam v) := by
  obtain_dep ⟨i, c, lam, A₀, h, _, _, j, bi, ic, next, bj, ch, _, _, first, origin⟩ :=
    tables.origin_l Z cuts data row
  have olam := cardinals lam next
  refine ⟨i, c, lam, A₀, j, bi, ic, next, bj, ?_, ?_⟩
  · intro v q G V ν vj earlier finite lowest low
    exact first.2 v vj ⟨q, G, earlier, (finite.omega_projectum_low_iff_l Z lowest olam).mp low⟩
  rcases origin with ⟨jh, Y, S, F, n, ρ, segment, model, level, _, finite, nw, nρ, low⟩ | ⟨eq, original⟩
  · obtain_dep ⟨μ, _, lowest⟩ := finite.omega_projectum_l Z hw
    have short := (finite.omega_projectum_low_iff_l Z lowest olam).mpr ⟨n, nw, ρ, low, nρ⟩
    exact Or.inl ⟨Y, S, F, μ, segment, model, level, finite, lowest, short,
      finite.largest_degree_l Z hw level lowest⟩
  · exact Or.inr ⟨h, eq, ch, original, fun v vh => first.2 v (eq.symm ▸ vh)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
