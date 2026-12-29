import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.CoverCountablePositiveRootFiniteWitnessSupport
import Conjectures.YesMetaSetTheory.JensenSteelRepresentativeSupportDomains.CoverCountableRepresentativeSupportDomains

/-! # 正度归约的实际有限支撑关系

普通代表数据给出每个代表行的实际支撑函数。把候选函数限制到该支撑的
有限定义域，得到目标中的实际有限图；这些图都是候选集的子集，所以落在
包含候选函数对的集合的幂集中。源内分离随后在真实乘积 `ω × P(PairPool)` 中构造支撑关系。
每个真值行只需代表行中的两个坐标，即可读取枚举行和对应谓词见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Jprs_support_row_d / jprs_support_row_m
    (ω L PA Entries Candidates V RepP S Cand i g) in M :=
  ⟪∃ e ∈ RepP, ∃ b ∈ S, ∃ m ∈ ω, ∃ s ∈ Cand,
    rd_entry0_sat_l(i, e, Entries) ∧ rd_entry0_sat_l(e, b, PA) ∧
    fn0_sat_l(m, L, b) ∧ rd_entry0_sat_l(i, s, Candidates) ∧
    res0_sat_l(g, s, m, V)⟫

private theoremₛ jprs_support_row_delta_l {d}
    (ω L PA Entries Candidates V RepP S Cand i g : Term d) :
    (jprs_support_row_m ω L PA Entries Candidates V RepP S Cand i g).IsDelta0 := by
  exact .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..)
        (.conj (fn0_delta_l ..)
          (.conj (rd_entry0_delta_l ..) (res0_delta_l ..))))))))

/-- 从普通代表的实际支撑行构造源内有限支撑关系。

`Entries` 和 `Candidates` 是可数真值行上的代表行表；`rowWitness` 只读取
代表候选函数中的两个坐标，不提供有限图。有限图由 `res0_exists_l` 实际
构造，关系由 `sc_relation_source_l` 在 `ω × P(PairPool)` 中分离得到。 -/
theoremₛ positive_root_representative_support_relation_l
    {ω κ Ksrc C' R' c' RepV RepL R Cand S C U A Len Params RowParams
      RepP PA PB PG Proj f u Entries Candidates PairPool Cand₀ Rows A' enum : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksrc C' R')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (data : Js_countable_representative_support_data_d
      Z ω RepV RepL C' R Cand S C U A Len Params RowParams
        RepP PA PB PG Proj f u)
    (power : M.IsPowerSetOf Cand₀ PairPool)
    (pairPool : ∀ s, M.mem s Cand → M.MemberSubset s PairPool)
    (hCand₀ : M.mem Cand₀ C')
    (hRepP : M.mem RepP C') (hS : M.mem S C') (hCand : M.mem Cand C')
    (hL : M.mem RepL C') (hPA : M.mem PA C')
    (hEntries : M.mem Entries C') (hCandidates : M.mem Candidates C')
    (hRepV : M.mem RepV C') (hRepVSub : M.MemberSubset RepV C')
    (entries : Fn0_d ω RepP Entries)
    (rows : Fn0_d ω Cand Candidates)
    (enumFn : Fn0_d ω Rows enum)
    (rowWitness : ∀ i e b m s x, M.mem i ω →
      Rd_entry_d i e Entries → Rd_entry_d e b PA →
      M.mem m ω → Fn0_d m RepL b →
      Rd_entry_d i s Candidates → Rd_entry_d i x enum →
      ∃ k l y, M.mem k m ∧ M.mem l m ∧
        Rd_entry_d k x s ∧ Rd_entry_d l y s ∧
        M.mem x y ∧ M.mem y A') :
    ∃ supportRel, M.mem supportRel C' ∧
      (∀ i, M.mem i ω → ∃ g, Rd_entry_d i g supportRel) ∧
      (∀ i g, M.mem i ω → Rd_entry_d i g supportRel →
        ∃ q k l x y, M.mem q ω ∧ Fn0_d q C' g ∧
          Rd_entry_d k x g ∧ Rd_entry_d l y g ∧ Rd_entry_d i x enum ∧
          M.mem x y ∧ M.mem y A') := by
  let ρ : Env M 9 := ⟨Fin.cases Cand (Fin.cases S (Fin.cases RepP
    (Fin.cases RepV (Fin.cases Candidates (Fin.cases Entries (Fin.cases PA
      (Fin.cases RepL (fun _ => ω)))))))), fun _ => ω⟩
  let φ : BinarySchema 9 := {
    code := closedₛ jprs_support_row_m (.bound 10) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read (i g : M.Domain) : φ.denote ρ i g ↔
      Jprs_support_row_d ω RepL PA Entries Candidates RepV RepP S Cand i g := by
    simp only [φ, schema_eval, jprs_support_row_sat_l Z.1]
    rfl
  obtain_dep ⟨supportRel, hRel, _, spec⟩ :=
    sc_relation_source_l Z target.omega target.transitive mc' target.theory φ
      (by
        simp only [schema_read, φ]
        exact jprs_support_row_delta_l ..)
      ρ (Fin.cases hCand (Fin.cases hS (Fin.cases hRepP
        (Fin.cases hRepV (Fin.cases hCandidates (Fin.cases hEntries (Fin.cases hPA
          (Fin.cases hL (fun _ => target.omega_mem)))))))))
      target.omega_mem hCand₀
  have supportRead (i g : M.Domain) : Rd_entry_d i g supportRel ↔
      M.mem i ω ∧ M.mem g Cand₀ ∧
        Jprs_support_row_d ω RepL PA Entries Candidates RepV RepP S Cand i g := by
    exact (spec i g).trans (and_congr_right fun _ => and_congr_right fun _ => read i g)
  have total : ∀ i, M.mem i ω → ∃ g, Rd_entry_d i g supportRel := by
    intro i hi
    obtain_dep ⟨e, heP, ie⟩ := entries.2.1 i hi
    obtain_dep ⟨b, hbS, eb⟩ := data.entry_supports.2.1 e heP
    obtain_dep ⟨m, hm, fb⟩ := (data.support_space b).mp hbS
    obtain_dep ⟨s, hsCand, is⟩ := rows.2.1 i hi
    obtain_dep ⟨g, hres⟩ := res0_exists_l (ZF.modelsKP Z) s m RepV
    have hgCand₀ : M.mem g Cand₀ := by
      apply (power g).mpr
      intro p hp
      exact pairPool s hsCand p (hres.1 p hp)
    exact ⟨g, (supportRead i g).mpr ⟨hi, hgCand₀,
      e, heP, b, hbS, m, hm, s, hsCand, ie, eb, fn0_of_function_l (ZF.modelsKP Z) fb, is, hres⟩⟩
  refine ⟨supportRel, hRel, total, ?_⟩
  intro i g hi edge
  obtain_dep ⟨e, _, b, _, m, hm, s, hsCand, ie, eb, fb, is, hres⟩ :=
    ((supportRead i g).mp edge).2.2
  obtain_dep ⟨x, _, ix⟩ := enumFn.2.1 i hi
  obtain_dep ⟨k, l, y, hk, hl, kx, ly, hxy, hyA⟩ :=
    rowWitness i e b m s x hi ie eb hm fb is ix
  have hfs := data.candidates s hsCand
  have hrestrict := res0_restriction_l (ZF.modelsKP Z) hfs hres
  have hmSub : M.MemberSubset m ω := target.omega.transitive (ZF.modelsKP Z) m hm
  have hgV : Fn0_d m RepV g := fn0_of_function_l (ZF.modelsKP Z)
    (hrestrict.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP Z) hfs) hmSub)
  have hgC' : Fn0_d m C' g := hgV.mono_target_l hRepVSub
  have kg : Rd_entry_d k x g := (hrestrict.2 k x).mpr ⟨hk, kx⟩
  have lg : Rd_entry_d l y g := (hrestrict.2 l y).mpr ⟨hl, ly⟩
  exact ⟨m, k, l, x, y, hm, hgC', kg, lg, ix, hxy, hyA⟩

/-- 把实际构造的支撑关系送入第 59 轮共同界定理。

结论中的 `W` 是目标源内集合，并包含每个枚举行及该行代表中的谓词见证。
旧谓词收集定理可直接消费 `supportRel`、`total` 和 `witness`。 -/
theoremₛ positive_root_representative_support_common_bound_l
    {ω κ Ksrc C' R' c' RepV RepL R Cand S C U A Len Params RowParams
      RepP PA PB PG Proj f u Entries Candidates PairPool Cand₀ Rows A' enum : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksrc C' R')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (data : Js_countable_representative_support_data_d
      Z ω RepV RepL C' R Cand S C U A Len Params RowParams
        RepP PA PB PG Proj f u)
    (power : M.IsPowerSetOf Cand₀ PairPool)
    (pairPool : ∀ s, M.mem s Cand → M.MemberSubset s PairPool)
    (hCand₀ : M.mem Cand₀ C')
    (hRepP : M.mem RepP C') (hS : M.mem S C') (hCand : M.mem Cand C')
    (hL : M.mem RepL C') (hPA : M.mem PA C')
    (hEntries : M.mem Entries C') (hCandidates : M.mem Candidates C')
    (hRepV : M.mem RepV C') (hRepVSub : M.MemberSubset RepV C')
    (entries : Fn0_d ω RepP Entries)
    (rows : Fn0_d ω Cand Candidates)
    (enumFn : Fn0_d ω Rows enum)
    (rowWitness : ∀ i e b m s x, M.mem i ω →
      Rd_entry_d i e Entries → Rd_entry_d e b PA →
      M.mem m ω → Fn0_d m RepL b →
      Rd_entry_d i s Candidates → Rd_entry_d i x enum →
      ∃ k l y, M.mem k m ∧ M.mem l m ∧
        Rd_entry_d k x s ∧ Rd_entry_d l y s ∧
        M.mem x y ∧ M.mem y A') :
    ∃ supportRel W, M.mem supportRel C' ∧ M.mem W C' ∧
      (∀ i, M.mem i ω → ∃ g, Rd_entry_d i g supportRel) ∧
      (∀ i g, M.mem i ω → Rd_entry_d i g supportRel →
        ∃ q k l x y, M.mem q ω ∧ Fn0_d q C' g ∧
          Rd_entry_d k x g ∧ Rd_entry_d l y g ∧ Rd_entry_d i x enum ∧
          M.mem x y ∧ M.mem y A') ∧
      (∀ i x, M.mem i ω → Rd_entry_d i x enum →
        M.mem x W ∧ ∃ y, M.mem y W ∧ M.mem x y ∧ M.mem y A') := by
  obtain_dep ⟨supportRel, hRel, total, witness⟩ :=
    positive_root_representative_support_relation_l Z target mc' data power pairPool
      hCand₀ hRepP hS hCand hL hPA hEntries hCandidates hRepV hRepVSub entries rows enumFn
      rowWitness
  obtain_dep ⟨W, hW, bound⟩ :=
    positive_root_finite_support_range_bound_l Z target mc' enumFn hRel total witness
  exact ⟨supportRel, W, hRel, hW, total, witness, bound⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
