import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorOverflow.PhalanxSuccessorMiniUniverse

/-! # mini-universe 源的实际超幂高度

Jensen–Steel Claim 5.12 的 mini-universe 一支。源层的序数高度为 Ω，且 Ω
以下有任意大的背景无限基数。先在源的真实 Jensen 层中取得同时容纳有限列
字母表和给定有界序数的基数截点，再把该截点作为全部有限幂代表的共同载体。
同一坍塌超幂的共尾像定理于是把目标序数逐個压回 Ω 以下。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable (k : M.Models KP) in
private set_predicate Js_mini_large_height_d / js_mini_large_height_m (ω C θ b) in M using k.1, (kp_pair_l k) :=
  ⟪∃ μ, Formula.satisfies_isOrdinalMultiplication_iff(μ, ω, b) ∧
    ¬ (∃ f ∈ C, Formula.satisfies_isInjectionFromTo_iff(f, μ, θ))⟫

private theoremₛ js_mini_cut_inclusion_l (Z : M.Models ZF) {A α C D E}
    (oa : M.IsOrdinal α) (lev : Ja_value_d A α C) (dC : M.mem D C) (eC : M.mem E C)
    (sub : M.MemberSubset D E) :
    ∃ f, M.mem f C ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D E := by
  let k := ZF.modelsKP Z
  let φ : Delta0BinarySchema 0 := {
    code := closedₛ Formula.extensionalEq .newest (.bound 1)
    delta0 := deltaₛ .atom .. }
  let env : Env M 0 := ⟨Fin.elim0, fun _ => D⟩
  have sat y x : φ.toBinarySchema.denote env y x ↔ x = y := by
    simp only [schema_read, φ, Formula.satisfies_extensionalEq_iff_eq Z.1] <;> rfl
  obtain_dep ⟨f, fC, fn, read⟩ := ja_uniform_l Z oa lev dC eC φ env (fun i => i.elim0)
    (fun x xd => ⟨x, sub x xd, (sat x x).mpr rfl⟩)
  exact ⟨f, fC, fn0_function_l k fn, fun a b y ay by' =>
    ((sat y a).mp (read a y ay)).trans ((sat y b).mp (read b y by')).symm⟩

/-- 最小的大高度宏层给出一个真实的 Jensen 基数截点；同时保留其精确乘法高度。 -/
private theoremₛ js_mini_least_large_height_l (Z : M.Models ZF) {ω A α C β ρ θ}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (ba : M.mem β α) (mul : M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) ρ ω β)
    (limθ : M.IsLimitOrdinal θ) (θC : M.mem θ C)
    (noρ : ∀ f, M.mem f C → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ρ θ) :
    ∃ b L μ, M.IsLimitOrdinal b ∧ M.MemberSubset b β ∧ Ja_value_d A b L ∧
      M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) μ ω b ∧
      Ra_height_d μ L ∧ Ra_cardinal_cut_d (ZF.modelsKP Z) C θ μ := by
  classical
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let ow := hw.isOrdinal k
  have ob := oa.mem ba
  have tr := ja_value_trans_l K hC
  obtain_dep ⟨σ, _, succ⟩ := KP.ordinal_successor_l k ob
  obtainₛ D, read := ⟪i ∈ σ | Js_mini_large_height_d(ω, C, θ, i)⟫
  obtain_dep ⟨b, bD, least⟩ := KP.mem_minimal_exists_d k
    ⟨β, (read β).mpr ⟨succ.predecessor_mem, ρ, mul, fun ⟨f, fc, hf⟩ => noρ f fc hf⟩⟩
  obtain_dep ⟨bs, μ, hμ, noμ⟩ := (read b).mp bD
  have bBound : b = β ∨ M.mem b β := ((succ b).mp bs).elim Or.inr
    (fun eq => Or.inl (Z.1.eq_of_same_members b β eq))
  have bβ : M.MemberSubset b β := bBound.elim (fun eq x hx => eq ▸ hx) (ob.transitive b)
  have ba' : M.mem b α := bBound.elim (fun eq => eq.symm ▸ ba) (oa.transitive β ba b)
  have ob' := oa.mem ba'
  have oμ := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) ow ob' hμ
  obtain_dep ⟨L, lev⟩ := ja_value_exists_l K A b
  have lC := ja_value_mem_l K ba' lev hC
  have ht := ja_height_l Z hw ob' hμ lev
  obtain_dep ⟨V, vC, cut⟩ := ja_ordinal_part_l Z oa hC lC
  have μC : M.mem μ C := (Z.1.eq_of_same_members V μ fun x => (cut x).trans (ht x).symm) ▸ vC
  have earlier {a η} (ab : M.mem a b) (mη : M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) η ω a) :
      ∃ f, M.mem f C ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f η θ := by
    exact Classical.byContradiction fun absent =>
      least a ((read a).mpr ⟨(succ a).mpr (.inl (bβ a ab)), η, mη, absent⟩) ab
  have reject (sub : M.MemberSubset μ θ) : False :=
    (js_mini_cut_inclusion_l Z oa hC μC θC sub).elim fun f hf => noμ ⟨f, hf.1, hf.2⟩
  have θμ : M.mem θ μ := by
    rcases KP.ordinal_trichotomy_l k limθ.1 oμ with eq | lt | lt
    · exact (reject (fun x hx => eq.symm ▸ hx)).elim
    · exact lt
    · exact (reject (limθ.1.transitive μ lt)).elim
  obtain_dep ⟨e, zero, ew⟩ := hw.1.1
  have lim : M.IsLimitOrdinal b := by
    rcases ob'.classify k.1 with empty | ⟨a, oa', s⟩ | lim
    · exact (((ZF.ordinalMultiplication_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) ow empty).mp hμ) θ θμ).elim
    · obtain_dep ⟨η, mη, add⟩ := (ZF.ordinalMultiplication_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) ow oa' s).mp hμ
      have finish (lη : M.IsLimitOrdinal η) : False := by
        have ημ := (ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) ow add).mpr
          (.inr ⟨e, ew, (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) zero).mpr rfl⟩)
        obtain_dep ⟨f, fC, hf⟩ := ja_tail_into_l Z hw oa hC lη μC add
        obtain_dep ⟨g, gC, hg⟩ := earlier s.predecessor_mem mη
        obtain_dep ⟨j, jC, hj⟩ := ja_comp_inj_l Z oa hC μC (tr μ μC η ημ) θC fC gC hf hg
        exact noμ ⟨j, jC, hj⟩
      rcases oa'.classify k.1 with empty | ⟨c, oc, t⟩ | la
      · have η0 := (ZF.ordinalMultiplication_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) ow empty).mp mη
        have eq := ZF.ordinalAddition_empty_left Z (kp_pair_l (ZF.modelsKP Z)) η0 ω ow μ add
        exact (reject (fun x hx => ra_limit_omega_l Z hw limθ x (eq ▸ hx))).elim
      · obtain_dep ⟨u, mu, sum⟩ := (ZF.ordinalMultiplication_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) ow oc t).mp mη
        have ou := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) ow oc mu
        exact (finish ((ZF.ordinalAddition_isNormalOrdinalFunction Z (kp_pair_l (ZF.modelsKP Z)) ou).limit_value
          (hw.isLimitOrdinal k) sum)).elim
      · exact (finish ((ZF.ordinalMultiplication_isNormalOrdinalFunction Z (kp_pair_l (ZF.modelsKP Z)) ow ⟨e, ew⟩).limit_value
          la mη)).elim
    · exact lim
  have limμ := (ZF.ordinalMultiplication_isNormalOrdinalFunction Z (kp_pair_l (ZF.modelsKP Z)) ow ⟨e, ew⟩).limit_value lim hμ
  refine ⟨b, L, μ, lim, bβ, lev, hμ, ht, ⟨limθ, limμ, θμ, μC,
    fun f fc hf => noμ ⟨f, fc, hf⟩, ?_⟩⟩
  intro ξ ξμ
  have ξL := ((ht ξ).mp ξμ).1
  obtain_dep ⟨a, ab, W, lower, ξW⟩ := (ja_limit_l K lim lev ξ).mp ξL
  have oa' := lim.1.mem ab
  obtain_dep ⟨η, mη, _⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω oa'
  have oe := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) ow oa' mη
  have ξη := (ja_height_l Z hw oa' mη lower ξ).mpr ⟨ξW, oμ.mem ξμ⟩
  obtain_dep ⟨f, fC, hf⟩ := earlier ab mη
  exact ja_restrict_injection_l Z oa hC fC (tr μ μC ξ ξμ) θC hf (oe.transitive ξ ξη)

private theoremₛ js_mini_common_previous_l (Z : M.Models ZF)
    {A a X K b : M.Domain} (oa : M.IsOrdinal a) (lim : M.IsLimitOrdinal a)
    (level : Ja_value_d A a X) (hK : M.mem K X) (hb : M.mem b X) :
    ∃ β C, M.mem β a ∧ Ja_value_d A β C ∧ M.mem K C ∧ M.mem b C := by
  let Ki := ZF.models_kpi_l Z
  obtain_dep ⟨βK, βKa, CK, levelK, KCK⟩ := (ja_limit_l Ki lim level K).mp hK
  obtain_dep ⟨βb, βba, Cb, levelb, bCb⟩ := (ja_limit_l Ki lim level b).mp hb
  have ordK := oa.mem βKa
  have ordb := oa.mem βba
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ordK ordb with rfl | lt | gt
  · have same : Cb = CK := ja_value_unique_l Ki levelb levelK
    exact ⟨βK, CK, βKa, levelK, KCK, same ▸ bCb⟩
  · have h := ja_value_mono_l Ki (ordb.transitive βK lt) levelK levelb K KCK
    exact ⟨βb, Cb, βba, levelb, h, bCb⟩
  · have h := ja_value_mono_l Ki (ordK.transitive βb gt) levelb levelK b bCb
    exact ⟨βK, CK, βKa, levelK, KCK, h⟩

/-- Ω 以下背景无限基数无界时，每个有界序数都与有限列字母表一起进入一个
    真实 Jensen 子层；该子层还是原层的基数截点。 -/
theoremₛ js_mini_universe_cardinal_cuts_l
    {ω K X A a Ω : M.Domain}
    (hw : M.IsOmega ω) (oΩ : M.IsOrdinal Ω)
    (oa : M.IsOrdinal a) (limitIndex : M.IsLimitOrdinal a)
    (level : Ja_value_d A a X) (height : Ra_height_d Ω X)
    (unbounded : ∀ ξ, M.mem ξ Ω →
      ∃ θ, M.mem θ Ω ∧ M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω θ ∧ M.mem ξ θ)
    (KX : M.mem K X) :
    ∀ b, M.mem b X → M.IsOrdinal b →
      ∃ β C θ μ, M.IsLimitOrdinal β ∧ M.mem β a ∧
        Ja_value_d A β C ∧ Ra_height_d μ C ∧
        Ra_cardinal_cut_d (ZF.modelsKP Z) X θ μ ∧ M.mem μ Ω ∧ M.mem K C ∧ M.mem b C := by
  intro b bX ob
  let Kpi := ZF.models_kpi_l Z
  obtain_dep ⟨β0, C0, β0a, level0, KC0, bC0⟩ :=
    js_mini_common_previous_l Z oa limitIndex level KX bX
  have oβ0 := oa.mem β0a
  obtain_dep ⟨ρ0, mul0, _⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω oβ0
  have oρ0 := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) (hw.isOrdinal (ZF.modelsKP Z)) oβ0 mul0
  have height0 := ja_height_l Z hw oβ0 mul0 level0
  obtain_dep ⟨V, vX, cut0⟩ :=
    ja_ordinal_part_l Z oa level (ja_value_mem_l Kpi β0a level0 level)
  have ρ0X : M.mem ρ0 X :=
    (Z.1.eq_of_same_members V ρ0 (fun x => (cut0 x).trans (height0 x).symm)) ▸ vX
  have ρ0Ω := (height ρ0).mpr ⟨ρ0X, oρ0⟩
  obtain_dep ⟨θ, θΩ, infθ, ρ0θ⟩ := unbounded ρ0 ρ0Ω
  have limθ := ZF.infiniteCardinal_isLimitOrdinal Z (kp_pair_l (ZF.modelsKP Z)) hw (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z hw) infθ
  have θX := ((height θ).mp θΩ).1
  obtain_dep ⟨ρ, ρΩ, infρ, θρ⟩ := unbounded θ θΩ
  have oρ := oΩ.mem ρΩ
  have limρ := ZF.infiniteCardinal_isLimitOrdinal Z (kp_pair_l (ZF.modelsKP Z)) hw (ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z hw) infρ
  have ρX := ((height ρ).mp ρΩ).1
  obtain_dep ⟨β, B, oβ, mul, levelB, heightB⟩ := ja_height_exists_l Z (A := A) hw limρ
  have βa : M.mem β a := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oβ oa with eq | lt | gt
    · exfalso
      have sub : M.MemberSubset a β := fun x hx => eq.symm ▸ hx
      have ρB := ja_value_mono_l Kpi sub level levelB ρ ρX
      exact KP.mem_irrefl_d (ZF.modelsKP Z) ρ ((heightB ρ).mpr ⟨ρB, oρ⟩)
    · exact lt
    · exfalso
      have sub : M.MemberSubset a β := fun x hx => oβ.transitive a gt x hx
      have ρB := ja_value_mono_l Kpi sub level levelB ρ ρX
      exact KP.mem_irrefl_d (ZF.modelsKP Z) ρ ((heightB ρ).mpr ⟨ρB, oρ⟩)
  have noρ : ∀ f, M.mem f X → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ρ θ := by
    intro f _ hf
    exact ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z infρ.1 θρ ⟨f, hf⟩
  obtain_dep ⟨γ, C, μ, limγ, γβ, levelC, _, heightC, cut⟩ :=
    js_mini_least_large_height_l Z hw oa level βa mul limθ θX noρ
  have oγ := limγ.1
  have μΩ : M.mem μ Ω := (height μ).mpr ⟨cut.inside, cut.limit.1⟩
  have θC := ((heightC θ).mp cut.baseMem).1
  have notInEarlier : ¬ M.mem θ C0 := by
    intro mem
    exact KP.mem_irrefl_d (ZF.modelsKP Z) θ ((oΩ.mem θΩ).transitive ρ0 ρ0θ θ ((height0 θ).mpr ⟨mem, oΩ.mem θΩ⟩))
  have β0γ : M.mem β0 γ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oβ0 oγ with eq | lt | gt
    · exact (notInEarlier (ja_value_mono_l Kpi (fun x hx => eq.symm ▸ hx) levelC level0 θ θC)).elim
    · exact lt
    · exact (notInEarlier (ja_value_mono_l Kpi (oβ0.transitive γ gt) levelC level0 θ θC)).elim
  have sub : M.MemberSubset β0 γ := oγ.transitive β0 β0γ
  have γa : M.mem γ a := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oγ oβ with eq | lt | gt
    · exact eq.symm ▸ βa
    · exact oa.transitive β βa γ lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) β (γβ β gt)).elim
  exact ⟨γ, C, θ, μ, limγ, γa, levelC, heightC, cut, μΩ,
    ja_value_mono_l Kpi sub level0 levelC K KC0,
    ja_value_mono_l Kpi sub level0 levelC b bC0⟩

/-- Claim 5.12 的 mini-universe 分支：源高度为 Ω 时，同一实际超幂的序数高度至多 Ω。 -/
theoremₛ js_mini_universe_ultrapower_height_le_l
    {ω μ K X R c L F Y S d j Ω A a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j)
    (family : Em_source_d ω μ L X F)
    (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω) (LΩ : M.mem L Ω)
    (oa : M.IsOrdinal a) (limitIndex : M.IsLimitOrdinal a)
    (level : Ja_value_d A a X) (height : Ra_height_d Ω X)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) A a)
    (unbounded : ∀ ξ, M.mem ξ Ω →
      ∃ θ, M.mem θ Ω ∧ M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω θ ∧ M.mem ξ θ) :
    ∃ δ, M.IsOrdinal δ ∧ (M.mem δ Ω ∨ δ = Ω) ∧
      ∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x := by
  have transY := actual.transitive_l Z targetCode.1
  have cuts := js_mini_universe_cardinal_cuts_l Z source.omega background.1.1
    oa limitIndex level height unbounded source.finite.mem_l
  have noΩ := js_phalanx_mini_successor_height_le_l Z source sourceCode targetCode
    family actual background LΩ oa level acceptable cuts
  obtain_dep ⟨δ, oδ, read⟩ := KP.ordinal_part_l (ZF.modelsKP Z) transY
  refine ⟨δ, oδ, ?_, read⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oδ background.1.1 with eq | lt | gt
  · exact Or.inr eq
  · exact Or.inl lt
  · exact (noΩ ((read Ω).mp gt).1).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
