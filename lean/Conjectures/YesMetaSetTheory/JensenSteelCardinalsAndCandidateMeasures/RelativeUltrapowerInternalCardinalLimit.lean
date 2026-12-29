import Conjectures.YesMetaSetTheory.JensenSteelInternalCardinalsAndSkolemValues.RelativeUltrapowerMiniUniverseInternalCardinals
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence

/-! # mini-universe 源的内部基数极限性

Definition 4.2(a) 的 mini-universe 条件只给出源内基数无界，不预先给出无限极限
基数。这里证明大于 ω 的源内基数在背景中也是极限序数：后继情形把 ω 初段向后
移位一位、把其余序数保持不动，再将顶层送到空集，得到 θ = η+1 到 η 的源内单射。
源内 Cantor--Bernstein 随后排除 θ 的内部基数性。无界内部基数因此逐次读出两个
无限极限内部基数，直接供应第 58 轮的高度定理。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对任意无限序数 η，源内构造 η+1 → η：ω 初段后继移位，η\ω 恒等，顶层送到空集。 -/
theoremₛ js_source_infinite_successor_injection_l
    {ω κ K X R η θ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (oθ : M.IsOrdinal θ) (succ : M.SuccessorOf θ η)
    (ωθ : M.mem ω θ) (θX : M.mem θ X) :
    ∃ f, M.mem f X ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f θ η := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨c, model⟩ := source.code
  have ow := source.omega.isOrdinal k
  have oη := oθ.mem succ.predecessor_mem
  have ηX := source.transitive θ θX η succ.predecessor_mem
  have ωη : ω = η ∨ M.mem ω η := by
    rcases KP.ordinal_trichotomy_l k ow oη with eq | lt | gt
    · exact Or.inl eq
    · exact Or.inr lt
    · exfalso
      obtain_dep ⟨θ', hsucc', hθ'ω⟩ := source.omega.1.2 η gt
      have eqθ := Structure.SuccessorOf.eq Z.1 hsucc' succ
      have θω : M.mem θ ω := eqθ ▸ hθ'ω
      exact KP.mem_irrefl_d k ω (ow.transitive θ θω ω ωθ)
  have mem_of_omega {z : M.Domain} (hz : M.mem z ω) : M.mem z η := by
    rcases ωη with eq | lt
    · exact eq ▸ hz
    · exact oη.transitive ω lt z hz
  obtain_dep ⟨e, empty, ew⟩ := source.omega.1.1
  have eX := source.transitive ω source.omega_mem e ew
  have eη := mem_of_omega ew
  have succ_mem_omega {x y : M.Domain} (hx : M.mem x ω) (hy : M.SuccessorOf y x) :
      M.mem y ω := by
    obtain_dep ⟨y', hy', hy'ω⟩ := source.omega.1.2 x hx
    exact (Structure.SuccessorOf.eq Z.1 hy' hy) ▸ hy'ω
  let P (x y : M.Domain) : Prop :=
    (M.mem x ω ∧ M.SuccessorOf y x) ∨
      ((¬ M.mem x ω) ∧ M.mem x η ∧ y = x) ∨
        (x = η ∧ y = e)
  let φ : BinarySchema 3 := {
    code := closedₛ .disj
      (.conj (.mem (.bound 1) (.bound 3)) (KP.succ0_m .newest (.bound 1)))
      (.disj
        (.conj (.neg (.mem (.bound 1) (.bound 3)))
          (.conj (.mem (.bound 1) (.bound 2)) (Formula.extensionalEq .newest (.bound 1))))
        (.conj (Formula.extensionalEq (.bound 1) (.bound 2))
          (Formula.extensionalEq .newest (.bound 4)))) }
  have delta : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact .disj (.conj (.mem ..) (KP.succ0_delta_l ..))
      (.disj (.conj (.neg (.mem ..)) (.conj (.mem ..) (.atom ..)))
        (.conj (.atom ..) (.atom ..)))
  let ρ : Env M 3 := ⟨Fin.cases η (Fin.cases ω (fun _ => e)), fun _ => e⟩
  have read x y : φ.denote ρ x y ↔ P x y := by
    simp only [φ, schema_eval, P, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, Formula.satisfies_neg_iff, KP.succ0_sat_l Z.1,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have total x (xθ : M.mem x θ) : ∃ y, M.mem y η ∧ P x y := by
    by_cases hxω : M.mem x ω
    · obtain_dep ⟨y, hy, hyω⟩ := source.omega.1.2 x hxω
      exact ⟨y, mem_of_omega hyω, Or.inl ⟨hxω, hy⟩⟩
    · rcases (succ x).mp xθ with xη | same
      · exact ⟨x, xη, Or.inr (Or.inl ⟨hxω, xη, rfl⟩)⟩
      · have eq : x = η := Z.1.eq_of_same_members x η same
        subst x
        exact ⟨e, eη, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
  obtain_dep ⟨f, fX, relation, graph⟩ := sc_relation_source_l Z source.omega source.transitive
    model source.theory φ delta ρ (Fin.cases ηX (Fin.cases source.omega_mem (fun _ => eX))) θX ηX
  have entry x y : Rd_entry_d x y f ↔ M.mem x θ ∧ M.mem y η ∧ P x y :=
    (graph x y).trans (and_congr_right fun _ => and_congr_right fun _ => read x y)
  have choose x (hx : M.mem x θ) : ∃ y, M.mem y η ∧ Rd_entry_d x y f := by
    obtain_dep ⟨y, hy, h⟩ := total x hx
    exact ⟨y, hy, (entry x y).mpr ⟨hx, hy, h⟩⟩
  have single x y z (hy : P x y) (hz : P x z) : y = z := by
    have notTop : ¬ M.mem η ω := by
      intro h
      rcases ωη with eq | lt
      · exact KP.mem_irrefl_d k ω (eq.symm ▸ h)
      · exact KP.mem_irrefl_d k ω (ow.transitive η h ω lt)
    rcases hy with h | h | h <;> rcases hz with j | j | j
    · exact Structure.SuccessorOf.eq Z.1 h.2 j.2
    · exact (j.1 h.1).elim
    · exact (notTop (j.1 ▸ h.1)).elim
    · exact (h.1 j.1).elim
    · exact h.2.2.trans j.2.2.symm
    · exact (KP.mem_irrefl_d k η (j.1 ▸ h.2.1)).elim
    · exact (notTop (h.1 ▸ j.1)).elim
    · exact (KP.mem_irrefl_d k η (h.1 ▸ j.2.1)).elim
    · exact h.2.trans j.2.symm
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f θ η :=
    ⟨⟨relation, fun x y z hy hz => single x y z ((entry x y).mp hy).2.2 ((entry x z).mp hz).2.2⟩,
      fun x => ⟨fun hx => (choose x hx).imp fun _ h => h.2,
        fun ⟨y, h⟩ => ((entry x y).mp h).1⟩, choose⟩
  refine ⟨f, fX, fn, ?_⟩
  intro x x' y hxy hx'y
  have p := ((entry x y).mp hxy).2.2
  have q := ((entry x' y).mp hx'y).2.2
  rcases p with px | px | px <;> rcases q with qx | qx | qx
  · exact Structure.SuccessorOf.predecessor_eq Z.1 (ow.mem px.1) px.2 qx.2
  · exact (qx.1 (qx.2.2 ▸ succ_mem_omega px.1 px.2)).elim
  · have hs : M.SuccessorOf e x := qx.2 ▸ px.2
    exact (empty x hs.predecessor_mem).elim
  · exact (px.1 (px.2.2 ▸ succ_mem_omega qx.1 qx.2)).elim
  · exact px.2.2.symm.trans qx.2.2
  · have ex : x = e := px.2.2.symm.trans qx.2
    exact (px.1 (ex ▸ ew)).elim
  · have hs : M.SuccessorOf e x' := px.2 ▸ qx.2
    exact (empty x' hs.predecessor_mem).elim
  · have ex : x' = e := qx.2.2.symm.trans px.2
    exact (qx.1 (ex ▸ ew)).elim
  · exact px.1.trans qx.1.symm

/-- 大于 ω 的实际源内基数是背景极限序数；后继情形由源内单射与 Cantor--Bernstein 排除。 -/
theoremₛ js_internal_cardinal_isLimitOrdinal_l
    {ω κ K X R θ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (cardθ : Js_internal_cardinal_d Z source θ) (ωθ : M.mem ω θ) :
    M.IsLimitOrdinal θ := by
  let nonempty : Nonempty {x // M.mem x X} := ⟨⟨ω, source.omega_mem⟩⟩
  have oθ : M.IsOrdinal θ :=
    (rt_ordinal_iff_l source.transitive nonempty (ZF.modelsKP Z) ⟨θ, cardθ.mem⟩).mp cardθ.cardinal.1
  refine ⟨oθ, ⟨ω, ωθ⟩, ?_⟩
  intro ξ ξθ
  rcases oθ.classify Z.1 with empty | succ | lim
  · exact (empty ω ωθ).elim
  · obtain_dep ⟨η, _, succ⟩ := succ
    obtain_dep ⟨f, fX, hf⟩ :=
      js_source_infinite_successor_injection_l Z source oθ succ ωθ cardθ.mem
    exact (js_internal_cardinal_no_injection_l Z source oθ succ.predecessor_mem cardθ fX hf).elim
  · exact lim.2.2 ξ ξθ

/-- 把 Definition 4.2(a) 的无界内部基数读成第 58 轮需要的无界无限极限内部基数。 -/
theoremₛ js_mini_universe_internal_cardinals_of_unbounded_l
    {ω κ K X R Ω : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (oΩ : M.IsOrdinal Ω) (ωΩ : M.mem ω Ω)
    (unbounded : ∀ ξ, M.mem ξ Ω →
      ∃ θ, M.mem θ Ω ∧ Js_internal_cardinal_d Z source θ ∧ M.mem ξ θ) :
    ∀ ξ, M.mem ξ Ω →
      ∃ θ, M.mem θ Ω ∧ M.mem ξ θ ∧ M.IsLimitOrdinal θ ∧
        Js_internal_cardinal_d Z source θ := by
  intro ξ ξΩ
  classical
  let bound : M.Domain := if h : M.mem ξ ω then ω else ξ
  have boundΩ : M.mem bound Ω := by
    by_cases h : M.mem ξ ω
    · simpa [bound, h] using ωΩ
    · simpa [bound, h] using ξΩ
  have ωbound : ω = bound ∨ M.mem ω bound := by
    by_cases h : M.mem ξ ω
    · exact Or.inl (by simp [bound, h])
    · rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (source.omega.isOrdinal (ZF.modelsKP Z)) (oΩ.mem ξΩ) with eq | lt | gt
      · exact Or.inl (by simpa [bound, h] using eq)
      · exact Or.inr (by simpa [bound, h] using lt)
      · exact (h gt).elim
  obtain_dep ⟨θ, θΩ, cardθ, boundθ⟩ := unbounded bound boundΩ
  have oθ := oΩ.mem θΩ
  have ωθ : M.mem ω θ := by
    rcases ωbound with eq | lt
    · exact eq.symm ▸ boundθ
    · exact oθ.transitive bound boundθ ω lt
  have limθ := js_internal_cardinal_isLimitOrdinal_l Z source cardθ ωθ
  have ξθ : M.mem ξ θ := by
    by_cases h : M.mem ξ ω
    · exact oθ.transitive ω ωθ ξ h
    · simpa [bound, h] using boundθ
  exact ⟨θ, θΩ, ξθ, limθ, cardθ⟩

/-- Claim 5.12 的 mini-universe 分支：只假定实际源内基数无界，不预先假定极限基数无界。 -/
theoremₛ js_mini_universe_internal_cardinals_ultrapower_height_le_of_unbounded_l
    {ω μ K X R c L F Y S d j Ω A a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j)
    (family : Em_source_d ω μ L X F)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (ωΩ : M.mem ω Ω) (LΩ : M.mem L Ω)
    (oa : M.IsOrdinal a)
    (level : Ja_value_d A a X) (height : Ra_height_d Ω X)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) A a)
    (unbounded : ∀ ξ, M.mem ξ Ω →
      ∃ θ, M.mem θ Ω ∧ Js_internal_cardinal_d Z source θ ∧ M.mem ξ θ) :
    ∃ δ, M.IsOrdinal δ ∧ (M.mem δ Ω ∨ δ = Ω) ∧
      ∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x := by
  have internalCardinals := js_mini_universe_internal_cardinals_of_unbounded_l
    Z source regular.isCardinal.1 ωΩ unbounded
  exact js_mini_universe_internal_cardinals_ultrapower_height_le_l Z source sourceCode targetCode
    actual family regular ωΩ LΩ oa level height acceptable internalCardinals

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
