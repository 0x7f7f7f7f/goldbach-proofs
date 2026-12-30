import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoveringTerminalCodeTransfer

/-! # 短扩张子实际行对的共同序数编号

在根模型中构造 `μ × μ` 的序数配对编号 `q`。低序数迹固定 `μ` 及其每个元素，
乘积的 Δ₀ 定义固定 `P = μ × μ`，随后 `q` 作为定义在 `P` 上的函数被固定。
拥有者因此同时含有 `P` 与 `q`，但无需含有拥有者中的短扩张子支撑或测试对象空间。

在拥有者中，用有界统一化把 `q` 沿实际坐标单射 `f : H → μ` 与 `g : T → μ`
拉回，得到实际行对 `H × T` 的共同编号 `e`。同一个 `e` 随后用于分离短扩张子码。
最终定理把这一生产者直接送入已有的 `js_cover_owner_short_extender_code_decode_l`。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 根模型中的配对编号由低序数迹固定，因而也属于拥有者。 -/
theoremₛ js_cover_owner_short_pairing_source_l
    {ω μ K' W S K O R c d j χ χ' : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' W S)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W S) (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d O R)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W O j) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W j χ χ')
    (hμχ : M.mem μ χ) (hωμ : M.MemberSubset ω μ) :
    ∃ P q, M.mem P W ∧ M.mem q W ∧ M.mem P O ∧ M.mem q O ∧ M.mem μ O ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) P μ μ ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q P μ ∧
      Rd_entry_d P P j ∧ Rd_entry_d q q j := by
  obtain_dep ⟨c₀, model⟩ := root.code
  have hμW : M.mem μ W := root.cardinal_mem
  have hμfix : Rd_entry_d μ μ j := critical.fixed μ hμχ
  have hpoint x (hx : M.mem x μ) : Rd_entry_d x x j :=
    critical.fixed x (critical.ordinal.transitive μ hμχ x hx)
  obtain_dep ⟨P, hPW, productP⟩ := (root.algebra_l (ZF.modelsKP Z)).product μ μ hμW hμW
  obtain_dep ⟨f₀, hf₀W, hfn, graph⟩ :=
    sc_identity_l Z root.omega root.transitive model root.theory hμW
  have idx : Sc_index_d μ μ f₀ := Sc_index_d.of_injection_l (ZF.modelsKP Z)
    (critical.ordinal.mem hμχ)
    ⟨fn0_function_l (ZF.modelsKP Z) hfn,
      fun a b x ha hb => ((graph a x).mp ha).2.trans ((graph b x).mp hb).2.symm⟩
  obtain_dep ⟨_, wide⟩ := root.rebase_l hμW hωμ
    (sc_ordinal_small_l Z root.omega root.transitive model root.theory hμW
      (critical.ordinal.mem hμχ))
  obtain_dep ⟨q, hqW, numberQ⟩ :=
    ep_product_index_l Z wide hμW hμW hPW productP hf₀W hf₀W idx idx
  have relationP : M.IsSetRelationOn (kp_pair_l (ZF.modelsKP Z)) P μ := by
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain_dep ⟨a, _, b, _, code⟩ := (productP p).mp hp
      exact ⟨a, b, code⟩
    · intro a b hab
      obtain_dep ⟨p, code, hp⟩ := hab
      obtain_dep ⟨x, hx, y, hy, pair⟩ := (productP p).mp hp
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair code
      exact ⟨hx, hy⟩
  have hPfix := Smap_d.fixed_relation_l Z root.omega root.transitive owner.transitive
    rootModel ownerModel compare hμfix hpoint hPW relationP
  have pfix p (hp : M.mem p P) : Rd_entry_d p p j := by
    obtain_dep ⟨x, hx, y, hy, pair⟩ := (productP p).mp hp
    exact Smap_d.fixed_pair_l Z root.omega root.transitive owner.transitive
      rootModel ownerModel compare (root.transitive P hPW p hp) pair (hpoint x hx) (hpoint y hy)
  have hqfix :=
    Smap_d.fixed_function_l Z root.omega root.transitive owner.transitive
      rootModel ownerModel compare hPfix pfix hμW hqW (fn0_of_function_l (ZF.modelsKP Z) numberQ.1)
      (fun _ r hpr => hpoint r (numberQ.1.output_mem_of_pairMember hpr))
  have hPO := compare.1.1.output_mem_of_pairMember hPfix
  have hqO := compare.1.1.output_mem_of_pairMember hqfix
  have hμO := compare.1.1.output_mem_of_pairMember hμfix
  exact ⟨P, q, hPW, hqW, hPO, hqO, hμO, productP, numberQ, hPfix, hqfix⟩

/-- 用已经指定的共同编号 `e` 分离实际短扩张子码；不再另行选择配对编号。 -/
theoremₛ js_cover_owner_short_extender_code_of_numbering_l
    {ω K O R F μ H T e D : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (hFO : M.mem F O) (hHO : M.mem H O) (hTO : M.mem T O)
    (hμO : M.mem μ O) (heO : M.mem e O) (hDO : M.mem D O) :
    ∃ C, M.mem C O ∧ M.MemberSubset C μ ∧
      ∀ i, M.mem i C ↔ M.mem i μ ∧
        ∃ d p s U, M.mem d D ∧ KPair_d M d p s ∧ M.mem p H ∧ M.mem s T ∧
          Rd_entry_d p U F ∧ M.mem s U ∧ Rd_entry_d d i e := by
  obtain_dep ⟨c, model⟩ := owner.code
  obtain_dep ⟨V, hVO, range⟩ := sc_range_source_l Z owner.omega owner.transitive model owner.theory hFO
  let ρ : Env M 6 := ⟨Fin.cases D (Fin.cases e (Fin.cases H (Fin.cases T (Fin.cases V (fun _ => F))))),
    fun _ => D⟩
  let φ : UnarySchema 6 := { code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 4) (Formula.existsMem (.bound 6) (Formula.existsMem (.bound 8) (.conj (kpair0_m (.bound 3) (.bound 2) (.bound 1)) (.conj (rd_entry0_m (.bound 2) .newest (.bound 10)) (.conj (.mem (.bound 1) .newest) (rd_entry0_m (.bound 3) (.bound 4) (.bound 6)))))))) }
  have sat i : φ.denote ρ i ↔ ∃ d, M.mem d D ∧ ∃ p, M.mem p H ∧ ∃ s, M.mem s T ∧
      ∃ U, M.mem U V ∧ KPair_d M d p s ∧ Rd_entry_d p U F ∧ M.mem s U ∧ Rd_entry_d d i e := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, kpair0_sat_l Z.1, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨C, hCO, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive model owner.theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (.mem ..) (rd_entry0_delta_l ..))))))))
    ρ (Fin.cases hDO (Fin.cases heO (Fin.cases hHO (Fin.cases hTO (Fin.cases hVO (fun _ => hFO)))))) hμO
  refine ⟨C, hCO, fun i hi => ((spec i).mp hi).1, fun i => ?_⟩
  refine (spec i).trans (and_congr_right fun _ => (sat i).trans ?_)
  constructor
  · rintro ⟨d, hd, p, hp, s, hs, U, _, hdp, hpU, hsU, hdi⟩
    exact ⟨d, p, s, U, hd, hdp, hp, hs, hpU, hsU, hdi⟩
  · rintro ⟨d, p, s, U, hd, hdp, hp, hs, hpU, hsU, hdi⟩
    exact ⟨d, hd, p, hp, s, hs, U, (range U).mpr ⟨p, hpU⟩, hdp, hpU, hsU, hdi⟩

/-- 把共同配对编号沿两个实际坐标单射拉回，得到实际行对的共同编号。 -/
theoremₛ js_cover_owner_short_shared_row_numbering_l
    {ω K O R μ H T P q f g : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (hHO : M.mem H O) (hTO : M.mem T O) (hμO : M.mem μ O)
    (hPO : M.mem P O) (hqO : M.mem q O) (hfO : M.mem f O) (hgO : M.mem g O)
    (productP : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) P μ μ)
    (numberQ : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q P μ)
    (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f H μ) (hfi : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) f)
    (hg : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g T μ) (hgi : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) g) :
    ∃ e D, M.mem e O ∧ M.mem D O ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D H T ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D μ ∧
      ∀ p t α β d r, M.mem p H → M.mem t T →
        Rd_entry_d p α f → Rd_entry_d t β g → KPair_d M d p t → Rd_entry_d d r e →
        ∃ z, KPair_d M z α β ∧ Rd_entry_d z r q := by
  obtain_dep ⟨c, model⟩ := owner.code
  obtain_dep ⟨D, hDO, productD⟩ := (owner.algebra_l (ZF.modelsKP Z)).product H T hHO hTO
  let ρ : Env M 7 := ⟨Fin.cases μ (Fin.cases P (Fin.cases q (Fin.cases f
    (Fin.cases g (Fin.cases H (fun _ => T)))))), fun _ => D⟩
  let φ : BinarySchema 7 := { code := closedₛ (Formula.existsMem (.bound 7)
    (Formula.existsMem (.bound 9) (Formula.existsMem (.bound 4) (Formula.existsMem (.bound 5)
      (Formula.existsMem (.bound 7) (.conj (kpair0_m (.bound 6) (.bound 4) (.bound 3))
        (.conj (rd_entry0_m (.bound 4) (.bound 2) (.bound 10))
          (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 11))
            (.conj (kpair0_m .newest (.bound 2) (.bound 1))
              (rd_entry0_m .newest (.bound 5) (.bound 9))))))))))) }
  have sat d r : φ.denote ρ d r ↔ ∃ p, M.mem p H ∧ ∃ t, M.mem t T ∧
      ∃ α, M.mem α μ ∧ ∃ β, M.mem β μ ∧ ∃ z, M.mem z P ∧
        KPair_d M d p t ∧ Rd_entry_d p α f ∧ Rd_entry_d t β g ∧
          KPair_d M z α β ∧ Rd_entry_d z r q := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1, rd_entry0_sat_l Z.1]
    rfl
  have hfnF := fn0_of_function_l (ZF.modelsKP Z) hf
  have hfnG := fn0_of_function_l (ZF.modelsKP Z) hg
  have hfnQ := fn0_of_function_l (ZF.modelsKP Z) numberQ.1
  have total d (hd : M.mem d D) : ∃ r, M.mem r μ ∧ φ.denote ρ d r := by
    obtain_dep ⟨p, hp, t, ht, pair⟩ := (productD d).mp hd
    obtain_dep ⟨α, hα, hpα⟩ := hfnF.2.1 p hp
    obtain_dep ⟨β, hβ, htβ⟩ := hfnG.2.1 t ht
    obtain_dep ⟨z, hz⟩ := (kp_pair_l (ZF.modelsKP Z)).total α β
    have hzP : M.mem z P := (productP z).mpr ⟨α, hα, β, hβ, hz⟩
    obtain_dep ⟨r, hr, hzr⟩ := hfnQ.2.1 z hzP
    exact ⟨r, hr, (sat d r).mpr ⟨p, hp, t, ht, α, hα, β, hβ, z, hzP,
      pair, hpα, htβ, hz, hzr⟩⟩
  obtain_dep ⟨e, heO, hefn, hesel⟩ :=
    sc_uniform_source_l Z owner.omega owner.transitive model owner.theory φ
      (by
        simp only [schema_read, φ]
        exact .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
          (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..)
            (.conj (rd_entry0_delta_l ..) (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))))))))))
      ρ (Fin.cases hμO (Fin.cases hPO (Fin.cases hqO (Fin.cases hfO
        (Fin.cases hgO (Fin.cases hHO (fun _ => hTO))))))) hDO hμO total
  have common p t α β d r (hp : M.mem p H) (ht : M.mem t T)
      (hpα : Rd_entry_d p α f) (htβ : Rd_entry_d t β g)
      (pair : KPair_d M d p t) (hdr : Rd_entry_d d r e) :
      ∃ z, KPair_d M z α β ∧ Rd_entry_d z r q := by
    obtain_dep ⟨p', hp', t', ht', α', hα', β', hβ', z', hz',
      pair', hpα', htβ', hzpair', hzr⟩ := (sat d r).mp (hesel d r hdr)
    obtain_dep ⟨hpp', htt'⟩ := kpair_injective_l M pair pair'
    subst p'
    subst t'
    have hα'α : α' = α := hf.1.2 p α' α hpα' hpα
    have hβ'β : β' = β := hg.1.2 t β' β htβ' htβ
    subst α'
    subst β'
    exact ⟨z', hzpair', hzr⟩
  have injective : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D μ := by
    refine ⟨fn0_function_l (ZF.modelsKP Z) hefn, ?_⟩
    intro d d' r hd hd'
    obtain_dep ⟨p, hp, t, ht, α, hα, β, hβ, z, hz, pair, hpα, htβ, hzpair, hzr⟩ :=
      (sat d r).mp (hesel d r hd)
    obtain_dep ⟨p', hp', t', ht', α', hα', β', hβ', z', hz', pair', hpα', htβ', hzpair', hzr'⟩ :=
      (sat d' r).mp (hesel d' r hd')
    have hzz' : z = z' := numberQ.2 z z' r hzr hzr'
    subst z'
    obtain_dep ⟨hαeq, hβeq⟩ := kpair_injective_l M hzpair hzpair'
    have hp'α : Rd_entry_d p' α f := by simpa only [← hαeq] using hpα'
    have ht'β : Rd_entry_d t' β g := by simpa only [← hβeq] using htβ'
    have hpp' : p = p' := hfi p p' α hpα hp'α
    have htt' : t = t' := hgi t t' β htβ ht'β
    subst p'
    subst t'
    exact kpair_unique_l M Z.1 pair pair'
  exact ⟨e, D, heO, hDO, productD, injective, common⟩

/-- 实际短扩张子行对的共同编号生产者。`e` 只在拥有者中构造；返回的码使用这个 `e`。 -/
theoremₛ js_cover_owner_short_extender_shared_numbering_l
    {ω μ K' W S K O R F H T f g c d j χ χ' β A b : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' W S)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W S) (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d O R)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W O j) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W j χ χ')
    (hμχ : M.mem μ χ) (hβχ : M.mem β χ)
    (hAW : M.mem A W) (power : Source_d W μ A) (hbW : M.mem b W)
    (number : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) b β A) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) b β A)
    (hωμ : M.MemberSubset ω μ)
    (hFO : M.mem F O) (hHO : M.mem H O) (hTO : M.mem T O)
    (hfO : M.mem f O) (hgO : M.mem g O)
    (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f H μ) (hfi : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) f)
    (hg : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g T μ) (hgi : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) g) :
    ∃ C e D P q, M.mem C W ∧ M.mem C O ∧ Rd_entry_d C C j ∧
      M.mem e O ∧ M.mem D O ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D H T ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D μ ∧
      M.mem P W ∧ M.mem P O ∧ M.mem q W ∧ M.mem q O ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) P μ μ ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q P μ ∧
      Rd_entry_d P P j ∧ Rd_entry_d q q j ∧ M.MemberSubset C μ ∧
      (∀ i, M.mem i C ↔ M.mem i μ ∧
        ∃ d p t U, M.mem d D ∧ KPair_d M d p t ∧ M.mem p H ∧ M.mem t T ∧
          Rd_entry_d p U F ∧ M.mem t U ∧ Rd_entry_d d i e) ∧
      (∀ p t α β d r, M.mem p H → M.mem t T →
        Rd_entry_d p α f → Rd_entry_d t β g → KPair_d M d p t → Rd_entry_d d r e →
        ∃ z, KPair_d M z α β ∧ Rd_entry_d z r q) := by
  obtain_dep ⟨_, _, _, fixed, agreeing⟩ := compare.enumerated_power_fixed_l Z owner.omega
    root.transitive owner.transitive rootModel ownerModel
    (critical.fixed μ hμχ)
    (fun x hx => critical.fixed x (critical.ordinal.transitive μ hμχ x hx))
    (critical.fixed β hβχ)
    (fun i hi => critical.fixed i (critical.ordinal.transitive β hβχ i hi))
    hAW power hbW (fn0_of_function_l (ZF.modelsKP Z) number) onto
  obtain_dep ⟨P, q, hPW, hqW, hPO, hqO, hμO, productP, numberQ, hPfix, hqfix⟩ :=
    js_cover_owner_short_pairing_source_l Z root owner rootModel ownerModel compare critical hμχ hωμ
  obtain_dep ⟨e, D, heO, hDO, productD, numberE, common⟩ :=
    js_cover_owner_short_shared_row_numbering_l Z owner hHO hTO hμO hPO hqO hfO hgO
      productP numberQ hf hfi hg hgi
  obtain_dep ⟨C, hCO, sub, decode⟩ :=
    js_cover_owner_short_extender_code_of_numbering_l Z owner hFO hHO hTO hμO heO hDO
  have hCW : M.mem C W := (agreeing C sub).mp hCO
  have hCfix : Rd_entry_d C C j := fixed C ((power C).mpr ⟨hCW, sub⟩)
  exact ⟨C, e, D, P, q, hCW, hCO, hCfix, heO, hDO, productD, numberE,
    hPW, hPO, hqW, hqO, productP, numberQ, hPfix, hqfix, sub, decode, common⟩

/-- 共同编号生产者的实际证明消费者：恢复 `W` 中的短扩张子标签图。 -/
theoremₛ js_cover_owner_short_extender_shared_graph_l
    {ω μ K' W S K O R F H T f g c d j χ χ' β A b : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' W S)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W S) (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d O R)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W O j) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W j χ χ')
    (hμχ : M.mem μ χ) (hβχ : M.mem β χ)
    (hAW : M.mem A W) (power : Source_d W μ A) (hbW : M.mem b W)
    (number : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) b β A) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) b β A)
    (hωμ : M.MemberSubset ω μ)
    (hFO : M.mem F O) (hHO : M.mem H O) (hTO : M.mem T O)
    (hfO : M.mem f O) (hgO : M.mem g O)
    (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f H μ) (hfi : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) f)
    (hg : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g T μ) (hgi : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) g) :
    ∃ Γ P C q, M.mem Γ W ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) Γ ∧
      (∀ z, M.mem z Γ ↔ M.mem z P ∧ ∃ r, M.mem r C ∧ Rd_entry_d z r q) ∧
      (∀ α, M.mem α μ → ∃ S, M.mem S W ∧ M.MemberSubset S μ ∧
        ∀ β', M.mem β' μ →
          (M.mem β' S ↔ ∃ z, KPair_d M z α β' ∧ M.mem z Γ)) ∧
      ∀ p t, M.mem p H → M.mem t T →
        ((∃ U, Rd_entry_d p U F ∧ M.mem t U) ↔
          ∃ α β z, Rd_entry_d p α f ∧ Rd_entry_d t β g ∧
            KPair_d M z α β ∧ M.mem z Γ) := by
  obtain_dep ⟨C, e, D, P, q, hCW, hCO, hCfix, heO, hDO, productD, numberE,
    hPW, hPO, hqW, hqO, productP, numberQ, hPfix, hqfix, sub, decode, common⟩ :=
    js_cover_owner_short_extender_shared_numbering_l Z owner root rootModel ownerModel compare critical
      hμχ hβχ hAW power hbW number onto hωμ hFO hHO hTO hfO hgO hf hfi hg hgi
  obtain_dep ⟨Γ, hΓW, rel, rows, sections, equations⟩ :=
    js_cover_owner_short_extender_code_decode_l Z root hCW hqW hPW productP numberQ
      productD numberE hf hfi hg hgi decode common
  exact ⟨Γ, P, C, q, hΓW, rel, rows, sections, equations⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
