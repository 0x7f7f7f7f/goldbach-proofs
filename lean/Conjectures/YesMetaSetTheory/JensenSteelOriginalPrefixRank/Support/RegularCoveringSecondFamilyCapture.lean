import Conjectures.YesMetaSetTheory.JensenSteelOriginalPrefixRank.Support.StackStationaryHull
import Conjectures.YesMetaSetTheory.JensenSteelOriginalPrefixRank.Support.RegularCoveringCofinalRows

/-! # Stacking 3.4 的第二族与共同早壳

第 76 轮的共尾捕获把第一族鼠码和标准参数送进同一个早壳坍塌域。这里
保留该捕获选出的两个共尾域，并把整个早壳加强到域中；第二族则沿原
`π_{αβ}` 的转移边逐点回读。两族不必有相同的指标，也不假设两个鼠相等。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable (C : M.Models ZFC)

variable (k : M.Models KP) in
set_predicate Stacking_regular_early_support_at_d /
    stacking_regular_early_support_at_m (ω G p x δ) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ E f T, Finite_d(ω, E) ∧ x ∈ E ∧ Fn0_d(E, ω, f) ∧
    (∀ z, z ∈ T ↔ z ∈ δ ∨ Formula.satisfies_extensionalEq_iff_eq(z, p)) ∧
    Fc_rows_d(ω, ω, G, T, E, f)⟫

/-- 第一族的有限支持证书与第二族的原转移读回在同一个早壳阶段会合。

`L` 与 `V` 仍是两个分别共尾的指标域；不把它们合并，也不使用鼠之间的
等式。结论的第一条加强是整壳 `U ⊆ X`，第二条给出第一族在 `Pα` 中的像，
第三条沿原来的 `fβ` 与 `kβ` 回读 `N_i` 和 `σ_i^{-1}(p)`，并在同一
`Pα` 中取得它们的像。 -/
theoremₛ stacking_regular_covering_two_family_early_capture_l
    {ω γ c T R seed B Q towerGraph β Xβ Pβ fβ kβ η lam ν rows F G
      allowed H hullValues leftParams N rightParams targetStack Stackβ param : M.Domain}
    (hw : M.IsOmega ω) (trT : M.TransitiveSet T) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T R)
    (oγ : M.IsOrdinal γ)
    (tower : Stacking_regular_covering_tower_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω γ c T R seed B Q towerGraph)
    (atβ : Rd_entry_d β Xβ towerGraph) (trPβ : M.TransitiveSet Pβ)
    (collapseβ : Mc_iso_d Xβ Pβ fβ)
    (reverseβ : ∀ x a, Rd_entry_d a x kβ ↔ Rd_entry_d x a fβ)
    (stackInSeed : M.mem targetStack seed) (stackβ : Rd_entry_d Stackβ targetStack kβ)
    (rowCf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) η lam) (stageCf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ν β)
    (different : ν ≠ η) (admissible : M.IsCofinalSubset allowed β)
    (rowFn : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F η)
    (rowRead : ∀ i A, Rd_entry_d i A F ↔ ∃ D, Rd_entry_d i D rows ∧ Rd_entry_d A D kβ)
    (height : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G η lam)
    (heightRead : ∀ i a, Rd_entry_d i a G ↔ M.mem i η ∧ ∃ A, Rd_entry_d i A F ∧ Ra_height_d a A)
    (hullFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) H β hullValues) (hullMono : Cc_increasing_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) H)
    (leftFn : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) leftParams η)
    (enters : ∀ i, M.mem i η → ∃ a U A p, M.mem a β ∧ Rd_entry_d a U H ∧
      Rd_entry_d i A F ∧ Rd_entry_d i p leftParams ∧ M.mem A U ∧ M.mem p U)
    (rightFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) N η Stackβ)
    (rightParamFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) rightParams η Stackβ)
    (hullSupport : ∀ a U, M.mem a allowed → Rd_entry_d a U H →
      ∃ skolem, ∀ x, M.mem x U →
        Stacking_regular_early_support_at_d (ZF.modelsKP (ZFC.models_zf_l C)) ω skolem param x a)
    (domainOrdinals : ∀ a X, M.mem a allowed → Rd_entry_d a X towerGraph →
      M.MemberSubset a X)
    (domainParam : ∀ a X, M.mem a allowed → Rd_entry_d a X towerGraph →
      M.mem param X)
    (domainClosed : ∀ a X skolem, M.mem a allowed → Rd_entry_d a X towerGraph →
      ∀ support assignment seeds, Fc_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω ω skolem seeds support assignment →
        (∀ z, M.mem z seeds → M.mem z X) →
        ∀ z, M.mem z support → M.mem z X) :
    ∃ a X U Pα fα kα Stackα transition L V selectedRows selectedHeights skolem,
      M.mem a β ∧ M.mem a allowed ∧ Rd_entry_d a X towerGraph ∧ Rd_entry_d a U H ∧
      M.TransitiveSet Pα ∧ Mc_iso_d X Pα fα ∧
      (∀ t x, Rd_entry_d x t kα ↔ Rd_entry_d t x fα) ∧
      Rd_entry_d Stackα targetStack kα ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) transition Stackα Stackβ ∧
      (∀ x y, Rd_entry_d x y transition ↔ M.mem x Stackα ∧
        ∃ t, M.mem t X ∧ Rd_entry_d x t kα ∧ Rd_entry_d y t kβ) ∧
      (∀ x x' y y', Rd_entry_d x y transition → Rd_entry_d x' y' transition →
        (M.mem x x' ↔ M.mem y y')) ∧
      M.IsCofinalSubset L η ∧ M.IsCofinalSubset V η ∧
      (∀ i A, Rd_entry_d i A selectedRows ↔ M.mem i L ∧ Rd_entry_d i A F) ∧
      (∀ i b, Rd_entry_d i b selectedHeights ↔ M.mem i L ∧ Rd_entry_d i b G) ∧
      M.MemberSubset U X ∧
      (∀ i A q, M.mem i L → Rd_entry_d i A selectedRows → Rd_entry_d i q leftParams →
        Stacking_regular_early_support_at_d (ZF.modelsKP (ZFC.models_zf_l C)) ω skolem param A a ∧
        Stacking_regular_early_support_at_d (ZF.modelsKP (ZFC.models_zf_l C)) ω skolem param q a ∧
        M.mem A U ∧ M.mem q U ∧ M.mem A X ∧ M.mem q X ∧
        ∃ x y, M.mem x Pα ∧ M.mem y Pα ∧
          Rd_entry_d A x fα ∧ Rd_entry_d q y fα) ∧
      (∀ i B r, M.mem i V → Rd_entry_d i B N → Rd_entry_d i r rightParams →
        ∃ t u x y, M.mem t X ∧ M.mem u X ∧
          Rd_entry_d t B fβ ∧ Rd_entry_d u r fβ ∧
          M.mem x Pα ∧ M.mem y Pα ∧
          Rd_entry_d t x fα ∧ Rd_entry_d u y fα ∧
          Rd_entry_d x B transition ∧ Rd_entry_d y r transition) ∧
      ∀ x, M.mem x lam → ∃ i A b D, Rd_entry_d i A selectedRows ∧
        Rd_entry_d i b selectedHeights ∧ M.mem x b ∧ Ra_height_d b A ∧
        Rd_entry_d i D rows ∧ Rd_entry_d A D kβ := by
  obtain ⟨a, X, U, Pα, fα, kα, Stackα, transition, L, V, selectedRows, selectedHeights,
    aβ, aAllowed, aX, aU, trPα, collapseα, reverseα, stackα, transitionInjective,
    transitionRead, transitionMember, cofL, cofV, rRows, rHeights, leftCapture,
    rightCapture, heightCapture⟩ :=
    stacking_regular_covering_cofinal_rows_l (C := C) hw trT dst oγ tower atβ
      trPβ collapseβ reverseβ stackInSeed stackβ rowCf stageCf different admissible rowFn
      rowRead height heightRead hullFn hullMono leftFn enters rightFn rightParamFn
  have collapseStackα := (reverseα targetStack Stackα).mp stackα
  have stackαPα : M.mem Stackα Pα := (collapseα.function.bound_l collapseStackα).2
  obtain ⟨skolem, supported⟩ := hullSupport a U aAllowed aU
  have hullSubset : M.MemberSubset U X := by
    intro x xU
    obtain ⟨support, assignment, seeds, _, xSupport, _, seedRead, rows⟩ := supported x xU
    apply domainClosed a X skolem aAllowed aX support assignment seeds rows ?_ x xSupport
    intro z zSeeds
    rcases (seedRead z).mp zSeeds with za | zp
    · exact domainOrdinals a X aAllowed aX z za
    · subst z
      exact domainParam a X aAllowed aX
  have leftCombined : ∀ i A q, M.mem i L → Rd_entry_d i A selectedRows →
      Rd_entry_d i q leftParams →
      Stacking_regular_early_support_at_d (ZF.modelsKP (ZFC.models_zf_l C)) ω skolem param A a ∧
      Stacking_regular_early_support_at_d (ZF.modelsKP (ZFC.models_zf_l C)) ω skolem param q a ∧
      M.mem A U ∧ M.mem q U ∧ M.mem A X ∧ M.mem q X ∧
      ∃ x y, M.mem x Pα ∧ M.mem y Pα ∧
        Rd_entry_d A x fα ∧ Rd_entry_d q y fα := by
    intro i A q iL iA iq
    obtain ⟨AU, qU⟩ := leftCapture i A q iA iq
    have AX := hullSubset A AU
    have qX := hullSubset q qU
    obtain ⟨x, xP, xA⟩ := collapseα.function.2.1 A AX
    obtain ⟨y, yP, yq⟩ := collapseα.function.2.1 q qX
    exact ⟨supported A AU, supported q qU, AU, qU, AX, qX, x, y, xP, yP, xA, yq⟩
  have rightCombined : ∀ i B r, M.mem i V → Rd_entry_d i B N →
      Rd_entry_d i r rightParams →
      ∃ t u x y, M.mem t X ∧ M.mem u X ∧
        Rd_entry_d t B fβ ∧ Rd_entry_d u r fβ ∧
        M.mem x Pα ∧ M.mem y Pα ∧
        Rd_entry_d t x fα ∧ Rd_entry_d u y fα ∧
        Rd_entry_d x B transition ∧ Rd_entry_d y r transition := by
    intro i B r iV iB ir
    obtain ⟨x, y, xB, yr⟩ := rightCapture i B r iV iB ir
    obtain ⟨xStackα, t, tX, xt, Bt⟩ := (transitionRead x B).mp xB
    obtain ⟨yStackα, u, uX, yu, ru⟩ := (transitionRead y r).mp yr
    have xPα : M.mem x Pα := trPα Stackα stackαPα x xStackα
    have yPα : M.mem y Pα := trPα Stackα stackαPα y yStackα
    exact ⟨t, u, x, y, tX, uX, (reverseβ t B).mp Bt, (reverseβ u r).mp ru,
      xPα, yPα, (reverseα t x).mp xt, (reverseα u y).mp yu, xB, yr⟩
  refine ⟨a, X, U, Pα, fα, kα, Stackα, transition, L, V, selectedRows, selectedHeights,
    skolem, aβ, aAllowed, aX, aU, trPα, collapseα, reverseα, stackα,
    transitionInjective, transitionRead, transitionMember, cofL, cofV, rRows, rHeights,
    hullSubset, leftCombined, rightCombined, heightCapture⟩

/-- 供 Stacking 3.4 后半段直接消费的值域边：整个早壳进入原 `π_{αβ}` 的域，
    第二族及其标准参数沿原 `fβ` 回读，而两个共尾指标域仍分别保留。
    这是重构 `Q_α^β / Pβ` 比较时所需的早壳到原值域包含边。 -/
theoremₛ stacking_regular_covering_two_family_range_edge_l
    {ω γ c T R seed B Q towerGraph β Xβ Pβ fβ kβ η lam ν rows F G
      allowed H hullValues leftParams N rightParams targetStack Stackβ param : M.Domain}
    (hw : M.IsOmega ω) (trT : M.TransitiveSet T) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T R)
    (oγ : M.IsOrdinal γ)
    (tower : Stacking_regular_covering_tower_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω γ c T R seed B Q towerGraph)
    (atβ : Rd_entry_d β Xβ towerGraph) (trPβ : M.TransitiveSet Pβ)
    (collapseβ : Mc_iso_d Xβ Pβ fβ)
    (reverseβ : ∀ x a, Rd_entry_d a x kβ ↔ Rd_entry_d x a fβ)
    (stackInSeed : M.mem targetStack seed) (stackβ : Rd_entry_d Stackβ targetStack kβ)
    (rowCf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) η lam) (stageCf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ν β)
    (different : ν ≠ η) (admissible : M.IsCofinalSubset allowed β)
    (rowFn : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F η)
    (rowRead : ∀ i A, Rd_entry_d i A F ↔ ∃ D, Rd_entry_d i D rows ∧ Rd_entry_d A D kβ)
    (height : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) G η lam)
    (heightRead : ∀ i a, Rd_entry_d i a G ↔ M.mem i η ∧ ∃ A, Rd_entry_d i A F ∧ Ra_height_d a A)
    (hullFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) H β hullValues) (hullMono : Cc_increasing_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) H)
    (leftFn : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) leftParams η)
    (enters : ∀ i, M.mem i η → ∃ a U A p, M.mem a β ∧ Rd_entry_d a U H ∧
      Rd_entry_d i A F ∧ Rd_entry_d i p leftParams ∧ M.mem A U ∧ M.mem p U)
    (rightFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) N η Stackβ)
    (rightParamFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) rightParams η Stackβ)
    (hullSupport : ∀ a U, M.mem a allowed → Rd_entry_d a U H →
      ∃ skolem, ∀ x, M.mem x U →
        Stacking_regular_early_support_at_d (ZF.modelsKP (ZFC.models_zf_l C)) ω skolem param x a)
    (domainOrdinals : ∀ a X, M.mem a allowed → Rd_entry_d a X towerGraph →
      M.MemberSubset a X)
    (domainParam : ∀ a X, M.mem a allowed → Rd_entry_d a X towerGraph →
      M.mem param X)
    (domainClosed : ∀ a X skolem, M.mem a allowed → Rd_entry_d a X towerGraph →
      ∀ support assignment seeds, Fc_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω ω skolem seeds support assignment →
        (∀ z, M.mem z seeds → M.mem z X) →
        ∀ z, M.mem z support → M.mem z X) :
    ∃ a X U L V selectedRows selectedHeights restriction,
      M.mem a β ∧ M.mem a allowed ∧ Rd_entry_d a X towerGraph ∧ Rd_entry_d a U H ∧
      M.IsCofinalSubset L η ∧ M.IsCofinalSubset V η ∧
      (∀ i A, Rd_entry_d i A selectedRows ↔ M.mem i L ∧ Rd_entry_d i A F) ∧
      (∀ i b, Rd_entry_d i b selectedHeights ↔ M.mem i L ∧ Rd_entry_d i b G) ∧
      M.MemberSubset U X ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) restriction U Pβ ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) restriction fβ U ∧
      (∀ x y t v, Rd_entry_d x t restriction → Rd_entry_d y v restriction →
        (M.mem x y ↔ M.mem t v)) ∧
      (∀ x, M.mem x U → M.mem x lam → ∃ t, M.mem t Pβ ∧ Rd_entry_d x t fβ) ∧
      (∀ i B r, M.mem i V → Rd_entry_d i B N → Rd_entry_d i r rightParams →
        ∃ t u, M.mem t X ∧ M.mem u X ∧
          Rd_entry_d t B fβ ∧ Rd_entry_d u r fβ) ∧
      ∀ x, M.mem x lam → ∃ i A b D, Rd_entry_d i A selectedRows ∧
        Rd_entry_d i b selectedHeights ∧ M.mem x b ∧ Ra_height_d b A ∧
        Rd_entry_d i D rows ∧ Rd_entry_d A D kβ := by
  obtain ⟨a, X, U, Pα, fα, kα, Stackα, transition, L, V, selectedRows, selectedHeights,
    skolem, aβ, aAllowed, aX, aU, trPα, collapseα, reverseα, stackα, transitionInjective,
    transitionRead, transitionMember, cofL, cofV, rRows, rHeights, hullSubset, leftCombined,
    rightCombined, heightCapture⟩ :=
    stacking_regular_covering_two_family_early_capture_l (C := C) hw trT dst oγ tower atβ
      trPβ collapseβ reverseβ stackInSeed stackβ rowCf stageCf different admissible rowFn
      rowRead height heightRead hullFn hullMono leftFn enters rightFn rightParamFn hullSupport
      domainOrdinals domainParam domainClosed
  have subXβ : M.MemberSubset X Xβ := tower.increasing a β X Xβ aβ aX atβ
  have Uβ : M.MemberSubset U Xβ := fun x hx => subXβ x (hullSubset x hx)
  obtainₛ restriction, read := ⟪fβ ↾ U⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C)))
  have fn := read.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l C)) collapseβ.function) Uβ
  have inj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) restriction U Pβ :=
    ⟨fn, fun x y t xt yt => collapseβ.injective x y t
      ((read.2 x t).mp xt).2 ((read.2 y t).mp yt).2⟩
  have member x y t v (xt : Rd_entry_d x t restriction) (yv : Rd_entry_d y v restriction) :
      M.mem x y ↔ M.mem t v :=
    collapseβ.member x y t v ((read.2 x t).mp xt).2 ((read.2 y v).mp yv).2
  have hullOrdinal : ∀ x, M.mem x U → M.mem x lam →
      ∃ t, M.mem t Pβ ∧ Rd_entry_d x t fβ := by
    intro x xU _
    obtain ⟨t, tP, xt⟩ := fn.2.2 x xU
    exact ⟨t, tP, ((read.2 x t).mp xt).2⟩
  have rightRange : ∀ i B r, M.mem i V → Rd_entry_d i B N →
      Rd_entry_d i r rightParams →
      ∃ t u, M.mem t X ∧ M.mem u X ∧
        Rd_entry_d t B fβ ∧ Rd_entry_d u r fβ := by
    intro i B r iV iB ir
    obtain ⟨t, u, x, y, tX, uX, tB, ur, _, _, _, _, _, _⟩ :=
      rightCombined i B r iV iB ir
    exact ⟨t, u, tX, uX, tB, ur⟩
  exact ⟨a, X, U, L, V, selectedRows, selectedHeights, restriction, aβ, aAllowed, aX, aU,
    cofL, cofV, rRows, rHeights, hullSubset, inj, read, member, hullOrdinal, rightRange, heightCapture⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
