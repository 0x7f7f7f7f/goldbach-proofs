import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortFamilyAndUniqueGenerator.PhalanxMeasureShortNormal
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint

/-! # 同一回返测度的坐标等号、序和主分量

在源内分离坐标测试与原测度的逆像。严格尾集使两条坐标的原子判断和
替换后的判断一致。低于临界点的支撑逐点保持，因而其分量为主超滤。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
theoremₛ js_measure_patch_low_value_l {κ L n a x s i α : M.Domain}
    (support : Fn0_d n L a) (edge : Rd_entry_d i α a) (low : M.mem α κ)
    (patch : Js_measure_patch_d κ L n a x s) : Rd_entry_d i α s := by
  rcases patch i (support.bound_l edge).1 α (support.bound_l edge).2 edge with same | kept
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (same.1 ▸ low)).elim
  · exact kept.2

include Z in
theoremₛ js_measure_patch_top_value_l {κ L n a x s i : M.Domain}
    (support : Fn0_d n L a) (edge : Rd_entry_d i κ a)
    (patch : Js_measure_patch_d κ L n a x s) : Rd_entry_d i x s := by
  rcases patch i (support.bound_l edge).1 κ (support.bound_l edge).2 edge with same | kept
  · exact same.2
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ kept.1).elim

include Z in
private theoremₛ js_measure_patch_atom_l {κ L n a x s i j α β : M.Domain}
    (ord : M.IsOrdinal κ) (succ : M.SuccessorOf L κ) (hx : M.mem x κ)
    (support : Fn0_d n L a) (values : Fn0_d n κ s) (patch : Js_measure_patch_d κ L n a x s)
    (hi : Rd_entry_d i α a) (hj : Rd_entry_d j β a)
    (aboveα : M.mem α κ → M.mem α x) (aboveβ : M.mem β κ → M.mem β x) (b : Bool) :
    Ea_test_d b κ i j s ↔ if b then α = β else M.mem α β := by
  have below {y : M.Domain} (hy : M.mem y L) (neq : y ≠ κ) : M.mem y κ := by
    rcases (succ y).mp hy with low | same
    · exact low
    · exact (neq (Z.1.eq_of_same_members y κ same)).elim
  by_cases ha : α = κ
  · subst α
    have ix := js_measure_patch_top_value_l Z support hi patch
    by_cases hb : β = κ
    · subst β
      have test := ea_test_read_l b values ix (js_measure_patch_top_value_l Z support hj patch)
      cases b
      · exact test.trans ⟨fun h => (KP.mem_irrefl_d (ZF.modelsKP Z) x h).elim,
          fun h => (KP.mem_irrefl_d (ZF.modelsKP Z) κ h).elim⟩
      · exact test.trans ⟨fun _ => rfl, fun _ => rfl⟩
    · have hβ := below (support.bound_l hj).2 hb
      have βx := aboveβ hβ
      have test := ea_test_read_l b values ix (js_measure_patch_low_value_l Z support hj hβ patch)
      cases b
      · exact test.trans ⟨fun h => (KP.mem_irrefl_d (ZF.modelsKP Z) x ((ord.mem hx).transitive β βx x h)).elim,
          fun h => (KP.mem_irrefl_d (ZF.modelsKP Z) κ (ord.transitive β hβ κ h)).elim⟩
      · exact test.trans ⟨fun h => (KP.mem_irrefl_d (ZF.modelsKP Z) β (h ▸ βx)).elim, fun h => (hb h.symm).elim⟩
  · have hα := below (support.bound_l hi).2 ha
    have iα := js_measure_patch_low_value_l Z support hi hα patch
    by_cases hb : β = κ
    · subst β
      have αx := aboveα hα
      have test := ea_test_read_l b values iα (js_measure_patch_top_value_l Z support hj patch)
      cases b
      · exact test.trans ⟨fun _ => hα, fun _ => αx⟩
      · exact test.trans ⟨fun h => (KP.mem_irrefl_d (ZF.modelsKP Z) α (h.symm ▸ αx)).elim, fun h => (ha h).elim⟩
    · exact ea_test_read_l b values iα (js_measure_patch_low_value_l Z support hj
        (below (support.bound_l hj).2 hb) patch)

/-- 两个原坐标的等号和隶属，由同一个回返测度在源内严格判定。 -/
theoremₛ js_measure_short_atoms_l {ω κ K L X R U F : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (ord : M.IsOrdinal κ) (hL : M.mem L X)
    (succ : M.SuccessorOf L κ) (ultra : Sf_ultra_d X κ U)
    (tails : ∀ β, M.mem β κ → ∃ T, M.mem T U ∧ ∀ x, M.mem x T → M.mem β x)
    (rows : ∀ n a V D, M.mem n ω → Fn0_d n L a → Rd_entry_d a V F → Ep_space_d κ n D →
      Js_measure_component_d X κ L n a U D V) : Ea_atoms_d ω κ L F := by
  intro b n a V i j α β hn support haV hi hj
  obtain_dep ⟨c, model⟩ := source.code
  obtain_dep ⟨D, hDX, space⟩ := source.space_l Z hn
  have hκ := source.cardinal_mem
  have hnX := source.transitive ω source.omega_mem n hn
  have hnat t (ht : M.mem t n) := source.transitive ω source.omega_mem t
    (source.omega.transitive (ZF.modelsKP Z) n hn t ht)
  have haX := sc_finite_function_l (ZF.modelsKP Z) source.omega source.transitive (source.algebra_l (ZF.modelsKP Z)).pair
    (source.algebra_l (ZF.modelsKP Z)).union source.omega_mem (source.transitive L hL) hn support
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases i (fun _ => j)), fun _ => κ⟩
  let φ : UnarySchema 3 := { code := closedₛ ea_test_m b (.bound 1) (.bound 2) (.bound 3) .newest }
  obtain_dep ⟨A, hAX, aSpec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive model source.theory
    φ (by simp only [schema_read, φ]; exact ea_test_delta_l ..) ρ
    (Fin.cases hκ (Fin.cases (hnat i (support.bound_l hi).1) (fun _ => hnat j (support.bound_l hj).1))) hDX
  have aRead s : M.mem s A ↔ M.mem s D ∧ Ea_test_d b κ i j s :=
    (aSpec s).trans (and_congr_right fun _ => readₛ ea_test_sat_l Z.1 ..)
  let σ : Env M 5 := ⟨Fin.cases A (Fin.cases a (Fin.cases n (Fin.cases L (fun _ => κ)))), fun _ => κ⟩
  let ψ : UnarySchema 5 := {
    code := closedₛ js_measure_test_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨B, hBX, bSpec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive model source.theory
    ψ (by simp only [schema_read, ψ]; exact js_measure_test_delta_l ..) σ
    (Fin.cases hAX (Fin.cases haX (Fin.cases hnX (Fin.cases hL (fun _ => hκ))))) hκ
  have bRead x : M.mem x B ↔ M.mem x κ ∧ Js_measure_test_d κ L n a A x :=
    (bSpec x).trans (and_congr_right fun _ => readₛ js_measure_test_sat_l Z.1 ..)
  have bSub : M.MemberSubset B κ := fun x hx => ((bRead x).mp hx).1
  have component := rows n a V D hn support haV space A
  have large : M.mem A V ↔ M.mem B U := by
    refine ⟨?_, fun hB => component.mpr ⟨hAX, fun s hs => ((aRead s).mp hs).1, B, hB, bSub,
      fun x hx => (bRead x).trans (and_iff_right hx)⟩⟩
    rintro hA
    obtain_dep ⟨_, _, C, hC, sub, reads⟩ := component.mp hA
    have eq := Z.1.eq_of_same_members C B fun x => ⟨
      fun hx => (bRead x).mpr ⟨sub x hx, (reads x (sub x hx)).mp hx⟩,
      fun hx => (reads x (bSub x hx)).mpr ((bRead x).mp hx).2⟩
    exact eq ▸ hC
  have tail γ : ∃ T, M.mem T U ∧ ∀ x, M.mem x T → M.mem γ κ → M.mem γ x := by
    by_cases h : M.mem γ κ
    · obtain_dep ⟨T, hT, above⟩ := tails γ h
      exact ⟨T, hT, fun x hx _ => above x hx⟩
    · exact ⟨κ, ultra.base.top, fun _ _ low => (h low).elim⟩
  obtain_dep ⟨T, hT, farα⟩ := tail α
  obtain_dep ⟨S, hS, farβ⟩ := tail β
  obtain_dep ⟨W, hW, wT, wS⟩ := ultra.base.meet T S hT hS
  have agrees x (hx : M.mem x W) : M.mem x B ↔ if b then α = β else M.mem α β := by
    have hxκ := ultra.base.bounds W hW x hx
    have atom {s : M.Domain} (fn : Fn0_d n κ s) (patch : Js_measure_patch_d κ L n a x s) :=
      js_measure_patch_atom_l Z ord succ hxκ support fn patch hi hj
        (farα x (wT x hx)) (farβ x (wS x hx)) b
    constructor
    · intro h
      obtain_dep ⟨s, hs, fn, patch⟩ := ((bRead x).mp h).2
      exact (atom fn patch).mp ((aRead s).mp hs).2
    · intro h
      obtain_dep ⟨s, _, fn, patch⟩ := js_measure_patch_source_l Z source hκ hnX haX succ support hxκ
      exact (bRead x).mpr ⟨hxκ, s, (aRead s).mpr ⟨(space s).mpr fn, (atom fn patch).mpr h⟩, fn, patch⟩
  refine ⟨A, fun s => (aRead s).trans (and_congr (space s) Iff.rfl), large.trans ⟨?_, ?_⟩⟩
  · intro hB
    obtain_dep ⟨E, hE, eW, eB⟩ := ultra.base.meet W B hW hB
    obtain_dep ⟨x, hx⟩ := ultra.proper E hE
    exact (agrees x (eW x hx)).mp (eB x hx)
  · intro h
    exact ultra.upward W B hW hBX bSub (fun x hx => (agrees x hx).mpr h)

include Z in
/-- 低支撑的每次替换都读回原支撑，合法测试由原支撑的成员关系判定。 -/
theoremₛ js_measure_short_principal_read_l {X κ L n a U D V A : M.Domain}
    (succ : M.SuccessorOf L κ) (small : Fn0_d n κ a) (ultra : Sf_ultra_d X κ U)
    (component : Js_measure_component_d X κ L n a U D V)
    (hAX : M.mem A X) (sub : M.MemberSubset A D) : M.mem A V ↔ M.mem a A := by
  have support := small.mono_target_l (fun y hy => (succ y).mpr (Or.inl hy))
  have patch x : Js_measure_patch_d κ L n a x a := fun i hi y _ edge =>
    Or.inr ⟨(small.bound_l edge).2, edge⟩
  have read x : Js_measure_test_d κ L n a A x ↔ M.mem a A := by
    refine ⟨?_, fun ha => ⟨a, ha, small, patch x⟩⟩
    rintro ⟨t, ht, ft, pst⟩
    exact js_measure_patch_unique_l Z support ft small pst (patch x) ▸ ht
  constructor
  · intro h
    obtain_dep ⟨_, _, B, hB, bound, preimage⟩ := (component A).mp h
    obtain_dep ⟨x, hx⟩ := ultra.proper B hB
    exact (read x).mp ((preimage x (bound x hx)).mp hx)
  · intro ha
    exact (component A).mpr ⟨hAX, sub, κ, ultra.base.top, fun _ hx => hx,
      fun x hx => ⟨fun _ => (read x).mpr ha, fun _ => hx⟩⟩

/-- 同一分量图同时具有源内协调性、正规性、原子性和低支撑的主性。 -/
theoremₛ js_measure_short_family_seed_l {ω κ K L X R U P T B C : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (measure : Js_phalanx_normal_measure_d X κ U)
    (lim : M.IsLimitOrdinal κ) (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (hP : M.mem P X) (power : Source_d X κ P)
    (hT : M.mem T X) (finite : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω κ T)
    (hB : M.mem B X) (powers : Source_d X T B) (hC : M.mem C X) (families : Source_d X B C) :
    ∃ F, M.mem F X ∧ Em_source_d ω κ L X F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F ∧
      En_source_d ω κ L X F ∧ Ea_atoms_d ω κ L F ∧ Ep_positive_d ω κ X F := by
  obtain_dep ⟨F, hF, family, coherent, normal, rows⟩ := js_measure_short_family_normal_rows_l Z source
    measure lim hL succ hP power hT finite hB powers hC families
  obtain_dep ⟨ultra, _, tails⟩ := js_phalanx_short_ultrapower_normal_l Z source (X := X) (fun _ h => h)
    lim hP power measure
  refine ⟨F, hF, family, coherent, normal, js_measure_short_atoms_l Z source lim.1 hL succ ultra tails rows, ?_⟩
  intro n a V D A hn small space haV hAX sub haA
  have support := small.mono_target_l (fun y hy => (succ y).mpr (Or.inl hy))
  exact (js_measure_short_principal_read_l Z succ small ultra (rows n a V D hn support haV space) hAX sub).mpr haA

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
