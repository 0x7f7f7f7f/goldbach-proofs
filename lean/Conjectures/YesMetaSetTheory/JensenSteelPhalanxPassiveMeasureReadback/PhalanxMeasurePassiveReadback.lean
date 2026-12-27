import YesMetaZFC.SetTheory.LargeCardinal.Extender.TreeBranch
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFibers

/-! # 原被动截表中的测度分量图

Steel 的原序列谓词以 `(ν,z)` 记录某个扩张子的成员。若原被动截表
已经属于共同层，可在其中从 `(ν,(a,T))` 分离关系 `T ∈ Fₐ`。
所有原分量都含整个测试空间，所以纤维的指标集恰好是原分量图的定义域。
取实际纤维图恢复同一个 `F`，再用共同层迹与有限幂相合读回总性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

variable (ext : Extensional M) in
private set_predicate Js_native_measure_transpose_d / js_native_measure_transpose_m
    (ν E U D q) in M using ext :=
  ⟪∃ r ∈ U, ∃ a ∈ D, ∃ T ∈ D, rd_entry0_sat_l(ν, r, E) ∧
    kpair0_sat_l(r, a, T) ∧ kpair0_sat_l(q, T, a)⟫

private theoremₛ js_native_measure_transpose_delta_l {d} (ν E U D q : Term d) :
    (js_native_measure_transpose_m ν E U D q).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _
    (.conj (rd_entry0_delta_l ..) (.conj (kpair0_delta_l ..) (kpair0_delta_l ..)))))

/-- 从共同层中的实际被动截表读回同一个扩张子分量图。
    截表的关系读法在原索引处保留每个有限支撑及其全部测量测试。 -/
theoremₛ js_phalanx_measure_passive_graph_l
    {ω κ ℓ P τ C E ν F Y : M.Domain} (hw : M.IsOmega ω)
    (oτ : M.IsOrdinal τ) (lev : Ja_value_d P τ C) (eC : M.mem E C)
    (rel : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) F) (family : Em_source_d ω κ ℓ Y F)
    (native : ∀ a T, (∃ r, Rd_entry_d ν r E ∧ KPair_d M r a T) ↔
      ∃ U, Rd_entry_d a U F ∧ M.mem T U) :
    M.mem ν C ∧ M.mem F C := by
  let Kpi := ZF.models_kpi_l Z
  have tr := ja_value_trans_l Kpi lev
  have closed := (ja_value_closed_l Kpi oτ lev).1
  have inhabited a U (edge : Rd_entry_d a U F) : ∃ T, M.mem T U := by
    obtain_dep ⟨_, D, _, _, _, ultra⟩ := family.measure a U edge
    exact ⟨D, ultra.base.top⟩
  obtain_dep ⟨z, hz, zw⟩ := hw.1.1
  obtain_dep ⟨U₀, zU⟩ := family.total z z zw
    (fn0_of_function_l (ZF.modelsKP Z) (YesMetaZFC.SetTheory.Descriptive.ds_empty_fun_l (kp_pair_l (ZF.modelsKP Z)) hz))
  obtain_dep ⟨T₀, tU⟩ := inhabited z U₀ zU
  obtain_dep ⟨r₀, nr, _⟩ := (native z T₀).mpr ⟨U₀, zU, tU⟩
  have νC := (rd_entry_transitive_l tr eC nr).1
  obtain_dep ⟨E₁, e₁C, un₁⟩ := closed.exists_l (ZF.modelsKP Z) .union eC eC eC
  obtain_dep ⟨E₂, e₂C, un₂⟩ := closed.exists_l (ZF.modelsKP Z) .union e₁C e₁C e₁C
  obtain_dep ⟨E₃, e₃C, un₃⟩ := closed.exists_l (ZF.modelsKP Z) .union e₂C e₂C e₂C
  obtain_dep ⟨D, dC, un₄⟩ := closed.exists_l (ZF.modelsKP Z) .union e₃C e₃C e₃C
  obtain_dep ⟨V, vC, square⟩ := closed.exists_l (ZF.modelsKP Z) .prod dC dC dC
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ js_native_measure_transpose_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ js_native_measure_transpose_delta_l .. }
  let ρ : Env M 4 := ⟨Fin.cases ν (Fin.cases E (Fin.cases E₂ (fun _ => D))), fun _ => ν⟩
  have sat q : φ.toUnarySchema.denote ρ q ↔ Js_native_measure_transpose_d ν E E₂ D q := by
    simp only [φ, schema_read, js_native_measure_transpose_sat_l Z.1]
    rfl
  obtain_dep ⟨R, rC, cut⟩ := ja_separation_l Z oτ lev vC φ ρ
    (Fin.cases νC (Fin.cases eC (Fin.cases e₂C (fun _ => dC))))
  have read a T : Rd_entry_d T a R ↔ ∃ U, Rd_entry_d a U F ∧ M.mem T U := by
    constructor
    · rintro ⟨q, tag, qR⟩
      obtain_dep ⟨r, _, b, _, S, _, nr, rbs, qsb⟩ := (sat q).mp ((cut q).mp qR).2
      obtain ⟨sameT, sameA⟩ := kpair_injective_l M tag qsb
      exact (native a T).mp ⟨r, nr, sameA.symm ▸ sameT.symm ▸ rbs⟩
    · intro hit
      obtain_dep ⟨r, nr, tag⟩ := (native a T).mpr hit
      have rE₂ := (rd_entry_bound_l un₁ un₂ nr).2
      have coords := rd_entry_bound_l un₃ un₄ (show Rd_entry_d a T E₂ from ⟨r, tag, rE₂⟩)
      obtain_dep ⟨q, pair⟩ := ((kp_pair_l (ZF.modelsKP Z))).total T a
      exact ⟨q, pair, (cut q).mpr ⟨(square q).mpr ⟨T, a, coords.2, coords.1, pair⟩,
        (sat q).mpr ⟨r, rE₂, a, coords.1, T, coords.2, nr, tag, pair⟩⟩⟩
  obtain_dep ⟨S, sC, range⟩ := closed.exists_l (ZF.modelsKP Z) .range rC rC rC
  obtain_dep ⟨G, gC, fn, fibers⟩ := ja_fiber_graph_l Z oτ lev sC rC
  have forward a U (edge : Rd_entry_d a U F) : Rd_entry_d a U G := by
    obtain_dep ⟨T, tU⟩ := inhabited a U edge
    refine (fibers a U).mpr ⟨(range a).mpr ⟨T, (read a T).mpr ⟨U, edge, tU⟩⟩, fun V => ?_⟩
    refine ⟨fun vU => (read a V).mpr ⟨U, edge, vU⟩, ?_⟩
    intro hit
    obtain_dep ⟨W, aw, vW⟩ := (read a V).mp hit
    exact family.function a W U aw edge ▸ vW
  have backward a U (edge : Rd_entry_d a U G) : Rd_entry_d a U F := by
    obtain_dep ⟨T, hit⟩ := (range a).mp ((fibers a U).mp edge).1
    obtain_dep ⟨W, aw, _⟩ := (read a T).mp hit
    have same := (fn0_function_l (ZF.modelsKP Z) fn).1.2 a W U (forward a W aw) edge
    exact same ▸ aw
  have eq : F = G := by
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pf
      obtain_dep ⟨a, U, tag⟩ := rel p pf
      obtain_dep ⟨q, pair, qG⟩ := forward a U ⟨p, tag, pf⟩
      exact kpair_unique_l M Z.1 pair tag ▸ qG
    · intro pg
      obtain_dep ⟨a, _, U, _, tag⟩ := fn.1 p pg
      obtain_dep ⟨q, pair, qF⟩ := backward a U ⟨p, tag, pg⟩
      exact kpair_unique_l M Z.1 pair tag ▸ qF
  exact ⟨νC, eq.symm ▸ gC⟩

/-- 原被动截表的读回交付原共同层中的分量图及同一个较晚序列行。
    随同一行的有限幂一致性，将原总扩张子施加到早节点。 -/
theoremₛ js_phalanx_measure_passive_total_l
    {ω κ ℓ P τ C E ν F Y X A row : M.Domain} (hw : M.IsOmega ω)
    (oτ : M.IsOrdinal τ) (lev : Ja_value_d P τ C) (eC : M.mem E C)
    (trace : ∀ p, M.mem p C → (M.mem p P ↔ M.mem p A))
    (κC : M.mem κ C) (rel : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) F) (family : Em_source_d ω κ ℓ Y F)
    (native : ∀ a T, (∃ r, Rd_entry_d ν r E ∧ KPair_d M r a T) ↔
      ∃ U, Rd_entry_d a U F ∧ M.mem T U)
    (rowP : M.mem row P) (tag : Rd_triple_d row ν κ F) (agree : Ea_agree_d ω κ X Y) :
    M.mem F C ∧ M.mem row C ∧ M.mem row A ∧ Em_source_d ω κ ℓ X F := by
  obtain ⟨νC, fC⟩ := js_phalanx_measure_passive_graph_l Z hw oτ lev eC rel family native
  have closed := (ja_value_closed_l (ZF.models_kpi_l Z) oτ lev).1
  have rowC := closed .triple ν κ F νC κC fC row (rd_triple_value_l Z.1 tag)
  have reverse : Ea_agree_d ω κ Y X := fun n D A hn space sub => (agree n D A hn space sub).symm
  exact ⟨fC, rowC, (trace row rowC).mp rowP, family.transfer_l reverse⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
