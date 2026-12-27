import Conjectures.YesMetaSetTheory.JensenSteelComparisonExtenderOverlap.CoverComparisonComponent
import YesMetaZFC.SetTheory.LargeCardinal.Extender.UltraSupport

/-! # 原比较尾图固定共同支撑

在首用扩张子的实际良基超幂中，以原有限幂上的恒等函数表示支撑列。
若原尾图固定某截点以下的序数，就固定落在该截点以下的整张支撑列。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- The actual first ultrapower contains the seed as a finite function graph,
    and its natural length itself is available as an alphabet in that model. -/
private theoremₛ js_cover_ultra_support_mem_l
    {ω κ K L X R E c d Y S j n a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ K X R) (oκ : M.IsOrdinal κ) (oL : M.IsOrdinal L)
    (family : Em_source_d ω κ L X E) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ L X E)
    (atoms : Ea_atoms_d ω κ L E) (normal : En_source_d ω κ L X E)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ L E c d j)
    (hn : M.mem n ω) (ha : Fn0_d n L a)
    (injective : ∀ i k x, Rd_entry_d i x a → Rd_entry_d k x a → i = k) :
    M.mem L Y ∧ M.mem a Y := by
  have trans := ultra.transitive_l (ZFC.models_zf_l V) my.1
  obtain_dep ⟨X₀, R₀, Y₀, S₀, J, O, codes, A, p, T, W, q, b, C, B, i, e,
    mx₀, my₀, system, limit, model, collapse, bij, he, _, _, _, _⟩ := ultra
  obtain_dep ⟨sameX, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) mx₀.1 mx.1
  obtain_dep ⟨sameY, sameS⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) my₀.1 my.1
  subst X₀ R₀ Y₀ S₀
  have fixed := (ep_seed_collapse_l (ZFC.models_zf_l V) source oκ.transitive oL.transitive family coherent atoms normal
    system limit collapse (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) bij.1.1)).2
  have Lmem := ep_support_mem_l V source family coherent system limit model trans my he fixed oκ oL
  obtain_dep ⟨D, DX, space⟩ := source.space_l (ZFC.models_zf_l V) hn
  obtain_dep ⟨c₀, code⟩ := source.code
  have nX := source.transitive ω source.omega_mem n hn
  obtain_dep ⟨r, _, fr, rRows⟩ := sc_identity_l (ZFC.models_zf_l V) source.omega source.transitive code source.theory nX
  obtain_dep ⟨g, gX, fg, gRows⟩ := sc_identity_l (ZFC.models_zf_l V) source.omega source.transitive code source.theory DX
  have diagonal {P s : M.Domain} (fs : Fn0_d n P s) : Cp0_d n n P r s s := ⟨fs, fun k hk => by
    obtain_dep ⟨x, hx, kx⟩ := fs.2.1 k hk
    exact ⟨k, hk, x, hx, (rRows k k).mpr ⟨hk, rfl⟩, kx, kx⟩⟩
  have index := (system.indices a).mpr ⟨n, hn, ha, injective⟩
  have value : Ep_value_d q e a g a := ep_tuple_value_l V source family coherent system limit model trans my he
    fixed index hn hn ha fr (diagonal ha) space space gX fg (fun s t st =>
      ((gRows s t).mp st).2 ▸ diagonal ((space s).mp (fg.bound_l st).1))
  obtain_dep ⟨_, _, ea⟩ := value
  exact ⟨Lmem, ((fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) bij.1.1).bound_l ea).2⟩

/-- The required coordinate equation follows from the ordinal agreement of the
    original tail. The support belongs to the actual first ultrapower. -/
theoremₛ Js_cover_measure_leg_d.support_fixed_l
    {ω κ K X R c Y S d j L F t θ n a : M.Domain}
    (leg : Js_cover_measure_leg_d V ω κ X c Y d j L F t)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ K X R) (oκ : M.IsOrdinal κ)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S) (ty : M.TransitiveSet Y)
    (below : M.MemberSubset θ L) (fixed : ∀ x, M.mem x θ → Rd_entry_d x x t)
    (hn : M.mem n ω) (ha : Fn0_d n θ a)
    (injective : ∀ i k x, Rd_entry_d i x a → Rd_entry_d k x a → i = k) :
    Rd_entry_d a a t := by
  obtain_dep ⟨c₀, Y₀, S₀, e, oL, family, coherent, atoms, normal, middle, ultra, tail, _⟩ := leg
  have trans := ultra.transitive_l (ZFC.models_zf_l V) middle.1
  have first := ultra.elementary_l (ZFC.models_zf_l V) mx.1 middle.1
  have ωY₀ := first.1.1.output_mem_of_pairMember
    (first.omega_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) source.omega source.transitive trans mx middle source.omega_mem)
  have full := ha.mono_target_l below
  obtain_dep ⟨Lmem, amem⟩ := js_cover_ultra_support_mem_l V source oκ oL family coherent atoms normal
    mx middle ultra hn full injective
  have natural := tail.natural_l (ZFC.models_zf_l V) source.omega trans ty middle my ωY₀
  exact tail.fixed_function_l (ZFC.models_zf_l V) source.omega trans ty middle my (natural n hn)
    (fun i hi => natural i (source.omega.transitive (ZF.modelsKP (ZFC.models_zf_l V)) n hn i hi)) Lmem amem full
    (fun _ x ix => fixed x (ha.bound_l ix).2)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
