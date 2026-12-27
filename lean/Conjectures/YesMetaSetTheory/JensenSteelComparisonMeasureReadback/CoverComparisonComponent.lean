import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply

/-! # 原超幂分量在比较分支上的读回

Jensen–Steel 5.6 的两个比较分支。恒等代表在原坍塌中的值就是原支撑。
由常值代表和源内 Łoś，原分量测度一个集合当且仅当该支撑属于集合的实际像。
在固定此支撑的后续分支上，此读法保留。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 同一原分量的测度从实际超幂图读出，且原支撑属于整个有限幂的像。 -/
private theoremₛ js_cover_ultra_component_l
    {ω κ K L X R F c d Y S j n a D U B B' D' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ K X R) (family : Em_source_d ω κ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ L X F) (atoms : Ea_atoms_d ω κ L F)
    (normal : En_source_d ω κ L X F) (oκ : M.IsOrdinal κ) (oL : M.IsOrdinal L)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ L F c d j)
    (hn : M.mem n ω) (support : Fn0_d n L a)
    (injective : ∀ i k x, Rd_entry_d i x a → Rd_entry_d k x a → i = k)
    (space : Ep_space_d κ n D) (component : Rd_entry_d a U F)
    (sub : M.MemberSubset B D) (image : Rd_entry_d B B' j) (spaceImage : Rd_entry_d D D' j) :
    M.mem a D' ∧ (M.mem B U ↔ M.mem a B') := by
  have ty := ultra.transitive_l (ZFC.models_zf_l V) my.1
  obtain_dep ⟨X₀, R₀, Y₀, S₀, J, O, Jcodes, A, p, T, W, q, b, C, E, i, e,
    mx₀, my₀, system, limit, model, collapse, bij, he, _, constants, hj, comp⟩ := ultra
  obtain_dep ⟨sameX, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) mx₀.1 mx.1
  obtain_dep ⟨sameY, sameS⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) my₀.1 my.1
  subst X₀ R₀ Y₀ S₀
  have fixed := (ep_seed_collapse_l (ZFC.models_zf_l V) source oκ.transitive oL.transitive family coherent atoms normal
    system limit collapse (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) bij.1.1)).2
  have aJ := (system.indices a).mpr ⟨n, hn, support, injective⟩
  obtain_dep ⟨c₀, sourceCode⟩ := source.code
  have nX := source.transitive ω source.omega_mem n hn
  have DX := source.space_mem_l (ZFC.models_zf_l V) hn space
  obtain_dep ⟨r, _, fr, rRows⟩ := sc_identity_l (ZFC.models_zf_l V) source.omega source.transitive sourceCode source.theory nX
  obtain_dep ⟨g, gX, fg, gRows⟩ := sc_identity_l (ZFC.models_zf_l V) source.omega source.transitive sourceCode source.theory DX
  have compose {P s : M.Domain} (fs : Fn0_d n P s) : Cp0_d n n P r s s := ⟨fs, fun k hk => by
    obtain_dep ⟨x, hx, kx⟩ := fs.2.1 k hk
    exact ⟨k, hk, x, hx, (rRows k k).mpr ⟨hk, rfl⟩, kx, kx⟩⟩
  have seed : Ep_value_d q e a g a := ep_tuple_value_l V source family coherent system limit model ty my he fixed
    aJ hn hn support fr (compose support) space space gX fg (fun s t st =>
      ((gRows s t).mp st).2 ▸ compose ((space s).mp (fg.bound_l st).1))
  have filter := family.at_l (ZFC.models_zf_l V).1 component support space
  have read {B B' : M.Domain} (subB : M.MemberSubset B D) (BB' : Rd_entry_d B B' j) :
      M.mem B U ↔ M.mem a B' := by
    have BX := hj.1.1.input_mem_of_pairMember BB'
    obtain_dep ⟨k, _, fk, constant, value⟩ :=
      ep_value_constant_l (ZFC.models_zf_l V) source family system limit constants comp hn aJ support space BX BB'
    let φ : Formula 1 2 := .mem (.bound 1) .newest
    let env (x y : M.Domain) : Env M 2 := ⟨Fin.cases y (fun _ => x), fun _ => x⟩
    have sat x y : Formula.satisfies (env x y) φ ↔ M.mem x y := Formula.satisfies_mem_iff ..
    have los := ep_delta_value_l V source family coherent system limit model ty my he aJ support space component (k := 2)
      φ (by exact ⟨rfl, rfl⟩) (.mem ..) (Fin.cases k (fun _ => g)) (env a B')
      (Fin.cases value (fun _ => seed))
    constructor
    · intro member
      apply (sat a B').mp (los.mpr ⟨B, BX, member, subB, ?_⟩)
      intro s hs η rows
      have sameB := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fk).1.2 s (η.bound 0) B (rows 0) (constant s (subB s hs))
      have sameS := ((gRows s (η.bound 1)).mp (rows 1)).2
      apply (Formula.satisfies_mem_iff ..).mpr
      change M.mem (η.bound 1) (η.bound 0)
      rw [sameB, ← sameS]
      exact hs
    · intro member
      obtain_dep ⟨P, _, large, subP, point⟩ := los.mp ((sat a B').mpr member)
      apply filter.upward P B large BX subB
      intro s hs
      have hsD := subP s hs
      exact (sat s B).mp (point s hs (env s B) (Fin.cases (constant s hsD)
        (fun _ => (gRows s s).mpr ⟨hsD, rfl⟩)))
  exact ⟨(read (fun _ hs => hs) spaceImage).mp filter.base.top, read sub image⟩

/-- 原比较腿由指定良基扩张子超幂及其原尾图构成。 -/
noncomputable def Js_cover_measure_leg_d (ω κ X c Y d j L F t : M.Domain) : Prop :=
  ∃ c₀ Y₀ S₀ e,
    M.IsOrdinal L ∧ Em_source_d ω κ L X F ∧ Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ L X F ∧
    Ea_atoms_d ω κ L F ∧ En_source_d ω κ L X F ∧ Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c₀ Y₀ S₀ ∧
    It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ L F c c₀ e ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c₀ d Y₀ Y t ∧ It_comp_d e t j

/-- 原比较腿的终点图，由首用超幂和原尾图的合成唯一性给出。 -/
theoremₛ Js_cover_measure_leg_d.elementary_l
    {ω κ X R c Y d j L F t : M.Domain} (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (leg : Js_cover_measure_leg_d V ω κ X c Y d j L F t) : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c d X Y j := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, middle, ultra, tail, comp⟩ := leg
  obtain_dep ⟨j₀, elementary, original⟩ := it_comp_elementary_l (ZFC.models_zf_l V) (ultra.elementary_l (ZFC.models_zf_l V) mx.1 middle.1) tail
  exact original.unique_l (ZFC.models_zf_l V).1 comp ▸ elementary

/-- 从原分量及尾图在同一条终点比较腿上读支撑和测度。 -/
theoremₛ Js_cover_measure_leg_d.read_l
    {ω κ K X R c Y S d j L F t n D a U B B' D' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω κ K X R) (oκ : M.IsOrdinal κ)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S)
    (leg : Js_cover_measure_leg_d V ω κ X c Y d j L F t)
    (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (ha : Fn0_d n L a) (inj : ∀ i k x, Rd_entry_d i x a → Rd_entry_d k x a → i = k)
    (row : Rd_entry_d a U F) (fixed : Rd_entry_d a a t)
    (sub : M.MemberSubset B D) (image : Rd_entry_d B B' j) (spaceImage : Rd_entry_d D D' j) :
    M.mem a D' ∧ (M.mem B U ↔ M.mem a B') := by
  obtain_dep ⟨c₀, Y₀, S₀, e, oL, family, coherent, atoms, normal, middle, ultra, tail, comp⟩ := leg
  obtain_dep ⟨b, eb, tb⟩ := (comp.2 B B').mp image
  obtain_dep ⟨d₀, ed, td⟩ := (comp.2 D D').mp spaceImage
  obtain ⟨seed, measured⟩ := js_cover_ultra_component_l V source family coherent atoms normal oκ oL mx middle
    ultra hn ha inj space row sub eb ed
  exact ⟨(Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) source.omega middle my tail fixed td).mp seed,
    measured.trans (Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) source.omega middle my tail fixed tb)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
