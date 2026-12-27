import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootShift.CoverEarlyRootRepresentative
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower

/-! # 提前根限制的测度与规范商原子判定

所属腿固定 κ 及其下方序数，因此固定原有限 κ 幂及其已有子集。
实际原子真值集沿所属腿保留同一测度判定。施加侧的根图则可以
移动 κ，限制后的代表在每个旧坐标上仍保持并反映同一原子。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 所属腿固定原有限幂中的所有点，故在搬运扩张子测度行时固定
    原模型中属于该幂的任意实际子集。 -/
theoremₛ js_cover_early_root_measure_l
    {ω κ K K' N R N' S c d σ L' F F' n D a a' U V A : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K N R) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' N' S)
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) c N R) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) d N' S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (fF : Rd_entry_d F F' σ) (aσ : Rd_entry_d a a' σ)
    (family' : Em_source_d ω κ L' N' F')
    (aU : Rd_entry_d a U F) (aV : Rd_entry_d a' V F')
    (aN : M.mem A N) (sub : M.MemberSubset A D) :
    Rd_entry_d A A σ ∧ (M.mem A U ↔ M.mem A V) := by
  obtain_dep ⟨E, _, dE⟩ := map.1.1.2.2 D (owner.space_mem_l Z hn space)
  have nextSpace := ep_space_map_l Z owner owner' mn mn' map κfixed hn space dE
  have same := Z.1.eq_of_same_members E D (fun x => (nextSpace x).trans (space x).symm)
  subst E
  obtain_dep ⟨B, _, aB⟩ := map.1.1.2.2 A aN
  have bsub := (map.subset_l Z owner.omega owner.transitive owner'.transitive mn mn' aB dE).mp sub
  have fixed : ∀ x, M.mem x D → Rd_entry_d x x σ :=
    fun x hx => js_cover_fixed_critical_tuple_l Z owner owner' mn mn' map κfixed low hn space (s := x) hx
  have same := Z.1.eq_of_same_members B A (fun x => by
    constructor
    · intro hx
      exact (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega mn mn' map (fixed x (bsub x hx)) aB).mpr hx
    · intro hx
      exact (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega mn mn' map (fixed x (sub x hx)) aB).mp hx)
  subst B
  have uN := (rd_entry_transitive_l owner.transitive (map.1.1.input_mem_of_pairMember fF) aU).2
  obtain_dep ⟨V', _, uV⟩ := map.1.1.2.2 U uN
  have u' := (map.entry_l Z owner.omega owner.transitive owner'.transitive mn mn' aσ uV fF).mp aU
  have same := family'.function a' V' V u' aV
  subst V'
  exact ⟨aB, Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega mn mn' map aB uV⟩

private def Js_early_root_point_d (equal : Bool) (X f g s : M.Domain) : Prop :=
  ∃ x, M.mem x X ∧ ∃ y, M.mem y X ∧ Rd_entry_d s x f ∧ Rd_entry_d s y g ∧
    (if equal then x = y else M.mem x y)

private theoremₛ js_cover_early_root_truth_set_l (equal : Bool) {ω κ K X R c D f g : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (dX : M.mem D X)
    (fX : M.mem f X) (gX : M.mem g X) (ff : Fn0_d D X f) (gg : Fn0_d D X g) :
    ∃ A, M.mem A X ∧ ∀ s, M.mem s A ↔ M.mem s D ∧ Js_early_root_point_d equal X f g s := by
  obtain_dep ⟨B, bX, bf⟩ := (source.algebra_l (ZF.modelsKP Z)).envelope_l fX
  obtain_dep ⟨C, cX, cg⟩ := (source.algebra_l (ZF.modelsKP Z)).envelope_l gX
  let env : Env M 4 := ⟨Fin.cases f (Fin.cases g (Fin.cases B (fun _ => C))), fun _ => D⟩
  let atom : Formula 1 7 := match equal with
    | false => .mem (.bound 1) .newest
    | true => Formula.extensionalEq (.bound 1) .newest
  have adelta : atom.IsDelta0 := by
    cases equal
    · exact .mem ..
    · exact .atom ..
  let psi : Delta0UnarySchema 4 := {
    code := closedₛ[by cases equal <;> simp -implicitDefEqProofs [atom, Definitional.Formula.FreeClosed]]
      Formula.existsMem (.bound 3) (Formula.existsMem (.bound 5)
        (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 3))
          (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) atom)))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) adelta))) }
  have readAtom s x y : Formula.satisfies (((env.push s).push x).push y) atom ↔
      (if equal then x = y else M.mem x y) := by
    cases equal
    · exact Formula.satisfies_mem_iff (((env.push s).push x).push y) (.bound 1) .newest
    · exact Formula.satisfies_extensionalEq_iff_eq Z.1 ..
  have read s : psi.toUnarySchema.denote env s ↔
      ∃ x, M.mem x B ∧ ∃ y, M.mem y C ∧ Rd_entry_d s x f ∧ Rd_entry_d s y g ∧
        (if equal then x = y else M.mem x y) := by
    simp only [schema_eval, psi, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1, readAtom] <;> rfl
  obtain_dep ⟨A, aX, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive mx source.theory
    psi.toUnarySchema psi.delta0 env (Fin.cases fX (Fin.cases gX (Fin.cases bX (fun _ => cX)))) dX
  refine ⟨A, aX, fun s => (spec s).trans (and_congr_right fun _ => (read s).trans ⟨?_, ?_⟩)⟩
  · rintro ⟨x, _, y, _, fx, gy, h⟩
    exact ⟨x, (ff.bound_l fx).2, y, (gg.bound_l gy).2, fx, gy, h⟩
  · rintro ⟨x, _, y, _, fx, gy, h⟩
    exact ⟨x, (bf s x fx).2, y, (cg s y gy).2, fx, gy, h⟩

private theoremₛ js_cover_early_root_pointcopy_l (equal : Bool)
    {ω κ κ' K K' X R Y S c d π n D f g f' g' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ') (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (ff : Fn0_d D X f) (gg : Fn0_d D X g)
    (fcopy : Js_early_root_rep_d π D Y f f') (gcopy : Js_early_root_rep_d π D Y g g') :
    ∀ s, M.mem s D → (Js_early_root_point_d equal X f g s ↔ Js_early_root_point_d equal Y f' g' s) := by
  have fv := fcopy.value_l Z source target mx my map crit hn space
  have gv := gcopy.value_l Z source target mx my map crit hn space
  have ff' := (fcopy.read_l Z target.transitive).2.1
  have gg' := (gcopy.read_l Z target.transitive).2.1
  intro s hs
  obtain_dep ⟨x, xX, sx⟩ := ff.2.1 s hs
  obtain_dep ⟨y, yX, sy⟩ := gg.2.1 s hs
  obtain_dep ⟨x', xY, xx⟩ := map.1.1.2.2 x xX
  obtain_dep ⟨y', yY, yy⟩ := map.1.1.2.2 y yX
  have sx' := (fv s x x' hs xx).mp sx
  have sy' := (gv s y y' hs yy).mp sy
  have atom : (if equal then x = y else M.mem x y) ↔
      (if equal then x' = y' else M.mem x' y') := by
    cases equal
    · exact Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mx my map xx yy
    · exact ⟨fun h => map.1.1.1.2 x x' y' xx (h.symm ▸ yy),
        fun h => map.1.2 x y y' (h ▸ xx) yy⟩
  constructor
  · rintro ⟨a, aX, b, bX, sa, sb, literal⟩
    have ea := ff.2.2 s hs a aX x xX sa sx
    have eb := gg.2.2 s hs b bX y yX sb sy
    exact ⟨x', xY, y', yY, sx', sy', atom.mp (ea ▸ eb ▸ literal)⟩
  · rintro ⟨a, aY, b, bY, sa, sb, literal⟩
    have ea := ff'.2.2 s hs a aY x' xY sa sx'
    have eb := gg'.2.2 s hs b bY y' yY sb sy'
    exact ⟨x, xX, y, yX, sx, sy, atom.mpr (ea ▸ eb ▸ literal)⟩

private theoremₛ js_cover_early_root_filter_l (equal : Bool) {D X U A f g : M.Domain}
    (ultra : Sf_ultra_d X D U) (aX : M.mem A X)
    (test : ∀ s, M.mem s A ↔ M.mem s D ∧ Js_early_root_point_d equal X f g s) :
    M.mem A U ↔ ∃ B, M.mem B U ∧ ∀ s, M.mem s B → Js_early_root_point_d equal X f g s := by
  refine ⟨fun h => ⟨A, h, fun s hs => ((test s).mp hs).2⟩, ?_⟩
  rintro ⟨B, hB, property⟩
  exact ultra.upward B A hB aX (fun s hs => ((test s).mp hs).1)
    (fun s hs => (test s).mpr ⟨ultra.base.bounds B hB s hs, property s hs⟩)

private theoremₛ js_cover_early_root_eq_l {X U f g : M.Domain} :
    (∃ B, M.mem B U ∧ ∀ s, M.mem s B → Js_early_root_point_d true X f g s) ↔ Rp_eq_d X U f g := by
  refine exists_congr fun B => and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun _ => ?_
  exact ⟨fun ⟨x, hx, y, _, sx, sy, eq⟩ => ⟨x, hx, sx, eq.symm ▸ sy⟩,
    fun ⟨x, hx, sx, sy⟩ => ⟨x, hx, x, hx, sx, sy, rfl⟩⟩

private theoremₛ js_cover_early_root_rel_l {X R U f g c : M.Domain} (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) :
    (∃ B, M.mem B U ∧ ∀ s, M.mem s B → Js_early_root_point_d false X f g s) ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R f g := by
  refine exists_congr fun B => and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun _ => ?_
  exact ⟨fun ⟨x, hx, y, hy, sx, sy, xy⟩ => ⟨x, hx, y, hy, sx, sy, (mx.2 x y).mpr ⟨hx, hy, xy⟩⟩,
    fun ⟨x, hx, y, hy, sx, sy, xy⟩ => ⟨x, hx, y, hy, sx, sy, ((mx.2 x y).mp xy).2.2⟩⟩

/-- 原子真值集和同一测度行给规范商的等同与关系保持。 -/
theoremₛ js_cover_early_root_atoms_l
    {ω κ κ' K K' K₀ K₁ X R Y S N T N' T' c d b b' π σ n D
      L' F F' a a' U V f g f' g' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (agree : Ea_agree_d ω κ X N) (agree' : Ea_agree_d ω κ Y N')
    (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (fF : Rd_entry_d F F' σ) (aσ : Rd_entry_d a a' σ) (family' : Em_source_d ω κ L' N' F')
    (aU : Rd_entry_d a U F) (aV : Rd_entry_d a' V F')
    (ultra : Sf_ultra_d X D U) (ultra' : Sf_ultra_d Y D V)
    (fX : M.mem f X) (gX : M.mem g X) (ff : Fn0_d D X f) (gg : Fn0_d D X g)
    (fcopy : Js_early_root_rep_d π D Y f f') (gcopy : Js_early_root_rep_d π D Y g g') :
    (Rp_eq_d X U f g ↔ Rp_eq_d Y V f' g') ∧ (Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R f g ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Y V S f' g') := by
  have compare (equal : Bool) :
      (∃ B, M.mem B U ∧ ∀ s, M.mem s B → Js_early_root_point_d equal X f g s) ↔
      ∃ B, M.mem B V ∧ ∀ s, M.mem s B → Js_early_root_point_d equal Y f' g' s := by
    obtain_dep ⟨A, aX, test⟩ := js_cover_early_root_truth_set_l Z equal source mx
      (source.space_mem_l Z hn space) fX gX ff gg
    have sub : M.MemberSubset A D := fun s hs => ((test s).mp hs).1
    have aN := (agree n D A hn space sub).mp aX
    obtain_dep ⟨fixed, compare⟩ := js_cover_early_root_measure_l Z owner owner' mn mn' map κfixed low
      hn space fF aσ family' aU aV aN sub
    have aY := (agree' n D A hn space sub).mpr (map.1.1.output_mem_of_pairMember fixed)
    have point := js_cover_early_root_pointcopy_l Z equal source target mx my root crit hn space ff gg fcopy gcopy
    have test' s := (test s).trans (and_congr_right fun hs => point s hs)
    exact (js_cover_early_root_filter_l equal ultra aX test).symm.trans
      (compare.trans (js_cover_early_root_filter_l equal ultra' aY test'))
  exact ⟨js_cover_early_root_eq_l.symm.trans ((compare true).trans js_cover_early_root_eq_l),
    (js_cover_early_root_rel_l Z mx).symm.trans ((compare false).trans (js_cover_early_root_rel_l Z my))⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
