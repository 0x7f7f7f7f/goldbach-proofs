import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitSparseMaps
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimitRows
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax

/-! # 追加极限后的整张复制图

Jensen–Steel 5.16、MSS 3.17。把回拉所得的初等因子加在新的极限编号上。
旧边保留原交换方块，新边使用同一对实际入腿，极限的自环由稀疏图的
复合律确定。整张复制表可继续用于下一次树操作。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 自环从原稀疏表读出。初等单射的自复合等于本身，因此逐点固定。 -/
private theoremₛ js_cover_copy_diagonal_l
    {ω a α T Q G E A K N L D s d Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E A K N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (hs : M.mem s α) (row : Rd_entry_d s d Q) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S) :
    ∃ e, It_map_d G s s e ∧ ∀ x, M.mem x Y → Rd_entry_d x x e := by
  obtain_dep ⟨e, he⟩ := maps.available s s (tree.order.refl s hs) (by
    intro r sr rs different
    have sr' := (tree.order.forward s r sr).resolve_left (fun eq => different eq.symm)
    have rs' := (tree.order.forward r s rs).resolve_left different
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) s ((tree.order.ordinal.mem hs).transitive r rs' s sr')).elim)
  have em := maps.typed s s e d Y S d Y S he row row model model
  refine ⟨e, he, ?_⟩
  intro x hx
  obtain_dep ⟨y, hy, xy⟩ := em.1.1.2.2 x hx
  obtain_dep ⟨z, _, yz⟩ := em.1.1.2.2 y hy
  have xz := maps.commute s s s e e e he he he x y z xy yz
  have same := em.1.1.1.2 x z y xz xy
  have eq := em.1.2 x y y xy (same ▸ yz)
  rw [← eq] at xy
  exact xy

/-- 旧前缀全域与新增极限因子合为一张复制表。每条新原入腿的交换
    读取上方实际入腿；所有较早的复制图与交换方块原样沿用。 -/
theoremₛ js_cover_copy_append_limit_rows_l
    {ω a s T Q G E Applied Degree N L D α U Qu Gu Eu Au Ku Nu Lu Du
      Qnew Gnew F e P P' d Y S d' Y' S' j₀ : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (upperTree : Js_phalanx_tables_d Z a α U Qu Gu Eu Au Ku Nu Lu Du)
    (upperMaps : Js_phalanx_actual_maps_d Z ω a U Qu Gu Du)
    (next : M.SuccessorOf α s)
    (copy : Js_cover_copy_rows_d Z ω s Q G Qu Gu F)
    (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) s F)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (upperLiteral : ∀ i c, Rd_entry_d i c Qu → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (readQ : ∀ i c, Rd_entry_d i c Qnew ↔ Rd_entry_d i c Q ∨ i = s ∧ c = d)
    (readG : ∀ i j f, It_map_d Gnew i j f ↔ It_finish_d s G P e i j f)
    (readId : ∀ x y, Rd_entry_d x y e ↔ M.mem x Y ∧ x = y)
    (live : ∀ i f, Rd_entry_d i f P → ∃ v, Rd_entry_d i v P')
    (incoming : ∀ i v, Rd_entry_d i v P' ↔ M.mem i s ∧ It_map_d Gu i s v)
    (source : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (row : Rd_entry_d s d' Qu) (target : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (factor : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' j₀)
    (commute : ∀ i f u v x x' y y', Rd_entry_d i f P → Rd_entry_d i u F → Rd_entry_d i v P' →
      Rd_entry_d x y f → Rd_entry_d x x' u → Rd_entry_d x' y' v → Rd_entry_d y y' j₀) :
    ∃ Fnew, M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α Fnew ∧ Js_cover_copy_rows_d Z ω α Qnew Gnew Qu Gu Fnew ∧
      ∀ i p, Rd_entry_d i p Fnew ↔ Rd_entry_d i p F ∨ i = s ∧ p = j₀ := by
  have no : ¬ M.mem s s := KP.mem_irrefl_d (ZF.modelsKP Z) s
  have fresh p (h : Rd_entry_d s p F) : False := no ((domain s).mpr ⟨p, h⟩)
  obtain_dep ⟨Fnew, ff, readF⟩ := it_move_push_l (ZF.modelsKP Z) copy.function fresh (p := j₀)
  have atIndex i : M.mem i α ↔ M.mem i s ∨ i = s :=
    (next i).trans (or_congr Iff.rfl
      ⟨Z.1.eq_of_same_members i s, fun eq => eq ▸ fun _ => Iff.rfl⟩)
  have tipF := (readF s j₀).mpr (Or.inr ⟨rfl, rfl⟩)
  have oldF {i p} (hi : M.mem i s) (h : Rd_entry_d i p Fnew) : Rd_entry_d i p F :=
    ((readF i p).mp h).resolve_right (fun eq => no (eq.1 ▸ hi))
  have oldQ {i c} (hi : M.mem i s) (h : Rd_entry_d i c Qnew) : Rd_entry_d i c Q :=
    ((readQ i c).mp h).resolve_right (fun eq => no (eq.1 ▸ hi))
  have tipQ {c} (h : Rd_entry_d s c Qnew) : c = d :=
    (((readQ s c).mp h).resolve_left (fun old => no ((tree.model_domain s).mpr ⟨c, old⟩))).2
  have full : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α Fnew := by
    intro i
    constructor
    · intro hi
      rcases (atIndex i).mp hi with old | eq
      · obtain_dep ⟨p, hp⟩ := copy.total i old
        exact ⟨p, (readF i p).mpr (Or.inl hp)⟩
      · subst i
        exact ⟨j₀, tipF⟩
    · rintro ⟨p, hp⟩
      rcases (readF i p).mp hp with old | ⟨eq, _⟩
      · exact (atIndex i).mpr (Or.inl ((domain i).mpr ⟨p, old⟩))
      · exact (atIndex i).mpr (Or.inr eq)
  refine ⟨Fnew, full, ⟨ff, fun i => (full i).mp, ?_, ?_⟩, readF⟩
  · intro i p c X R c' X' R' ip ic ic' mx mx'
    rcases (readF i p).mp ip with old | ⟨eq, ep⟩
    · have hi := (domain i).mpr ⟨p, old⟩
      exact copy.typed i p c X R c' X' R' old (oldQ hi ic) ic' mx mx'
    · subst i p
      have ec := tipQ ic
      have ec' := upperTree.models.2 s c' d' ic' row
      subst c c'
      rw [(smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx source).1, (smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx' target).1]
      exact factor
  · intro i j f _ hj ij
    rcases (atIndex j).mp hj with oldJ | tipJ
    · have old := ((readG i j f).mp ij).resolve_right (fun h => no (h.1 ▸ oldJ))
      have oldI := (tree.order.bound i j (tree.map_order i j f old)).1
      obtain_dep ⟨g, hg, square⟩ := copy.square i j f oldI oldJ old
      exact ⟨g, hg, fun u v hu hv => square u v (oldF oldI hu) (oldF oldJ hv)⟩
    · subst j
      rcases (readG i s f).mp ij with old | ⟨_, diag | leg⟩
      · exact (no (tree.order.bound i s (tree.map_order i s f old)).2).elim
      · obtain ⟨eq, ef⟩ := diag
        subst i f
        obtain_dep ⟨g, hg, fixed⟩ :=
          js_cover_copy_diagonal_l Z upperTree upperMaps next.predecessor_mem row target
        refine ⟨g, hg, ?_⟩
        intro u v hu hv x x' y y' xx' xy yy'
        have eu := ff.2 s u j₀ hu tipF
        have ev := ff.2 s v j₀ hv tipF
        subst u v
        have exy := ((readId x y).mp xy).2
        subst y
        have ex' := factor.1.1.1.2 x x' y' xx' yy'
        subst y'
        exact fixed x' (factor.1.1.output_mem_of_pairMember xx')
      · obtain_dep ⟨g, hg⟩ := live i f leg
        obtain ⟨hi, edge⟩ := (incoming i g).mp hg
        refine ⟨g, edge, ?_⟩
        intro u v hu hv x x' y y' xx' xy yy'
        have ev := ff.2 s v j₀ hv tipF
        have oldU := oldF hi hu
        obtain_dep ⟨c, ic⟩ := (tree.model_domain i).mp hi
        obtain_dep ⟨X, R, mx, _⟩ := literal i c ic
        have iα := upperTree.order.ordinal.transitive s next.predecessor_mem i hi
        obtain_dep ⟨c', ic'⟩ := (upperTree.model_domain i).mp iα
        obtain_dep ⟨X', R', mx', _⟩ := upperLiteral i c' ic'
        have atStage := copy.typed i u c X R c' X' R' oldU ic ic' mx.1 mx'.1
        have upperLeg := upperMaps.typed i s g c' X' R' d' Y' S' edge ic' row mx'.1 target
        obtain_dep ⟨z, _, xz⟩ := upperLeg.1.1.2.2 x' (atStage.1.1.output_mem_of_pairMember xx')
        have yz := commute i f u g x x' y z leg oldU hg xy xx' xz
        have value : Rd_entry_d y y' j₀ := ev ▸ yy'
        have same := factor.1.1.1.2 y z y' yz value
        rw [same] at xz
        exact xz

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
