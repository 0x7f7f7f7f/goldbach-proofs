import Conjectures.YesMetaSetTheory.JensenSteelLastRootComparison.CoverComparisonExchangeCritical
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit

/-! # Fixed exchange intervals after an active phalanx successor

An incoming leg to a later limit can begin before the designated source
of the tail. Move its representative to that source along the original
branch. The earliest-predecessor rule then propagates the exchange bound
from any earlier row through both successor and limit stages.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_exchange_tail_fixed_d / js_exchange_tail_fixed_m (r G bound s) in M :=
  ⟪∀ f, It_map_d(G, r, s, f) → ∀ x ∈ bound, Rd_entry_d(x, x, f)⟫

private set_predicate Js_exchange_tail_point_d / js_exchange_tail_point_m (bound f x) in M :=
  ⟪x ∈ bound → ∀ y, Rd_entry_d(x, y, f) → esp_eq(y, x)⟫

private theoremₛ js_exchange_tail_prefix_map_l
    {ω a β T Q G E A Degrees N L D r j s f : M.Domain}
    (tree : Js_phalanx_tables_d Z a β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (endMap : It_map_d G r s f) (rj : Rd_entry_d r j T) (js : Rd_entry_d j s T) :
    ∃ g, It_map_d G r j g := by
  apply maps.available r j rj
  intro v rv vj different blocked
  have vs := tree.order.trans v j s vj js
  rcases blocked with root | root | drop
  · exact different (tree.map_root r s f v endMap (Or.inl root) rv vs).symm
  · exact different (tree.map_root r s f v endMap (Or.inr root) rv vs).symm
  · exact different (tree.map_drop r s f v endMap drop rv vs)

/-- The original limit representatives can be taken at or above the
    starting node of any proper terminal leg, even if that node is not a root. -/
private theoremₛ js_exchange_tail_limit_representative_l
    {ω a β T Q G E A Degrees N L D r s c X R d Y S f z : M.Domain}
    (tree : Js_phalanx_tables_d Z a β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (literal : ∀ i b, Rd_entry_d i b Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) b)
    (rootRow : Rd_entry_d r c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (tipRow : Rd_entry_d s d Q) (tip : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (endMap : It_map_d G r s f) (proper : M.mem r s)
    (coverage : It_limit_d T Q G s) (zY : M.mem z Y) :
    ∃ i g w, M.mem i s ∧ Rd_entry_d r i T ∧ It_map_d G i s g ∧ Rd_entry_d w z g := by
  have rs := tree.map_order r s f endMap
  obtain_dep ⟨i, hi, is, g, intoLimit, w, wz⟩ := coverage d Y S tipRow tip.1.1 z zY
  rcases tree.order.chain r i s rs is with ri | ir
  · exact ⟨i, g, w, hi, ri, intoLimit, wz⟩
  · obtain_dep ⟨p, ip⟩ := js_exchange_tail_prefix_map_l Z tree maps intoLimit ir rs
    obtain_dep ⟨b, stageRow⟩ := (tree.model_domain i).mp (tree.order.bound i s is).1
    obtain_dep ⟨U, V, stage, _⟩ := literal i b stageRow
    have fromStage := maps.typed i s g b U V d Y S intoLimit stageRow tipRow stage.1 tip.1
    have toRoot := maps.typed i r p b U V c X R ip stageRow rootRow stage.1 root.1
    have toLimit := maps.typed r s f c X R d Y S endMap rootRow tipRow root.1 tip.1
    obtain_dep ⟨x, xX, wx⟩ := toRoot.1.1.2.2 w (fromStage.1.1.input_mem_of_pairMember wz)
    obtain_dep ⟨z', _, xz⟩ := toLimit.1.1.2.2 x xX
    have same := fromStage.1.1.1.2 w z' z (maps.commute i r s p f g ip endMap intoLimit w x z' wx xz) wz
    exact ⟨r, f, x, proper, tree.order.refl r (tree.order.bound r s rs).1, endMap, same ▸ xz⟩

private theoremₛ js_exchange_tail_limit_fixed_l
    {ω a β T Q G E A Degrees N L D r s f bound c X R d Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z a β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (literal : ∀ i b, Rd_entry_d i b Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) b)
    (rootRow : Rd_entry_d r c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (tipRow : Rd_entry_d s d Q) (tip : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (ordinal : M.IsOrdinal bound) (low : M.MemberSubset bound X)
    (endMap : It_map_d G r s f) (proper : M.mem r s) (coverage : It_limit_d T Q G s)
    (earlier : ∀ i g, M.mem i s → It_map_d G r i g → ∀ x, M.mem x bound → Rd_entry_d x x g) :
    ∀ x, M.mem x bound → Rd_entry_d x x f := by
  have rs := tree.map_order r s f endMap
  have final := maps.typed r s f c X R d Y S endMap rootRow tipRow root.1 tip.1
  let φ : UnarySchema 2 := { code := closedₛ js_exchange_tail_point_m (.bound 1) (.bound 2) .newest }
  let ρ : Env M 2 := ⟨Fin.cases bound (fun _ => f), fun _ => bound⟩
  have sat x : φ.denote ρ x ↔ Js_exchange_tail_point_d bound f x := by
    simp only [φ, schema_eval, js_exchange_tail_point_sat_l Z.1]
    rfl
  have fixed x (hx : M.mem x bound) y (xy : Rd_entry_d x y f) : y = x := by
    apply (sat x).mp (ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) φ ρ ?_ x) hx y xy
    intro x ih
    apply (sat x).mpr
    intro hx y xy
    apply Z.1.eq_of_same_members y x
    intro z
    constructor
    · intro zy
      have zY := ty y (final.1.1.output_mem_of_pairMember xy) z zy
      obtain_dep ⟨i, g, w, hi, ri, intoLimit, wz⟩ := js_exchange_tail_limit_representative_l Z
        tree maps literal rootRow root tipRow tip endMap proper coverage zY
      have is := tree.map_order i s g intoLimit
      obtain_dep ⟨p, rp⟩ := js_exchange_tail_prefix_map_l Z tree maps endMap ri is
      obtain_dep ⟨b, stageRow⟩ := (tree.model_domain i).mp (tree.order.bound i s is).1
      obtain_dep ⟨U, V, stage, _⟩ := literal i b stageRow
      have fromStart := maps.typed r i p c X R b U V rp rootRow stageRow root.1 stage.1
      have incoming := maps.typed i s g b U V d Y S intoLimit stageRow tipRow stage.1 tip.1
      have stays := earlier i p hi rp
      have xx := stays x hx
      obtain_dep ⟨y', _, xy'⟩ := incoming.1.1.2.2 x (fromStart.1.1.output_mem_of_pairMember xx)
      have eq := final.1.1.1.2 x y' y (maps.commute r i s p g f rp intoLimit endMap x x y' xx xy') xy
      have wx := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega stage tip incoming wz (eq ▸ xy')).mpr zy
      have wBound := ordinal.transitive x hx w wx
      have image := maps.commute r i s p g f rp intoLimit endMap w w z (stays w wBound) wz
      have same := (sat w).mp (ih w wx) wBound z image
      exact same.symm ▸ wx
    · intro zx
      have zBound := ordinal.transitive x hx z zx
      obtain_dep ⟨z', _, zz⟩ := final.1.1.2.2 z (low z zBound)
      have same := (sat z).mp (ih z zx) zBound z' zz
      exact (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega root tip final (same ▸ zz) xy).mp zx
  intro x hx
  obtain_dep ⟨y, _, xy⟩ := final.1.1.2.2 x (low x hx)
  exact fixed x hx y xy ▸ xy

/-- In any original leg starting at or above the last root, an earlier
    exchange row bounds the critical points of the actual active steps.
    The specified subinterval of its exchange ordinal survives the original
    tail, including when that tail passes through limits. -/
theoremₛ js_phalanx_exchange_tail_fixed_l
    {ω a β T Q G E A Degrees N L D h cut bound r c X R : M.Domain}
    (tree : Js_phalanx_tables_d Z a β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem a s → M.SuccessorOf s i → It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem a s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d h cut N)
    (beforeRoot : M.mem h r) (rootPosition : r = a ∨ M.mem a r)
    (oCut : M.IsOrdinal cut) (ordinal : M.IsOrdinal bound) (below : M.MemberSubset bound cut)
    (rootRow : Rd_entry_d r c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (low : M.MemberSubset bound X) :
    ∀ s f, It_map_d G r s f → ∀ x, M.mem x bound → Rd_entry_d x x f := by
  let φ : UnarySchema 3 := { code := closedₛ js_exchange_tail_fixed_m (.bound 1) (.bound 2) (.bound 3) .newest }
  let ρ : Env M 3 := ⟨Fin.cases r (Fin.cases G (fun _ => bound)), fun _ => r⟩
  have sat s : φ.denote ρ s ↔ Js_exchange_tail_fixed_d r G bound s := by
    simp only [φ, schema_eval, js_exchange_tail_fixed_sat_l Z.1]
    rfl
  suffices induction : ∀ s, (∀ i, M.mem i s → φ.denote ρ i) → φ.denote ρ s by
    exact fun s => (sat s).mp (ZF.mem_ind_l M Z (kp_pair_l (ZF.modelsKP Z)) φ ρ induction s)
  intro s ih
  apply (sat s).mpr
  intro f endMap
  have rs := tree.map_order r s f endMap
  have hs := (tree.order.bound r s rs).2
  have os := tree.order.ordinal.mem hs
  have prev i g (hi : M.mem i s) (ig : It_map_d G r i g) := (sat i).mp (ih i hi) g ig
  by_cases same : s = r
  · subst s
    have self := maps.typed r r f c X R c X R endMap rootRow rootRow root.1 root.1
    intro x hx
    obtain_dep ⟨y, hy, xy⟩ := self.1.1.2.2 x (low x hx)
    obtain_dep ⟨z, _, yz⟩ := self.1.1.2.2 y hy
    have eq := self.1.1.1.2 x z y (maps.commute r r r f f f endMap endMap endMap x y z xy yz) xy
    exact (self.1.2 x y y xy (eq ▸ yz)).symm ▸ xy
  have proper := (tree.order.forward r s rs).resolve_left (fun eq => same eq.symm)
  have after : M.mem a s := rootPosition.elim (fun eq => eq ▸ proper) (os.transitive r proper a)
  rcases os.classify Z.1 with empty | ⟨i, _, succ⟩ | limit
  · exact (empty a after).elim
  · obtain_dep ⟨k, owner, parent, stage, j, p, pred, ownerRow, parentRow, stageRow, edge, move, kind⟩ :=
      steps i s hs after succ
    have rk := ((pred.2 r).mp rs).resolve_left (fun eq => same eq.symm)
    have ks := tree.map_order k s j edge
    obtain_dep ⟨g, rg⟩ := js_exchange_tail_prefix_map_l Z tree maps endMap rk ks
    have previous := prev k g pred.1 rg
    have edgeFixed : ∀ x, M.mem x bound → Rd_entry_d x x j := by
      rcases kind with ⟨_, _, _, identity⟩ | active
      · obtain_dep ⟨U, V, parentModel, _⟩ := literal k parent parentRow
        obtain_dep ⟨Y, S, target, _⟩ := literal s stage stageRow
        have fromStart := maps.typed r k g c X R parent U V rg rootRow parentRow root.1 parentModel.1
        have step := maps.typed k s j parent U V stage Y S edge parentRow stageRow parentModel.1 target.1
        intro x hx
        obtain_dep ⟨y, _, xy⟩ := step.1.1.2.2 x (fromStart.1.1.output_mem_of_pairMember (previous x hx))
        exact (identity x y xy).symm ▸ xy
      · have hk : M.mem h k := (tree.order.forward r k rk).elim (fun eq => eq ▸ beforeRoot)
          (fun lt => (tree.order.ordinal.mem ((tree.order.bound r k rk).2)).transitive r lt h beforeRoot)
        have fixed := js_cover_comparison_exchange_step_fixed_l Z sources literal first exchange oCut hk
          succ pred ownerRow parentRow stageRow move active
        exact fun x hx => fixed x (below x hx)
    exact fun x hx => maps.commute r k s g j f rg edge endMap x x x (previous x hx) (edgeFixed x hx)
  · obtain_dep ⟨d, tipRow⟩ := (tree.model_domain s).mp hs
    obtain_dep ⟨Y, S, tip, ty⟩ := literal s d tipRow
    exact js_exchange_tail_limit_fixed_l Z tree maps literal rootRow root tipRow tip ty ordinal low
      endMap proper (limits s hs after limit) prev

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
