import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial

/-! # The right comparison step that first moves the terminal critical point

On the actual branch of the ordinary tree, a terminal fixed ordinal is
already fixed by every initial map. The first movement of the terminal
critical point occurs at an active successor, since incoming maps cover
every element of a limit model.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_local_core_ordinal_fixed_prefix_l
    {ω W R X P Y S c a d f h g x : M.Domain}
    (hw : M.IsOmega ω) (tw : M.TransitiveSet W) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (middle : Smem_d (kp_pair_l (ZF.modelsKP Z)) a X P) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (first : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c a W X f) (tail : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω a d X Y h) (last : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W Y g)
    (compose : ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z h → Rd_entry_d x z g)
    (ox : M.IsOrdinal x) (fixed : Rd_entry_d x x g) : Rd_entry_d x x f := by
  obtain_dep ⟨y, hy, xy⟩ := first.1.1.2.2 x (last.1.1.input_mem_of_pairMember fixed)
  obtain_dep ⟨z, _, yz⟩ := tail.1.1.2.2 y hy
  have zx := last.1.1.1.2 x z x (compose x y z xy yz) fixed
  have xyOrd := first.ordinal_le_l Z hw tw tx root middle xy ox
  have oy := first.ordinal_l Z hw tw tx root middle xy ox
  have yxOrd := tail.ordinal_le_l Z hw tx ty middle target (zx ▸ yz) oy
  have yx := Z.1.eq_of_same_members y x (fun q => ⟨yxOrd q, xyOrd q⟩)
  exact yx ▸ xy

/-- On the actual right terminal branch, take the least stage at which the
    root map moves `κ`. Its original incoming step is active, and that step
    itself has critical point `κ`. Earlier root maps on the same terminal
    branch fix `κ`. This applies with arbitrary padding before the movement. -/
theoremₛ js_local_core_right_critical_step_l
    {ω zero c γ T Q G E t g W R d Y S κ κImage : M.Domain}
    (tree : It_tree_core_d Z ω c γ T Q G E)
    (empty : ∀ x, ¬ M.mem x zero)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tw : M.TransitiveSet W)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (literal : ∀ i a, Rd_entry_d i a Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) a)
    (terminal : It_map_d G zero t g) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g κ κImage) :
    ∃ s i k b a q e h p X P κ₁,
      M.mem s γ ∧ Rd_entry_d s t T ∧ M.SuccessorOf s i ∧ It_pred_d T k s ∧
      Rd_entry_d i b Q ∧ Rd_entry_d k a Q ∧ Rd_entry_d s q Q ∧
      It_map_d G k s e ∧ It_map_d G s t h ∧ Rd_entry_d i p E ∧ It_active_d Z ω b a q e p ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) a X P ∧ M.TransitiveSet X ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X e κ κ₁ ∧
      ∀ v u, M.mem v s → Rd_entry_d v t T → It_map_d G zero v u → Rd_entry_d κ κ u := by
  let dia := tree.diagram
  let order := dia.order
  have rootRow := tree.root zero empty
  have last := dia.elementary zero t g c W R d Y S terminal rootRow tipRow root.1 target.1
  have ht := (order.bound zero t (dia.map_bound_l Z terminal)).2
  have movedUp : M.mem κ κImage := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) critical.ordinal critical.ordinal_image with eq | lt | gt
    · exact (critical.moved eq).elim
    · exact lt
    · have le := last.ordinal_le_l Z tree.omega tw ty root target critical.image critical.ordinal
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) κImage (le κImage gt)).elim
  obtainₛ B, read := ⟪v ∈ γ | Rd_entry_d(v, t, T) ∧ ∃ f y,
    It_map_d(G, zero, v, f) ∧ Rd_entry_d(κ, y, f) ∧ κ ∈ y⟫
  have tB := (read t).mpr ⟨ht, order.refl t ht, g, κImage, terminal, critical.image, movedUp⟩
  obtain_dep ⟨s, sB, least⟩ := order.ordinal.wellOrder.least B (fun v hv => ((read v).mp hv).1) ⟨t, tB⟩
  obtain_dep ⟨hs, st, f, y, zsf, κy, κInY⟩ := (read s).mp sB
  have os := order.ordinal.mem hs
  have noEarlier {v : M.Domain} (vs : M.mem v s) (vB : M.mem v B) : False := by
    rcases least v vB with same | sv
    · have eq := Z.1.eq_of_same_members s v same
      exact KP.mem_irrefl_d (ZF.modelsKP Z) s (eq.symm ▸ vs)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) s (os.transitive v vs s sv)
  have earlier v u (vs : M.mem v s) (vt : Rd_entry_d v t T) (zvu : It_map_d G zero v u) :
      Rd_entry_d κ κ u := by
    have hv := (order.bound v t vt).1
    obtain_dep ⟨a, va⟩ := (dia.model_domain v).mp hv
    obtain_dep ⟨X, P, middle, tx⟩ := literal v a va
    have map := dia.elementary zero v u c W R a X P zvu rootRow va root.1 middle.1
    obtain_dep ⟨w, _, κw⟩ := map.1.1.2.2 κ critical.source
    have ow := map.ordinal_l Z tree.omega tw tx root middle κw critical.ordinal
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) critical.ordinal ow with same | up | down
    · exact same.symm ▸ κw
    · exact (noEarlier vs ((read v).mpr ⟨hv, vt, u, w, zvu, κw, up⟩)).elim
    · have le := map.ordinal_le_l Z tree.omega tw tx root middle κw critical.ordinal
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) w (le w down)).elim
  obtain_dep ⟨q, sq⟩ := (dia.model_domain s).mp hs
  obtain_dep ⟨V, U, stage, tv⟩ := literal s q sq
  have intoStage := dia.elementary zero s f c W R q V U zsf rootRow sq root.1 stage.1
  have low v u a X P (vt : Rd_entry_d v t T) (zvu : It_map_d G zero v u)
      (va : Rd_entry_d v a Q) (middle : Smem_d (kp_pair_l (ZF.modelsKP Z)) a X P) (tx : M.TransitiveSet X) :
      ∀ x, M.mem x κ → Rd_entry_d x x u := by
    obtain_dep ⟨h, vth⟩ := dia.map_l Z vt
    have start := dia.elementary zero v u c W R a X P zvu rootRow va root.1 middle.1
    have tail := dia.elementary v t h a X P d Y S vth va tipRow middle.1 target.1
    exact fun x hx => js_local_core_ordinal_fixed_prefix_l Z tree.omega tw tx ty root middle target
      start tail last (dia.comp zero v t u h g zvu vth terminal) (critical.ordinal.mem hx) (critical.fixed x hx)
  have hasSuccessor : ∃ i, M.SuccessorOf s i := by
    rcases os.classify Z.1 with hsEmpty | ⟨i, _, succ⟩ | limit
    · have eq := Z.1.eq_of_same_members s zero (fun x => iff_of_false (hsEmpty x) (empty x))
      subst s
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ ((dia.identity zero f zsf κ y κy).symm ▸ κInY)).elim
    · exact ⟨i, succ⟩
    · obtain_dep ⟨v, vs, vst, j, vjs, x, xκ⟩ :=
        tree.limits s hs limit q V U sq stage.1.1 κ (tv y (intoStage.1.1.output_mem_of_pairMember κy) κ κInY)
      have vt := order.trans v s t vst st
      have hv := (order.bound v t vt).1
      obtain_dep ⟨a, va⟩ := (dia.model_domain v).mp hv
      obtain_dep ⟨X, P, middle, tx⟩ := literal v a va
      obtain_dep ⟨u, zvu⟩ := dia.map_l Z (order.root_l Z empty v hv)
      have κκ := earlier v u vs vt zvu
      have start := dia.elementary zero v u c W R a X P zvu rootRow va root.1 middle.1
      have edge := dia.elementary v s j a X P q V U vjs va sq middle.1 stage.1
      obtain_dep ⟨y', _, κy'⟩ := edge.1.1.2.2 κ (start.1.1.output_mem_of_pairMember κκ)
      have equal := intoStage.1.1.1.2 κ y' y (dia.comp zero v s u j f zvu vjs zsf κ κ y' κκ κy') κy
      have xInκ := (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z tree.omega middle stage edge xκ (equal ▸ κy')).mpr κInY
      have xx := low v u a X P vt zvu va middle tx x xInκ
      have xToκ := dia.comp zero v s u j f zvu vjs zsf x x κ xx xκ
      have xxStage := low s f q V U st zsf sq stage tv x xInκ
      have eq := intoStage.1.1.1.2 x κ x xToκ xxStage
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ (eq.symm ▸ xInκ)).elim
  obtain_dep ⟨i, successor⟩ := hasSuccessor
  obtain_dep ⟨k, b, a, q₀, e, p, pred, ib, ka, sq₀, ke, move, kind⟩ := tree.steps i s hs successor
  have same := dia.model_function.2 s q₀ q sq₀ sq
  subst q₀
  have hk := order.ordinal.transitive s hs k pred.1
  have ks := (pred.2 k).mpr (Or.inr (order.refl k hk))
  have kt := order.trans k s t ks st
  obtain_dep ⟨u, zku⟩ := dia.map_l Z (order.root_l Z empty k hk)
  obtain_dep ⟨h, sth⟩ := dia.map_l Z st
  obtain_dep ⟨X, P, middle, tx⟩ := literal k a ka
  have κκ := earlier k u pred.1 kt zku
  have start := dia.elementary zero k u c W R a X P zku rootRow ka root.1 middle.1
  have edge := dia.elementary k s e a X P q V U ke ka sq middle.1 stage.1
  have κX := start.1.1.output_mem_of_pairMember κκ
  obtain_dep ⟨y', _, κy'⟩ := edge.1.1.2.2 κ κX
  have equal := intoStage.1.1.1.2 κ y' y (dia.comp zero k s u e f zku ke zsf κ κ y' κκ κy') κy
  have κEdge : Rd_entry_d κ y e := equal ▸ κy'
  have different : κ ≠ y := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) κ (eq.symm ▸ κInY)
  have active : It_active_d Z ω b a q e p := by
    rcases kind with ⟨_, _, _, identity⟩ | active
    · exact (different (identity κ y κEdge)).elim
    · exact active
  have edgeFixed x (hx : M.mem x κ) : Rd_entry_d x x e := by
    have xx := low k u a X P kt zku ka middle tx x hx
    obtain_dep ⟨y₀, _, xy₀⟩ := edge.1.1.2.2 x (start.1.1.output_mem_of_pairMember xx)
    have image := dia.comp zero k s u e f zku ke zsf x x y₀ xx xy₀
    have same := intoStage.1.1.1.2 x y₀ x image (low s f q V U st zsf sq stage tv x hx)
    exact same ▸ xy₀
  exact ⟨s, i, k, b, a, q, e, h, p, X, P, y, hs, st, successor, pred,
    ib, ka, sq, ke, sth, move, active, middle, tx,
    ⟨critical.ordinal, κX, edge.ordinal_l Z tree.omega tx tv middle stage κEdge critical.ordinal,
      κEdge, different, edgeFixed⟩, earlier⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
