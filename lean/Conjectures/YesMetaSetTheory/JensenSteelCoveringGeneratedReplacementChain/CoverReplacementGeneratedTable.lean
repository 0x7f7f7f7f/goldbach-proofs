import Conjectures.YesMetaSetTheory.JensenSteelCoveringGeneratedReplacementChain.CoverReplacementGeneratedRows

/-! # 逆向收集原替换节点和两列超幂箭头

从终止预鼠开始，每次将同一原边产生的目标与两条箭头同时插入。所得三个函数
图使用背景模型的内部有限性，因此不要求自然数在外部标准。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_generated_tail_d / js_generated_tail_m
    (ω n m G C E C' E' r p₀ i N J J') in M using Z, Z.1, (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪esp_function(N) ∧ esp_function(J) ∧ esp_function(J') ∧
    (∀ t, (∃ p, rd_entry0_sat_l(t, p, N)) ↔ t ∈ n ∧ t ∉ i) ∧
    rd_entry0_sat_l(m, p₀, N) ∧
    (∀ t j, rd_entry0_sat_l(t, j, J) → ∃ p, rd_entry0_sat_l(t, p, N)) ∧
    (∀ t j, rd_entry0_sat_l(t, j, J') → ∃ p, rd_entry0_sat_l(t, p, N)) ∧
    (∀ t p, rd_entry0_sat_l(t, p, N) → ∃ c X R d Y S χ,
      Js_replacement_generated_node_d(ω, p, c, X, R, d, Y, S, χ)) ∧
    (∀ t u q p, KP.succ0_sat_l(u, t) → rd_entry0_sat_l(t, q, N) → rd_entry0_sat_l(u, p, N) →
      ∃ j j', rd_entry0_sat_l(t, j, J) ∧ rd_entry0_sat_l(t, j', J') ∧
        Js_replacement_generated_edge_d(ω, G, C, E, C', E', r, t, u, q, p, j, j'))⟫

private theoremₛ js_generated_insert_l {A i s : M.Domain}
    (fn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) A) (fresh : ∀ t, ¬ Rd_entry_d i t A) :
    ∃ H, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H ∧
      ∀ t p, Rd_entry_d t p H ↔ Rd_entry_d t p A ∨ (t = i ∧ p = s) := by
  obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total i s
  obtain_dep ⟨H, ins⟩ := KP.exists_insert (ZF.modelsKP Z) A p
  have rows := rd_entry_insert_l ins pair
  refine ⟨H, ⟨?_, ?_⟩, rows⟩
  · intro q hq
    rcases (ins q).mp hq with hq | rfl
    · exact fn.1 q hq
    · exact ⟨i, s, pair⟩
  · intro t a b ta tb
    rcases (rows t a).mp ta with ta | ⟨ti, aeq⟩
    · rcases (rows t b).mp tb with tb | ⟨ti, _⟩
      · exact fn.2 t a b ta tb
      · exact (fresh a (ti ▸ ta)).elim
    · subst t
      exact ((rows i b).mp tb).elim (fun h => (fresh b h).elim) (fun h => aeq.trans h.2.symm)

private theoremₛ js_generated_tail_begin_l
    {ω n m G C E C' E' r p₀ c X R d Y S χ : M.Domain}
    (last : M.SuccessorOf n m)
    (node : Js_replacement_generated_node_d Z ω p₀ c X R d Y S χ) :
    ∃ N J J', Js_generated_tail_d Z ω n m G C E C' E' r p₀ m N J J' := by
  obtain_dep ⟨e, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
  have noRow t p : ¬ Rd_entry_d t p e := fun ⟨q, _, qe⟩ => empty q qe
  have ef : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) e :=
    ⟨fun q qe => (empty q qe).elim, fun t p _ tp _ => (noRow t p tp).elim⟩
  obtain_dep ⟨N, nfn, ins⟩ := js_generated_insert_l Z ef (noRow m)
  have row t p : Rd_entry_d t p N ↔ t = m ∧ p = p₀ :=
    (ins t p).trans ⟨fun h => h.elim (fun h => (noRow t p h).elim) id, Or.inr⟩
  refine ⟨N, e, e, nfn, ef, ef, ?_, (row m p₀).mpr ⟨rfl, rfl⟩,
    fun t j tj => (noRow t j tj).elim, fun t j tj => (noRow t j tj).elim, ?_, ?_⟩
  · intro t
    constructor
    · rintro ⟨p, tp⟩
      have same := ((row t p).mp tp).1
      subst t
      exact ⟨last.predecessor_mem, KP.mem_irrefl_d (ZF.modelsKP Z) m⟩
    · rintro ⟨tn, tm⟩
      have same := Z.1.eq_of_same_members t m (((last t).mp tn).resolve_left tm)
      exact ⟨p₀, (row t p₀).mpr ⟨same, rfl⟩⟩
  · intro t p tp
    obtain ⟨_, rfl⟩ := (row t p).mp tp
    exact ⟨c, X, R, d, Y, S, χ, node⟩
  · intro t u q p tu tq up
    have et := ((row t q).mp tq).1
    have eu := ((row u p).mp up).1
    subst t u
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) m tu.predecessor_mem).elim

private theoremₛ js_generated_tail_prepend_l
    {ω n m G C E C' E' r p₀ i l N J J' p q j j' c X R d Y S χ : M.Domain}
    (on : M.IsOrdinal n) (inN : M.mem i n) (il : M.SuccessorOf l i)
    (tail : Js_generated_tail_d Z ω n m G C E C' E' r p₀ l N J J')
    (source : Rd_entry_d l p N)
    (node : Js_replacement_generated_node_d Z ω q c X R d Y S χ)
    (edge : Js_replacement_generated_edge_d Z ω G C E C' E' r i l q p j j') :
    ∃ H U U', Js_generated_tail_d Z ω n m G C E C' E' r p₀ i H U U' := by
  obtain ⟨nfn, jfn, jfn', domain, terminal, indexed, indexed', typed, links⟩ := tail
  have absent p (hit : Rd_entry_d i p N) : False :=
    ((domain i).mp ⟨p, hit⟩).2 il.predecessor_mem
  obtain_dep ⟨H, hfn, rows⟩ := js_generated_insert_l Z nfn absent
  obtain_dep ⟨U, ufn, lows⟩ := js_generated_insert_l Z jfn
    (fun f hit => (indexed i f hit).elim absent)
  obtain_dep ⟨U', ufn', highs⟩ := js_generated_insert_l Z jfn'
    (fun f hit => (indexed' i f hit).elim absent)
  have here : Rd_entry_d i q H := (rows i q).mpr (Or.inr ⟨rfl, rfl⟩)
  have low : Rd_entry_d i j U := (lows i j).mpr (Or.inr ⟨rfl, rfl⟩)
  have high : Rd_entry_d i j' U' := (highs i j').mpr (Or.inr ⟨rfl, rfl⟩)
  refine ⟨H, U, U', hfn, ufn, ufn', ?_, (rows m p₀).mpr (Or.inl terminal), ?_, ?_, ?_, ?_⟩
  · intro t
    constructor
    · rintro ⟨p, tp⟩
      rcases (rows t p).mp tp with tp | ⟨ti, _⟩
      · obtain ⟨tn, nt⟩ := (domain t).mp ⟨p, tp⟩
        exact ⟨tn, fun ti => nt ((il t).mpr (Or.inl ti))⟩
      · subst t
        exact ⟨inN, KP.mem_irrefl_d (ZF.modelsKP Z) i⟩
    · rintro ⟨tn, ti⟩
      rcases on.compare_eq_l Z.1 tn inN with same | ti' | it
      · exact ⟨q, same.symm ▸ here⟩
      · exact (ti ti').elim
      · have tl : ¬ M.mem t l := fun tl => ((il t).mp tl).elim ti
          (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) i ((Z.1.eq_of_same_members t i eq) ▸ it))
        obtain_dep ⟨p, tp⟩ := (domain t).mpr ⟨tn, tl⟩
        exact ⟨p, (rows t p).mpr (Or.inl tp)⟩
  · intro t f tf
    rcases (lows t f).mp tf with tf | ⟨rfl, _⟩
    · obtain_dep ⟨p, tp⟩ := indexed t f tf
      exact ⟨p, (rows t p).mpr (Or.inl tp)⟩
    · exact ⟨q, here⟩
  · intro t f tf
    rcases (highs t f).mp tf with tf | ⟨rfl, _⟩
    · obtain_dep ⟨p, tp⟩ := indexed' t f tf
      exact ⟨p, (rows t p).mpr (Or.inl tp)⟩
    · exact ⟨q, here⟩
  · intro t v tv
    rcases (rows t v).mp tv with tv | ⟨rfl, rfl⟩
    · exact typed t v tv
    · exact ⟨c, X, R, d, Y, S, χ, node⟩
  · intro t u v w tu tv uw
    rcases (rows t v).mp tv with tv | ⟨ti, vq⟩
    · rcases (rows u w).mp uw with uw | ⟨ui, _⟩
      · obtain_dep ⟨f, f', tf, tf', actual⟩ := links t u v w tu tv uw
        exact ⟨f, f', (lows t f).mpr (Or.inl tf), (highs t f').mpr (Or.inl tf'), actual⟩
      · subst u
        exact (((domain t).mp ⟨v, tv⟩).2 ((il t).mpr (Or.inl tu.predecessor_mem))).elim
    · subst t v
      have same := Structure.SuccessorOf.eq Z.1 tu il
      subst u
      rcases (rows l w).mp uw with uw | ⟨li, _⟩
      · have ew := nfn.2 l w p uw source
        subst w
        exact ⟨j, j', low, high, edge⟩
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (li ▸ il.predecessor_mem)).elim

/-- 从一次局部原扩张子施加产生的节点与边同步生成整条内部有限路径。
    下一步读取刚刚存入的三元组，所以相邻方块使用同一张中间移位图。 -/
theoremₛ Js_cover_replacement_run_d.generated_tables_l
    {ω α B T β m n G C E C' E' r p₀ c₀ X₀ R₀ d₀ Y₀ S₀ χ₀ : M.Domain}
    (run : Js_cover_replacement_run_d Z ω α B T β m n G) (hw : M.IsOmega ω)
    (seed : Js_replacement_generated_node_d Z ω p₀ c₀ X₀ R₀ d₀ Y₀ S₀ χ₀)
    (step : ∀ i l b a p c X R d Y S χ,
      M.SuccessorOf l i → Rd_entry_d i b G → Rd_entry_d l a G →
      Js_replacement_generated_node_d Z ω p c X R d Y S χ →
      ∃ q o P Rₚ o' P' Rₚ' k j j', Js_replacement_generated_node_d Z ω q o P Rₚ o' P' Rₚ' k ∧
        Js_replacement_generated_edge_d Z ω G C E C' E' r i l q p j j') :
    ∃ N J J', Js_replacement_nodes_d Z ω n N ∧
      Js_replacement_edges_d Z ω G C E C' E' N J J' r ∧ Rd_entry_d m p₀ N := by
  classical
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  have on := ow.mem run.finite
  have mn := run.length.predecessor_mem
  have mw := ow.transitive n run.finite m mn
  have seedTail := js_generated_tail_begin_l Z (G := G) (C := C) (E := E) (C' := C') (E' := E')
    (r := r) run.length seed
  have prepend i l N J J' (inN : M.mem i n) (ln : M.mem l n) (il : M.SuccessorOf l i)
      (tail : Js_generated_tail_d Z ω n m G C E C' E' r p₀ l N J J') :
      ∃ H U U', Js_generated_tail_d Z ω n m G C E C' E' r p₀ i H U U' := by
    have tailData := tail
    obtain ⟨_, _, _, domain, _, _, _, typed, _⟩ := tailData
    obtain_dep ⟨p, lp⟩ := (domain l).mpr ⟨ln, KP.mem_irrefl_d (ZF.modelsKP Z) l⟩
    obtain_dep ⟨c, X, R, d, Y, S, χ, node⟩ := typed l p lp
    obtain_dep ⟨b, _, ib⟩ := run.graph.2.2 i inN
    obtain_dep ⟨a, _, la⟩ := run.graph.2.2 l ln
    obtain_dep ⟨q, _, _, _, _, _, _, _, j, j', next, edge⟩ := step i l b a p c X R d Y S χ il ib la node
    exact js_generated_tail_prepend_l Z on inN il tail lp next edge
  obtainₛ D, read := ⟪i ∈ n | ¬ ∃ N J J', Js_generated_tail_d(ω, n, m, G, C, E, C', E', r, p₀, i, N, J, J')⟫
  have sub : M.MemberSubset D n := fun i hi => ((read i).mp hi).1
  have finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω n :=
    ⟨n, run.finite, ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) (source := n) (fun _ h => h)⟩
  have empty i (hit : M.mem i D) : False := by
    obtain_dep ⟨a, aD, max⟩ := ZF.finite_max_l (kp_pair_l (ZF.modelsKP Z)) Z hw on (ZF.finite_subset_l (kp_pair_l (ZF.modelsKP Z)) Z finite sub) sub ⟨i, hit⟩
    obtain ⟨an, bad⟩ := (read a).mp aD
    rcases (run.length a).mp an with am | eq
    · have aw := ow.transitive n run.finite a an
      obtain_dep ⟨b, ab, bw⟩ := hw.1.2 a aw
      have bn : M.mem b n := by
        rcases ow.compare_eq_l Z.1 bw mw with bm | bm | mb
        · exact bm.symm ▸ mn
        · exact on.transitive m mn b bm
        · rcases (ab m).mp mb with ma | eq
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a ((ow.mem aw).transitive m ma a am)).elim
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) a ((Z.1.eq_of_same_members m a eq) ▸ am)).elim
      have good : ∃ N J J', Js_generated_tail_d Z ω n m G C E C' E' r p₀ b N J J' := by
        apply Classical.byContradiction
        intro failed
        have bD := (read b).mpr ⟨bn, failed⟩
        rcases max b bD with ba | eq
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) a ((ow.mem aw).transitive b ba a ab.predecessor_mem)
        · exact KP.mem_irrefl_d (ZF.modelsKP Z) a (eq ▸ ab.predecessor_mem)
      obtain ⟨N, J, J', tail⟩ := good
      exact bad (prepend a b N J J' an bn ab tail)
    · exact bad ((Z.1.eq_of_same_members a m eq).symm ▸ seedTail)
  obtain_dep ⟨z, ze, zw⟩ := hw.1.1
  have zn : M.mem z n := by
    rcases ow.compare_eq_l Z.1 zw mw with eq | zm | mz
    · exact eq.symm ▸ mn
    · exact (run.length z).mpr (Or.inl zm)
    · exact (ze m mz).elim
  have all : ∃ N J J', Js_generated_tail_d Z ω n m G C E C' E' r p₀ z N J J' := by
    apply Classical.byContradiction
    intro failed
    exact empty z ((read z).mpr ⟨zn, failed⟩)
  obtain ⟨N, J, J', nfn, jfn, jfn', domain, terminal, _, _, typed, links⟩ := all
  refine ⟨N, J, J', ⟨nfn, ?_⟩, ⟨jfn, jfn', ?_⟩, terminal⟩
  · intro i inN
    obtain_dep ⟨p, ip⟩ := (domain i).mpr ⟨inN, ze i⟩
    obtain_dep ⟨c, X, R, d, Y, S, χ, tag, mx, my, map, _, _⟩ := typed i p ip
    exact ⟨p, c, X, R, d, Y, S, χ, ip, tag, mx, my, map⟩
  · intro i l b a p q c X R d Y S χ o P Rₚ o' P' Rₚ' k il ib la lp tag mx my iq tag' nx ny
    obtain_dep ⟨j, j', ij, ij', edge⟩ := links i l q p il iq lp
    obtain_dep ⟨u, v, κ, κ', L, L', F, F', h, bu, pay, ac, bv, pay', ac', actual⟩ :=
      edge.read_l Z run.graph.1 ib la tag mx my tag' nx ny
    exact ⟨u, v, κ, κ', L, L', F, F', j, j', h, bu, pay, ac, bv, pay', ac', ij, ij', actual⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
