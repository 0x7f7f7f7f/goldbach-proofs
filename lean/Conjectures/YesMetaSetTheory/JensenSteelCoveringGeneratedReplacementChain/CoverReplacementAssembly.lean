import Conjectures.YesMetaSetTheory.JensenSteelCoveringGeneratedReplacementChain.CoverReplacementSuffix

/-! # 实际替换链的两侧超幂复合

从终止的原预鼠模型及其反射图出发，沿同一条有限分解逆序复合。
相邻方块使用原载荷所构造的实际因子。产出的函数表记录每一位置的两个
入腿以及连接两个终止端点的同一复合图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Js_replacement_nodes_d (ω n N : M.Domain) : Prop where
  function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) N
  rows : ∀ i, M.mem i n → ∃ p c X R d Y S χ, Rd_entry_d i p N ∧ Rd_triple_d p c d χ ∧
    Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y χ

/-- 每个原活动边由实际移位连接表中两个节点。上下两侧所施加的扩张子
    保持原前驱链的载荷和临界点编号。 -/
structure Js_replacement_edges_d (ω G C E C' E' N J J' r : M.Domain) : Prop where
  lower_function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) J
  upper_function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) J'
  actual : ∀ i l b a p q c X R d Y S χ o P Rₚ o' P' Rₚ' k,
    M.SuccessorOf l i → Rd_entry_d i b G → Rd_entry_d l a G →
    Rd_entry_d l p N → Rd_triple_d p c d χ → Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S →
    Rd_entry_d i q N → Rd_triple_d q o o' k → Smem_d (kp_pair_l (ZF.modelsKP Z)) o P Rₚ → Smem_d (kp_pair_l (ZF.modelsKP Z)) o' P' Rₚ' →
    ∃ u v κ κ' L L' F F' j j' h,
      Rd_entry_d b u E ∧ It_payload_d u κ L F ∧ Rd_entry_d a κ C ∧
      Rd_entry_d b v E' ∧ It_payload_d v κ' L' F' ∧ Rd_entry_d a κ' C' ∧
      Rd_entry_d i j J ∧ Rd_entry_d i j' J' ∧
      Js_cover_replacement_factor_d Z ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h

/-- 两张实际恒等图给出分解终点的入腿，并与原终止反射合成。 -/
private theoremₛ js_replacement_identity_legs_l
    {ω m N p c X R d Y S χ : M.Domain}
    (hw : M.IsOmega ω) (row : Rd_entry_d m p N)
    (tag : Rd_triple_d p c d χ) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y χ) :
    ∃ s f g, Rd_triple_d s f g χ ∧
      (∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ x = y) ∧
      (∀ x y, Rd_entry_d x y g ↔ M.mem x Y ∧ x = y) ∧
      Js_replacement_leg_d Z ω c d X Y χ N m s := by
  obtain_dep ⟨f, hf, left⟩ := smap_identity_l (kp_pair_l (ZF.modelsKP Z)) Z (X := X) (c := c) hw
  obtain_dep ⟨g, hg, right⟩ := smap_identity_l (kp_pair_l (ZF.modelsKP Z)) Z (X := Y) (c := d) hw
  obtain_dep ⟨q, hq⟩ := (kp_pair_l (ZF.modelsKP Z)).total g χ
  obtain_dep ⟨s, hs⟩ := (kp_pair_l (ZF.modelsKP Z)).total f q
  have tags : Rd_triple_d s f g χ := ⟨q, hq, hs⟩
  have low : It_comp_d f χ χ := by
    refine ⟨root.1.1.1.1, fun x y => ⟨?_, ?_⟩⟩
    · intro xy
      exact ⟨x, (left x x).mpr ⟨root.1.1.input_mem_of_pairMember xy, rfl⟩, xy⟩
    · rintro ⟨z, xz, zy⟩
      exact ((left x z).mp xz).2.symm ▸ zy
  have high : It_comp_d χ g χ := by
    refine ⟨root.1.1.1.1, fun x y => ⟨?_, ?_⟩⟩
    · intro xy
      exact ⟨y, xy, (right y y).mpr ⟨root.1.1.output_mem_of_pairMember xy, rfl⟩⟩
    · rintro ⟨z, xz, zy⟩
      exact ((right z y).mp zy).2 ▸ xz
  exact ⟨s, f, g, tags, left, right, p, c, d, χ, X, R, Y, S, f, g, χ, row, tag, mx, my, tags, hf, hg, root, low, high⟩

/-- 复合已给定的局部替换超幂。输出的内部函数表覆盖原分解的每一位置，
    末端是终止原型的恒等入腿，起始行则给出完整替换入腿。 -/
theoremₛ Js_cover_replacement_run_d.assemble_l
    {ω α B T β m n G C E C' E' Original N J J' r : M.Domain}
    (run : Js_cover_replacement_run_d Z ω α B T β m n G) (hw : M.IsOmega ω)
    (nodes : Js_replacement_nodes_d Z ω n N)
    (edges : Js_replacement_edges_d Z ω G C E C' E' N J J' r)
    (terminal : ∀ a, Rd_entry_d m a G → M.mem a B →
      ∃ p c X R d Y S χ, Rd_entry_d a p Original ∧ Rd_entry_d m p N ∧ Rd_triple_d p c d χ ∧
        Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y χ) :
    ∃ a p c₀ d₀ X₀ Y₀ χ₀ base f₀ g₀ A z s,
      Rd_entry_d m a G ∧ M.mem a B ∧ Rd_entry_d a p Original ∧ Rd_entry_d m p N ∧ Rd_triple_d p c₀ d₀ χ₀ ∧
      Rd_triple_d base f₀ g₀ χ₀ ∧
      (∀ x y, Rd_entry_d x y f₀ ↔ M.mem x X₀ ∧ x = y) ∧
      (∀ x y, Rd_entry_d x y g₀ ↔ M.mem x Y₀ ∧ x = y) ∧
      (∀ x, ¬ M.mem x z) ∧ Rd_entry_d z β G ∧ Rd_entry_d z s A ∧ M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) A n ∧
      Js_replacement_suffix_d Z ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base z A := by
  obtain_dep ⟨a, ma, aB⟩ := run.terminal
  obtain_dep ⟨p₀, c₀, X₀, R₀, d₀, Y₀, S₀, χ₀, oldRow, mp₀, tag₀, mx₀, my₀, root⟩ := terminal a ma aB
  obtain_dep ⟨base, f₀, g₀, seed, idLow, idHigh, start⟩ := js_replacement_identity_legs_l Z hw mp₀ tag₀ mx₀ my₀ root
  have on := (hw.isOrdinal (ZF.modelsKP Z)).mem run.finite
  have advance i l A (inN : M.mem i n) (ln : M.mem l n) (il : M.SuccessorOf l i)
      (old : Js_replacement_suffix_d Z ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base l A) :
      ∃ H, Js_replacement_suffix_d Z ω n m N J J' c₀ d₀ X₀ Y₀ χ₀ base i H := by
    have nl := KP.mem_irrefl_d (ZF.modelsKP Z) l
    obtain_dep ⟨t, lt⟩ := (old.2.1 l).mpr ⟨ln, nl⟩
    obtain_dep ⟨p, c, d, χ, X, R, Y, S, f, g, h, atP, pTag, mx, my, tTag, low, high, _, left, right⟩ :=
      old.2.2.2.1 l t lt
    obtain_dep ⟨q, o, P, Rₚ, o', P', Rₚ', k, atQ, qTag, mp, mp', _⟩ := nodes.rows i inN
    obtain_dep ⟨b, _, ib⟩ := run.graph.2.2 i inN
    obtain_dep ⟨a, _, la⟩ := run.graph.2.2 l ln
    obtain_dep ⟨_, _, _, _, _, _, _, _, j, j', _, _, _, _, _, _, _, ij, ij', step⟩ :=
      edges.actual i l b a p q c X R d Y S χ o P Rₚ o' P' Rₚ' k
        il ib la atP pTag mx my atQ qTag mp mp'
    obtain_dep ⟨u, v, w, lo, up, both, lowLaw, highLaw, left', right'⟩ :=
      step.append_l Z low high root left right
    obtain_dep ⟨e, he⟩ := (kp_pair_l (ZF.modelsKP Z)).total v w
    obtain_dep ⟨s, hs⟩ := (kp_pair_l (ZF.modelsKP Z)).total u e
    have tag : Rd_triple_d s u v w := ⟨e, he, hs⟩
    have leg : Js_replacement_leg_d Z ω c₀ d₀ X₀ Y₀ χ₀ N i s :=
      ⟨q, o, o', k, P, Rₚ, P', Rₚ', u, v, w, atQ, qTag, mp, mp', tag, lo, up, both, left', right'⟩
    have link : Js_replacement_link_d J J' i s t := by
      refine ⟨u, v, w, f, g, h, tag, tTag, ?_⟩
      intro j₁ j₂ i₁ i₂
      have e₁ := edges.lower_function.2 i j₁ j i₁ ij
      have e₂ := edges.upper_function.2 i j₂ j' i₂ ij'
      subst j₁ j₂
      exact ⟨lowLaw, highLaw⟩
    exact js_replacement_suffix_extend_l Z on il inN old lt leg link
  obtain_dep ⟨A, z, ze, cert⟩ := js_replacement_suffix_all_l Z hw run.finite run.length start advance
  have dom : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) n A := fun i => ⟨fun inN => (cert.2.1 i).mpr ⟨inN, ze i⟩,
    fun existsRow => ((cert.2.1 i).mp existsRow).1⟩
  obtain_dep ⟨s, zs⟩ := (dom z).mp (run.graph.input_mem_of_pairMember (run.start z ze))
  exact ⟨a, p₀, c₀, d₀, X₀, Y₀, χ₀, base, f₀, g₀, A, z, s, ma, aB, oldRow, mp₀, tag₀,
    seed, idLow, idHigh, ze, run.start z ze, zs,
    ⟨on, cert.1, dom⟩, cert⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
