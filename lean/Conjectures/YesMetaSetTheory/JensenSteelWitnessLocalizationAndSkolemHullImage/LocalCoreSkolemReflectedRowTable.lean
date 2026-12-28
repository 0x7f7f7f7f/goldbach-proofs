import Conjectures.YesMetaSetTheory.JensenSteelInternalSkolemExistenceReflection.LocalCoreSkolemExistenceReflection
import YesMetaZFC.SetTheory.Replacement

/-! # Lemma 6.1：实际像参数上的 Skolem 表

沿同一个初等图收集源表两列的像。在像参数所成的实际定义域上，
每行输出满足目标见证规则，所得表足以生成对应厚壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_reflected_row_d / js_reflected_row_m
    (X e z w) in M :=
  ⟪∃ p x q y, kpair0_sat_l(z, p, x) ∧ p ∈ X ∧ x ∈ X ∧
    rd_entry0_sat_l(p, q, e) ∧ rd_entry0_sat_l(x, y, e) ∧ kpair0_sat_l(w, q, y)⟫

private theoremₛ js_reflected_image_on_l
    {A B e source : M.Domain}
    (arrow : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e A B)
    (inside : ∀ a, M.mem a source → M.mem a A) :
    ∃ image, ∀ b, M.mem b image ↔
      ∃ a, M.mem a source ∧ Rd_entry_d a b e := by
  let ρ : Env M 1 := ⟨fun _ => e, fun _ => e⟩
  let φ : BinarySchema 1 :=
    { code := closedₛ rd_entry_m (.bound 1) .newest (.bound 2) }
  have sat a b : φ.denote ρ a b ↔ Rd_entry_d a b e := readₛ rd_entry_sat_l Z.1 ..
  obtain_dep ⟨image, spec⟩ := ZF.exists_functionalImageOn Z φ ρ source
    (fun a ha => by
      obtain_dep ⟨b, _, hab⟩ := arrow.1.2.2 a (inside a ha)
      exact ⟨b, (sat a b).mpr hab⟩)
    (fun a _ b c hab hac => arrow.1.1.2 a b c ((sat a b).mp hab) ((sat a c).mp hac))
  exact ⟨image, fun b => (spec b).trans
    (exists_congr fun a => and_congr Iff.rfl (sat a b))⟩

private theoremₛ js_reflected_finite_function_l
    {ω c d X R Y S e n s s' : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (hωX : M.mem ω X) (hn : M.mem n ω) (hss' : Rd_entry_d s s' e)
    {A : M.Domain} (hA : M.mem A X) (hs : Fn0_d n A s) :
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y := by
  have natural := arrow.natural_l Z hω hX hY source target hωX n hn
  obtain_dep ⟨A', hA', hAA'⟩ := arrow.1.1.2.2 A hA
  have moved := (arrow.function_l Z hω hX hY source target natural hAA' hss').mp hs
  exact (fn0_function_l (ZF.modelsKP Z) moved).mono_target_l (kp_pair_l (ZF.modelsKP Z)) (hY A' hA')

private theoremₛ js_reflected_finite_align_l
    {ω c d X R Y S e n s s' j a b : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (hωX : M.mem ω X) (hn : M.mem n ω)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X) (hss' : Rd_entry_d s s' e)
    (ja : M.PairMember (kp_pair_l (ZF.modelsKP Z)) j a s) (ab : Rd_entry_d a b e) :
    M.PairMember (kp_pair_l (ZF.modelsKP Z)) j b s' := by
  have hjω := hω.transitive (ZF.modelsKP Z) n hn j (hs.input_mem_of_pairMember ja)
  have natural := arrow.natural_l Z hω hX hY source target hωX j hjω
  obtain_dep ⟨a', _, ha'⟩ := arrow.1.1.2.2 a (hs.output_mem_of_pairMember ja)
  have moved := (arrow.entry_l Z hω hX hY source target natural ha' hss').mp ja
  have same : a' = b := arrow.1.1.1.2 a a' b ha' ab
  exact same ▸ moved

private theoremₛ js_reflected_witness_image_on_l
    {ω c d X Y e u u' C a i n s s' x y : M.Domain}
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e) (codes : Scode_d (kp_pair_l (ZF.modelsKP Z)) ω C)
    (ha : M.mem a C) (hi : M.mem i ω) (hn : M.mem n ω)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X) (hs' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y)
    (align : ∀ j p q, Rd_entry_d j p s → Rd_entry_d p q e → Rd_entry_d j q s')
    (uu' : Rd_entry_d u u' e) (xy : Rd_entry_d x y e)
    (witness : Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c X u a i s x) :
    Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' a i s' y := by
  obtain_dep ⟨m₀, f, g, _, hm, hf, hg, sat⟩ := witness
  have same := hm.2.1.eq Z.1 hs.2.1
  subst m₀
  have fnf := Senv_fill_d.function_l (kp_pair_l (ZF.modelsKP Z)) hf hs (arrow.1.1.input_mem_of_pairMember uu')
  have fng := Senv_update_d.function_l (kp_pair_l (ZF.modelsKP Z)) hg fnf hi (arrow.1.1.input_mem_of_pairMember xy)
  obtain_dep ⟨f', hf', fnf'⟩ :=
    senv_fill_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hs' (arrow.1.1.output_mem_of_pairMember uu')
  obtain_dep ⟨g', hg', fng'⟩ :=
    senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z fnf' hi (arrow.1.1.output_mem_of_pairMember xy)
  have moved : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e g g' := by
    intro j hj p q jp pq
    rcases (hg.2 j p).mp jp with ⟨ji, px⟩ | ⟨different, jf⟩
    · exact (hg'.2 j q).mpr (Or.inl ⟨ji, arrow.1.1.1.2 x q y (px ▸ pq) xy⟩)
    · apply (hg'.2 j q).mpr
      refine Or.inr ⟨different, (hf'.2 j q).mpr ⟨hj, ?_⟩⟩
      rcases ((hf.2 j p).mp jf).2 with ⟨jn, js⟩ | ⟨jn, pu⟩
      · exact Or.inl ⟨jn, align j p q js pq⟩
      · exact Or.inr ⟨jn, arrow.1.1.1.2 u q u' (pu ▸ pq) uu'⟩
  obtain_dep ⟨D, codeD, element⟩ := arrow.2
  exact ⟨n, f', g', hn, hs', hf', hg',
    (element a g g' ((codeD a).mpr ((codes a).mp ha)) fng fng' moved).mp sat⟩

private theoremₛ js_reflected_row_image_l
    {X Y e D K : M.Domain}
    (arrow : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e X Y)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (inputMem : ∀ p, M.mem p D → M.mem p X) :
    ∃ K', ∀ w, M.mem w K' ↔
      ∃ z, M.mem z K ∧ Js_reflected_row_d X e z w := by
  let ρ : Env M 2 := ⟨Fin.cases e (fun _ => X), fun _ => X⟩
  let φ : BinarySchema 2 :=
    { code := closedₛ js_reflected_row_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat z w : φ.denote ρ z w ↔ Js_reflected_row_d X e z w :=
    readₛ js_reflected_row_sat_l Z.1 ..
  obtain_dep ⟨K', spec⟩ := ZF.exists_functionalImageOn Z φ ρ K
    (fun z hz => by
      obtain_dep ⟨p, x, hzpx⟩ := graph.1.1 z hz
      have hpD : M.mem p D := graph.input_mem_of_pairMember ⟨z, hzpx, hz⟩
      have hpX : M.mem p X := inputMem p hpD
      have hxX : M.mem x X := graph.output_mem_of_pairMember ⟨z, hzpx, hz⟩
      obtain_dep ⟨q, _, hpq⟩ := arrow.1.2.2 p hpX
      obtain_dep ⟨y, _, hxy⟩ := arrow.1.2.2 x hxX
      obtain_dep ⟨w, hw⟩ := (kp_pair_l (ZF.modelsKP Z)).total q y
      exact ⟨w, (sat z w).mpr ⟨p, x, q, y, hzpx, hpX, hxX, hpq, hxy, hw⟩⟩)
    (fun z _ w₁ w₂ hw₁ hw₂ => by
      obtain_dep ⟨p, x, q, y, hzpx, _, _, hpq, hxy, hw⟩ := (sat z w₁).mp hw₁
      obtain_dep ⟨p', x', q', y', hzpx', _, _, hpq', hxy', hw'⟩ := (sat z w₂).mp hw₂
      obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP Z)).injective hzpx hzpx'
      have qq : q = q' := arrow.1.1.2 p q q' hpq hpq'
      have yy : y = y' := arrow.1.1.2 x y y' hxy hxy'
      subst q'
      subst y'
      exact (kp_pair_l (ZF.modelsKP Z)).unique hw hw')
  exact ⟨K', fun w => (spec w).trans (exists_congr fun z => and_congr Iff.rfl (sat z w))⟩

private theoremₛ js_reflected_row_membership_l
    {X e D K K' : M.Domain}
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (inputMem : ∀ p, M.mem p D → M.mem p X)
    (image : ∀ w, M.mem w K' ↔
      ∃ z, M.mem z K ∧ Js_reflected_row_d X e z w) :
    ∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y K' ↔
      ∃ p x, M.mem p D ∧ M.mem x X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K ∧
        Rd_entry_d p q e ∧ Rd_entry_d x y e := by
  intro q y
  constructor
  · rintro ⟨w, hwy, hw⟩
    obtain_dep ⟨z, hz, row⟩ := (image w).mp hw
    obtain_dep ⟨p, x, q₀, y₀, hzpx, _, hx, hpq, hxy, hw₀⟩ := row
    obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP Z)).injective hwy hw₀
    exact ⟨p, x, graph.input_mem_of_pairMember ⟨z, hzpx, hz⟩, hx,
      ⟨z, hzpx, hz⟩, hpq, hxy⟩
  · rintro ⟨p, x, hp, hx, hpx, hpq, hxy⟩
    obtain_dep ⟨z, hzpx, hz⟩ := hpx
    obtain_dep ⟨w, hw⟩ := (kp_pair_l (ZF.modelsKP Z)).total q y
    exact ⟨w, hw, (image w).mpr
      ⟨z, hz, ⟨p, x, q, y, hzpx, inputMem p hp, hx, hpq, hxy, hw⟩⟩⟩

theoremₛ js_skolem_reflected_rule_from_table_l
    {ω c d X R Y S e u u' C V T D K : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V T D K)
    (hωX : M.mem ω X)
    (baseImage : Rd_entry_d u u' e)
    (finiteMem : ∀ {n s}, M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X → M.mem s X)
    (codeMem : ∀ {n t s p}, M.mem n ω → M.mem t T →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.mem p X)
    (valueBound : ∀ {n s}, M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X →
      ∃ A, M.mem A X ∧ Fn0_d n A s)
    (ruleFixed : ∀ t, M.mem t T → Rd_entry_d t t e) :
    ∃ V' D' K',
      (∀ s', M.mem s' V' ↔ ∃ s, M.mem s V ∧ Rd_entry_d s s' e) ∧
      (∀ s', M.mem s' V' → ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y) ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D' T V' ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y ∧
      (∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y K' → Ssk_choice_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' q y) ∧
      (∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y K' ↔
        ∃ p x, M.mem p D ∧ M.mem x X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x K ∧
          Rd_entry_d p q e ∧ Rd_entry_d x y e) := by
  have insideV : ∀ s, M.mem s V → M.mem s X := by
    intro s hs
    obtain_dep ⟨n, hn, hsn⟩ := (sourceRule.params s).mp hs
    exact finiteMem hn hsn
  obtain_dep ⟨V', paramsImage⟩ := js_reflected_image_on_l Z arrow.1 insideV
  have finiteImage : ∀ s', M.mem s' V' →
      ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y := by
    intro s' hs'
    obtain_dep ⟨s, hs, hss'⟩ := (paramsImage s').mp hs'
    obtain_dep ⟨n, hn, hsn⟩ := (sourceRule.params s).mp hs
    obtain_dep ⟨C₀, hC₀, hbound⟩ := valueBound hn hsn
    exact ⟨n, hn, js_reflected_finite_function_l Z hω hX hY source target arrow
      hωX hn hss' hC₀ hbound⟩
  obtainₛ D', domain' := ⟪T × V'⟫ using (kp_pair_l (ZF.modelsKP Z))
  have inputMem : ∀ p, M.mem p D → M.mem p X := by
    intro p hp
    obtain_dep ⟨t, ht, s, hs, hps⟩ := (sourceRule.domain p).mp hp
    obtain_dep ⟨n, hn, hsn⟩ := (sourceRule.params s).mp hs
    exact codeMem hn ht hsn hps
  obtain_dep ⟨K', image⟩ := js_reflected_row_image_l Z arrow.1 sourceRule.graph inputMem
  have rowMem := js_reflected_row_membership_l Z sourceRule.graph inputMem image
  have totalRow (q : M.Domain) (hq : M.mem q D') :
      ∃ y, M.mem y Y ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y K' := by
    obtain_dep ⟨t, ht, s', hs', hqs⟩ := (domain' q).mp hq
    obtain_dep ⟨s, hs, hss⟩ := (paramsImage s').mp hs'
    obtain_dep ⟨n, hn, hsn⟩ := (sourceRule.params s).mp hs
    obtain_dep ⟨p, hps⟩ := (kp_pair_l (ZF.modelsKP Z)).total t s
    have hpD : M.mem p D := (sourceRule.domain p).mpr
      ⟨t, ht, s, (sourceRule.params s).mpr ⟨n, hn, hsn⟩, hps⟩
    have hpX : M.mem p X := codeMem hn ht hsn hps
    obtain_dep ⟨q₀, _, hpq⟩ := arrow.1.1.2.2 p hpX
    have code₀ := (arrow.kpair_l Z hω hX hY source target hpq (ruleFixed t ht) hss).mp hps
    have qq : q = q₀ := (kp_pair_l (ZF.modelsKP Z)).unique hqs code₀
    subst q₀
    obtain_dep ⟨x, hx, hpx⟩ := sourceRule.graph.2.2 p hpD
    obtain_dep ⟨y, hy, hxy⟩ := arrow.1.1.2.2 x hx
    exact ⟨y, hy, (rowMem q y).mpr ⟨p, x, hpD, hx, hpx, hpq, hxy⟩⟩
  have graph' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro w hw
      obtain_dep ⟨z, hz, row⟩ := (image w).mp hw
      obtain_dep ⟨p, x, q, y, _, _, _, _, _, hwy⟩ := row
      exact ⟨q, y, hwy⟩
    · intro q y z hy hz
      obtain_dep ⟨p, x, _, _, hpx, hpq, hxy⟩ := (rowMem q y).mp hy
      obtain_dep ⟨p', x', _, _, hpx', hpq', hxy'⟩ := (rowMem q z).mp hz
      have pp : p = p' := arrow.1.2 p p' q hpq hpq'
      subst p'
      have xx : x = x' := sourceRule.graph.1.2 p x x' hpx hpx'
      subst x'
      exact arrow.1.1.1.2 x y z hxy hxy'
    · intro q
      constructor
      · intro hq
        obtain_dep ⟨y, _, hy⟩ := totalRow q hq
        exact ⟨y, hy⟩
      · rintro ⟨y, hy⟩
        obtain_dep ⟨p, x, hp, _, hpx, hpq, _⟩ := (rowMem q y).mp hy
        obtain_dep ⟨t, ht, s, hs, hps⟩ := (sourceRule.domain p).mp hp
        obtain_dep ⟨n, hn, hsn⟩ := (sourceRule.params s).mp hs
        obtain_dep ⟨s', _, hss'⟩ := arrow.1.1.2.2 s (finiteMem hn hsn)
        have code' := (arrow.kpair_l Z hω hX hY source target hpq
          (ruleFixed t ht) hss').mp hps
        exact (domain' q).mpr
          ⟨t, ht, s', (paramsImage s').mpr ⟨s, hs, hss'⟩, code'⟩
    · exact totalRow
  have targetSelect : ∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y K' → Ssk_choice_d (kp_pair_l (ZF.modelsKP Z)) ω d Y u' q y := by
    intro q y hqy
    obtain_dep ⟨p, x, hp, hx, hpx, hpq, hxy⟩ := (rowMem q y).mp hqy
    obtain_dep ⟨t, ht, s, hs, hps⟩ := (sourceRule.domain p).mp hp
    obtain_dep ⟨n, hn, hsn⟩ := (sourceRule.params s).mp hs
    obtain_dep ⟨sImage, _, hssImage⟩ := arrow.1.1.2.2 s (finiteMem hn hsn)
    obtain_dep ⟨V₀, hV₀, hbound⟩ := valueBound hn hsn
    have hsImage := js_reflected_finite_function_l Z hω hX hY source target arrow
      hωX hn hssImage hV₀ hbound
    have codeImage := (arrow.kpair_l Z hω hX hY source target hpq
      (ruleFixed t ht) hssImage).mp hps
    obtain_dep ⟨a, ha, i, hi, hti⟩ := (sourceRule.labels t).mp ht
    obtain_dep ⟨a₀, i₀, t₀, s₀, hti₀, hps₀, choice⟩ := sourceRule.select p x hpx
    obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP Z)).injective hps hps₀
    obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP Z)).injective hti hti₀
    have align : ∀ j p₀ q₀, Rd_entry_d j p₀ s → Rd_entry_d p₀ q₀ e →
        Rd_entry_d j q₀ sImage := by
      intro j p₀ q₀ hjp hpq
      exact js_reflected_finite_align_l Z hω hX hY source target arrow
        hωX hn hsn hssImage hjp hpq
    refine ⟨a, i, t, sImage, hti, codeImage, ?_⟩
    rcases choice with real | ⟨absent, default⟩
    · exact Or.inl (js_reflected_witness_image_on_l Z arrow sourceRule.codes ha hi hn
        hsn hsImage align baseImage hxy real)
    · have yEq : y = u' := arrow.1.1.1.2 u y u' (default ▸ hxy) baseImage
      refine Or.inr ⟨?_, yEq⟩
      rintro ⟨z, hz, witness⟩
      exact absent (js_skolem_witness_exists_reflect_l Z hω source target arrow
        sourceRule.codes baseImage ha hi hn hsn hsImage align ⟨z, hz, witness⟩)
  exact ⟨V', D', K', paramsImage, finiteImage, domain', graph', targetSelect, rowMem⟩

theoremₛ js_skolem_reflected_finitary_hull_iteration_image_l
    {ω c d X R Y S e u u' C V T D K A B H : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (sourceRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω c X u C V T D K)
    (hωX : M.mem ω X)
    (baseImage : Rd_entry_d u u' e)
    (finiteMem : ∀ {n s}, M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X → M.mem s X)
    (codeMem : ∀ {n t s p}, M.mem n ω → M.mem t T →
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X → (kp_pair_l (ZF.modelsKP Z)).Codes p t s → M.mem p X)
    (valueBound : ∀ {n s}, M.mem n ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n X →
      ∃ C₀, M.mem C₀ X ∧ Fn0_d n C₀ s)
    (ruleFixed : ∀ t, M.mem t T → Rd_entry_d t t e)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B) (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X T K A H) :
    ∃ K' J, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e H J ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' B J := by
  obtain_dep ⟨V', D', K', _, _, _, targetGraph, _, rowMem⟩ :=
    js_skolem_reflected_rule_from_table_l Z hω hX hY source target arrow sourceRule
      hωX baseImage finiteMem codeMem valueBound ruleFixed
  have rows : Js_hull_rows_on_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e H Y := by
    intro n t s s' p x y hn ht hs hs' align hp px xy
    have hsX := hs.mono_target_l (kp_pair_l (ZF.modelsKP Z)) hull.2.1
    obtain_dep ⟨g, _, sg⟩ := arrow.1.1.2.2 s (finiteMem hn hsX)
    obtain_dep ⟨C₀, hC₀, hbound⟩ := valueBound hn hsX
    have hfg := js_reflected_finite_function_l Z hω hX hY source target arrow hωX hn sg hC₀ hbound
    have eq : s' = g := (fn0_of_function_l (ZF.modelsKP Z) hs').ext_l Z.1
      (fn0_of_function_l (ZF.modelsKP Z) hfg) (fun i hi => by
        obtain_dep ⟨a, ha, ia⟩ := hsX.2.2 i hi
        obtain_dep ⟨b, _, ab⟩ := arrow.1.1.2.2 a ha
        exact ⟨b, align i a b ia ab,
          js_reflected_finite_align_l Z hω hX hY source target arrow hωX hn hsX sg ia ab⟩)
    subst s'
    obtain_dep ⟨q, _, pq⟩ := arrow.1.1.2.2 p (codeMem hn ht hsX hp)
    have codeQ := (arrow.kpair_l Z hω hX hY source target pq (ruleFixed t ht) sg).mp hp
    exact ⟨q, codeQ, (rowMem q y).mpr ⟨p, x, sourceRule.graph.input_mem_of_pairMember px,
      sourceRule.graph.output_mem_of_pairMember px, px, pq, xy⟩⟩
  obtain_dep ⟨J, image, targetHull⟩ :=
    js_finitary_hull_iteration_image_on_l Z arrow.1 sourceRule.graph targetGraph
      sourceRule.params sourceRule.domain rows seedImage hull
  exact ⟨K', J, image, targetHull⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
