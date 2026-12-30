import YesMetaZFC.Model.SetTheory.EM.FiniteTerm
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCountableSlotNumbering
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Addresses encode a pair of enumeration indices, followed by a finite tag. -/
set_predicate Lcrt_address_d / lcrt_address_m (Code t i j k) in M :=
  ⟪∃ p n q, kpair0_sat_l(p, i, j) ∧ rd_entry0_sat_l(p, n, Code) ∧
    kpair0_sat_l(q, t, n) ∧ rd_entry0_sat_l(q, k, Code)⟫

structure Lcrt_pair_numbering_d (ω W Code : M.Domain) : Prop where
  square : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) W ω ω
  injection : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) Code W ω

private theoremₛ lcrt_pair_numbering_l {ω : M.Domain} (hw : M.IsOmega ω) :
    ∃ W Code, Lcrt_pair_numbering_d Z ω W Code := by
  obtainₛ W, square := ⟪ω × ω⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ e, identity := ⟪idₛ(ω)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain_dep ⟨Code, injective⟩ := ZF.countable_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw
    ⟨e, identity.1⟩ ⟨e, identity.1⟩ square
  exact ⟨W, Code, square, injective⟩

theoremₛ Lcrt_pair_numbering_d.address_l {ω W Code t i j : M.Domain}
    (numbering : Lcrt_pair_numbering_d Z ω W Code)
    (ht : M.mem t ω) (hi : M.mem i ω) (hj : M.mem j ω) :
    ∃ k, M.mem k ω ∧ Lcrt_address_d Code t i j k := by
  obtain_dep ⟨p, hp⟩ := (kp_pair_l (ZF.modelsKP Z)).total i j
  obtain_dep ⟨n, hn, hpn⟩ := numbering.injection.1.2.2 p
    ((numbering.square p).mpr ⟨i, hi, j, hj, hp⟩)
  obtain_dep ⟨q, hq⟩ := (kp_pair_l (ZF.modelsKP Z)).total t n
  obtain_dep ⟨k, hk, hqk⟩ := numbering.injection.1.2.2 q
    ((numbering.square q).mpr ⟨t, ht, n, hn, hq⟩)
  exact ⟨k, hk, p, n, q, hp, hpn, hq, hqk⟩

private theoremₛ Lcrt_pair_numbering_d.decode_l
    {ω W Code t t' i i' j j' k : M.Domain}
    (numbering : Lcrt_pair_numbering_d Z ω W Code)
    (a : Lcrt_address_d Code t i j k) (a' : Lcrt_address_d Code t' i' j' k) :
    t = t' ∧ i = i' ∧ j = j' := by
  obtain_dep ⟨p, n, q, hp, hpn, hq, hqk⟩ := a
  obtain_dep ⟨p', n', q', hp', hpn', hq', hqk'⟩ := a'
  have eq : q' = q := numbering.injection.2 q' q k hqk' hqk
  subst q'
  obtain ⟨et, en⟩ := kpair_injective_l M hq hq'
  subst n'
  have eq : p' = p := numbering.injection.2 p' p n hpn' hpn
  subst p'
  exact ⟨et, kpair_injective_l M hp hp'⟩

private set_predicate Lcrt_observation_d / lcrt_observation_m
    (t₀ t₁ t₂ t₃ t₄ H T Q G t x y) in M :=
  ⟪(esp_eq(t, t₀) ∧ esp_eq(x, y)) ∨
    (esp_eq(t, t₁) ∧ rd_entry0_sat_l(x, y, T)) ∨
    (esp_eq(t, t₂) ∧ rd_entry0_sat_l(x, y, Q)) ∨
    (esp_eq(t, t₃) ∧ rd_entry0_sat_l(x, y, G)) ∨
    (esp_eq(t, t₄) ∧ x ∈ H ∧ y ∈ H ∧ x ∈ y)⟫

private set_predicate Lcrt_bit_d / lcrt_bit_m
    (E Code t₀ t₁ t₂ t₃ t₄ H T Q G k) in M :=
  ⟪∃ t i j x y, Lcrt_address_d(Code, t, i, j, k) ∧
    rd_entry0_sat_l(i, x, E) ∧ rd_entry0_sat_l(j, y, E) ∧
    Lcrt_observation_d(t₀, t₁, t₂, t₃, t₄, H, T, Q, G, t, x, y)⟫

/-- A single real represents equality of enumerated objects, the tree order,
the node-model graph, the edge-map graph and membership order on the height
ordinal.  An edge-map key is the actual pair of stages stored in the graph. -/
structure Lcrt_tree_real_d (ω U H T Q G E W Code C : M.Domain)
    (tag : Fin 5 → M.Domain) : Prop where
  enumeration : Fn0_d ω U E
  onto : ∀ x, M.mem x U → ∃ i, Rd_entry_d i x E
  numbering : Lcrt_pair_numbering_d Z ω W Code
  tag_mem : ∀ r, M.mem (tag r) ω
  tag_injective : Function.Injective tag
  real_subset : M.MemberSubset C ω
  equality_read : ∀ {i j k x y}, Lcrt_address_d Code (tag 0) i j k →
    Rd_entry_d i x E → Rd_entry_d j y E → (M.mem k C ↔ x = y)
  tree_read : ∀ {i j k x y}, Lcrt_address_d Code (tag 1) i j k →
    Rd_entry_d i x E → Rd_entry_d j y E → (M.mem k C ↔ Rd_entry_d x y T)
  model_read : ∀ {i j k x y}, Lcrt_address_d Code (tag 2) i j k →
    Rd_entry_d i x E → Rd_entry_d j y E → (M.mem k C ↔ Rd_entry_d x y Q)
  map_read : ∀ {i j k x y}, Lcrt_address_d Code (tag 3) i j k →
    Rd_entry_d i x E → Rd_entry_d j y E → (M.mem k C ↔ Rd_entry_d x y G)
  height_read : ∀ {i j k x y}, Lcrt_address_d Code (tag 4) i j k →
    Rd_entry_d i x E → Rd_entry_d j y E →
    (M.mem k C ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)

/-- Separation on the actual omega yields a tagged real.  Neither the
enumeration of the common carrier nor the coding of relation keys needs to
be injective.  The number assigned to a tagged address is injective. -/
theoremₛ lcrt_tree_real_exists_l {ω U H T Q G E : M.Domain}
    (hw : M.IsOmega ω) (e : Fn0_d ω U E)
    (onto : ∀ x, M.mem x U → ∃ i, Rd_entry_d i x E) :
    ∃ W Code C tag, Lcrt_tree_real_d Z ω U H T Q G E W Code C tag := by
  obtain_dep ⟨W, Code, number⟩ := lcrt_pair_numbering_l Z hw
  obtain_dep ⟨tag, nums⟩ := wt_collect_l
    (fun r : Fin 5 => num_exists_l (ZF.modelsKP Z) r.val)
  have tags : Function.Injective tag := fun i j eq =>
    Fin.ext (num_injective_l (ZF.modelsKP Z) (nums i) (eq.symm ▸ nums j))
  let t₀ := tag 0
  let t₁ := tag 1
  let t₂ := tag 2
  let t₃ := tag 3
  let t₄ := tag 4
  obtainₛ C, spec := ⟪k ∈ ω | Lcrt_bit_d(E, Code, t₀, t₁, t₂, t₃, t₄, H, T, Q, G, k)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have read {t i j k x y : M.Domain} (a : Lcrt_address_d Code t i j k)
      (ex : Rd_entry_d i x E) (ey : Rd_entry_d j y E) :
      M.mem k C ↔ Lcrt_observation_d t₀ t₁ t₂ t₃ t₄ H T Q G t x y := by
    have hk : M.mem k ω := by
      obtain_dep ⟨p, n, q, _, _, _, hqk⟩ := a
      exact number.injection.1.output_mem_of_pairMember hqk
    constructor
    · intro bit
      obtain_dep ⟨t', i', j', x', y', a', ex', ey', observed⟩ := ((spec k).mp bit).2
      obtain ⟨ht, hi, hj⟩ := number.decode_l Z a a'
      subst t' i' j'
      have fn := fn0_function_l (ZF.modelsKP Z) e
      have eqx : x' = x := fn.1.2 i x' x ex' ex
      have eqy : y' = y := fn.1.2 j y' y ey' ey
      subst x' y'
      exact observed
    · intro observed
      exact (spec k).mpr ⟨hk, t, i, j, x, y, a, ex, ey, observed⟩
  refine ⟨W, Code, C, tag, e, onto, number, fun r => num_mem_l Z.1 hw (nums r), tags,
    fun k hk => ((spec k).mp hk).1, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro i j k x y address ex ey
    refine (read address ex ey).trans ?_
    simp [Lcrt_observation_d, t₀, t₁, t₂, t₃, t₄, tags.eq_iff]

/-- For any addressed query the complement is the exact negative bit. -/
theoremₛ Lcrt_tree_real_d.tree_negative_l {ω U H T Q G E W Code C : M.Domain}
    {tag : Fin 5 → M.Domain} (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    {i j k x y : M.Domain} (a : Lcrt_address_d Code (tag 1) i j k)
    (ex : Rd_entry_d i x E) (ey : Rd_entry_d j y E) :
    ¬ M.mem k C ↔ ¬ Rd_entry_d x y T :=
  not_congr (real.tree_read a ex ey)

/-- Both map bits are read against the actual indexed map graph.  In
particular, obtaining an edge-map value never requires choosing which
particular code for a pair of stages was used by the enumeration. -/
theoremₛ Lcrt_tree_real_d.indexed_map_read_l {ω U H T Q G E W Code C : M.Domain}
    {tag : Fin 5 → M.Domain} (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    {i j k p s t f : M.Domain} (a : Lcrt_address_d Code (tag 3) i j k)
    (ep : Rd_entry_d i p E) (ef : Rd_entry_d j f E) (hp : KPair_d M p s t) :
    (M.mem k C ↔ It_map_d G s t f) ∧ (¬ M.mem k C ↔ ¬ It_map_d G s t f) := by
  have read : M.mem k C ↔ It_map_d G s t f := (real.map_read a ep ef).trans
    ⟨fun entry => ⟨p, hp, entry⟩, fun read => by
      obtain_dep ⟨q, hq, entry⟩ := read
      exact kpair_unique_l M Z.1 hq hp ▸ entry⟩
  exact ⟨read, not_congr read⟩

/-- Equal middle values may have different enumeration indices.  The
equality channel identifies them before composing the two actual tree edges,
and the composite is reflected back to its addressed real bit. -/
theoremₛ Lcrt_tree_real_d.tree_trans_l {ω U H T Q G E W Code C δ : M.Domain}
    {tag : Fin 5 → M.Domain} (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    (order : It_order_d δ T) {i j j' l k₁ k₂ k₃ ke x y y' z : M.Domain}
    (ex : Rd_entry_d i x E) (ey : Rd_entry_d j y E)
    (ey' : Rd_entry_d j' y' E) (ez : Rd_entry_d l z E)
    (a₁ : Lcrt_address_d Code (tag 1) i j k₁) (a₂ : Lcrt_address_d Code (tag 1) j' l k₂)
    (a₃ : Lcrt_address_d Code (tag 1) i l k₃) (ae : Lcrt_address_d Code (tag 0) j j' ke)
    (b₁ : M.mem k₁ C) (b₂ : M.mem k₂ C) (be : M.mem ke C) :
    Rd_entry_d x z T ∧ M.mem k₃ C := by
  have eq := (real.equality_read ae ey ey').mp be
  subst y'
  have edge := order.trans x y z ((real.tree_read a₁ ex ey).mp b₁)
    ((real.tree_read a₂ ey' ez).mp b₂)
  exact ⟨edge, (real.tree_read a₃ ex ez).mpr edge⟩

/-- A native tree edge supplies an actual map row.  Enumerating the key and
its map value gives a positive bit for that same edge-map entry. -/
theoremₛ Lcrt_tree_real_d.map_bit_of_tree_edge_l {ω U H T Q G E W Code C δ : M.Domain}
    {tag : Fin 5 → M.Domain} (real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω δ T Q G)
    (keys : M.MemberSubset T U)
    (maps : ∀ p f, Rd_entry_d p f G → M.mem f U)
    {s t : M.Domain} (edge : Rd_entry_d s t T) :
    ∃ p f i j k, KPair_d M p s t ∧ Rd_entry_d i p E ∧ Rd_entry_d j f E ∧
      Lcrt_address_d Code (tag 3) i j k ∧ M.mem k C ∧ It_map_d G s t f := by
  obtain_dep ⟨p, hp, pT⟩ := edge
  obtain_dep ⟨f, hpf⟩ := (diagram.map_domain p).mp pT
  obtain_dep ⟨i, epi⟩ := real.onto p (keys p pT)
  obtain_dep ⟨j, efj⟩ := real.onto f (maps p f hpf)
  obtain_dep ⟨k, _, a⟩ := real.numbering.address_l Z (real.tag_mem 3)
    (real.enumeration.bound_l epi).1 (real.enumeration.bound_l efj).1
  have hf : It_map_d G s t f := ⟨p, hp, hpf⟩
  exact ⟨p, f, i, j, k, hp, epi, efj, a,
    (real.indexed_map_read_l Z a epi efj hp).1.mpr hf, hf⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
