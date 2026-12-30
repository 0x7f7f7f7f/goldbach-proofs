import YesMetaZFC.Model.Arithmetic.PrimitiveRecursive.NatPairing
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseRealCode


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal
open Logic FirstOrder Logic.Arithmetic
open YesMetaZFC.Model.Arithmetic.PrimitiveRecursive

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The fixed first-order pairing table, without a choice of an injection of
`ω × ω` into `ω`. -/
noncomputable def ara_pair_l (i j : Nat) : Nat := NatPairing.pair_l i j

/-- The arithmetic address used by the Round 92 real code: first pair the two
enumeration indices, then pair that value with the observation tag. -/
noncomputable def ara_address_l (tag i j : Nat) : Nat :=
  NatPairing.pair_l tag (ara_pair_l i j)

theoremₛ ara_pair_graph_l (i j : Nat) :
    YesMetaZFC.Model.Arithmetic.Pairing.graph_l (ℳ := YesMetaZFC.Model.Arithmetic.standard_m) i j (ara_pair_l i j) := by
  exact pair_standard_m i j

theoremₛ ara_pair_injective_l {i j i' j' : Nat}
    (h : ara_pair_l i j = ara_pair_l i' j') : i = i' ∧ j = j' := by
  have decoded : (i, j) = (i', j') := by
    simpa only [ara_pair_l, unpair_pair_l] using congrArg NatPairing.unpair_l h
  exact ⟨congrArg Prod.fst decoded, congrArg Prod.snd decoded⟩

theoremₛ ara_address_injective_l {tag i j tag' i' j' : Nat}
    (h : ara_address_l tag i j = ara_address_l tag' i' j') :
    tag = tag' ∧ i = i' ∧ j = j' := by
  obtain ⟨htag, hpair⟩ := ara_pair_injective_l h
  subst tag'
  obtain ⟨hi, hj⟩ := ara_pair_injective_l hpair
  exact ⟨rfl, hi, hj⟩

/-- A measured arithmetic-address oracle.  `pair_graph` is the synchronization
with the fixed external pairing table; in particular it is not an arbitrary
injection of the square.  The inherited numbering is only the internal graph
interface used by the existing real-code consumer. -/
structure Ara_arithmetic_address_d (ω W Code : M.Domain) : Prop
    extends Lcrt_pair_numbering_d Z ω W Code where
  numeral_onto : ∀ i, M.mem i ω → ∃ n, Num_d n i
  code_domain : ∀ p k, Rd_entry_d p k Code →
    ∃ i j, M.mem i ω ∧ M.mem j ω ∧ (kp_pair_l (ZF.modelsKP Z)).Codes p i j
  pair_graph : ∀ i j p k, M.mem i ω → M.mem j ω → (kp_pair_l (ZF.modelsKP Z)).Codes p i j →
    (Rd_entry_d p k Code ↔
      ∃ m n, Num_d m i ∧ Num_d n j ∧ Num_d (ara_pair_l m n) k)

theoremₛ Ara_arithmetic_address_d.numerals_of_address_l
    {ω W Code t i j k : M.Domain}
    (oracle : Ara_arithmetic_address_d Z ω W Code)
    (address : Lcrt_address_d Code t i j k) :
    ∃ tag left right, Num_d tag t ∧ Num_d left i ∧ Num_d right j ∧
      Num_d (ara_address_l tag left right) k := by
  obtain_dep ⟨p, n, q, hp, hpn, hq, hqk⟩ := address
  have hpW := oracle.injection.1.input_mem_of_pairMember hpn
  have hqW := oracle.injection.1.input_mem_of_pairMember hqk
  obtain_dep ⟨i', hi, j', hj, hp_square⟩ := (oracle.square p).mp hpW
  obtain_dep ⟨t', ht, n', hnω, hq_square⟩ := (oracle.square q).mp hqW
  obtain ⟨hi_eq, hj_eq⟩ := kpair_injective_l M hp hp_square
  obtain ⟨ht_eq, hn_eq⟩ := kpair_injective_l M hq hq_square
  subst i' j' t' n'
  obtain_dep ⟨left, right, hleft, hright, hpair⟩ :=
    (oracle.pair_graph i j p n hi hj hp_square).mp hpn
  obtain_dep ⟨tag, middle, htag, hmiddle, haddress⟩ :=
    (oracle.pair_graph t n q k ht hnω hq_square).mp hqk
  have same : middle = ara_pair_l left right :=
    num_injective_l (ZF.modelsKP Z) hmiddle hpair
  subst middle
  exact ⟨tag, left, right, htag, hleft, hright, haddress⟩

theoremₛ Ara_arithmetic_address_d.address_of_numerals_l
    {ω W Code t i j k : M.Domain}
    (oracle : Ara_arithmetic_address_d Z ω W Code) (hw : M.IsOmega ω)
    {tag left right : Nat} (htag : Num_d tag t) (hleft : Num_d left i)
    (hright : Num_d right j) (hk : Num_d (ara_address_l tag left right) k) :
    Lcrt_address_d Code t i j k := by
  have hi : M.mem i ω := num_mem_l Z.1 hw hleft
  have hj : M.mem j ω := num_mem_l Z.1 hw hright
  have ht : M.mem t ω := num_mem_l Z.1 hw htag
  obtain_dep ⟨p, hp⟩ := (kp_pair_l (ZF.modelsKP Z)).total i j
  obtain_dep ⟨n, hn⟩ := num_exists_l (ZF.modelsKP Z) (ara_pair_l left right)
  have hnω : M.mem n ω := num_mem_l Z.1 hw hn
  have hpn : Rd_entry_d p n Code :=
    (oracle.pair_graph i j p n hi hj hp).mpr ⟨left, right, hleft, hright, hn⟩
  obtain_dep ⟨q, hq⟩ := (kp_pair_l (ZF.modelsKP Z)).total t n
  obtain_dep ⟨k', hk'⟩ := num_exists_l (ZF.modelsKP Z) (ara_address_l tag left right)
  have hqk' : Rd_entry_d q k' Code :=
    (oracle.pair_graph t n q k' ht hnω hq).mpr
      ⟨tag, ara_pair_l left right, htag, hn, hk'⟩
  have same : k' = k := num_unique_l Z.1 hk' hk
  subst k'
  exact ⟨p, n, q, hp, hpn, hq, hqk'⟩

theoremₛ Ara_arithmetic_address_d.fixed_address_l
    {ω W Code t i j : M.Domain}
    (oracle : Ara_arithmetic_address_d Z ω W Code) (hw : M.IsOmega ω)
    {tag left right : Nat} (htag : Num_d tag t) (hleft : Num_d left i)
    (hright : Num_d right j) :
    ∃ k, Num_d (ara_address_l tag left right) k ∧ Lcrt_address_d Code t i j k := by
  obtain_dep ⟨k, hk⟩ := num_exists_l (ZF.modelsKP Z) (ara_address_l tag left right)
  exact ⟨k, hk, oracle.address_of_numerals_l Z hw htag hleft hright hk⟩

theoremₛ Ara_arithmetic_address_d.address_decode_l
    {ω W Code t t' i i' j j' k : M.Domain}
    (oracle : Ara_arithmetic_address_d Z ω W Code)
    (address : Lcrt_address_d Code t i j k)
    (address' : Lcrt_address_d Code t' i' j' k) :
    t = t' ∧ i = i' ∧ j = j' := by
  obtain_dep ⟨tag, left, right, htag, hleft, hright, hk⟩ :=
    oracle.numerals_of_address_l Z address
  obtain_dep ⟨tag', left', right', htag', hleft', hright', hk'⟩ :=
    oracle.numerals_of_address_l Z address'
  have hk_eq : ara_address_l tag left right = ara_address_l tag' left' right' :=
    num_injective_l (ZF.modelsKP Z) hk hk'
  obtain ⟨htag_eq, hleft_eq, hright_eq⟩ := ara_address_injective_l hk_eq
  subst tag' left' right'
  exact ⟨num_unique_l Z.1 htag htag', num_unique_l Z.1 hleft hleft', num_unique_l Z.1 hright hright'⟩

/-- Equal standard tags and indices determine the same internal address.  This
is the synchronization used when the same real is read in another transitive
omega copy. -/
theoremₛ Ara_arithmetic_address_d.synchronized_address_l
    {ω W Code t t' i i' j j' k k' : M.Domain}
    (oracle : Ara_arithmetic_address_d Z ω W Code)
    {tag left right : Nat} (htag : Num_d tag t) (htag' : Num_d tag t')
    (hleft : Num_d left i) (hleft' : Num_d left i')
    (hright : Num_d right j) (hright' : Num_d right j')
    (address : Lcrt_address_d Code t i j k)
    (address' : Lcrt_address_d Code t' i' j' k') : k = k' := by
  obtain_dep ⟨tag₀, left₀, right₀, htag₀, hleft₀, hright₀, hk⟩ :=
    oracle.numerals_of_address_l Z address
  obtain_dep ⟨tag₁, left₁, right₁, htag₁, hleft₁, hright₁, hk'⟩ :=
    oracle.numerals_of_address_l Z address'
  have hinput_tag : tag₀ = tag := num_injective_l (ZF.modelsKP Z) htag₀ htag
  have hinput_tag' : tag₁ = tag := num_injective_l (ZF.modelsKP Z) htag₁ htag'
  have hinput_left : left₀ = left := num_injective_l (ZF.modelsKP Z) hleft₀ hleft
  have hinput_left' : left₁ = left := num_injective_l (ZF.modelsKP Z) hleft₁ hleft'
  have hinput_right : right₀ = right := num_injective_l (ZF.modelsKP Z) hright₀ hright
  have hinput_right' : right₁ = right := num_injective_l (ZF.modelsKP Z) hright₁ hright'
  subst tag₁ left₁ right₁
  subst tag₀ left₀ right₀
  exact num_unique_l Z.1 hk hk'

/-- The fixed graph is unique: two measured oracles have the same code set,
even when their inherited square presentations differ. -/
theoremₛ Ara_arithmetic_address_d.code_unique_l (hE : Extensional M)
    {ω W W' Code Code' : M.Domain}
    (oracle : Ara_arithmetic_address_d Z ω W Code)
    (oracle' : Ara_arithmetic_address_d Z ω W' Code') : Code = Code' := by
  have sub {A B S T : M.Domain} (left : Ara_arithmetic_address_d Z ω S A)
      (right : Ara_arithmetic_address_d Z ω T B) (r : M.Domain) (hr : M.mem r A) :
      M.mem r B := by
    obtain_dep ⟨p, k, hcodes⟩ := left.injection.1.1.1 r hr
    have hpk : Rd_entry_d p k A := ⟨r, hcodes, hr⟩
    obtain_dep ⟨i, j, hi, hj, hp⟩ := left.code_domain p k hpk
    obtain_dep ⟨m, n, hm, hn, hmn⟩ := (left.pair_graph i j p k hi hj hp).mp hpk
    have hpk' : Rd_entry_d p k B :=
      (right.pair_graph i j p k hi hj hp).mpr ⟨m, n, hm, hn, hmn⟩
    obtain_dep ⟨r', hr'codes, hr'⟩ := hpk'
    have same : r' = r := kpair_unique_l M hE hr'codes hcodes
    exact same ▸ hr'
  exact hE.eq_of_same_members Code Code' fun r => ⟨sub oracle oracle' r, sub oracle' oracle r⟩

/-- The synchronization is independent of the chosen square presentation and
of the measured code set used to represent the fixed graph. -/
theoremₛ Ara_arithmetic_address_d.synchronized_address_across_l
    (hE : Extensional M) {ω W W' Code Code' t t' i i' j j' k k' : M.Domain}
    (first : Ara_arithmetic_address_d Z ω W Code)
    (second : Ara_arithmetic_address_d Z ω W' Code')
    {tag left right : Nat} (htag : Num_d tag t) (htag' : Num_d tag t')
    (hleft : Num_d left i) (hleft' : Num_d left i')
    (hright : Num_d right j) (hright' : Num_d right j')
    (address : Lcrt_address_d Code t i j k)
    (address' : Lcrt_address_d Code' t' i' j' k') : k = k' := by
  have same : Code = Code' := first.code_unique_l Z hE second
  subst Code'
  exact first.synchronized_address_l Z htag htag' hleft hleft' hright hright'
    address address'

private set_predicate Ara_observation_d / ara_observation_m
    (t₀ t₁ t₂ t₃ t₄ H T Q G t x y) in M :=
  ⟪(esp_eq(t, t₀) ∧ esp_eq(x, y)) ∨
    (esp_eq(t, t₁) ∧ rd_entry0_sat_l(x, y, T)) ∨
    (esp_eq(t, t₂) ∧ rd_entry0_sat_l(x, y, Q)) ∨
    (esp_eq(t, t₃) ∧ rd_entry0_sat_l(x, y, G)) ∨
    (esp_eq(t, t₄) ∧ x ∈ H ∧ y ∈ H ∧ x ∈ y)⟫

private set_predicate Ara_bit_d / ara_bit_m
    (E Code t₀ t₁ t₂ t₃ t₄ H T Q G k) in M :=
  ⟪∃ t i j x y, Lcrt_address_d(Code, t, i, j, k) ∧
    rd_entry0_sat_l(i, x, E) ∧ rd_entry0_sat_l(j, y, E) ∧
    Ara_observation_d(t₀, t₁, t₂, t₃, t₄, H, T, Q, G, t, x, y)⟫

/-- The Round 92 real together with its measured fixed-pairing oracle. -/
structure Ara_tree_real_d (ω U H T Q G E W Code C : M.Domain)
    (tag : Fin 5 → M.Domain) : Prop where
  real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag
  oracle : Ara_arithmetic_address_d Z ω W Code

/-- Separation constructs the tagged real over the fixed arithmetic address.
No choice of a pairing table occurs in the construction or in readback. -/
theoremₛ ara_tree_real_exists_l {ω U H T Q G E W Code : M.Domain}
    (hw : M.IsOmega ω) (e : Fn0_d ω U E)
    (onto : ∀ x, M.mem x U → ∃ i, Rd_entry_d i x E)
    (oracle : Ara_arithmetic_address_d Z ω W Code) :
    ∃ C tag, Ara_tree_real_d Z ω U H T Q G E W Code C tag := by
  obtain_dep ⟨tag, nums⟩ := wt_collect_l
    (fun r : Fin 5 => num_exists_l (ZF.modelsKP Z) r.val)
  have tags : Function.Injective tag := fun i j eq =>
    Fin.ext (num_injective_l (ZF.modelsKP Z) (nums i) (eq.symm ▸ nums j))
  let t₀ := tag 0
  let t₁ := tag 1
  let t₂ := tag 2
  let t₃ := tag 3
  let t₄ := tag 4
  obtainₛ C, spec := ⟪k ∈ ω | Ara_bit_d(E, Code, t₀, t₁, t₂, t₃, t₄, H, T, Q, G, k)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have read {t i j k x y : M.Domain} (a : Lcrt_address_d Code t i j k)
      (ex : Rd_entry_d i x E) (ey : Rd_entry_d j y E) :
      M.mem k C ↔ Ara_observation_d t₀ t₁ t₂ t₃ t₄ H T Q G t x y := by
    have hk : M.mem k ω := by
      obtain_dep ⟨p, n, q, _, _, _, hqk⟩ := a
      exact oracle.injection.1.output_mem_of_pairMember hqk
    constructor
    · intro bit
      obtain_dep ⟨t', i', j', x', y', a', ex', ey', observed⟩ := ((spec k).mp bit).2
      obtain ⟨ht, hi, hj⟩ := oracle.address_decode_l Z a a'
      subst t' i' j'
      have fn := fn0_function_l (ZF.modelsKP Z) e
      have eqx : x' = x := fn.1.2 i x' x ex' ex
      have eqy : y' = y := fn.1.2 j y' y ey' ey
      subst x' y'
      exact observed
    · intro observed
      exact (spec k).mpr ⟨hk, t, i, j, x, y, a, ex, ey, observed⟩
  have real : Lcrt_tree_real_d Z ω U H T Q G E W Code C tag := by
    refine ⟨e, onto, oracle.toLcrt_pair_numbering_d, fun r => num_mem_l Z.1 hw (nums r), tags,
      fun k hk => ((spec k).mp hk).1, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      intro i j k x y address ex ey
      refine (read address ex ey).trans ?_
      simp [Ara_observation_d, t₀, t₁, t₂, t₃, t₄, tags.eq_iff]
  exact ⟨C, tag, real, oracle⟩

/-- The existing Round 92 map-bit consumer, with the fixed arithmetic address
made explicit in its output. -/
theoremₛ Ara_tree_real_d.fixed_map_bit_of_tree_edge_l
    {ω U H T Q G E W Code C δ : M.Domain} {tag : Fin 5 → M.Domain}
    (real : Ara_tree_real_d Z ω U H T Q G E W Code C tag)
    (hw : M.IsOmega ω)
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) ω δ T Q G)
    (keys : M.MemberSubset T U)
    (maps : ∀ p f, Rd_entry_d p f G → M.mem f U)
    {s t : M.Domain} (edge : Rd_entry_d s t T) :
    ∃ p f i j k tag₀ left right,
      KPair_d M p s t ∧ Rd_entry_d i p E ∧ Rd_entry_d j f E ∧
      Lcrt_address_d Code (tag 3) i j k ∧ M.mem k C ∧ It_map_d G s t f ∧
      Num_d tag₀ (tag 3) ∧ Num_d left i ∧ Num_d right j ∧
      Num_d (ara_address_l tag₀ left right) k := by
  obtain_dep ⟨p, hp, pT⟩ := edge
  obtain_dep ⟨f, hpf⟩ := (diagram.map_domain p).mp pT
  obtain_dep ⟨i, epi⟩ := real.real.onto p (keys p pT)
  obtain_dep ⟨j, efj⟩ := real.real.onto f (maps p f hpf)
  obtain_dep ⟨tag₀, htag⟩ := real.oracle.numeral_onto (tag 3) (real.real.tag_mem 3)
  obtain_dep ⟨left, hleft⟩ := real.oracle.numeral_onto i
    (real.real.enumeration.bound_l epi).1
  obtain_dep ⟨right, hright⟩ := real.oracle.numeral_onto j
    (real.real.enumeration.bound_l efj).1
  obtain_dep ⟨k, haddress, address⟩ :=
    real.oracle.fixed_address_l Z hw htag hleft hright
  have hf : It_map_d G s t f := ⟨p, hp, hpf⟩
  have hk : M.mem k C :=
    (real.real.indexed_map_read_l Z address epi efj hp).1.mpr hf
  exact ⟨p, f, i, j, k, tag₀, left, right, hp, epi, efj, address, hk, hf,
    htag, hleft, hright, haddress⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
