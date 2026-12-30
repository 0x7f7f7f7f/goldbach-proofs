import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableCoordinatePullback.CoverCountableCoordinates

/-! # 两根普通代表和测度查询的互斥编号

同一个 ω×ω 单射按三个不同的标签安排两根和查询。内部反向函数读回原编号，
并给出覆盖整个 ω 的实际列，因而普通代表的原数据可沿同一图重编号。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private structure Jcn_pair_numbering_d (ω W Code Back : M.Domain) : Prop where
  square : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) W ω ω
  code : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) Code W ω
  back : Fn0_d ω ω Back
  reads : ∀ p t i k, KPair_d M p t i → Rd_entry_d p k Code → Rd_entry_d k i Back

private theoremₛ jcn_pair_numbering_l {ω z : M.Domain} (hw : M.IsOmega ω) (zω : M.mem z ω) :
    ∃ W Code Back, Jcn_pair_numbering_d Z ω W Code Back := by
  obtainₛ W, square := ⟪ω × ω⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ Id, identity := ⟪idₛ(ω)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtain ⟨Code, code⟩ := ZF.countable_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw ⟨Id, identity.1⟩ ⟨Id, identity.1⟩ square
  obtain_dep ⟨p₀, zz⟩ := (kp_pair_l (ZF.modelsKP Z)).total z z
  obtain_dep ⟨R, rF, retract⟩ := ZF.injection_retract_l (kp_pair_l (ZF.modelsKP Z)) Z code (fun _ h => h) ((square p₀).mpr ⟨z, zω, z, zω, zz⟩)
  obtainₛ Right, right, read := ⟪p ∈ W ↦ i ∈ ω | ∃ t ∈ ω, kpair0_sat_l(p, t, i)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro p hp
    obtain_dep ⟨t, ht, i, _, pair⟩ := (square p).mp hp
    exact ⟨i, t, ht, pair⟩
  case unique =>
    intro p _ i j hi hj
    obtain_dep ⟨_, _, pi⟩ := hi
    obtain_dep ⟨_, _, pj⟩ := hj
    exact (kpair_injective_l M pi pj).2
  case bound =>
    intro p i hp hi
    obtain_dep ⟨_, _, pi⟩ := hi
    obtain_dep ⟨_, _, j, hj, pj⟩ := (square p).mp hp
    exact (kpair_injective_l M pj pi).2 ▸ hj
  have r := fn0_of_function_l (ZF.modelsKP Z) rF
  have rightF := fn0_of_function_l (ZF.modelsKP Z) right
  obtain_dep ⟨Back, back⟩ := cp0_exists_l (ZF.modelsKP Z) r rightF
  refine ⟨W, Code, Back, ⟨square, code, back.1, ?_⟩⟩
  intro p t i k pair pk
  have hp := code.1.input_mem_of_pairMember pk
  obtain_dep ⟨t', ht', _, _, pair'⟩ := (square p).mp hp
  have ht : M.mem t ω := (kpair_injective_l M pair' pair).1 ▸ ht'
  exact (back.entry_l r rightF).mpr ⟨p, retract p k pk, (read p i).mpr ⟨hp, t, ht, pair⟩⟩

private set_predicate Jcn_tagged_d / jcn_tagged_m (E Code t x k) in M :=
  ⟪∃ i p, rd_entry0_sat_l(x, i, E) ∧ kpair0_sat_l(p, t, i) ∧ rd_entry0_sat_l(p, k, Code)⟫

private theoremₛ jcn_tag_l {ω W Code Back X E t : M.Domain}
    (num : Jcn_pair_numbering_d Z ω W Code Back) (fE : Fn0_d X ω E) (ht : M.mem t ω) :
    ∃ F, Fn0_d X ω F ∧ ∀ x k, Rd_entry_d x k F ↔ Jcn_tagged_d E Code t x k := by
  obtainₛ F, fn, read := ⟪x ∈ X ↦ k ∈ ω | Jcn_tagged_d(E, Code, t, x, k)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x hx
    obtain_dep ⟨i, hi, xi⟩ := fE.2.1 x hx
    obtain_dep ⟨p, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total t i
    obtain_dep ⟨k, _, pk⟩ := num.code.1.2.2 p ((num.square p).mpr ⟨t, ht, i, hi, pair⟩)
    exact ⟨k, i, p, xi, pair, pk⟩
  case unique =>
    intro x _ k l hk hl
    obtain_dep ⟨i, p, xi, pi, pk⟩ := hk
    obtain_dep ⟨j, q, xj, qj, ql⟩ := hl
    have same : i = j := (fn0_function_l (ZF.modelsKP Z) fE).1.2 x i j xi xj
    subst j
    have same := kpair_unique_l M Z.1 pi qj
    subst q
    exact num.code.1.1.2 p k l pk ql
  case bound =>
    intro x k _ hx
    obtain_dep ⟨_, _, _, _, pk⟩ := hx
    exact num.code.1.output_mem_of_pairMember pk
  refine ⟨F, fn0_of_function_l (ZF.modelsKP Z) fn, fun x k => (read x k).trans ⟨And.right, ?_⟩⟩
  intro tagged
  obtain_dep ⟨i, p, xi, pair, code⟩ := tagged
  exact ⟨(fE.bound_l xi).1, i, p, xi, pair, code⟩

/-- 三个区段共享同一个原编号回读。普通列可直接交给共同坐标回拉。 -/
structure Js_countable_reserved_slots_d (ω Q Atoms Raw X₀ X₁ E₀ E₁ S C U A B G
    Slots Rows J₀ J₁ A' B' G' Tag Back : M.Domain) : Prop where
  slots : M.MemberSubset Slots ω
  rows : Fn0_d Slots Atoms Rows
  left : Fn0_d X₀ ω J₀
  right : Fn0_d X₁ ω J₁
  query : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) Tag Q ω
  query_rows : ∀ k p, Rd_entry_d k p Rows ↔ ∃ q, Rd_entry_d q k Tag ∧ Rd_entry_d q p Raw
  disjoint : ∀ x y k, Rd_entry_d x k J₀ → Rd_entry_d y k J₁ → False
  outside₀ : ∀ x k, Rd_entry_d x k J₀ → ¬ M.mem k Slots
  outside₁ : ∀ x k, Rd_entry_d x k J₁ → ¬ M.mem k Slots
  back : Fn0_d ω ω Back
  read_left : ∀ x k, Rd_entry_d x k J₀ → ∃ i, Rd_entry_d x i E₀ ∧ Rd_entry_d k i Back
  read_right : ∀ x k, Rd_entry_d x k J₁ → ∃ i, Rd_entry_d x i E₁ ∧ Rd_entry_d k i Back
  put_left : ∀ x i, Rd_entry_d x i E₀ → ∃ k, Rd_entry_d x k J₀ ∧ Rd_entry_d k i Back
  put_right : ∀ x i, Rd_entry_d x i E₁ → ∃ k, Rd_entry_d x k J₁ ∧ Rd_entry_d k i Back
  supports : Cp0_d ω ω S Back A A'
  tests : Cp0_d ω ω C Back B B'
  functions : Cp0_d ω ω U Back G G'

/-- 从可数查询域和原根编号构造三个互斥区段，重新编号三条普通代表列。 -/
theoremₛ js_cover_countable_reserve_slots_l
    {ω Q Atoms Raw X₀ X₁ E₀ E₁ S C U A B G : M.Domain}
    (hw : M.IsOmega ω) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Q ω) (raw : Fn0_d Q Atoms Raw)
    (left : Fn0_d X₀ ω E₀) (right : Fn0_d X₁ ω E₁)
    (aF : Fn0_d ω S A) (bF : Fn0_d ω C B) (gF : Fn0_d ω U G) :
    ∃ Slots Rows J₀ J₁ A' B' G' Tag Back,
      Js_countable_reserved_slots_d Z ω Q Atoms Raw X₀ X₁ E₀ E₁ S C U A B G Slots Rows J₀ J₁ A' B' G' Tag Back := by
  obtain_dep ⟨z, _, hz⟩ := hw.1.1
  obtain_dep ⟨o, zo, ho⟩ := hw.1.2 z hz
  obtain_dep ⟨t, ot, ht⟩ := hw.1.2 o ho
  have ord := hw.isOrdinal (ZF.modelsKP Z)
  have neZO : z ≠ o := fun eq => ord.wellOrder.linear.irrefl o ho (eq ▸ zo.predecessor_mem)
  have neOT : o ≠ t := fun eq => ord.wellOrder.linear.irrefl t ht (eq ▸ ot.predecessor_mem)
  have zt : M.mem z t := (ot z).mpr (Or.inl zo.predecessor_mem)
  have neZT : z ≠ t := fun eq => ord.wellOrder.linear.irrefl t ht (eq ▸ zt)
  obtain_dep ⟨W, Code, Back, num⟩ := jcn_pair_numbering_l Z hw hz
  obtain_dep ⟨Qnum, inj⟩ := small
  obtain_dep ⟨J₀, f₀, read₀⟩ := jcn_tag_l Z num left hz
  obtain_dep ⟨J₁, f₁, read₁⟩ := jcn_tag_l Z num right ho
  obtain_dep ⟨Tag, tag, readTag⟩ := jcn_tag_l Z num (fn0_of_function_l (ZF.modelsKP Z) inj.1) ht
  have collision {E F a b x y k} (h : Jcn_tagged_d E Code a x k) (h' : Jcn_tagged_d F Code b y k) : a = b := by
    obtain_dep ⟨_, p, _, hp, pk⟩ := h
    obtain_dep ⟨_, q, _, hq, qk⟩ := h'
    have eq := num.code.2 p q k pk qk
    exact (kpair_injective_l M hp (eq.symm ▸ hq)).1
  have tagInj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) Tag Q ω := ⟨fn0_function_l (ZF.modelsKP Z) tag, fun q r k qk rk => by
    obtain_dep ⟨i, p, qi, pi, pk⟩ := (readTag q k).mp qk
    obtain_dep ⟨j, s, rj, sj, sk⟩ := (readTag r k).mp rk
    have eq := num.code.2 p s k pk sk
    have eq := (kpair_injective_l M pi (eq.symm ▸ sj)).2
    exact inj.2 q r i qi (eq.symm ▸ rj)⟩
  obtainₛ Slots, inSlots := ⟪k ∈ ω | ∃ q ∈ Q, rd_entry0_sat_l(q, k, Tag)⟫
  obtainₛ Rows, fnRows, row := ⟪k ∈ Slots ↦ p ∈ Atoms |
    ∃ q ∈ Q, rd_entry0_sat_l(q, k, Tag) ∧ rd_entry0_sat_l(q, p, Raw)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro k hk
    obtain_dep ⟨_, q, hq, qk⟩ := (inSlots k).mp hk
    obtain_dep ⟨p, _, qp⟩ := raw.2.1 q hq
    exact ⟨p, q, hq, qk, qp⟩
  case unique =>
    intro k _ p s hp hs
    obtain_dep ⟨q, _, qk, qp⟩ := hp
    obtain_dep ⟨r, _, rk, rs⟩ := hs
    have eq := tagInj.2 q r k qk rk
    exact (fn0_function_l (ZF.modelsKP Z) raw).1.2 q p s qp (eq.symm ▸ rs)
  case bound =>
    intro k p _ hp
    obtain_dep ⟨_, _, _, qp⟩ := hp
    exact (raw.bound_l qp).2
  obtain_dep ⟨A', compA⟩ := cp0_exists_l (ZF.modelsKP Z) num.back aF
  obtain_dep ⟨B', compB⟩ := cp0_exists_l (ZF.modelsKP Z) num.back bF
  obtain_dep ⟨G', compG⟩ := cp0_exists_l (ZF.modelsKP Z) num.back gF
  have read {E a x k} (h : Jcn_tagged_d E Code a x k) : ∃ i, Rd_entry_d x i E ∧ Rd_entry_d k i Back := by
    obtain_dep ⟨i, p, xi, pair, pk⟩ := h
    exact ⟨i, xi, num.reads p a i k pair pk⟩
  have put {X E F a x i} (he : Fn0_d X ω E) (hf : Fn0_d X ω F)
      (spec : ∀ x k, Rd_entry_d x k F ↔ Jcn_tagged_d E Code a x k) (xi : Rd_entry_d x i E) :
      ∃ k, Rd_entry_d x k F ∧ Rd_entry_d k i Back := by
    obtain_dep ⟨k, _, xk⟩ := hf.2.1 x (he.bound_l xi).1
    obtain_dep ⟨j, xj, kj⟩ := read ((spec x k).mp xk)
    have eq := (fn0_function_l (ZF.modelsKP Z) he).1.2 x j i xj xi
    exact ⟨k, xk, eq ▸ kj⟩
  refine ⟨Slots, Rows, J₀, J₁, A', B', G', Tag, Back,
    ⟨fun k hk => ((inSlots k).mp hk).1, fn0_of_function_l (ZF.modelsKP Z) fnRows, f₀, f₁, tagInj, ?_, ?_, ?_, ?_,
      num.back, fun x k e => read ((read₀ x k).mp e), fun x k e => read ((read₁ x k).mp e),
      fun _ _ e => put left f₀ read₀ e, fun _ _ e => put right f₁ read₁ e, compA, compB, compG⟩⟩
  · intro k p
    refine (row k p).trans ⟨fun ⟨_, q, _, qk, qp⟩ => ⟨q, qk, qp⟩, ?_⟩
    rintro ⟨q, qk, qp⟩
    have bound := tag.bound_l qk
    exact ⟨(inSlots k).mpr ⟨bound.2, q, bound.1, qk⟩, q, bound.1, qk, qp⟩
  · exact fun x y k e h => neZO (collision ((read₀ x k).mp e) ((read₁ y k).mp h))
  · intro x k e hk
    obtain_dep ⟨_, q, _, qk⟩ := (inSlots k).mp hk
    exact neZT (collision ((read₀ x k).mp e) ((readTag q k).mp qk))
  · intro x k e hk
    obtain_dep ⟨_, q, _, qk⟩ := (inSlots k).mp hk
    exact neOT (collision ((read₁ x k).mp e) ((readTag q k).mp qk))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
