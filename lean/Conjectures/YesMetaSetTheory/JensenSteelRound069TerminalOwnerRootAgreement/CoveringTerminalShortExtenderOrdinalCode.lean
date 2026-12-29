import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoveringTerminalShortCodeReturn

/-! # 短扩张子行的拥有者内 μ 编号与成员码

在 `js_cover_owner_short_factor_mem_l` 的实际输出上，先用有标记的 `μ × μ` 单射把支撑
字母表 `B` 编号到覆盖基数 `μ`，再由源内有限列编号把支撑空间 `H` 编号到同一个 `μ`。
最后在拥有者内分离出 `μ` 的子集 `C`，并给出逐行的显式解码等式。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 覆盖基数属于原扩张子长度时，经拥有者的传递性也属于原拥有者。 -/
theoremₛ js_cover_owner_short_cardinal_mem_l
    {ω κ K O R L F μ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (hμL : M.mem μ L) : M.mem μ O := by
  obtain_dep ⟨_, _, hLO, _, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp locality
  exact owner.transitive L hLO μ hμL

/-- 支撑字母表 `B` 的实际 `μ` 编号。`μ` 以下的坐标走 `μ × μ` 的第一块；`μ` 本身与
    有限支撑中的额外坐标走第二块，第二块取原代表中的出现位置。三个标记取自 `ω` 的
    前三个元素，故整个构造只在源内使用有界公式与源内统一化。 -/
theoremₛ js_cover_owner_short_alphabet_index_l
    {ω κ K O R L F μ n a θ B : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (hn : M.mem n ω) (support : Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ j, Rd_entry_d j x a))
    (hBO : M.mem B O) (hμL : M.mem μ L)
    (oμ : M.IsOrdinal μ) (hωμ : M.MemberSubset ω μ) :
    ∃ ι, M.mem ι O ∧ Sc_index_d μ B ι := by
  obtain_dep ⟨c, model⟩ := owner.code
  obtain_dep ⟨_, _, hLO, _, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp locality
  have hμO : M.mem μ O := owner.transitive L hLO μ hμL
  have hnO : M.mem n O := owner.transitive ω owner.omega_mem n hn
  have haO : M.mem a O :=
    (owner.read_source_l Z).functions n L a hn (owner.transitive L hLO) support
  have atSucc x : M.mem x θ ↔ M.mem x μ ∨ x = μ := by
    apply (succ x).trans
    exact ⟨fun h => h.imp id (Z.1.eq_of_same_members x μ), fun h => h.imp id (by
      intro eq t
      subst x
      rfl)⟩
  obtain_dep ⟨z, hz, hzω⟩ := owner.omega.1.1
  obtain_dep ⟨o, ho, hoω⟩ := owner.omega.1.2 z hzω
  obtain_dep ⟨w, hw, hwω⟩ := owner.omega.1.2 o hoω
  have hzO : M.mem z O := owner.transitive ω owner.omega_mem z hzω
  have hoO : M.mem o O := owner.transitive ω owner.omega_mem o hoω
  have hwO : M.mem w O := owner.transitive ω owner.omega_mem w hwω
  have hzo : z ≠ o := by intro eq; subst o; exact hz z ho.predecessor_mem
  have hzw : z ≠ w := by intro eq; subst w; exact hz o hw.predecessor_mem
  have how : o ≠ w := by
    intro eq
    have hwm : M.mem o w := hw.predecessor_mem
    have hoo : M.mem o o := by rwa [eq.symm] at hwm
    rcases (ho o).mp hoo with h | h
    · exact hz o h
    · exact hz z ((h z).mp ho.predecessor_mem)
  obtain_dep ⟨_, wide⟩ := owner.rebase_l hμO hωμ
    (sc_ordinal_small_l Z owner.omega owner.transitive model owner.theory hμO oμ)
  obtain_dep ⟨P, hPO, product⟩ := (owner.algebra_l (ZF.modelsKP Z)).product μ μ hμO hμO
  obtain_dep ⟨f, hfO, hfn, graph⟩ := sc_identity_l Z owner.omega owner.transitive model owner.theory hμO
  have idx : Sc_index_d μ μ f := Sc_index_d.of_injection_l (ZF.modelsKP Z) oμ
    ⟨fn0_function_l (ZF.modelsKP Z) hfn,
      fun a b x ha hb => ((graph a x).mp ha).2.trans ((graph b x).mp hb).2.symm⟩
  obtain_dep ⟨e, heO, number⟩ := ep_product_index_l Z wide hμO hμO hPO product hfO hfO idx idx
  let ρ : Env M 6 := ⟨Fin.cases μ (Fin.cases n (Fin.cases a (Fin.cases z (Fin.cases o (fun _ => w))))),
    fun _ => μ⟩
  let φ : BinarySchema 6 := { code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 3) (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (.disj (.conj (.mem (.bound 3) (.bound 4)) (.conj (Formula.extensionalEq (.bound 1) (.bound 3)) (Formula.extensionalEq .newest (.bound 7)))) (.disj (.conj (Formula.extensionalEq (.bound 3) (.bound 4)) (.conj (Formula.extensionalEq (.bound 1) (.bound 7)) (Formula.extensionalEq .newest (.bound 8)))) (Formula.existsMem (.bound 5) (.conj (rd_entry0_m .newest (.bound 4) (.bound 7)) (.conj (Formula.extensionalEq (.bound 2) .newest) (Formula.extensionalEq (.bound 1) (.bound 10))))))))) }
  have sat x y : φ.denote ρ x y ↔ ∃ a₁, M.mem a₁ μ ∧ ∃ b, M.mem b μ ∧ KPair_d M y a₁ b ∧
      ((M.mem x μ ∧ a₁ = x ∧ b = z) ∨ (x = μ ∧ a₁ = z ∧ b = o) ∨
        (∃ j, M.mem j n ∧ Rd_entry_d j x a ∧ a₁ = j ∧ b = w)) := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_disj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq Z.1, kpair0_sat_l Z.1, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨ι, hιO, hιfn, hιsel⟩ := sc_uniform_source_l Z owner.omega owner.transitive model owner.theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.disj (.conj (.mem ..) (.conj (.atom ..) (.atom ..))) (.disj (.conj (.atom ..) (.conj (.atom ..) (.atom ..))) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (.atom ..) (.atom ..)))))))))
    ρ (Fin.cases hμO (Fin.cases hnO (Fin.cases haO (Fin.cases hzO (Fin.cases hoO (fun _ => hwO))))))
    hBO hPO
    (fun x hx => by
      rcases ((cut x).mp hx).2 with hxθ | ⟨j, hjx⟩
      · rcases (atSucc x).mp hxθ with hxμ | hxe
        · obtain_dep ⟨p, _, hp⟩ := (owner.algebra_l (ZF.modelsKP Z)).kpair_l (owner.transitive B hBO x hx) hzO
          exact ⟨p, (product p).mpr ⟨x, hxμ, z, hωμ z hzω, hp⟩,
            (sat x p).mpr ⟨x, hxμ, z, hωμ z hzω, hp, Or.inl ⟨hxμ, rfl, rfl⟩⟩⟩
        · obtain_dep ⟨p, _, hp⟩ := (owner.algebra_l (ZF.modelsKP Z)).kpair_l hzO hoO
          exact ⟨p, (product p).mpr ⟨z, hωμ z hzω, o, hωμ o hoω, hp⟩,
            (sat x p).mpr ⟨z, hωμ z hzω, o, hωμ o hoω, hp, Or.inr (Or.inl ⟨hxe, rfl, rfl⟩)⟩⟩
      · have hjn : M.mem j n := (support.bound_l hjx).1
        have hjμ : M.mem j μ := hωμ j (owner.omega.transitive (ZF.modelsKP Z) n hn j hjn)
        obtain_dep ⟨p, _, hp⟩ := (owner.algebra_l (ZF.modelsKP Z)).kpair_l (owner.transitive n hnO j hjn) hwO
        exact ⟨p, (product p).mpr ⟨j, hjμ, w, hωμ w hwω, hp⟩,
          (sat x p).mpr ⟨j, hjμ, w, hωμ w hwω, hp, Or.inr (Or.inr ⟨j, hjn, hjx, rfl, rfl⟩)⟩⟩)
  have ιinj : M.IsSetInjective (kp_pair_l (ZF.modelsKP Z)) ι := by
    intro x₁ x₂ p h₁ h₂
    obtain_dep ⟨a₁, _, b₁, _, pair₁, spec₁⟩ := (sat x₁ p).mp (hιsel x₁ p h₁)
    obtain_dep ⟨a₂, _, b₂, _, pair₂, spec₂⟩ := (sat x₂ p).mp (hιsel x₂ p h₂)
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair₁ pair₂
    rcases spec₁ with ⟨_, ea₁, eb₁⟩ | ⟨ex₁, ea₁, eb₁⟩ | ⟨j₁, hj₁n, hj₁x, ea₁, eb₁⟩
    · rcases spec₂ with ⟨_, ea₂, eb₂⟩ | ⟨_, ea₂, eb₂⟩ | ⟨_, _, ea₂, eb₂⟩
      · exact ea₁.symm.trans ea₂
      · exact (hzo (eb₁.symm.trans eb₂)).elim
      · exact (hzw (eb₁.symm.trans eb₂.2)).elim
    · rcases spec₂ with ⟨_, ea₂, eb₂⟩ | ⟨ex₂, ea₂, eb₂⟩ | ⟨_, _, ea₂, eb₂⟩
      · exact (hzo (eb₂.symm.trans eb₁)).elim
      · exact ex₁.trans ex₂.symm
      · exact (how (eb₁.symm.trans eb₂.2)).elim
    · rcases spec₂ with ⟨_, ea₂, eb₂⟩ | ⟨_, ea₂, eb₂⟩ | ⟨j₂, _, hj₂x, ea₂, eb₂⟩
      · exact (hzw (eb₂.symm.trans eb₁)).elim
      · exact (how (eb₂.symm.trans eb₁)).elim
      · have ej : j₁ = j₂ := ea₁.symm.trans ea₂
        subst j₂
        rw [ea₁] at hj₂x
        exact support.2.2 j₁ hj₁n x₁ (support.bound_l hj₁x).2 x₂ (support.bound_l hj₂x).2 hj₁x hj₂x
  let ψ : BinarySchema 3 := { code := closedₛ Formula.existsMem (.bound 4) (.conj (rd_entry0_m (.bound 2) .newest (.bound 3)) (rd_entry0_m .newest (.bound 1) (.bound 4))) }
  let η : Env M 3 := ⟨Fin.cases ι (Fin.cases e (fun _ => P)), fun _ => P⟩
  have sat2 x y : ψ.denote η x y ↔ ∃ p, M.mem p P ∧ Rd_entry_d x p ι ∧ Rd_entry_d p y e := by
    simp only [ψ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨ι', hι'O, hι'fn, hι'sel⟩ := sc_uniform_source_l Z owner.omega owner.transitive model owner.theory ψ
    (by
      simp only [schema_read, ψ]
      exact .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
    η (Fin.cases hιO (Fin.cases heO (fun _ => hPO))) hBO hμO
    (fun x hx => by
      obtain_dep ⟨p, hpP, hxp⟩ := hιfn.2.1 x hx
      obtain_dep ⟨y, hyμ, hpy⟩ := number.1.2.2 p hpP
      exact ⟨y, hyμ, (sat2 x y).mpr ⟨p, hpP, hxp, hpy⟩⟩)
  refine ⟨ι', hι'O, Sc_index_d.of_injection_l (ZF.modelsKP Z) oμ ⟨fn0_function_l (ZF.modelsKP Z) hι'fn, ?_⟩⟩
  intro x₁ x₂ i h₁ h₂
  obtain_dep ⟨p₁, _, hx₁p₁, hp₁i⟩ := (sat2 x₁ i).mp (hι'sel x₁ i h₁)
  obtain_dep ⟨p₂, _, hx₂p₂, hp₂i⟩ := (sat2 x₂ i).mp (hι'sel x₂ i h₂)
  have eq := number.2 p₁ p₂ i hp₁i hp₂i
  subst p₂
  exact ιinj x₁ x₂ p₁ hx₁p₁ hx₂p₂

/-- 有限 `B` 列空间 `H` 的实际 `μ` 编号，直接接 `Ep_source_d.sequences_l` 的第二个结论。 -/
theoremₛ js_cover_owner_short_support_index_l
    {ω κ K O R L F μ n a θ B H : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (hn : M.mem n ω) (support : Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ j, Rd_entry_d j x a))
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H)
    (hBO : M.mem B O) (hHO : M.mem H O) (hμL : M.mem μ L)
    (oμ : M.IsOrdinal μ) (hωμ : M.MemberSubset ω μ) :
    ∃ f, M.mem f O ∧ Sc_index_d μ H f := by
  have hμO : M.mem μ O := js_cover_owner_short_cardinal_mem_l Z owner locality hμL
  obtain_dep ⟨ι, hιO, idxB⟩ :=
    js_cover_owner_short_alphabet_index_l Z owner locality hn support succ cut hBO hμL oμ hωμ
  exact (owner.sequences_l (ZF.modelsKP Z)).2 B H μ ι hBO hHO hμO hιO space hωμ idxB

/-- 原扩张子临界点坐标的 `μ` 编号；测试对象坐标所需的那一步。 -/
theoremₛ js_cover_owner_short_test_index_l
    {ω κ K O R L F μ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (oμ : M.IsOrdinal μ) (hκμ : M.MemberSubset κ μ) :
    ∃ g, M.mem g O ∧ Sc_index_d μ κ g := by
  obtain_dep ⟨c, model⟩ := owner.code
  obtain_dep ⟨_, hκO, _, _, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp locality
  obtain_dep ⟨g, hgO, hfn, graph⟩ := sc_identity_l Z owner.omega owner.transitive model owner.theory hκO
  refine ⟨g, hgO, Sc_index_d.of_injection_l (ZF.modelsKP Z) oμ ⟨fn0_function_l (ZF.modelsKP Z)
    (hfn.retarget_l fun _ b h => hκμ b (hfn.bound_l h).2), fun a b x ha hb =>
      ((graph a x).mp ha).2.trans ((graph b x).mp hb).2.symm⟩⟩

/-- 临界点 `κ` 的全部内部有限列空间在拥有者内的实际 `μ` 编号，并且每个原分量坐标
    空间都是该空间的子族。测试对象坐标所需的第二步。 -/
theoremₛ js_cover_owner_short_test_space_index_l
    {ω κ K O R L F μ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (hμL : M.mem μ L) (oμ : M.IsOrdinal μ)
    (hωμ : M.MemberSubset ω μ) (hκμ : M.MemberSubset κ μ) :
    ∃ Kκ g, M.mem Kκ O ∧ M.mem g O ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω κ Kκ ∧ Sc_index_d μ Kκ g ∧
      ∀ n D, M.mem n ω → Ep_space_d κ n D → ∀ s, M.mem s D → M.mem s Kκ := by
  have hμO : M.mem μ O := js_cover_owner_short_cardinal_mem_l Z owner locality hμL
  obtain_dep ⟨_, hκO, _, _, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp locality
  obtain_dep ⟨g₀, hg₀O, idxκ⟩ := js_cover_owner_short_test_index_l Z owner locality oμ hκμ
  obtain_dep ⟨Kκ, hKκO, spaceκ⟩ := (owner.sequences_l (ZF.modelsKP Z)).1 κ hκO
  obtain_dep ⟨g, hgO, idx⟩ :=
    (owner.sequences_l (ZF.modelsKP Z)).2 κ Kκ μ g₀ hκO hKκO hμO hg₀O spaceκ hωμ idxκ
  refine ⟨Kκ, g, hKκO, hgO, spaceκ, idx, fun n D hn measure s hs => ?_⟩
  exact (spaceκ s).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ((measure s).mp hs)⟩

/-- 支撑行（支撑元组及其原分量）的实际成员码 `C ⊆ μ` 与显式解码等式。 -/
theoremₛ js_cover_owner_short_row_code_l
    {ω κ K O R L F μ n a θ B H : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (hn : M.mem n ω) (support : Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ j, Rd_entry_d j x a))
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H)
    (hBO : M.mem B O) (hHO : M.mem H O) (hμL : M.mem μ L)
    (oμ : M.IsOrdinal μ) (hωμ : M.MemberSubset ω μ) :
    ∃ C f, M.mem C O ∧ M.mem f O ∧ M.MemberSubset C μ ∧ Sc_index_d μ H f ∧
      ∀ i, M.mem i C ↔ M.mem i μ ∧ ∃ p U, M.mem p H ∧ Rd_entry_d p U F ∧ Rd_entry_d p i f := by
  obtain_dep ⟨c, model⟩ := owner.code
  obtain_dep ⟨_, _, hLO, hFO, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp locality
  have hμO : M.mem μ O := owner.transitive L hLO μ hμL
  obtain_dep ⟨f, hfO, idx⟩ :=
    js_cover_owner_short_support_index_l Z owner locality hn support succ cut space hBO hHO hμL oμ hωμ
  obtain_dep ⟨V, hVO, range⟩ := sc_range_source_l Z owner.omega owner.transitive model owner.theory hFO
  let ρ : Env M 4 := ⟨Fin.cases f (Fin.cases H (Fin.cases V (fun _ => F))), fun _ => f⟩
  let φ : UnarySchema 4 := { code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 4) (.conj (rd_entry0_m (.bound 1) .newest (.bound 6)) (rd_entry0_m (.bound 1) (.bound 2) (.bound 3)))) }
  have sat i : φ.denote ρ i ↔ ∃ p, M.mem p H ∧ ∃ U, M.mem U V ∧ Rd_entry_d p U F ∧ Rd_entry_d p i f := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨C, hCO, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive model owner.theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
    ρ (Fin.cases hfO (Fin.cases hHO (Fin.cases hVO (fun _ => hFO)))) hμO
  refine ⟨C, f, hCO, hfO, fun i hi => ((spec i).mp hi).1, idx, fun i => ?_⟩
  refine (spec i).trans (and_congr_right fun _ => (sat i).trans ?_)
  constructor
  · rintro ⟨p, hp, U, _, hpU, hpi⟩
    exact ⟨p, U, hp, hpU, hpi⟩
  · rintro ⟨p, U, hp, hpU, hpi⟩
    exact ⟨p, hp, U, (range U).mpr ⟨p, hpU⟩, hpU, hpi⟩

/-- 完整短扩张子行（支撑元组、测试对象、测试对象属于原分量）的实际成员码 `C ⊆ μ`
    与显式解码等式。测试对象空间 `T` 的 `μ` 编号由调用方给出。 -/
theoremₛ js_cover_owner_short_extender_code_l
    {ω κ K O R L F μ n a θ B H T g : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K O R)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ L F)
    (hn : M.mem n ω) (support : Fn0_d n L a) (succ : M.SuccessorOf θ μ)
    (cut : ∀ x, M.mem x B ↔ M.mem x L ∧ (M.mem x θ ∨ ∃ j, Rd_entry_d j x a))
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H)
    (hBO : M.mem B O) (hHO : M.mem H O) (hμL : M.mem μ L)
    (oμ : M.IsOrdinal μ) (hωμ : M.MemberSubset ω μ)
    (hTO : M.mem T O) (hgO : M.mem g O) (idxT : Sc_index_d μ T g) :
    ∃ C e D, M.mem C O ∧ M.mem e O ∧ M.mem D O ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D H T ∧
      M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D μ ∧ M.MemberSubset C μ ∧
      ∀ i, M.mem i C ↔ M.mem i μ ∧
        ∃ d p s U, M.mem d D ∧ KPair_d M d p s ∧ M.mem p H ∧ M.mem s T ∧
          Rd_entry_d p U F ∧ M.mem s U ∧ Rd_entry_d d i e := by
  obtain_dep ⟨c, model⟩ := owner.code
  obtain_dep ⟨_, _, hLO, hFO, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp locality
  have hμO : M.mem μ O := owner.transitive L hLO μ hμL
  obtain_dep ⟨f, hfO, idxH⟩ :=
    js_cover_owner_short_support_index_l Z owner locality hn support succ cut space hBO hHO hμL oμ hωμ
  obtain_dep ⟨V, hVO, range⟩ := sc_range_source_l Z owner.omega owner.transitive model owner.theory hFO
  obtain_dep ⟨_, wide⟩ := owner.rebase_l hμO hωμ
    (sc_ordinal_small_l Z owner.omega owner.transitive model owner.theory hμO oμ)
  obtain_dep ⟨D, hDO, product⟩ := (owner.algebra_l (ZF.modelsKP Z)).product H T hHO hTO
  obtain_dep ⟨e, heO, number⟩ := ep_product_index_l Z wide hHO hTO hDO product hfO hgO idxH idxT
  let ρ : Env M 6 := ⟨Fin.cases D (Fin.cases e (Fin.cases H (Fin.cases T (Fin.cases V (fun _ => F))))),
    fun _ => D⟩
  let φ : UnarySchema 6 := { code := closedₛ Formula.existsMem (.bound 1) (Formula.existsMem (.bound 4) (Formula.existsMem (.bound 6) (Formula.existsMem (.bound 8) (.conj (kpair0_m (.bound 3) (.bound 2) (.bound 1)) (.conj (rd_entry0_m (.bound 2) .newest (.bound 10)) (.conj (.mem (.bound 1) .newest) (rd_entry0_m (.bound 3) (.bound 4) (.bound 6)))))))) }
  have sat i : φ.denote ρ i ↔ ∃ d, M.mem d D ∧ ∃ p, M.mem p H ∧ ∃ s, M.mem s T ∧
      ∃ U, M.mem U V ∧ KPair_d M d p s ∧ Rd_entry_d p U F ∧ M.mem s U ∧ Rd_entry_d d i e := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, kpair0_sat_l Z.1, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨C, hCO, spec⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega owner.transitive model owner.theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (.mem ..) (rd_entry0_delta_l ..))))))))
    ρ (Fin.cases hDO (Fin.cases heO (Fin.cases hHO (Fin.cases hTO (Fin.cases hVO (fun _ => hFO)))))) hμO
  refine ⟨C, e, D, hCO, heO, hDO, product, number, fun i hi => ((spec i).mp hi).1, fun i => ?_⟩
  refine (spec i).trans (and_congr_right fun _ => (sat i).trans ?_)
  constructor
  · rintro ⟨d, hd, p, hp, s, hs, U, _, hdp, hpU, hsU, hdi⟩
    exact ⟨d, p, s, U, hd, hdp, hp, hs, hpU, hsU, hdi⟩
  · rintro ⟨d, p, s, U, hd, hdp, hp, hs, hpU, hsU, hdi⟩
    exact ⟨d, hd, p, hp, s, hs, U, (range U).mpr ⟨p, hpU⟩, hdp, hpU, hsU, hdi⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
