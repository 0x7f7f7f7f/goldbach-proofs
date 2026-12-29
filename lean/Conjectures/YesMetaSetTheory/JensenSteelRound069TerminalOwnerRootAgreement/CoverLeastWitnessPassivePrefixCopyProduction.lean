import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveComparisonCopyRows

/-!
# Claim 5.4 被动极限：实际前缀复制记录的产生

`CoverLeastWitnessPassiveComparisonCopyRows` 把 `Js_cover_prefix_copy_archive_d`
当作前提来消费。本文件反过来从一条真实的复制行
`Js_cover_copy_rows_d Z ω δ (U 2) (U 3) Q' G' Fcopy` 出发，在模型内部为每条认证前缀
分离出受限复制表，把原记录与受限复制表打包成十二元记录，再用内部像集把它们收集成
一张档案表 `H`，从而实际产生 `Js_cover_prefix_copy_archive_d`，并把它交给第 68 轮的
并定理与被动极限合并定理消费。

末槽的成员规格被写进打包谓词本身，因此 `retain` 沿原前缀包含关系逐对读回，
而不依赖任何额外前提。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 打包记录：把原前缀的十一元记录与它在真实复制表上的限制收成一条十二元记录。
    `w` 的前十一槽是原记录，末槽是 `G` 限制到该前缀长度的复制表。 -/
private set_predicate Js_cover_prefix_copy_row_d / js_cover_prefix_copy_row_m (G F x y)
    in M using Z.1 :=
  ⟪∃ n r s, ∃ w : 12, kpair_sat_l(x, n, r) ∧ rd_entry_sat_l(n, r, F) ∧
    rt_tuple_sat_l(selectₛ(w, fun (i : Fin 11) => i.castSucc), r) ∧
    kpair_sat_l(y, n, s) ∧ rt_tuple_sat_l(w, s) ∧
    (∀ p, p ∈ w[⌜(Fin.last 11 : Fin 12)⌝ₛ] ↔
      (p ∈ G ∧ ∃ i q, kpair_sat_l(p, i, q) ∧ i ∈ w[⌜Fin.castSucc (0 : Fin 11)⌝ₛ]))⟫

/-- 在原记录 `v` 后补一个末槽 `F`，得到十二元打包记录。 -/
private noncomputable def js_cover_packed_d (v : Fin 11 → M.Domain) (F : M.Domain) :
    Fin 12 → M.Domain :=
  fun i => if h : i.val < 11 then v ⟨i.val, h⟩ else F

private theorem js_cover_packed_castSucc_l (v : Fin 11 → M.Domain) (F : M.Domain)
    (i : Fin 11) : js_cover_packed_d v F (Fin.castSucc i) = v i := by
  show (if h : (Fin.castSucc i).val < 11 then v ⟨(Fin.castSucc i).val, h⟩ else F) = v i
  rw [dif_pos (show (Fin.castSucc i).val < 11 from i.isLt)]
  exact congrArg v (Fin.ext rfl)

private theorem js_cover_packed_last_l (v : Fin 11 → M.Domain) (F : M.Domain) :
    js_cover_packed_d v F (Fin.last 11) = F := by
  show (if h : (Fin.last 11).val < 11 then v ⟨(Fin.last 11).val, h⟩ else F) = F
  rw [dif_neg (by decide)]

private theorem js_cover_prefix_copy_row_mk_l {G F x y n r s : M.Domain}
    {w : Fin 12 → M.Domain}
    (kx : KPair_d M x n r) (entry : Rd_entry_d n r F)
    (tup : Rt_tuple_d (fun i : Fin 11 => w (Fin.castSucc i)) r)
    (ky : KPair_d M y n s) (tupw : Rt_tuple_d w s)
    (cut : ∀ p, M.mem p (w (Fin.last 11)) ↔
      (M.mem p G ∧ ∃ i q, KPair_d M p i q ∧ M.mem i (w (Fin.castSucc (0 : Fin 11))))) :
    Js_cover_prefix_copy_row_d G F x y := by
  exact_pack ⟨n, r, s, w, kx, entry, tup, ky, tupw, cut⟩

/-- 每条认证前缀都有一条打包记录：末槽由 `G` 的实际分离给出，其余各槽取原记录。 -/
private theorem js_cover_prefix_copy_row_exists_l (Z : M.Models ZF) {G F x n r : M.Domain}
    {v : Fin 11 → M.Domain}
    (kx : KPair_d M x n r) (memF : M.mem x F) (code : Rt_tuple_d v r) :
    ∃ y, Js_cover_prefix_copy_row_d G F x y := by
  obtainₛ Fv, readFv := ⟪p ∈ G | ∃ i q, kpair_sat_l(p, i, q) ∧ i ∈ ⌜v 0⌝ₛ⟫ using (kp_pair_l (ZF.modelsKP Z))
  have eq : v = fun i : Fin 11 => js_cover_packed_d v Fv (Fin.castSucc i) :=
    (funext (js_cover_packed_castSucc_l v Fv)).symm
  have tup : Rt_tuple_d (fun i : Fin 11 => js_cover_packed_d v Fv (Fin.castSucc i)) r := by
    rw [eq] at code
    exact code
  obtain_dep ⟨s, tupw⟩ := rt_tuple_exists_l (ZF.modelsKP Z) (js_cover_packed_d v Fv)
  obtain_dep ⟨y, ky⟩ := (kp_pair_l (ZF.modelsKP Z)).total n s
  have entry : Rd_entry_d n r F := ⟨x, kx, memF⟩
  have cut : ∀ p, M.mem p (js_cover_packed_d v Fv (Fin.last 11)) ↔
      (M.mem p G ∧ ∃ i q, KPair_d M p i q ∧
        M.mem i (js_cover_packed_d v Fv (Fin.castSucc (0 : Fin 11)))) := by
    intro p
    rw [js_cover_packed_last_l v Fv, js_cover_packed_castSucc_l v Fv (0 : Fin 11)]
    exact readFv p
  exact ⟨y, js_cover_prefix_copy_row_mk_l (w := js_cover_packed_d v Fv)
    kx entry tup ky tupw cut⟩

/-- 把真实复制行限制到一条认证前缀：模型行、映射行与定义域都沿前缀长度截取。 -/
private theorem js_cover_copy_rows_restriction_l
    {ω a δ F Q' G' Fcopy F₁ : M.Domain} {U : Fin 11 → M.Domain}
    {n r : M.Domain} {v : Fin 11 → M.Domain}
    (family : Js_cover_prefix_family_d Z ω a δ F)
    (un : Js_cover_prefix_union_d F δ U)
    (copy : Js_cover_copy_rows_d Z ω δ (U 2) (U 3) Q' G' Fcopy)
    (row : Rd_entry_d n r F) (code : Rt_tuple_d v r)
    (graph : ∀ p, M.mem p F₁ ↔
      M.mem p Fcopy ∧ ∃ i q, KPair_d M p i q ∧ M.mem i (v 0)) :
    Js_cover_copy_rows_d Z ω (v 0) (v 2) (v 3) Q' G' F₁ ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) (v 0) F₁ := by
  have tree := family.row_l Z row code
  have cut := un.restriction row code
  have bounded := tree.bounded
  have function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F₁ := by
    refine ⟨?_, ?_⟩
    · intro pair member
      obtain_dep ⟨memCopy, _, _, _, _⟩ := (graph pair).mp member
      exact copy.function.1 pair memCopy
    · intro index first second firstEntry secondEntry
      obtain_dep ⟨pair₁, k₁, m₁⟩ := firstEntry
      obtain_dep ⟨pair₂, k₂, m₂⟩ := secondEntry
      obtain_dep ⟨c₁, _, _, _, _⟩ := (graph pair₁).mp m₁
      obtain_dep ⟨c₂, _, _, _, _⟩ := (graph pair₂).mp m₂
      exact copy.function.2 index first second ⟨pair₁, k₁, c₁⟩ ⟨pair₂, k₂, c₂⟩
  have total : ∀ i, M.mem i (v 0) → ∃ p, Rd_entry_d i p F₁ := by
    intro i hi
    obtain_dep ⟨p, pair, kpair, memCopy⟩ := copy.total i (bounded i hi)
    exact ⟨p, pair, kpair, (graph pair).mpr ⟨memCopy, i, p, kpair, hi⟩⟩
  have typed : ∀ i p c X R d Y S, Rd_entry_d i p F₁ → Rd_entry_d i c (v 2) →
      Rd_entry_d i d Q' → Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R → Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S → Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y p := by
    intro i p c X R d Y S graphEntry lowerRow upperRow lowerModelData upperModelData
    obtain_dep ⟨pair, kpair, memF₁⟩ := graphEntry
    obtain_dep ⟨memCopy, j, q, kp, _⟩ := (graph pair).mp memF₁
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M kpair kp
    have lower : Rd_entry_d i c (U 2) := ((cut.tables.model i c).mp lowerRow).2
    exact copy.typed i p c X R d Y S ⟨pair, kpair, memCopy⟩ lower upperRow
      lowerModelData upperModelData
  have square : ∀ i j f, M.mem i (v 0) → M.mem j (v 0) → It_map_d (v 3) i j f →
      ∃ g, It_map_d G' i j g ∧ ∀ u v, Rd_entry_d i u F₁ → Rd_entry_d j v F₁ →
        ∀ {x x' y y'}, Rd_entry_d x x' u → Rd_entry_d x y f → Rd_entry_d y y' v →
          Rd_entry_d x' y' g := by
    intro i j f hi hj edge
    obtain_dep ⟨g, upperEdge, commute⟩ := copy.square i j f (bounded i hi) (bounded j hj)
      ((cut.tables.map i j f).mp edge).2
    refine ⟨g, upperEdge, ?_⟩
    intro u w lowerEntry upperEntry leftDomain oldArrow rightDomain oldRight
    obtain_dep ⟨pairU, kU, memU₁⟩ := lowerEntry
    obtain_dep ⟨pairV, kV, memV₁⟩ := upperEntry
    obtain_dep ⟨copyU, _, _, _, _⟩ := (graph pairU).mp memU₁
    obtain_dep ⟨copyV, _, _, _, _⟩ := (graph pairV).mp memV₁
    exact commute u w ⟨pairU, kU, copyU⟩ ⟨pairV, kV, copyV⟩ leftDomain oldArrow
      rightDomain oldRight
  have domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) (v 0) F₁ := by
    intro index
    constructor
    · intro hi
      obtain_dep ⟨p, pair, kpair, mem⟩ := total index hi
      exact ⟨p, pair, kpair, mem⟩
    · rintro ⟨output, pair, kpair, member⟩
      obtain_dep ⟨_, j, q, other, inside⟩ := (graph pair).mp member
      obtain_dep ⟨indexEq, _⟩ := kpair_injective_l M kpair other
      subst j
      exact inside
  exact ⟨⟨function, total, typed, square⟩, domain⟩

/-- 档案记录末槽的成员规格：真实复制表在原前缀长度上的限制。 -/
private theorem js_cover_prefix_copy_record_cut_l
    {ω F Q' G' H Fcopy E n r s : M.Domain}
    {original : Fin 11 → M.Domain} {packed : Fin 12 → M.Domain}
    (read : ∀ y, M.mem y H ↔ ∃ x, M.mem x E ∧ Js_cover_prefix_copy_row_d Fcopy F x y)
    (record : Js_cover_prefix_copy_record_d Z ω F Q' G' H n r s original packed) :
    ∀ p, M.mem p (packed (Fin.last 11)) ↔
      M.mem p Fcopy ∧ ∃ i q, KPair_d M p i q ∧ M.mem i (original 0) := by
  obtain_dep ⟨y, ky, memH⟩ := record.archiveRow
  obtain_dep ⟨x, _, row⟩ := (read y).mp memH
  obtain_dep ⟨n', r', s', w, kx, e, tup, ky', tupw, cut⟩ := row
  obtain_dep ⟨_, hs⟩ := kpair_injective_l M ky ky'
  subst s'
  have wEq : w = packed := rt_tuple_inj_l tupw record.archiveCode
  subst packed
  intro p
  have zero : original 0 = w (Fin.castSucc (0 : Fin 11)) := (record.align (0 : Fin 11)).symm
  rw [zero]
  exact cut p

/-- 从一条真实复制行实际产生第 68 轮所消费的档案表。 -/
theorem js_cover_prefix_copy_archive_of_copy_l
    {ω a δ F Q' G' : M.Domain} {U : Fin 11 → M.Domain} {Fcopy : M.Domain}
    (family : Js_cover_prefix_family_d Z ω a δ F)
    (un : Js_cover_prefix_union_d F δ U)
    (copy : Js_cover_copy_rows_d Z ω δ (U 2) (U 3) Q' G' Fcopy) :
    ∃ H, Js_cover_prefix_copy_archive_d Z ω F Q' G' H := by
  obtainₛ E, readE := ⟪x ∈ F | ∃ n r, kpair_sat_l(x, n, r)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ H, readH := ⟪x ∈ E ↦ y | Js_cover_prefix_copy_row_d(Fcopy, F, x, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x xE
    have hx := (readE x).mp xE
    obtain_dep ⟨xF, n, r, kx⟩ := hx
    obtain_dep ⟨v, code, _⟩ := family.rows n r ⟨x, kx, xF⟩
    exact js_cover_prefix_copy_row_exists_l (Z := Z) (G := Fcopy) (F := F) kx xF code
  case unique =>
    intro x _ y z left right
    obtain_dep ⟨n₁, r₁, s₁, w₁, kx₁, e₁, t₁, ky₁, tw₁, c₁⟩ := left
    obtain_dep ⟨n₂, r₂, s₂, w₂, kx₂, e₂, t₂, ky₂, tw₂, c₂⟩ := right
    obtain_dep ⟨hn, hr⟩ := kpair_injective_l M kx₁ kx₂
    subst n₂ r₂
    have inj : (fun i : Fin 11 => w₁ (Fin.castSucc i)) =
        (fun i : Fin 11 => w₂ (Fin.castSucc i)) := rt_tuple_inj_l t₁ t₂
    have zero : w₁ (Fin.castSucc (0 : Fin 11)) = w₂ (Fin.castSucc (0 : Fin 11)) :=
      congrFun inj (0 : Fin 11)
    have lastEq : w₁ (Fin.last 11) = w₂ (Fin.last 11) := by
      apply Z.1.eq_of_same_members
      intro p
      rw [c₁ p, c₂ p, zero]
    have slotEq : ∀ i : Fin 12, w₁ i = w₂ i := by
      intro i
      by_cases h : i.val < 11
      · have hi : i = Fin.castSucc ⟨i.val, h⟩ := Fin.ext rfl
        rw [hi]
        exact congrFun inj ⟨i.val, h⟩
      · have hi : i = Fin.last 11 := by
          apply Fin.ext
          have hb := i.isLt
          show i.val = 11
          omega
        rw [hi]
        exact lastEq
    have wEq : w₁ = w₂ := funext slotEq
    subst w₂
    have sEq : s₁ = s₂ := rt_tuple_unique_l Z.1 tw₁ tw₂
    subst s₂
    exact kpair_unique_l M Z.1 ky₁ ky₂
  refine ⟨H, ⟨?_, ?_, ?_⟩⟩
  · intro n r original originalRow originalCode
    have originalRowKeep := originalRow
    obtain_dep ⟨pair, kcode, memF⟩ := originalRow
    have memE : M.mem pair E := (readE pair).mpr ⟨memF, n, r, kcode⟩
    obtain_dep ⟨y, row⟩ := js_cover_prefix_copy_row_exists_l (Z := Z) (G := Fcopy) (F := F)
      kcode memF originalCode
    have memH : M.mem y H := (readH y).mpr ⟨pair, memE, row⟩
    obtain_dep ⟨n', r', s, w, kx, e, tup, ky, tupw, cut⟩ := row
    obtain_dep ⟨hn, hr⟩ := kpair_injective_l M kcode kx
    subst n' r'
    have prefixEq : (fun i : Fin 11 => w (Fin.castSucc i)) = original :=
      rt_tuple_inj_l tup originalCode
    have align : ∀ slot : Fin 11, w (Fin.castSucc slot) = original slot :=
      fun slot => congrFun prefixEq slot
    have graph : ∀ p, M.mem p (w (Fin.last 11)) ↔
        M.mem p Fcopy ∧ ∃ i q, KPair_d M p i q ∧ M.mem i (original 0) := by
      intro p
      have zero : original 0 = w (Fin.castSucc (0 : Fin 11)) :=
        (congrFun prefixEq (0 : Fin 11)).symm
      rw [zero]
      exact cut p
    obtain_dep ⟨restricted, domain⟩ := js_cover_copy_rows_restriction_l Z (v := original)
      family un copy originalRowKeep originalCode graph
    exact ⟨s, w, ⟨originalRowKeep, originalCode, ⟨y, ky, memH⟩, tupw, align, restricted,
      domain⟩⟩
  · intro n s packed archiveRow archiveCode
    obtain_dep ⟨y, ky, memH⟩ := archiveRow
    obtain_dep ⟨x, memE, row⟩ := (readH y).mp memH
    obtain_dep ⟨n', r', s', w, kx, e, tup, ky', tupw, cut⟩ := row
    obtain_dep ⟨hn, hs⟩ := kpair_injective_l M ky ky'
    subst n' s'
    have wEq : w = packed := rt_tuple_inj_l tupw archiveCode
    subst packed
    have graph : ∀ p, M.mem p (w (Fin.last 11)) ↔
        M.mem p Fcopy ∧ ∃ i q, KPair_d M p i q ∧
          M.mem i ((fun i : Fin 11 => w (Fin.castSucc i)) 0) := by
      intro p
      exact cut p
    obtain_dep ⟨restricted, domain⟩ := js_cover_copy_rows_restriction_l Z
      (v := fun i : Fin 11 => w (Fin.castSucc i)) family un copy e tup graph
    exact ⟨r', (fun i : Fin 11 => w (Fin.castSucc i)),
      ⟨e, tup, ⟨y, ky, memH⟩, tupw, fun _ => rfl, restricted, domain⟩⟩
  · intro n r m t s q lowerOriginal upperOriginal lowerPacked upperPacked lower upper
      included index value entry
    have lowerCut := js_cover_prefix_copy_record_cut_l Z readH lower
    have upperCut := js_cover_prefix_copy_record_cut_l Z readH upper
    obtain_dep ⟨pair, kcode, memLower⟩ := entry
    obtain_dep ⟨memCopy, i, q', kp, inside⟩ := (lowerCut pair).mp memLower
    obtain_dep ⟨indexEq, _⟩ := kpair_injective_l M kcode kp
    subst i
    exact ⟨pair, kcode, (upperCut pair).mpr ⟨memCopy, index, value, kcode,
      included index inside⟩⟩

/-- 把产生的档案表交给第 68 轮的并定理，得到整条并长上的真实复制行。 -/
theorem js_cover_prefix_copy_rows_union_of_copy_l
    {ω a δ F Q' G' : M.Domain} {U : Fin 11 → M.Domain} {Fcopy : M.Domain}
    (family : Js_cover_prefix_family_d Z ω a δ F)
    (un : Js_cover_prefix_union_d F δ U)
    (copy : Js_cover_copy_rows_d Z ω δ (U 2) (U 3) Q' G' Fcopy) :
    ∃ H Fcopy', Js_cover_prefix_copy_archive_d Z ω F Q' G' H ∧
      M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) δ Fcopy' ∧
      Js_cover_copy_rows_d Z ω δ (U 2) (U 3) Q' G' Fcopy' ∧
      (∀ index value : M.Domain, Rd_entry_d index value Fcopy' ↔
        ∃ n s packed, Rd_entry_d n s H ∧ Rt_tuple_d (n := 11) packed s ∧
          Rd_entry_d index value (packed (Fin.last 11))) := by
  obtain_dep ⟨H, archive⟩ := js_cover_prefix_copy_archive_of_copy_l Z family un copy
  obtain_dep ⟨Fcopy', domain, rows, readF⟩ :=
    js_cover_prefix_copy_rows_union_l Z family un archive
  exact ⟨H, Fcopy', archive, domain, rows, readF⟩

/-- 把产生的档案表交给第 68 轮的被动极限合并定理，取得极限枝与初等锥。 -/
theorem js_least_witness_passive_limit_common_of_prefix_copy_production_l
    {ω a δ F B W Δ B' Q' G' d' Y' S' P' : M.Domain} {u U : Fin 11 → M.Domain}
    {Fcopy : M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ U)
    (limit : M.IsLimitOrdinal δ) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (U 9))
    (copy : Js_cover_copy_rows_d Z ω δ (U 2) (U 3) Q' G' Fcopy)
    (live : ∀ b, It_branch_d δ (U 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, Js_phalanx_limit_index_d a b (U 1) (U 9) i → M.mem i B')
    (upperRows : ∀ i, M.mem i B' → ∃ c X R,
      Rd_entry_d i c Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (upper : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B' Q' G' d' Y' S' P') :
    ∃ H Fcopy' b₀ B₀ d Y S P,
      Js_cover_prefix_copy_archive_d Z ω F Q' G' H ∧
      M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) δ Fcopy' ∧
      Js_cover_copy_rows_d Z ω δ (U 2) (U 3) Q' G' Fcopy' ∧
      (∀ index value : M.Domain, Rd_entry_d index value Fcopy' ↔
        ∃ n s packed, Rd_entry_d n s H ∧ Rt_tuple_d (n := 11) packed s ∧
          Rd_entry_d index value (packed (Fin.last 11))) ∧
      It_branch_d δ (U 1) b₀ ∧
      (∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i b₀) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b₀ (U 1) (U 9) i) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ (U 2) (U 3) d Y S P := by
  have family := source.family.to_cover_prefix_family_l Z
  obtain_dep ⟨H, archive⟩ := js_cover_prefix_copy_archive_of_copy_l Z family un copy
  obtain_dep ⟨Fcopy', b₀, B₀, d, Y, S, P, domain, rows, readF, branch, tips, readIndex,
    target₀, cone⟩ :=
    js_least_witness_passive_limit_common_of_prefix_copy_archive_l Z source un limit
      finite readDrop archive live upperRows target upper
  exact_pack ⟨H, Fcopy', b₀, B₀, d, Y, S, P, archive, domain, rows, readF, branch, tips,
    readIndex, target₀, cone⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
