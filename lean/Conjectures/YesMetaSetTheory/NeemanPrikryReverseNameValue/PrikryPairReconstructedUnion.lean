import Conjectures.YesMetaSetTheory.NeemanPrikryNestedNameValues.PrikryPairInternalFilter

/-! # 从原两枝重建复合茎并

在同一目标模型内把左、右茎并的原记录分别沿两张定位图送回复合位置，并把
原候选行集合的像并入。结果逐成员读出原复合枝的记录。

两条原位置图覆盖全部复合位置，这是原日程给出的输入；原候选行集合是地模型
中切点那一行的分离集合。两处都不包装第 4.6.10 引理 (10) 的原包含。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project Descriptive InnerModel Model.Forcing.Internal

universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private theorem prikry_image_stem_entry_l (Z : M.Models ZF) (W : N.Models ZF)
    (e : M.Domain → N.Domain)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {h : N.Domain} (index value : Nat → M.Domain) (indexInj : Function.Injective index)
    (rows : ∀ a, N.mem (e a) h ↔ ∃ k, KPair_d M a (index k) (value k))
    (i : Nat) (x : M.Domain) :
    Entry_d N (e (index i)) (e x) h ↔ value i = x := by
  obtain ⟨a, code⟩ := (kp_pair_l (ZF.modelsKP Z)).total (index i) x
  constructor
  · rintro ⟨b, bCode, bh⟩
    have same := kpair_unique_l N W.1 bCode (image_kpair_l e full code)
    obtain ⟨j, jCode⟩ := (rows a).mp (same ▸ bh)
    obtain ⟨sameIndex, sameValue⟩ := kpair_injective_l M jCode code
    have ji := indexInj sameIndex
    subst j
    exact sameValue
  · intro eq
    subst x
    exact ⟨e a, image_kpair_l e full code, (rows a).mpr ⟨i, code⟩⟩

private theorem prikry_image_relocated_entry_l (Z : M.Models ZF) (W : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {h : N.Domain} {L : M.Domain} (source target value : Nat → M.Domain)
    (slots : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) L)
    (slotRead : ∀ i n, Entry_d M i n L ↔ ∃ k, source k = i ∧ target k = n)
    (read : ∀ k x, Entry_d N (e (source k)) (e x) h ↔ value k = x)
    (n x : M.Domain) :
    (∃ i, Entry_d N i (e n) (e L) ∧ Entry_d N i (e x) h) ↔
      ∃ k, target k = n ∧ value k = x := by
  constructor
  · rintro ⟨i, edge, hx⟩
    obtain ⟨a, b, before, ea, eb⟩ := (image_entries_l e full slots.1 i (e n)).mp edge
    obtain ⟨k, sourceEq, targetEq⟩ := (slotRead a b).mp before
    have sourceImage : e (source k) = i := (congrArg e sourceEq).trans ea
    exact ⟨k, targetEq.trans (inj eb), (read k x).mp (sourceImage.symm ▸ hx)⟩
  · rintro ⟨k, rfl, rfl⟩
    have before := (slotRead (source k) (target k)).mpr ⟨k, rfl, rfl⟩
    have edge := (image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) W.1
      (source k) (target k) L).mp before
    exact ⟨e (source k), edge, (read k (value k)).mpr rfl⟩

/-- 从两条原茎并、原定位图和原候选行集合构造复合茎并，包括切点的候选项。
    结果的成员精确读出原复合枝在每个坐标上的记录。 -/
theoremₛ prikry_join_reconstructed_union_l (Z : M.Models ZF) (W : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {ω X L₀ L₁ C₀ : M.Domain} {hLeft hRight : N.Domain}
    {split first : Nat} {cut : Nat → Nat}
    (g f : Nat → M.Domain) (candidate : M.Domain)
    (index : Nat → M.Domain) (leftPos rightPos : Nat → Nat)
    (indexInj : Function.Injective index) (indexIn : ∀ i, M.mem (index i) ω)
    (valuesIn : ∀ i, M.mem (prikryJoinValue_l split cut first g f candidate i) X)
    (leftPositions : ∀ i, prikryJoinTurnAt_l split cut (leftPos i) = .left ∧
      prikryJoinLeft_l split cut (leftPos i) = i)
    (rightPositions : ∀ i, prikryJoinTurnAt_l split cut (rightPos i) = .right ∧
      prikryJoinRight_l split cut (rightPos i) = i)
    (cover : ∀ k, k = split ∨ ((∃ i, leftPos i = k) ∨ (∃ i, rightPos i = k)))
    (leftSlots : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) L₀)
    (leftSlotRead : ∀ i n, Entry_d M i n L₀ ↔ ∃ k, index k = i ∧ index (leftPos k) = n)
    (rightSlots : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) L₁)
    (rightSlotRead : ∀ i n, Entry_d M i n L₁ ↔
      ∃ k, index (first + k) = i ∧ index (rightPos k) = n)
    (candidateRows : ∀ a, M.mem a C₀ ↔ KPair_d M a (index split) candidate)
    (leftRows : ∀ a, N.mem (e a) hLeft ↔ ∃ k, KPair_d M a (index k) (g k))
    (rightRows : ∀ a, N.mem (e a) hRight ↔ ∃ k, KPair_d M a (index k) (f k)) :
    ∃ h : N.Domain, ∀ y, N.mem y h ↔ ∃ a k,
      KPair_d M a (index k) (prikryJoinValue_l split cut first g f candidate k) ∧ e a = y := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have leftAt i : prikryJoinValue_l split cut first g f candidate (leftPos i) = g i := by
    simp only [prikryJoinValue_l, (leftPositions i).1, (leftPositions i).2]
  have rightAt i : prikryJoinValue_l split cut first g f candidate (rightPos i) = f (first + i) := by
    simp only [prikryJoinValue_l, (rightPositions i).1, (rightPositions i).2]
  have atCandidate : prikryJoinValue_l split cut first g f candidate split = candidate :=
    prikry_join_value_candidate_l
  have readLeft := prikry_image_relocated_entry_l Z W e inj full index (fun k => index (leftPos k)) g
    leftSlots leftSlotRead (prikry_image_stem_entry_l Z W e full index g indexInj leftRows)
  have readRight := prikry_image_relocated_entry_l Z W e inj full
    (fun k => index (first + k)) (fun k => index (rightPos k)) (fun k => f (first + k))
    rightSlots rightSlotRead
    (fun k => prikry_image_stem_entry_l Z W e full index f indexInj rightRows (first + k))
  obtainₛ D, product := ⟪ω × X⟫ using I
  let oldProduct := e D
  let oldLeftSlots := e L₀
  let oldRightSlots := e L₁
  let oldCandidate := e C₀
  obtainₛ h, rows := ⟪a ∈ oldProduct | a ∈ oldCandidate ∨
    ∃ n x, KPair_d(a, n, x) ∧
      ((∃ i, entry_sat_l(i, n, oldLeftSlots) ∧ entry_sat_l(i, x, hLeft)) ∨
       (∃ i, entry_sat_l(i, n, oldRightSlots) ∧ entry_sat_l(i, x, hRight)))⟫
  have classify (n x : M.Domain) :
      ((∃ i, Entry_d N i (e n) oldLeftSlots ∧ Entry_d N i (e x) hLeft) ∨
       (∃ i, Entry_d N i (e n) oldRightSlots ∧ Entry_d N i (e x) hRight)) ↔
      ∃ k, ((∃ i, leftPos i = k) ∨ (∃ i, rightPos i = k)) ∧ index k = n ∧
        prikryJoinValue_l split cut first g f candidate k = x := by
    constructor
    · rintro (left | right)
      · obtain ⟨i, position, value⟩ := (readLeft n x).mp left
        exact ⟨leftPos i, Or.inl ⟨i, rfl⟩, position, (leftAt i).trans value⟩
      · obtain ⟨i, position, value⟩ := (readRight n x).mp right
        exact ⟨rightPos i, Or.inr ⟨i, rfl⟩, position, (rightAt i).trans value⟩
    · rintro ⟨k, family, position, value⟩
      rcases family with hleft | hright
      · obtain ⟨i, rfl⟩ := hleft
        exact Or.inl ((readLeft n x).mpr ⟨i, position, (leftAt i).symm.trans value⟩)
      · obtain ⟨i, rfl⟩ := hright
        exact Or.inr ((readRight n x).mpr ⟨i, position, (rightAt i).symm.trans value⟩)
  refine ⟨h, fun y => (rows y).trans ?_⟩
  constructor
  · rintro ⟨yD, moves⟩
    obtain ⟨a, aD, rfl⟩ := (full D y).mp yD
    rcases moves with picked | ⟨n, x, code, family⟩
    · obtain ⟨c, cC, same⟩ := (full C₀ (e a)).mp picked
      have ca : c = a := inj same
      subst c
      refine ⟨a, split, ?_, rfl⟩
      rw [atCandidate]
      exact (candidateRows a).mp cC
    · obtain ⟨n₀, _, x₀, _, old⟩ := (product a).mp aD
      obtain ⟨rfl, rfl⟩ := kpair_injective_l N code (image_kpair_l e full old)
      obtain ⟨k, _, position, value⟩ := (classify n₀ x₀).mp family
      refine ⟨a, k, ?_, rfl⟩
      rw [position, value]
      exact old
  · rintro ⟨a, k, code, rfl⟩
    have aD : M.mem a D := (product a).mpr ⟨index k, indexIn k,
      prikryJoinValue_l split cut first g f candidate k, valuesIn k, code⟩
    have guard : N.mem (e a) oldProduct := (full D (e a)).mpr ⟨a, aD, rfl⟩
    refine ⟨guard, ?_⟩
    rcases cover k with hk | hleft | hright
    · subst k
      rw [atCandidate] at code
      exact Or.inl ((full C₀ (e a)).mpr ⟨a, (candidateRows a).mpr code, rfl⟩)
    · obtain ⟨i, rfl⟩ := hleft
      exact Or.inr ⟨e (index (leftPos i)),
        e (prikryJoinValue_l split cut first g f candidate (leftPos i)), image_kpair_l e full code,
        (classify (index (leftPos i))
          (prikryJoinValue_l split cut first g f candidate (leftPos i))).mpr
          ⟨leftPos i, Or.inl ⟨i, rfl⟩, rfl, rfl⟩⟩
    · obtain ⟨i, rfl⟩ := hright
      exact Or.inr ⟨e (index (rightPos i)),
        e (prikryJoinValue_l split cut first g f candidate (rightPos i)), image_kpair_l e full code,
        (classify (index (rightPos i))
          (prikryJoinValue_l split cut first g f candidate (rightPos i))).mpr
          ⟨rightPos i, Or.inr ⟨i, rfl⟩, rfl, rfl⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
