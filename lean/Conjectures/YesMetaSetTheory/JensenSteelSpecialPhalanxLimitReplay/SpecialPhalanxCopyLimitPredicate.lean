import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimitRows
import Conjectures.YesMetaSetTheory.JensenSteelCoverPhalanxLimitLayer.PhalanxCoverLimitLayer

/-! # 回放极限的原谓词

Jensen–Steel 5.16、MSS 3.17。取实际极限复制图下的上方极限谓词原像。
旧复制图与上入腿的谓词保持，经实际交换方块传给下入腿。覆盖性证明
该原像恰为所有原入腿所推送的谓词，并给出原树的真实极限谓词行。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 消费极限回放产生的两个实际锥和同一复制因子。上层已经选定
    谓词时，原谓词同时由其原像和原枝的全部有效代表确定。 -/
theoremₛ js_cover_copy_replay_limit_predicate_l
    {ω s α Q G Q' G' F B B' d Y S d' Y' S' P P' j A' Mark Mark' : M.Domain}
    (next : M.SuccessorOf α s) (ord : M.IsOrdinal α)
    (marks : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) Mark s)
    (copy : Js_cover_copy_rows_d Z ω s Q G Q' G' F)
    (cone : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P) (upper : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B' Q' G' d' Y' S' P')
    (inside : M.MemberSubset B s) (sub : M.MemberSubset B B')
    (lowerRows : ∀ i, M.mem i B → ∃ c X R, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (upperRows : ∀ i, M.mem i B' → ∃ c X R, Rd_entry_d i c Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (factor : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' j)
    (square : ∀ i f u v x x' y y', Rd_entry_d i f P → Rd_entry_d i u F → Rd_entry_d i v P' →
      Rd_entry_d x y f → Rd_entry_d x x' u → Rd_entry_d x' y' v → Rd_entry_d y y' j)
    (copyMarks : ∀ i u x x', M.mem i B → Rd_entry_d i u F → Rd_entry_d x x' u →
      (Js_cover_stage_mark_d Mark i x ↔ Js_cover_stage_mark_d Mark' i x'))
    (upperMarks : ∀ i v x' y', Rd_entry_d i v P' → Rd_entry_d x' y' v →
      (Js_cover_stage_mark_d Mark' i x' ↔ M.mem y' A')) :
    ∃ A MarkNew, M.MemberSubset A Y ∧ M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) MarkNew α ∧
      (∀ i H, Rd_entry_d i H MarkNew ↔ Rd_entry_d i H Mark ∨ i = s ∧ H = A) ∧
      (∀ x y, Rd_entry_d x y j → (M.mem x A ↔ M.mem y A')) ∧
      (∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
        (Js_cover_stage_mark_d Mark i x ↔ M.mem y A)) ∧
      ∀ y, M.mem y A ↔
        ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f ∧ Js_cover_stage_mark_d Mark i x := by
  obtainₛ A, readA := ⟪x ∈ Y | ∃ y ∈ A', Rd_entry_d(x, y, j)⟫
  have bound x (hx : M.mem x A) : M.mem x Y := ((readA x).mp hx).1
  have reflect x y (xy : Rd_entry_d x y j) : M.mem x A ↔ M.mem y A' := by
    constructor
    · intro hx
      obtain_dep ⟨_, z, hz, xz⟩ := (readA x).mp hx
      exact (factor.1.1.1.2 x z y xz xy) ▸ hz
    · intro hy
      exact (readA x).mpr ⟨factor.1.1.input_mem_of_pairMember xy, y, hy, xy⟩
  have stable i f x y (hf : Rd_entry_d i f P) (xy : Rd_entry_d x y f) :
      Js_cover_stage_mark_d Mark i x ↔ M.mem y A := by
    have hi := (cone.domain i).mpr ⟨f, hf⟩
    have hi' := sub i hi
    obtain_dep ⟨u, hu⟩ := copy.total i (inside i hi)
    obtain_dep ⟨v, hv⟩ := (upper.domain i).mp hi'
    obtain_dep ⟨c, X, R, ic, mx⟩ := lowerRows i hi
    obtain_dep ⟨c', X', R', ic', mx'⟩ := upperRows i hi'
    have leg := cone.elementary i f c X R hf ic mx
    have old := copy.typed i u c X R c' X' R' hu ic ic' mx mx'
    have upperLeg := upper.elementary i v c' X' R' hv ic' mx'
    obtain_dep ⟨x', hx', xx'⟩ := old.1.1.2.2 x (leg.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨y', _, x'y'⟩ := upperLeg.1.1.2.2 x' hx'
    have yy' := square i f u v x x' y y' hf hu hv xy xx' x'y'
    exact (copyMarks i u x x' hi hu xx').trans ((upperMarks i v x' y' hv x'y').trans (reflect y y' yy').symm)
  obtain_dep ⟨MarkNew, newMarks, readMark⟩ :=
    Structure.IsSequenceOfLength.exists_append (value := A) (ZF.modelsKP Z) (kp_pair_l (ZF.modelsKP Z)) marks ord next
  refine ⟨A, MarkNew, bound, newMarks, readMark, reflect, stable, ?_⟩
  intro y
  constructor
  · intro hy
    obtain_dep ⟨i, f, x, hf, xy⟩ := cone.cover y (bound y hy)
    exact ⟨i, f, x, hf, xy, (stable i f x y hf xy).mpr hy⟩
  · rintro ⟨i, f, x, hf, xy, marked⟩
    exact (stable i f x y hf xy).mp marked

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
