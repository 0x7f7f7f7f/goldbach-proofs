import Conjectures.LanglandsBridges.FundamentalMatchingExponentialDetection.ScalarExtension
import Mathlib.Analysis.Matrix.Order

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 31.1.
   The compact form, multiplicity-one adjointness and all matching projectors. -/

namespace MatchingB
noncomputable section
open Module Matrix
open scoped ComplexOrder
abbrev End26 := Mat ℂ
abbrev V26 := Vec ℂ
def Q (G : End26) (x y : V26) := star x ⬝ᵥ (G *ᵥ y)
def Mate (G X Y : End26) := G * X = Yᴴ * G
def UnitaryData (e f h : Node → End26) (G : End26) :=
  ∀ i, Mate G (e i) (f i) ∧ Mate G (f i) (e i) ∧ Mate G (h i) (h i)
variable {G X Y : End26} {e f h : Node → End26}
theorem q_adj (hm : Mate G X Y) (x y : V26) : Q G x (op X y) = Q G (op Y x) y := by
  simp only [Q,op,Matrix.toLin'_apply,star_mulVec,← dotProduct_mulVec,mulVec_mulVec];rw [hm]
theorem mate_star (hm : Mate G X Y) : Mate Gᴴ Y X := by
  simpa only [Mate,conjTranspose_mul,conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose hm.symm
theorem mate_symm (hm : Mate G X Y) (hm' : Mate G Y X) (c : ℂ) :
    Mate (c • G + (c • G)ᴴ) X Y := by
  have h1 : Mate (c • G) X Y := by rw [Mate,Matrix.smul_mul,Matrix.mul_smul,hm]
  have h2 : Mate (c • G) Y X := by rw [Mate,Matrix.smul_mul,Matrix.mul_smul,hm']
  rw [Mate,Matrix.add_mul,Matrix.mul_add,h1,mate_star h2]
def adjoint (e : Node → End26) (i : Node) := (e i)ᴴ
theorem star_rel (hr : Relations e f h) : Relations (adjoint f) (adjoint e) (adjoint h) := by
  have ht := (map_rel (starRingEnd ℂ) _ _ _).mpr (trans_rel hr)
  exact ht
theorem star_nz (hr : Relations e f h) (he : e ≠ 0) : adjoint f ≠ 0 := by
  intro hz
  have hf : f = 0 := by
    funext i
    simpa [adjoint] using congrArg Matrix.conjTranspose (congrFun hz i)
  exact he (trivial_zero (opposite hr) hf).2
theorem compact_start (hr : Relations e f h) (he : e ≠ 0)
    {x : V26} (hx : x ≠ 0) (hw : wt h short x) :
    ∃ G, UnitaryData e f h G ∧ IsHermitian G ∧ 0 < Q G x x := by
  obtain ⟨g,hg⟩ := intertwine hr he (star_rel hr) (star_nz hr he)
  let T := LinearMap.toMatrix' g.toLinearMap
  have tm (X Y : End26) (hy : Along X Yᴴ g) : Mate T X Y := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_mul_apply,Matrix.toLin'_mul_apply,show T.toLin' = _ from
      Matrix.toLin'_toMatrix' g.toLinearMap]
    exact hy v
  have ht : UnitaryData e f h T :=
    fun i => ⟨tm _ _ (hg i).1,tm _ _ (hg i).2.1,tm _ _ (hg i).2.2⟩
  have ha : star (g x) ≠ 0 := by simpa using (show g x ≠ 0 from fun h => hx
    (g.injective (h.trans (map_zero _).symm)))
  have haw : wt (tr h) short (star (g x)) := by
    intro i
    have hh : g (op (h i) x) = (h i)ᴴ *ᵥ g x := (hg i).2.2 x
    rw [hw i,map_smul] at hh
    have hh' := congrArg star hh.symm
    simpa [tr,op,star_mulVec,Matrix.mulVec_transpose,star_smul] using hh'
  have hn : Q T x x ≠ 0 := by
    intro hz
    have hh : star (g x) ⬝ᵥ x = 0 := by
      have hs := congrArg star hz
      simpa [Q,T,star_dotProduct,dotProduct_comm] using hs
    have h0 : codes e (star (g x)) x = 0 := by
      funext s
      cases s with
      | nil => exact hh
      | cons i s =>
        change readout e _ s (op (e i) x) = 0
        rw [highest_annihilated hr hx hw,map_zero]
    exact hx (code_inj hr ha haw (h0.trans (map_zero _).symm))
  let c := (Q T x x)⁻¹
  let U := c • T
  have hq : Q U x x = 1 := by
    unfold Q U;rw [Matrix.smul_mulVec,dotProduct_smul];exact inv_mul_cancel₀ hn
  have hq' : Q Uᴴ x x = 1 := by
    rw [Q,star_dotProduct,star_mulVec,← dotProduct_mulVec,conjTranspose_conjTranspose,
      show star x ⬝ᵥ U *ᵥ x = 1 from hq,star_one]
  refine ⟨U+Uᴴ,fun i => ⟨mate_symm (ht i).1 (ht i).2.1 c,mate_symm (ht i).2.1 (ht i).1 c,
    mate_symm (ht i).2.2 (ht i).2.2 c⟩,?_,?_⟩
  · rw [IsHermitian,conjTranspose_add,conjTranspose_conjTranspose,add_comm]
  · rw [Q,Matrix.add_mulVec,dotProduct_add,show star x ⬝ᵥ U *ᵥ x = 1 from hq,
      show star x ⬝ᵥ Uᴴ *ᵥ x = 1 from hq']
    exact add_pos one_pos one_pos
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
open scoped ComplexOrder
variable {G : End26} {e f h : Node → End26}
theorem q_smul (G : End26) (x y : V26) (c : ℂ) : Q G x (c • y) = c * Q G x y := by
  rw [Q,Matrix.mulVec_smul,dotProduct_smul];rfl
theorem q_smul' (G : End26) (x y : V26) (c : ℂ) : Q G (c • x) y = star c * Q G x y := by
  rw [Q,star_smul,smul_dotProduct];rfl
theorem q_add (G : End26) (x y z : V26) : Q G x (y+z) = Q G x y + Q G x z := by
  rw [Q,Matrix.mulVec_add,dotProduct_add];rfl
theorem q_add' (G : End26) (x y z : V26) : Q G (x+y) z = Q G x z + Q G y z := by
  rw [Q,star_add,add_dotProduct];rfl
theorem q_nz {x : V26} (hx : 0 < Q G x x) : x ≠ 0 := by
  intro he;subst x;simp [Q] at hx
def HasPos (G : End26) (h : Node → End26) (w : Weight) :=
  ∃ x, wt h w x ∧ 0 < Q G x x
theorem pos_step (hr : Relations e f h) (hs : occurs h short) (hm : UnitaryData e f h G)
    {w : Weight} (hw : HasPos G h w) (i : Node) (hp : w i = 1 ∨ w i = 2)
    (ho : unpack (w+col i) ∉ allWeights) : HasPos G h (refl i w) := by
  obtain ⟨x,hx,hq⟩ := hw
  let y := op (f i) x
  have he := raising hr hx i (outside hr hs (step_e hr hx i) ho)
  have hy : 0 < Q G y y := by
    unfold y
    rw [← q_adj (hm i).1,he,q_smul]
    apply mul_pos _ hq
    rcases hp with hp|hp
    · rw [hp,Int.cast_one];exact one_pos
    · rw [hp,Int.cast_ofNat];exact two_pos
  rcases hp with hp|hp
  · rw [refl,hp,one_smul]; exact ⟨y,step_f hr hx i,hy⟩
  · rw [refl,hp,two_smul,← sub_sub]
    refine ⟨_,step_f hr (step_f hr hx i) i,?_⟩
    have hh : op (e i) * op (f i) - op (f i) * op (e i) = op (h i) := by
      simpa only [op,map_sub,Matrix.toLin'_mul,Module.End.mul_eq_comp,if_true] using
        congrArg Matrix.toLin' (hr i i).2.2.2
    have hw' : (w-col i) i = 0 := by simp [hp,col]
    change 0 < Q G (op (f i) y) (op (f i) y)
    have hey : op (e i) y = (2:ℂ) • x := by rwa [hp,Int.cast_ofNat] at he
    rw [← q_adj (hm i).1,← Module.End.mul_apply,sub_eq_iff_eq_add.mp hh,
      LinearMap.add_apply,Module.End.mul_apply,show op (h i) y = _ from step_f hr hx i i,
      hw',Int.cast_zero,zero_smul,zero_add,hey,map_smul,q_smul]
    exact mul_pos two_pos hy
theorem pos_orbit (hr : Relations e f h) (hs : occurs h short) (hu : UnitaryData e f h G) (h0 : HasPos G h short) :
    ∀ u ∈ shorts, HasPos G h (vec4 u) := by
  have h1 : HasPos G h (vec4 (0, 0, 1, -1)) := by
    have he : refl 3 (vec4 (0, 0, 0, 1)) = vec4 (0, 0, 1, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h0 3 (by decide) (by decide)
  have h2 : HasPos G h (vec4 (0, 1, -1, 0)) := by
    have he : refl 2 (vec4 (0, 0, 1, -1)) = vec4 (0, 1, -1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h1 2 (by decide) (by decide)
  have h3 : HasPos G h (vec4 (1, -1, 1, 0)) := by
    have he : refl 1 (vec4 (0, 1, -1, 0)) = vec4 (1, -1, 1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h2 1 (by decide) (by decide)
  have h4 : HasPos G h (vec4 (-1, 0, 1, 0)) := by
    have he : refl 0 (vec4 (1, -1, 1, 0)) = vec4 (-1, 0, 1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h3 0 (by decide) (by decide)
  have h5 : HasPos G h (vec4 (1, 0, -1, 1)) := by
    have he : refl 2 (vec4 (1, -1, 1, 0)) = vec4 (1, 0, -1, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h3 2 (by decide) (by decide)
  have h6 : HasPos G h (vec4 (-1, 1, -1, 1)) := by
    have he : refl 2 (vec4 (-1, 0, 1, 0)) = vec4 (-1, 1, -1, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h4 2 (by decide) (by decide)
  have h7 : HasPos G h (vec4 (1, 0, 0, -1)) := by
    have he : refl 3 (vec4 (1, 0, -1, 1)) = vec4 (1, 0, 0, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h5 3 (by decide) (by decide)
  have h8 : HasPos G h (vec4 (0, -1, 1, 1)) := by
    have he : refl 1 (vec4 (-1, 1, -1, 1)) = vec4 (0, -1, 1, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h6 1 (by decide) (by decide)
  have h9 : HasPos G h (vec4 (-1, 1, 0, -1)) := by
    have he : refl 3 (vec4 (-1, 1, -1, 1)) = vec4 (-1, 1, 0, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h6 3 (by decide) (by decide)
  have h10 : HasPos G h (vec4 (0, 0, -1, 2)) := by
    have he : refl 2 (vec4 (0, -1, 1, 1)) = vec4 (0, 0, -1, 2) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h8 2 (by decide) (by decide)
  have h11 : HasPos G h (vec4 (0, -1, 2, -1)) := by
    have he : refl 3 (vec4 (0, -1, 1, 1)) = vec4 (0, -1, 2, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h8 3 (by decide) (by decide)
  have h12 : HasPos G h (vec4 (0, 0, 1, -2)) := by
    have he : refl 3 (vec4 (0, 0, -1, 2)) = vec4 (0, 0, 1, -2) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h10 3 (by decide) (by decide)
  have h13 : HasPos G h (vec4 (0, 1, -2, 1)) := by
    have he : refl 2 (vec4 (0, -1, 2, -1)) = vec4 (0, 1, -2, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h11 2 (by decide) (by decide)
  have h14 : HasPos G h (vec4 (0, 1, -1, -1)) := by
    have he : refl 2 (vec4 (0, 0, 1, -2)) = vec4 (0, 1, -1, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h12 2 (by decide) (by decide)
  have h15 : HasPos G h (vec4 (1, -1, 0, 1)) := by
    have he : refl 1 (vec4 (0, 1, -2, 1)) = vec4 (1, -1, 0, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h13 1 (by decide) (by decide)
  have h16 : HasPos G h (vec4 (1, -1, 1, -1)) := by
    have he : refl 1 (vec4 (0, 1, -1, -1)) = vec4 (1, -1, 1, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h14 1 (by decide) (by decide)
  have h17 : HasPos G h (vec4 (-1, 0, 0, 1)) := by
    have he : refl 0 (vec4 (1, -1, 0, 1)) = vec4 (-1, 0, 0, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h15 0 (by decide) (by decide)
  have h18 : HasPos G h (vec4 (-1, 0, 1, -1)) := by
    have he : refl 0 (vec4 (1, -1, 1, -1)) = vec4 (-1, 0, 1, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h16 0 (by decide) (by decide)
  have h19 : HasPos G h (vec4 (1, 0, -1, 0)) := by
    have he : refl 2 (vec4 (1, -1, 1, -1)) = vec4 (1, 0, -1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h16 2 (by decide) (by decide)
  have h20 : HasPos G h (vec4 (-1, 1, -1, 0)) := by
    have he : refl 2 (vec4 (-1, 0, 1, -1)) = vec4 (-1, 1, -1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h18 2 (by decide) (by decide)
  have h21 : HasPos G h (vec4 (0, -1, 1, 0)) := by
    have he : refl 1 (vec4 (-1, 1, -1, 0)) = vec4 (0, -1, 1, 0) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h20 1 (by decide) (by decide)
  have h22 : HasPos G h (vec4 (0, 0, -1, 1)) := by
    have he : refl 2 (vec4 (0, -1, 1, 0)) = vec4 (0, 0, -1, 1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h21 2 (by decide) (by decide)
  have h23 : HasPos G h (vec4 (0, 0, 0, -1)) := by
    have he : refl 3 (vec4 (0, 0, -1, 1)) = vec4 (0, 0, 0, -1) := by
      funext i;fin_cases i <;> rfl
    rw [← he];exact pos_step hr hs hu h22 3 (by decide) (by decide)
  simp only [shorts,List.forall_mem_cons]
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,by simp⟩

end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
open scoped ComplexOrder
variable {G : End26} {e f h : Node → End26}
theorem pos_root (hr : Relations e f h) (hs : occurs h short) (hm : UnitaryData e f h G)
    (hp : HasPos G h short) {w : Weight} (hw : w ≠ 0) {x : V26} (hx : wt h w x) (hn : x ≠ 0) :
    0 < Q G x x := by
  have hi := in_spectrum hr hs (show occurs h w from ⟨x,hn,hx⟩)
  have hi' : unpack w ∈ shorts := by
    rcases List.mem_cons.mp hi with he|h'
    · apply False.elim;apply hw
      rw [← repack w,he];funext i;fin_cases i <;> rfl
    · exact h'
  obtain ⟨y,hy,hq⟩ := pos_orbit hr hs hm hp _ hi'
  rw [repack] at hy
  obtain ⟨c,rfl⟩ := root_line hr hs hw hx hy (q_nz hq)
  have hc : c ≠ 0 := fun h => hn (by rw [h,zero_smul])
  rw [q_smul,q_smul',← mul_assoc,mul_comm c]
  exact mul_pos (star_mul_self_pos_iff.mpr hc) hq
theorem pos_center (hr : Relations e f h) (hs : occurs h short) (hm : UnitaryData e f h G)
    (hp : HasPos G h short) (F : Frame e f h) (c d : ℂ)
    (hn : central F c d ≠ 0) : 0 < Q G (central F c d) (central F c d) := by
  have ha : Q G F.a F.a = 2 * Q G F.u F.u := by
    calc
      _ = Q G (op (f 2) F.u) F.a := by rw [F.fa]
      _ = _ := by rw [← q_adj (hm 2).1,F.ha2,q_smul]
  have hb : Q G F.b F.b = 2 * Q G F.v F.v := by
    calc
      _ = Q G (op (f 3) F.v) F.b := by rw [F.fb]
      _ = _ := by rw [← q_adj (hm 3).1,F.hb3,q_smul]
  have hab : Q G F.a F.b = Q G F.u F.u := by
    rw [← F.fa,← q_adj (hm 2).1,F.hb2]
  have hab' : Q G F.a F.b = Q G F.v F.v := by
    rw [← F.fb,q_adj (hm 3).2.1,F.ha3]
  have hba : Q G F.b F.a = Q G F.u F.u := by
    rw [← F.fa,q_adj (hm 2).2.1,F.hb2]
  have hv := hab'.symm.trans hab
  have he : Q G (central F c d) (central F c d) =
      (star c*c + star d*d + star (c+d)*(c+d)) * Q G F.u F.u := by
    simp only [central,q_add,q_add',q_smul,q_smul',ha,hb,hab,hba,hv,star_add]; ring
  rw [he]
  have hc : col 2 ≠ 0 := fun h => (by decide : (2:ℤ) ≠ 0) (congrFun h 2)
  apply mul_pos _ (pos_root hr hs hm hp hc F.hu F.hu0)
  apply add_pos_of_pos_of_nonneg _ (star_mul_self_nonneg _)
  by_cases h0 : c = 0
  · have hd : d ≠ 0 := by intro h;apply hn;simp [central,h,h0]
    exact add_pos_of_nonneg_of_pos (star_mul_self_nonneg _) (star_mul_self_pos_iff.mpr hd)
  · exact add_pos_of_pos_of_nonneg (star_mul_self_pos_iff.mpr h0) (star_mul_self_nonneg _)
theorem orthogonal (hm : UnitaryData e f h G) {x y : V26} {u v : Weight}
    (hx : wt h u x) (hy : wt h v y) (hne : u ≠ v) : Q G x y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have he := q_adj (hm i).2.2 x y
  rw [hx i,hy i,q_smul,q_smul',star_intCast] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left (by exact_mod_cast Ne.symm hi)
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix Finset
open scoped ComplexOrder Classical
variable {G : End26} {e f h : Node → End26}
theorem pos_sum {ι : Type} [Fintype ι] (v : ι → V26)
    (ho : ∀ i j, i ≠ j → Q G (v i) (v j) = 0)
    (hp : ∀ i, v i ≠ 0 → 0 < Q G (v i) (v i))
    (hne : ∑ i, v i ≠ 0) : 0 < Q G (∑ i, v i) (∑ i, v i) := by
  have hl (s : Finset ι) (x : V26) : Q G (∑ i ∈ s, v i) x = ∑ i ∈ s, Q G (v i) x := by
    induction s using Finset.induction_on with
    | empty => simp [Q]
    | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,q_add',ih]
  have hr (s : Finset ι) (x : V26) : Q G x (∑ i ∈ s, v i) = ∑ i ∈ s, Q G x (v i) := by
    induction s using Finset.induction_on with
    | empty => simp [Q]
    | @insert i s hi ih => rw [sum_insert hi,sum_insert hi,q_add,ih]
  rw [hl]
  have he (i : ι) : Q G (v i) (∑ j,v j) = Q G (v i) (v i) := by
    rw [hr,sum_eq_single i]
    · exact fun j _ hj => ho i j (Ne.symm hj)
    · simp
  simp_rw [he]
  apply sum_pos'
  · intro i _
    by_cases hi : v i = 0
    · simp [hi,Q]
    · exact (hp i hi).le
  · obtain ⟨i,hi,hv⟩ := exists_ne_zero_of_sum_ne_zero hne
    exact ⟨i,hi,hp i hv⟩
theorem compact_form (hr : Relations e f h) (he : e ≠ 0) :
    ∃ G, UnitaryData e f h G ∧ G.PosDef := by
  have hs := (both hr he).1
  obtain ⟨a,ha,hwa⟩ := hs
  obtain ⟨G,hm,hherm,hpos⟩ := compact_start hr he ha hwa
  have hp : HasPos G h short := ⟨a,hwa,hpos⟩
  have hs' : occurs h short := ⟨a,ha,hwa⟩
  obtain ⟨F⟩ := frame_exists hr hs'
  obtain ⟨B,ba,bb,hw⟩ := frame_basis hr hs' F
  refine ⟨G,hm,posDef_iff_dotProduct_mulVec.mpr ⟨hherm,?_⟩⟩
  intro x hx
  let v : Option Root → V26
    | none => central F (B.repr x (.inl 0)) (B.repr x (.inl 1))
    | some i => B.repr x (.inr i) • B (.inr i)
  let w : Option Root → Weight
    | none => 0
    | some i => vec4 i.val
  have hsx : ∑ i, v i = x := by
    refine Eq.trans ?_ (B.sum_repr x)
    rw [Fintype.sum_option,Fintype.sum_sum_type,Fin.sum_univ_two,ba,bb];rfl
  have hwv (i : Option Root) : wt h (w i) (v i) := by
    cases i with
    | none => exact central_wt F _ _
    | some i =>
      intro j
      change op (h j) (_ • B (.inr i)) = _ • (_ • B (.inr i))
      rw [map_smul,hw _ j,smul_comm];rfl
  have hi : Function.Injective w := by
    rintro (_|i) (_|j) hh
    · rfl
    · exact ((nz_root j) hh.symm).elim
    · exact ((nz_root i) hh).elim
    · exact congrArg some (Subtype.ext (vec_inj hh))
  change 0 < Q G x x
  rw [← hsx]
  apply pos_sum v (fun i j h => orthogonal hm (hwv i) (hwv j) (fun he => h (hi he))) _ (fun he => hx (hsx.symm.trans he))
  rintro (_|i) hn
  · exact pos_center hr hs' hm hp F _ _ hn
  · exact pos_root hr hs' hm hp (nz_root i) (hwv (.some i)) hn
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    {e f h e' f' h' : Node → Mat E}
def Inter (e f h e' f' h' : Node → Mat E) (L : Incl E) :=
  ∀ i, L * e i = deriv (e' i) * L ∧ L * f i = deriv (f' i) * L ∧ L * h i = deriv (h' i) * L
theorem contraction_inter {L : Incl E} (hl : Inter e f h e' f' h' L)
    {g : Vec E ≃ₗ[E] Vec E}
    (hg : ∀ i, Along (contra e' i) (e i) g ∧ Along (contra f' i) (f i) g ∧
      Along (contra h' i) (h i) g) :
    Invariant (contracted (L.toLin'.comp g.toLinearMap)) (contra e') (contra f') (contra h') := by
  have hi (X Y : Mat E) (hx : L * X = deriv Y * L) (hy : Along (-Yᵀ) X g) :
      Inv (contracted (L.toLin'.comp g.toLinearMap)) (-Yᵀ) := by
    apply inv_contr
    intro z
    change L.toLin' (g (op (-Yᵀ) z)) = (deriv Y).toLin' (L.toLin' (g z))
    rw [show g (op (-Yᵀ) z) = op X (g z) from hy z,op,← Matrix.toLin'_mul_apply,
      hx, Matrix.toLin'_mul_apply]
  exact fun i => ⟨hi _ _ (hl i).1 (hg i).1,hi _ _ (hl i).2.1 (hg i).2.1,
    hi _ _ (hl i).2.2 (hg i).2.2⟩
theorem unique_inter (hr : Relations e f h) (he : e ≠ 0) (hr' : Relations e' f' h')
    (he' : e' ≠ 0) {L M : Incl E} (hl : Inter e f h e' f' h' L)
    (hm : Inter e f h e' f' h' M) (hi : Function.Injective M.toLin') :
    ∃ c : E, L = c • M := by
  obtain ⟨g,hg⟩ := intertwine (contra_rel hr') (contra_nz he') hr he
  have ht := contra_rel hr'
  have hs := (both ht (contra_nz he')).1
  obtain ⟨c,hc⟩ := multiplicity ht hs (contraction_inter hl hg) (contraction_inter hm hg)
    (contracted_ne (hi.comp g.injective))
  refine ⟨c,Matrix.toLin'.injective ?_⟩
  apply LinearMap.ext
  intro v
  obtain ⟨z,rfl⟩ := g.surjective v
  rw [map_smul,LinearMap.smul_apply]
  funext p
  obtain ⟨i,j⟩ := p
  have heq := hc (Pi.single i 1) (Pi.single j 1) z
  change tensor (Pi.single i 1) (Pi.single j 1) ⬝ᵥ L.toLin' (g z) =
    c * (tensor (Pi.single i 1) (Pi.single j 1) ⬝ᵥ M.toLin' (g z)) at heq
  simpa [dotProduct,Fintype.sum_prod_type,tensor_apply,Pi.single_apply,ite_mul] using heq
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix
open scoped ComplexOrder Kronecker
variable {e f h : Node → End26} {G H X Y : End26} {L : Incl ℂ} {R : Proj ℂ}
theorem der_mate (hm : Mate G X Y) :
    (G ⊗ₖ G) * deriv X = deriv Yᴴ * (G ⊗ₖ G) := by
  rw [deriv,deriv,Matrix.mul_add,Matrix.add_mul]
  simp only [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [hm]
theorem der_star (Y : End26) : (deriv Y)ᴴ = deriv Yᴴ := by
  simp only [deriv,conjTranspose_add,conjTranspose_kronecker,conjTranspose_one]
theorem left_side (hl : R*L = 1) (hx : Central (L*R) X) (hm : Mate G X Y) :
    ((G ⊗ₖ G)*L)*cut L R X = deriv Yᴴ * ((G ⊗ₖ G)*L) := by
  rw [Matrix.mul_assoc,incl_comm hl hx,← Matrix.mul_assoc,der_mate hm,Matrix.mul_assoc]
theorem right_side (hl : R*L = 1) (hy : Central (L*R) Y)
    (hm : Mate H (cut L R X) (cut L R Y)) :
    (Rᴴ*H)*cut L R X = deriv Yᴴ * (Rᴴ*H) := by
  have hh := congrArg Matrix.conjTranspose (proj_comm hl hy)
  rw [conjTranspose_mul,conjTranspose_mul,der_star] at hh
  rw [Matrix.mul_assoc,hm,← Matrix.mul_assoc,hh,Matrix.mul_assoc]
theorem p_self (hr : Relations e f h) (he : e ≠ 0) (hl : R*L = 1)
    (hc : Compatible (L*R) e f) (hm : UnitaryData e f h G) (hp : G.PosDef) :
    (L*R)ᴴ * (G ⊗ₖ G) = (G ⊗ₖ G) * (L*R) := by
  have hr' := cut_rel hr hc hl
  have he' := restricted_nonzero hr he hc hl
  obtain ⟨H,hH,hpos⟩ := compact_form hr' he'
  have hs : Inter (cut L R ∘ e) (cut L R ∘ f) (cut L R ∘ h)
      (adjoint f) (adjoint e) (adjoint h) ((G ⊗ₖ G)*L) :=
    fun i => ⟨left_side hl (hc i).1 (hm i).1,left_side hl (hc i).2 (hm i).2.1,
      left_side hl (centralH hr hc i) (hm i).2.2⟩
  have ht : Inter (cut L R ∘ e) (cut L R ∘ f) (cut L R ∘ h)
      (adjoint f) (adjoint e) (adjoint h) (Rᴴ*H) :=
    fun i => ⟨right_side hl (hc i).2 (hH i).1,right_side hl (hc i).1 (hH i).2.1,
      right_side hl (centralH hr hc i) (hH i).2.2⟩
  have hh : Lᴴ*Rᴴ = 1 := by rw [← conjTranspose_mul,hl,conjTranspose_one]
  have hi : Function.Injective (Rᴴ*H).toLin' := by
    intro x y heq
    have hx := congrArg Lᴴ.toLin' heq
    rw [← Matrix.toLin'_mul_apply,← Matrix.toLin'_mul_apply,← Matrix.mul_assoc,hh,
      Matrix.one_mul] at hx
    exact hpos.mulVec_injective hx
  obtain ⟨c,hc'⟩ := unique_inter hr' he' (star_rel hr) (star_nz hr he) hs ht hi
  have ha : (L*R)ᴴ * ((G ⊗ₖ G)*(L*R)) = (G ⊗ₖ G)*(L*R) := by
    rw [← Matrix.mul_assoc (G ⊗ₖ G),hc',conjTranspose_mul,Matrix.smul_mul,Matrix.mul_smul]
    rw [← Matrix.mul_assoc (Rᴴ*Lᴴ),← Matrix.mul_assoc (Rᴴ*Lᴴ),Matrix.mul_assoc Rᴴ Lᴴ,hh,Matrix.mul_one]
  have hb := congrArg Matrix.conjTranspose ha
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_kronecker,
    hp.isHermitian.eq,Matrix.mul_assoc] at hb
  exact hb.symm.trans ha
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix Finset
open scoped ComplexOrder Kronecker Classical
variable {G : End26} {n r t : ℕ}
def gram (G : End26) (n t : ℕ) : Matrix (W n t) (W n t) ℂ :=
  Matrix.of fun x y => (if x.1 = y.1 then (1:ℂ) else 0) * ∏ i, G (x.2 i) (y.2 i)
theorem gram_pos (hg : G.PosDef) (n t : ℕ) : (gram G n t).PosDef := by
  induction n with
  | zero =>
    have hi : Function.Injective (Prod.fst : W 0 t → Fin t) :=
      fun _ _ h => Prod.ext h (Subsingleton.elim _ _)
    have he : gram G 0 t = (1 : Matrix (Fin t) (Fin t) ℂ).submatrix Prod.fst Prod.fst := by
      ext;simp [gram,Matrix.one_apply]
    rw [he]
    exact (Matrix.PosDef.one).submatrix hi
  | succ n ih =>
    let f : W (n+1) t → I × W n t := fun x => (x.2 0,x.1,fun i => x.2 i.succ)
    have hi : Function.Injective f := by
      intro x y h
      simp only [f,Prod.mk.injEq] at h
      refine Prod.ext h.2.1 (funext ?_)
      intro i
      cases i using Fin.cases with
      | zero => exact h.1
      | succ j => exact congrFun h.2.2 j
    have he : gram G (n+1) t = (G ⊗ₖ gram G n t).submatrix f f := by
      ext x y
      simp only [gram,Matrix.of_apply,Matrix.submatrix_apply,kroneckerMap_apply,f]
      rw [Fin.prod_univ_succ,mul_left_comm]
    rw [he]; exact (hg.kronecker ih).submatrix hi
def loose (G : End26) (p : S n r) (x y : W n t) :=
  (if x.1 = y.1 then (1:ℂ) else 0) *
    ∏ j : Fin (n-2*r), G (x.2 (p (.inr j))) (y.2 (p (.inr j)))
def assembly (G : End26) (P : Big ℂ) (p : S n r) : Matrix (W n t) (W n t) ℂ :=
  Matrix.of fun x y => loose G p x y * ∏ j, P (coords p x j) (coords p y j)
theorem gram_split (p : S n r) (x y : W n t) :
    gram G n t x y = loose G p x y *
       ∏ j, (G ⊗ₖ G) (coords p x j) (coords p y j) := by
  rw [gram,Matrix.of_apply,← Equiv.prod_comp p (fun i => G (x.2 i) (y.2 i)),
    Fintype.prod_sum_type,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,coords,kroneckerMap_apply,loose]
  simp [mul_comm,mul_left_comm,mul_assoc]
theorem gram_action (P : Big ℂ) (p : S n r) :
    A P p * gram G n t = assembly G (P * (G ⊗ₖ G)) p := by
  ext x y
  let F := fun z : Fin r → Pair => loose G p x y * ∏ i, P (coords p x i) (z i) *
    (G ⊗ₖ G) (z i) (coords p y i)
  symm
  calc
    _ = ∑ z, F z := by
      simp only [assembly,Matrix.of_apply,Matrix.mul_apply]
      rw [Fintype.prod_sum,mul_sum]
    _ = ∑ a with same p x a, F (coords p a) := (slice p x F).symm
    _ = _ := by
      rw [sum_filter,Matrix.mul_apply]
      refine sum_congr rfl ?_
      intro a _
      by_cases h : same p x a
      · have he : loose G p x y = loose G p a y := by
          unfold loose;rw [h.1];congr 1
          apply prod_congr rfl
          intro j _;rw [h.2 j]
        rw [if_pos h,gram_split p a y]
        simp only [F,he,prod_mul_distrib,A,Matrix.of_apply,if_pos (show x.1 = a.1 ∧ _ from h),
          one_mul,coords]
        ring
      · unfold same at h;simp [A,same,h]
end
end MatchingB

namespace MatchingB
noncomputable section
open Module Matrix Finset
open scoped ComplexOrder Kronecker Classical
variable {G : End26} {n r t : ℕ}
theorem assembly_star (P : Big ℂ) (p : S n r) :
    (assembly (t := t) G P p)ᴴ = assembly Gᴴ Pᴴ p := by
  ext x y
  simp only [conjTranspose_apply,assembly,Matrix.of_apply,loose,star_mul',star_prod]
  simp only [eq_comm (a := y.1)]
  split <;> simp
theorem A_star (P : Big ℂ) (p : S n r) : (A (t := t) P p)ᴴ = A Pᴴ p := by
  ext x y
  simp only [conjTranspose_apply,A,Matrix.of_apply,star_mul',star_prod]
  have he : (y.1 = x.1 ∧ ∀ j, y.2 (p (.inr j)) = x.2 (p (.inr j))) ↔
      (x.1 = y.1 ∧ ∀ j, x.2 (p (.inr j)) = y.2 (p (.inr j))) := by
    simp only [eq_comm (a := y.1),eq_comm (a := y.2 _)]
  simp only [he];split <;> simp
theorem gram_adj (hp : G.PosDef) (P : Big ℂ) (p : S n r)
    (ha : Pᴴ * (G ⊗ₖ G) = (G ⊗ₖ G) * P) :
    (A P p)ᴴ * gram G n t = gram G n t * A P p := by
  have hh : ((A P p)ᴴ * gram G n t)ᴴ = (A P p)ᴴ * gram G n t := by
    rw [A_star,gram_action,assembly_star,conjTranspose_mul,conjTranspose_kronecker,
      conjTranspose_conjTranspose,hp.isHermitian.eq,ha]
  rwa [conjTranspose_mul,conjTranspose_conjTranspose,(gram_pos hp n t).isHermitian.eq,eq_comm] at hh
theorem complex_good {e f h : Node → End26} {L : Incl ℂ} {R : Proj ℂ}
    {w : Family ℂ n r t} (hb : Bad e f h L R w) : False := by
  obtain ⟨he,hr,hl,hc,hn,hz⟩ := hb
  obtain ⟨G,hm,hp⟩ := compact_form hr he
  have ha := p_self hr he hl hc hm hp
  have hq := (gram_pos hp n t).dotProduct_mulVec_pos hn
  apply hq.ne'
  let v := total (L*R) w
  have pair (p : S n r) :
      star ((A (L*R) p).mulVec (w p)) ⬝ᵥ ((gram G n t).mulVec v) = 0 := by
    rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,gram_adj hp _ p ha,
      ← mulVec_mulVec,show (A (L*R) p).mulVec v = 0 from hz p,Matrix.mulVec_zero,dotProduct_zero]
  change star (∑ p,(A (L*R) p).mulVec (w p)) ⬝ᵥ ((gram G n t).mulVec v) = 0
  rw [star_sum,sum_dotProduct]
  exact sum_eq_zero fun p _ => pair p
theorem joint_zero {E : Type} [Field E] [CharZero E] {e f h : Node → Mat E} {P : Big E}
    (hr : Relations e f h) (he : e ≠ 0) (hp : P*P = P) (hd : P.rank = 26)
    (hc : Compatible P e f) {v : W n t → E} (hv : v ∈ D P n r t)
    (hz : ∀ p : S n r, (A P p).mulVec v = 0) : v = 0 := by
  obtain ⟨L,R,rfl,hl⟩ := decompose hp hd
  obtain ⟨w,rfl⟩ := as_total hv
  by_contra hn
  have hb : Bad e f h L R w := ⟨he,hr,hl,hc,hn,hz⟩
  obtain ⟨_,_,_,_,_,_,hbad⟩ := reduce_bad hb
  exact complex_good hbad
end
end MatchingB
