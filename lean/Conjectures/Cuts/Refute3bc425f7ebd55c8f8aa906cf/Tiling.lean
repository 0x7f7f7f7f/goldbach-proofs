import Conjectures.Cuts.Refute3bc425f7ebd55c8f8aa906cf.RowSelect

-- SPDX-License-Identifier: Apache-2.0
namespace TilingPlane
open Set
namespace ArrayProof
noncomputable section

lemma locate (W : Width) (x y : ℝ) (b : Bool) (h q : ℤ) (p : Piece) :
    (permits b h q ∧
      ((shape W).box p).In (x-location W b h q 0) (y-location W b h q 1)) ↔
    ∃ i, admitted W (band W x) ⌊x⌋ y b i ∧
      h = displacement ⌊x⌋ (band W x) i ∧ (q,p) = findAt W (band W x) ⌊x⌋ y b i := by
  rw [in_position]
  simp only [← sub_sub,find_exact W b]
  constructor
  · rintro ⟨hp,i,rfl,he⟩
    refine ⟨i,?_,rfl,he⟩
    rw [admitted,findAt,← he]
    exact hp
  · rintro ⟨i,ha,rfl,he⟩
    refine ⟨?_,i,rfl,he⟩
    rw [admitted,← he] at ha
    exact ha

theorem exact_plane (W : Width) : exactCover (centers W) (shape W).box := by
  intro x y
  obtain ⟨b,i,ha,hu⟩ := one_index W (band W x) ⌊x⌋ y
  let h := displacement ⌊x⌋ (band W x) i
  let a := findAt W (band W x) ⌊x⌋ y b i
  obtain ⟨hp,hb⟩ := (locate W x y b h a.1 a.2).mpr ⟨i,ha,rfl,rfl⟩
  let z : centers W := ⟨location W b h a.1,b,h,a.1,hp,rfl⟩
  refine ⟨(z,a.2),hb,?_⟩
  rintro ⟨⟨u,bu,hu',qu,hp',rfl⟩,p⟩ hm
  obtain ⟨j,ha',he,hf⟩ := (locate W x y bu hu' qu p).mp ⟨hp',hm⟩
  obtain ⟨rfl,rfl⟩ := hu bu j ha'
  subst hu'
  exact Prod.ext (Subtype.ext (congrArg (location W bu _) (congrArg (@Prod.fst ℤ Piece) hf)))
    (congrArg (@Prod.snd ℤ Piece) hf)

theorem pieces_apart (W : Width) : apart (shape W).box := by
  intro p q x y hp hq
  let z : centers W := ⟨location W false 0 0,false,0,0,by
    simp [permits],rfl⟩
  have h0 : z.val = 0 := by
    apply pt_ext <;> simp [z,location,offset]
  have h₁ : onRect (shape W).box x y (z,p) := by simpa [onRect,h0] using hp
  have h₂ : onRect (shape W).box x y (z,q) := by simpa [onRect,h0] using hq
  exact congrArg Prod.snd ((exact_plane W x y).unique h₁ h₂)

end
end ArrayProof
end TilingPlane
