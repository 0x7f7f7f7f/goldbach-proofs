import Conjectures.ListEdgeColouring.TwoLayerCyclePrismPfaffianFamily.Turn

noncomputable section
open Finset StarterTwoLayer StarterResearch
open scoped Classical
namespace Prism
variable {p : ℕ} [Fact p.Prime]
/- Diagonal transport and Burnside reduction adapted from dts0's
   StarterHEDiagonalSign and DiagonalCyclicAction using chan1h's crossing bridge.
   The graph is the two-layer prism of Sebastian Sonntag. -/

private theorem prism_act (p : ℕ) [Fact p.Prime] :
    univ.map (ord p) = LecCross.Act (en p) (graph p) := by
  rw [map_univ_equiv]
  symm
  apply eq_univ_of_forall
  rintro ⟨b,x⟩
  exact LecCross.vertex.mpr ⟨rim b x, mem_filter.mpr ⟨mem_univ _, .inl ⟨b,x,rfl⟩⟩,
    Sym2.mem_mk_left _ _⟩

private theorem turn_graph (a : ZMod p) :
    (graph p).map (edgeTranslate (diagonal a)).toEmbedding = graph p := by
  apply eq_of_subset_of_card_le _ (by rw [card_map])
  intro e he
  obtain ⟨f,hf,rfl⟩ := mem_map.mp he
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases (mem_filter.mp hf).2 with ⟨b,x,rfl⟩ | ⟨x,d,hd,rfl⟩
  · exact .inl ⟨b,x+a,turn_rim b a x⟩
  · exact .inr ⟨x+a,d,hd,edgeTranslate_diagonal_cross a x d⟩

private theorem transport (ho : Odd p) (a : ZMod p) {F : Finset (Finset (Edge p))}
    (hF : F ∈ fac p) :
    familyImage (diagonal a) F ∈ fac p ∧ HE2weight p F =
      LecCross.σ (en p) (ord p) (diagFin p (-a)) (graph p) *
        HE2weight p (familyImage (diagonal a) F) := by
  let π := diagFin p (-a)
  let o' := π⁻¹.toEmbedding.trans (ord p)
  let b := edgeTranslate (diagonal a)
  have hg : LecCross.Loop (en p) := fun e => e.2
  have hact := prism_act p
  have hact' : univ.map o' = LecCross.Act (en p) (graph p) := LecCross.prem_map hact π
  have hop (i : V2 p) : o' i = StarterTwoLayer.translate (diagonal a) (ord p i) := by
    change finToLayers p ((diagFin p (-a))⁻¹ i) =
      StarterTwoLayer.translate (diagonal a) (finToLayers p i)
    rw [diagFin_inv, diagFin_layers, diagonal_translate]
  have hm : LecCross.Move (en p) (graph p) (ord p) o' b.toEmbedding := by
    refine ⟨turn_graph a, ?_⟩
    intro e _ i j
    change e.val = s(ord p i,ord p j) ↔
      e.val.map (StarterTwoLayer.translate (diagonal a)) = s(o' i,o' j)
    rw [hop, hop, ← Sym2.map_mk]
    exact ((Sym2.map.injective (StarterTwoLayer.translate (diagonal a)).injective).eq_iff).symm
  let T := familyImage (diagonal a) F
  have ht : T ∈ LecCross.Facts (en p) (graph p) (p+1) := by
    rw [← hm.facts hg hact hact' (p+1)]
    exact mem_map.mpr ⟨F,hF,rfl⟩
  refine ⟨ht, ?_⟩
  have hs := LecCross.fs_move hg hact π ht
  rw [show (Equiv.Perm.sign π : ℤ) = 1 from diagFin_sign p ho (-a), one_pow, one_mul] at hs
  change F ∈ LecCross.Facts (en p) (graph p) (p+1) at hF
  exact (hm.fs hF).symm.trans hs

-- Every shift is a double, and the same graph multiplier occurs in both steps.
private theorem weight_fixed (ho : Odd p) (a : ZMod p) {F : Finset (Finset (Edge p))}
    (hF : F ∈ fac p) : HE2weight p (familyImage (diagonal a) F) = HE2weight p F := by
  have hn : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro hd
    have hp := (Fact.out : p.Prime).two_le
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    obtain ⟨n, hn⟩ := ho
    omega
  let t := a / 2
  have hsum : diagonal a = diagonal t + diagonal t := by
    have he : t + t = a := by rw [← mul_two, div_mul_cancel₀ a hn]
    exact Prod.ext he.symm he.symm
  obtain ⟨ht,hw⟩ := transport ho t hF
  have hw' := (transport ho t ht).2
  rw [hsum, familyImage_add, hw, hw', ← mul_assoc, LecCross.square_σ, one_mul]

theorem burn (ho : Odd p) :
    ((LecCross.PF (en p) (ord p) (graph p) (p+1) : ℤ) : ZMod p) =
    ∑ F ∈ stationary p, (HE2weight p F : ZMod p) := by
  rw [LecCross.PF, Int.cast_sum]
  change (∑ F ∈ fac p, (HE2weight p F : ZMod p)) = _
  rw [diagonal_cyclic_burnside (fac p) (fun a F hF => (transport ho a hF).1)
    (fun F => (HE2weight p F : ZMod p)) (fun a F hF => congrArg Int.cast (weight_fixed ho a hF)),
    stationary, sum_filter]
  refine sum_congr rfl fun F _ => ?_
  have he : familyImage (1,1) F = F ↔ ∀ a, familyImage (diagonal a) F = F :=
    ⟨family_diag_generate F 1 one_ne_zero, fun h => h 1⟩
  simp only [he]

end Prism
