import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Criteria
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Density
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Scale

/- Uses allezgavin’s S24.L_condition from Counting at the level of S24.MT. -/
open Finset S24
open scoped Classical
namespace OP

private lemma bridge_weight {L P Y : ℕ} {c δ u : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hY : 1 ≤ Y) (hy : (Y:ℝ) ≤ (P:ℝ)^(3*δ)) (hc : 0 < c) (hu : c/(P:ℝ)^δ ≤ u) :
    c/(64*(L:ℝ)^2)/(P:ℝ)^(4*δ) ≤ u/(64*(L:ℝ)^2*Y) := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hy' : (0:ℝ) < Y := by exact_mod_cast hY
  calc
    _ = (c/(P:ℝ)^δ)/(64*(L:ℝ)^2*(P:ℝ)^(3*δ)) := by
      rw [show 4*δ = δ + 3*δ by ring,Real.rpow_add hp]
      ring
    _ ≤ (c/(P:ℝ)^δ)/(64*(L:ℝ)^2*Y) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hy (by positivity))
    _ ≤ _ := div_le_div_of_nonneg_right hu (by positivity)

theorem bridge (hforce : ForceEst) : HasWitness := by
  intro δ hδ hd
  obtain ⟨T,c,P₀,hT,hc,hden⟩ := densities δ hδ
  let L := MT.level T
  have h3 : 3 ∈ MT.primesTo T := mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩
  have h577 : 577 ∈ MT.primesTo T := mem_filter.mpr ⟨mem_range.mpr (by omega),by norm_num⟩
  obtain ⟨hL,hl⟩ := L_condition (fun _ h => (mem_filter.mp h).2) h3 h577
  change 1 ≤ L at hL
  obtain ⟨P₁,hscale⟩ := scale_choice L c δ hL hc hδ hd
  refine ⟨L,c/(64*(L:ℝ)^2),max P₀ P₁,hL,hl,by positivity,?_⟩
  intro P hP hp
  obtain ⟨hp₀,hp₁⟩ := max_le_iff.mp hP
  obtain ⟨Y,hY,hy,hly,hy3,hdiv⟩ := hscale P hp₁ hp
  refine ⟨Y,hY,hy,?_⟩
  intro n hn
  obtain ⟨hm,hlo⟩ := mem_filter.mp hn
  obtain ⟨hi,hfree,hrep⟩ := mem_filter.mp hm
  have hs : slab P n := ⟨hlo,(mem_Icc.mp hi).2⟩
  obtain ⟨u,hu,hmain,hsmall⟩ := hden P n hp₀ hp hs
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hτ : ∀ m : ℕ, 0 < m → m ≤ top P →
      (m.divisors.card:ℝ) ≤ u * Y / (64 * (L:ℝ)^2) := by
    intro m hm' ht
    exact (hdiv m hm' ht).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu (by positivity)) (by positivity))
  obtain ⟨x,y,r,p,j,hx,hy',hr,hr',hpp,hp',hj,he⟩ :=
    hforce hT rfl hL hp hY hly hy3 hs hfree hrep hu0 hτ hmain hsmall
  exact ⟨x,y,r,p,j,hx,hy',hr,hr',hpp,hp',hj,
    (mul_le_mul_of_nonneg_left (bridge_weight hL hp hY hy hc hu) (by positivity)).trans he⟩

end OP
