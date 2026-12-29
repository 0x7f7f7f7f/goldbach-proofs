import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.PivotRows
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.D5
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Spin
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Diagonal

noncomputable section
open scoped Classical
namespace MCV
namespace Geo

variable {K : Type} [Field K] {c : Cub K} {g : AutV K} {G : Subgroup (AutV K)}

private theorem pair_relation (j k : Y) : tri 0 (y j) (y k) ↔ k = bar j := by
  rw [tri_zero]
  constructor
  · rintro ⟨b, h, h'⟩
    rw [y_injective h]
    exact y_injective h'
  · rintro rfl
    exact ⟨j, rfl, rfl⟩

private def block (g : AutV K) (i j : Y) : K := g (e K (y j)) (y i)

private theorem block_form (hc : Cubic c) (hg : Stab c g) {a : K} (ha : a ≠ 0)
    (h₀ : g (e K 0) = a • e K 0) (j k : Y) :
    (∑ i : Y, c ![0,y i,y (bar i)] * block g i j * block g (bar i) k) ≠ 0 ↔ k = bar j := by
  have he := hg (e K 0) (e K (y j)) (e K (y k))
  rw [h₀, form_smul₁, form_hyperbolic hc, form_basis] at he
  rw [← pair_relation, ← hc.1, ← he, mul_ne_zero_iff, and_iff_right ha]
  rfl

/-- Reduction of the stabilizer of the first line. The induced
ten-dimensional form is hyperbolic. Its final possible exchange is
ruled out by the action on the sixteen middle coordinates. -/
private theorem line_stabilizer [CharZero K] (hc : Cubic c) (hG : ∀ w ∈ G, Stab c w)
    (ha : Available G) (ht : Torus G) (hg : Stab c g) {a : K} (hn : a ≠ 0)
    (h₀ : g (e K 0) = a • e K 0) : g ∈ G := by
  let P (T : Y → Y → K) := ∃ u ∈ G, (u * g) (e K 0) = a • e K 0 ∧ T = block (u * g)
  have hstart : ∃ T, P T := ⟨block g, 1, G.one_mem, by rwa [one_mul], by rw [one_mul]⟩
  have hq : ∀ T, P T → ∀ j k, (∑ i : Y, c ![0,y i,y (bar i)] * T i j * T (bar i) k) ≠ 0 ↔
      k = bar j := by
    rintro _ ⟨u, hu, hv, rfl⟩
    exact block_form hc (stab_comp (hG u hu) hg) hn hv
  have hm : ∀ T, P T → ∀ i j, i ≠ j → i ≠ bar j → ∀ t : K, ∃ T', P T' ∧
      (∀ r, T' i r = T i r + t * T j r) ∧
      ∀ r, r ≠ i → ∀ b, (r = bar j → T (bar i) b = 0) → T' r b = T r b := by
    rintro _ ⟨u, hu, hv, rfl⟩ i j hne hb t
    obtain ⟨w, hw, hw₀, hw₁, hw₂⟩ := y_available ha i j hne hb t
    refine ⟨block (w * (u * g)), ⟨w * u, G.mul_mem hw hu, ?_, by rw [mul_assoc]⟩, ?_, ?_⟩
    · rw [mul_assoc, mul_apply_eq_comp, hv, map_smul, hw₀]
    · exact fun r => hw₁ ((u * g) (e K (y r)))
    · exact fun r hr b => hw₂ r hr ((u * g) (e K (y b)))
  obtain ⟨_, ⟨u, hu, huv, rfl⟩, hdiag⟩ :=
    d5_reduce P (fun i => c ![0,y i,y (bar i)]) hc.y_ne hc.y_bar hstart hq hm
  have hug := stab_comp (hG u hu) hg
  obtain ⟨hy, hx⟩ := spin hc hug (tangent hc hug hn huv) hdiag
  obtain ⟨w, hw, he⟩ := clear_rows hc hug hG ha hn huv hy hx
  choose d hd using he
  apply (G.mul_mem_cancel_left hu).mp
  apply (G.mul_mem_cancel_left hw).mp
  refine good_diagonal ht _ d hd ?_
  intro i j k htri
  have heq := stab_comp (hG w hw) hug (e K i) (e K j) (e K k)
  rw [hd, hd, hd, form_smul₁, form_smul₂, form_smul₃, form_basis] at heq
  apply mul_right_cancel₀ ((hc.1 _ _ _).mpr htri)
  rw [one_mul, mul_assoc, mul_assoc, heq]

end Geo

open Geo

/-- Every linear automorphism preserving the cubic belongs to any
subgroup of its stabilizer containing the specified root operations
and the six one-parameter tori. -/
theorem stabilizer {K : Type} [Field K] [CharZero K] {c : Cub K} {G : Subgroup (AutV K)}
    (hc : Cubic c) (hg : ∀ g ∈ G, Stab c g) (ha : Available G) (ht : Torus G)
    {g : AutV K} (h : Stab c g) : g ∈ G := by
  have hn : g (e K 0) ≠ 0 := by
    intro he
    exact basis_nonzero K 0 (g.injective (he.trans (map_zero g).symm))
  obtain ⟨u, hu, h₀, hx⟩ := reduce_X ha _ hn
  have hug := stab_comp (hg u hu) h
  exact (G.mul_mem_cancel_left hu).mp
    (line_stabilizer hc hg ha ht hug h₀ (fix_pivot hc hug h₀ hx))

end MCV
