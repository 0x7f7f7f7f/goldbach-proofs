import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Geo

noncomputable section
open scoped Classical
namespace MCV
namespace Geo

variable {K : Type} [Field K] {G : Subgroup (AutV K)}

namespace Diagonal

private def obeys (d : I → K) : Prop := ∀ i j k, tri i j k → d i * d j * d k = 1

private theorem third {d : I → K} (h : obeys d) {i j k : I}
    (hi : d i = 1) (hj : d j = 1) (ht : tri i j k) : d k = 1 := by
  simpa only [hi, hj, one_mul] using h i j k ht

private theorem close {d : I → K} (h : obeys d)
    (hp : ∀ i ∈ ([3, 7, 8, 2, 1, 0] : List I), d i = 1) (i : I) : d i = 1 := by
  have h0 := hp 0 (by decide)
  have h1 := hp 1 (by decide)
  have h2 := hp 2 (by decide)
  have h8 := hp 8 (by decide)
  have h7 := hp 7 (by decide)
  have h3 := hp 3 (by decide)
  have h26 : d 26 = 1 := third h h2 h8 (by decide)
  have h6 : d 6 = 1 := third h h3 h26 (by decide)
  have h24 : d 24 = 1 := third h h6 h7 (by decide)
  have h23 : d 23 = 1 := third h h7 h8 (by decide)
  have h14 : d 14 = 1 := third h h0 h26 (by decide)
  have h18 : d 18 = 1 := third h h0 h24 (by decide)
  have h20 : d 20 = 1 := third h h0 h23 (by decide)
  have h11 : d 11 = 1 := third h h1 h26 (by decide)
  have h15 : d 15 = 1 := third h h1 h24 (by decide)
  have h17 : d 17 = 1 := third h h1 h23 (by decide)
  have h12 : d 12 = 1 := third h h2 h24 (by decide)
  have h21 : d 21 = 1 := third h h2 h17 (by decide)
  have h19 : d 19 = 1 := third h h2 h20 (by decide)
  have h4 : d 4 = 1 := third h h15 h20 (by decide)
  have h13 : d 13 = 1 := third h h6 h20 (by decide)
  have h16 : d 16 = 1 := third h h6 h17 (by decide)
  have h9 : d 9 = 1 := third h h11 h20 (by decide)
  have h10 : d 10 = 1 := third h h11 h18 (by decide)
  have h25 : d 25 = 1 := third h h0 h16 (by decide)
  have h22 : d 22 = 1 := third h h0 h21 (by decide)
  have h5 : d 5 = 1 := third h h4 h26 (by decide)
  fin_cases i <;> assumption

private theorem change_scale {d : I → K} (h : obeys d) {z : K} (hz : z ≠ 0)
    (s : J) : obeys (fun r => d r * z ^ wt r s) := by
  intro i j k ht
  change d i * z ^ wt i s * (d j * z ^ wt j s) * (d k * z ^ wt k s) = 1
  rw [mul_mul_mul_comm (d i), mul_mul_mul_comm (d i * d j),
    h i j k ht, one_mul, ← zpow_add₀ hz, ← zpow_add₀ hz, ht s, zpow_zero]

private def ready (G : Subgroup (AutV K)) (l : List I) : Prop :=
  ∀ (g : AutV K) (d : I → K), (∀ i, g (e K i) = d i • e K i) →
    obeys d → (∀ i ∈ l, d i = 1) → g ∈ G

private theorem advance (ht : Torus G) (r : I) (j : J) {l : List I}
    (hp : wt r j = 1) (hprev : ∀ i ∈ l, wt i j = 0)
    (hnext : ready G (r :: l)) : ready G l := by
  intro g d hd h hl
  have hn : d r ≠ 0 := by
    intro hz
    have hzero : g (e K r) = g 0 := by rw [hd, hz, zero_smul, map_zero]
    have he := congrFun (g.injective hzero) r
    simp [e] at he
  have hi := inv_ne_zero hn
  obtain ⟨a, ha, he⟩ := ht j _ hi
  apply (G.mul_mem_cancel_left ha).mp
  refine hnext (a * g) (fun i => d i * (d r)⁻¹ ^ wt i j) ?_ (change_scale h hi j) ?_
  · intro i
    rw [mul_apply_eq_comp, hd, map_smul, he, smul_smul]
  · intro i hit
    rcases List.mem_cons.mp hit with rfl | hin
    · rw [hp, zpow_one, mul_inv_cancel₀ hn]
    · rw [hl i hin, hprev i hin, zpow_zero, one_mul]

private theorem finish (G : Subgroup (AutV K)) :
    ready G [3, 7, 8, 2, 1, 0] := by
  intro g d hd h hl
  have hg : g.toLinearMap = LinearMap.id := by
    apply (Pi.basisFun K I).ext
    intro i
    rw [Pi.basisFun_apply]
    change g (e K i) = e K i
    rw [hd, close h hl i, one_smul]
  have ho : g = 1 := LinearEquiv.ext fun x => LinearMap.congr_fun hg x
  exact ho.symm ▸ G.one_mem

end Diagonal

theorem good_diagonal (ht : Torus G) (g : AutV K) (d : I → K)
    (hd : ∀ i, g (e K i) = d i • e K i)
    (h : ∀ i j k, tri i j k → d i * d j * d k = 1) : g ∈ G := by
  have hc : Diagonal.ready G [] := by
    refine Diagonal.advance ht 0 5 (by decide) (by decide) ?_
    refine Diagonal.advance ht 1 4 (by decide) (by decide) ?_
    refine Diagonal.advance ht 2 0 (by decide) (by decide) ?_
    refine Diagonal.advance ht 8 3 (by decide) (by decide) ?_
    refine Diagonal.advance ht 7 1 (by decide) (by decide) ?_
    refine Diagonal.advance ht 3 2 (by decide) (by decide) ?_
    exact Diagonal.finish G
  exact hc g d hd h (by simp)

end Geo
end MCV
