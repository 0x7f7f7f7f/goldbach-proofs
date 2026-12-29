import Conjectures.TriangleLogSaving.Eu06.ProductsVertex

open Finset Real Filter EK04
open scoped Classical
noncomputable section

namespace EU6
namespace SupplyAux

def gain (Q : ℕ) : ℝ := (4*(Q:ℝ))⁻¹ * (10000:ℝ)⁻¹ * smallC * smallC

variable {Y Q P j k d : ℕ} {C : Color d → ℕ}

theorem many [NeZero P] (hq : 2 ≤ Q) (hs : 4*Q ≤ Y)
    (hp : 100*Y^2000 < P) (h : PrimeSupply Y) (hc : ∀ i, 0 < C i)
    (hC : ∀ i, 2*C i ≤ Y) (l : Levels j k) (i : Color d) :
    ⌊gain Q * (Y:ℝ)^2000 / log Y⌋₊ ≤ (supp Y Q P (allDivs Y (C i) j)).card := by
  have hy : 2 ≤ Y := by omega
  refine Nat.floor_le_of_le ?_
  calc
    gain Q * (Y:ℝ)^2000 / log Y =
        (Y:ℝ)^2000 / (4*Q) * (1 / (10000 * log Y) * smallC * smallC) := by
      simp only [gain, div_eq_mul_inv, mul_inv]
      ring
    _ ≤ (Y:ℝ)^2000 / (4*Q) * mass (allDivs Y (C i) j) :=
      mul_le_mul_of_nonneg_left (all_mass h hy (hc i) (hC i) l) (by positivity)
    _ ≤ _ := support_lower hq hs hp (fun _ hm => shape_of_mem hy (hc i) (hC i) l hm)

theorem make [NeZero P] (hq : 2 ≤ Q) (hs : 4*Q ≤ Y) (hp : 100*Y^2000 < P)
    (h : PrimeSupply Y) (hc : ∀ i, 0 < C i) (hC : ∀ i, 2*C i ≤ Y)
    (hsep : ∀ i j, i ≠ j → 4*C i < C j ∨ 4*C j < C i) (l : Levels j k) :
    Nonempty (Product Y Q P d ⌊gain Q * (Y:ℝ)^2000 / log Y⌋₊ C k) := by
  have hy : 2 ≤ Y := by omega
  let T := ⌊gain Q * (Y:ℝ)^2000 / log Y⌋₊
  have hh (i : Color d) := trim hy (fun _ hm => shape_of_mem hy (hc i) (hC i) l hm)
    T (many hq hs hp h hc hC l i)
  exact assemble hy hq hc hC hsep l (fun i => (hh i).choose)
    (fun i => (hh i).choose_spec.1) (fun i => (hh i).choose_spec.2)

end SupplyAux
open SupplyAux

theorem supply : Supply := by
  intro d Q C hq hc hsep
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast (show 0 < Q by omega)
  have hgain : 0 < gain Q := by unfold gain; have := smallC_pos; positivity
  refine ⟨gain Q,hgain,?_⟩
  filter_upwards [primeSupply_eventually, eventually_ge_atTop (4*Q),
    eventually_ge_atTop (univ.sup (fun i => 2*C i))] with Y h hs ht
  have hC (i : Color d) : 2*C i ≤ Y :=
    (le_sup (f := fun i => 2*C i) (mem_univ i)).trans ht
  intro P hprime hp _
  let _ : NeZero P := ⟨hprime.ne_zero⟩
  exact ⟨make hq hs hp h hc hC hsep (j := 411) ⟨by decide,by decide,by decide,by decide,by decide⟩,
    make hq hs hp h hc hC hsep (j := 491) ⟨by decide,by decide,by decide,by decide,by decide⟩⟩

end EU6
