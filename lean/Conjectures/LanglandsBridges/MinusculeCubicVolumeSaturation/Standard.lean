import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Raw
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Assembly
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Cubic
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.BaseChange
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.InvSwap

noncomputable section
open scoped Classical
namespace MCV

def RationalCase : Prop :=
  ∀ c : Cub ℚ, Canon c → ∃ A : ℕ, 0 < A ∧ RatGoal A c

private theorem standard_case (h : RationalCase)
    (L : Type) [Field L] [CharZero L] (C₀ : Cub L)
    (hs : Sym C₀) (hc : CubInv C₀) (hn : C₀ ≠ 0) :
    ∃ A : ℕ, 0 < A ∧ ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K], Goal A K wt := by
  obtain ⟨c, cs, ci, hb, _, _, hall⟩ := cub_rational hs hc hn
  have cn : c ≠ 0 := by
    intro e
    rw [e, Pi.zero_apply] at hb
    exact zero_ne_one hb
  obtain ⟨A, hA, hq⟩ := h c ⟨cs, ci, cn⟩
  refine ⟨A, hA, ?_⟩
  intro K _ _ _ C D hC hD _ hci hdi a b F hF k l hk hl hkl p q x y _ _
  have factor (U : Cub K) (hU : U ≠ 0) (hi : CubInv U) :
      ∃ u : K, u ≠ 0 ∧ U = u • qCub K c := by
    obtain ⟨u, hu⟩ := hall K U hi
    have eq : U = u • qCub K c := by
      funext z
      simpa [qCub] using hu z
    exact ⟨u, fun e => hU (by rw [eq, e, zero_smul]), eq⟩
  obtain ⟨u, hu, eu⟩ := factor C hC hci
  obtain ⟨v, hv, ev⟩ := factor D hD (inv_swap hdi)
  rw [eu, ev, spanDisjoint_smul _ _ _ _ _ _ hu hv]
  exact padded_baseChange K c p q (fun f hf => hq a b f hf k l hk hl hkl p q) F hF x y

theorem standard_of_rational (h : RationalCase) :
    ∃ A : ℕ, 0 < A ∧ ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K], Goal A K wt := by
  by_cases ex : ∃ (L : Type) (_f : Field L) (_z : CharZero L) (C : Cub L),
      Sym C ∧ CubInv C ∧ C ≠ 0
  · obtain ⟨L, _, _, C, hs, hc, hn⟩ := ex
    exact standard_case h L C hs hc hn
  · refine ⟨1, by decide, ?_⟩
    intro K _ _ _ C D hC _ hS hi
    exact (ex ⟨K, inferInstance, inferInstance, C, fun z π => (hS z π).1, hi, hC⟩).elim

end MCV
