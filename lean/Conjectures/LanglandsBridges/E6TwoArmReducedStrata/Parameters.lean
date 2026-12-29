import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.ChartDefs
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Indices
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Congruence

noncomputable section
open scoped Classical
open Polynomial
namespace ETS

variable {k : Type} [Field k] {a b s : ℕ} {f : Coord k} {u y : Pol k}

private theorem recover_pack {n : ℕ} {g : ℕ → k} (h : ∀ j, g j ≠ 0 → j < n) (j : ℕ) :
    (pack n g).coeff j = g j := by
  rw [coeff_pack]
  split
  · rfl
  · rename_i hj
    exact (not_ne_iff.mp fun he => hj (h j he)).symm

theorem par_iff (a b s : ℕ) (p : Par k) : p ∈ target a b s ↔ parOk a b s p := by
  constructor
  · rintro ⟨h₀, h₁, hs, h₂⟩
    have hu (i : ℕ) : (inU a p).coeff i = p (0, i) :=
      recover_pack (g := fun j => p (0,j)) (fun j h => (h₀ j h).2) i
    have hp (i : ℕ) : (inP b p).coeff i = p (1, i) :=
      recover_pack (g := fun j => p (1,j)) (fun j h => (h₁ j h).2) i
    refine ⟨hu, hp, recover_pack (g := fun j => p (2,j)) h₂, X_pow_dvd_iff.mpr ?_,
      X_pow_dvd_iff.mpr ?_, ?_⟩
    · intro j hj
      rw [hu]
      exact not_ne_iff.mp (fun h => (not_le.mpr hj) (h₀ j h).1)
    · intro j hj
      rw [hp]
      exact not_ne_iff.mp (fun h => (not_le.mpr hj) (h₁ j h).1)
    · rw [hp]
      exact hs
  · rintro ⟨hu, hp, hh, hd, he, hs⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [← hu] at hi
      exact ⟨le_of_not_gt fun h => hi (X_pow_dvd_iff.mp hd i h),
        lt_of_not_ge fun h => hi (small_pack _ _ i h)⟩
    · intro i hi
      rw [← hp] at hi
      exact ⟨le_of_not_gt fun h => hi (X_pow_dvd_iff.mp he i h),
        lt_of_not_ge fun h => hi (small_pack _ _ i h)⟩
    · rw [← hp]
      exact hs
    · intro i hi
      rw [← hh] at hi
      exact lt_of_not_ge fun h => hi (small_pack _ _ i h)

theorem inX_small (a : ℕ) (p : Par k) : Small a (inX a p) := small_pack _ _

theorem inY_small (a : ℕ) (p : Par k) : Small a (inY a p) := small_pack _ _

theorem inZ_small (a b : ℕ) (p : Par k) : Small b (inZ a b p) := small_pack _ _

theorem inR_small (a b : ℕ) (p : Par k) : Small b (inR a b p) := small_pack _ _

theorem inU_eq (a : ℕ) (p : Par k) : mix (inY a p) (inX a p) = inU a p := by
  rw [inY, inX, mix_split]
  exact (small_pack _ _).trunc_eq

theorem inV_eq (a b : ℕ) (p : Par k) : mix (inZ a b p) (inR a b p) = inV a b p := by
  rw [inZ, inR, mix_split]
  exact (small_trunc _ _).trunc_eq

theorem inP_eq [CharP k 2] (a b : ℕ) (p : Par k) :
    Cong (2*b) (mix (inY a p) (inX a p) + mix (inZ a b p) (inR a b p)) (inP b p) := by
  rw [inU_eq, inV_eq, inV, congr_iff]
  intro j hj
  rw [coeff_add, coeff_trunc, ite_eq_left hj, coeff_add, ← add_assoc,
    CharTwo.add_self_eq_zero, zero_add]

theorem lead_congr {m : ℕ} (hs : s ≤ m) (h : Cong m u y) : lead m s u ↔ lead m s y := by
  rw [lead, lead, (h.mono hs).dvd_iff]
  exact and_congr_right fun _ => forall_congr' fun hj => by rw [h.coeff hj]

-- Include m as a possible answer in order to cover the zero truncation.
theorem lead_exists (m : ℕ) (u : Pol k) : ∃! s, s ≤ m ∧ lead m s u := by
  have ex : ∃ i, i = m ∨ u.coeff i ≠ 0 := ⟨m, Or.inl rfl⟩
  let s := Nat.find ex
  have hsm : s ≤ m := Nat.find_min' ex (Or.inl rfl)
  have hs (h : s < m) : u.coeff s ≠ 0 := (Nat.find_spec ex).resolve_left h.ne
  have hd (j : ℕ) (hj : j < s) : u.coeff j = 0 :=
    not_ne_iff.mp fun h => Nat.find_min ex hj (Or.inr h)
  refine ⟨s, ⟨hsm, X_pow_dvd_iff.mpr hd, hs⟩, ?_⟩
  rintro t ⟨ht, ht₀, ht₁⟩
  apply le_antisymm
  · exact le_of_not_gt fun h => hs (h.trans_le ht) (X_pow_dvd_iff.mp ht₀ s h)
  · exact le_of_not_gt fun h => ht₁ (h.trans_le hsm) (hd t h)

theorem coeff_inU (hf : supp (short a b) f) (j : ℕ) :
    (mix (coX (short a b) f 4) (coX (short a b) f 0)).coeff j = U f j := by
  rw [coeff_mix, coX, coX, hf.coeff, hf.coeff, U, read]
  split <;> rfl

theorem coeff_inV (hf : supp (short a b) f) (j : ℕ) :
    (mix (coZ (short a b) f 4) (coZ (short a b) f 0)).coeff j = V f j := by
  rw [coeff_mix, coZ, coZ, hf.coeff, hf.coeff, V, read]
  split <;> rfl

theorem packP (hf : supp (short a b) f) (j : ℕ) :
    (trunc (2*b) (mix (coX (short a b) f 4) (coX (short a b) f 0) +
      mix (coZ (short a b) f 4) (coZ (short a b) f 0))).coeff j = P b f j := by
  rw [coeff_trunc, coeff_add, coeff_inU hf, coeff_inV hf, P]

theorem stratum_iff (hs : s ≤ 2*b) (f : Coord k) :
    f ∈ stratum a b s ↔ f ∈ locus (short a b) ∧
      lead (2*b) s (mix (coX (short a b) f 4) (coX (short a b) f 0) +
        mix (coZ (short a b) f 4) (coZ (short a b) f 0)) := by
  unfold stratum
  rw [Set.mem_ofPred_eq]
  refine and_congr_right fun hf => ?_
  rw [lead, X_pow_dvd_iff]
  have h (j : ℕ) (hj : j < 2*b) :
      P b f j = (mix (coX (short a b) f 4) (coX (short a b) f 0) +
        mix (coZ (short a b) f 4) (coZ (short a b) f 0)).coeff j := by
    rw [← packP hf.1 j, coeff_trunc, ite_eq_left hj]
  exact and_congr (forall_congr' fun j => forall_congr' fun hj => by rw [h j (hj.trans_le hs)])
    (forall_congr' fun hj => by rw [h s hj])

end ETS
