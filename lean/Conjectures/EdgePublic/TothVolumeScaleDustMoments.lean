import Mathlib
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.BootstrapDescent

theorem Conjectures.EdgePublic.TothVolumeScaleDustMoments : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → 
∃ C b : ℝ, 0 < C ∧ 1 < b ∧ ∀ β : ℝ, b ≤ β →

let X := fun l : ℕ => Fin d → ZMod (l+3)
let E := fun l : ℕ => X l × Fin d
let V := fun l : ℕ => (l+3)^d
let step := fun (l : ℕ) (e : E l) =>
 Equiv.swap e.1 (fun i => e.1 i + if i = e.2 then 1 else 0)
let net := fun (l n : ℕ) (e : Fin n → E l) =>
 ((List.finRange n).map (fun i => step l (e i))).prod
let avg := fun (l : ℕ) (t : ℝ) (f : Equiv.Perm (X l) → ℝ) =>
 Real.exp (-(d:ℝ)*V l*t) * ∑' n : ℕ,
  t^n / (n.factorial:ℝ) * ∑ e : Fin n → E l, f (net l n e)
let len := fun (l : ℕ) (σ : Equiv.Perm (X l)) (x : X l) =>
 ((List.range (V l + 1)).filter (fun j => decide
  (0 < j ∧ Nat.iterate (σ : X l → X l) j x = x))).headD 0
let above := fun (l : ℕ) (σ : Equiv.Perm (X l)) (j : ℕ) =>
 ∑ x : X l, if j ≤ len l σ x then (1:ℝ) / len l σ x else 0
let ranks := fun (l : ℕ) (σ : Equiv.Perm (X l)) (i : ℕ) =>
 ((((Finset.range (V l+1)).filter (fun j => (i:ℝ) < above l σ j)).sup id : ℕ) : ℝ) / V l

∀ (m : ℕ) (k : ℝ), 1 ≤ m → C*m*β^((d:ℝ)/2) ≤ k →
 ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ l : ℕ, N ≤ l →
 avg l β (fun σ => ((∑ x : X l, if 2*k*len l σ x ≤ V l then (1:ℝ) else 0)/V l)^m) ≤
 (C*β^(-(d:ℝ)/2))^m+ε)) := by
  intro d hd
  obtain ⟨C, b, hC, hb, hmain⟩ := TothDust.toth_volume_scale_dust_moments_main d hd
  refine ⟨C, b, hC, hb, fun β hβ => ?_⟩
  dsimp only
  intro m k hm hk ε hε
  obtain ⟨N, hN⟩ := hmain β hβ m k hm hk ε hε
  refine ⟨N, fun l hl => ?_⟩
  refine le_trans (le_of_eq ?_) (hN l hl)
  unfold TothDust.avg TothDust.V
  congr 1
