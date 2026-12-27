import Mathlib
import Conjectures.TriangleLogSaving.Dy03Dense.Dy03Part01
import Conjectures.TriangleLogSaving.Dy03Dense.Dy03Part02
import Conjectures.TriangleLogSaving.Dy03Dense.Dy03Part03
import Conjectures.TriangleLogSaving.Dy03Dense.Dy03Part04
import Conjectures.TriangleLogSaving.Dy03Dense.Dy03Part05
import Conjectures.TriangleLogSaving.Dy03Dense.Dy03Part06
import Conjectures.TriangleLogSaving.Dy03Dense.Dy03Part07
import Conjectures.TriangleLogSaving.Dy03Dense.Dy03Part08

open GoldbachResearch.Dy03Dense Filter
open scoped GoldbachResearch.Dy03Dense.FrozenSieve

theorem Conjectures.TriangleLogSaving.Dy03Dense : (by
  classical
  exact
    ∀ j : ℕ, ∃ θ : ℝ, 0 < θ ∧ θ < 1/2 ∧
    ∃ K : ℕ, 12 ≤ K ∧ ∀ k : ℕ, K ≤ k →
    let X : ℕ := 2^k
    let L := Real.log (X : ℝ)
    let D : ℕ := ⌊(X : ℝ)^θ⌋₊
    let H : ℕ := ⌊Real.exp (Real.sqrt L * Real.log L / 400)⌋₊
    let P : ℕ := H ^ ⌊Real.log (Real.log (H : ℝ)) / 8⌋₊
    let τ := fun d : ℕ => (d.divisors.card : ℝ)
    let E := (Finset.Icc 1 D).filter fun d => Real.sqrt (H : ℝ) < τ d
    let R := fun (S : Finset ℕ) (d a : ℕ) => S.filter fun m => m % d = a
    letI _dec : (p : Prop) → Decidable p := Classical.propDecidable
    let I := Finset.Icc (3*X/8) (5*X/8)
    let y : ℕ := ⌊Real.exp (Real.sqrt L)⌋₊
    let J := I.filter fun m => y < m.minFac ∧ y < (X-m).minFac
    let U := J.filter fun m => Nat.Prime (X-m)
    let W := fun N : ℕ =>
      let V := J.filter fun m => ∀ d ∈ Finset.Icc 1 N, ∃ n ∈ U, n % d = m % d
      V.filter fun m => ¬ Nat.Prime m
    P < D ∧ E.card * P ≤ D ∧
    (∀ b : ℕ, 0 < b → b ≤ D^j → ∃ w : ℕ → ℝ,
      (∀ m ∈ W D, 0 ≤ w m ∧ w m ≤ 1) ∧
      ∀ d ∈ Finset.Icc 1 D, τ (d / Nat.gcd d b) ≤ Real.sqrt (H : ℝ) → ∀ a : ℕ,
        (∑ m ∈ R (W D) d a, w m) = 2 * ((R U d a).card : ℝ)) ∧
    (∀ N : ℕ, N ≤ P → ∀ u : ℕ → ℕ → ℝ,
      let f := fun m : ℕ => ∑ d ∈ Finset.Icc 1 N, u d (m % d)
      2*(∑ m ∈ U, f m) ≤ ∑ m ∈ W N, max (f m) 0)) := by
  intro j
  obtain ⟨θ,hp,hs,K,hK,hm⟩ := fixed_power_joint_match j
  obtain ⟨B,_,hv⟩ := long_slack
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have aux : ∀ᶠ X : ℕ in atTop, longLevel X < level X θ ∧
      (skipped X (level X θ)).card * longLevel X ≤ level X θ := by
    filter_upwards [long_below_power hp,rank_top.eventually_ge_atTop 1,
      height_top.eventually_ge_atTop 1,rank_budget,eventually_ge_atTop 1] with X hd hr hn hb hX
    have hx : (1:ℝ) ≤ X := Nat.one_le_cast.mpr hX
    have hh : (level X θ:ℝ) ≤ (X:ℝ)^θ := Nat.floor_le (by positivity)
    have hl : level X θ ≤ X := Nat.cast_le (α := ℝ) |>.mp (hh.trans
      ((Real.rpow_le_rpow_of_exponent_le hx (by linarith : θ ≤ 1)).trans_eq (Real.rpow_one _)))
    exact ⟨hd,rank_skips hr hn (hb _ ((Nat.zero_le _).trans_lt hd) hl)⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp (ht.eventually aux)
  refine ⟨θ,hp,hs,max K (max B M),hK.trans (le_max_left _ _),?_⟩
  intro k hk
  obtain ⟨ha,hb,hc⟩ := (show K ≤ k ∧ B ≤ k ∧ M ≤ k by omega)
  exact ⟨(hM k hc).1,(hM k hc).2,hm k ha,hv k hb⟩
