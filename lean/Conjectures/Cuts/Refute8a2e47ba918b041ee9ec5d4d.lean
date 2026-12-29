import Mathlib
import Conjectures.Cuts.Refute8a2e47ba918b041ee9ec5d4d.Size
import Conjectures.Cuts.Refute8a2e47ba918b041ee9ec5d4d.Count

-- SPDX-License-Identifier: Apache-2.0
/- Count the first N specializations up to a fixed polynomial height.
   A single reduced pair accounts for at most a fixed number of parameters. -/

open EllipticCurveRank Family22 Filter

namespace CurveCensus

lemma height_step (i N m : ℕ) (hi : i < N) (hn : 27 ≤ N)
    (ha : 7 + Nat.factorial 151 ≤ N)
    (hA : ∀ t : ℤ, t.natAbs ≤ N^2 → (aa t).natAbs ≤ N^m)
    (hB : ∀ t : ℤ, t.natAbs ≤ N^2 → (bb t).natAbs ≤ N^m) :
    coords (family i).choose ∈ pool (N^(m*3+1)) := by
  obtain ⟨hr,_,_,u,hu,h₁,h₂⟩ := (family i).choose_spec
  have h : (param i).natAbs ≤ N^2 := linear_bound _ _ i ha hi
  let e := (family i).choose
  exact ⟨⟨⟨e.reduced, e.Δ_ne_zero⟩,
    scale_height _ _ _ _ hn (reduced_bound hu h₁ (hA _ h)) (reduced_bound hu h₂ (hB _ h))⟩,
    hr.le⟩

lemma weaken {x N a b : ℕ} (hx : x ≤ N^a) (hp : 0 < N) (hab : a ≤ b) : x ≤ N^b :=
  hx.trans (Nat.pow_le_pow_right hp hab)

lemma power_lower : ∃ K d : ℕ, 0 < d ∧ ∀ N : ℕ, K ≤ N →
    N ≤ cap * (pool (N^d)).ncard := by
  obtain ⟨A,hA⟩ := horner_bound ca 449
  obtain ⟨B,hB⟩ := horner_bound cb 673
  let m := max (3*449) (3*673)
  refine ⟨max (max 27 (7 + Nat.factorial 151)) (max A B),m*3+1,Nat.succ_pos _,?_⟩
  intro N hN
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hN
  obtain ⟨hn,ha⟩ := max_le_iff.mp h₁
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  have hp : 0 < N := lt_of_lt_of_le (by decide : 0 < 27) hn
  apply count N _ (fun i => (family i).choose) _ (fun i _ => (family i).choose_spec.2.2.1)
  intro i hi
  exact height_step i N m hi hn ha
    (fun t ht => weaken (hA N h₃ t ht) hp (le_max_left _ _))
    (fun t ht => weaken (hB N h₄ t ht) hp (le_max_right _ _))

lemma no_small_exponent (f : ℕ → ℝ) (hf : Tendsto f atTop (nhds 0))
    (h : ∀ H : ℕ, 1 < H → ((pool H).ncard : ℝ) ≤ (H:ℝ) ^ f H) : False := by
  obtain ⟨K,d,hd,hcount⟩ := power_lower
  let j := 2*d
  have hj : 0 < j := Nat.mul_pos (by decide) hd
  obtain ⟨L,hl⟩ := eventually_atTop.mp (hf.eventually_lt_const (show (0:ℝ) < 1 / j by positivity))
  let k := K + L + cap + 2
  have hk : 1 < k := by unfold k; omega
  have hkK : K ≤ k^2 := le_trans (by unfold k; omega : K ≤ k) (Nat.le_pow (by decide))
  have hlk : L ≤ k^j := le_trans (by unfold k; omega : L ≤ k) (Nat.le_pow hj)
  have hck : cap ≤ k := by unfold k; omega
  have hjk : 1 < k^j := hk.trans_le (Nat.le_pow hj)
  have ht : ((pool (k^j)).ncard : ℝ) < k := by
    calc
      _ ≤ (↑(k^j) : ℝ) ^ f (k^j) := h _ hjk
      _ < (↑(k^j) : ℝ) ^ (1 / (j:ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hjk) (hl _ hlk)
      _ = k := by
        rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity), mul_one_div_cancel
          (by positivity : (j:ℝ) ≠ 0), Real.rpow_one]
  have ht' : (pool (k^j)).ncard < k := by exact_mod_cast ht
  have hc := hcount _ hkK
  rw [← pow_mul] at hc
  exact (not_lt_of_ge hc) (calc
    cap * (pool (k^j)).ncard ≤ k * (pool (k^j)).ncard := Nat.mul_le_mul_right _ hck
    _ < k * k := Nat.mul_lt_mul_of_pos_left ht' (by omega)
    _ = k^2 := (sq k).symm)

end CurveCensus

theorem Conjectures.Cuts.Refute8a2e47ba918b041ee9ec5d4d : ¬ (by
  classical
  exact
    let good := fun E : ℤ × ℤ => (∀ p : ℕ, p.Prime → ¬ ((p ^ 4 : ℤ) ∣ E.1 ∧ (p ^ 6 : ℤ) ∣ E.2)) ∧ 4 * E.1 ^ 3 + 27 * E.2 ^ 2 ≠ 0
    let rank := fun E : ℤ × ℤ => Module.finrank ℤ (WeierstrassCurve.Affine.Point ({a₁ := 0, a₂ := 0, a₃ := 0, a₄ := E.1, a₆ := E.2} : WeierstrassCurve.Affine ℚ))
    let F := fun H : ℕ => {E : ℤ × ℤ | good E ∧ max (4 * E.1.natAbs ^ 3) (27 * E.2.natAbs ^ 2) ≤ H}
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧ ∀ H : ℕ, 1 < H →
     ({E ∈ F H | 21 ≤ rank E}.ncard : ℝ) ≤ (H : ℝ)^f H) := by
  rintro ⟨f,hf,h⟩
  exact CurveCensus.no_small_exponent f hf h
