import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.ContactsCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.ArcSmooth

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from MiddleArcs in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


section

/-! Geometric summation over doubling intervals of the rational order.
The finite recursion stops when the order exceeds the minor-arc cut. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace NineCM.Sparse
open Edge Fejer

variable {s M D δ : ℝ} {T N W Q : ℕ} [NeZero N] {E : Finset (Freq N)}
  {f : Freq N → ℂ}

def dyadicPrice (M D : ℝ) : ℝ :=
  M*(2:ℝ)^(0.04:ℝ)*D/(1-(2:ℝ)^(-0.21:ℝ))

lemma ratio_pos : 0 < 1-(2:ℝ)^(-0.21:ℝ) :=
  sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))

lemma dyadic_pos (hM : 0 < M) (hD : 0 < D) : 0 < dyadicPrice M D :=
  div_pos (by positivity) ratio_pos

lemma double_price (M D : ℝ) (hQ : 0 < Q) :
    M*((2*Q:ℕ):ℝ)^(0.04:ℝ) * (D*(Q:ℝ)^(-0.25:ℝ)) +
      dyadicPrice M D *((2*Q:ℕ):ℝ)^(-0.21:ℝ) = dyadicPrice M D * (Q:ℝ)^(-0.21:ℝ) := by
  have hq : 0 < (Q:ℝ) := by exact_mod_cast hQ
  have h : (Q:ℝ)^(0.04:ℝ) * (Q:ℝ)^(-0.25:ℝ) = (Q:ℝ)^(-0.21:ℝ) := by
    rw [← rpow_add hq]
    norm_num
  push_cast
  rw [mul_rpow (by norm_num) hq.le,mul_rpow (by norm_num) hq.le,← h]
  unfold dyadicPrice
  field_simp [ratio_pos.ne']
  ring

lemma dyadic_late (M D : ℝ) (hd : 0 < δ) :
    ∀ᶠ Q : ℕ in atTop, dyadicPrice M D * (Q:ℝ)^(-0.21:ℝ) ≤ δ := by
  have hh := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.21)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hh.eventually (eventually_ge_atTop (dyadicPrice M D / δ)),
    eventually_gt_atTop 0] with Q h hq
  rw [rpow_neg (Nat.cast_nonneg Q),← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm δ]
  exact (div_le_iff₀ hd).mp h

lemma dyadic_bound (hM : 0 < M) (hD : 0 < D)
    (hcount : ∀ R : ℕ, Q ≤ R → R ≤ 2*W →
      ((contacts E T s R).card:ℝ) ≤ M*(R:ℝ)^(0.04:ℝ))
    (hcost : ∀ ρ : Freq N, addOrderOf ρ ≤ W →
      energy T (ball ρ ((T:ℝ)^s/T)) f ≤ D*(addOrderOf ρ:ℝ)^(-0.25:ℝ))
    (hq : 0 < Q) :
    (∑ ρ ∈ contacts E T s W with Q < addOrderOf ρ,
      energy T (ball ρ ((T:ℝ)^s/T)) f) ≤ dyadicPrice M D * (Q:ℝ)^(-0.21:ℝ) := by
  let S := contacts E T s W
  let U (m : ℕ) := S.filter fun ρ => m < addOrderOf ρ
  let g (ρ : Freq N) := energy T (ball ρ ((T:ℝ)^s/T)) f
  have hlarge (m : ℕ) (hm : W ≤ m) :
      (∑ ρ ∈ U m, g ρ) ≤ dyadicPrice M D * (m:ℝ)^(-0.21:ℝ) := by
    have hzero : U m = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro ρ hρ
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hρ
      exact (not_lt_of_ge ((mem_filter.mp h₁).2.1.trans hm)) h₂
    rw [hzero,sum_empty]
    exact mul_nonneg (dyadic_pos hM hD).le (by positivity)
  have hi (n : ℕ) : ∀ m : ℕ, Q ≤ m → W ≤ m+n →
      (∑ ρ ∈ U m, g ρ) ≤ dyadicPrice M D * (m:ℝ)^(-0.21:ℝ) := by
    induction n with
    | zero => exact fun m _ h => hlarge m (by omega)
    | succ n ih =>
      intro m hm hw
      by_cases ht : W ≤ m
      · exact hlarge m ht
      have hp : 0 < m := hq.trans_le hm
      have hp' : 0 < (m:ℝ) := by exact_mod_cast hp
      let L := (U m).filter fun ρ => addOrderOf ρ ≤ 2*m
      have hs : L ⊆ contacts E T s (2*m) := by
        intro ρ hρ
        obtain ⟨hu,hl⟩ := mem_filter.mp hρ
        exact mem_filter.mpr ⟨mem_univ _,hl,(mem_filter.mp (mem_filter.mp hu).1).2.2⟩
      have hc : (L.card:ℝ) ≤ M*((2*m:ℕ):ℝ)^(0.04:ℝ) :=
        (Nat.cast_le.mpr (card_le_card hs)).trans (hcount _ (by omega) (by omega))
      have hl : (∑ ρ ∈ L, g ρ) ≤ M*((2*m:ℕ):ℝ)^(0.04:ℝ) * (D*(m:ℝ)^(-0.25:ℝ)) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (by positivity))
        rw [← nsmul_eq_mul,← sum_const]
        refine sum_le_sum fun ρ hρ => ?_
        obtain ⟨hρ',horder⟩ := mem_filter.mp (mem_filter.mp hρ).1
        exact (hcost ρ (mem_filter.mp hρ').2.1).trans
          (mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos hp' (Nat.cast_le.mpr horder.le) (by norm_num)) hD.le)
      have he : ((U m).filter fun ρ => ¬ addOrderOf ρ ≤ 2*m) = U (2*m) := by
        ext ρ
        simp only [U,mem_filter]
        exact ⟨fun h => ⟨h.1.1,lt_of_not_ge h.2⟩,
          fun h => ⟨⟨h.1,lt_of_le_of_lt (by omega : m ≤ 2*m) h.2⟩,not_le_of_gt h.2⟩⟩
      rw [← sum_filter_add_sum_filter_not (U m) (fun ρ => addOrderOf ρ ≤ 2*m),he,
        ← double_price M D hp]
      exact add_le_add hl (ih _ (by omega) (by omega))
  exact hi W Q le_rfl (by omega)

lemma energy_cover {U V S : Finset (Freq N)} {d : ℝ} (T : ℕ) (f : Freq N → ℂ)
    (h : ∀ ξ ∈ U, ξ ∈ V ∨ ∃ ρ ∈ S, ξ ∈ ball ρ d) :
    energy T U f ≤ energy T V f + ∑ ρ ∈ S, energy T (ball ρ d) f := by
  simp only [energy,← mul_sum,← expect_sum_comm,← mul_add,← expect_add_distrib]
  refine mul_le_mul_of_nonneg_left (expect_le_expect fun ξ _ => ?_) (by positivity)
  have hp (ρ : Freq N) (_hρ : ρ ∈ S) : 0 ≤ if ξ ∈ ball ρ d then ‖f ξ‖^2 else 0 := by
    split_ifs <;> positivity
  have hv : 0 ≤ if ξ ∈ V then ‖f ξ‖^2 else 0 := by split_ifs <;> positivity
  by_cases hu : ξ ∈ U
  · rw [ite_eq_left hu]
    rcases h ξ hu with he|⟨ρ,hρ,hξ⟩
    · exact le_add_of_le_of_nonneg (by simp [he]) (sum_nonneg hp)
    · exact le_add_of_nonneg_of_le hv ((by simp [hξ] : ‖f ξ‖^2 ≤
        if ξ ∈ ball ρ d then ‖f ξ‖^2 else 0).trans (single_le_sum hp hρ))
  · rw [ite_eq_right hu]
    exact add_nonneg hv (sum_nonneg hp)

lemma tail_cover (T : ℕ) (E : Finset (Freq N)) (s : ℝ) (Q W : ℕ) (f : Freq N → ℂ) :
    energy T (tail E T s Q) f ≤ energy T (tail E T s W) f +
      ∑ ρ ∈ contacts E T s W with Q < addOrderOf ρ,
        energy T (ball ρ ((T:ℝ)^s/T)) f := by
  apply energy_cover
  intro ξ hξ
  obtain ⟨hE,hq⟩ := mem_filter.mp hξ
  by_cases h : major T s W ξ
  · obtain ⟨ρ,hρ,hn⟩ := h
    have hc : ρ ∈ contacts E T s W := mem_filter.mpr ⟨mem_univ _,hρ,ξ,hE,hn⟩
    have hl : Q < addOrderOf ρ := lt_of_not_ge fun hh => hq ⟨ρ,hh,hn⟩
    exact Or.inr ⟨ρ,mem_filter.mpr ⟨hc,hl⟩,mem_ball.mpr hn⟩
  exact Or.inl (mem_filter.mpr ⟨hE,h⟩)

end NineCM.Sparse

end
end

section

/-! The minor-arc power saving and rational-order tail bound, uniform over
all labels and over all semiprime samples with the stated geometric data. -/
noncomputable section
open Finset Filter Real
open scoped Classical BigOperators
namespace NineCM.Sparse
open Edge Fejer

variable {t η τ s C δ : ℝ} {z : Triple} {m : ℕ} [NeZero m]

theorem Few.contribution (r : Root t) (hC : 0 < C) (hs : 0 < s) (hs' : s ≤ 1/10^7)
    (hd : 0 < δ) {j : Extreme.Ticket m} (h : Few t η τ s z j) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ T : ℕ in atTop,
      ∀ (N : ℕ) [NeZero N], 32*T < N → T.factorial ∣ N →
      ∀ E : Finset (Freq N),
        volume E ≤ (T:ℝ)^(-6+s/100) → Saturated (T:=T) t η τ z j E →
        ∀ A B : Finset Triple, Pair t C T A B →
          energy T (tail E T s Q) (signal A B) ≤ δ := by
  obtain ⟨M,hM,Q₀,h₀⟩ := h
  obtain ⟨D,hD,h₁⟩ := order_energy (s:=s) r hC (by linarith)
  have h₂ := minor_limit t hC hs (by linarith) (half_pos hd)
  filter_upwards [eventually_ge_atTop Q₀,eventually_gt_atTop 0,
    dyadic_late M D (half_pos hd)] with Q hQ hq hdy
  filter_upwards [h₀,h₁,h₂] with T hcount hcost hminor
  intro N hn hN hdiv E hE hsat A B hab
  let W := ⌊(T:ℝ)^s⌋₊
  have hw : (W:ℝ) ≤ (T:ℝ)^s := Nat.floor_le (by positivity)
  refine (tail_cover T E s Q W (signal A B)).trans ?_
  have hl := hminor N hdiv E hE A B hab
  have hc (R : ℕ) (hr : Q ≤ R) (hr' : R ≤ 2*W) :
      ((contacts E T s R).card:ℝ) ≤ M*(R:ℝ)^(0.04:ℝ) := by
    refine hcount N hN E hsat R (hQ.trans hr) ?_
    exact (show (R:ℝ) ≤ 2*W by exact_mod_cast hr').trans
      (mul_le_mul_of_nonneg_left hw (by norm_num))
  have hp (ρ : Freq N) (hρ : addOrderOf ρ ≤ W) :=
    hcost N hdiv A B hab ρ ((Nat.cast_le.mpr hρ).trans hw)
  exact (add_le_add hl ((dyadic_bound hM hD hc hp hq).trans hdy)).trans_eq (add_halves _)

theorem goal (r : Root t) : Goal t := by
  obtain ⟨τ₀,hτ₀,hh⟩ := sparse_contacts r
  refine ⟨τ₀,hτ₀,?_⟩
  intro s τ η C δ z m hm hs hs' ht ht' hη hη' hC hd hz
  have h := eventually_all.mpr (fun j : Extreme.Ticket m =>
    Few.contribution r hC hs hs' hd (hh hs hs' ht ht' hη hη' hz j))
  apply eventually_atTop.mp
  filter_upwards [h] with Q hQ
  filter_upwards [eventually_all.mpr hQ] with T hT
  intro N hn hN hdiv j
  exact hT j N hN hdiv

end NineCM.Sparse

end
end
