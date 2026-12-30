import Conjectures.EdgePublic.GeoPotentialRangeGeometry.Contacts

noncomputable section
open Finset MeasureTheory
namespace PotentialRange.Contact
variable {d : ℕ} {s l u : ℝ}

def majorant (X : Data d s l u) (P : Scene d s l u) (i : Fin P.N) (z : Flat d) : ℝ :=
  4 * (P.K * (4^d * profile X.q 4 (P.z i) z) +
       P.K * (4*X.C * profile X.q 1 (P.z i) z) +
       (∑ j ∈ links P X.L i, (sep P i j)^(-s) *
         bump X.q X.A 4 (sep P i j) (P.z i) (P.z j) z)) / P.K

theorem majorant_nn (X : Data d s l u) (P : Scene d s l u) (i : Fin P.N) (z : Flat d) :
    0 ≤ majorant X P i z := by
  have hk : 0 < P.K := zero_lt_one.trans_le P.hc.2.2.1
  have hc := X.hC
  have h₁ := profile_nn X.q (by norm_num : (0:ℝ) < 4) (P.z i) z
  have h₂ := profile_nn X.q zero_lt_one (P.z i) z
  unfold majorant
  refine div_nonneg (mul_nonneg (by norm_num) (add_nonneg (by positivity) ?_)) hk.le
  refine sum_nonneg fun j hj => ?_
  have hr := link_sep X hj
  exact mul_nonneg (Real.rpow_nonneg hr.le _) (bump_nn _ X.hA (by norm_num) hr _ _ _)

/-- A normalized profile has fixed mass at every separation. Summing the
masses therefore costs just the weighted neighbor count at the site. -/
theorem majorant_bound (X : Data d s l u) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P : Scene d s l u} {R : ℝ} {J : ℕ} {i : Fin P.N},
      Ready X P R J → Site P R i →
      Integrable (majorant X P i) ∧ (∫ z, majorant X P i z) ≤ C := by
  let B := (2*X.A + 4*2^d*4^d) * mass d X.q
  have hm := mass_nn d X.q
  have ha := X.hA
  have hc := X.hC
  have hu := X.hU
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨4 * (4^d * mass d X.q + 4*X.C * mass d X.q + X.U*2*B) + 1, by positivity, ?_⟩
  intro P R J i h hi
  have hk : 0 < P.K := zero_lt_one.trans_le P.hc.2.2.1
  let f := fun (j : Fin P.N) (z : Flat d) =>
    (sep P i j)^(-s) * bump X.q X.A 4 (sep P i j) (P.z i) (P.z j) z
  have hf (j) (hj : j ∈ links P X.L i) : Integrable (f j) :=
    (bump_int X.hd X.hq X.A (by norm_num : (0:ℝ) < 4) (link_sep X hj) _ _).const_mul _
  have hsum : Integrable (fun z => ∑ j ∈ links P X.L i, f j z) :=
    integrable_finsetSum _ hf
  have hmass : (∫ z, ∑ j ∈ links P X.L i, f j z) =
      (∑ j ∈ links P X.L i, (sep P i j)^(-s)) * B := by
    rw [integral_finsetSum _ hf, sum_mul]
    refine sum_congr rfl fun j hj => ?_
    unfold f
    rw [integral_const_mul, bump_mass X.q X.A (by norm_num : (0:ℝ) < 4)
      (link_sep X hj) _ _ X.hd X.hq]
  have h₁ := ((profile_int X.hd X.hq (by norm_num : (0:ℝ) < 4) (P.z i)).const_mul
    ((4:ℝ)^d)).const_mul P.K
  have h₂ := ((profile_int X.hd X.hq zero_lt_one (P.z i)).const_mul
    (4*X.C)).const_mul P.K
  have h₁₂ : Integrable (fun z => P.K * (4^d * profile X.q 4 (P.z i) z) +
      P.K * (4*X.C * profile X.q 1 (P.z i) z)) := h₁.add h₂
  refine ⟨((h₁₂.add hsum).const_mul _).div_const P.K,?_⟩
  have hcount := (X.total P h.small i).trans (mul_le_mul_of_nonneg_left (site_funds h hi) hu.le)
  unfold majorant
  rw [integral_div, integral_const_mul, integral_add h₁₂ hsum, integral_add h₁ h₂,
    integral_const_mul, integral_const_mul, profile_mass X.q (by norm_num : (0:ℝ) < 4),
    integral_const_mul, integral_const_mul, profile_mass X.q zero_lt_one,
    hmass, div_le_iff₀ hk]
  linarith only [hk,mul_le_mul_of_nonneg_right hcount hb]

end PotentialRange.Contact
end
