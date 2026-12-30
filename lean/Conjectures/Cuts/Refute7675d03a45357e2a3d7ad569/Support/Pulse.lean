import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.PulseRows

/-!
Complete the pulse packet. The energy calculation uses the harmonic
estimate of TriangleLogSaving.H1, here with successive widths increasing
by at least two. The much larger spacing of the chosen widths controls
the error in the triangular sums.
-/

namespace GS03Support
noncomputable section
open Finset TH TH.SeedAux
open scoped Classical

namespace PacketAux

private lemma harmonic_mono {h a b : ℝ} (hh : 0 < h) (ha : 0 < a) (hab : a ≤ b) :
    TH.SeedAux.harmonic h a ≤ TH.SeedAux.harmonic h b := by
  have hb := ha.trans_le hab
  rw [TH.SeedAux.harmonic, TH.SeedAux.harmonic, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hab (sq_nonneg h)]

private lemma sparse_sum {m N : ℕ} {Z h : ℝ} (W : Wave m N Z)
    (hw : ∀ i, 0 < W.w i) (hh : 0 < h) :
    (∑ i ∈ range m, (min h (W.w i : ℝ))^2 / (W.w i : ℝ)) ≤
      6 * min h (W.w m : ℝ) := by
  let F := fun i => TH.SeedAux.harmonic h (W.w i)
  have hp (i : ℕ) : 0 < (W.w i : ℝ) := by exact_mod_cast hw i
  calc
    _ ≤ ∑ i ∈ range m, 6 * (F (i+1) - F i) := by
      refine sum_le_sum fun i _ => (TH.SeedAux.harmonic_step hh (hp i)).trans ?_
      have hgap : 2 * (W.w i : ℝ) ≤ W.w (i+1) := by
        have hg := W.gap i (i+1) (Nat.lt_succ_self _)
        exact_mod_cast (show 2 * W.w i ≤ W.w (i+1) by omega)
      have ha := harmonic_mono hh (mul_pos two_pos (hp i)) hgap
      exact mul_le_mul_of_nonneg_left (sub_le_sub ha le_rfl) (by norm_num)
    _ = 6 * (F m - F 0) := by rw [← mul_sum, sum_range_sub]
    _ ≤ _ := by
      have hz : 0 ≤ F 0 := by
        unfold F TH.SeedAux.harmonic
        positivity
      exact mul_le_mul_of_nonneg_left
        ((sub_le_self _ hz).trans (TH.SeedAux.harmonic_le hh (hp m))) (by norm_num)

lemma Wave.energy {m N : ℕ} {Z : ℝ} (W : Wave m N Z) (hw : ∀ i, 0 < W.w i)
    {h : ℕ} (hh : 1 ≤ h) (T : Finset ℕ) :
    (∑ x ∈ T, (D (sheet (keys m) W.p) N h x)^2) ≤
      96 * Z^2 * min (h : ℝ) (W.w m : ℝ) := by
  refine (D_energy W.layout h T).trans ?_
  let f := fun i => 8 * (W.w i : ℝ) * (W.a i * min (h : ℝ) (W.w i : ℝ))^2
  change (∑ b ∈ keys m, f b.1) ≤ _
  rw [keys_sum]
  have he (i : ℕ) : f i = 8 * Z^2 * ((min (h : ℝ) (W.w i : ℝ))^2 / W.w i) := by
    have hp : 0 < (W.w i : ℝ) := by exact_mod_cast hw i
    unfold f
    rw [show Z^2 = (W.a i * W.w i)^2 from congrArg (fun y : ℝ => y^2) (W.area i).symm]
    field_simp
  simp_rw [he]
  rw [← mul_sum]
  have hs := sparse_sum W hw (show 0 < (h : ℝ) by exact_mod_cast Nat.lt_of_succ_le hh)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
      (by positivity : 0 ≤ 8 * Z^2)) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end PacketAux

open PacketAux in
theorem packet_exists {m P : ℕ} {Z v : ℝ} (hm : 1000000000 ≤ m)
    (hp : (2:ℕ)^(50*m) ≤ P) (hz : 0 < Z) (hv : 0 < v) (hv' : v ≤ 1/4)
    (hs : Z * 2^(40*m) ≤ v * P) :
    ∃ g : Seq, Packet m P Z g ∧ (∀ i ∈ Icc 1 P, |g i| ≤ v) ∧
      (∀ t : ℕ, (4*t ≤ 3*P ∨ 5*P ≤ 4*t) → |S g P t| ≤ (m:ℝ)*Z^2/10000) := by
  let b := P / 2^(36*m)
  let w (i : ℕ) := b * 2^(24*i)
  let a (i : ℕ) := Z / (w i : ℝ)
  have hpow : 0 < (2:ℕ)^(36*m) := by positivity
  have hb : 2 ≤ b := by
    apply (Nat.le_div_iff_mul_le hpow).mpr
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hp
  have hmin (i : ℕ) : b ≤ w i := Nat.le_mul_of_pos_right _ (by positivity)
  have hwp (i : ℕ) : 0 < w i := by have := hmin i; omega
  have hwr (i : ℕ) : 0 < (w i : ℝ) := by exact_mod_cast hwp i
  have hhi : w m * 2^(12*m) ≤ P := by
    unfold w
    rw [Nat.mul_assoc, ← pow_add, show 24*m + 12*m = 36*m by omega]
    exact (Nat.le_div_iff_mul_le hpow).mp le_rfl
  have hlo : P ≤ b * 2^(40*m) := by
    have hlt : P < (b+1) * 2^(36*m) := by
      apply lt_of_not_ge
      intro h
      have : b+1 ≤ b := (Nat.le_div_iff_mul_le hpow).mpr h
      omega
    calc
      _ ≤ (b+1) * 2^(36*m) := hlt.le
      _ ≤ b * 2 * 2^(36*m) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by
        rw [Nat.mul_assoc, ← pow_succ']
        exact Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by decide) (by omega))
  have hmax (i : ℕ) : a i ≤ v := by
    have hp' : (P : ℝ) ≤ (w i : ℝ) * 2^(40*m) := by
      exact_mod_cast hlo.trans (Nat.mul_le_mul_right _ (hmin i))
    apply (div_le_iff₀ (hwr i)).mpr
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(40*m))
    rw [mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left hp' hv.le)
  have hspace : 64*(m+1)*w m ≤ P := by
    have hfac : 64*(m+1) ≤ 2^(12*m) := by
      have h : m+1 ≤ 2^m := m.lt_two_pow_self
      refine (Nat.mul_le_mul_left 64 h).trans ?_
      rw [show 64 = 2^6 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ hfac).trans hhi
  have hw (i : ℕ) (hi : i < m) : 2 ≤ w i ∧ w i ≤ w m :=
    ⟨hb.trans (hmin i), Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have ha (i : ℕ) (_ : i < m) : 0 ≤ a i ∧ a i ≤ 1 :=
    ⟨div_nonneg hz.le (hwr i).le, (hmax i).trans (by linarith)⟩
  have harea (i : ℕ) : a i * (w i : ℝ) = Z := div_mul_cancel₀ _ (hwr i).ne'
  have hgap (i j : ℕ) (hij : i < j) : 10000000 * w i ≤ w j := by
    calc
      _ ≤ 2^24 * w i := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ _ := by
        unfold w
        rw [Nat.mul_left_comm, ← pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  let W : Wave m P Z := ⟨w m, w, a, hwp m, hspace, hw, ha, harea, hgap⟩
  let g := sheet (keys m) W.p
  have hsmall (i : ℕ) (hi : i ∈ Icc 1 P) : |g i| ≤ v :=
    bounded_sheet W.layout (mem_Icc.mp hi).1 hv.le (fun b _ => hmax b.1)
  refine ⟨g, ?_, hsmall, fun t => (W.controls hm t).2.2⟩
  refine ⟨(sheet_sum W.layout P).trans (roof_end W.layout le_rfl),
    fun i hi => (hsmall i hi).trans hv', keys_abs W.layout harea,
    peak_lower (hwp m) hspace hw ha (fun i _ => harea i),
    fun t => (W.controls hm t).1, fun t => (W.controls hm t).2.1, ?_⟩
  intro h hh T
  refine (W.energy hwp hh T).trans ?_
  have hcap : (w m : ℝ) ≤ (P : ℝ) / 2^(10*m) := by
    rw [le_div_iff₀ (by positivity)]
    have h' : w m * 2^(10*m) ≤ P :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))).trans hhi
    exact_mod_cast h'
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num : (96:ℝ) ≤ 1000) (sq_nonneg Z))
    (min_le_min le_rfl hcap) (by positivity) (by positivity)

end
end GS03Support
