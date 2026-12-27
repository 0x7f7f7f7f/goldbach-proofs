import Conjectures.TriangleLogSaving.Dm02Loglog.Dm02Base

/-! 取步长 b²，其中 b 是 1 到 Y 的公倍数。大约化模数必与步长互素。 -/

open Finset Real
namespace DM02

variable {D Y b d : ℕ}

def modulusPool (D Y b : ℕ) : Finset ℕ :=
  Icc 1 (D/Y) ∪ (Icc 1 D).filter (fun q => (b^2).Coprime q)

def reduceMod (m d : ℕ) := d / d.gcd m

theorem pool_subset (D Y b : ℕ) : modulusPool D Y b ⊆ Icc 1 D := by
  exact union_subset (Icc_subset_Icc le_rfl (Nat.div_le_self _ _)) (filter_subset _ _)

theorem reduce_mem (hY : 0 < Y) (hb : ∀ a ∈ Icc 1 Y, a ∣ b) (hd : d ∈ Icc 1 D) :
    reduceMod (b^2) d ∈ modulusPool D Y b := by
  let g := d.gcd (b^2)
  let q := d/g
  have hd1 : 0 < d := (mem_Icc.mp hd).1
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hd1
  have hgd : g ∣ d := Nat.gcd_dvd_left _ _
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd hd1 hgd) hg
  have he : g*q = d := Nat.mul_div_cancel' hgd
  by_cases h : g ≤ Y
  · have hgb : g ∣ b := hb g (mem_Icc.mpr ⟨hg,h⟩)
    have hdiv : b ∣ b^2/g := by
      have he' : b^2/g = b*(b/g) := by
        rw [pow_two,Nat.mul_div_assoc _ hgb]
      rw [he']; exact dvd_mul_right _ _
    have hc : b.Coprime q :=
      Nat.Coprime.of_dvd_left hdiv (Nat.coprime_div_gcd_div_gcd hg).symm
    exact mem_union_right _ (mem_filter.mpr ⟨mem_Icc.mpr
      ⟨hq,(Nat.div_le_self d g).trans (mem_Icc.mp hd).2⟩,hc.pow_left _⟩)
  · have hm : q*Y ≤ D := calc
        _ ≤ q*g := Nat.mul_le_mul_left _ (by omega)
        _ = d := by rw [mul_comm,he]
        _ ≤ D := (mem_Icc.mp hd).2
    exact mem_union_left _ (mem_Icc.mpr ⟨hq,(Nat.le_div_iff_mul_le hY).mpr hm⟩)

private theorem totient_scale (ha : d ∣ b) :
    (b^2).totient = d * (b^2/d).totient := by
  have hd : d ∣ b^2 := ha.trans (dvd_pow_self b (by decide : 2 ≠ 0))
  have hh : d ∣ b^2/d := by
    rw [pow_two,Nat.mul_div_assoc _ ha]
    exact ha.trans (dvd_mul_right _ _)
  have h := Nat.totient_mul_of_dvd hh
  rw [Nat.mul_div_cancel' hd] at h
  exact h

theorem totient_harmonic (hb0 : 0 < b) (hb : ∀ a ∈ Icc 1 Y, a ∣ b) :
    ((b^2).totient:ℝ) * log (Y+1:ℕ) ≤ ↑(b^2:ℕ) := by
  let M := b^2
  have hM : M ≠ 0 := by unfold M; positivity
  have hd (a : ℕ) (ha : a ∈ Icc 1 Y) : a ∣ M :=
    (hb _ ha).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hi : Set.InjOn (fun a => M/a) ↑(Icc 1 Y) := by
    intro a ha c hc he
    have h := congrArg (fun n => M/n) he
    dsimp at h
    rwa [Nat.div_div_self (hd _ ha) hM,Nat.div_div_self (hd _ hc) hM] at h
  have ht : (Icc 1 Y).image (fun a => M/a) ⊆ M.divisors := by
    apply image_subset_iff.mpr
    intro a ha
    exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hd _ ha),hM⟩
  have hsum : (∑ a ∈ Icc 1 Y, (M/a).totient) ≤ M := by
    exact (sum_le_sum_of_injOn (g:=Nat.totient) _ hi ht (fun _ _ => le_rfl)
      (fun _ _ _ => Nat.zero_le _)).trans (Nat.sum_totient M).le
  apply le_trans (mul_le_mul_of_nonneg_left (log_add_one_le_harmonic Y) (by positivity))
  rw [harmonic_eq_sum_Icc,Rat.cast_sum,mul_sum]
  calc
    _ = ∑ a ∈ Icc 1 Y, ((M/a).totient:ℝ) := by
      refine sum_congr rfl fun a ha => ?_
      have ha0 : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a from (mem_Icc.mp ha).1)
      rw [totient_scale (hb a ha),Rat.cast_inv,Rat.cast_natCast,Nat.cast_mul]
      unfold M
      field_simp
    _ ≤ (M:ℝ) := by exact_mod_cast hsum

theorem pool_bound (hb0 : 0 < b) (hb : ∀ a ∈ Icc 1 Y, a ∣ b) (hD : b^2 ≤ D) :
    ((modulusPool D Y b).card:ℝ) * log (Y+1:ℕ) ≤ 3*D := by
  let M := b^2
  have hM : M ≠ 0 := by unfold M; positivity
  have hu : (modulusPool D Y b).card ≤ D/Y + M.totient * (D/M+1) := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add
    · simp
    · have he : Icc 1 D = Ico 1 (1+D) := by ext; simp; omega
      rw [he]
      exact Nat.Ico_filter_coprime_le 1 D hM
  have hlog : log (Y+1:ℕ) ≤ Y := by
    have hh := Real.log_le_sub_one_of_pos (show 0 < ((Y+1:ℕ):ℝ) by positivity)
    push_cast at hh ⊢
    simpa using hh
  have h1 := Nat.div_mul_le_self D Y
  have h2 : M*(D/M+1) ≤ 2*D := by
    rw [mul_add,mul_one,mul_comm M (D/M)]
    unfold M
    have := Nat.div_mul_le_self D (b^2)
    omega
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (log_natCast_nonneg _)).trans
  rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_right_comm (M.totient:ℝ)]
  have hl1 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) (D/Y))
  have hl2 := mul_le_mul_of_nonneg_right (totient_harmonic hb0 hb)
    (Nat.cast_nonneg (α:=ℝ) (D/M+1))
  have h1' : (↑(D/Y:ℕ):ℝ)*Y ≤ D := by exact_mod_cast h1
  have h2' : (M:ℝ)*↑(D/M+1:ℕ) ≤ 2*D := by exact_mod_cast h2
  change (M.totient:ℝ) * log (Y+1:ℕ) * ↑(D/M+1:ℕ) ≤ M*↑(D/M+1:ℕ) at hl2
  linarith

end DM02
