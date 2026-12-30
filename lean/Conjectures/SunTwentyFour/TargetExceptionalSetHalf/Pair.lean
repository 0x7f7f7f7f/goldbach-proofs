import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Bridge

-- Adapted from allezgavin's Sun24ExceptionalSet11Part16.Averaging.
-- The majorant on the reduced arcs now depends on the common factor.
noncomputable section
open Finset S24
open scoped Classical
namespace HalfSun
def pair (Q : ℕ) (S : Finset ℕ) (B : Finset (ℕ×ℕ)) (E : Finset ℕ)
    (a b : ℕ → ℂ) :=
  ∑ u ∈ S, pairSum Q E a (fun d => if u.Coprime d then b d else 0) (zoom u B) (fun _=>1)

private lemma group_pair (Q : ℕ) (S : Finset ℕ) (B : Finset (ℕ×ℕ)) (E : Finset ℕ)
    (a b : ℕ → ℂ) :
    pair Q S B E a b = ∑ d ∈ Icc 1 Q, ∑ k ∈ Icc 1 d,
      (b d * bw S B d k) * signal E a d k := by
  unfold pair
  simp_rw [dual_identity]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [bw,sum_filter,mul_sum,sum_mul]
  apply sum_congr rfl
  intro u _
  by_cases hu : u.Coprime d <;> simp [hu]

private lemma bw_drop {m q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (S : Finset ℕ)
    (B : Finset (ℕ×ℕ)) (k : ℕ) :
    bw S B (m*q) (m*k) =
      (m:ℂ)⁻¹ * bw (S.filter (fun u => u.Coprime m)) B q k := by
  unfold bw
  rw [mul_sum, filter_filter]
  apply sum_congr (by ext u; simp [Nat.coprime_mul_iff_right])
  exact fun u _ => beta_drop hm hq (zoom u B) k

private lemma factor_sum {Q : ℕ} {f : ℕ → ℕ → ℝ} {g : ℕ → ℕ → ℕ → ℝ}
    {C : ℝ} (hc : 0 ≤ C) (hg : ∀ m q k, 0 ≤ g m q k)
    (hC : ∀ m, (∑ p ∈ red Q, g m p.1 p.2) ≤ C)
    (h : ∀ m q k : ℕ, 1 ≤ m → 1 ≤ q → m*q ≤ Q →
        f (m*q) (m*k) ≤ (m:ℝ)⁻¹ * g m q k) :
    ∑ q ∈ Icc 1 Q, ∑ k ∈ Icc 1 q, f q k ≤ (1 + Real.log Q) * C := by
  let F (p : ℕ × Arc) := (p.1:ℝ)⁻¹ * g p.1 p.2.1 p.2.2
  have hs : (arcs Q).image chop ⊆ Icc 1 Q ×ˢ red Q := by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    exact chop_mem hp
  have h0 (p : Arc) (hp : p ∈ arcs Q) : f p.1 p.2 ≤ F (chop p) := by
    generalize he : chop p = t
    rcases t with ⟨m,⟨q,k⟩⟩
    have ht := chop_mem hp
    rw [he] at ht
    obtain ⟨hm,hqk⟩ := mem_product.mp ht
    have he' := joinArc_chop p
    rw [he] at he'
    rw [← he'] at hp ⊢
    exact h m q k (mem_Icc.mp hm).1 (mem_Icc.mp (mem_sigma.mp hqk).1).1
      (mem_Icc.mp (mem_sigma.mp hp).1).2
  have hu : ∑ m ∈ Icc 1 Q, (m:ℝ)⁻¹ ≤ 1 + Real.log Q := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log Q
  calc
    _ = ∑ p ∈ arcs Q, f p.1 p.2 := by rw [arcs,sum_sigma]
    _ ≤ ∑ p ∈ arcs Q, F (chop p) := sum_le_sum h0
    _ = ∑ x ∈ (arcs Q).image chop, F x :=
      (sum_image (Function.LeftInverse.injective joinArc_chop).injOn).symm
    _ ≤ ∑ x ∈ Icc 1 Q ×ˢ red Q, F x :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ =>
        mul_nonneg (by positivity) (hg _ _ _)
    _ ≤ (∑ m ∈ Icc 1 Q, (m:ℝ)⁻¹) * C := by
      rw [sum_product,sum_mul]
      refine sum_le_sum fun m _ => ?_
      simp only [F, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (hC m) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right hu hc

theorem pair_bound {Q L : ℕ} (S : Finset ℕ) (B : Finset (ℕ×ℕ)) (E : Finset ℕ)
    (a b : ℕ → ℂ) (hb : localOn Q L b) {F : ℝ} (hf : 0 ≤ F)
    (h : ∀ T : Finset ℕ, T ⊆ S →
      (∑ p ∈ S24.red Q, if p.1.Coprime L then ‖bw T B p.1 p.2‖ * ‖signal E a p.1 p.2‖ else 0) ≤ F) :
    ‖pair Q S B E a b‖ ≤ (1 + Real.log Q) * F := by
  rw [group_pair]
  refine (norm_sum_le ..).trans ((sum_le_sum fun d _ => norm_sum_le ..).trans ?_)
  refine factor_sum (g := fun m q k => if q.Coprime L then
    ‖bw (S.filter (fun u => u.Coprime m)) B q k‖ * ‖signal E a q k‖ else 0)
    hf (fun _ _ _ => by split <;> positivity)
    (fun m => h _ (filter_subset _ _)) ?_
  intro m q k hm hq hd
  have hx : m*q ∈ Icc 1 Q := mem_Icc.mpr ⟨Nat.mul_pos hm hq,hd⟩
  by_cases hqL : q.Coprime L
  · rw [ite_eq_left hqL, signal_drop hm, bw_drop hm hq, norm_mul, norm_mul, norm_mul,
      norm_inv, Complex.norm_natCast, ← mul_assoc (m:ℝ)⁻¹]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (hb.1 _ hx))
      (norm_nonneg _)
  · have hn : ¬ (m*q).Coprime L := fun h' => hqL (h'.of_dvd_left (dvd_mul_left _ _))
    simp [hb.2 _ hx hn,hqL]

end HalfSun
