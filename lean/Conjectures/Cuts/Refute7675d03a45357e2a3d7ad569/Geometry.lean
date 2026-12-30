import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Waves
import Conjectures.Cuts.Refute7675d03a45357e2a3d7ad569.Support.ParametersReal

namespace GS03
noncomputable section
open GS03Support.Parameters
open scoped Classical

variable {N q m t k M d r : ℕ}

lemma counts (ht : 100 ≤ t) (hq : q = 6000*t)
    (hn : 2^(6000*t) ≤ N) (hd : q ∣ N) :
    ∃ n b : ℕ, N=(2*n+b)*q ∧ 100 ≤ n ∧ b ≤ 1 := by
  have hq' : 0 < q := by omega
  have h : 200*q ≤ N :=
    (power_product (by decide : 200 ≤ (2:ℕ)^8) (q_bound ht hq) (by omega)).trans hn
  obtain ⟨x,hx⟩ := hd
  have hx' : 200 ≤ x := Nat.le_of_mul_le_mul_right
    (h.trans_eq (hx.trans (Nat.mul_comm _ _))) hq'
  refine ⟨x/2,x % 2,?_,by omega,by omega⟩
  rw [Nat.div_add_mod,hx,Nat.mul_comm]

lemma spacing (ht : 100 ≤ t) (hq : q = 6000*t) (hk : t = 2^k)
    (hm : 24*m ≤ k) (hM : M = 3*2^(160*t)+2) (hr : r=1000*t) (hd : d = M*(2*r))
    (hl : 2^(160*t) ≤ d) :
    (2*d) % 4 = 0 ∧ (2*d) % 3 ≠ 0 ∧
      ∃ p : ℕ, 256*q+10 ≤ p ∧ 4 ∣ p ∧ 2*d=p*spread m := by
  have hW : 2*d = 4000*M*t := by rw [hd,hr];ring
  have hh : ¬ 3 ∣ t := by
    rw [hk]
    exact fun h => (by decide : ¬3 ∣ (2:ℕ)) (Nat.prime_three.dvd_of_dvd_pow h)
  have h₃ : (2*d) % 3 ≠ 0 := by
    intro he
    have hh' : t % 3 ≠ 0 := fun h => hh (Nat.dvd_of_mod_eq_zero h)
    rw [hW,Nat.mul_mod,Nat.mul_mod 4000 M 3] at he
    have hM' : M % 3 = 2 := by omega
    rw [hM',show (4000 % 3 * 2 % 3 : ℕ) = 2 by decide] at he
    omega
  have h₄ : (2*d) % 4 = 0 := by rw [hW,show 4000*M*t=4*(1000*M*t) by ring];omega
  have hdv : spread m ∣ t := by rw [hk];exact Nat.pow_dvd_pow _ hm
  obtain ⟨s,hs⟩ := hdv
  let p := 4000*M*s
  have hp : 2*d = p*spread m := by unfold p; rw [hW,hs];ring
  refine ⟨h₄,h₃,p,?_,?_,hp⟩
  · have hkt : k ≤ t := by rw [hk]; exact k.lt_two_pow_self.le
    have hm' : spread m ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
    have hq' : 256*q+10 ≤ 2^(9+4*t) :=
      (show 256*q+10 ≤ 512*q by omega).trans (power_product (by decide : 512 ≤ (2:ℕ)^9)
        (q_bound ht hq) le_rfl)
    apply Nat.le_of_mul_le_mul_right _ (show 0 < spread m from Nat.two_pow_pos _)
    rw [← hp]
    exact (power_product hq' hm' (by omega)).trans (hl.trans (by omega))
  · exact ⟨1000*M*s,by unfold p;ring⟩

private lemma root_times {y : ℕ} (hn : 2^(6000*t) ≤ N) (hy : y ≤ 2^(300*t)) :
    y*⌊Real.sqrt N⌋₊ ≤ N := by
  have h₁ : (y:ℝ) ≤ Real.sqrt N := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast (power_product hy hy (by omega)).trans hn
  have h₂ := mul_le_mul h₁ (Nat.floor_le (Real.sqrt_nonneg (N:ℝ))) (by positivity)
    (Real.sqrt_nonneg _)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at h₂
  exact_mod_cast h₂

lemma room (ht : 100 ≤ t) (hm : m ≤ t) (hn : 2^(6000*t) ≤ N)
    (hd : d ≤ 2^(180*t)) :
    64*(m+1)*(2*d*⌊Real.sqrt N⌋₊) ≤ N ∧
      ((2*d*⌊Real.sqrt N⌋₊:ℕ):ℝ) ≤ (N:ℝ)/2^(10*t) := by
  have hw : 2*d ≤ 2^(1+180*t) :=
    power_product (by decide : 2 ≤ (2:ℕ)^1) hd le_rfl
  have hm' : m+1 ≤ 2^t := (Nat.succ_le_succ hm).trans t.lt_two_pow_self
  have hu : 64*(m+1) ≤ 2^(6+t) := power_product (by decide :64 ≤ (2:ℕ)^6) hm' le_rfl
  constructor
  · rw [← Nat.mul_assoc]
    exact root_times hn (power_product hu hw (by omega))
  · rw [le_div_iff₀ (by positivity)]
    have h : 2*d*⌊Real.sqrt N⌋₊ * 2^(10*t) ≤ N := by
      rw [Nat.mul_right_comm]
      exact root_times hn (power_product hw le_rfl (by omega))
    exact_mod_cast h

lemma fine_height {b : ℕ} (hb : 1 ≤ b) (ht : b ≤ t) (hm : 24*m ≤ t)
    (hz : 4*(q:ℝ)*2^(40*t) ≤ Real.sqrt d) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧
    ((q:ℝ)*Real.sqrt d) * 2^(40*m) ≤ c*d ∧ c * (4*((b*q:ℕ):ℝ)) ≤ q := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨1/(4*(b:ℝ)),by positivity,?_,?_,?_⟩
  · exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hb'])
  · have hpow : (b:ℝ) * 2^(40*m) ≤ 2^(40*t) := by
      exact_mod_cast power_product (ht.trans t.lt_two_pow_self.le)
        (le_refl ((2:ℕ)^(40*m))) (by omega : t+40*m ≤ 40*t)
    have h₁ := (mul_le_mul_of_nonneg_left hpow
      (by positivity : (0:ℝ) ≤ 4*q)).trans hz
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
    calc
      _ = 4*(q:ℝ)*((b:ℝ)*2^(40*m))*Real.sqrt d := by ring
      _ ≤ Real.sqrt d * Real.sqrt d := mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _)
      _ = d := Real.mul_self_sqrt (Nat.cast_nonneg _)
  · rw [Nat.cast_mul,← mul_assoc (4:ℝ),← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]

end
end GS03
