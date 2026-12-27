import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Gram

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

variable {I : Type} [Fintype I]

lemma feed_zero (A : Profile K R) : feed A 0 = mass (A (0,none)) := by
  rw [feed,source,outward,map_zero,add_zero]

lemma feed_succ (A : Profile K R) (s : ℕ) :
    feed A (s+1) = (∑ u : K, mass (A (s,some u))) + mass (A (s+1,none)) := by
  rw [feed,source,outward,mass_W,incoming,map_sum]

lemma feed_packet (f : I → Frame K) (z : I → ℂ) (t : ℕ) :
    feed (packet π f z) t = ∑ i, z i * feed (atom π (f i)) t := by
  cases t with
  | zero =>
    simp only [feed_zero,packet,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,smul_eq_mul]
  | succ s =>
    simp only [feed_succ,packet,Finset.sum_apply,Pi.smul_apply,map_sum,map_smul,smul_eq_mul,
      mul_add,sum_add_distrib,mul_sum]
    rw [sum_comm]

lemma tail_packet (f : I → Frame K) (z : I → ℂ) (M t : ℕ) :
    tailSum (packet π f z) M t = ∑ i, z i * tailSum (atom π (f i)) M t := by
  simp only [tailSum,feed_packet,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

lemma feed_atom (f : Frame K) (t : ℕ) :
    feed (atom π f) t = if t = depth f.pos then mass (block π (depth f.pos) f.gamma) else 0 := by
  cases t with
  | zero =>
    rw [feed_zero]
    rcases h : f.pos with ⟨s,_|u⟩
    · by_cases hs : 0=s <;> simp [atom,h,hs,depth]
    · rw [atom,ite_eq_right (by rw [h]; simp),map_zero,depth,ite_eq_right (by omega)]
  | succ t =>
    rw [feed_succ]
    rcases h : f.pos with ⟨s,_|u⟩
    · by_cases hs : t+1 = s <;> simp [atom,h,hs,depth]
    · by_cases ht : t=s
      · subst s
        simp [atom,h,depth,apply_ite mass]
      · simp [atom,h,depth,ht]

def mu (R : Type) [CommRing R] [Fintype R] : ℂ :=
  (‖indicator R‖:ℂ)⁻¹ * (copies R:ℂ)

lemma block_mass (f : Frame K) (d : ℕ) :
    mass (block π d f.gamma) = (rootQ K:ℂ)^d * mu R := by
  have h : (f.gamma.map π).det = 1 := by simp [f.unimod]
  rw [block, map_smul, smul_eq_mul]
  simp only [mass, LinearMap.smul_apply, total_P,flag,ray_total h,smul_eq_mul,mu]

lemma depth_parity (f : Frame K) : f.mat.det.natDegree % 2 = depth f.pos % 2 := by
  rw [f.degree,Frame.u]
  omega

lemma tail_atom (f : Frame K) {M t : ℕ} (hm : depth f.pos < M) (ht : t ≤ 1) :
    tailSum (atom π f) M t = if t = f.mat.det.natDegree % 2 then
      (rootQ K:ℂ)^t * mu R else 0 := by
  rw [depth_parity,tailSum]
  by_cases h : t = depth f.pos % 2
  · have he : 2*(depth f.pos/2)+t = depth f.pos := by omega
    rw [ite_eq_left h,sum_eq_single_of_mem (depth f.pos/2) (mem_range.mpr (by omega))]
    · rw [feed_atom,ite_eq_left he,block_mass]
      let i := depth f.pos/2
      have hp : (rootQ K:ℂ)^(depth f.pos) = (q K:ℂ)^i*(rootQ K:ℂ)^t := by
        conv => lhs; arg 2; rw [← he]
        rw [pow_add,pow_mul,rootQ_sq]
      rw [hp, inv_pow, mul_assoc ((q K:ℂ)^i), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ (show (q K:ℂ) ≠ 0 from Complex.ofReal_ne_zero.mpr (q_pos K).ne')),
        one_mul]
    · intro i _ hi
      rw [feed_atom,ite_eq_right (show 2*i+t ≠ depth f.pos by omega),mul_zero]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun i _ => ?_
    rw [feed_atom,ite_eq_right (show 2*i+t ≠ depth f.pos by omega),mul_zero]

theorem packet_balanced (f : I → Frame K) (z : I → ℂ) {M : ℕ} {b : K[X]}
    (hd : ∀ i, (f i).mat.det = b) (hm : ∀ i, depth (f i).pos < M) (hz : ∑ i, z i = 0) :
    Balanced (packet π f z) M := by
  intro t ht
  rw [tail_packet]
  have h (i : I) : tailSum (atom π (f i)) M t =
      if t=b.natDegree % 2 then (rootQ K:ℂ)^t * mu R else 0 := by
    rw [tail_atom π (f i) (hm i) ht,hd i]
  simp_rw [h]
  rw [← sum_mul,hz,zero_mul]

end Shell
