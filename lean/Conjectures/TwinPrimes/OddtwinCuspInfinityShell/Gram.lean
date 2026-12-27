import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Counting

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

variable {I : Type} [Fintype I]

def atom (f : Frame K) : Profile K R :=
  fun a => if a = f.pos then block π (depth f.pos) f.gamma else 0

def packet (f : I → Frame K) (z : I → ℂ) : Profile K R := ∑ i, z i • atom π (f i)

def gram (Q : K[X]) (A : I → Mat (RatFunc K)) (z : I → ℂ) :=
  |(∑ i, ∑ j, (Nat.card (CGU.Sg Q (A i) (A j)):ℂ) * starRingEnd ℂ (z i) * z j).re|

def window (M : ℕ) : Finset (Address K) := range M ×ˢ univ

def pairing (M : ℕ) (A B : Profile K R) := ∑ a ∈ window M, ⟪A a,B a⟫_ℂ

lemma depth_fst (a : Address K) : a.1 ≤ depth a := by
  rcases a with ⟨s,_|u⟩ <;> simp [depth]

lemma window_mem {a : Address K} {M : ℕ} (h : depth a < M) : a ∈ window M :=
  mem_product.mpr ⟨mem_range.mpr ((depth_fst a).trans_lt h),mem_univ _⟩

lemma pairing_energy (M : ℕ) (A : Profile K R) : (pairing M A A).re = E A M := by
  rw [pairing,window,sum_product,E,eo,ei,← sum_add_distrib,Complex.re_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_option,Complex.add_re,Complex.re_sum]
  simp only [← inner_self_eq_norm_sq (𝕜:=ℂ)]
  rfl

lemma atom_pair (M : ℕ) (f g : Frame K) (hf : depth f.pos < M) :
    pairing M (atom π f) (atom π g) =
      if f.pos = g.pos then ⟪block π (depth f.pos) f.gamma,
        block π (depth g.pos) g.gamma⟫_ℂ else 0 := by
  rw [pairing, sum_eq_single_of_mem f.pos (window_mem hf)]
  · by_cases h : f.pos=g.pos
    · rw [ite_eq_left h]
      simp only [atom, ite_true, ite_eq_left h]
    · simp [atom,h]
  · intro a _ hn
    simp [atom,hn]

lemma packet_good (f : I → Frame K) (z : I → ℂ) : Good (packet π f z) := by
  have ha (i : I) (a : Address K) : Regular (atom π (f i) a) := by
    unfold atom
    split
    · exact ((ray_good _).P π _).smul _
    · exact reg_zero
  intro a
  simp only [packet,Finset.sum_apply,Pi.smul_apply]
  exact Regular.sum fun i _ => (ha i a).smul _

lemma packet_within (f : I → Frame K) (z : I → ℂ) {M : ℕ}
    (h : ∀ i, depth (f i).pos < M) : Within (packet π f z) M := by
  intro a ha
  simp only [packet,Finset.sum_apply,Pi.smul_apply]
  refine sum_eq_zero fun i _ => ?_
  have hn : a ≠ (f i).pos := fun he => (not_le.mpr (h i)) (he ▸ ha)
  simp [atom,hn]

lemma pairing_packet (M : ℕ) (f : I → Frame K) (z : I → ℂ) :
    pairing M (packet π f z) (packet π f z) =
      ∑ i, ∑ j, pairing M (atom π (f i)) (atom π (f j)) * starRingEnd ℂ (z i) * z j := by
  simp only [pairing, packet, Finset.sum_apply, Pi.smul_apply, sum_inner]
  simp only [inner_sum, inner_smul_left,
    inner_smul_right]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  ring

lemma packet_energy (Q : K[X]) [Fintype (AdjoinRoot Q)] (M : ℕ) (f : I → Frame K) (z : I → ℂ)
    (hd : ∀ i j, (f i).mat.det = (f j).mat.det) (hm : ∀ i, depth (f i).pos < M) :
    E (packet (AdjoinRoot.mk Q) f z) M =
      copies (AdjoinRoot Q) * gram Q (fun i => rational (f i).mat) z := by
  let c := copies (AdjoinRoot Q)
  let S := ∑ i, ∑ j, (Nat.card (overlap Q (f i) (f j)):ℂ) * starRingEnd ℂ (z i) * z j
  let A := packet (AdjoinRoot.mk Q) f z
  have he : pairing M A A = (c:ℂ)*S := by
    unfold A S
    rw [pairing_packet, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [atom_pair _ _ _ _ (hm i),block_count Q _ _ (hd i j),mul_assoc,mul_assoc]
    exact congrArg ((c:ℂ)*·) (mul_assoc _ _ _).symm
  change E A M = c * |S.re|
  have eq : E A M = c * S.re := by
    rw [← pairing_energy, he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [← abs_of_nonneg (E_nonneg A M),eq,abs_mul,abs_of_pos (copies_pos _)]

end Shell
