import Conjectures.TwinPrimes.OddtwinCuspInfinityShell.Rays

-- SPDX-License-Identifier: Apache-2.0

open Polynomial Finset CuspWindow DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
noncomputable section

namespace Shell

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R)

open DSWBlock.Arr

def link (f g : Frame K) (t : K[X]) := f.gamma * upper t * g.gamma.adj

lemma link_cancel (f g : Frame K) (t : K[X]) :
    f.gamma.adj * link f g t * g.gamma = upper t := by
  rw [link, ← mul_assoc, ← mul_assoc, adj_mul, f.unimod, scalar_one, one_mul,
    mul_assoc, adj_mul, g.unimod, scalar_one, mul_one]

lemma link_eq (f g : Frame K) (Z : Arr K[X]) {t : K[X]}
    (h : f.gamma.adj * Z * g.gamma = upper t) : link f g t = Z := by
  rw [link, ← h, ← mul_assoc, ← mul_assoc, mul_adj, f.unimod, scalar_one, one_mul,
    mul_assoc, mul_adj, g.unimod, scalar_one, mul_one]

def hits (Q : K[X]) (f g : Frame K) :=
  (V K (depth f.pos)).filter (fun t => f.pos=g.pos ∧ Q ∣ (link f g t).c)

def overlap (Q : K[X]) (f g : Frame K) :=
  CGU.Sg Q (rational f.mat) (rational g.mat)

lemma count_hit (Q : K[X]) (f g : Frame K) (hdet : f.mat.det = g.mat.det) :
    Nat.card (overlap Q f g) = (hits Q f g).card := by
  have hv (a : ↥(hits Q f g)) :
      (array (link f g a.val)).det = 1 ∧ Q ∣ (array (link f g a.val)) 1 0 ∧
      CGU.qK ((rational f.mat)⁻¹ * rational (link f g a.val) * rational g.mat) := by
    obtain ⟨ht,hi,hq⟩ := mem_filter.mp a.property
    have hu : (link f g a.val).det = 1 := by simp [link,f.unimod,g.unimod]
    exact ⟨(array_det _).trans hu, hq,
      (test_iff f g hdet hu).mpr ⟨hi,a.val,ht,link_cancel _ _ _⟩⟩
  let e : ↥(hits Q f g) → overlap Q f g := fun a => ⟨array (link f g a.val),hv a⟩
  have hb : Function.Bijective e := by
    constructor
    · intro a b h
      have he := array.injective (show array (link f g a.val) = array (link f g b.val) from
          congrArg Subtype.val h)
      have h' := link_cancel f g a.val
      rw [he,link_cancel] at h'
      exact Subtype.ext (congrArg Arr.b h'.symm)
    · rintro ⟨M,hM,hq,hk⟩
      obtain ⟨Z,rfl⟩ := array.surjective M
      rw [array_det] at hM
      obtain ⟨hi,t,ht,he⟩ := (test_iff f g hdet hM).mp hk
      have hz := link_eq f g Z he
      have hm : t ∈ hits Q f g :=
        mem_filter.mpr ⟨ht,hi,by rw [hz]; exact hq⟩
      exact ⟨⟨t,hm⟩,Subtype.ext (congrArg array hz)⟩
  rw [← Nat.card_congr (Equiv.ofBijective e hb), Nat.card_eq_fintype_card, Fintype.card_coe]

def rootQ (K : Type) [Fintype K] := Real.sqrt (q K)

lemma rootQ_pos (K : Type) [Field K] [Fintype K] : 0 < rootQ K :=
  Real.sqrt_pos.mpr (q_pos K)

lemma rootQ_ne (K : Type) [Field K] [Fintype K] : (rootQ K : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (rootQ_pos K).ne'

lemma rootQ_sq (K : Type) [Field K] [Fintype K] : (rootQ K:ℂ)^2 = (q K:ℂ) := by
  rw [← Complex.ofReal_pow,rootQ,Real.sq_sqrt (q_pos K).le]

def flag (G : Arr K[X]) := ray (G.map π)

lemma map_upper (t : K[X]) : (upper t).map π = upper (π t) := by
  apply Arr.ext <;> simp [upper,Arr.map]

lemma map_adj (G : Arr K[X]) : G.adj.map π = (G.map π).adj := by
  apply Arr.ext <;> simp [adj,Arr.map]

lemma flag_upper (G : Arr K[X]) (t : K[X]) :
    flag π (G * upper t) = T (-(π t)) (flag π G) := by
  rw [flag, Arr.map_mul, map_upper, ray_upper, flag]

lemma flag_hit (Q : K[X]) [Fintype (AdjoinRoot Q)] (f g : Frame K) (t : K[X]) :
    ⟪T (AdjoinRoot.mk Q (-t)) (flag (AdjoinRoot.mk Q) f.gamma),
      flag (AdjoinRoot.mk Q) g.gamma⟫_ℂ =
      (copies (AdjoinRoot Q):ℂ) * if Q ∣ (link f g t).c then 1 else 0 := by
  let ρ := AdjoinRoot.mk Q
  have hu : ((f.gamma*upper t).map ρ).det = 1 := by simp [f.unimod]
  have he : (((f.gamma*upper t).map ρ) * (g.gamma.map ρ).adj).c = 0 ↔
      Q ∣ (link f g t).c := by
    rw [← map_adj ρ, ← Arr.map_mul, ← AdjoinRoot.mk_eq_zero]
    rfl
  rw [map_neg, ← flag_upper, flag, flag, ray_pair hu]
  exact congrArg ((copies (AdjoinRoot Q):ℂ) * ·) (if_congr he rfl rfl)

def block (s : ℕ) (G : Arr K[X]) := (rootQ K:ℂ)^s • P π s (flag π G)

lemma block_inner (s : ℕ) (G H : Arr K[X]) :
    ⟪block π s G,block π s H⟫_ℂ =
      ∑ t ∈ V K s, ⟪T (π (-t)) (flag π G),flag π H⟫_ℂ := by
  rw [block, block, inner_smul_left,inner_smul_right, map_pow, Complex.conj_ofReal,
    ← P_inner, PP_ge π le_rfl, P_def, inner_smul_left, sum_inner,
    V_neg_sum s (fun t => ⟪T (π t) (flag π G),flag π H⟫_ℂ)]
  have h : (Fintype.card K : ℂ) = (q K:ℂ) := by simp [q]
  rw [h,map_inv₀, map_pow, Complex.conj_ofReal, ← mul_assoc, ← mul_assoc,
    ← mul_pow, ← sq, rootQ_sq, mul_inv_cancel₀ (pow_ne_zero _ (by rw [← h]; exact q_ne K)),
    one_mul]

lemma block_count (Q : K[X]) [Fintype (AdjoinRoot Q)] (f g : Frame K)
    (hdet : f.mat.det = g.mat.det) :
    (if f.pos = g.pos then
       ⟪block (AdjoinRoot.mk Q) (depth f.pos) f.gamma,
        block (AdjoinRoot.mk Q) (depth g.pos) g.gamma⟫_ℂ else 0) =
      (copies (AdjoinRoot Q):ℂ) * (Nat.card (overlap Q f g) : ℂ) := by
  rw [count_hit Q f g hdet]
  by_cases hi : f.pos = g.pos
  · rw [ite_eq_left hi, ← hi, block_inner]
    simp_rw [flag_hit Q f g]
    rw [← mul_sum, sum_boole]
    simp [hits,hi]
  · simp [hi,hits]

end Shell
