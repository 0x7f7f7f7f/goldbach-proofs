import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Conjugate
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Elementary
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.ReflectOp
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Positive

noncomputable section
open scoped Classical
namespace EFC

namespace GroupComm

variable {K : Type} [Field K] {a b : L}

private theorem two_nz (K : Type) [Field K] [CharP K 3] : (2 : K) ≠ 0 := by
  have h : ((2 : ℕ) : K) ≠ 0 := (CharP.cast_eq_zero_iff K 3 2).not.mpr (by decide)
  exact_mod_cast h

private def exp2 (A : Op K) : Op K := 1 + A + (2 : K)⁻¹ • (A * A)

private theorem exp2_root [CharP K 3] (ha : Rt a) (z : K) :
    exp2 (z • rootOp K a) = x a z := by
  rw [exp2, x, smul_mul_smul_comm, rootOp_sq K ha, ← sq,
    smul_comm (z ^ 2) (2 : K), inv_smul_smul₀ (two_nz K)]

private theorem exp2_intertwine {g A B : Op K} (h : g * A = B * g) :
    g * exp2 A = exp2 B * g := by
  have hs : g * (A * A) = B * B * g := by
    rw [← mul_assoc, h, mul_assoc, h, ← mul_assoc]
  simp only [exp2, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hs, h]

private theorem root_intertwine [CharP K 3] (ha : Rt a) {g : Op K} {v : Space K}
    (h : g * ad (rv K a) = ad v * g) (z : K) :
    g * x a z = exp2 (z • ad v) * g := by
  rw [← exp2_root ha, ← ad_rv K ha]
  apply exp2_intertwine
  rw [mul_smul_comm, smul_mul_assoc, h]

/- The mixed cubic terms vanish for the pair of roots b and a + b.
   This is necessary when multiplying the degree-two exponentials. -/
private theorem exp2_add [CharP K 3] {A B : Op K} (h : A * B = B * A)
    (hab : A * (B * B) = 0) (hba : B * (A * A) = 0) :
    exp2 (A + B) = exp2 A * exp2 B := by
  have hA : A * A * B = 0 := by
    rw [mul_assoc, h, ← mul_assoc, h, mul_assoc, hba]
  have hAB : A * A * (B * B) = 0 := by rw [← mul_assoc, hA, zero_mul]
  have hsum : (A + B) * (A + B) = A * A + B * B + (2 : K) • (A * B) := by
    rw [add_mul, mul_add, mul_add, ← h, two_smul]
    abel
  unfold exp2
  rw [hsum, smul_add, smul_add, inv_smul_smul₀ (two_nz K)]
  simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
    hAB, hab, hA, smul_zero, add_zero]
  abel

private theorem act_zero (K : Type) [Field K] (ha : Rt a) (hb : Rt b) (hip : ip a b = 1) :
    rootOp K a (rv K b) = 0 := by
  have hneg : b ≠ -a := by
    intro he
    rw [he, ip_neg_right, ip_self ha] at hip
    omega
  have hsum : ¬ Rt (a + b) := by
    rw [rt_add_iff ha hb]
    omega
  rw [rootOp_rv K ha hb, ite_eq_right hneg, ite_eq_right hsum]

private theorem mixed_zero (ha : Rt a) (hb : Rt b) (hip : ip a b = 1) (z u : K) :
    (z • rootOp K a) * ((u • rootOp K b) * (u • rootOp K b)) = 0 := by
  have h : rootOp K a * quad K b = 0 := by
    apply LinearMap.ext
    intro v
    change rootOp K a (coord v (-b) • rv K b) = 0
    rw [map_smul, act_zero K ha hb hip, smul_zero]
  rw [smul_mul_smul_comm u, rootOp_sq K hb, smul_mul_assoc, mul_smul_comm, mul_smul_comm, h]
  simp only [smul_zero]

private theorem exp2_roots [CharP K 3] (ha : Rt a) (hb : Rt b) (hip : ip a b = 1)
    (hcomm : rootOp K a * rootOp K b = rootOp K b * rootOp K a) (z u : K) :
    exp2 (z • rootOp K a + u • rootOp K b) = x a z * x b u := by
  have h : (z • rootOp K a) * (u • rootOp K b) = (u • rootOp K b) * (z • rootOp K a) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, hcomm, mul_comm z]
  rw [exp2_add h (mixed_zero ha hb hip z u)
    (mixed_zero hb ha ((ip_comm _ _).trans hip) u z), exp2_root ha, exp2_root hb]

private theorem act_rv (ha : Rt a) (hb : Rt b) (hneg : b ≠ -a) (z : K) :
    x a z (rv K b) = rv K b + if Rt (a + b) then (z * sign K a b) • rv K (a + b)
      else 0 := by
  rw [x_apply, rootOp_rv K ha hb, ite_eq_right hneg, coord_rv K b (rt_neg ha),
    ite_eq_right (Ne.symm hneg), zero_smul, smul_zero, add_zero]
  split
  · rw [smul_smul]
  · rw [smul_zero]

private theorem mul_ad {g h : Op K}
    (hg : ∀ v, g * ad v = ad (g v) * g) (hh : ∀ v, h * ad v = ad (h v) * h)
    (v : Space K) : g * h * ad v = ad ((g * h) v) * (g * h) := by
  rw [mul_apply_eq_comp, mul_assoc, hh, ← mul_assoc, hg, mul_assoc]

end GroupComm

open GroupComm

theorem x_comm {K : Type} [Field K] [CharP K 3]
    (a b : L) (ha : Rt a) (hb : Rt b) (_hne : b ≠ a) (hneg : b ≠ -a) (z u : K) :
    x a z * x b u = x b u * x a z ∨
      (Rt (a + b) ∧ ∃ v : K, x a z * x b u = x b u * x (a + b) v * x a z) := by
  have h := root_intertwine hb (x_ad ha z (rv K b)) u
  rw [act_rv ha hb hneg] at h
  by_cases hc : Rt (a + b)
  · refine Or.inr ⟨hc, u * (z * sign K a b), ?_⟩
    have hip : ip b (a + b) = 1 := by
      rw [ip_add_right, ip_comm b a, (rt_add_iff ha hb).mp hc, ip_self hb]
      norm_num
    have hcomm := ad_bracket (rv K b) (rv K (a + b))
    rw [ad_rv K hb, ad_rv K hc, act_zero K hb hc hip, ad_zero] at hcomm
    rw [ite_eq_left hc, ad_add, ad_smul, ad_rv K hb, ad_rv K hc,
      smul_add, smul_smul, exp2_roots hb hc hip (sub_eq_zero.mp hcomm.symm)] at h
    exact h
  · left
    rw [ite_eq_right hc, add_zero, ad_rv K hb, exp2_root hb] at h
    exact h

theorem nRep_x {K : Type} [Field K] [CharP K 3] (i : I) (t : K) (ht : t ≠ 0)
    (a : L) (ha : Rt a) (z : K) :
    ∃ u : K, nRep (x (K := K)) i t * x a z =
      x (EFC.refl (base i) a) u * nRep (x (K := K)) i t := by
  obtain ⟨u, _, hu⟩ := nRep_rv i t ht a ha
  have hrep (v : Space K) :
      nRep (x (K := K)) i t * ad v = ad (nRep (x (K := K)) i t v) * nRep (x (K := K)) i t :=
    mul_ad (mul_ad (x_ad (rt_base i) t) (x_ad (rt_neg (rt_base i)) t⁻¹)) (x_ad (rt_base i) t) v
  refine ⟨z * u, ?_⟩
  rw [root_intertwine ha (hrep _), hu, ad_smul, ad_rv K (rt_refl (rt_base i) ha),
    smul_smul, exp2_root (rt_refl (rt_base i) ha)]

end EFC
