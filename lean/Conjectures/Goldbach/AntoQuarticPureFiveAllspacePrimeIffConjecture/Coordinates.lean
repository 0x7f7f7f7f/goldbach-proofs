import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.Norm
-- SPDX-License-Identifier: Apache-2.0
-- The last unit identities extend the Goldbach mini-fleet quartic work and
-- dhw1225's AntoCubicCosTwoPiNineAllspaceUniversalConjecture.FieldSupply.

/-!
# Saturation at two

The relative norm from the quadratic subfield is anisotropic modulo two.
Consequently a multiple of sixteen in the absolute norm forces a multiple
of four in each coordinate of the relative norm. A calculation modulo
four then gives the descent on denominators.
-/

open NumberField
open scoped Classical
noncomputable section
namespace Quartic5.Field

private theorem anisotropic (u v : ℤ) (h : 2 ∣ u^2+u*v-v^2) : 2 ∣ u ∧ 2 ∣ v := by
  have hv : ∀ u v : ZMod 2, u^2+u*v-v^2 = 0 → u = 0 ∧ v = 0 := by decide
  have ht := hv u v (by
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (u^2+u*v-v^2) 2).mpr (by norm_num; exact h)
    push_cast at hh
    exact hh)
  simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat] using ht

private theorem four (u v : ℤ) (h : 16 ∣ u^2+u*v-v^2) : 4 ∣ u ∧ 4 ∣ v := by
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := anisotropic u v (by omega)
  have hh : 2 ∣ x^2+x*y-y^2 := by
    rw [show (2*x)^2+2*x*(2*y)-(2*y)^2 = 4*(x^2+x*y-y^2) by ring] at h
    omega
  obtain ⟨hx,hy⟩ := anisotropic x y hh
  omega

set_option maxHeartbeats 1000000 in
private theorem table : ∀ a b c d : ZMod 4,
    a^2+c^2+b^2-4*b*d-d^2 = 0 → 2*a*c+c^2-2*b^2-2*b*d-3*d^2 = 0 →
    2*a = 0 ∧ 2*b = 0 ∧ 2*c = 0 ∧ 2*d = 0 := by
  decide

theorem halves (a b c d : ℤ) (h : 16 ∣ normForm (a,b,c,d)) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c ∧ 2 ∣ d := by
  obtain ⟨hu,hv⟩ := four (a^2+c^2+b^2-4*b*d-d^2) (2*a*c+c^2-2*b^2-2*b*d-3*d^2) h
  have hz (x : ℤ) (hx : 4 ∣ x) : (x:ZMod 4) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd x 4).mpr (by norm_num; exact hx)
  have h₁ := hz _ hu
  have h₂ := hz _ hv
  push_cast at h₁ h₂
  obtain ⟨ha,hb,hc,hd⟩ := table a b c d h₁ h₂
  have ht (x : ℤ) (hx : 2*(x:ZMod 4) = 0) : 2 ∣ x := by
    have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*x) 4).mp (by simpa using hx)
    omega
  exact ⟨ht _ ha,ht _ hb,ht _ hc,ht _ hd⟩

theorem halve (x : O) (h : ∃ v, ofQuad v = 2*x) : ∃ v, ofQuad v = x := by
  obtain ⟨⟨a,b,c,d⟩,he⟩ := h
  have hn : 16 ∣ normForm (a,b,c,d) := by
    rw [← norm_eq,he,map_mul,norm_two]
    exact dvd_mul_right _ _
  obtain ⟨⟨u,rfl⟩,⟨w,rfl⟩,⟨y,rfl⟩,⟨z,rfl⟩⟩ := halves a b c d hn
  refine ⟨(u,w,y,z),mul_left_cancel₀ (show (2:O) ≠ 0 by norm_num) ?_⟩
  rw [← he,ofQuad_def,ofQuad_def]
  push_cast
  ring

lemma remove_twos (x : O) (n : ℕ) (h : ∃ v, ofQuad v = 2^n*x) :
    ∃ v, ofQuad v = x := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    apply ih
    apply halve
    rwa [pow_succ',mul_assoc] at h

lemma of_adjoin {x : K} (h : x ∈ Algebra.adjoin ℤ ({t} : Set K)) :
    ∃ v, algebraMap O K (ofQuad v) = x := by
  refine Algebra.adjoin_induction (p := fun y _ => ∃ v, algebraMap O K (ofQuad v) = y)
    ?_ ?_ ?_ ?_ h
  · intro z hz
    rw [Set.mem_singleton_iff] at hz
    exact ⟨(0,1,0,0),by simp [ofQuad_val,hz]⟩
  · intro r
    exact ⟨(r,0,0,0),by simp [ofQuad_val]⟩
  · rintro _ _ _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u+v,by rw [map_add,map_add]⟩
  · rintro _ _ _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨prod u v,by rw [ofQuad_mul,map_mul]⟩

theorem ofQuad_onto : Function.Surjective ofQuad := by
  intro x
  obtain ⟨v,hv⟩ := of_adjoin (integral_mul x.property)
  apply remove_twos x 8
  refine ⟨v,FaithfulSMul.algebraMap_injective O K ?_⟩
  rw [hv,map_mul,map_pow,map_ofNat,zsmul_eq_mul]
  push_cast
  change 256*(x:K) = 2^8*(x:K)
  ring

def coords : Quad ≃+ O :=
  AddEquiv.ofBijective ofQuad ⟨ofQuad_inj, ofQuad_onto⟩

end Quartic5.Field

namespace Quartic5
open Quartic5.Field

theorem norm_ne {x : Quad} (hx : x ≠ 0) : normForm x ≠ 0 := by
  rw [← norm_eq,Algebra.norm_ne_zero_iff]
  exact fun h ↦ hx (ofQuad_inj (h.trans (map_zero _).symm))

theorem norm_prod (x y : Quad) : normForm (prod x y) = normForm x * normForm y := by
  rw [← norm_eq,ofQuad_mul,map_mul,norm_eq,norm_eq]

theorem inverse_exists {x : Quad} (hx : (normForm x).natAbs = 1) :
    ∃ y, prod y x = one ∧ (normForm y).natAbs = 1 := by
  suffices ∃ y, prod y x = one by
    obtain ⟨y,hy⟩ := this
    have h := congrArg (fun u => (normForm u).natAbs) hy
    exact ⟨y,hy,by simpa [norm_prod,Int.natAbs_mul,hx] using h⟩
  rcases Int.natAbs_eq_iff.mp hx with h|h
  · exact ⟨inverseNumerator x, by rw [inv_num,h]; rfl⟩
  · refine ⟨prod (-one) (inverseNumerator x), ?_⟩
    rw [prod_assoc,inv_num,h]
    decide

theorem InOrder.inv {x y : Quad} (hx : InOrder x) (hn : (normForm x).natAbs = 1)
    (h : prod y x = one) : InOrder y := by
  have hi := hx.adj
  have heq {v : Quad} (hv : prod v x = one) : y = v := by
    rw [← one_prod y,← hv,prod_comm v,prod_assoc,prod_comm v y,
      ← prod_assoc,prod_comm x y,h,one_prod]
  rcases Int.natAbs_eq_iff.mp hn with hn|hn
  · rwa [heq (v:=inverseNumerator x) (by rw [inv_num,hn]; rfl)]
  · have h' : prod (prod (-one) (inverseNumerator x)) x = one := by
      rw [prod_assoc,inv_num,hn]
      decide
    rw [heq h']
    exact InOrder.mul (InOrder.neg (show InOrder one from ⟨⟨0,rfl⟩,⟨0,rfl⟩⟩)) hi

lemma prod_good {u x : Quad} (hu : (normForm u).natAbs = 1)
    (hx : good x) : good (prod u x) := by
  simpa [good,norm_prod,Int.natAbs_mul,hu] using hx

theorem hit_of_edge {u x y z : Quad} (hu : (normForm u).natAbs = 1)
    (hx : good x) (hy : good y) (ho : InOrder u) (hx' : InOrder x) (hy' : InOrder y)
    (hd : x-y=prod u z) : Hit z := by
  obtain ⟨v,hv,hn⟩ := inverse_exists hu
  have hv' := ho.inv hu hv
  refine ⟨prod v x, -(prod v y), prod_good hn hx,
    (good_neg _).mpr (prod_good hn hy), hv'.mul hx', (hv'.mul hy').neg, ?_⟩
  rw [← sub_eq_add_neg, ← prod_sub, hd, ← prod_assoc, hv, one_prod]

end Quartic5
end
