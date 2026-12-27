import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BoxCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from FieldSupply in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

open NumberField Finset CMGold Filter MaynardClassOrbit MaynardMixedModes
open scoped Classical nonZeroDivisors Topology
noncomputable section

namespace NineCM.Supply
open NineCM.Field

def direction (v : Triple) := normDir (emb (ofTriple v))
def principal (v : Triple) : Ideal O := spanI (ofTriple v)
def associate (I : Ideal O) (u : Oˣ) := coords.symm (gen I * (u:O))

lemma principal_abs (v : Triple) : (principal v).absNorm = nval v := by
  rw [principal,absNorm_spanI,nrm_eq]

lemma of_associate (I : Ideal O) (u : Oˣ) :
    ofTriple (associate I u) = gen I * (u:O) := coords.apply_symm_apply _

lemma principal_assoc (I : Ideal O) (u : Oˣ) : principal (associate I u) = I := by
  rw [principal,spanI_eq_iff_exists_unit]
  exact ⟨u,of_associate I u⟩

lemma assoc_inj (I : Ideal O) (h : I ≠ 0) : Function.Injective (associate I) := by
  intro u v huv
  have hh := congrArg ofTriple huv
  rw [of_associate,of_associate] at hh
  exact Units.ext (mul_left_cancel₀ (gen_ne_zero h) hh)

lemma direction_assoc {I : Ideal O} (hi : I ≠ 0) (u : Oˣ) :
    direction (associate I u) = emb (u:O) * normDir (emb (gen I)) := by
  rw [direction,of_associate,mul_comm,emb_mul,normDir_unit (emb_ne_zero (gen_ne_zero hi))]

/-- Pass from ideal generators and units to a bounded sum of points in the integral basis. -/
lemma sum_associates (S : Finset Triple) (A : Finset (Ideal O)) (f : Triple → ℂ)
    (hn : ∀ I ∈ A, I ≠ 0)
    (hs : ∀ v : Triple, principal v ∈ A → f v ≠ 0 → v ∈ S) :
    (∑ I ∈ A, ∑ᶠ u : Oˣ, f (associate I u)) = ∑ v ∈ S with principal v ∈ A, f v := by
  rw [← sum_fiberwise_of_maps_to (s:=S.filter (fun v => principal v ∈ A))
    (g:=principal) (t:=A) (fun _ h => (mem_filter.mp h).2)]
  refine sum_congr rfl (fun I hi => ?_)
  let B := (S.filter (fun v => principal v ∈ A)).filter (fun v => principal v = I)
  have hin := (assoc_inj I (hn I hi)).injOn (s:=associate I ⁻¹' (B:Set Triple))
  rw [finsum_eq_sum_of_support_subset _ (s:=B.preimage (associate I) hin) ?_]
  · apply Finset.sum_preimage
    intro v hv hbad
    have he := (mem_filter.mp hv).2
    obtain ⟨u,hu⟩ := spanI_eq_iff_exists_unit.mp he
    exact (hbad ⟨u,ofTriple_inj ((of_associate _ _).trans hu.symm)⟩).elim
  · intro u hu
    rw [mem_coe,mem_preimage]
    have he : principal (associate I u) ∈ A := by rwa [principal_assoc]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs _ he hu,he⟩,principal_assoc _ _⟩

lemma principal_window {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (v : Triple) :
    principal v ∈ classWindow 1 X Y ↔ X < mass v ∧ mass v ≤ Y := by
  rw [mem_classWindow hx hy, principal_abs]
  refine and_iff_right ?_
  rw [map_one,inv_one]
  by_cases h : principal v = 0
  · simp [idealClass,h]
  rw [idealClass_eq h,ClassGroup.mk0_eq_one_iff]
  exact inferInstance

lemma generated : HasGenerators (1 : (Ideal O)⁰) gen := by
  intro I _ _
  change I * 1 = spanI (gen I)
  rw [mul_one,spanI_gen]

def weightConstant (m : ℕ) := (dedekindZeta_residue K)⁻¹ / (phiK m:ℝ)

lemma quot_finite {m : ℕ} (hm : 0 < m) : Finite (O ⧸ modulus m) :=
  (Ideal.finiteQuotientOfFreeOfNeBot (modulus m) (modulus_ne hm))

lemma weightConstant_pos {m : ℕ} (hm : 0 < m) : 0 < weightConstant m := by
  have := quot_finite hm
  have hp : 0 < phiK m := Nat.card_pos
  exact div_pos (inv_pos.mpr (dedekindZeta_residue_pos K)) (by positivity)

def window (R X Y : ℝ) : Finset Triple := (box3 R).filter fun v => X < mass v ∧ mass v ≤ Y
def primeWindow (m : ℕ) (a : Triple) (R X Y : ℝ) :=
  (window R X Y).filter fun v => good v ∧ congruent m v a

lemma window_mem {v : Triple} {R X Y : ℝ} :
    v ∈ window R X Y ↔ ‖v‖ ≤ R ∧ X < mass v ∧ mass v ≤ Y := by
  rw [window,mem_filter,box_mem]

lemma primeWindow_mem {m : ℕ} {a v : Triple} {R X Y : ℝ} :
    v ∈ primeWindow m a R X Y ↔ (‖v‖ ≤ R ∧ X < mass v ∧ mass v ≤ Y) ∧
      good v ∧ congruent m v a := by
  rw [primeWindow,mem_filter,window_mem]

lemma window_nonzero {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (I : Ideal O) (hi : I ∈ classWindow 1 X Y) : I ≠ 0 := by
  intro h
  have h' := (mem_classWindow hx hy |>.mp hi).2.1
  simp [h,hx.not_gt] at h'

def archCast (F : Arch K → ℝ) := fun x => (F x:ℂ)

lemma estimate_rewrite {m : ℕ} {a : Triple} {R X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    {u : (O ⧸ modulus m)ˣ}
    (hu : u.val = Ideal.Quotient.mk (modulus m) (ofTriple a))
    {F : Arch K → ℝ} (hs : ∀ v, X < mass v → mass v ≤ Y → F (direction v) ≠ 0 → ‖v‖ ≤ R) :
    (∑ I ∈ classWindow 1 X Y with I.absNorm.Prime, orbitResidue u (archCast F) (gen I)) -
      primeFactor (modulus m) * ∑ I ∈ classWindow 1 X Y,
        orbitSum (archCast F) (gen I)/(Real.log I.absNorm:ℂ) =
    (((∑ v ∈ primeWindow m a R X Y, F (direction v)) -
      weightConstant m * ∑ v ∈ window R X Y, F (direction v)/Real.log (mass v) : ℝ):ℂ) := by
  let A := classWindow (1 : (Ideal O)⁰) X Y
  let p := fun v => if good v ∧ congruent m v a then (F (direction v):ℂ) else 0
  let q := fun v => ((F (direction v)/Real.log (mass v):ℝ):ℂ)
  have hwin (v : Triple) : principal v ∈ A ↔ X < mass v ∧ mass v ≤ Y :=
    principal_window hx hy v
  have hs' (v : Triple) (hv : principal v ∈ A) (h : F (direction v) ≠ 0) :
      v ∈ box3 R := box_mem.mpr (hs _ ((hwin v).mp hv).1 ((hwin v).mp hv).2 h)
  have hp : (∑ I ∈ A with I.absNorm.Prime, orbitResidue u (archCast F) (gen I)) =
      ∑ I ∈ A, ∑ᶠ j : Oˣ, p (associate I j) := by
    rw [sum_filter]
    refine sum_congr rfl (fun I hi => ?_)
    have hI := window_nonzero hx hy I hi
    by_cases hpr : I.absNorm.Prime
    · rw [ite_eq_left hpr,orbitResidue]
      apply finsum_congr
      intro j
      have hgv : good (associate I j) := by
        change (nval _).Prime
        rwa [← principal_abs,principal_assoc]
      simp only [p,hgv,true_and,←mod_eq,of_associate,hu,direction_assoc hI,archCast]
    · rw [ite_eq_right hpr]
      have hh (j : Oˣ) : ¬ good (associate I j) := by
        change ¬ (nval _).Prime
        rwa [← principal_abs,principal_assoc]
      simp [p,hh]
  have hq : (∑ I ∈ A, orbitSum (archCast F) (gen I)/(Real.log I.absNorm:ℂ)) =
      ∑ I ∈ A, ∑ᶠ j : Oˣ, q (associate I j) := by
    refine sum_congr rfl (fun I hi => ?_)
    have hI := window_nonzero hx hy I hi
    rw [orbitSum,div_eq_mul_inv,finsum_mul]
    apply finsum_congr
    intro j
    simp only [q,mass,←principal_abs,principal_assoc,direction_assoc hI,archCast,
      div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
  have he : ((box3 R).filter fun v => principal v ∈ A) = window R X Y := by
    ext v
    rw [mem_filter,hwin,window,mem_filter]
  rw [hp,hq,sum_associates (box3 R) A p (window_nonzero hx hy) ?_,
    sum_associates (box3 R) A q (window_nonzero hx hy) ?_,he]
  · rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_sum,primeWindow,
      sum_filter]
    simp only [p,q,primeFactor,weightConstant,phiK,Complex.ofReal_div,Complex.ofReal_natCast]
  · intro v hv h
    apply hs' v hv
    intro hz
    simp [q,hz] at h
  · intro v hv h
    apply hs' v hv
    intro hz
    simp [p,hz] at h


def Accurate (m B : ℕ) : Prop :=
  ∀ (a : Triple), Nat.Coprime (nval a) m → ∀ X Y R : ℝ, (B:ℝ) ≤ X → X ≤ Y →
    ∀ F : Arch K → ℝ, ShellWeight (archCast F) ((Real.log B)^4) →
    (∀ v, X < mass v → mass v ≤ Y → F (direction v) ≠ 0 → ‖v‖ ≤ R) →
    |(∑ v ∈ primeWindow m a R X Y, F (direction v)) -
      weightConstant m * ∑ v ∈ window R X Y, F (direction v)/Real.log (mass v)| ≤
      Y / (Real.log B)^2

theorem accurate_eventually {m : ℕ} (hm : 0 < m) : ∀ᶠ B in atTop, Accurate m B := by
  have hp := prime_orbit_window K 1 (by norm_num) 2 4 (by norm_num) (by norm_num)
  have ht := (tendsto_pow_atTop (n:=4) (by decide : 4≠0)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hp, ht.eventually_ge_atTop (modulus m).absNorm] with B hb hd
  intro a ha X Y R hx hy F hF hs
  obtain ⟨u,hu⟩ := isUnit_residue ha
  have h := hb X Y (by simpa using hx) hy (modulus m) (modulus_ne hm) (by simpa using hd)
    (J:=1) (show IsCoprime (1:Ideal O) _ from isCoprime_one_left) generated u (archCast F) (by simpa using hF)
  have hx' := (Nat.cast_nonneg B).trans hx
  have hy' := hx'.trans hy
  rw [estimate_rewrite hx' hy' hu hs,Complex.norm_real,Real.norm_eq_abs] at h
  simpa using h

end NineCM.Supply

end
end
