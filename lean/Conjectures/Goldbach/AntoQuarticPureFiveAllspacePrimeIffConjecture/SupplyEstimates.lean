import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.BasisGeometry
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).
section

open NumberField Finset CMGold Filter MaynardClassOrbit MaynardMixedModes
open scoped Classical nonZeroDivisors Topology
noncomputable section

namespace Quartic5.Supply
open Quartic5.Field

def direction (v : Quad) := normDir (emb (ofQuad v))
def principal (v : Quad) : Ideal O := spanI (ofQuad v)
/-- Only principal ideals appear in the orbit windows. This avoids any
class number restriction on the field. -/
def repGen : Ideal O → O := Classical.choose (exists_generators (1 : (Ideal O)⁰))

lemma generated : HasGenerators (1 : (Ideal O)⁰) repGen :=
  Classical.choose_spec (exists_generators (1 : (Ideal O)⁰))

def Represented (I : Ideal O) : Prop := I ≠ 0 ∧ spanI (repGen I) = I

lemma Represented.nz {I : Ideal O} (h : Represented I) : repGen I ≠ 0 := by
  intro e
  exact h.1 (h.2.symm.trans (spanI_eq_zero.mpr e))

lemma Represented.units {I : Ideal O} (h : Represented I) {x : O} :
    spanI x = I ↔ ∃ u : Oˣ, x = repGen I * (u : O) := by
  constructor
  · intro he
    obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp (h.2.trans he.symm)
    exact ⟨u, hu.symm⟩
  · rintro ⟨u, rfl⟩
    exact (Ideal.span_singleton_eq_span_singleton.mpr
      (show Associated (repGen I) (repGen I * (u : O)) from ⟨u,rfl⟩)).symm.trans h.2

def associate (I : Ideal O) (u : Oˣ) := coords.symm (repGen I * (u:O))

lemma principal_abs (v : Quad) : (principal v).absNorm = nval v := by
  rw [principal,absNorm_spanI,nrm_eq]

lemma of_associate (I : Ideal O) (u : Oˣ) :
    ofQuad (associate I u) = repGen I * (u:O) := coords.apply_symm_apply _

lemma principal_assoc {I : Ideal O} (h : Represented I) (u : Oˣ) : principal (associate I u) = I := by
  rw [principal,h.units]
  exact ⟨u,of_associate I u⟩

lemma assoc_inj (I : Ideal O) (h : Represented I) : Function.Injective (associate I) := by
  intro u v huv
  have hh := congrArg ofQuad huv
  rw [of_associate,of_associate] at hh
  exact Units.ext (mul_left_cancel₀ h.nz hh)

lemma direction_assoc {I : Ideal O} (hi : Represented I) (u : Oˣ) :
    direction (associate I u) = emb (u:O) * normDir (emb (repGen I)) := by
  rw [direction,of_associate,mul_comm,emb_mul,normDir_unit (emb_ne_zero hi.nz)]

/-- Pass from ideal generators and units to a bounded sum of points in the integral basis. -/
lemma sum_associates (S : Finset Quad) (A : Finset (Ideal O)) (f : Quad → ℂ)
    (hn : ∀ I ∈ A, Represented I)
    (hs : ∀ v : Quad, principal v ∈ A → f v ≠ 0 → v ∈ S) :
    (∑ I ∈ A, ∑ᶠ u : Oˣ, f (associate I u)) = ∑ v ∈ S with principal v ∈ A, f v := by
  rw [← sum_fiberwise_of_maps_to (s:=S.filter (fun v => principal v ∈ A))
    (g:=principal) (t:=A) (fun _ h => (mem_filter.mp h).2)]
  refine sum_congr rfl (fun I hi => ?_)
  let B := (S.filter (fun v => principal v ∈ A)).filter (fun v => principal v = I)
  have hin := (assoc_inj I (hn I hi)).injOn (s:=associate I ⁻¹' (B:Set Quad))
  rw [finsum_eq_sum_of_support_subset _ (s:=B.preimage (associate I) hin) ?_]
  · apply Finset.sum_preimage
    intro v hv hbad
    have he := (mem_filter.mp hv).2
    obtain ⟨u,hu⟩ := (hn I hi).units.mp he
    exact (hbad ⟨u,ofQuad_inj ((of_associate _ _).trans hu.symm)⟩).elim
  · intro u hu
    rw [mem_coe,mem_preimage]
    have he : principal (associate I u) ∈ A := by rwa [principal_assoc (hn I hi)]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hs _ he hu,he⟩,principal_assoc (hn I hi) _⟩

lemma principal_window {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) (v : Quad) :
    principal v ∈ classWindow 1 X Y ↔ X < mass v ∧ mass v ≤ Y := by
  rw [mem_classWindow hx hy, principal_abs]
  refine and_iff_right ?_
  rw [map_one,inv_one]
  by_cases h : principal v = 0
  · simp [idealClass,h]
  rw [idealClass_eq h,ClassGroup.mk0_eq_one_iff]
  exact ⟨ofQuad v,rfl⟩

def weightConstant (m : Level) := (dedekindZeta_residue K)⁻¹ / (phiK m:ℝ)

lemma quot_finite {m : Level} (hm : 0 < m) : Finite (O ⧸ modulus m) :=
  (Ideal.finiteQuotientOfFreeOfNeBot (modulus m) (modulus_ne hm))

lemma weightConstant_pos {m : Level} (hm : 0 < m) : 0 < weightConstant m := by
  have := quot_finite hm
  have hp : 0 < phiK m := Nat.card_pos
  exact div_pos (inv_pos.mpr (dedekindZeta_residue_pos K)) (by positivity)

def window (R X Y : ℝ) : Finset Quad := (box4 R).filter fun v => X < mass v ∧ mass v ≤ Y
def primeWindow (m : Level) (a : Quad) (R X Y : ℝ) :=
  (window R X Y).filter fun v => good v ∧ congruent m v a

lemma window_mem {v : Quad} {R X Y : ℝ} :
    v ∈ window R X Y ↔ ‖v‖ ≤ R ∧ X < mass v ∧ mass v ≤ Y := by
  rw [window,mem_filter,box_mem]

lemma primeWindow_mem {m : Level} {a v : Quad} {R X Y : ℝ} :
    v ∈ primeWindow m a R X Y ↔ (‖v‖ ≤ R ∧ X < mass v ∧ mass v ≤ Y) ∧
      good v ∧ congruent m v a := by
  rw [primeWindow,mem_filter,window_mem]

lemma window_represented {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (I : Ideal O) (hi : I ∈ classWindow 1 X Y) : Represented I := by
  obtain ⟨hc,hp,_⟩ := (mem_classWindow hx hy).mp hi
  have hI : I ≠ 0 := by
    intro h
    simp [h,hx.not_gt] at hp
  have he := generated I hI hc
  change I * 1 = spanI (repGen I) at he
  exact ⟨hI, by rwa [mul_one,eq_comm] at he⟩

def archCast (F : Arch K → ℝ) := fun x => (F x:ℂ)

lemma estimate_rewrite {m : Level} {a : Quad} {R X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    {u : (O ⧸ modulus m)ˣ}
    (hu : u.val = Ideal.Quotient.mk (modulus m) (ofQuad a))
    {F : Arch K → ℝ} (hs : ∀ v, X < mass v → mass v ≤ Y → F (direction v) ≠ 0 → ‖v‖ ≤ R) :
    (∑ I ∈ classWindow 1 X Y with I.absNorm.Prime, orbitResidue u (archCast F) (repGen I)) -
      primeFactor (modulus m) * ∑ I ∈ classWindow 1 X Y,
        orbitSum (archCast F) (repGen I)/(Real.log I.absNorm:ℂ) =
    (((∑ v ∈ primeWindow m a R X Y, F (direction v)) -
      weightConstant m * ∑ v ∈ window R X Y, F (direction v)/Real.log (mass v) : ℝ):ℂ) := by
  let A := classWindow (1 : (Ideal O)⁰) X Y
  let p := fun v => if good v ∧ congruent m v a then (F (direction v):ℂ) else 0
  let q := fun v => ((F (direction v)/Real.log (mass v):ℝ):ℂ)
  have hwin (v : Quad) : principal v ∈ A ↔ X < mass v ∧ mass v ≤ Y :=
    principal_window hx hy v
  have hs' (v : Quad) (hv : principal v ∈ A) (h : F (direction v) ≠ 0) :
      v ∈ box4 R := box_mem.mpr (hs _ ((hwin v).mp hv).1 ((hwin v).mp hv).2 h)
  have hp : (∑ I ∈ A with I.absNorm.Prime, orbitResidue u (archCast F) (repGen I)) =
      ∑ I ∈ A, ∑ᶠ j : Oˣ, p (associate I j) := by
    rw [sum_filter]
    refine sum_congr rfl (fun I hi => ?_)
    have hI := window_represented hx hy I hi
    by_cases hpr : I.absNorm.Prime
    · rw [ite_eq_left hpr,orbitResidue]
      apply finsum_congr
      intro j
      have hgv : good (associate I j) := by
        change (nval _).Prime
        rwa [← principal_abs,principal_assoc hI]
      simp only [p,hgv,true_and,←mod_eq,of_associate,hu,direction_assoc hI,archCast]
    · rw [ite_eq_right hpr]
      have hh (j : Oˣ) : ¬ good (associate I j) := by
        change ¬ (nval _).Prime
        rwa [← principal_abs,principal_assoc hI]
      simp [p,hh]
  have hq : (∑ I ∈ A, orbitSum (archCast F) (repGen I)/(Real.log I.absNorm:ℂ)) =
      ∑ I ∈ A, ∑ᶠ j : Oˣ, q (associate I j) := by
    refine sum_congr rfl (fun I hi => ?_)
    have hI := window_represented hx hy I hi
    rw [orbitSum,div_eq_mul_inv,finsum_mul]
    apply finsum_congr
    intro j
    simp only [q,mass,←principal_abs,principal_assoc hI,direction_assoc hI,archCast,
      div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_inv]
  have he : ((box4 R).filter fun v => principal v ∈ A) = window R X Y := by
    ext v
    rw [mem_filter,hwin,window,mem_filter]
  rw [hp,hq,sum_associates (box4 R) A p (window_represented hx hy) ?_,
    sum_associates (box4 R) A q (window_represented hx hy) ?_,he]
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


def Accurate (m : Level) (B : ℕ) : Prop :=
  ∀ (a : Quad), admissible m a → ∀ X Y R : ℝ, (B:ℝ) ≤ X → X ≤ Y →
    ∀ F : Arch K → ℝ, ShellWeight (archCast F) ((Real.log B)^4) →
    (∀ v, X < mass v → mass v ≤ Y → F (direction v) ≠ 0 → ‖v‖ ≤ R) →
    |(∑ v ∈ primeWindow m a R X Y, F (direction v)) -
      weightConstant m * ∑ v ∈ window R X Y, F (direction v)/Real.log (mass v)| ≤
      Y / (Real.log B)^2

theorem accurate_eventually {m : Level} (hm : 0 < m) : ∀ᶠ B in atTop, Accurate m B := by
  have hp := prime_orbit_window K 1 (by norm_num) 2 4 (by norm_num) (by norm_num)
  have ht := (tendsto_pow_atTop (n:=4) (by decide : 4≠0)).comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hp, ht.eventually_ge_atTop (modulus m).absNorm] with B hb hd
  intro a ha X Y R hx hy F hF hs
  obtain ⟨u,hu⟩ := show IsUnit _ from ha
  have h := hb X Y (by simpa using hx) hy (modulus m) (modulus_ne hm) (by simpa using hd)
    (J:=1) (show IsCoprime (1:Ideal O) _ from isCoprime_one_left) generated u (archCast F) (by simpa using hF)
  have hx' := (Nat.cast_nonneg B).trans hx
  have hy' := hx'.trans hy
  rw [estimate_rewrite hx' hy' hu hs,Complex.norm_real,Real.norm_eq_abs] at h
  simpa using h

end Quartic5.Supply

end
end

section

open NumberField Finset CMGold Filter MaynardClassOrbit MaynardMixedModes
open scoped Classical nonZeroDivisors Topology
noncomputable section

namespace Quartic5.Supply
open Quartic5.Field

/-!
The direction cutoffs use the distance to the normalized points of an
inner cube. This is a coordinate version of the shell idea in
Maynard2020IncompleteNormFormsAsymptotic4k.GridShell by sudaoer
(f4ef75465d2f098184841c6659f81293635ed421, Apache 2.0).
-/

private lemma smooth_cut {T : ℝ} (hT : 1 ≤ T) (S : Set (Arch K))
    (hs : ∀ y ∈ S, ‖y‖ + 1 ≤ T) :
    ∃ F : Arch K → ℝ, ShellWeight (archCast F) T ∧ (∀ x, F x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ x ∈ S, F x = 1) ∧ (∀ x, F x ≠ 0 → ∃ y ∈ S, ‖x-y‖ < 1/T) := by
  have hp := zero_lt_one.trans_le hT
  rcases S.eq_empty_or_nonempty with h|h
  · subst S
    refine ⟨fun _ => 0,⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> simp [archCast,hp.le]
    exact fun x y => mul_nonneg hp.le (norm_nonneg _)
  let F := fun z => max (1-T*Metric.infDist z S) 0
  have hn x : F x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_max_right _ _,max_le (sub_le_self _ (mul_nonneg hp.le Metric.infDist_nonneg)) zero_le_one⟩
  have ha (x) (hx : F x ≠ 0) : ∃ y ∈ S, ‖x-y‖ < 1/T := by
    have hpos := lt_of_le_of_ne (hn x).1 (Ne.symm hx)

    have hh : Metric.infDist x S < 1/T := by
      rw [lt_div_iff₀ hp,mul_comm]
      exact sub_pos.mp ((lt_max_iff.mp hpos).resolve_right (lt_irrefl _))
    simpa [dist_eq_norm] using (Metric.infDist_lt_iff h).mp hh
  refine ⟨F,⟨?_,?_,?_⟩,hn,?_,ha⟩
  · intro x hx
    suffices F x = 0 by simp [archCast,this]
    by_contra he
    obtain ⟨y,hy,hd⟩ := ha x he
    linarith only [hx,hd,div_le_self zero_le_one hT,hs y hy,norm_sub_norm_le x y]
  · intro x
    rw [archCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn x).1]
    exact (hn x).2.trans hT
  · intro x y
    simp only [archCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    have hd : |Metric.infDist y S - Metric.infDist x S| ≤ ‖x-y‖ := by
      simpa [Real.dist_eq,dist_eq_norm,abs_sub_comm] using
        (Metric.lipschitz_infDist_pt S).dist_le_mul x y
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left hd hp.le
  · intro x hx
    simp [F,Metric.infDist_zero_of_mem hx]

private def rad (v : Quad) : ℝ := (mass v)^(1/(4:ℝ))

private lemma rad_nonneg (v : Quad) : 0 ≤ rad v :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma rad_pow (v : Quad) : rad v^4 = mass v := by
  simpa [rad, one_div] using Real.rpow_inv_natCast_pow (x:=mass v)
    (n:=4) (Nat.cast_nonneg _) (by decide)

private lemma reconstruct {v : Quad} (hv : 0 < mass v) :
    rad v • direction v = emb (ofQuad v) := by
  have hh : ofQuad v ≠ 0 := nrm_eq_zero.not.mp (by
    rw [nrm_eq]; exact Nat.ne_of_gt (Nat.cast_pos.mp hv))
  have hr : 0 < rad v := Real.rpow_pos_of_pos hv _
  rw [direction,normDir_emb hh,deg_eq,rank,nrm_eq,Nat.cast_ofNat]
  exact smul_inv_smul₀ hr.ne' _

private lemma norm_reconstruct {v : Quad} (hv : 0 < mass v) :
    rad v * ‖direction v‖ = ‖emb (ofQuad v)‖ := by
  rw [← norm_smul_of_nonneg (rad_nonneg _), reconstruct hv]

private lemma radii_close {δ X Y : ℝ} (hδ : 0 < δ) (hYX : Y ≤ (1+δ)*X)
    {v w : Quad} (hv : mass v ≤ Y) (hw : X < mass w) :
    rad v ≤ (1+δ)*rad w := by
  have hd := le_add_of_nonneg_right (a:=(1:ℝ)) hδ.le
  apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (mul_nonneg (by positivity) (rad_nonneg _))
  rw [rad_pow,mul_pow,rad_pow]
  refine (hv.trans hYX).trans ?_
  exact (mul_le_mul_of_nonneg_left hw.le (zero_le_one.trans hd)).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hd (by decide : (4:ℕ) ≠ 0)) (Nat.cast_nonneg _))

private lemma arch_close {δ X Y B C : ℝ} (hδ : 0 < δ) (hX : 0 ≤ X)
    (hYX : Y ≤ (1+δ)*X) (hY : Y ≤ (C*B)^4) (hu : 0 ≤ C*B)
    {v w : Quad} (hv : X < mass v ∧ mass v ≤ Y) (hw : X < mass w ∧ mass w ≤ Y)
    (hs : ‖emb (ofQuad w)‖ ≤ C*B) (hd : ‖direction v - direction w‖ ≤ δ) :
    ‖emb (ofQuad v) - emb (ofQuad w)‖ ≤ 2*δ*(C*B) := by
  have hr : rad v ≤ C*B := le_of_pow_le_pow_left₀ (n:=4) (by decide) hu
    ((rad_pow _).le.trans (hv.2.trans hY))
  have hn : |rad v - rad w| ≤ δ * rad w := by
    have h1 := radii_close hδ hYX hv.2 hw.1
    have h2 := radii_close hδ hYX hw.2 hv.1
    rw [abs_sub_le_iff]
    refine ⟨by linarith,?_⟩
    rcases le_total (rad v) (rad w) with h|h
    · linarith only [h2,mul_le_mul_of_nonneg_left h hδ.le]
    linarith only [h,mul_nonneg hδ.le (rad_nonneg w)]
  have he : emb (ofQuad v) - emb (ofQuad w) =
      rad v • (direction v - direction w) + (rad v-rad w) • direction w := by
    rw [smul_sub,sub_smul,reconstruct (hX.trans_lt hv.1),reconstruct (hX.trans_lt hw.1)]
    abel
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_smul_of_nonneg (rad_nonneg _),norm_smul,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul hr hd (norm_nonneg _) hu)
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))).trans ?_
  rw [mul_assoc δ,norm_reconstruct (hX.trans_lt hw.1)]
  linarith only [mul_le_mul_of_nonneg_left hs hδ.le]

structure Geometry (C : ℝ) : Prop where
  ge : 1 ≤ C
  upper : ∀ v : Quad, ‖emb (ofQuad v)‖ ≤ C * ‖v‖
  lower : ∀ v : Quad, ‖v‖ ≤ C * ‖emb (ofQuad v)‖
  massLe : ∀ v : Quad, mass v ≤ (C * ‖v‖)^4

theorem geometry_exists : ∃ C : ℝ, Geometry C := by
  obtain ⟨c,h1,h2,h3,h4⟩ := coordinates_bound
  exact ⟨c,h1,h2,h3,h4⟩

theorem cutoff {C δ X Y B R T u : ℝ} (c : Geometry C)
    (hδ : 0 < δ) (hb : 0 < B) (hu : 0 < u) (hT : C*u+1 ≤ T) (ht : 1/T ≤ δ)
    (hX : (B/u)^4 ≤ X) (hYX : Y ≤ (1+δ)*X) (hY : Y ≤ (C*B)^4) (hR : R ≤ B) :
    ∃ F : Arch K → ℝ, ShellWeight (archCast F) T ∧ (∀ x, F x ∈ Set.Icc (0:ℝ) 1) ∧
      (∀ v ∈ window R X Y, F (direction v) = 1) ∧
      (∀ v, X < mass v → mass v ≤ Y → F (direction v) ≠ 0 → ‖v‖ ≤ R + 2*C^2*δ*B) := by
  have hc := zero_lt_one.trans_le c.ge
  let S := direction '' (↑(window R X Y) : Set Quad)
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hs (z) (hz : z ∈ S) : ‖z‖+1 ≤ T := by
    obtain ⟨v,hv,rfl⟩ := hz
    obtain ⟨hv,hn,_⟩ := window_mem.mp hv
    have hr : B/u ≤ rad v := le_of_pow_le_pow_left₀ (n:=4) (by decide) (rad_nonneg _)
      (hX.trans (hn.le.trans (rad_pow _).ge))
    apply le_trans _ hT
    apply add_le_add_left
    apply le_of_mul_le_mul_left _ (div_pos hb hu)
    rw [show B/u*(C*u)=C*B by field_simp]
    exact (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans
      ((norm_reconstruct (hx.trans hn)).le.trans ((c.upper v).trans
        (mul_le_mul_of_nonneg_left (hv.trans hR) hc.le)))
  obtain ⟨F,hF,h₁,h₂,h₃⟩ := smooth_cut (by linarith [mul_pos hc hu]) S hs
  refine ⟨F,hF,h₁,fun x hx => h₂ _ ⟨x,hx,rfl⟩,?_⟩
  intro x lx ux hfx
  obtain ⟨z,⟨y,hy,rfl⟩,hd⟩ := h₃ _ hfx
  obtain ⟨hy,hw⟩ := window_mem.mp hy
  have ha := arch_close hδ hx.le hYX hY (mul_nonneg hc.le hb.le) ⟨lx,ux⟩ hw
    ((c.upper y).trans (mul_le_mul_of_nonneg_left (hy.trans hR) hc.le)) (hd.le.trans ht)
  have hh := c.lower (x-y)
  rw [map_sub,emb_sub] at hh
  linarith only [hy,norm_sub_norm_le x y,hh,mul_le_mul_of_nonneg_left ha hc.le]

end Quartic5.Supply

end
end

section

open NumberField Finset CMGold Filter MaynardClassOrbit MaynardMixedModes
open scoped Classical nonZeroDivisors Topology
noncomputable section

namespace Quartic5.Supply
open Quartic5.Field

lemma win_sub {X Y R T : ℝ} (h : R ≤ T) : window R X Y ⊆ window T X Y := by
  intro x hx
  obtain ⟨ha,hb⟩ := window_mem.mp hx
  exact window_mem.mpr ⟨ha.trans h,hb⟩

lemma prime_sub {m : Level} {a : Quad} {X Y R T : ℝ} (h : R ≤ T) :
    primeWindow m a R X Y ⊆ primeWindow m a T X Y := by
  intro x hx
  obtain ⟨ha,hb⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨win_sub h ha,hb⟩

def Bracket (m : Level) (a : Quad) (R T L U X Y E : ℝ) : Prop :=
  ((primeWindow m a R X Y).card:ℝ) ≤
      weightConstant m / Real.log L * (window T X Y).card + E ∧
    weightConstant m / Real.log U * (window R X Y).card ≤
      (primeWindow m a T X Y).card + E

lemma one_shell {m : Level} {B : ℕ} {a : Quad} (hm : 0 < m) (ha : admissible m a)
    (hacc : Accurate m B) {R T L U X Y : ℝ} (hRT : R ≤ T)
    (hBL : (B:ℝ) ≤ L) (hL : 1 < L) (hX : L ≤ X) (hXY : X ≤ Y) (hY : Y ≤ U)
    {F : Arch K → ℝ} (hF : ShellWeight (archCast F) ((Real.log B)^4))
    (hf : ∀ x, F x ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ v ∈ window R X Y, F (direction v) = 1)
    (ht : ∀ v, X < mass v → mass v ≤ Y → F (direction v) ≠ 0 → ‖v‖ ≤ T) :
    Bracket m a R T L U X Y (Y / (Real.log B)^2) := by
  have hw := abs_le.mp (hacc a ha X Y T (hBL.trans hX) hXY F hF ht)
  have h₁ : ((primeWindow m a R X Y).card:ℝ) ≤
      ∑ v ∈ primeWindow m a T X Y, F (direction v) := by
    calc
      _ = ∑ v ∈ primeWindow m a R X Y, F (direction v) := by
        rw [sum_congr (s₁:=primeWindow m a R X Y) rfl (g:=fun _ => (1:ℝ))
          (fun v hv => hr v (mem_filter.mp hv).1)]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (prime_sub hRT)
        (fun _ _ _ => (hf _).1)
  have h₂ : (∑ v ∈ primeWindow m a T X Y, F (direction v)) ≤
      (primeWindow m a T X Y).card := by
    simpa using sum_le_sum (s:=primeWindow m a T X Y) (fun v _ => (hf (direction v)).2)
  have hn (v : Quad) (hv : v ∈ window T X Y) : L < mass v :=
    hX.trans_lt (window_mem.mp hv).2.1
  have h₃ : (∑ v ∈ window T X Y, F (direction v)/Real.log (mass v)) ≤
      (window T X Y).card * (1/Real.log L) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum (fun v hv => ?_)
    exact div_le_div₀ zero_le_one (hf _).2 (Real.log_pos hL)
      (Real.log_le_log (zero_lt_one.trans hL) (hn _ hv).le)
  have h₄ : (window R X Y).card * (1/Real.log U) ≤
      ∑ v ∈ window T X Y, F (direction v)/Real.log (mass v) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans (b:=∑ v ∈ window R X Y, F (direction v)/Real.log (mass v)) ?_
      (sum_le_sum_of_subset_of_nonneg (win_sub hRT) ?_)
    · refine sum_le_sum (fun v hv => ?_)
      rw [hr v hv]
      have hl := hL.trans (hn _ (win_sub hRT hv))
      exact one_div_le_one_div_of_le (Real.log_pos hl)
        (Real.log_le_log (zero_lt_one.trans hl) ((window_mem.mp hv).2.2.trans hY))
    · intro v hv _
      exact div_nonneg (hf _).1 (Real.log_nonneg (hL.trans (hn _ hv)).le)
  have hc := weightConstant_pos hm
  have he (r b : ℝ) : weightConstant m / r * b = weightConstant m * (b * (1 / r)) := by ring
  constructor
  · rw [he]
    linarith only [h₁,hw.2,mul_le_mul_of_nonneg_left h₃ hc.le]
  rw [he]
  linarith only [h₂,hw.1,mul_le_mul_of_nonneg_left h₄ hc.le]

lemma window_add {X Y Z : ℝ} (hx : X ≤ Z) (hy : Z ≤ Y) (R : ℝ) :
    ((window R X Y).card:ℝ) = (window R X Z).card + (window R Z Y).card := by
  have h : window R X Y = window R X Z ∪ window R Z Y := by
    ext v
    simp only [window_mem,mem_union]
    grind
  have hd : Disjoint (window R X Z) (window R Z Y) :=
    disjoint_left.mpr fun _ hv hw => ((window_mem.mp hw).2.1.not_ge (window_mem.mp hv).2.2)
  rw [h, card_union_of_disjoint hd, Nat.cast_add]

lemma prime_add {X Y Z : ℝ} (hx : X ≤ Z) (hy : Z ≤ Y) (m : Level) (a : Quad) (R : ℝ) :
    ((primeWindow m a R X Y).card:ℝ) =
      (primeWindow m a R X Z).card + (primeWindow m a R Z Y).card := by
  have h : primeWindow m a R X Y = primeWindow m a R X Z ∪ primeWindow m a R Z Y := by
    ext v
    simp only [primeWindow_mem,mem_union]
    grind
  have hd : Disjoint (primeWindow m a R X Z) (primeWindow m a R Z Y) :=
    disjoint_left.mpr fun _ hv hw =>
      ((primeWindow_mem.mp hw).1.2.1.not_ge (primeWindow_mem.mp hv).1.2.2)
  rw [h, card_union_of_disjoint hd, Nat.cast_add]

variable {m : Level} {a : Quad} {R T L U X Y Z E D : ℝ}

lemma Bracket.weaken (h : Bracket m a R T L U X Y E) (hED : E ≤ D) :
    Bracket m a R T L U X Y D :=
  ⟨h.1.trans (add_le_add_right hED _),h.2.trans (add_le_add_right hED _)⟩

lemma Bracket.append (hx : X ≤ Z) (hy : Z ≤ Y)
    (h₁ : Bracket m a R T L U X Z E) (h₂ : Bracket m a R T L U Z Y D) :
    Bracket m a R T L U X Y (E+D) := by
  rw [Bracket,prime_add hx hy,prime_add hx hy,window_add hx hy,window_add hx hy]
  constructor <;> linarith only [h₁.1,h₂.1,h₁.2,h₂.2]

lemma sum_shells {δ F : ℝ} (hL : 0 < L) (hU : L ≤ U) (hδ : 0 < δ)
    (hh : ∀ X Y, L ≤ X → X ≤ Y → Y ≤ U → Y ≤ (1+δ)*X →
        Bracket m a R T L U X Y (Y/F^2)) :
    Bracket m a R T L U L U ((1+δ)/δ*U/F^2) := by
  have hd : 1 < 1+δ := by linarith
  have hd' := zero_lt_one.trans hd
  have he (Y : ℝ) (hl : L ≤ Y) (hu : Y ≤ U) (hy : Y ≤ (1+δ)*L) :
      Bracket m a R T L U L Y ((1+δ)/δ*Y/F^2) := by
    apply (hh L Y le_rfl hl hu hy).weaken
    exact div_le_div_of_nonneg_right
      (le_mul_of_one_le_left (hL.le.trans hl) ((one_le_div hδ).mpr (by linarith))) (sq_nonneg _)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (U/L) hd
  suffices ∀ Y, L ≤ Y → Y ≤ U → Y ≤ (1+δ)^n*L →
      Bracket m a R T L U L Y ((1+δ)/δ*Y/F^2) from
    this U hU le_rfl ((div_lt_iff₀ hL).mp hn).le
  clear hn
  induction n with
  | zero =>
    intro Y hl hu hy
    rw [pow_zero,one_mul] at hy
    exact he _ hl hu (hy.trans (le_mul_of_one_le_left hL.le hd.le))
  | succ n ih =>
    intro Y hl hu hy
    by_cases h : Y ≤ (1+δ)*L
    · exact he _ hl hu h
    let Z := Y/(1+δ)
    have hz : L ≤ Z := (le_div_iff₀ hd').mpr (by rw [mul_comm]; exact (lt_of_not_ge h).le)
    have hyz : Z ≤ Y := div_le_self (hL.le.trans hl) hd.le
    have h' : Z ≤ (1+δ)^n*L := by
      rw [pow_succ] at hy
      exact (div_le_iff₀ hd').mpr (by linarith)
    have hs : Y = (1+δ)*Z := (mul_div_cancel₀ _ hd'.ne').symm
    have hc := Bracket.append hz hyz (ih Z hz (hyz.trans hu) h') (hh Z Y hz hyz hu hs.le)
    apply hc.weaken
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [show (1+δ)/δ*Z + Y = (1+δ)/δ*Y by unfold Z; field_simp]


def lowerCut (B : ℝ) := (B / (Real.log B)^2)^4
def upperCut (C B : ℝ) := (C * B)^4
def margin (C ε : ℝ) := ε / (2*C^2)
def shellCost (C ε B : ℝ) :=
  (1+margin C ε)/margin C ε * upperCut C B / (Real.log B)^2

structure Ready (m : Level) (B : ℕ) (C ε : ℝ) : Prop where
  large : 1 < (B:ℝ)
  log : 1 ≤ Real.log B
  edge : (B:ℝ) ≤ lowerCut B
  support : C*(Real.log B)^2 + 1 ≤ (Real.log B)^4
  width : 1/(Real.log B)^4 ≤ margin C ε
  accurate : Accurate m B

variable {C ε : ℝ} {B : ℕ}

theorem all_shells (hc : Geometry C) (he : 0 < ε) (hm : 0 < m)
    (hb : Ready m B C ε) (ha : admissible m a)
    (hR : R ≤ B) (hT : R + ε*B ≤ T) :
    Bracket m a R T (lowerCut B) (upperCut C B) (lowerCut B) (upperCut C B)
      (shellCost C ε B) := by
  have hB := zero_lt_one.trans hb.large
  have hl := zero_lt_one.trans_le hb.log
  have hl' := hb.large.trans_le hb.edge
  have hC := zero_lt_one.trans_le hc.ge
  have hx : lowerCut B ≤ upperCut C B := by
    exact pow_le_pow_left₀ (by positivity)
      ((div_le_self hB.le (one_le_pow₀ hb.log)).trans (le_mul_of_one_le_left hB.le hc.ge)) _
  have hd : 0 < margin C ε := div_pos he (by positivity)
  apply sum_shells (zero_lt_one.trans hl') hx hd
  intro X Y hX hXY hY hw
  obtain ⟨F,hF,h₁,h₂,h₃⟩ := cutoff hc hd hB (sq_pos_of_pos hl)
    hb.support hb.width hX hw hY hR
  have hRT := (le_add_of_nonneg_right (a:=R) (mul_nonneg he.le hB.le)).trans hT
  refine one_shell hm ha hb.accurate hRT hb.edge hl' hX hXY hY hF h₁ h₂ ?_
  intro v hv hv' h
  have hs := h₃ v hv hv' h
  rw [margin,mul_div_cancel₀ _ (by positivity : (2:ℝ)*C^2 ≠ 0)] at hs
  exact hs.trans hT

lemma box_partition (hc : Geometry C) (hr : R ≤ (B:ℝ)) :
    ((box4 R).card:ℝ) ≤ (window R (lowerCut B) (upperCut C B)).card +
      (low B (lowerCut B)).card := by
  suffices box4 R ⊆ window R (lowerCut B) (upperCut C B) ∪ low B (lowerCut B) by
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  intro v hv
  have h := (box_mem.mp hv).trans hr
  rcases lt_or_ge (lowerCut B) (mass v) with h₁|h₁
  · have hh := (hc.massLe v).trans (pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hc.ge) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left h (zero_le_one.trans hc.ge)) 4)
    exact mem_union_left _ (mem_filter.mpr ⟨hv,h₁,hh⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨box_mem.mpr h,h₁⟩)

lemma prime_partition (hc : Geometry C) :
    ((countSet m a B).card:ℝ) ≤ (primeWindow m a B (lowerCut B) (upperCut C B)).card +
      (low B (lowerCut B)).card := by
  suffices countSet m a B ⊆ primeWindow m a B (lowerCut B) (upperCut C B) ∪ low B (lowerCut B) by
    exact_mod_cast (card_le_card this).trans (card_union_le _ _)
  intro v hv
  obtain ⟨hv,hp⟩ := mem_filter.mp hv
  rcases lt_or_ge (lowerCut B) (mass v) with h₁|h₁
  · have hh := (hc.massLe v).trans (pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hc.ge) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (box_mem.mp hv) (zero_le_one.trans hc.ge)) 4)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hv,h₁,hh⟩,hp⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hv,h₁⟩)

lemma prime_le_count (m : Level) (a : Quad) (R X Y : ℝ) :
    ((primeWindow m a R X Y).card:ℝ) ≤ (countSet m a R).card := by
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hv,hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_filter.mp hv).1,hp⟩

theorem global_lower (hc : Geometry C) (he : 0 < ε) (hm : 0 < m)
    (hb : Ready m B C ε) (ha : admissible m a) :
    weightConstant m / Real.log (upperCut C B) *
        (((box4 ((1-ε)*B)).card:ℝ) - (low B (lowerCut B)).card) - shellCost C ε B ≤
        (countSet m a B).card := by
  have hB := zero_lt_one.trans hb.large
  have hr : (1-ε)*B ≤ B := by linarith [mul_pos he hB]
  have h := (all_shells hc he hm hb ha hr (T:=B) (by linarith)).2
  have hu : 1 < upperCut C B :=
    one_lt_pow₀ (one_lt_mul_of_le_of_lt hc.ge hb.large) (by decide)
  have hc' := div_pos (weightConstant_pos hm) (Real.log_pos hu)
  linarith only [h,prime_le_count m a B (lowerCut B) (upperCut C B),
    mul_le_mul_of_nonneg_left (box_partition hc hr) hc'.le]

theorem global_upper (hc : Geometry C) (he : 0 < ε) (hm : 0 < m)
    (hb : Ready m B C ε) (ha : admissible m a) :
    ((countSet m a B).card:ℝ) ≤ weightConstant m / Real.log (lowerCut B) *
      (box4 ((1+ε)*B)).card + shellCost C ε B + (low B (lowerCut B)).card := by
  have h := (all_shells hc he hm hb ha (R:=B) le_rfl (T:=(1+ε)*B) (by linarith)).1
  have hx : ((window ((1+ε)*B) (lowerCut B) (upperCut C B)).card:ℝ) ≤
      (box4 ((1+ε)*B)).card := Nat.cast_le.mpr (card_filter_le _ _)
  have hp := div_pos (weightConstant_pos hm) (Real.log_pos (hb.large.trans_le hb.edge))
  exact (prime_partition hc).trans (add_le_add_left
    (h.trans (add_le_add_left (mul_le_mul_of_nonneg_left hx hp.le) _)) _)

end Quartic5.Supply

end
end

section

open NumberField Finset CMGold Filter MaynardClassOrbit MaynardMixedModes
open scoped Classical nonZeroDivisors Topology
noncomputable section

namespace Quartic5.Supply
open Quartic5.Field

open Real

private theorem nat_goes : Tendsto (fun B : ℕ => (B:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

private theorem log_goes : Tendsto (fun B : ℕ => log B) atTop atTop :=
  tendsto_log_atTop.comp nat_goes

theorem lower_log_limit :
    Tendsto (fun B : ℕ => log (lowerCut B)/log B) atTop (𝓝 4) := by
  have hh : Tendsto (fun B : ℕ => log (log B)/log B) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_goes
  have hh' : Tendsto (fun B : ℕ => 4 - 8 * (log (log B)/log B)) atTop (𝓝 (4-8*0)) :=
    tendsto_const_nhds.sub (hh.const_mul _)
  rw [mul_zero,sub_zero] at hh'
  apply hh'.congr'
  filter_upwards [nat_goes.eventually (eventually_gt_atTop 1)] with B hb
  have hp := zero_lt_one.trans hb
  have hl := log_pos hb
  rw [lowerCut, log_pow, log_div hp.ne' (sq_pos_of_pos hl).ne', log_pow]
  push_cast
  field_simp
  ring

theorem upper_log_limit {C : ℝ} (hc : 0 < C) :
    Tendsto (fun B : ℕ => log (upperCut C B)/log B) atTop (𝓝 4) := by
  have hh : Tendsto (fun B : ℕ => log C/log B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_goes
  have hh' : Tendsto (fun B : ℕ => 4 + 4 * (log C/log B)) atTop (𝓝 (4+4*0)) :=
    tendsto_const_nhds.add (hh.const_mul _)
  rw [mul_zero,add_zero] at hh'
  apply hh'.congr'
  filter_upwards [nat_goes.eventually (eventually_gt_atTop 1)] with B hb
  have hl := log_pos hb
  rw [upperCut, log_pow, log_mul hc.ne' (zero_lt_one.trans hb).ne']
  push_cast
  field_simp
  ring

theorem ready_eventually {C ε : ℝ} {m : Level} (hc : Geometry C) (he : 0 < ε)
    (hm : 0 < m) : ∀ᶠ B in atTop, Ready m B C ε := by
  have hd : 0 < margin C ε := by
    have hp := zero_lt_one.trans_le hc.ge
    unfold margin
    positivity
  have hsq := (tendsto_pow_atTop (n:=2) (by decide : 2≠0)).comp log_goes
  have hfo := (tendsto_pow_atTop (n:=4) (by decide : 4≠0)).comp log_goes
  have ht : Tendsto (fun B : ℕ => 1/(log B)^4) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hfo
  filter_upwards [accurate_eventually hm, nat_goes.eventually (eventually_gt_atTop 1),
    log_goes.eventually_ge_atTop 1, hsq.eventually_ge_atTop (C+1),
    (tendsto_order.mp lower_log_limit).1 1 (by norm_num),
    (tendsto_order.mp ht).2 _ hd] with B ha hb h1 h2 h3 h4
  refine ⟨hb,h1,?_,?_,h4.le,ha⟩
  · have hl := zero_lt_one.trans_le h1
    have hp := zero_lt_one.trans hb
    apply (log_le_log_iff hp (by unfold lowerCut; positivity)).mp
    simpa using ((lt_div_iff₀ hl).mp h3).le
  · change C + 1 ≤ log B ^ 2 at h2
    nlinarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg (log B)),one_le_pow₀ h1 (n:=2)]

def boxMass (r : ℝ) (B : ℕ) : ℝ := (box4 (r*B)).card / (B:ℝ)^4
def lowMass (B : ℕ) : ℝ := (low B (lowerCut B)).card / (B:ℝ)^4

theorem boxMass_limit {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (boxMass r) atTop (𝓝 ((2*r)^4)) := by
  have hh : Tendsto (fun B : ℕ => (⌊r*(B:ℝ)⌋₊:ℝ)/B) atTop (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop hr).comp nat_goes
  have ht : Tendsto (fun B : ℕ => (B:ℝ)⁻¹) atTop (𝓝 0) := nat_goes.inv_tendsto_atTop
  have hw := ((hh.const_mul 2).add ht).pow 4
  rw [add_zero] at hw
  apply hw.congr'
  filter_upwards [nat_goes.eventually (eventually_gt_atTop 0)] with B hb
  have hp := mul_nonneg hr hb.le
  rw [boxMass,box_card hp, ← Int.natCast_floor_eq_floor hp, Int.cast_natCast]
  field_simp

theorem low_log_limit :
    Tendsto (fun B : ℕ => lowMass B * log B) atTop (𝓝 0) := by
  have hi : Tendsto (fun B : ℕ => (B:ℝ)⁻¹) atTop (𝓝 0) := nat_goes.inv_tendsto_atTop
  have hj : Tendsto (fun B : ℕ => 2/log B) atTop (𝓝 0) := tendsto_const_nhds.div_atTop log_goes
  have hk : Tendsto (fun B : ℕ => log B/B) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp nat_goes
  have hu := ((((hi.const_add 2).pow 3).const_mul 3).mul (hj.add hk))
  rw [add_zero,add_zero,mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [log_goes.eventually_ge_atTop 0] with B hB
    unfold lowMass
    positivity
  filter_upwards [nat_goes.eventually (eventually_gt_atTop 1)] with B hb
  have hl := log_pos hb
  have hp := zero_lt_one.trans hb
  have hd := low_card hp.le (show 0 ≤ (B:ℝ)/(log B)^2 by positivity)
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hd (pow_nonneg hp.le 4)) hl.le).trans_eq ?_
  field_simp

theorem lowMass_limit : Tendsto lowMass atTop (𝓝 0) := by
  apply (low_log_limit.div_atTop log_goes).congr'
  filter_upwards [log_goes.eventually (eventually_gt_atTop 0)] with B hB
  exact mul_div_cancel_right₀ _ hB.ne'

theorem cost_limit (C ε : ℝ) :
    Tendsto (fun B : ℕ => shellCost C ε B * log B / (B:ℝ)^4) atTop (𝓝 0) := by
  have h : Tendsto (fun B : ℕ => ((1+margin C ε)/margin C ε*C^4)/log B) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_goes
  apply h.congr'
  filter_upwards [nat_goes.eventually (eventually_gt_atTop 1)] with B hb
  have hl := log_pos hb
  have hp := zero_lt_one.trans hb
  rw [shellCost,upperCut,mul_pow]
  field_simp


def scaledCount (m : Level) (a : Quad) (B : ℕ) :=
  ((countSet m a B).card:ℝ) * log B / (B:ℝ)^4

def density := 16 / (4 * dedekindZeta_residue K)

lemma density_pos : 0 < density :=
  div_pos (by norm_num) (mul_pos (by norm_num) (dedekindZeta_residue_pos K))

lemma density_formula (m : Level) :
    density / phiK m = weightConstant m / 4 * (2:ℝ)^4 := by
  unfold density weightConstant
  rw [div_mul_eq_div_div,div_eq_mul_inv (16:ℝ) 4]
  simp only [div_eq_mul_inv]
  ring

private def leftApprox (m : Level) (C ε : ℝ) (B : ℕ) :=
  weightConstant m / (log (upperCut C B)/log B) *
    (boxMass (1-ε) B - lowMass B) - shellCost C ε B * log B / (B:ℝ)^4

private def rightApprox (m : Level) (C ε : ℝ) (B : ℕ) :=
  weightConstant m / (log (lowerCut B)/log B) *
    boxMass (1+ε) B + shellCost C ε B * log B / (B:ℝ)^4 + lowMass B * log B

private theorem approx_bounds {m : Level} {B : ℕ} {C ε : ℝ} (hc : Geometry C) (he : 0 < ε)
    (hm : 0 < m) (hb : Ready m B C ε) {a : Quad} (ha : admissible m a) :
    leftApprox m C ε B ≤ scaledCount m a B ∧ scaledCount m a B ≤ rightApprox m C ε B := by
  have hB := zero_lt_one.trans hb.large
  have hl := log_pos hb.large
  constructor
  · unfold scaledCount
    refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (global_lower hc he hm hb ha) hl.le) (by positivity : (0:ℝ) ≤ (B:ℝ)^4))
    rw [leftApprox,div_div_eq_mul_div,boxMass,lowMass]
    apply le_of_eq
    ring
  · unfold scaledCount
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (global_upper hc he hm hb ha) hl.le) (by positivity : (0:ℝ) ≤ (B:ℝ)^4)) ?_
    rw [rightApprox,div_div_eq_mul_div,boxMass,lowMass]
    apply le_of_eq
    ring

private theorem left_limit (m : Level) {C ε : ℝ} (hc : 0 < C) (he : ε ≤ 1) :
    Tendsto (leftApprox m C ε) atTop (𝓝 (weightConstant m / 4 * (2*(1-ε))^4)) := by
  have ht := ((tendsto_const_nhds (x:=weightConstant m)).div
    (upper_log_limit hc) (by norm_num)).mul ((boxMass_limit (sub_nonneg.mpr he)).sub lowMass_limit)
  simpa only [sub_zero,Pi.div_apply] using! ht.sub (cost_limit C ε)

private theorem right_limit (m : Level) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (rightApprox m C ε) atTop (𝓝 (weightConstant m / 4 * (2*(1+ε))^4)) := by
  have ht := ((tendsto_const_nhds (x:=weightConstant m)).div
    lower_log_limit (by norm_num)).mul (boxMass_limit (show 0 ≤ 1+ε by positivity))
  simpa only [add_zero,Pi.div_apply] using! (ht.add (cost_limit C ε)).add low_log_limit

/-- The prime count in the enlarged integral basis, uniformly over all
invertible residue classes of any one fixed positive integer modulus. -/
theorem uniform_density {m : Level} (hm : 0 < m) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ B : ℕ in atTop, ∀ a : Quad, admissible m a →
      |scaledCount m a B - density / phiK m| < η := by
  obtain ⟨C,hC⟩ := geometry_exists
  have hc := zero_lt_one.trans_le hC.ge
  have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun ε : ℝ => weightConstant m / 4 * (2*(1-ε))^4)
      (𝓝[>] 0) (𝓝 (density / phiK m)) := by
    rw [density_formula]
    simpa using ((((tendsto_const_nhds (x:=(1:ℝ))).sub hi).const_mul 2).pow 4).const_mul
      (weightConstant m / 4)
  have hr : Tendsto (fun ε : ℝ => weightConstant m / 4 * (2*(1+ε))^4)
      (𝓝[>] 0) (𝓝 (density / phiK m)) := by
    rw [density_formula]
    simpa using ((((tendsto_const_nhds (x:=(1:ℝ))).add hi).const_mul 2).pow 4).const_mul
      (weightConstant m / 4)
  have hlo := (tendsto_order.mp hl).1 (density / phiK m - η) (by linarith)
  have hhi := (tendsto_order.mp hr).2 (density / phiK m + η) (by linarith)
  have hup : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,⟨⟨hε,hε'⟩,h₁⟩,h₂⟩ := (((hpos.and hup).and hlo).and hhi).exists
  filter_upwards [ready_eventually hC hε hm, (tendsto_order.mp (left_limit m hc hε')).1 _ h₁,
    (tendsto_order.mp (right_limit m C hε)).2 _ h₂] with B hb hb₁ hb₂
  intro a ha
  obtain ⟨hla,hra⟩ := approx_bounds hC hε hm hb ha
  rw [abs_lt]
  constructor <;> linarith only [hb₁,hb₂,hla,hra]

theorem density_limit {m : Level} (hm : 0 < m) {a : Quad} (ha : admissible m a) :
    Tendsto (scaledCount m a) atTop (𝓝 (density / phiK m)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [uniform_density hm hη] with B hb
  rw [Real.dist_eq]
  exact hb a ha

end Quartic5.Supply

end
end
