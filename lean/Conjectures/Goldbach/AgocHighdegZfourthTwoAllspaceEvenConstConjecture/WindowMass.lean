import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Buckets
import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.CoupledVolume

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from LocalProfile and WindowMass in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the pure quartic ring from LocalProfile in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Continuity on one lift of a small-denominator arc. -/
open scoped Classical
noncomputable section
namespace Qrt2.Semi
open Edge Sparse

open Qrt2.Field Supply

def phaseLevel (Q : ℕ) := 2 * phiScalar Q.factorial

lemma phaseLevel_pos (Q : ℕ) : 0 < phaseLevel Q := by
  let _ : Finite (O ⧸ scalar Q.factorial) :=
    (scalar Q.factorial).finiteQuotientOfFreeOfNeBot (scalar_ne (Nat.factorial_pos Q))
  exact Nat.mul_pos (by decide) Nat.card_pos

lemma phaseLevel_le {Q D : ℕ} (hd : phaseLevel Q ∣ D) :
    modulus D ≤ scalar Q.factorial := by
  have hv : 2 ∣ D := dvd_trans (dvd_mul_right 2 _) hd
  apply (level_le_iff (by omega : D ≠ 1)).mpr
  intro g
  have hu : phiScalar Q.factorial ∣ D := dvd_trans (dvd_mul_left _ _) hd
  obtain ⟨k,hk⟩ := hu
  have he : Orders.residueUnit (scalar Q.factorial) (g^D) = 1 := by
    rw [map_pow,hk,pow_mul]
    have hone : (Orders.residueUnit (scalar Q.factorial) g) ^ phiScalar Q.factorial = 1 :=
      pow_card_eq_one'
    rw [hone,one_pow]
  exact congrArg Units.val he

theorem major_phase {T N Q D : ℕ} [NeZero N] {b : ℝ} {ξ : Freq N} {x y : Triple}
    (hd : phaseLevel Q ∣ D) (hξ : major T b Q ξ) (he : Residue.res D x = Residue.res D y) :
    ‖ξ (reduce N x) - ξ (reduce N y)‖ ≤ 4*((T:ℝ)^b/T)*‖x-y‖ := by
  obtain ⟨ρ,hq,hr⟩ := hξ
  have hu := congrArg (Ideal.Quotient.factor (phaseLevel_le hd)) he
  change Ideal.Quotient.mk (scalar Q.factorial) (ofTriple x) =
    Ideal.Quotient.mk (scalar Q.factorial) (ofTriple y) at hu
  have hh := period_same (ρ:=ρ) (Nat.dvd_factorial (addOrderOf_pos ρ) hq)
    ((Residue.reduce_eq Q.factorial x y).mpr ((scalar_eq _ _ _).mp hu))
  have hz : ρ (reduce N (x-y)) = 1 := by
    rw [map_sub,AddChar.map_sub_eq_div,hh,div_self (ρ.val_isUnit _).ne_zero]
  rw [← diff_norm,← map_sub,mul_right_comm,← hz]
  exact near_eval (by positivity) hr _

end Qrt2.Semi

end
end

section

/-! The mesh-scale phase error on the union of the fixed major arcs. -/
open Finset Filter Real
open scoped Classical BigOperators
noncomputable section
namespace Qrt2.LogGrid
open Edge Supply

private lemma average_arcs {T N Q : ℕ} [NeZero N] {b e C : ℝ}
    (hcard : (#{ξ : Freq N | Sparse.major T b Q ξ}:ℝ) ≤ C * ((N:ℝ)*(T:ℝ)^b/T)^4)
    (f : Freq N → ℂ) (hf : ∀ ξ, Sparse.major T b Q ξ → ‖f ξ‖ ≤ e) :
    (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then ‖f ξ‖^2 else 0) ≤
      C * ((N:ℝ)*(T:ℝ)^b/T)^4 * e^2 / (N:ℝ)^4 := by
  rw [expect_eq_sum_div_card,← sum_filter,card_univ,AddChar.card_eq,
    Residue.grid_card,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hcard (sq_nonneg e))
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun ξ hξ => pow_le_pow_left₀ (norm_nonneg _) (hf ξ (mem_filter.mp hξ).2) 2

private lemma share_le_cube {M T : ℕ} (hm : 0 < M) (ht : 1 ≤ T) :
    share M T ≤ 81 * (T:ℝ)^4 := by
  refine le_trans (div_le_self (volume_pos T).le
    (by exact_mod_cast Supply.period_pos hm : 1 ≤ (Supply.period M:ℝ))) ?_
  have ht' : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  rw [volume,show 81*(T:ℝ)^4 = (3*(T:ℝ))^4 by ring]
  exact pow_le_pow_left₀ (by positivity) (by linarith) 4

theorem arc_error {b : ℝ} (hb : 0 < b) (hb' : b ≤ 0.0000001) (C r : ℝ)
    (Q M : ℕ) (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T < N → T.factorial ∣ N →
      ∀ f : Freq N → ℂ,
      (∀ ξ, Sparse.major T b Q ξ → ‖f ξ‖ ≤ C*((T:ℝ)^b * step T r)) →
      share M T * (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then ‖f ξ‖^2 else 0) ≤ 0.0001 := by
  obtain ⟨A,hA,hcard⟩ := Sparse.major_card Q b hb
  filter_upwards [hcard,step_major hb' r (81*A*C^2) (by norm_num : (0:ℝ)<0.0001),
    eventually_ge_atTop 1] with T hc hs ht
  intro N _ hN hd f hf
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have hn' : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hu := average_arcs (hc N hN hd) f hf
  refine le_trans (mul_le_mul (share_le_cube hm ht) hu
    (expect_nonneg fun _ _ => by split <;> positivity) (by positivity)) ?_
  refine le_trans (le_of_eq ?_) hs
  field_simp

end Qrt2.LogGrid

end
end


-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the pure quartic ring from WindowMass in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! A coupling in the logarithmic coordinates controls every fixed-denominator arc. -/

noncomputable section
namespace Qrt2.LogGrid
open Semi Edge Finset Supply Real
open scoped Classical BigOperators

variable {v : Space} {t r δ A B b : ℝ} {D T N Q : ℕ}
    {u w : Residue.Ring D} {x y z : Triple} {p q j : Digits}

private def scale : ℝ := evLipschitz.choose

private lemma scale_pos : 0 < scale := zero_lt_one.trans_le evLipschitz.choose_spec.1

private lemma chart_error (hr : tiny r) {s a : Space}
    (h : ‖s-a‖ ≤ 2*δ) (hd : δ ≤ r) (v : Space) :
    ‖chart v s - chart v a‖ ≤ 4*scale^3*δ*‖chart v a‖ := by
  have hp := scale_pos
  have hf : ∀ x, ‖Semi.ev x‖ ≤ scale*‖x‖ := evLipschitz.choose_spec.2.1
  have hg : ∀ x, ‖Semi.ev.symm x‖ ≤ scale*‖x‖ := evLipschitz.choose_spec.2.2
  have hδ : 0 ≤ δ := by linarith only [h,norm_nonneg (s-a)]
  have hu := hr.close (s-a) (h.trans (by linarith only [hr.pos,hd]))
  rw [ev_pilot] at hu
  have hn : ‖expA (Semi.ev (s-a)) - 1‖ ≤ 2 * (scale * (2*δ)) := by
    refine norm_bound fun i => ?_
    have hq := (place_norm (Semi.ev (s-a)) i).trans ((hf _).trans
      (mul_le_mul_of_nonneg_left h hp.le))
    by_cases hi : ‖place (Semi.ev (s-a)) i‖ ≤ 1
    · rw [place_sub,place_exp,place_one]
      exact (Complex.norm_exp_sub_one_le hi).trans (mul_le_mul_of_nonneg_left hq (by norm_num))
    exact (place_norm _ i).trans (hu.le.trans (by linarith))
  have he : Semi.ev (chart v s - chart v a) = Semi.ev (chart v a) * (expA (Semi.ev (s-a)) - 1) := by
    have h₁ : chart v s = times (chart v a) (pilot (s-a)) :=
      (congrArg (chart v) (add_sub_cancel a s).symm).trans (chart_add ..)
    rw [map_sub,h₁,ev_times,ev_pilot,mul_sub,mul_one]
  have h₀ := hg (Semi.ev (chart v s - chart v a))
  rw [Semi.ev.symm_apply_apply,he] at h₀
  refine h₀.trans ((mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans
    (mul_le_mul (hf _) hn (norm_nonneg _) (by positivity))) hp.le).trans_eq ?_)
  ring

def phaseCost (_ht : Fejer.Root t) (_r : ℝ) : ℝ := 16*scale^3

lemma phase_nn (ht : Fejer.Root t) (r : ℝ) : 0 ≤ phaseCost ht r := by
  unfold phaseCost
  positivity [scale_pos]

variable [NeZero N]

theorem phase_control (ht : Fejer.Root t) (hr : tiny r) (hv : solid v)
    (hA : 0 < A) (hB : 0 < B) (hP : A*B = T) (hj : j ∈ digits 2)
    (hx : x ∈ bins t A u unity (step T r) p) (hy : y ∈ bins t B w v (step T r) q)
    (hz : z ∈ bucket t r v T (u*w) (j+p+q)) (hZ : ‖z‖ ≤ (T:ℝ))
    (hq : phaseLevel Q ∣ D) {ξ : Freq N} (hξ : Sparse.major T b Q ξ) :
    ‖ξ (reduce N z) - ξ (reduce N (prod x y))‖ ≤ phaseCost ht r * ((T:ℝ)^b * step T r) := by
  have hT : 0 < (T:ℝ) := hP ▸ mul_pos hA hB
  obtain ⟨hx,_,hx'⟩ := (mem_primes ht
    (cell_bounded (solid_corner solid_one _ _) _) hA).mp hx
  obtain ⟨hy,_,hy'⟩ := (mem_primes ht
    (cell_bounded (solid_corner hv _ _) _) hB).mp hy
  obtain ⟨hz,hz'⟩ := (mem_bucket ht hv (by exact_mod_cast hT)).mp hz
  have hd := step_pos T hr.pos
  obtain ⟨s,a,hs,ha,hsa,_⟩ := slab_coupled hd hj hx hy hz
  rw [prod_scale,hP] at hs
  have he := chart_error hr hsa (step_bound T hr.pos.le) v
  rw [← hs,← ha,← smul_sub,← emb_sub,emb,norm_smul_of_nonneg (inv_nonneg.mpr hT.le),
    norm_smul_of_nonneg (inv_nonneg.mpr hT.le),norm_coeff,norm_coeff,norm_sub_rev (prod x y) z] at he
  have hdist : ‖z - prod x y‖ ≤ 4*scale^3*step T r * T := by
    have h₁ : ‖z - prod x y‖ ≤ 4*scale^3*step T r * ‖z‖ := by
      have hh := he
      apply le_of_mul_le_mul_left _ (inv_pos.mpr hT)
      linarith only [hh]
    exact h₁.trans (mul_le_mul_of_nonneg_left hZ (by positivity [scale_pos]))
  have hres : Residue.res D z = Residue.res D (prod x y) := by
    rw [Residue.res_mul,hx',hy',hz']
  refine (major_phase hq hξ hres).trans ((mul_le_mul_of_nonneg_left hdist
    (by positivity)).trans_eq ?_)
  unfold phaseCost
  field_simp
  ring

end Qrt2.LogGrid

end
end

section

/-! Coupling a perturbed finite sum with averages over two partitions.
Empty pieces carry zero weight. -/

noncomputable section
namespace Qrt2.LogGrid
open Finset
open scoped Classical BigOperators

variable {α β : Type*} {S : Finset α} {U : Finset β} {ε : ℝ} {n m l : ℕ} [NeZero n]

lemma mean_close (he : S.Nonempty) (f : α → ℂ) (z : ℂ)
    (h : ∀ x ∈ S, ‖f x - z‖ ≤ ε) : ‖(𝔼 x ∈ S, f x) - z‖ ≤ ε := by
  have hu := (Qrt2.Fejer.norm_expect_le_avg S (fun x => f x - z)).trans (expect_le he h)
  simpa only [expect_sub_distrib,expect_const he] using hu

lemma hist_close {F : Digits → Finset α}
    (hs : Parts (digits m) F S) (he : S.Nonempty) (hn : m ≤ n)
    (g : Point n → ℂ) (f : α → ℂ)
    (h : ∀ i ∈ digits m, ∀ x ∈ F i, ‖g (code n i) - f x‖ ≤ ε) :
    ‖(∑ i, (hist n m S F i:ℂ) * g i) - (𝔼 x ∈ S, f x)‖ ≤ ε := by
  rw [hist_sum hn,hs.avg]
  apply weighted_close (fun _ _ => weight_nn _ _) (hs.unit he)
  intro i hi hp
  have hf : (F i).Nonempty := by
    by_contra hn
    simp [weight,not_nonempty_iff_eq_empty.mp hn] at hp
  rw [norm_sub_rev]
  exact mean_close hf _ _ (fun x hx => by rw [norm_sub_rev]; exact h i hi x hx)

lemma uniform_average (h : m ≤ n) (g : Point n → ℂ) :
    ∑ i, (uniform (region n m) i:ℂ) * g i = 𝔼 j ∈ digits m, g (code n j) := by
  simp only [uniform,apply_ite Complex.ofReal,Complex.ofReal_zero,ite_mul,zero_mul,
    ← sum_filter,filter_mem_eq_inter,univ_inter,← mul_sum,Complex.ofReal_inv,
    Complex.ofReal_natCast,expect_eq_sum_div_card,div_eq_inv_mul,region_card h,digits_card,
    region_sum h]

theorem jitter_close {F : Digits → Finset α} {G : Digits → Finset β}
    (hs : Parts (digits m) F S) (hu : Parts (digits l) G U)
    (he : S.Nonempty) (he' : U.Nonempty) (h2 : 2 ≤ n) (hm : m ≤ n) (hl : l ≤ n)
    (g : Point n → ℂ) (f : α → β → ℂ)
    (h : ∀ j ∈ digits 2, ∀ p ∈ digits m, ∀ q ∈ digits l, ∀ x ∈ F p, ∀ y ∈ G q,
      ‖g (code n (j+p+q)) - f x y‖ ≤ ε) :
    ‖(∑ i, (jitter (hist n m S F) (hist n l U G) i:ℂ) * g i) -
      (𝔼 x ∈ S, 𝔼 y ∈ U, f x y)‖ ≤ ε := by
  rw [jitter,mix_sumC,mix_sumC,uniform_average h2]
  have ht : (digits 2).Nonempty := card_pos.mp (by rw [digits_card]; decide)
  refine mean_close ht _ _ ?_
  intro j hj
  refine hist_close hs he hm _ _ ?_
  intro p hp x hx
  refine hist_close hu he' hl _ _ ?_
  intro q hq y hy
  simpa only [code_add] using h j hj p hp q hq x hx y hy

lemma digit_valid {j p q : Digits} (hj : j ∈ digits 2)
    (hp : p ∈ digits m) (hq : q ∈ digits (1000*m)) :
    j+p+q ∈ digits (1002*m) := by
  apply mem_digits.mpr
  intro i
  have ha := mem_digits.mp hj i
  have hb := mem_digits.mp hp i
  have hc := mem_digits.mp hq i
  simp only [Pi.add_apply]
  omega

end Qrt2.LogGrid

end
end

section

/-! A common displacement bound and the second moment on each real cell. -/

noncomputable section
namespace Qrt2.LogGrid
open Semi Edge Finset Filter
open scoped Classical BigOperators

variable {v : Space} {V : Finset Space} {t r b A B : ℝ} {D T N Q n : ℕ} {u w : Residue.Ring D}

lemma scatter_wave_close [NeZero N] [NeZero n]
    (ht : Fejer.Root t) (hv : solid v) (hr : tiny r)
    (hA : 0 < A) (hB : 0 < B) (hP : A*B = T) (hN : 32*T < N)
    (hq : phaseLevel Q ∣ D) (hn : n = radix T)
    (hp : PairReady t r v T A B u w)
    (hs : ScatterReady T (target n T t r v (u*w)) (minimumCount T n D v r))
    {ξ : Freq N} (hξ : Sparse.major T b Q ξ) :
    ‖Qrt2.Fejer.wave (scatter N (productLaw n T t r A B u w v) (target n T t r v (u*w))) ξ -
      Qrt2.Fejer.wave (measure N (primes t (cell unity r) A D u)
        (primes t (cell v (1000*r)) B D w)) ξ‖ ≤
      phaseCost ht r * ((T:ℝ)^b * step T r) := by
  have h₁ := bins_parts ht hA solid_one (step_pos T hr.pos) (mesh T) u hr (by rw [step_mul];linarith only [hr.pos])
  rw [step_mul] at h₁
  have h₂ := bins_parts ht hB hv (step_pos T hr.pos) (1000*mesh T) w hr
    (by rw [step_scale,Nat.cast_ofNat];linarith only [hr.pos])
  rw [step_scale,Nat.cast_ofNat] at h₂
  have hn' : n = 1002 * mesh T := hn
  have hm := mesh_pos T
  rw [hs.wave hN,wave_measure,productLaw,sampleLaw,sampleLaw,one_mul,Nat.cast_one,
    one_mul,Nat.cast_ofNat]
  apply jitter_close h₁ h₂ hp.left hp.right (by omega : 2 ≤ n) (by omega) (by omega)
  intro j hj p hp q hq' x hx y hy
  have he : digit (code n (j+p+q)) = j+p+q :=
    digit_code hn'.ge (digit_valid hj hp hq')
  refine mean_close (hs.pos _) _ _ ?_
  intro z hz
  have hZ := hs.size _ z hz
  rw [target,he] at hz
  exact phase_control ht hr hv hA hB hP hj hx hy hz hZ hq hξ

theorem cell_profile (ht : Fejer.Root t) (hl : Layout t r V) (hv : v ∈ V)
    (hd : 0 < D) (hq : phaseLevel Q ∣ D) (hu : IsUnit u) (hw : IsUnit w) (b : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ A B : ℝ, (T:ℝ)^(0.4:ℝ) ≤ A → (T:ℝ)^(0.4:ℝ) ≤ B → A*B = T →
      ∀ (N : ℕ) [NeZero N], 32*T < N →
      ∃ f : Grid N → ℂ, Resident T t r v (u*w) f ∧
        ∀ ξ, Sparse.major T b Q ξ →
          ‖Qrt2.Fejer.wave f ξ - Qrt2.Fejer.wave (measure N (primes t (cell unity r) A D u)
            (primes t (cell v (1000*r)) B D w)) ξ‖ ≤
          phaseCost ht r * ((T:ℝ)^b * step T r) := by
  filter_upwards [pair_ready ht hl.small (hl.solid v hv) hd hu hw,target_ready ht hl hv hd,
    eventually_gt_atTop (0:ℕ)] with T hp hs hT
  intro A B hA hB hP N _ hN
  have hA' := lt_of_lt_of_le (by positivity) hA
  have hB' := lt_of_lt_of_le (by positivity) hB
  let _ : NeZero (radix T) := ⟨(radix_pos T).ne'⟩
  specialize hp A B hA hB
  specialize hs (radix T) rfl (u*w)
  exact ⟨_,scatter_resident ht hl hv hd hT hN rfl (hp.law (radix T) rfl)
    (hp.moment (radix T) rfl) hs, fun _ hξ =>
    scatter_wave_close ht (hl.solid v hv) hl.small hA' hB' hP hN hq rfl hp hs hξ⟩

end Qrt2.LogGrid

end
end

section

/-! Adjacent real windows are kept separate even after the two-cell enlargement.
Their weights are their exact proportions of the original prime sample. -/

noncomputable section
namespace Qrt2.LogGrid
open Semi Edge Finset Filter Supply
open scoped Classical BigOperators Topology

variable {v : Space} {V : Finset Space} {t r b A B : ℝ} {D T N Q : ℕ}
    {u w : Residue.Ring D}

lemma Layout.weights (ht : Fejer.Root t) (hl : Layout t r V) (hd : 0 < D) (hw : IsUnit w) :
    ∀ᶠ B : ℝ in atTop, (primes t (patch V (1000*r)) B D w).Nonempty ∧
      ∀ v ∈ V, weight (primes t (patch V (1000*r)) B D w)
        (primes t (cell v (1000*r)) B D w) * 15.775 ≤ vol (cell v (1000*r)) := by
  have hp := hl.window.volume_pos
  have h := patch_regular hl.solid (1000*r)
  apply ((h.count_pos ht hd hw hp).and _)
  apply (eventually_all_finset _).mpr
  intro v hv
  have hU := cell_regular (hl.solid v hv) (1000*r)
  have ht' := (weight_same_limit ht h hU hd hw hp).mul_const 15.775
  have hlt : vol (cell v (1000*r)) / vol (patch V (1000*r)) * 15.775 <
      vol (cell v (1000*r)) := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
    exact mul_lt_mul_of_pos_left ((by norm_num : (15.775:ℝ) < 15.8).trans_le hl.large)
      (cell_vol_pos (hl.solid v hv) (by linarith only [hl.small.pos]))
  filter_upwards [ht'.eventually (gt_mem_nhds hlt)] with B hB
  exact hB.le

lemma resident_bound {s u p E : ℝ} (hs : 0 < s) (hp : 0 ≤ p) (he : 0 ≤ E)
    (hw : p * 15.775 ≤ u) (hm : E*s*u ≤ 25.272) :
    p^2 * E ≤ p * (1.61/s) := by
  have hu := mul_le_mul_of_nonneg_left hw (mul_nonneg he hs.le)
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp
  rw [le_div_iff₀ hs]
  linarith only [hu,hm]

variable [NeZero N]

theorem resident_union (hl : Layout t r V) (hd : 0 < D) (hN : 32*T < N)
    {F : Space → Grid N → ℂ} {p : Space → ℝ}
    (hf : ∀ v ∈ V, Resident T t r v w (F v))
    (h₁ : ∑ v ∈ V, p v = 1) (h₂ : ∀ v ∈ V, 0 ≤ p v)
    (h₃ : ∀ v ∈ V, p v * 15.775 ≤ vol (cell v (1000*r))) :
    Single T w (blend V p F) := by
  refine ⟨?_,blend_mass h₁ (fun v hv => (hf v hv).mass),?_⟩
  · intro y hy
    obtain ⟨v,hv,hy⟩ := blend_support hy
    obtain ⟨x,hx,he,hr,_⟩ := (hf v hv).support _ hy
    exact ⟨x,hx,he,hr⟩
  have hsep : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, F v y ≠ 0 → F v' y ≠ 0 → v = v' := by
    intro v hv v' hv' y ha hb
    obtain ⟨x,hx,he,_,hm⟩ := (hf v hv).support _ ha
    obtain ⟨z,hz,he',_,hm'⟩ := (hf v' hv').support _ hb
    have heq := grid_equal hN (by linarith only [hx,Nat.cast_nonneg (α:=ℝ) T] :
        ‖x‖ ≤ 2*(T:ℝ)) hz (he.trans he'.symm)
    subst z
    by_contra hn
    exact Set.disjoint_left.mp (hl.separate v hv v' hv' hn) hm hm'
  rw [blend_disjoint p hsep]
  calc
    _ ≤ ∑ v ∈ V, p v * (1.61/share D T) := by
      refine sum_le_sum fun v hv => resident_bound (share_pos hd T)
        (h₂ v hv) (sum_nonneg fun _ _ => sq_nonneg _) (h₃ v hv) (hf v hv).moment
    _ = _ := by rw [← sum_mul,h₁,one_mul]

lemma measure_parts {ι : Type*} {I : Finset ι} {P : ι → Finset Triple}
    {S : Finset Triple} (h : Parts I P S) (A : Finset Triple) (ξ : Freq N) :
    Qrt2.Fejer.wave (measure N A S) ξ =
      ∑ i ∈ I, (weight S (P i):ℂ) * Qrt2.Fejer.wave (measure N A (P i)) ξ := by
  simp only [wave_measure]
  rw [show (𝔼 a ∈ A, 𝔼 b ∈ S, ξ (reduce N (prod a b))) =
      (𝔼 a ∈ A, ∑ i ∈ I, (weight S (P i):ℂ) * (𝔼 b ∈ P i, ξ (reduce N (prod a b))))
      from expect_congr rfl fun a _ => h.avg _,expect_sum_comm]
  exact sum_congr rfl fun i _ => (mul_expect _ _ _).symm

lemma measure_union (ht : Fejer.Root t) (hl : Layout t r V) (hd : 0 < D) (hN : 32*T < N)
    (hB : 0 < B) {S : Finset Triple} {U : Freq N → Prop} {ε : ℝ}
    (he : (primes t (patch V (1000*r)) B D w).Nonempty)
    (hp : ∀ v ∈ V, weight (primes t (patch V (1000*r)) B D w)
        (primes t (cell v (1000*r)) B D w) * 15.775 ≤ vol (cell v (1000*r)))
    (hf : ∀ v ∈ V, ∃ f : Grid N → ℂ, Resident T t r v (u*w) f ∧
      ∀ ξ, U ξ → ‖Qrt2.Fejer.wave f ξ -
        Qrt2.Fejer.wave (measure N S (primes t (cell v (1000*r)) B D w)) ξ‖ ≤ ε) :
    ∃ f : Grid N → ℂ, Single T (u*w) f ∧
      ∀ ξ, U ξ → ‖Qrt2.Fejer.wave f ξ -
        Qrt2.Fejer.wave (measure N S (primes t (patch V (1000*r)) B D w)) ξ‖ ≤ ε := by
  choose! F hF hE using hf
  let p := fun v => weight (primes t (patch V (1000*r)) B D w)
    (primes t (cell v (1000*r)) B D w)
  have hs := Layout.pieces ht hl hB w
  have h₁ : ∑ v ∈ V, p v = 1 := hs.unit he
  have h₂ (v) (_ : v ∈ V) : 0 ≤ p v := weight_nn _ _
  refine ⟨_,resident_union hl hd hN hF h₁ h₂ hp,?_⟩
  intro ξ hξ
  rw [measure_parts hs]
  exact blend_close h₂ h₁ ξ _ (fun v hv => hE v hv _ hξ)

end Qrt2.LogGrid

end
end

section

/-! Approximation on all major arcs with bounded denominator. The final profile
uses true integer samples, an exact partition at the lifted modulus, and a mesh
independent of the prime windows and the frequency cutoff. -/

noncomputable section
namespace Qrt2.LogGrid
open Semi Edge Supply Finset Filter
open scoped Classical BigOperators

variable {t r b : ℝ} {V : Finset Space} {M D Q : ℕ}

lemma single_late (ht : Fejer.Root t) (hl : Layout t r V) (hd : 0 < D)
    (hq : phaseLevel Q ∣ D) {u w : Residue.Ring D} (hu : IsUnit u) (hw : IsUnit w)
    (b : ℝ) :
    ∀ᶠ T : ℕ in atTop, ∀ A B : ℝ, (T:ℝ)^(0.4:ℝ) ≤ A → (T:ℝ)^(0.4:ℝ) ≤ B → A*B = T →
      ∀ (N : ℕ) [NeZero N], 32*T < N →
      ∃ f : Grid N → ℂ, Single T (u*w) f ∧
        ∀ ξ, Sparse.major T b Q ξ →
          ‖Qrt2.Fejer.wave f ξ - Qrt2.Fejer.wave (measure N (primes t (cell unity r) A D u)
            (primes t (patch V (1000*r)) B D w)) ξ‖ ≤
          phaseCost ht r * ((T:ℝ)^b * step T r) := by
  have he := (eventually_all_finset V).mpr
    (fun v hv => cell_profile ht hl hv hd hq hu hw b)
  filter_upwards [he,large_from_power (by norm_num : (0:ℝ) < 0.4)
    (Layout.weights ht hl hd hw),eventually_gt_atTop (0:ℕ)] with T he hp hT
  intro A B hA hB hP N _ hN
  have hb := lt_of_lt_of_le (by positivity) hB
  exact measure_union ht hl hd hN hb (hp B hB).1 (hp B hB).2
    fun v hv => he v hv A B hA hB hP N hN

variable [Fintype (Residue.Ring D)]

lemma profile_fixed (ht : Fejer.Root t) (hl : Layout t r V) (b : ℝ) (hd : 0 < D)
    (h : M ∣ D) (hq : phaseLevel Q ∣ D)
    {x y : Residue.Ring M} (hx : IsUnit x) (hy : IsUnit y) :
    ∀ᶠ T : ℕ in atTop, ∀ A B : ℝ, (T:ℝ)^(0.4:ℝ) ≤ A → (T:ℝ)^(0.4:ℝ) ≤ B → A*B = T →
      ∀ (N : ℕ) [NeZero N], 32*T < N →
      ∃ S₀ : Grid N → ℂ, Semi.Profile T h (x*y) S₀ ∧
        ∀ ξ, Sparse.major T b Q ξ →
          ‖Qrt2.Fejer.wave S₀ ξ - Qrt2.Fejer.wave (measure N (primes t (cell unity r) A M x)
            (primes t (patch V (1000*r)) B M y)) ξ‖ ≤
          phaseCost ht r * ((T:ℝ)^b * step T r) := by
  have hm := Nat.pos_of_dvd_of_pos h hd
  have he := (eventually_all_finset (lifts h x)).mpr (fun u hu =>
    (eventually_all_finset (lifts h y)).mpr (fun w hw =>
      single_late ht hl hd hq (mem_lifts.mp hu).2 (mem_lifts.mp hw).2 b))
  have h₁ := cell_regular solid_one r
  have h₂ := patch_regular hl.solid (1000*r)
  have hL := h₁.count_pos ht hm hx (cell_vol_pos solid_one hl.small.pos)
  have hR := h₂.count_pos ht hm hy hl.window.volume_pos
  have hw := h₂.lift_mass ht hl.window.volume_pos hd h hy (hx.mul hy)
  have hc : (0:ℝ) < 0.4 := by norm_num
  filter_upwards [he,large_from_power hc hL,large_from_power hc hR,large_from_power hc hw,
    large_from_power hc (h₁.lift_parts ht hd h x),large_from_power hc (h₂.lift_parts ht hd h y)]
    with T he hL hR hw hp hq'
  intro A B hA hB hP N _ hN
  exact lift_profile hd h hN hx hy (hL A hA) (hR B hB) (hp A hA) (hq' B hB) (hw B hB)
    fun u hu w hw => he u hu w hw A B hA hB hP N hN

end Qrt2.LogGrid

namespace Qrt2.LogGrid
open Semi Edge Supply Finset Filter
open scoped Classical BigOperators

theorem profile {t r b : ℝ} {V : Finset Space} {M D Q : ℕ}
    [Fintype (Residue.Ring M)] [Fintype (Residue.Ring D)]
    (ht : Fejer.Root t) (hl : Layout t r V) (hb : 0 < b) (hb' : b ≤ 0.0000001)
    (hd : 0 < D) (h : M ∣ D) (hq : phaseLevel Q ∣ D) :
    ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N], 32*T<N → T.factorial ∣ N →
      ∀ A B : ℝ, (T:ℝ)^(0.4:ℝ) ≤ A → (T:ℝ)^(0.4:ℝ) ≤ B → A*B = T →
      ∀ x y : Residue.Ring M, IsUnit x → IsUnit y →
      ∃ S₀ : Grid N → ℂ, Semi.Profile T h (x*y) S₀ ∧
        share M T * (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then
          ‖Qrt2.Fejer.wave S₀ ξ - Qrt2.Fejer.wave (Semi.measure N
            (primes t (cube r) A M x)
            (primes t (patch V (1000*r)) B M y)) ξ‖^2 else 0) ≤ 0.0001 := by
  have hm := Nat.pos_of_dvd_of_pos h hd
  let I := (univ : Finset (Residue.Ring M)).filter IsUnit
  have hp := (eventually_all_finset I).mpr fun x hx => (eventually_all_finset I).mpr
    fun y hy => profile_fixed ht hl b hd h hq (mem_filter.mp hx).2 (mem_filter.mp hy).2
  filter_upwards [hp,arc_error hb hb' (phaseCost ht r) r Q M hm] with T hp he
  intro N _ hN hF A B hA hB hP x y hx hy
  obtain ⟨f,hf,herr⟩ := hp x (mem_filter.mpr ⟨mem_univ _,hx⟩) y
    (mem_filter.mpr ⟨mem_univ _,hy⟩) A B hA hB hP N hN
  refine ⟨f,hf,?_⟩
  exact he N hN hF (fun ξ => Qrt2.Fejer.wave f ξ - Qrt2.Fejer.wave (Semi.measure N
    (primes t (cell unity r) A M x) (primes t (patch V (1000*r)) B M y)) ξ) herr

end Qrt2.LogGrid

end
end
