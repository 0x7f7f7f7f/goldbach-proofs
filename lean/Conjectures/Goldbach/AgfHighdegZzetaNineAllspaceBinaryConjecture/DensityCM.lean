import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.ReplacementCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.OrderLoss

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from LocalDensity in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


namespace NineCM.Fejer
export Cubic81.Fejer (wave_parseval gain piece gain_nonneg gain_gram gain_inner)
end NineCM.Fejer

section

/-!
Averaging physical atoms with the label ratios. Each atom is supported
in a single class in the threefold box, so the fourth moment also gives
a second moment with a level-independent constant.
-/
open Finset NumberField Filter
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace NineCM.Packet

open Edge Supply NineCM.Field
open Fejer

variable {N M T : ℕ} [NeZero N] {x : O}
  {q : Finset (Grid N) → (Grid N → Triple) → Prop} {r : ℝ}
  {ι : Type} [Fintype ι] [Nonempty ι]

lemma cell_bound {M : ℕ} (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, ∀ x : O, ((Band.cell N M T x).card:ℝ) ≤ 1458 * share M T := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (24*(M:ℝ)^7))] with T hT
  intro N x
  have hp : ∀ p ∈ (∅ : Band.Factors), Prime p := by simp
  have h : 24 * (M:ℝ)^7 * (Sieve.period ∅:ℝ)^2 ≤ 2*((3*T:ℕ):ℝ)+1 := by
    simp only [Sieve.period,prod_empty,Nat.cast_one,one_pow,mul_one,Nat.cast_mul,Nat.cast_ofNat]
    change 24 * (M:ℝ)^7 ≤ (T:ℝ) at hT
    linarith [Nat.cast_nonneg (α:=ℝ) T]
  have hs := Desieve.crt_cost hm hp (by simp) (3*T) x
  have hb := Desieve.edge_error hm hp h
  simp only [prod_empty,sum_const,nsmul_eq_mul,mul_one] at hs hb
  apply (Nat.cast_le.mpr card_image_le).trans
  have hv : Sieve.boxVolume (3*T) M ≤ 729 * share M T := Desieve.volume_three M T
  linarith only [hs,hb,hv]

lemma atom_size {f : Grid N → ℂ} (hm : 0 < M) (hf : PhysicalAtom T M x q r f) :
    (∀ u ∉ Band.cell N M T x, f u = 0) ∧
    (∑ u, ‖f u‖^4) ≤ share M T * r^4 := by
  obtain ⟨s,a,β,G,hs,ha,_,hβ,hG,h₄,rfl⟩ := hf
  refine ⟨Desieve.cell_support hs ha hG β,(Desieve.shifted_fourth s G hβ).trans ?_⟩
  have hv := share_pos hm T
  have h := pow_le_pow_left₀ (Desieve.fourth_nonneg hv G) h₄ 4
  rw [Desieve.fourth_pow hv,div_le_iff₀ hv,mul_comm] at h
  exact h

def blend (c : ι → ℝ) (f : ι → Grid N → ℂ) (u : Grid N) := 𝔼 i, (c i:ℂ) * f i u

lemma physical_blend {c : ι → ℝ} {f : ι → Grid N → ℂ}
    (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ i, PhysicalAtom T M x q r (f i)) (hr : 0 ≤ r) :
    Physical T M x q r (blend c f) := by
  let p : ι → ℝ := fun _ => 1 / Fintype.card ι
  have he : blend c f = ∑ i, (p i : ℂ) • ((c i:ℂ) • f i) := by
    funext u
    simp only [blend,expect_eq_sum_div_card,card_univ,Finset.sum_apply,p,Pi.smul_apply,
      smul_eq_mul,← mul_sum,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
    ring
  have ht : ∑ i, p i = 1 := by
    simp [p,Fintype.card_ne_zero]
  rw [he]
  refine Cubic81.Fejer.Envelope.mix p (fun _ => by unfold p; positivity) ht fun i => ?_
  refine (Cubic81.Fejer.Envelope.scale _ (.atom (hf i))).mono ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (hc i).1]
  exact mul_le_of_le_one_left hr (hc i).2

lemma blend_size {c : ι → ℝ} {f : ι → Grid N → ℂ} (hm : 0 < M)
    (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1)
    (hf : ∀ i, PhysicalAtom T M x q r (f i)) :
    (∀ u ∉ Band.cell N M T x, blend c f u = 0) ∧
    (∑ u, ‖blend c f u‖^4) ≤ share M T * r^4 := by
  have ha := fun i => atom_size hm (hf i)
  constructor
  · intro u hu
    exact expect_eq_zero fun i _ => by rw [(ha i).1 u hu,mul_zero]
  calc
    _ ≤ ∑ u, 𝔼 i, ‖f i u‖^4 := by
      refine sum_le_sum fun u _ => ?_
      have h : ‖blend c f u‖ ≤ 𝔼 i, ‖f i u‖ := by
        refine (Rect.avg_triangle _ _).trans (expect_le_expect fun i _ => ?_)
        rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hc i).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc i).2
      have h₂ := (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
        (Rect.avg_square univ (fun i => ‖f i u‖))
      simpa only [← pow_mul,show 2*2=4 by decide] using
        (pow_le_pow_left₀ (sq_nonneg _) h₂ 2).trans
          (Rect.avg_square univ (fun i => ‖f i u‖^2))
    _ ≤ _ := by
      rw [← expect_sum_comm]
      exact expect_le univ_nonempty fun i _ => (ha i).2

lemma moments {f : Grid N → ℂ} (hm : 0 < M) (hr : 0 ≤ r)
    (hl : ((Band.cell N M T x).card:ℝ) ≤ 1458 * share M T)
    (hs : ∀ u ∉ Band.cell N M T x, f u = 0)
    (h : (∑ u, ‖f u‖^4) ≤ share M T * r^4) :
    Desieve.fourth (share M T) f ≤ r ∧ (∑ u, ‖f u‖^2) ≤ share M T * (7*r)^2 := by
  have hv := share_pos hm T
  constructor
  · apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) hr
    rw [Desieve.fourth_pow hv,div_le_iff₀ hv,mul_comm]
    exact h
  let s := Band.cell N M T x
  have h₂ := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun u => ‖f u‖^2)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,← pow_mul,
    show 2*2=4 by decide] at h₂
  rw [← sum_subset (subset_univ s) (fun u _ hu => by simp [hs u hu])]
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
  refine h₂.trans ?_
  have hh := (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (f:=fun u => ‖f u‖^4) (fun _ _ _ => by positivity)).trans h
  refine (mul_le_mul hl hh (by positivity) (by positivity)).trans ?_
  nlinarith only [show 0 ≤ (share M T)^2 * r^4 by positivity]

end NineCM.Packet

end
end

section

/-!
Physical, Fourier, and displaced-atom estimates for the multiplier
formed from the actual adjusted label coefficients.
-/
open Finset NumberField Filter
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace NineCM.Packet

open Edge Supply NineCM.Field
open Fejer Orders

def filteredWave (N M T E : ℕ) [NeZero N] [NeZero E] [DecidableEq (Residue.Ring M)]
    (t η : ℝ) (z : Triple) (x : O) : Freq N → ℂ :=
  (fun ξ => (Packet.score t η T E z ξ:ℂ)) *
    (fun ξ => Cell.slice (Residue.res M) (primeBox T) ξ (Ideal.Quotient.mk (modulus M) x))

structure Control (R T M E N : ℕ) [NeZero N] [NeZero E] [DecidableEq (Residue.Ring M)]
    (t η ζ K D : ℝ) (z : Triple) (x : O) : Prop where
  physical : ∀ h : Grid N, tiny M ((T:ℝ)/2) h →
    Physical T M x (RegularFibre R T ζ K (K*E)) (D * rate M T)
      (fun y => synth (filteredWave N M T E t η z x) (y-h))
  fourth : Desieve.fourth (share M T) (synth (filteredWave N M T E t η z x)) ≤ D * rate M T
  second : (∑ y, ‖synth (filteredWave N M T E t η z x) y‖^2) ≤
    share M T * (D * rate M T)^2
  energy : (𝔼 ξ, ‖filteredWave N M T E t η z x ξ‖^2) ≤ share M T * (D * rate M T)^2

variable {N M T R E : ℕ} [NeZero N] [NeZero E] [DecidableEq (Residue.Ring M)]
  {t η ζ K D : ℝ} {z : Triple}

lemma slide_norm_bound {S : Finset Triple} (hs : Local T M S) (hN : 32*T < N)
    (hm : 0 < M) (ht : 1 < T) (x : Residue.Ring M) (hD : 0 < D)
    (h : (∑ y ∈ box3 ((3*T:ℕ):ℝ), (𝔼 u ∈ S,
      if y-u ∈ Cell.part (Residue.res M) (primeBox T) x then (1:ℝ) else 0)^4)
        ≤ D * (rate M T)^4 * share M (3*T)) :
    Desieve.fourth (share M T) (slide S (single N M T x)) ≤
      (729*D)^(1/4:ℝ) * rate M T := by
  have hr := rate_pos hm ht
  have hv := share_pos hm T
  have hl (w) (hw : w ∈ S) : ‖w‖ ≤ (T:ℝ) := by
    linarith [hs.radius w hw,Nat.cast_nonneg (α:=ℝ) T]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  rw [Desieve.fourth_pow hv,slide_fourth hl hN,mul_pow,Desieve.quarter_fourth (by positivity),
    div_le_iff₀ hv]
  refine h.trans ((mul_le_mul_of_nonneg_left (Desieve.volume_three M T)
    (by positivity : 0 ≤ D * (rate M T)^4)).trans_eq ?_)
  ring

theorem control (hm : 0 < M) (ht : 1 < T) (hN : 32*T < N) (hz : z ≠ 0) (hD : 0 < D)
    (x : O) (hcard : ((Band.cell N M T x).card:ℝ) ≤ 1458 * share M T)
    (hc : ∀ a : Orders.Label E, Packet.proportion t η T E a ≤ 1)
    (hs : ∀ a : Orders.Label E, Local T M (satellites t η T E a z))
    (hf : ∀ a : Orders.Label E,
      RegularFibre R T ζ K (K*E) (satellites t η T E a z) id)
    (hg : ∀ a : Orders.Label E,
      Desieve.fourth (share M T) (slide (satellites t η T E a z)
        (single N M T (Ideal.Quotient.mk (modulus M) x))) ≤ D * rate M T) :
    Control R T M E N t η ζ K (7*D) z x := by
  let f (h : Grid N) (a : Orders.Label E) (u : Grid N) :=
    doubleSlide (satellites t η T E a z)
      (single N M T (Ideal.Quotient.mk (modulus M) x)) (u-h)
  let c := Packet.proportion t η T E
  have hcoef (a) : c a ∈ Set.Icc (0:ℝ) 1 := ⟨proportion_nonneg _ _ _ _ _,hc _⟩
  have ha (h : Grid N) (hh : tiny M ((T:ℝ)/2) h) (a) :
      PhysicalAtom T M x (RegularFibre R T ζ K (K*E)) (D * rate M T) (f h a) :=
    (hs a).as_atom hN (hf a) hh x (hg a)
  have he (h : Grid N) :
      (fun y => synth (filteredWave N M T E t η z x) (y-h)) = blend c (f h) :=
    funext fun _ => synth_score_slice t η hN hz _ _
  have hr := rate_pos hm ht
  have hd : D * rate M T ≤ 7 * D * rate M T := by
    linarith [mul_pos hD hr]
  have he₀ : synth (filteredWave N M T E t η z x) = blend c (f 0) := by
    simpa only [sub_zero] using he 0
  have hb := blend_size hm hcoef (ha 0 (tiny.zero _ _ (by positivity)))
  obtain ⟨h₄,h₂⟩ := moments hm (by positivity) hcard hb.1 hb.2
  rw [← he₀,← mul_assoc] at h₂
  rw [← he₀] at h₄
  refine ⟨?_,h₄.trans hd,h₂,?_⟩
  · intro h hh
    rw [he]
    exact (physical_blend hcoef (ha h hh) (by positivity)).mono hd
  refine le_trans (le_of_eq ?_) h₂
  simpa only [wave_synth] using wave_parseval (synth (filteredWave N M T E t η z x))

end NineCM.Packet

end
end

section

/-!
Choose the order tolerance only once. The sharp diagonal estimate and
the norm and fibre estimates below then hold for exactly the same
prime families and levels, before the grid size is chosen.
-/
open Finset NumberField Filter
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace NineCM.Packet

open Edge Supply NineCM.Field
open Fejer Orders

variable {t η : ℝ} {z : Triple}

lemma local_late (r : Root t) (hη : regular η) (hz : z ≠ 0) (R : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ a : Orders.Label (exponent R),
      Local T (mainModulus R) (satellites t η T (exponent R) a z) := by
  let _ : NeZero (exponent R) := ⟨(exponent_pos R).ne'⟩
  have he := exponent_even R
  have hu := (poweredOrder_eq_one_iff _ _).mp (poweredOrder_mainModulus R)
  filter_upwards [Root.packet_pos r hη (labelMap_surjective (exponent R)),
    Root.satellites_short r hη z,tendsto_natCast_atTop_atTop.eventually
      (Sieve.cost_power (show 1-2*η < 1 by linarith [hη.1]) 4)] with T hp hs hb
  intro a
  obtain ⟨w,hw⟩ := satellites_class t η T _ he a z _ hu
  refine ⟨card_pos.mp ?_,?_,?_⟩
  · rw [satellites_card t η T _ _ hz,← packet_card]
    exact hp a
  · intro v hv
    change 4 * (T:ℝ)^(1-2*η) ≤ (T:ℝ)^(1:ℝ) at hb
    rw [Real.rpow_one] at hb
    exact (hs _ _ _ hv).trans (by linarith)
  exact fun v hv u hu => (hw v hv).trans (hw u hu).symm

lemma fibre_late (r : Root t) (hη : regular η) (hz : z ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ R : ℕ in atTop, ∀ᶠ T : ℕ in atTop,
      ∀ (ζ : ℝ) (a : Orders.Label (exponent R)),
      RegularFibre R T ζ K (K*exponent R) (satellites t η T (exponent R) a z) id := by
  obtain ⟨C,hC,h⟩ := Root.satellites_fibre r hη
  refine ⟨max 1 (2*C),le_max_left _ _,?_⟩
  filter_upwards [Sieve.goodAt.fixed_avoid hz] with R hR
  let _ : NeZero (exponent R) := ⟨(exponent_pos R).ne'⟩
  filter_upwards [h (exponent R) (exponent_even R),eventually_ge_atTop 2] with T hT ht
  intro ζ a p hp v
  have hl := spanSize_pos ht
  have hx := hT a p (Ideal.isPrime_of_prime hp.prime) hp.prime.ne_zero ζ hp.2.2 z
    (hR ζ p hp) v
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have h1 : 2*C ≤ max 1 (2*C) := le_max_right _ _
  have h2 : C ≤ max 1 (2*C) := by linarith
  have h3 : (0:ℝ) ≤ (p.absNorm:ℝ)^(-(ζ/2)) := by positivity
  have h4 := logSize_pos ht
  rw [mul_add]
  apply add_le_add (mul_le_mul_of_nonneg_right h2 h3)
  rw [spanSize_eq]
  apply le_trans _ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1
    (Nat.cast_nonneg (exponent R))) (by positivity))
  exact le_of_eq (by ring)

def Diagonal (R : ℕ) (ζ ε : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ T : ℕ in atTop, ∀ Y N : ℕ, Sieve.selLevel a T ≤ N →
    a * Sieve.selCov (Sieve.roughPrimes R ζ Y N) (Sieve.selLevel a T) (Sieve.selLevel a T) *
      Sieve.primeDensity (Sieve.sharpPrimes R ζ Y) ≤ (2+ε) * rate (mainModulus R) T


lemma RegularFibre.mono {R T E : ℕ} {ζ K K' : ℝ} {ι : Type} {S : Finset ι}
    {a : ι → Triple} (h : RegularFibre R T ζ K (K*E) S a)
    (ht : 2 ≤ T) (hK : K ≤ K') : RegularFibre R T ζ K' (K'*E) S a := by
  intro p hp v
  have hl := spanSize_pos ht
  refine (h p hp v).trans ?_
  gcongr

theorem inputs (r : Root t) (hη : regular η) (hz : z ≠ 0) {ε β₀ : ℝ} (he : 0 < ε) (hβ₀ : 0 < β₀) :
    ∃ ζ ∈ Set.Ioo (0:ℝ) 4, ∃ K : ℝ, 1 ≤ K ∧ ∃ D : ℝ, 0 < D ∧
      ∀ᶠ R : ℕ in atTop, Sieve.orderLoss R ζ β₀ ∧ Diagonal R ζ ε ∧
      ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] [NeZero (exponent R)]
        [DecidableEq (Residue.Ring (mainModulus R))], 32*T < N → ∀ x : O, ∀ i : Fin 3,
        Control R T (mainModulus R) (exponent R) N t η ζ K D (orient z i) x := by
  obtain ⟨β,hβ,hd⟩ := Sieve.sharp_diagonal he
  obtain ⟨ζ,hζ,hl⟩ := mainModulus_order_loss (lt_min hβ hβ₀)
  choose C hC hf using fun i =>
    Sieve.satellites_fourth r hη (orient_ne hz i) hζ.1 hζ.2 (min β β₀)
  choose K hK hk using fun i => fibre_late r hη (orient_ne hz i)
  obtain ⟨i,_,hi⟩ := exists_max_image univ C univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ K univ_nonempty
  have hc := hC i
  refine ⟨ζ,hζ,K j,hK j,7*(729*C i)^(1/4:ℝ),by positivity,?_⟩
  filter_upwards [hd,hl,eventually_all.mpr hf,eventually_all.mpr hk] with R hdiag hloss hfour hfib
  refine ⟨fun A hA => (hloss A hA).trans (min_le_right _ _),
    hdiag ζ (fun A hA => (hloss A hA).trans (min_le_left _ _)),?_⟩
  let _ : NeZero (exponent R) := ⟨(exponent_pos R).ne'⟩
  have hm := mainModulus_pos R
  filter_upwards [eventually_all.mpr (fun k => hfour k hloss),eventually_all.mpr hfib,
    eventually_all.mpr (fun k => local_late r hη (orient_ne hz k) R),cell_bound hm,
    proportion_atTop r hη (exponent R),eventually_gt_atTop 1] with T h₄ hq hs hb hp ht
  intro N _ _ _ hN x k
  refine control hm ht hN (orient_ne hz k) (by positivity) x (hb _ x) hp (hs k)
    (fun a => (hq k ζ a).mono ht (hj k (mem_univ k))) ?_
  intro a
  refine slide_norm_bound (hs k a) hN hm ht _ hc ((h₄ k (3*T) (by omega) a _).trans ?_)
  have hr := rate_pos hm ht
  have hv := share_pos hm (3*T)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hi k (mem_univ _)) (by positivity)) hv.le

end NineCM.Packet

end
end

section

/-!
Single-class physical norms. A single threshold on the box size works
for every invertible residue and every sufficiently large ambient grid.
-/
open Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
namespace NineCM.Packet

open Edge Supply

variable {M N T : ℕ}

lemma single_norm_pow [NeZero N] [DecidableEq (Residue.Ring M)]
    (hN : 32*T < N) (x : Residue.Ring M) {k : ℕ} (hk : 0 < k) :
    (∑ y, ‖single N M T x y‖^k) = ((Cell.part (Residue.res M) (primeBox T) x).card:ℝ) := by
  have hi : Set.InjOn (reduce N) ↑(Cell.part (Residue.res M) (primeBox T) x) := by
    refine (Desieve.small_injective hN).mono ?_
    intro y hy
    exact box_mem.mpr (by linarith [part_small hy,Nat.cast_nonneg (α:=ℝ) T])
  let S := (Cell.part (Residue.res M) (primeBox T) x).image (reduce N)
  have h (y : Grid N) : ‖single N M T x y‖^k = if y ∈ S then 1 else 0 := by
    change ‖(if y ∈ S then (1:ℂ) else 0)‖^k = _
    split <;> simp [hk.ne']
  simp only [h,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  exact congrArg Nat.cast (card_image_of_injOn hi)

lemma class_upper {e : ℝ} (he : 0 < e) (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ x : Residue.Ring M, IsUnit x →
      ((Cell.part (Residue.res M) (primeBox T) x).card:ℝ) ≤
        (1+e)*share M T*rate M T := by
  let _ : NeZero M := ⟨hm.ne'⟩
  let _ : Finite (Residue.Ring M) := Residue.finite M
  refine eventually_all.mpr fun x => eventually_all.mpr fun hx => ?_
  filter_upwards [eventually_gt_atTop (1:ℕ),
    (cut_relative hm hx).eventually (gt_mem_nhds (lt_add_of_pos_right 1 he))]
    with T ht h
  have h' := (div_lt_iff₀ (mul_pos (rate_pos hm ht) (share_pos hm T))).mp h
  exact h'.le.trans_eq (by ring)

theorem single_bounds {e : ℝ} (he : 0 < e) (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ [DecidableEq (Residue.Ring M)] (N : ℕ) [NeZero N],
      32*T < N → ∀ x : Residue.Ring M, IsUnit x →
      (∑ y, ‖single N M T x y‖^2) ≤ (1+e)*share M T*rate M T ∧
        Desieve.fourth (share M T) (single N M T x) ≤ 1 := by
  filter_upwards [class_upper he hm,
    (rate_zero M).eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(1+e)))]
    with T hc hr dec N inst hN x hx
  have heq : dec = Classical.typeDecidableEq _ := Subsingleton.elim _ _
  subst dec
  have hs := share_pos hm T
  have hb := hc x hx
  have h₀ := (lt_div_iff₀ (by positivity : (0:ℝ) < 1+e)).mp hr
  have h₁ : (∑ y, ‖single N M T x y‖^4) ≤ share M T := by
    rw [single_norm_pow hN x (by decide)]
    linarith only [hb,mul_le_mul_of_nonneg_right h₀.le hs.le]
  refine ⟨(single_norm_pow hN x (by decide)).le.trans hb,?_⟩
  unfold Desieve.fourth
  exact Real.rpow_le_one (by positivity) ((div_le_one hs).mpr h₁) (by norm_num)

end NineCM.Packet

end
end

section

/-! From the comparison of each pair of screened tests to the Fourier gain bound. -/

noncomputable section
open Finset
open scoped Classical BigOperators ComplexConjugate

namespace NineCM.Fejer

open NineCM.Field NineCM.Sieve

variable {Γ ι : Type*} [AddCommGroup Γ] [Fintype Γ] [Fintype ι]

private def screenedMixture (a : ι → ℝ) (v : ι → Γ → ℝ) (g : ι → Γ → ℂ) : Γ → ℂ :=
  fun y => ∑ i, (v i y : ℂ) * (a i : ℂ) * g i y

private def screenedEnergy (a : ι → ℝ) (σ : Γ → ℝ) (v : ι → Γ → ℝ) (g : ι → Γ → ℂ) : ℝ :=
  ∑ y, σ y * ‖screenedMixture a v g y‖ ^ 2

omit [AddCommGroup Γ] in
private theorem screenedEnergy_nonneg (a : ι → ℝ) (σ : Γ → ℝ) (v : ι → Γ → ℝ)
    (g : ι → Γ → ℂ) (hσ : ∀ y, 0 ≤ σ y) : 0 ≤ screenedEnergy a σ v g :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hσ y) (sq_nonneg _)

private theorem gain_sq_le_screenedEnergy (F : Γ → ℂ) {a : ι → ℝ} {φ : ι → AddChar Γ ℂ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hφ : ∀ i ξ, 0 ≤ φ i ξ) {ρ : ℝ} (hρ : 0 < ρ)
    {σ : Γ → ℝ} {v : ι → Γ → ℝ} (hσ : ∀ y, 0 ≤ σ y)
    (hs : ∀ y, F y ≠ 0 → σ y = ρ⁻¹ ∧ ∀ i, v i y = 1) :
    gain F a φ ^ 2 ≤ ρ * (∑ y, ‖F y‖ ^ 2) * screenedEnergy a σ v (piece F φ) := by
  let W := screenedMixture a v (piece F φ)
  have hgain := gain_nonneg F ha hφ
  have hpair : (∑ y, W y * conj (F y)) = (gain F a φ : ℂ) := by
    rw [← gain_inner]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : F y = 0
    · simp [hy]
    · have hv := (hs y hy).2
      simp [W, screenedMixture, hv]
  let f (y : Γ) := Real.sqrt ρ * ‖F y‖
  let w (y : Γ) := Real.sqrt (σ y) * ‖W y‖
  have hp (y : Γ) : ‖W y * conj (F y)‖ = f y * w y := by
    rw [norm_mul, Complex.norm_conj]
    by_cases hy : F y = 0
    · simp [hy, f, w]
    · have hx : Real.sqrt ρ * Real.sqrt (σ y) = 1 := by
        rw [(hs y hy).1, ← Real.sqrt_mul hρ.le, mul_inv_cancel₀ hρ.ne', Real.sqrt_one]
      change ‖W y‖ * ‖F y‖ = (Real.sqrt ρ * ‖F y‖) * (Real.sqrt (σ y) * ‖W y‖)
      linear_combination -(‖W y‖ * ‖F y‖) * hx
  have hn := norm_sum_le Finset.univ (fun y => W y * conj (F y))
  rw [hpair, Complex.norm_real, Real.norm_of_nonneg hgain] at hn
  simp_rw [hp] at hn
  have hn' := (pow_le_pow_left₀ hgain hn 2).trans (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f w)
  have hf (y : Γ) : f y ^ 2 = ρ * ‖F y‖ ^ 2 := by
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt hρ.le]
  have hw (y : Γ) : w y ^ 2 = σ y * ‖W y‖ ^ 2 := by
    dsimp only [w]
    rw [mul_pow, Real.sq_sqrt (hσ y)]
  simp_rw [hf, hw, ← Finset.mul_sum] at hn'
  exact hn'

private theorem screenedMixture_normSq (a : ι → ℝ) (v : ι → ℝ) (g : ι → ℂ) :
    ((‖∑ i, (v i : ℂ) * (a i : ℂ) * g i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (a i : ℂ) * (a j : ℂ) * ((v i : ℂ) * (v j : ℂ)) * g i * conj (g j) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem sum_screenedMixture_ofReal {Δ : Type*} [Fintype Δ]
    (a : ι → ℝ) (g : ι → Δ → ℂ) (σ : Δ → ℝ) (v : ι → Δ → ℝ) :
    ((∑ y, σ y * ‖∑ i, (v i y : ℂ) * (a i : ℂ) * g i y‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (a i : ℂ) * (a j : ℂ) * ∑ y, ((σ y * v i y * v j y : ℝ) : ℂ) * g i y * conj (g j y) := by
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, screenedMixture_normSq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun y _ => by ring

private def selVector (U : Finset (Ideal O)) (D : ℕ) (B : ↥U.powerset) : ℝ :=
  Real.sqrt (selLaw U B.1) * selWeight U D B.1

private theorem selVector_dot (U : Finset (Ideal O)) (hU : ∀ P ∈ U, Prime P) (D E : ℕ) :
    (∑ B : ↥U.powerset, selVector U D B * selVector U E B) = selCov U D E := by
  rw [selCov, selMean, ← Finset.sum_coe_sort U.powerset
    (fun B : Finset (Ideal O) => selLaw U B * (selWeight U D B * selWeight U E B))]
  refine Finset.sum_congr rfl fun B _ => ?_
  unfold selVector
  rw [show Real.sqrt (selLaw U B.1) * selWeight U D B.1 *
      (Real.sqrt (selLaw U B.1) * selWeight U E B.1) =
      (Real.sqrt (selLaw U B.1)) ^ 2 * (selWeight U D B.1 * selWeight U E B.1) from by ring,
    Real.sq_sqrt (selLaw_nonneg hU B.1)]

private def modelEnergy (a : ι → ℝ) (g : ι → Γ → ℂ) (U : Finset (Ideal O)) (D : ι → ℕ) : ℝ :=
  ∑ y, ∑ B : ↥U.powerset, ‖∑ i, (selVector U (D i) B : ℂ) * (a i : ℂ) * g i y‖ ^ 2

private theorem modelEnergy_le (F : Γ → ℂ) {a : ι → ℝ} {φ : ι → AddChar Γ ℂ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hφ : ∀ i ξ, 0 ≤ φ i ξ) (hφsum : ∀ ξ, ∑ i, φ i ξ ≤ 1)
    (U : Finset (Ideal O)) (hU : ∀ P ∈ U, Prime P) (D : ι → ℕ) {L : ℝ}
    (hD : ∀ i, a i * selCov U (D i) (D i) ≤ L) :
    modelEnergy a (piece F φ) U D ≤ L * gain F a φ := by
  apply gain_gram F ha hφ hφsum (fun i (B : ↥U.powerset) => (selVector U (D i) B : ℂ))
  intro i
  have h (r : ℝ) : ‖(r : ℂ)‖ ^ 2 = r * r := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, pow_two]
  simp_rw [h, selVector_dot U hU]
  exact hD i

omit [AddCommGroup Γ] in
private theorem modelEnergy_ofReal (a : ι → ℝ) (g : ι → Γ → ℂ)
    (U : Finset (Ideal O)) (hU : ∀ P ∈ U, Prime P) (D : ι → ℕ) :
    (modelEnergy a g U D : ℂ) =
      ∑ i, ∑ j, (a i : ℂ) * (a j : ℂ) * ∑ y, (selCov U (D i) (D j) : ℂ) * g i y * conj (g j y) := by
  have hlocal (y : Γ) :
      ((∑ B : ↥U.powerset, ‖∑ i, (selVector U (D i) B : ℂ) * (a i : ℂ) * g i y‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, (a i : ℂ) * (a j : ℂ) * ((selCov U (D i) (D j) : ℂ) * g i y * conj (g j y)) := by
    simp only [Complex.ofReal_sum, screenedMixture_normSq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← selVector_dot U hU (D i) (D j), Complex.ofReal_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ => by push_cast; ring
  simp only [modelEnergy, Complex.ofReal_sum, hlocal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

omit [AddCommGroup Γ] in
private theorem screenedEnergy_sub_model_le (a : ι → ℝ) (ha : ∀ i, a i ∈ Set.Icc (0 : ℝ) 1)
    (σ : Γ → ℝ) (v : ι → Γ → ℝ) (g : ι → Γ → ℂ) (U : Finset (Ideal O))
    (hU : ∀ P ∈ U, Prime P) (D : ι → ℕ) {J : ℝ}
    (herr : ∀ i j, ‖∑ y, ((σ y * v i y * v j y - selCov U (D i) (D j) : ℝ) : ℂ) *
      g i y * conj (g j y)‖ ≤ J) :
    screenedEnergy a σ v g ≤ modelEnergy a g U D + (Fintype.card ι : ℝ) ^ 2 * J := by
  let E (i j : ι) : ℂ := ∑ y, ((σ y * v i y * v j y - selCov U (D i) (D j) : ℝ) : ℂ) *
    g i y * conj (g j y)
  have heq : ((screenedEnergy a σ v g - modelEnergy a g U D : ℝ) : ℂ) =
      ∑ i, ∑ j, (a i : ℂ) * (a j : ℂ) * E i j := by
    rw [Complex.ofReal_sub, modelEnergy_ofReal a g U hU, screenedEnergy]
    dsimp only [screenedMixture]
    rw [sum_screenedMixture_ofReal a g σ v, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    refine congrArg ((a i : ℂ) * (a j : ℂ) * ·) (Finset.sum_congr rfl fun y _ => ?_)
    push_cast
    ring
  have h (i j : ι) : ‖(a i : ℂ) * (a j : ℂ) * E i j‖ ≤ J := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (ha i).1, Real.norm_of_nonneg (ha j).1]
    have hab : a i * a j ≤ 1 := (mul_le_of_le_one_left (ha j).1 (ha i).2).trans (ha j).2
    exact (mul_le_of_le_one_left (norm_nonneg _) hab).trans (herr i j)
  have h' : ‖∑ i, ∑ j, (a i : ℂ) * (a j : ℂ) * E i j‖ ≤ (Fintype.card ι : ℝ) ^ 2 * J := by
    calc
      _ ≤ ∑ i, ‖∑ j, (a i : ℂ) * (a j : ℂ) * E i j‖ := norm_sum_le _ _
      _ ≤ ∑ i, ∑ j, ‖(a i : ℂ) * (a j : ℂ) * E i j‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ ≤ ∑ i : ι, ∑ _j : ι, J := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [← heq] at h'
  have h'' := (Complex.re_le_norm ((screenedEnergy a σ v g - modelEnergy a g U D : ℝ) : ℂ)).trans h'
  rw [Complex.ofReal_re] at h''
  linarith

private theorem gain_quadratic_absorb {b G ε : ℝ} (hb : 0 < b) (hε : 0 < ε)
    (h : G ^ 2 ≤ (2 + ε / 2) * b * G + (ε / 2) * b ^ 2) : G ≤ (2 + ε) * b := by
  by_contra! hg
  have hbG : b < G := (lt_mul_of_one_lt_left hb (by linarith)).trans hg
  have h₁ := mul_lt_mul_of_pos_right hg (hb.trans hbG)
  have h₂ := mul_lt_mul_of_pos_left hbG (show 0 < (ε / 2) * b by positivity)
  nlinarith

/-- An arbitrary prescribed gain error follows from sufficiently small mass, diagonal,
and pairwise comparison errors for a fixed finite set of tests. -/
theorem gain_le_budget_of_screened_comparison (ι : Type*) [Fintype ι] {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ {M T : ℕ}, 0 < M → 1 < T →
      ∀ {Γ : Type*} [AddCommGroup Γ] [Fintype Γ]
        (F : Γ → ℂ) (a : ι → ℝ) (φ : ι → AddChar Γ ℂ → ℝ)
        (U : Finset (Ideal O)) (ρ : ℝ) (D : ι → ℕ) (σ : Γ → ℝ) (v : ι → Γ → ℝ),
        (∀ i, a i ∈ Set.Icc (0 : ℝ) 1) → (∀ i ξ, 0 ≤ φ i ξ) → (∀ ξ, ∑ i, φ i ξ ≤ 1) →
        (∀ P ∈ U, Prime P) → 0 < ρ → (∀ y, 0 ≤ σ y) →
        (∀ y, F y ≠ 0 → σ y = ρ⁻¹ ∧ ∀ i, v i y = 1) →
        (∀ i, a i * selCov U (D i) (D i) * ρ ≤ (2 + e) * Supply.rate M T) →
        (∑ y, ‖F y‖ ^ 2) ≤ (1 + e) * Supply.share M T * Supply.rate M T →
        (∀ i j, ‖∑ y, ((σ y * v i y * v j y - selCov U (D i) (D j) : ℝ) : ℂ) *
          piece F φ i y * conj (piece F φ j y)‖ ≤ e * ρ⁻¹ * Supply.share M T * Supply.rate M T ^ 3) →
        gain F a φ ≤ (2 + ε) * Supply.budget M T := by
  let n := (Fintype.card ι : ℝ)
  let e := ε / (4 * (n ^ 2 + 2))
  have hden : 0 < 4 * (n ^ 2 + 2) := by positivity
  have he : 0 < e := div_pos hε hden
  have heq : e * (4 * (n ^ 2 + 2)) = ε := div_mul_cancel₀ _ hden.ne'
  have he₂ : 4 * e ≤ ε / 2 := by nlinarith [mul_nonneg he.le (sq_nonneg n)]
  have he₁ : e ≤ 1 := by linarith
  have hea : (1 + e) * (2 + e) ≤ 2 + ε / 2 := by
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁)]
  have heb : (1 + e) * n ^ 2 * e ≤ ε / 2 := by
    have h₁ : 2 * n ^ 2 * e ≤ ε / 2 := by nlinarith
    have h₂ : (1 + e) * (n ^ 2 * e) ≤ 2 * (n ^ 2 * e) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (sq_nonneg n) he.le)
    linarith
  refine ⟨e, he, he₁, ?_⟩
  intro M T hM hT Γ _ _ F a φ U ρ D σ v ha hφ hφsum hU hρ hσ hsup hdiag hmass herr
  let p := Supply.rate M T
  let s := Supply.share M T
  let B := Supply.budget M T
  let G := gain F a φ
  have hp : 0 < p := Supply.rate_pos hM hT
  have hs : 0 < s := Supply.share_pos hM T
  have hB : 0 < B := Supply.budget_pos hM hT
  have hG : 0 ≤ G := gain_nonneg F (fun i => (ha i).1) hφ
  have hBdef : B = p ^ 2 * s := rfl
  have hGram := modelEnergy_le F (fun i => (ha i).1) hφ hφsum U hU D
    (L := (2 + e) * p / ρ) (fun i => (le_div_iff₀ hρ).mpr (hdiag i))
  have hComp := screenedEnergy_sub_model_le a ha σ v (piece F φ) U hU D herr
  have hCS := gain_sq_le_screenedEnergy F (fun i => (ha i).1) hφ hρ hσ hsup
  have hPhys : screenedEnergy a σ v (piece F φ) ≤ ((2 + e) * p / ρ) * G + n ^ 2 * (e * ρ⁻¹ * s * p ^ 3) :=
    hComp.trans (add_le_add_left hGram _)
  have hNorm := hmass
  have hSq : G ^ 2 ≤ (1 + e) * (2 + e) * B * G + (1 + e) * n ^ 2 * e * B ^ 2 := by
    calc
      _ ≤ ρ * (∑ y, ‖F y‖ ^ 2) * screenedEnergy a σ v (piece F φ) := hCS
      _ ≤ ρ * ((1 + e) * s * p) * screenedEnergy a σ v (piece F φ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNorm hρ.le) (screenedEnergy_nonneg _ _ _ _ hσ)
      _ ≤ ρ * ((1 + e) * s * p) * (((2 + e) * p / ρ) * G + n ^ 2 * (e * ρ⁻¹ * s * p ^ 3)) :=
        mul_le_mul_of_nonneg_left hPhys (by positivity)
      _ = _ := by rw [hBdef]; field_simp [hρ.ne']
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hea hB.le) hG
  have h₂ := mul_le_mul_of_nonneg_right heb (sq_nonneg B)
  exact gain_quadratic_absorb hB hε (hSq.trans (add_le_add h₁ h₂))

/-- A common weight gives a direct bound on the physical norm, before the
Cauchy inequality against the prime indicator. -/
theorem screened_fixed (F : Γ → ℂ) {d : ℝ} {φ : ι → AddChar Γ ℂ → ℝ}
    (hd : d ∈ Set.Icc (0:ℝ) 1) (hφ : ∀ i ξ, 0 ≤ φ i ξ)
    (hφsum : ∀ ξ, ∑ i, φ i ξ ≤ 1)
    (U : Finset (Ideal O)) (hU : ∀ P ∈ U, Prime P) (D : ℕ)
    (σ v : Γ → ℝ) {p ρ s a e : ℝ} (hp : 0 < p) (hρ : 0 < ρ) (hs : 0 < s)
    (he : e ≤ a) (hn : (Fintype.card ι : ℝ)^2 * e ≤ a)
    (hdiag : d * selCov U D D * ρ ≤ (2+e)*p)
    (herr : ∀ i j, ‖∑ y, ((σ y * v y * v y - selCov U D D : ℝ) : ℂ) *
      piece F φ i y * conj (piece F φ j y)‖ ≤ e * ρ⁻¹ * s * p^3) :
    ρ * (∑ y, σ y * ‖(v y : ℂ) * ∑ i, (d : ℂ) * piece F φ i y‖^2) ≤
      (2+a)*p*gain F (fun _ => d) φ + a*p*(p^2*s) := by
  let A (_ : ι) := d
  let G := gain F A φ
  have hG : 0 ≤ G := gain_nonneg F (fun _ => hd.1) hφ
  have hGram := modelEnergy_le F (a := A) (fun _ => hd.1) hφ hφsum U hU (fun _ => D)
    (L := (2+e)*p/ρ) (fun _ => (le_div_iff₀ hρ).mpr hdiag)
  have hComp := screenedEnergy_sub_model_le A (fun _ => hd) σ (fun _ => v) (piece F φ)
    U hU (fun _ => D) herr
  calc
    _ = ρ * screenedEnergy A σ (fun _ => v) (piece F φ) := by
      simp only [screenedEnergy,screenedMixture,A,mul_sum,mul_assoc]
    _ ≤ ρ * ((2+e)*p/ρ*G + (Fintype.card ι : ℝ)^2 * (e*ρ⁻¹*s*p^3)) :=
      mul_le_mul_of_nonneg_left (hComp.trans (add_le_add_left hGram _)) hρ.le
    _ = (2+e)*p*G + ((Fintype.card ι : ℝ)^2*e)*p*(p^2*s) := by
      field_simp
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_right he _) hp.le) hG)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hp.le) (by positivity))

end NineCM.Fejer

end
end
