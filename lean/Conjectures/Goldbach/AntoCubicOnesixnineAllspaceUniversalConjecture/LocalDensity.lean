import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.PrimeReplacement
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.FourierTools
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.OrderSummation
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.SmallConductors
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.BoxControl
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.SievePrelim
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.LocalWave
import Mathlib.Algebra.Group.Pi.Units
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.UnitPrimes

section

/-!
Averaging physical atoms with the label ratios. Each atom is supported
in a single class in the threefold box, so the fourth moment also gives
a second moment with a level-independent constant.
-/
open Finset NumberField Filter
open scoped Classical BigOperators ComplexConjugate
noncomputable section
namespace Cubic169.Packet

open Edge Supply Cubic169.Field
open Fejer

variable {N M T : ℕ} [NeZero N] {x : O}
  {q : Finset (Grid N) → (Grid N → Triple) → Prop} {r : ℝ}
  {ι : Type} [Fintype ι] [Nonempty ι]

lemma cell_bound {M : ℕ} (hm : 0 < M) :
    ∀ᶠ T : ℕ in atTop, ∀ N : ℕ, ∀ x : O, ((Band.cell N M T x).card:ℝ) ≤ 54 * share M T := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (12*(M:ℝ)^4))] with T hT
  intro N x
  have hp : ∀ p ∈ (∅ : Band.Factors), Prime p := by simp
  have h : 12 * (M:ℝ)^4 * (Sieve.period ∅:ℝ)^2 ≤ 2*((3*T:ℕ):ℝ)+1 := by
    simp only [Sieve.period,prod_empty,Nat.cast_one,one_pow,mul_one,Nat.cast_mul,Nat.cast_ofNat]
    change 12 * (M:ℝ)^4 ≤ (T:ℝ) at hT
    linarith [Nat.cast_nonneg (α:=ℝ) T]
  have hs := Desieve.crt_cost hm hp (by simp) (3*T) x
  have hb := Desieve.edge_error hm hp h
  simp only [prod_empty,sum_const,nsmul_eq_mul,mul_one] at hs hb
  apply (Nat.cast_le.mpr card_image_le).trans
  have hv : Sieve.boxVolume (3*T) M ≤ 27 * share M T := Desieve.volume_three M T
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
  refine Envelope.mix p (fun _ => by unfold p; positivity) ht fun i => ?_
  refine (Envelope.scale _ (.atom (hf i))).mono ?_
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
    (hl : ((Band.cell N M T x).card:ℝ) ≤ 54 * share M T)
    (hs : ∀ u ∉ Band.cell N M T x, f u = 0)
    (h : (∑ u, ‖f u‖^4) ≤ share M T * r^4) :
    Desieve.fourth (share M T) f ≤ r ∧ (∑ u, ‖f u‖^2) ≤ share M T * (3*r)^2 := by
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

end Cubic169.Packet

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
namespace Cubic169.Packet

open Edge Supply Cubic169.Field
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
      (27*D)^(1/4:ℝ) * rate M T := by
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
    (x : O) (hcard : ((Band.cell N M T x).card:ℝ) ≤ 54 * share M T)
    (hc : ∀ a : Orders.Label E, Packet.proportion t η T E a ≤ 1)
    (hs : ∀ a : Orders.Label E, Local T M (satellites t η T E a z))
    (hf : ∀ a : Orders.Label E,
      RegularFibre R T ζ K (K*E) (satellites t η T E a z) id)
    (hg : ∀ a : Orders.Label E,
      Desieve.fourth (share M T) (slide (satellites t η T E a z)
        (single N M T (Ideal.Quotient.mk (modulus M) x))) ≤ D * rate M T) :
    Control R T M E N t η ζ K (3*D) z x := by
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
  have hd : D * rate M T ≤ 3 * D * rate M T := by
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

end Cubic169.Packet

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
namespace Cubic169.Packet

open Edge Supply Cubic169.Field
open Fejer Orders

variable {t η : ℝ} {z : Triple}

lemma local_late (r : Root t) (hη : regular η) (hz : z ≠ 0) (R : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ a : Orders.Label (exponent R),
      Local T (mainModulus R) (satellites t η T (exponent R) a z) := by
  let _ : NeZero (exponent R) := ⟨(exponent_pos R).ne'⟩
  have he := exponent_even R
  have hu := (poweredOrder_eq_one_iff _ _).mp (poweredOrder_mainModulus R)
  filter_upwards [r.packet_pos hη (labelMap_surjective (exponent R)),
    r.satellites_short hη z,tendsto_natCast_atTop_atTop.eventually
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
  obtain ⟨C,hC,h⟩ := r.satellites_fibre hη
  refine ⟨max 1 C,le_max_left _ _,?_⟩
  filter_upwards [Sieve.goodAt.fixed_avoid hz] with R hR
  let _ : NeZero (exponent R) := ⟨(exponent_pos R).ne'⟩
  filter_upwards [h (exponent R) (exponent_even R),eventually_ge_atTop 2] with T hT ht
  intro ζ a p hp v
  have hl := logSize_pos ht
  have hx := hT a p (Ideal.isPrime_of_prime hp.prime) hp.prime.ne_zero ζ hp.2.2 z
    (hR ζ p hp) v
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [mul_div_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

def Diagonal (R : ℕ) (ζ ε : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ᶠ T : ℕ in atTop, ∀ Y N : ℕ, Sieve.selLevel a T ≤ N →
    a * Sieve.selCov (Sieve.roughPrimes R ζ Y N) (Sieve.selLevel a T) (Sieve.selLevel a T) *
      Sieve.primeDensity (Sieve.sharpPrimes R ζ Y) ≤ (2+ε) * rate (mainModulus R) T

theorem inputs (r : Root t) (hη : regular η) (hz : z ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ ζ ∈ Set.Ioo (0:ℝ) 4, ∃ K : ℝ, 1 ≤ K ∧ ∃ D : ℝ, 0 < D ∧
      ∀ᶠ R : ℕ in atTop, Diagonal R ζ ε ∧
      ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] [NeZero (exponent R)]
        [DecidableEq (Residue.Ring (mainModulus R))], 32*T < N → ∀ x : O,
        Control R T (mainModulus R) (exponent R) N t η ζ K D z x := by
  obtain ⟨β,hβ,hd⟩ := Sieve.sharp_diagonal he
  obtain ⟨ζ,hζ,hl⟩ := mainModulus_order_loss hβ
  obtain ⟨C,hC,hf⟩ := Sieve.satellites_fourth r hη hz hζ.1 hζ.2 β
  obtain ⟨K,hK,hk⟩ := fibre_late r hη hz
  refine ⟨ζ,hζ,K,hK,3*(27*C)^(1/4:ℝ),by positivity,?_⟩
  filter_upwards [hd,hl,hf,hk] with R hdiag hloss hfour hfib
  refine ⟨hdiag ζ hloss,?_⟩
  let _ : NeZero (exponent R) := ⟨(exponent_pos R).ne'⟩
  have hm := mainModulus_pos R
  filter_upwards [hfour hloss,hfib,local_late r hη hz R,cell_bound hm,
    proportion_atTop r hη (exponent R),eventually_gt_atTop 1] with T h₄ hq hs hb hc ht
  intro N _ _ _ hN x
  refine control hm ht hN hz (by positivity) x (hb _ x) hc hs (hq ζ) ?_
  intro a
  exact slide_norm_bound (hs a) hN hm ht _ hC (h₄ (3*T) (by omega) a _)

end Cubic169.Packet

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
namespace Cubic169.Packet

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

end Cubic169.Packet

end
end

section

/-! From the comparison of each pair of screened tests to the Fourier gain bound. -/

noncomputable section
open Finset
open scoped Classical BigOperators ComplexConjugate

namespace Cubic169.Fejer

open Cubic169.Field Cubic169.Sieve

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

end Cubic169.Fejer

end
end

section

/-! The squarefree ideal cut out by the powered units and its residue ring. -/

noncomputable section
open scoped Classical BigOperators

namespace Cubic169.Orders

open Cubic169.Field Cubic169.Fejer

theorem turnDifference_mem_of_poweredOrder_one {E : ℕ} {I : Ideal O}
    (h : poweredOrder E I = 1) : turnDifference E ∈ I := by
  have ht := (poweredOrder_eq_one_iff E I).mp h turn
  have hval := congrArg (fun v : (O ⧸ I)ˣ => (v : O ⧸ I)) ht
  change ((residueUnit I (turn ^ E) : (O ⧸ I)ˣ) : O ⧸ I) = 1 at hval
  rw [map_pow, Units.val_pow_eq_pow_val, residueUnit_turn_val, ← turnU_val] at hval
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  simpa only [turnDifference, map_sub, map_pow, map_one] using sub_eq_zero.mpr hval

def periodIdealFactors (E : ℕ) : Finset (Ideal O) :=
  (primeDivisors (turnDifference E)).filter (fun I => poweredOrder E I = 1)

theorem mem_periodIdealFactors {E : ℕ} (hE : 0 < E) {I : Ideal O} :
    I ∈ periodIdealFactors E ↔ I.IsPrime ∧ I ≠ ⊥ ∧ poweredOrder E I = 1 := by
  constructor
  · intro hI
    obtain ⟨hdiv, hpow⟩ := Finset.mem_filter.mp hI
    obtain ⟨hprime, hmem⟩ := (mem_primeDivisors (turnDifference_ne_zero hE)).mp hdiv
    refine ⟨hprime, ?_, hpow⟩
    intro hbot
    exact turnDifference_ne_zero hE (by simpa only [hbot, Ideal.mem_bot] using hmem)
  · rintro ⟨hprime, _, hpow⟩
    exact Finset.mem_filter.mpr ⟨(mem_primeDivisors (turnDifference_ne_zero hE)).mpr
      ⟨hprime, turnDifference_mem_of_poweredOrder_one hpow⟩, hpow⟩

theorem primeFamily_periodIdealFactors {E : ℕ} (hE : 0 < E) : PrimeFamily (periodIdealFactors E) :=
  fun _ hI => ⟨((mem_periodIdealFactors hE).mp hI).1, ((mem_periodIdealFactors hE).mp hI).2.1⟩

theorem primeFamily_primesAbove {M : ℕ} (hM : 0 < M) : PrimeFamily (primesAbove M) := by
  intro I hI
  obtain ⟨hprime, hmem⟩ := (mem_primesAbove hM).mp hI
  exact ⟨hprime, fun hbot => (Nat.cast_ne_zero.mpr hM.ne' : (M : O) ≠ 0)
    (by simpa only [hbot, Ideal.mem_bot] using hmem)⟩

def periodIdeal (E : ℕ) : Ideal O := ∏ I ∈ periodIdealFactors E, I

theorem primeFamily_isCoprime {s : Finset (Ideal O)} (hs : PrimeFamily s) :
    (s : Set (Ideal O)).Pairwise IsCoprime := by
  intro I hI J hJ hne
  refine Ideal.coprime_of_no_prime_ge fun P hIP hJP hP => hne ?_
  exact ((hs I hI).1.isMaximal (hs I hI).2).eq_of_le hP.ne_top hIP |>.trans
    ((((hs J hJ).1.isMaximal (hs J hJ).2).eq_of_le hP.ne_top hJP).symm)

theorem periodIdeal_eq_iInf {E : ℕ} (hE : 0 < E) :
    periodIdeal E = ⨅ I ∈ periodIdealFactors E, I :=
  Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := id) (primeFamily_isCoprime (primeFamily_periodIdealFactors hE))

theorem poweredOrder_periodIdeal {E : ℕ} (hE : 0 < E) : poweredOrder E (periodIdeal E) = 1 := by
  rw [periodIdeal_eq_iInf hE]
  exact poweredOrder_iInf E (fun I hI => ((mem_periodIdealFactors hE).mp hI).2.2)

theorem periodIdeal_ne_bot {E : ℕ} (hE : 0 < E) : periodIdeal E ≠ ⊥ := by
  have ht := turnDifference_mem_of_poweredOrder_one (poweredOrder_periodIdeal hE)
  intro hbot
  exact turnDifference_ne_zero hE (by simpa only [hbot, Ideal.mem_bot] using ht)

theorem periodIdeal_log_absNorm_le {E : ℕ} (hE : 0 < E) :
    Real.log ((periodIdeal E).absNorm : ℝ) ≤ 18 * E * Real.log 2 := by
  have ht := turnDifference_mem_of_poweredOrder_one (poweredOrder_periodIdeal hE)
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr ht)
  have hpos := Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
    (Ideal.span_singleton_eq_bot.not.mpr (turnDifference_ne_zero hE))
  have hn := (Nat.le_of_dvd hpos hd).trans (absNorm_turnDifference_le hE)
  have hp : 0 < ((periodIdeal E).absNorm : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (periodIdeal_ne_bot hE))
  have h := Real.log_le_log hp (by exact_mod_cast hn : ((periodIdeal E).absNorm : ℝ) ≤ (2 : ℝ) ^ (18 * E))
  simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] using h

theorem small_mem_periodIdealFactors {R E : ℕ} (hE : 0 < E) (hlcm : Nat.lcmUpto R ∣ E)
    {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) (hP : I.absNorm ≤ R + 1) :
    I ∈ periodIdealFactors E :=
  (mem_periodIdealFactors hE).mpr ⟨hI, hI₀, lcm_poweredOrder_one_of_small_norm hlcm hI hI₀ hP⟩

theorem fixed_prime_divisor_mem_periodIdealFactors {x : O} (hx : x ≠ 0)
    {R E : ℕ} (hE : 0 < E) (hlcm : Nat.lcmUpto R ∣ E) (hR : ((Algebra.norm ℤ x : ℤ)).natAbs ≤ R + 1)
    {I : Ideal O} (hI : I ∈ primeDivisors x) : I ∈ periodIdealFactors E := by
  obtain ⟨hIp, him⟩ := (mem_primeDivisors hx).mp hI
  have hI₀ : I ≠ ⊥ := fun h => hx (by simpa only [h, Ideal.mem_bot] using him)
  apply small_mem_periodIdealFactors hE hlcm hIp hI₀
  have hpos := Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
    (Ideal.span_singleton_eq_bot.not.mpr hx)
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr him)
  rw [← Ideal.absNorm_span_singleton] at hR
  exact (Nat.le_of_dvd hpos hd).trans hR

def periodIdealQuotientEquiv {E : ℕ} (hE : 0 < E) :
    (O ⧸ periodIdeal E) ≃+* (∀ I : ↥(periodIdealFactors E), O ⧸ I.1) := by
  have hi : (⨅ I : ↥(periodIdealFactors E), I.1) = ⨅ I ∈ periodIdealFactors E, I := by
    ext x
    simp only [Ideal.mem_iInf]
    exact ⟨fun h I hI => h ⟨I, hI⟩, fun h I => h I.1 I.2⟩
  rw [periodIdeal_eq_iInf hE, ← hi]
  have hc : Pairwise (Function.onFun IsCoprime (fun I : ↥(periodIdealFactors E) => I.1)) :=
    fun I J hne => primeFamily_isCoprime (primeFamily_periodIdealFactors hE) I.2 J.2
      (fun he => hne (Subtype.ext he))
  exact Ideal.quotientInfRingEquivPiQuotient _ hc

theorem periodIdeal_units_card {E : ℕ} (hE : 0 < E) :
    Nat.card (O ⧸ periodIdeal E)ˣ = ∏ I ∈ periodIdealFactors E, (I.absNorm - 1) := by
  let s := periodIdealFactors E
  let _ : Fintype ↥s := s.fintypeCoeSort
  let _ (I : ↥s) := Ideal.finiteQuotientOfFreeOfNeBot I.1 (primeFamily_periodIdealFactors hE I.1 I.2).2
  let e := (Units.mapEquiv (periodIdealQuotientEquiv hE).toMulEquiv).trans MulEquiv.piUnits
  rw [Nat.card_congr e.toEquiv, Nat.card_pi]
  change (∏ I : ↥s, Nat.card (O ⧸ I.1)ˣ) = _
  rw [show (∏ I : ↥s, Nat.card (O ⧸ I.1)ˣ) = ∏ I : ↥s, (I.1.absNorm - 1) from by
    refine Finset.prod_congr rfl fun I _ => ?_
    exact local_unit_card I.1 (primeFamily_periodIdealFactors hE I.1 I.2).1 (primeFamily_periodIdealFactors hE I.1 I.2).2]
  exact Finset.prod_coe_sort s (fun I : Ideal O => I.absNorm - 1)

theorem periodIdeal_units_density {E : ℕ} (hE : 0 < E) :
    (Nat.card (O ⧸ periodIdeal E)ˣ : ℝ) / ((periodIdeal E).absNorm : ℝ) =
      ∏ I ∈ periodIdealFactors E, (1 - 1 / (I.absNorm : ℝ)) := by
  rw [periodIdeal_units_card hE, periodIdeal, map_prod, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun I hI => ?_
  have hp := prime_absNorm_ge_two (primeFamily_periodIdealFactors hE I hI).1 (primeFamily_periodIdealFactors hE I hI).2
  have h₁ : 1 ≤ I.absNorm := by omega
  have h₀ : (I.absNorm : ℝ) ≠ 0 := by exact_mod_cast (show I.absNorm ≠ 0 by omega)
  rw [Nat.cast_sub h₁, Nat.cast_one, sub_div, div_self h₀]

theorem mainModulus_factors_eq_periodIdealFactors (R : ℕ) :
    primesAbove (mainModulus R) = periodIdealFactors (exponent R) := by
  ext I
  constructor
  · intro hI
    obtain ⟨hp, hn⟩ := primeFamily_primesAbove (mainModulus_pos R) I hI
    exact (mem_periodIdealFactors (exponent_pos R)).mpr ⟨hp, hn, (poweredOrder_exponent_one_iff_mem hp hn).mpr hI⟩
  · intro hI
    obtain ⟨hp, hn, hpow⟩ := (mem_periodIdealFactors (exponent_pos R)).mp hI
    exact (poweredOrder_exponent_one_iff_mem hp hn).mp hpow

end Cubic169.Orders

end
end

section

/-! The extra primes in the period modulus have bounded reciprocal mass. -/

noncomputable section
open Filter
open scoped Classical BigOperators Topology

namespace Cubic169.Orders

open Cubic169.Field

theorem degreeOne_polynomial_band_le {X : ℝ} (hX : Real.exp 1 ≤ X) (hX₂ : 2 ≤ X) (C : ℕ)
    (s : Finset (Ideal O)) (hs : ∀ I ∈ s, I.absNorm.Prime ∧ X < I.absNorm ∧ (I.absNorm : ℝ) ≤ X ^ C) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ 24 * (1 + (C : ℝ) / Real.log 2) := by
  have hX₀ : 0 < X := by linarith
  have hX₁ : 1 ≤ X := by linarith
  have hlog₁ : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hX
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let N := ⌈Real.log (X ^ C) / Real.log 2⌉₊
  have hN : X ^ C ≤ dyadicPoint X N := by
    have h := dyadicPoint_nat_log_cover (one_le_pow₀ hX₁ : 1 ≤ X ^ C) 1 (by decide)
    have hh : dyadicPoint 1 N ≤ dyadicPoint X N := by
      unfold dyadicPoint
      gcongr
    exact h.trans hh
  rw [sum_dyadic_of_window s (fun I => (I.absNorm : ℝ)) (fun I => 1 / (I.absNorm : ℝ)) hX₀.le N
    (fun I hI => ⟨(hs I hI).2.1, (hs I hI).2.2.trans hN⟩)]
  have hb (j : ℕ) :
      (∑ I ∈ dyadicBand s (fun I => (I.absNorm : ℝ)) (dyadicPoint X j), 1 / (I.absNorm : ℝ)) ≤
        24 / Real.log X := by
    let Z := dyadicPoint X j
    let t := dyadicBand s (fun I => (I.absNorm : ℝ)) Z
    have hXZ : X ≤ Z := dyadicPoint_ge hX₀.le j
    have hZ₁ : 1 < Z := (by linarith : 1 < X).trans_le hXZ
    have hZlog := Real.log_le_log hX₀ hXZ
    have hp (I : Ideal O) (hI : I ∈ t) := (hs I (mem_dyadicBand.mp hI).1).1
    refine (degreeOne_weight_le (primeFamily_of_degreeOne hp) hp (fun p => 1 / (p : ℝ))
      (fun _ => by positivity)).trans ?_
    have hsmall : (1 : ℝ) ≤ Real.sqrt Z :=
      (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
    have h := primeAP_reciprocal_small_modulus primePowerPeriod_one hZ₁
      (by simpa only [Nat.cast_one] using hsmall)
      (s := t.image Ideal.absNorm) (fun p hp' => by
        obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hp'
        exact ⟨hp I hI, Nat.modEq_one, (mem_dyadicBand.mp hI).2⟩)
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by
      rw [Nat.cast_one, one_mul, ← mul_div_assoc, show (3 : ℝ) * 8 = 24 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hZlog)
  apply (Finset.sum_le_sum (fun j _ => hb j)).trans
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hceil := (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (one_le_pow₀ hX₁ : 1 ≤ X ^ C)) hlog₂.le)).le
  have hceil' : (N : ℝ) ≤ (C : ℝ) * Real.log X / Real.log 2 + 1 := by
    simpa only [← Real.log_pow] using hceil
  refine (mul_le_mul_of_nonneg_right hceil' (by positivity : 0 ≤ 24 / Real.log X)).trans ?_
  have hh : 1 / Real.log X ≤ 1 := (div_le_one (by linarith)).mpr hlog₁
  have hh' := mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 24)
  rw [show ((C : ℝ) * Real.log X / Real.log 2 + 1) * (24 / Real.log X) =
      24 * ((C : ℝ) / Real.log 2) + 24 * (1 / Real.log X) by field_simp [hlog₂.ne', (show Real.log X ≠ 0 by linarith)]]
  linarith

theorem period_prime_extra_mass {A : ℝ} (hA : 0 ≤ A) :
    ∃ B : ℝ, ∀ᶠ R : ℕ in atTop,
      ∀ E : ℕ, 0 < E → Real.log E ≤ (R : ℝ) ^ A →
      ∀ s : Finset (Ideal O), PrimeFamily s →
        (∀ I ∈ s, (R : ℝ) < I.absNorm ∧ poweredOrder E I = 1) →
        (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ B := by
  obtain ⟨C, hC⟩ := exists_nat_gt (max (3 : ℝ) (4 * (A + 1)))
  have hC₃ : 3 ≤ C := by exact_mod_cast (le_max_left _ _).trans hC.le
  have hAC := (le_max_right _ _).trans hC.le
  refine ⟨24 + 24 * (1 + (C : ℝ) / Real.log 2) + |tailPowerCoeff| + tailLogCoeff A / (C : ℝ), ?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Real.exp 1)] with R hR hRexp
  intro E hE hlog s hs hh
  let degreeOne (I : Ideal O) := I.absNorm.Prime
  let s₁ := s.filter degreeOne
  let s₂ := s.filter (fun I => ¬ degreeOne I)
  let near (I : Ideal O) := (I.absNorm : ℝ) ≤ (R : ℝ) ^ C
  have hR₁ : (1 : ℝ) ≤ R := by linarith
  have hX : (2 : ℝ) ≤ (R : ℝ) ^ C := hR.trans (le_self_pow₀ hR₁ (by omega : C ≠ 0))
  have ht₂ := higherDegree_tail_quantitative (s := s₂) (fun I hI => hs I (Finset.mem_filter.mp hI).1)
    (fun I hI => (Finset.mem_filter.mp hI).2) hR₁ (fun I hI => (hh I (Finset.mem_filter.mp hI).1).1)
  have h₂ := ht₂.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_one_of_one_le_of_nonpos hR₁ (by norm_num : -(1 / 2 : ℝ) ≤ 0)) (by norm_num : (0 : ℝ) ≤ 24))
  have hnear := degreeOne_polynomial_band_le hRexp hR C (s₁.filter near) (fun I hI => by
    obtain ⟨hI', hP⟩ := Finset.mem_filter.mp hI
    obtain ⟨hI'', hD⟩ := Finset.mem_filter.mp hI'
    exact ⟨hD, (hh I hI'').1, hP⟩)
  have ht₁ := small_powered_order_tail hE hX (ζ := 0) le_rfl (by norm_num)
    (s := s₁.filter (fun I => ¬ near I)) (fun I hI => by
      obtain ⟨hI', hP⟩ := Finset.mem_filter.mp hI
      obtain ⟨hI'', hD⟩ := Finset.mem_filter.mp hI'
      exact ⟨hD, lt_of_not_ge hP, by rw [(hh I hI'').2, Nat.cast_one, Real.rpow_zero]⟩)
  have htail := ht₁.trans (smallPoweredTailBound_le hE hA hRexp hC₃ hAC hlog)
  have habs : tailPowerCoeff / (R : ℝ) ≤ |tailPowerCoeff| :=
    (div_le_div_of_nonneg_right (le_abs_self _) (by linarith)).trans
      (div_le_self (abs_nonneg _) hR₁)
  rw [← Finset.sum_filter_add_sum_filter_not s degreeOne]
  change (∑ I ∈ s₁, 1 / (I.absNorm : ℝ)) + (∑ I ∈ s₂, 1 / (I.absNorm : ℝ)) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s₁ near]
  linarith

theorem mainModulus_extra_prime_mass :
    ∃ B : ℝ, ∀ᶠ R : ℕ in atTop,
      (∑ I ∈ (primesAbove (mainModulus R)).filter (fun I => R < I.absNorm), 1 / (I.absNorm : ℝ)) ≤ B := by
  obtain ⟨B, hB⟩ := period_prime_extra_mass (A := 2) (by norm_num)
  refine ⟨B, ?_⟩
  filter_upwards [hB, exponent_log_quadratic] with R hR hlog
  let s := (primesAbove (mainModulus R)).filter (fun I => R < I.absNorm)
  have hfam := primeFamily_primesAbove (mainModulus_pos R)
  have hlog' : Real.log (exponent R : ℝ) ≤ (R : ℝ) ^ (2 : ℝ) := by simpa using hlog
  refine hR (exponent R) (exponent_pos R) hlog' s (fun I hI => hfam I (Finset.mem_filter.mp hI).1) ?_
  intro I hI
  obtain ⟨hM, hP⟩ := Finset.mem_filter.mp hI
  exact ⟨by exact_mod_cast hP, (poweredOrder_exponent_one_iff_mem (hfam I hM).1 (hfam I hM).2).mpr hM⟩

theorem all_small_prime_mass {R : ℝ} (hR : Real.exp 1 ≤ R) (s : Finset (Ideal O))
    (hs : PrimeFamily s) (hP : ∀ I ∈ s, (I.absNorm : ℝ) ≤ R) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ 3 * progressionCoeff R + 24 := by
  let good (I : Ideal O) := I.absNorm.Prime
  rw [← Finset.sum_filter_add_sum_filter_not s good]
  refine add_le_add (degreeOne_reciprocal_le hR _ (fun I hI => by
    obtain ⟨hI', hi⟩ := Finset.mem_filter.mp hI
    exact ⟨hi, hP I hI'⟩)) ?_
  have h := higherDegree_tail_quantitative (s := s.filter (fun I => ¬ good I))
    (fun I hI => hs I (Finset.mem_filter.mp hI).1) (fun I hI => (Finset.mem_filter.mp hI).2)
    (z := 1) le_rfl (fun I hI => by
      obtain ⟨hI', _⟩ := Finset.mem_filter.mp hI
      have h₂ := prime_absNorm_ge_two (hs I hI').1 (hs I hI').2
      exact_mod_cast (show 1 < I.absNorm by omega))
  simpa using h

def primeProductDensity (s : Finset (Ideal O)) : ℝ := ∏ I ∈ s, (1 - 1 / (I.absNorm : ℝ))

theorem primeProductDensity_pos {s : Finset (Ideal O)} (hs : PrimeFamily s) : 0 < primeProductDensity s := by
  apply Finset.prod_pos
  intro I hI
  have h₂ : (2 : ℝ) ≤ I.absNorm := by exact_mod_cast prime_absNorm_ge_two (hs I hI).1 (hs I hI).2
  exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))

theorem neg_log_primeProductDensity_le {s : Finset (Ideal O)} (hs : PrimeFamily s) :
    -Real.log (primeProductDensity s) ≤ 2 * ∑ I ∈ s, 1 / (I.absNorm : ℝ) := by
  have hx (I : Ideal O) (hI : I ∈ s) : (2 : ℝ) ≤ I.absNorm := by
    exact_mod_cast prime_absNorm_ge_two (hs I hI).1 (hs I hI).2
  have hpos (I : Ideal O) (hI : I ∈ s) : 0 < 1 - 1 / (I.absNorm : ℝ) :=
    sub_pos.mpr ((div_lt_one (by linarith [hx I hI])).mpr (by linarith [hx I hI]))
  rw [primeProductDensity, Real.log_prod (fun I hI => (hpos I hI).ne'), ← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun I hI => ?_
  let p := (I.absNorm : ℝ)
  have hp₂ : 2 ≤ p := hx I hI
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  have hl := Real.one_sub_inv_le_log_of_pos (hpos I hI)
  change -Real.log (1 - 1 / p) ≤ 2 * (1 / p)
  have heq : (1 - 1 / p)⁻¹ - 1 = 1 / (p - 1) := by
    have hne : 1 - 1 / p ≠ 0 := (hpos I hI).ne'
    field_simp [hne, hp₀.ne', hp₁.ne']
    ring
  have hi : -Real.log (1 - 1 / p) ≤ (1 - 1 / p)⁻¹ - 1 := by linarith
  rw [heq] at hi
  apply hi.trans
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hp₁ hp₀]
  linarith

theorem mainModulus_prime_product_bound {D : ℝ} (hD : 0 ≤ D) :
    ∃ K > 0, ∀ᶠ R : ℕ in atTop,
      (primeProductDensity (primesAbove (mainModulus R))) ^ (-D) ≤
        K * (Real.log R) ^ (24 * D / Real.log 2) := by
  obtain ⟨B, hB⟩ := mainModulus_extra_prime_mass
  let C := B + 24 + 3 * progressionLogCoeff 0
  refine ⟨Real.exp (2 * D * C), Real.exp_pos _, ?_⟩
  filter_upwards [hB, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Real.exp 1)] with R hBR hR
  let s := primesAbove (mainModulus R)
  let large (I : Ideal O) := R < I.absNorm
  have hfam := primeFamily_primesAbove (mainModulus_pos R)
  have hlog : 0 < Real.log R := Real.log_pos ((Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hR)
  have hsmall := all_small_prime_mass hR (s.filter (fun I => ¬ large I))
    (fun I hI => hfam I (Finset.mem_filter.mp hI).1) (fun I hI => by
      have hh := le_of_not_gt (Finset.mem_filter.mp hI).2
      exact_mod_cast hh)
  have hsum : (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ B + (3 * progressionCoeff R + 24) := by
    rw [← Finset.sum_filter_add_sum_filter_not s large]
    exact add_le_add hBR hsmall
  have hprod := primeProductDensity_pos hfam
  have h₁ := (neg_log_primeProductDensity_le hfam).trans (mul_le_mul_of_nonneg_left hsum (by norm_num))
  have h₂ := mul_le_mul_of_nonneg_left h₁ hD
  have h₃ : -D * Real.log (primeProductDensity s) ≤ 2 * D * C + (24 * D / Real.log 2) * Real.log (Real.log R) := by
    convert h₂ using 1
    · ring
    · dsimp only [C, progressionCoeff, progressionLogCoeff]
      ring
  change (primeProductDensity s) ^ (-D) ≤ _
  rw [Real.rpow_def_of_pos hprod, Real.rpow_def_of_pos hlog, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  convert h₃ using 1 <;> ring

theorem periodIdeal_density_eq_product {E : ℕ} (hE : 0 < E) :
    (Nat.card (O ⧸ periodIdeal E)ˣ : ℝ) / ((periodIdeal E).absNorm : ℝ) =
      primeProductDensity (periodIdealFactors E) := periodIdeal_units_density hE

theorem mainModulus_density_bound_of_product (q : ℕ → ℝ)
    (hq : ∀ R, q R = primeProductDensity (primesAbove (mainModulus R))) {D : ℝ} (hD : 0 ≤ D) :
    ∃ K > 0, ∀ᶠ R : ℕ in atTop, (q R) ^ (-D) ≤ K * (Real.log R) ^ (24 * D / Real.log 2) := by
  simpa only [hq] using mainModulus_prime_product_bound hD

end Cubic169.Orders

end
end

section

/-! The good residue density for the integer modulus used in the Goldbach argument. -/

noncomputable section
open Filter

namespace Cubic169.Orders

theorem mainModulus_density_bound {D : ℝ} (hD : 0 ≤ D) :
    ∃ K > 0, ∀ᶠ R : ℕ in atTop,
      ((Cubic169.Supply.phiK (mainModulus R) : ℝ) / (mainModulus R : ℝ) ^ 3) ^ (-D) ≤
        K * (Real.log R) ^ (24 * D / Real.log 2) :=
  mainModulus_density_bound_of_product _ (fun R => Cubic169.Covers.phi_product (mainModulus_pos R)) hD

end Cubic169.Orders

end
end
