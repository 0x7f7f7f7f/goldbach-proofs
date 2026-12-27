import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.TestCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.WindowMassCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.BoxTail
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.MiddleCM
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.WeightCM

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from TestBound and TotalBound in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


section

/-! Removing the satellite weight on a set where a single coefficient is almost maximal. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace NineCM.Extreme

open Edge Fejer Supply Orders

variable {M D E T N R : ℕ} {t η τ κ₀ ζ : ℝ} {z : Triple}

lemma Selected.restrict [NeZero N] [NeZero E] {j : Ticket E} {W : Finset (Freq N)}
    (sel : Selected t η τ κ₀ z E T j W) (hz : z ≠ 0) (ht : τ ≤ 1/10000)
    (f : Freq N → ℂ) (s : ℝ) (hs : 0 ≤ s)
    (he : s * (𝔼 ξ : Freq N, ‖𝔼 v ∈ satellites t η T E (j 0) (orient z 0), ξ (Edge.reduce N v)‖^2 *
        ‖f ξ‖^2) ≤ 0.72) :
    s * (𝔼 ξ : Freq N, if ξ ∈ W then ‖f ξ‖^2 else 0) ≤ 0.74 := by
  have hh : s * (0.99 * (𝔼 ξ : Freq N, if ξ ∈ W then ‖f ξ‖^2 else 0)) ≤ 0.72 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hs) he
    rw [mul_expect]
    refine expect_le_expect fun ξ _ => ?_
    by_cases h : ξ ∈ W
    · rw [ite_eq_left h,← Packet.coeff_satellites t η T E (j 0) (orient_ne hz 0)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hl : (0.999:ℝ) ≤ ‖Cell.coeff (orient z 0) (poolLabel (labelMap E)) (pool3 t η T) ξ (j 0)‖ :=
        by linarith only [sel.coeff ξ h 0,ht]
      exact le_trans (by norm_num : (0.99:ℝ) ≤ 0.999^2) (pow_le_pow_left₀ (by norm_num) hl 2)
    · rw [ite_eq_right h,mul_zero]
      positivity
  linarith only [hh]

def RowBound (t η τ κ₀ : ℝ) (z : Triple) (E T : ℕ) [NeZero E]
    (h : M ∣ D) [Fintype (Residue.Ring D)] : Prop :=
  ∀ {N : ℕ} [NeZero N], 32*T < N → ∀ x : Residue.Ring M, IsUnit x →
    ∀ (j : Ticket E) (W : Finset (Freq N)), Selected t η τ κ₀ z E T j W →
    ∀ S : Grid N → ℂ, Semi.Profile T h x S →
      share M T * (𝔼 ξ : Freq N, if ξ ∈ W then
        ‖Cubic81.Fejer.wave S ξ - (share M T:ℂ)⁻¹ * Edge.wave (bulk M T x) ξ‖^2 else 0) ≤ 0.74

set_option maxHeartbeats 650000 in
theorem row_late (r : Root t) (hη : regular η) (hz : z ≠ 0)
    (ht : τ ≤ 1/10000) (κ₀ : ℝ) (hζ : 0 < ζ) :
    ∀ᶠ R : ℕ in atTop, Sieve.orderLoss R ζ 0.0001 →
    ∀ [NeZero (exponent R)] (D : ℕ) [Fintype (Residue.Ring D)], 0 < D →
    ∀ h : mainModulus R ∣ D, ∀ᶠ T : ℕ in atTop,
        RowBound t η τ κ₀ z (exponent R) T h := by
  obtain ⟨K,hK,hf⟩ := Packet.fibre_late r hη (orient_ne hz 0)
  filter_upwards [hf,Semi.profile_row (K:=K) (by linarith) hζ] with R hf hr
  intro ho _ D _ hd h
  filter_upwards [hf,hr ho D hd h (K*exponent R) η hη.1,
    Packet.local_late r hη (orient_ne hz 0) R, Root.satellites_short r hη (orient z 0), pad_double hη] with T hf hr hl hs hp
  intro N _ hN x hx j W sel S hS
  have hl' := hl (j 0)
  have he : (T:ℝ)^(1-2*η) ≤ (pad η T:ℝ) := Nat.le_ceil _
  apply sel.restrict hz ht _ _ (share_pos (mainModulus_pos R) T).le
  refine hr hN x _ S hx hl'.nonempty ?_ hl'.common (hf ζ (j 0)) hS
  intro v hv w hw
  exact (norm_sub_le v w).trans (by linarith only [hs _ (j 0) v hv,hs _ (j 0) w hw,hp,he])

end NineCM.Extreme

end
end

section

/-! Combining a fixed-denominator approximation with separate bounds off the arcs. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace NineCM.Extreme

open Edge Supply

lemma close_on_arcs (z y w : ℂ) :
    ‖z-w‖^2 ≤ 1.05*‖y-w‖^2 + 21*‖y-z‖^2 := by
  have ht : ‖z-w‖ ≤ ‖y-z‖ + ‖y-w‖ := by
    rw [norm_sub_rev y z]
    exact norm_sub_le_norm_sub_add_norm_sub z y w
  linarith only [pow_le_pow_left₀ (norm_nonneg _) ht 2,
    sq_nonneg (20*‖y-z‖ - ‖y-w‖)]

lemma share_volume {T M : ℕ} (hm : 0 < M) (ht : 1 ≤ T) :
    share M T ≤ 729 * (T:ℝ)^6 := by
  have h : (1:ℝ) ≤ M := by exact_mod_cast hm
  have h' : (1:ℝ) ≤ T := by exact_mod_cast ht
  unfold share Supply.volume
  refine le_trans (div_le_self (by positivity) (one_le_pow₀ h)) ?_
  calc
    _ ≤ (3*(T:ℝ))^6 := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = _ := by ring

variable {T M N Q : ℕ} [NeZero N] {b : ℝ}

set_option maxHeartbeats 520000 in
lemma combine_arcs (s : ℝ) (hs : 0 < s) (hsize : s ≤ 729 * (T:ℝ)^6)
    (W : Finset (Freq N)) (F G J : Freq N → ℂ)
    (hrow : s * (𝔼 ξ : Freq N, if ξ ∈ W then ‖G ξ-(s:ℂ)⁻¹*J ξ‖^2 else 0) ≤ 0.74)
    (hnear : s * (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then
        ‖G ξ-F ξ‖^2 else 0) ≤ 0.0001)
    (hfar : Sparse.energy T (Sparse.tail W T b Q) F ≤ 0.000001)
    (hbox : (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then (0:ℝ) else ‖J ξ‖^2) ≤
        0.0001*s) :
    s * (𝔼 ξ : Freq N, if ξ ∈ W then ‖F ξ-(s:ℂ)⁻¹*J ξ‖^2 else 0) ≤ 0.81 := by
  have hfar' : s * (𝔼 ξ : Freq N, if ξ ∈ Sparse.tail W T b Q then ‖F ξ‖^2 else 0) ≤
      729*0.000001 := by
    refine le_trans (mul_le_mul_of_nonneg_right hsize (expect_nonneg ?_)) ?_
    · intro ξ _
      split <;> positivity
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hfar (by norm_num)
  have hb : s*(s⁻¹^2 * (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then (0:ℝ) else ‖J ξ‖^2)) ≤
      0.0001 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbox (sq_nonneg _)) hs.le) ?_
    exact le_of_eq (by field_simp)
  have h : (𝔼 ξ : Freq N, if ξ ∈ W then ‖F ξ-(s:ℂ)⁻¹*J ξ‖^2 else 0) ≤
      1.05 * (𝔼 ξ : Freq N, if ξ ∈ W then ‖G ξ-(s:ℂ)⁻¹*J ξ‖^2 else 0) +
      21 * (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then ‖G ξ-F ξ‖^2 else 0) +
      2 * (𝔼 ξ : Freq N, if ξ ∈ Sparse.tail W T b Q then ‖F ξ‖^2 else 0) +
      2 * (s⁻¹^2 * (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then (0:ℝ) else ‖J ξ‖^2)) := by
    simp only [mul_expect,← expect_add_distrib]
    refine expect_le_expect fun ξ _ => ?_
    simp only [Sparse.tail,mem_filter]
    by_cases hw : ξ ∈ W
    · by_cases ha : Sparse.major T b Q ξ
      · simpa only [hw,ha,ite_true,not_true_eq_false,and_false,ite_false,mul_zero,add_zero]
          using close_on_arcs (F ξ) (G ξ) ((s:ℂ)⁻¹*J ξ)
      · have hq := norm_gap_sq (F ξ) ((s:ℂ)⁻¹*J ξ)
        rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,mul_pow] at hq
        simp only [hw,ha,ite_true,not_false_eq_true,and_self,ite_false,mul_zero,add_zero]
        linarith only [hq,sq_nonneg ‖G ξ-(s:ℂ)⁻¹*J ξ‖]
    · simp only [hw,false_and,ite_false,mul_zero,zero_add,add_zero]
      split <;> positivity
  linarith only [mul_le_mul_of_nonneg_left h hs.le,hrow,hnear,hfar',hb]

lemma measure_tail (W : Finset (Freq N)) (A B : Finset Triple)
    (h : Sparse.energy T (Sparse.tail W T b Q) (Sparse.signal A B) ≤ 0.000001) :
    Sparse.energy T (Sparse.tail W T b Q) (Cubic81.Fejer.wave (Semi.measure N A B)) ≤ 0.000001 := by
  have hf : Cubic81.Fejer.wave (Semi.measure N A B) = Sparse.signal A B := funext (Semi.wave_measure A B)
  rw [hf]
  exact h

end NineCM.Extreme

end
end

section

/-! Averaging the individual product laws after estimating each pair against the same box. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace NineCM.Extreme

open Edge Supply Orders Fejer

variable {M D E T N R Q : ℕ} {t d η τ b ζ C K : ℝ} {Ω : Set Semi.Space} {z : Triple}

def Approx (t d : ℝ) (Ω : Set Semi.Space) (T N Q : ℕ) [NeZero N]
    (b : ℝ) (h : M ∣ D) [Fintype (Residue.Ring D)] : Prop :=
  ∀ A B : ℝ, (T:ℝ)^(0.4:ℝ) ≤ A → (T:ℝ)^(0.4:ℝ) ≤ B → A*B = T →
    ∀ x y : Residue.Ring M, IsUnit x → IsUnit y →
    ∃ S : Grid N → ℂ, Semi.Profile T h (x*y) S ∧
      share M T * (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then
      ‖Cubic81.Fejer.wave S ξ - Cubic81.Fejer.wave (Semi.measure N (Semi.primes t (Semi.cube d) A M x)
        (Semi.primes t Ω B M y)) ξ‖^2 else 0) ≤ 0.0001

def ApproxLate (t d : ℝ) (Ω : Set Semi.Space) (b : ℝ) : Prop :=
  ∀ {M D Q : ℕ} [Fintype (Residue.Ring M)] [Fintype (Residue.Ring D)],
    0 < D → ∀ h : M ∣ D, Q.factorial ∣ D → ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N],
      32*T < N → T.factorial ∣ N → Approx t d Ω T N Q b h

set_option maxHeartbeats 800000 in
theorem testing_of_mixture [NeZero M] [NeZero E] [NeZero N]
    [Fintype (Residue.Ring M)] [Fintype (Residue.Ring D)]
    {h : M ∣ D} (ht : 1 ≤ T) (hN : 32*T < N)
    (hrow : RowBound t η τ (b/100) z E T h)
    (hnear : Approx t d Ω T N Q b h)
    (hfar : ∀ (j : Ticket E) (W : Finset (Freq N)),
        Sparse.volume W ≤ (T:ℝ)^(-6+b/100) → Sparse.Saturated (T:=T) t η τ z j W →
        ∀ A B : Finset Triple, Sparse.Pair t K T A B →
          Sparse.energy T (Sparse.tail W T b Q) (Sparse.signal A B) ≤ 0.000001)
    (hbox : ∀ x : Residue.Ring M, (𝔼 ξ : Freq N, if Sparse.major T b Q ξ then
        (0:ℝ) else ‖Edge.wave (bulk M T x) ξ‖^2) ≤ 0.0001*share M T)
    (hout : ∀ x : Residue.Ring M, IsUnit x → Semi.Output t d Ω R T ζ τ C K x N) :
    Testing t η τ (b/100) ζ C z R M E T N := by
  intro x hx j W sel
  have g := hout x hx
  have hs := share_pos (NeZero.pos M) T
  refine ⟨_,g.test,g.norm,g.re,?_⟩
  rw [mul_comm,← le_div_iff₀ hs]
  apply Semi.wave_sample_bound g.nonempty (Semi.left t d) (Semi.right t Ω T x) W
    (fun ξ => (share M T:ℂ)⁻¹ * Edge.wave (bulk M T x) ξ)
  intro i hi
  obtain ⟨A,B,hA,hB,hAB,u,v,hu,hv,hm,ha,hb⟩ := g.rep i hi
  obtain ⟨S,hS,he⟩ := hnear A B hA hB hAB u v hu hv
  rw [hm] at hS
  rw [← ha,← hb] at he
  rw [le_div_iff₀ hs,mul_comm]
  exact combine_arcs _ hs (share_volume (NeZero.pos M) ht) W _ _ _
    (hrow hN x hx j W sel S hS) he
    (measure_tail W _ _ (hfar j W sel.volume sel.adjusted _ _ (g.pair i hi))) (hbox x)

end NineCM.Extreme

end
end

section

/-! Choosing a single loss before the order modulus and the fixed-denominator threshold. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace NineCM.Extreme

open Edge Supply Orders Fejer

variable {t d C b : ℝ} {Ω : Set Semi.Space} {z : Triple}

set_option maxHeartbeats 800000 in
theorem sampling_of_bounds (r : Root t) (hz : z ≠ 0) (hs : Sparse.Goal t)
    (hb : 0 < b) (hb' : b ≤ 1/10^7) (hC : 0 < C)
    (hout : Semi.SupplyResult t d Ω C) (hnear : ApproxLate t d Ω b) :
    Sampling t z := by
  obtain ⟨τ₀,hτ₀,hfar⟩ := hs
  let τ := min τ₀ (min (b/3000) (1/(1000000*C)))
  have hτ : 0 < τ := by unfold τ; positivity
  have hsmall : τ ≤ b/3000 := (min_le_right _ _).trans (min_le_left _ _)
  have ht : τ ≤ 1/10000 := by linarith only [hsmall,hb']
  have hprice : τ * (1000000*C) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 1000000*C)).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨C,τ,b/100,0.0001,hC,hτ,ht,by linarith only [hprice],by linarith only [hsmall,hb],
    by norm_num,?_⟩
  intro η hη he ζ hζ
  filter_upwards [hout τ ⟨hτ,ht⟩ ζ hζ,row_late r hη hz ht (b/100) hζ.1] with R ho hr
  intro hl hm hex hf hd
  obtain ⟨K,hK,hg⟩ := ho hl
  obtain ⟨Q₀,hq⟩ := hfar (m:=exponent R) (δ:=0.000001) hb hb' hτ (min_le_left _ _)
    hη he hK (by norm_num) hz
  let Q := max Q₀ (mainModulus R)
  let D := mainModulus R * Q.factorial
  have hD : 0 < D := Nat.mul_pos (mainModulus_pos R) (Nat.factorial_pos _)
  have h : mainModulus R ∣ D := dvd_mul_right _ _
  have hQ : Q.factorial ∣ D := dvd_mul_left _ _
  let _ : NeZero D := ⟨hD.ne'⟩
  let _ : Finite (Residue.Ring D) := Residue.finite _
  let _ : Fintype (Residue.Ring D) := Fintype.ofFinite _
  filter_upwards [hg,hr hl D hD h,hnear hD h hQ,hq Q (le_max_left _ _),
    Sparse.box_tail (mainModulus R) hb (δ:=0.0001) (by norm_num) Q (le_max_right _ _),
    eventually_ge_atTop 1] with T hg hr hn hq hbox ht N _ hN hmul
  exact testing_of_mixture ht hN hr (hn N hN hmul) (hq N hN hmul) (hbox N hN hmul)
    (hg N hN hmul)

theorem sampling_of_layout (r : Root t) (hz : z ≠ 0) (hs : Sparse.Goal t)
    (hout : ∀ {d : ℝ} {Ω : Set Semi.Space}, Semi.GoodWindow t d Ω →
      ∃ C : ℝ, 0 < C ∧ Semi.SupplyResult t d Ω C)
    (hnear : ∀ {a : ℝ} {V : Finset Semi.Space}, LogGrid.Layout t a V →
      ApproxLate t a (LogGrid.patch V (1000*a)) 0.0000001) :
    Sampling t z := by
  obtain ⟨a,V,hl⟩ := LogGrid.exists_patch t
  obtain ⟨C,hC,hout'⟩ := hout hl.window
  exact sampling_of_bounds r hz hs (by norm_num) (by norm_num) hC hout' (hnear hl)

end NineCM.Extreme

end
end


section

/-! The strict upper bound from the triangular detector and the product sample. -/

open Finset Filter
open scoped Classical ComplexConjugate BigOperators Topology
noncomputable section
namespace NineCM.Fejer

variable {t : ℝ} {z : Triple}

theorem upper_result (r : Root t) (hz : z ≠ 0) (hs : Sparse.Goal t) :
    Supply.UpperResult t z := by
  refine Extreme.upper_of_sampling r
    (extreme_result r hz) ?_
  apply Extreme.sampling_of_layout r hz hs
  · exact fun {_ _} h => Semi.supply r.cubic h
  intro a V hl M D Q _ _ hd h hq
  exact LogGrid.profile r.cubic hl (by norm_num) le_rfl hd h hq

end NineCM.Fejer

end
end
