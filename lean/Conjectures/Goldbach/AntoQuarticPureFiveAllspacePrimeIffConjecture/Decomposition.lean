import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SpectralLink
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.BoxControl
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SignedBlocks
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.EmpiricalPass
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.LowPowers
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.LocalWave
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.WindowStatistics
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-!
Exact disintegration of the finite signed unit pool into its cells.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Blend

open Fejer Supply Edge

abbrev Index := Finset Expo

def block (_t : ℝ) (i : Index) := i.image unitVec

def weight (t η : ℝ) (T : ℕ) (i : Index) : ℝ :=
  (block t i).card / ((pool3 t η T).card:ℝ)

def Distribution (t b C η θ D : ℝ) (z : Quad) (T : ℕ) (I : Finset Index) : Prop :=
  (I.card:ℝ) ≤ D ∧
  ∑ i ∈ I, weight t η T i = 1 ∧
  (∀ (N : ℕ) [NeZero N] (ξ : Freq N), symbol z (pool3 t η T) ξ =
    ∑ i ∈ I, weight t η T i * symbol z (block t i) ξ) ∧
  ∀ i ∈ I, ∃ (q : ℕ) (γ : Quad) (U : Finset Quad),
    Piece t b C η θ z T q γ U ∧ Piece.shift γ U = block t i

def Blocks (t b C η θ D : ℝ) (z : Quad) :=
  ∃ᶠ T : ℕ in atTop, ∃ I, Distribution t b C η θ D z T I

lemma weight_nonneg (t η : ℝ) (T : ℕ) (i : Index) : 0 ≤ weight t η T i := by
  unfold weight
  positivity

variable {t η : ℝ} {T : ℕ} {I : Finset Index}

lemma join_sum (hi : I.biUnion id = primary t η T)
    (hi' : Set.PairwiseDisjoint (↑I : Set Index) id)
    (f : Quad → ℝ) :
    (∑ v ∈ pool3 t η T, f v) = ∑ i ∈ I, ∑ v ∈ block t i, f v := by
  unfold pool3 block
  simp_rw [sum_map, sum_image unitVec_inj.injOn]
  rw [← hi, sum_biUnion hi']
  rfl

lemma weights_join (r : Root t) (hη : regular η) (hT : 2 ≤ T)
    (hi : I.biUnion id = primary t η T)
    (hi' : Set.PairwiseDisjoint (↑I : Set Index) id) :
    ∑ i ∈ I, weight t η T i = 1 := by
  have he := join_sum hi hi' (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  have hp := card_pos.mpr (pool3_nonempty r hη hT)
  unfold weight
  rw [← sum_div,← he,div_self (by positivity)]

lemma join_wave (hi : I.biUnion id = primary t η T)
    (hi' : Set.PairwiseDisjoint (↑I : Set Index) id)
    (z : Quad) (N : ℕ) [NeZero N] (ξ : Freq N) :
    symbol z (pool3 t η T) ξ = ∑ i ∈ I, weight t η T i * symbol z (block t i) ξ := by
  unfold weight Edge.symbol
  rw [expect_eq_sum_div_card, join_sum hi hi', sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [div_mul_eq_mul_div,card_mul_expect]

end Quartic5.Blend

end
end

section

/-!
A simultaneous decomposition into small blocks along unbounded integer scales.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Blend

open Fejer Supply Edge

theorem blocks_exist {t η θ : ℝ} (r : Root t) (hη : regular η) (hθ : 0 < θ)
    (_hsep : θ ≤ η/10) (hsmall : θ ≤ 1/10000000) (z : Quad) :
    ∃ b C D : ℝ, 0 < b ∧ 0 < C ∧ 0 < D ∧ Blocks t b C η θ D z := by
  obtain ⟨C,hC,hp⟩ := Fock.pieces r hη hθ hsmall z
  obtain ⟨b,D,hb,hD,hcells⟩ := r.primary_cells hη (θ/8) (by positivity)
  refine ⟨16*b,C,D,by positivity,hC,hD,?_⟩
  refine ((Fock.scales r).and_eventually (hp.and (hcells.and (eventually_ge_atTop 2)))).mono ?_
  rintro T ⟨⟨q,hq,hl,hu⟩,hP,⟨I,hi,hi',hI,hcell⟩,hT⟩
  refine ⟨I,hI,weights_join r hη hT hi hi',join_wave hi hi' z,?_⟩
  intro S hS
  obtain ⟨hsym,hcard,hdiam⟩ := hcell S hS
  have hsub : S ⊆ primary t η T := by
    intro u hu
    rw [← hi]
    exact mem_biUnion.mpr ⟨S,hS,hu⟩
  have hnon : S.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ).mp
    ((mul_pos hb (pow_pos (logSize_pos hT) 2)).trans_le hcard))
  obtain ⟨γ,U,hpiece,hshift⟩ := hP q hq hl hu S hsub hnon hsym hdiam b hcard
  exact ⟨q,γ,U,hpiece,hshift⟩

end Quartic5.Blend

end
end

section

/-!
Pointwise combination of signed low values, middle slices and exceptional tails.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Blend

open Balance

def trim (L C x : ℝ) : ℝ := Small.clip C (L*x) / L

def middle (s r x : ℝ) : ℝ := if s ≤ |x| ∧ |x| < r then |x| else 0

def tail (r x : ℝ) : ℝ := if r ≤ |x| then 1 else 0

variable {ι Ω : Type*} {C L r δ x : ℝ}

lemma middle_nonneg (s r x : ℝ) : 0 ≤ middle s r x := by
  unfold middle
  split <;> positivity

lemma tail_nonneg (r x : ℝ) : 0 ≤ tail r x := by
  unfold tail
  split <;> norm_num

lemma trim_le (hL : 0 < L) (hC : 0 ≤ C) (x : ℝ) : trim L C x ≤ C/L :=
  div_le_div_of_nonneg_right
    ((le_abs_self _).trans (Small.clip_radius hC _)) hL.le

lemma trim_gap (hL : 0 < L) (hC : 0 ≤ C) (hx : |x| < r) :
    trim L C x - middle (C/L) r x ≤ x := by
  unfold trim middle
  split
  · have hn := (le_abs_self _).trans (Small.clip_diff hC (L*x))
    rw [abs_mul,abs_of_pos hL] at hn
    apply sub_le_iff_le_add.mpr
    rw [div_le_iff₀ hL]
    linarith
  · rename_i hn
    have ht : |L*x| ≤ C := by
      rw [abs_mul,abs_of_pos hL,mul_comm]
      exact (le_div_iff₀ hL).mp (le_of_not_ge fun he => hn ⟨he,hx⟩)
    rw [Small.clip_mem ht,sub_zero,mul_div_cancel_left₀ _ hL.ne']

lemma bound_average {I : Finset ι} {w f : ι → ℝ} {a : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : ∑ i ∈ I, w i = 1)
    (hf : ∀ i ∈ I, f i ≤ a) : (∑ i ∈ I, w i * f i) ≤ a := by
  refine (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hf i hi) (hw i hi))).trans_eq ?_
  rw [← sum_mul,ha,one_mul]

theorem point {I : Finset ι} {w f : ι → ℝ} {g m : ℝ}
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : ∑ i ∈ I, w i = 1)
    (hm : m = ∑ i ∈ I, w i * f i) (hg : (g = 0 ∧ |m| ≤ δ) ∨ g = 1)
    (hL : 0 < L) (hC : 0 ≤ C) (hd : 0 ≤ δ) (r : ℝ) :
    (∑ i ∈ I, w i * (trim L C (f i) - middle (C/L) r (f i))) -
      (C/L)*g - (δ+C/L)*(∑ i ∈ I, tail r (f i)) ≤ (1-g)*m := by
  have ht : (∑ i ∈ I, w i * (trim L C (f i) - middle (C/L) r (f i))) ≤ C/L :=
    bound_average hw ha fun i _ => (sub_le_self _ (middle_nonneg _ _ _)).trans (trim_le hL hC _)
  have hp : 0 ≤ δ+C/L := by positivity
  have hq : 0 ≤ ∑ i ∈ I, tail r (f i) := sum_nonneg fun _ _ => tail_nonneg _ _
  have hh := mul_nonneg hp hq
  rcases hg with ⟨rfl,hδ⟩|rfl
  · rw [mul_zero,sub_zero,sub_zero,one_mul]
    by_cases he : ∀ i ∈ I, |f i| < r
    · refine (sub_le_self _ hh).trans ?_
      rw [hm]
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (trim_gap hL hC (he i hi)) (hw i hi)
    · push Not at he
      obtain ⟨i,hi,hy⟩ := he
      have ge : 1 ≤ ∑ j ∈ I, tail r (f j) := by
        have e := single_le_sum (f:=fun j => tail r (f j)) (fun _ _ => tail_nonneg _ _) hi
        simpa only [tail,ite_eq_left hy] using e
      linarith only [ht,(abs_le.mp hδ).1,mul_le_mul_of_nonneg_left ge hp]
  · rw [mul_one,sub_self,zero_mul]
    linarith only [ht,hh]

end Quartic5.Blend

end
end

section

/-!
Combine integrals with the actual block weights. No equality between the sizes of different blocks is required.
-/

open Finset
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Blend

open Balance

variable {ι Ω : Type*} [Fintype Ω]

lemma charge_add (a b : Ω → ℝ) (F : Ω → ℂ) :
    charge (fun ξ => a ξ - b ξ) F = charge a F - charge b F := by
  simp only [charge,sub_mul,expect_sub_distrib]

lemma charge_factor (s : ℝ) (a : Ω → ℝ) (F : Ω → ℂ) :
    charge (fun ξ => s * a ξ) F = s * charge a F := by
  simp only [charge,mul_assoc,mul_expect]

lemma charge_sum (I : Finset ι) (a : ι → Ω → ℝ) (F : Ω → ℂ) :
    charge (fun ξ => ∑ i ∈ I, a i ξ) F = ∑ i ∈ I, charge (a i) F := by
  simp only [charge,sum_mul,expect_sum_comm]

lemma combine {I : Finset ι} {w : ι → ℝ} {f : ι → Ω → ℝ}
    {m g : Ω → ℝ} {L C r δ : ℝ} (F : Ω → ℂ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : ∑ i ∈ I, w i = 1)
    (hm : ∀ ξ, m ξ = ∑ i ∈ I, w i * f i ξ)
    (hg : ∀ ξ, (g ξ = 0 ∧ |m ξ| ≤ δ) ∨ g ξ = 1)
    (hL : 0 < L) (hC : 0 ≤ C) (hd : 0 ≤ δ) :
    (∑ i ∈ I, w i * (charge (fun ξ => trim L C (f i ξ)) F -
      charge (fun ξ => middle (C/L) r (f i ξ)) F)) -
      (C/L)*charge g F - (δ+C/L)*(∑ i ∈ I, charge (fun ξ => tail r (f i ξ)) F) ≤
        charge ((1-g)*m) F := by
  let a i ξ := trim L C (f i ξ) - middle (C/L) r (f i ξ)
  let b i ξ := tail r (f i ξ)
  have h : charge (fun ξ => (∑ i ∈ I, w i*a i ξ) - C/L*g ξ -
      (δ+C/L)*(∑ i ∈ I, b i ξ)) F ≤ charge ((1-g)*m) F :=
    expect_le_expect fun ξ _ => mul_le_mul_of_nonneg_right
      (point (f:=fun i => f i ξ) hw ha (hm ξ) (hg ξ) hL hC hd r) (sq_nonneg _)
  rw [charge_add,charge_add,charge_factor,charge_factor,charge_sum I
    (fun i ξ => w i*a i ξ),charge_sum I b] at h
  simp only [a,b,charge_factor,charge_add] at h
  exact h

theorem integral {I : Finset ι} {w : ι → ℝ} {f : ι → Ω → ℝ}
    {m g : Ω → ℝ} {L C r δ H D K Y e d : ℝ} (F : Ω → ℂ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (ha : ∑ i ∈ I, w i = 1)
    (hm : ∀ ξ, m ξ = ∑ i ∈ I, w i * f i ξ)
    (hg : ∀ ξ, (g ξ = 0 ∧ |m ξ| ≤ δ) ∨ g ξ = 1)
    (hL : 0 < L) (hC : 0 ≤ C) (hd : 0 ≤ δ) (hH : 0 ≤ H) (hK : 0 ≤ K) (hI : (I.card:ℝ) ≤ D)
    (hcap : charge g F ≤ Y*H)
    (hl : ∀ i ∈ I, -d*H ≤ charge (fun ξ => trim L C (f i ξ)) F)
    (hb : ∀ i ∈ I, charge (fun ξ => middle (C/L) r (f i ξ)) F ≤ d*H ∧
        charge (fun ξ => tail r (f i ξ)) F ≤ K*H)
    (hpay : 2*d + C/L*Y + (δ+C/L)*(D*K) ≤ e) :
    -e*H ≤ charge ((1-g)*m) F := by
  refine le_trans ?_ (combine (r:=r) F hw ha hm hg hL hC hd)
  have hs : -(2*d)*H ≤ ∑ i ∈ I, w i * (charge (fun ξ => trim L C (f i ξ)) F -
      charge (fun ξ => middle (C/L) r (f i ξ)) F) := by
    have hi : -(2*d)*H = ∑ i ∈ I, w i * (-(2*d)*H) := by rw [← sum_mul,ha,one_mul]
    rw [hi]
    exact sum_le_sum fun i h => mul_le_mul_of_nonneg_left
      (by linarith only [hl i h,(hb i h).1]) (hw i h)
  have hu : ∑ i ∈ I, charge (fun ξ => tail r (f i ξ)) F ≤ D*(K*H) := by
    refine (sum_le_sum (fun i h => (hb i h).2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hI (mul_nonneg hK hH)
  linarith only [hs,mul_le_mul_of_nonneg_right hpay hH,
    mul_le_mul_of_nonneg_left hcap (div_nonneg hC hL.le),
    mul_le_mul_of_nonneg_left hu (show 0 ≤ δ+C/L by positivity)]

end Quartic5.Blend

end
end

section

/-!
Put the signed and absolute estimates in the same normalization.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Blend

open Supply Edge Balance Fejer
open scoped Topology

variable {t b C η θ δ : ℝ} {z : Quad} {T N E : ℕ} [NeZero N]

def cutoff (T : ℕ) : ℝ := (log (log T))^3 / log T

lemma cutoff_zero : Tendsto cutoff atTop (𝓝 0) :=
  (Real.isLittleO_pow_log_id_atTop (n:=3)).tendsto_div_nhds_zero.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))

lemma gate_cases (t η : ℝ) (z : Quad) (δ : ℝ) (E : ℕ) [NeZero E] (T : ℕ) (ξ : Freq N) :
    (indicator t η δ z E T ξ = 0 ∧ |symbol z (pool3 t η T) ξ| ≤ δ) ∨
    indicator t η δ z E T ξ = 1 := by
  unfold indicator Cell.gate
  split
  · exact Or.inr rfl
  · rename_i h
    exact Or.inl ⟨rfl,(Cell.major _ _ _ _).trans (le_of_not_ge h)⟩

theorem low_charge {U : Finset Quad} {d : ℝ} (hT : 1 < T)
    (hl : |𝔼 ξ : Freq N,
      Small.clip ((log (log T))^3) (log T * symbol z U ξ) *
        ‖wave (thinBox T) ξ‖^2| ≤ d * (volume T / log T)) :
    -d * sizeTwo T ≤ charge (fun ξ => trim (log T) ((log (log T))^3) (symbol z U ξ))
      (wave (N:=N) (thinBox T)) := by
  have h := div_le_div_of_nonneg_right (abs_le.mp hl).1
    (log_pos (by exact_mod_cast hT : (1:ℝ) < T)).le
  unfold charge trim
  simp only [div_mul_eq_mul_div,← expect_div]
  refine le_trans (le_of_eq ?_) h
  unfold sizeTwo
  ring

lemma mid_charge (U P : Finset Quad) (z : Quad) (s r : ℝ) :
    charge (fun ξ => middle s r (symbol z U ξ)) (wave (N:=N) P) = Mid.slice N P U z s r := by
  unfold charge Mid.slice middle
  refine expect_congr rfl fun ξ _ => ?_
  split <;> simp_all only [true_and,ite_true,ite_false,zero_mul]

lemma tail_charge (U P : Finset Quad) (z : Quad) (r : ℝ) :
    charge (fun ξ => tail r (symbol z U ξ)) (wave (N:=N) P) = Mid.tail N P U z r := by
  unfold charge Mid.tail Mid.region tail
  refine expect_congr rfl fun ξ _ => ?_
  split <;> simp_all only [ite_true,ite_false,zero_mul,one_mul]

lemma choose_gate {D K e : ℝ} (hD : 0 < D) (hK : 0 < K) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ Y : ℝ,
      ∀ᶠ T : ℕ in atTop, 2*(e/8) + cutoff T*Y + (δ+cutoff T)*(D*K) ≤ e := by
  let δ := min (1/2) (e/(4*(D*K)))
  have hd : 0 < δ := by unfold δ; positivity
  have hk : δ ≤ e/(4*(D*K)) := min_le_right _ _
  have h := (le_div_iff₀ (by positivity)).mp hk
  refine ⟨δ,hd,min_le_left _ _,fun Y => ?_⟩
  have lim := ((cutoff_zero.mul_const Y).const_add (2*(e/8))).add
    ((cutoff_zero.const_add δ).mul_const (D*K))
  exact lim.eventually (ge_mem_nhds (by linarith))

end Quartic5.Blend

end
end

section

/-!
Combine the signed low estimate with both middle ranges and take a single subsequence.
-/

open Finset Filter Real
open scoped Classical ComplexConjugate BigOperators
noncomputable section
namespace Quartic5.Blend

open Edge Supply Fejer Balance

variable {t η θ b C D δ d e r K Y : ℝ} {z : Quad} {T : ℕ}

def BoundAt (T : ℕ) (z : Quad) (A : Finset Quad) (d K r : ℝ) :=
  ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
    (-d*sizeTwo T ≤ charge
      (fun ξ => trim (log T) ((log (log T))^3) (symbol z A ξ))
      (Edge.wave (N:=N) (thinBox T))) ∧
    charge (fun ξ => middle (cutoff T) r (symbol z A ξ))
      (Edge.wave (N:=N) (thinBox T)) ≤ d*sizeTwo T ∧
    charge (fun ξ => tail r (symbol z A ξ))
      (Edge.wave (N:=N) (thinBox T)) ≤ K*sizeTwo T

theorem bound_at {A : Finset Quad} (ht : 1 < T)
    (hl : ∀ (N : ℕ) [NeZero N], 6*T < N → T.factorial ∣ N →
      |𝔼 ξ : Freq N, Small.clip ((log (log T))^3) (log T * symbol z A ξ) *
        ‖Edge.wave (thinBox T) ξ‖^2| ≤ d * (volume T / log T))
    (hm : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
      Mid.slice N (thinBox T) A z (cutoff T) r ≤ d * Mid.mass T ∧
      Mid.tail N (thinBox T) A z r ≤ K * Mid.mass T) :
    BoundAt T z A d K r := by
  unfold BoundAt
  filter_upwards [hm, eventually_gt_atTop (6*T)] with N h hN _ hn
  rw [mid_charge,tail_charge]
  exact ⟨low_charge ht (hl N hN hn), h hn⟩

theorem pool_bound {I : Finset Index} (hi : Distribution t b C η θ D z T I)
    (hT : 1 < T) (hl : 1 ≤ log T) (hd : 0 < δ) (hK : 0 < K)
    (ht : ∀ i ∈ I, BoundAt T z (block t i) d K r)
    (hp : 2*d + cutoff T*Y + (δ+cutoff T)*(D*K) ≤ e)
    (E : ℕ) [NeZero E] :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], T.factorial ∣ N →
      charge (indicator t η δ z E T) (Edge.wave (N:=N) (thinBox T)) ≤ Y * sizeTwo T →
      -e * sizeTwo T ≤ Supply.remainder t η δ z E T N := by
  obtain ⟨hI,hw,hm,_⟩ := hi
  have hlog : 0 ≤ log (log T) := log_nonneg hl
  have hall := I.eventually_all.mpr ht
  filter_upwards [hall] with N h _ hn hc
  unfold Supply.remainder
  exact integral (I:=I) (d:=d) (r:=r) (C:=(log (log T))^3)
    (f:=fun i => symbol z (block t i)) _
    (fun _ _ => weight_nonneg _ _ _ _) hw (hm N)
    (gate_cases t η z δ E T) (zero_lt_one.trans_le hl) (by positivity) hd.le
    (sizeTwo_pos hT).le hK.le hI hc
    (fun i hi => (h i hi hn).1) (fun i hi => (h i hi hn).2) hp

theorem lower_from_blocks (hs : Blocks t b C η θ D z) (hD : 0 < D)
    (low : LowResult t b C η θ z) (mid : Mid.Estimate b C η θ z) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ Lower t η δ e z := by
  have hd : 0 < e/8 := by positivity
  obtain ⟨r,hr,_,ha⟩ := mid _ hd
  obtain ⟨K,hK,hb⟩ := ha r hr le_rfl
  obtain ⟨δ,hδ,hδ',hp⟩ := choose_gate hD hK he
  refine ⟨δ,hδ,hδ',?_⟩
  intro E _ Y _
  have hl := log_lim.eventually (eventually_ge_atTop 1)
  refine (hs.and_eventually ((low _ hd).and (hb.and ((hp Y).and
    ((eventually_gt_atTop 1).and hl))))).mono ?_
  rintro T ⟨⟨I,hi⟩,l,m,hp',hT,hlog⟩
  refine pool_bound (r:=r) (d:=e/8) hi hT hlog hδ hK ?_ hp' E
  intro i h
  obtain ⟨q,γ,U,hp₀,heq⟩ := hi.2.2.2 i h
  rw [← heq]
  exact bound_at hT (l hp₀) (m hp₀)

def Signed (t : ℝ) (z : Quad) :=
  ∀ {b C η θ : ℝ}, 0 < b → 0 < C → regular η → 0 < θ → θ ≤ 1/10000000 →
    θ ≤ η/10 → LowResult t b C η θ z

theorem lower (ht : Root t) (hz : z ≠ 0) (h : Signed t z) : LowerResult t z := by
  intro η hη e he
  let θ := min (1/10000000) (η/10)
  have hp := hη.1
  have hθ : 0 < θ := by unfold θ; positivity
  have h₁ : θ ≤ 1/10000000 := min_le_left _ _
  have h₂ : θ ≤ η/10 := min_le_right _ _
  obtain ⟨b,C,D,hb,hC,hD,hS⟩ := blocks_exist ht hη hθ h₂ h₁ z
  exact lower_from_blocks hS hD (h hb hC hη hθ h₁ h₂) (Mid.middle hb hC hθ h₁ h₂ hz) he

end Quartic5.Blend

end
end
