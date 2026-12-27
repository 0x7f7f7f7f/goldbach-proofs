import Conjectures.GaussianBeal.CubesFive.Energies
import Conjectures.GaussianBeal.CubesFive.Scale4
import Conjectures.GaussianBeal.CubesFive.Balance4
import Conjectures.Goldbach.FctBalanced.Convert

/-
SPDX-License-Identifier: Apache-2.0
Grid interpolation, realization and comparison.
The spectral and local arguments adapt Oai14OrderTriple by OpenAI and Goldbach.FctBalanced.
-/

/-
Binary carries at the three scales 64, 128 and 256 cover the support.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
variable (i j : Fin 3)
def freqFS (i : Fin 3) := ((2^((i.val+5)+1) : ℕ):ℝ)⁻¹
lemma freq_posFS : 0 < freqFS i := by unfold freqFS; positivity

def lampFS (M : ℕ) [Fact M.Prime] (i : Fin 3) : Pulse M where
  u := freqFS i
  v := freqFS i
  z := 0
  hu := freq_posFS i
  hv := freq_posFS i
  plus x := by
    have he : freqFS i + freqFS i = ((2^(i.val+5):ℕ):ℝ)⁻¹ := by
      simp only [freqFS,pow_succ,Nat.cast_mul,Nat.cast_ofNat,mul_inv]
      ring
    rw [he,zero_mul,phase_zero]
    exact zero_jump _
  left x := by rw [zero_mul,phase_zero]; exact zero_jump _
  right := zero_jump _

def litBitFS (i : Fin 3) (t : ℝ) := Carry.digit (freqFS i) (freqFS i) 0 t

lemma signal_lampFS (x : UnitsM M) (t : ℝ) : (lampFS M i).signal t x = litBitFS i t := by
  simp [Pulse.signal,Torus.pattern,lampFS,phase_zero,litBitFS]

def brightnessFS (r : ℕ) := ∑ i : Fin 3, (lampFS 2 i).count r 1

lemma brightness_leFS (r : ℕ) : brightnessFS r ≤ 3 :=
  (sum_le_sum fun i _ => (lampFS 2 i).count_le 1 r).trans_eq (by simp)

lemma lamp_onFS (r : ℕ) (hl : 1/2 ≤ freqFS i * edge r) (hu : freqFS i * edge r < 1) :
    1 ≤ brightnessFS r := by
  have h : (lampFS 2 i).count r 1 = 1 := by
    rw [Pulse.count,signal_lampFS]
    have h₀ : ⌊freqFS i * edge r⌋₊ = 0 := Nat.floor_eq_zero.mpr hu
    have h₁ : ⌊(freqFS i + freqFS i) * edge r⌋₊ = 1 := by
      apply (Nat.floor_eq_iff (by linarith : 0 ≤ (freqFS i + freqFS i) * edge r)).mpr
      push_cast
      constructor <;> linarith
    simp [litBitFS,Carry.digit,stair,h₀,h₁]
  exact h.ge.trans (Finset.single_le_sum (f:=fun j => (lampFS 2 j).count r 1)
    (fun _ _ => Nat.zero_le _) (mem_univ i))

lemma brightness_posFS (r : ℕ) (hl : 34 ≤ r) (h : r < 174) : 1 ≤ brightnessFS r := by
  have hl' : (34:ℝ) ≤ r := by exact_mod_cast hl
  have h' : (r:ℝ) < 174 := by exact_mod_cast h
  rcases lt_or_ge (r:ℝ) 63 with hu|hu
  · apply lamp_onFS 0 <;> norm_num [freqFS,edge] <;> linarith
  rcases lt_or_ge (r:ℝ) 127 with hv|hv
  · apply lamp_onFS 1 <;> norm_num [freqFS,edge] <;> linarith
  apply lamp_onFS 2 <;> norm_num [freqFS,edge] <;> linarith

end OrderTriple.Realization
end

/-
The limiting energy of the three central carries is zero.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
variable (i j : Fin 3)
def bitLimitFS (i j : Fin 3) (N : ℕ) :=
  against (litBitFS i) (Carry.density (freqFS j) (freqFS j) (0:ZMod 2) (edge N)) 1 (edge N)

lemma bit_zeroFS : Tendsto (bitLimitFS i j) atTop (𝓝 0) :=
  ((weak_density (freq_posFS j) (freq_posFS j) (0:ZMod 2)).lim
    (test_digit (freq_posFS i) (freq_posFS i) (show (0:ℝ) ∈ Set.Ico 0 1 from
      ⟨le_rfl,one_pos⟩)) one_pos).comp edge_limit

def traceLimitFS (N : ℕ) := ∑ i, ∑ j, bitLimitFS i j N

lemma trace_zeroFS : Tendsto traceLimitFS atTop (𝓝 0) := by
  simpa only [sum_const_zero] using! tendsto_finsetSum univ fun i _ =>
    tendsto_finsetSum univ fun j _ => bit_zeroFS i j

omit [IsGalois ℚ K] in
lemma bit_valueFS :
    pairLimit hζ ((lampFS M i).stream hζ) (lampFS M j).u (lampFS M j).v (lampFS M j).z 1 (edge N) =
      Fintype.card Gal(K/ℚ) * bitLimitFS i j N := by
  simp only [pairLimit,Pulse.stream,signal_lampFS,show (lampFS M j).z = 0 from rfl,
    zero_mul,density_plain,sum_const,card_univ,nsmul_eq_mul]
  rfl

lemma bit_pairFS [IsTotallyComplex K] (hn : 0 < N) (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop, energy hζ ((lampFS M i).flow hζ) ((lampFS M j).flow hζ) ⟨N,V,Q⟩ =
      Fintype.card Gal(K/ℚ) * bitLimitFS i j N := by
  filter_upwards [read_pair hζ (lampFS M j) ((lampFS M i).reads hζ) hn V] with Q hQ
  exact hQ.trans (bit_valueFS hζ i j)

end OrderTriple.Realization
end

/-
Combine the short target profile and a nonnegative central shift on its support.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
def beamFS (B r : ℕ) := if r < B then brightnessFS r else 0

lemma beam_leFS (B r : ℕ) : beamFS B r ≤ 3 := by
  unfold beamFS
  split
  · exact brightness_leFS _
  exact Nat.zero_le _

end OrderTriple.Realization
end
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
variable (i j : Fin 3)
def totalStreamFS (K : Type) [Field K] [NumberField K] : Stream K := fun i _ => brightnessFS i

omit [IsGalois ℚ K] in
lemma total_lampsFS : totalStreamFS K = ∑ i, (lampFS M i).flow hζ := by
  funext r σ
  simp only [totalStreamFS,brightnessFS,Nat.cast_sum,Finset.sum_apply,Pulse.flow]
  exact sum_congr rfl fun i _ => by simp only [Pulse.count_val,signal_lampFS]

lemma total_energyFS [IsTotallyComplex K] (hn : 0 < N)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop, energy hζ (totalStreamFS K) (totalStreamFS K) ⟨N,V,Q⟩ =
      Fintype.card Gal(K/ℚ) * traceLimitFS N := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    bit_pairFS hζ i j hn V] with Q hQ
  rw [total_lampsFS hζ,energy_sum,traceLimitFS,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [energy_symm,energy_sum,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [energy_symm]
  exact hQ i j

end OrderTriple.Realization
end
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
def beamStreamFS (K : Type) [Field K] [NumberField K] (B : ℕ) : Stream K :=
  fun i _ => beamFS B i

omit [IsGalois ℚ K] in
lemma beam_supportFS : OnCore B (beamStreamFS K B) := by
  intro i hi
  funext σ
  simp [beamStreamFS,beamFS,hi.not_gt]

omit [IsGalois ℚ K] in
lemma beam_cutFS : cut B (beamStreamFS K B) = cut B (totalStreamFS K) := by
  funext i σ
  simp [cut,beamStreamFS,beamFS,totalStreamFS,i.isLt]

lemma beam_valueFS [IsTotallyComplex K] (hB : 0 < B) (hn : B ≤ N)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop, energy hζ (beamStreamFS K B) (beamStreamFS K B) ⟨N,V,Q⟩ =
      Fintype.card Gal(K/ℚ) * traceLimitFS B := by
  filter_upwards [total_energyFS hζ hB (fun v => smaller hn (V v))] with Q hQ
  rw [cut_energy hζ hn beam_supportFS]
  change augmented _ _ _ _ (cut B (beamStreamFS K B)) (cut B (beamStreamFS K B)) = _
  rw [beam_cutFS]
  exact hQ

end OrderTriple.Realization
end

/-
Reciprocal intervals for the integral frequency endpoints.
-/
noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy Atlas
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
lemma slice_scoreFS (hc : 0 < c) (h₁ : c ≤ 1) (hd : 175 ≤ d) (hx : 1/175 ≤ x) (hy : y ≤ 1) :
    Scored c d (slice x y) (max 0 (y-x)) := by
  have hcd : c ≤ d := by linarith
  by_cases he : x < y
  · have hxp : 0 < x := by linarith
    have hyp := hxp.trans he
    have hle : y⁻¹ ≤ x⁻¹ := (inv_lt_inv₀ hyp hxp).mpr he |>.le
    have hs : Set.Ico y⁻¹ x⁻¹ ⊆ Set.Ico c d := by
      intro t ht
      exact ⟨le_trans (le_trans h₁ (one_le_inv₀ hyp |>.mpr hy)) ht.1,
        ht.2.trans_le (le_trans ((inv_le_comm₀ hxp (by norm_num : (0:ℝ)<175)).mpr
          (by rwa [← one_div])) hd)⟩
    rw [max_eq_right (sub_nonneg.mpr he.le)]
    have h := (Scored.whole (inv_pos.mpr hyp) hle).cut hle hcd hs
    rw [inv_inv,inv_inv] at h
    refine h.congr hcd ?_
    intro t ht
    have hp := hc.trans_le ht.1
    simp only [slice,Set.mem_Ico,inv_le_comm₀ hyp hp,lt_inv_comm₀ hxp hp,and_comm]
  rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt he))]
  have h := (Scored.whole hc hcd).scale 0
  simp only [zero_mul] at h
  exact h.congr hcd fun _ _ => (ite_eq_right fun h => he (h.1.trans_le h.2)).symm

def inCoreFS (A : Cell) := 1/175 ≤ A.lo ∧ A.hi ≤ 1

lemma score_downFS (hc : 0 < c) (h₁ : c ≤ 1) (hd : 175 ≤ d) (h : inCoreFS A) (B : Cell)
    (hr : 0 < r) :
    Scored c d (fun t => cell A t * cell B (t/r)) (intersection B A r) := by
  refine ((slice_scoreFS hc h₁ hd (h.1.trans (le_max_right (B.lo/r) _))
    ((min_le_right (B.hi/r) _).trans h.2)).scale (B.order*A.order)).congr (by linarith) ?_
  exact fun t _ => (cell_down A B t hr).symm

lemma score_upFS (hc : 0 < c) (h₁ : c ≤ 1) (hd : 175 ≤ d) (h : inCoreFS A) (B : Cell)
    (hr : 0 < r) :
    Scored c d (fun t => cell A t * cell B (r*t) /r) (intersection A B r) := by
  have hs := ((slice_scoreFS hc h₁ hd (h.1.trans (le_max_left _ (B.lo*r)))
    ((min_le_left _ (B.hi*r)).trans h.2)).scale (A.order*B.order)).scale r⁻¹
  refine (hs.val ?_).congr (by linarith) ?_
  · rw [inv_mul_eq_div,mul_div_assoc,← max_div_div_right hr.le,zero_div,sub_div,
      ← min_div_div_right hr.le,← max_div_div_right hr.le,mul_div_cancel_right₀ _ hr.ne',
      mul_div_cancel_right₀ _ hr.ne']
    rfl
  exact fun t _ => by rw [cell_up A B t hr,inv_mul_eq_div]

lemma paired_cellFS (hc : 0 < c) (h₁ : c ≤ 1) (hd : 175 ≤ d) (h : inCoreFS A) (B : Cell)
    (hr : 0 < r) :
    Scored c d (fun t => cell A t * (cell B (t/r) + cell B (r*t) / r))
      (intersection B A r + intersection A B r) := by
  exact ((score_downFS hc h₁ hd h B hr).add (score_upFS hc h₁ hd h B hr)).congr
    (by linarith) fun _ _ => by ring

lemma cell_measureFS {I : Cell} (hc : 0 < c) (h₁ : c ≤ 1) (hd : 175 ≤ d)
    (hh : inCoreFS I) (hI : I.lo ≤ I.hi) :
    Scored c d (cell I) I.mass := by
  have he := (slice_scoreFS hc h₁ hd hh.1 hh.2).scale I.order
  rw [max_eq_right (sub_nonneg.mpr hI)] at he
  exact he

variable {α : Type} [Fintype α]
lemma any_spanFS (f : α → Band) : ∃ c d, Inside f c d ∧ c ≤ 1 ∧ 175 ≤ d := by
  let S := insert 1 (univ.image fun i => (f i).lo)
  let U := insert 175 (univ.image fun i => (f i).hi)
  have hs : S.Nonempty := insert_nonempty _ _
  have hu : U.Nonempty := insert_nonempty _ _
  have hc : S.min' hs ≤ 1 := min'_le _ _ (mem_insert_self ..)
  have hd : 175 ≤ U.max' hu := le_max' _ _ (mem_insert_self ..)
  refine ⟨_,_,⟨?_,by linarith,?_⟩,hc,hd⟩
  · have hh : ∀ x ∈ S, 0 < x := by
      intro x hx
      rcases mem_insert.mp hx with rfl|h
      · norm_num
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (f i).pos
    exact hh _ (min'_mem _ _)
  intro i t ht
  exact ⟨le_trans (min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))) ht.1,
    ht.2.trans_le (le_max' U (f i).hi (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))))⟩

end OrderTriple.Torus
end

/-
Mass and overlaps via the three reciprocal intervals.
-/
noncomputable section
namespace OrderTriple.Torus
open Finset Real Filter Carry Kummer Energy
open scoped Classical Topology BigOperators
variable {c d t x y z r : ℝ} {A B : Cell}
def baseFnFS (k : Cover) (t : ℝ) := (Column.multiplicityFS k t : ℝ)

lemma low_coreFS : inCoreFS LFS := by norm_num [inCoreFS,LFS]
lemma mid_coreFS : inCoreFS MFS := by norm_num [inCoreFS,MFS]
lemma high_coreFS : inCoreFS HFS := by norm_num [inCoreFS,HFS]

lemma base_cellFS (k : Cover) (ht : 0 < t) :
    baseFnFS k t = cell LFS t + cell MFS t + cell HFS t := by
  rw [cell_val _ (by norm_num [LFS]) (by norm_num [LFS]) ht,
    cell_val _ (by norm_num [MFS]) (by norm_num [MFS]) ht,
    cell_val _ (by norm_num [HFS]) (by norm_num [HFS]) ht]
  norm_num [baseFnFS,Column.multiplicityFS,LFS,MFS,HFS]
  split_ifs <;> norm_num <;> grind

lemma base_pairFS (k : Cover) (hc : 0 < c) (h₁ : c ≤ 1) (hd : 175 ≤ d) (hr : 0 < r) :
    Scored c d (fun t => baseFnFS k t * (baseFnFS k (t/r) + baseFnFS k (r*t) / r))
      (2*overlapFS k r) := by
  have h := ((((((((paired_cellFS hc h₁ hd low_coreFS LFS hr).add
      (paired_cellFS hc h₁ hd low_coreFS MFS hr)).add
      (paired_cellFS hc h₁ hd low_coreFS HFS hr)).add
      (paired_cellFS hc h₁ hd mid_coreFS LFS hr)).add
      (paired_cellFS hc h₁ hd mid_coreFS MFS hr)).add
      (paired_cellFS hc h₁ hd mid_coreFS HFS hr)).add
      (paired_cellFS hc h₁ hd high_coreFS LFS hr)).add
      (paired_cellFS hc h₁ hd high_coreFS MFS hr)).add
      (paired_cellFS hc h₁ hd high_coreFS HFS hr)
  refine (h.val ?_).congr (by linarith) ?_
  · rw [overlapFS]; ring
  intro t ht
  have hp := hc.trans_le ht.1
  rw [base_cellFS k hp,base_cellFS k (div_pos hp hr),base_cellFS k (mul_pos hr hp)]
  ring

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
lemma jump_contactFS (p : Nat.Primes) (k : Cover) (hN : 4 ≤ N) :
    log p.val * ∑ j ∈ jumps p N, Energy.overlapFS k (p.val^j:ℕ) = Energy.contactFS k p := by
  let S := (jumps p N).image Nat.pred
  have hh : Function.support (fun i : ℕ => Energy.overlapFS k (p.val^(i+1):ℕ)) ⊆ ↑S := by
    intro i hi
    have hle : p.val^(i+1) ≤ 4 := by
      by_contra! h
      exact hi (Energy.largeFS k (by exact_mod_cast (show 5 ≤ p.val^(i+1) by omega)))
    exact mem_image.mpr ⟨i+1,jumps_mem.mpr ⟨by omega,hle.trans hN⟩,rfl⟩
  rw [Energy.contactFS,finsum_eq_sum_of_support_subset _ hh]
  unfold S
  rw [sum_image]
  · exact congrArg (log p.val * ·) (sum_congr rfl fun j hj => by
      rw [show j.pred + 1 = j from Nat.succ_pred_eq_of_pos (jumps_mem.mp hj).1])
  intro i hi j hj he
  exact (Nat.succ_pred_eq_of_pos (jumps_mem.mp hi).1).symm.trans
    ((congrArg Nat.succ he).trans (Nat.succ_pred_eq_of_pos (jumps_mem.mp hj).1))

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
def baseSignalFS (k : Cover) (t : ℝ) : UnitsM M → ℝ := fun _ => baseFnFS k t

lemma base_readFS (k : Cover) (p : Nat.Primes) (j : UnitsM M) (hc : 0 < c)
    (h₁ : c ≤ 1) (hd : 175 ≤ d) (hN : 4 ≤ N) :
    Scored c d (fun t => baseFnFS k t * readPrime p N (baseSignalFS k) t j)
      (-(2*Energy.contactFS k p)) := by
  have hr (i : ℕ) : 0 < ((p.val^i:ℕ):ℝ) := by exact_mod_cast pow_pos p.prop.pos i
  have h := (Scored.sum (jumps p N) (fun i _ => base_pairFS k hc h₁ hd (hr i))).scale (-log p.val)
  refine (h.val ?_).congr (by linarith) ?_
  · rw [← mul_sum,← jump_contactFS p k hN]; ring
  intro t _
  unfold readPrime down up baseSignalFS
  simp only [extend_flat,sub_self,mul_zero,zero_sub,← mul_sum]
  ring

omit [Fintype α] [IsGalois ℚ K] in
lemma base_encFS {q : α → ℕ} {k : Cover} (hζ : IsPrimitiveRoot ζ M)
    (he : Graph.DepictsFS f q k) :
    Encoded f hζ (fun i _ => (q i:ℝ)) (baseSignalFS k) where
  atBand i t ht := by funext σ; simp [baseSignalFS,baseFnFS,he.val i t ht]
  away t _ ho := by
    have he' : Column.multiplicityFS k t = 0 := by
      by_contra! h
      exact (not_exists.mpr ho) (he.cover t (Nat.pos_of_ne_zero h))
    funext j; simp [baseSignalFS,baseFnFS,he']

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
lemma base_totalFS (A : Mosaic v.resPrime f) (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
    {q : α → ℕ} {k : Cover} (he : Graph.DepictsFS f q k) :
    localForm A F hζ (fun i _ => q i) (fun i _ => q i) =
      Module.finrank ℚ K * (-(2 * Energy.contactFS k v.resPrime)) := by
  obtain ⟨c,d,hf,hc,hd⟩ := any_spanFS f
  obtain ⟨N,hN⟩ := exists_nat_ge (max (d/c) 4)
  have hn' := (div_le_iff₀ hf.start).mp ((le_max_left _ _).trans hN)
  have h4 : 4 ≤ N := by exact_mod_cast ((le_max_right _ _).trans hN)
  have hb := base_encFS hζ he
  have h := score_prime A F hf hn' hb hb.records
  have hl (σ : Gal(K/ℚ)) (_ : σ ∈ univ) := base_readFS k v.resPrime (shade hζ σ) hf.start hc hd h4
  apply h.unique
  have hh := Scored.sum univ hl
  rw [sum_const,nsmul_eq_mul,card_univ,← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank] at hh
  exact hh

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open OrderTriple.Graph Module
include hζ in
lemma base_debitFS (A : Mosaic v.resPrime f) (F : Fontaine v.resPrime)
    {q : α → ℕ} {k : Cover} (he : Graph.DepictsFS f q k) :
    finrank ℚ K * (Energy.contactFS k v.resPrime/2) + residualBase A F q =
      levy v F * (finrank ℚ K * squareR f q)/2 := by
  let a : Profile K α := fun i _ => q i
  have ht := base_totalFS A F hζ he
  change localForm A F hζ a a = _ at ht
  have hi : inner f a a = finrank ℚ K * squareR f q := by
    simpa only [inner,mass,a,sq] using flat_square K f q
  have hl := local_uniform A F hζ (fun i => (q i:ℝ))
  change localForm A F hζ a a = 2 * levy v F * inner f a a - raw A F a a at hl
  rw [hl,hi,raw_match] at ht
  change 2 * levy v F * _ - 2 * A.contact (F.prism K) (allBranches K q) = _ at ht
  have hd : (F.prism K).diag 0 = levy v F * finrank ℚ K := by
    rw [levy,div_mul_cancel₀ _ (by exact_mod_cast finrank_pos.ne')]
  rw [residualBase,hd]
  linear_combination ht/4

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets Jets.Fontaine Jets.Prism
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local
open NumberField Real Filter Finset Relabel
open scoped Classical Topology BigOperators
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {p : Nat.Primes} {v : FinPlace K} {m k n M : ℕ} {ζ : K}
open Atlas
variable {α : Type} [Fintype α] {f : α → Band} [Fact M.Prime]
    {A : Mosaic v.resPrime f} (F : Fontaine v.resPrime) (hζ : IsPrimitiveRoot ζ M)
variable {E E' : ↥A.pieces} {x y : A.Hits E} {x' : A.Hits E'}
    {t r c d : ℝ} {l N : ℕ}
variable {b : Profile K α} {g : ℝ → UnitsM M → ℝ} {hζ : IsPrimitiveRoot ζ M}
  {σ : Gal(K/ℚ)}
variable (hf : Inside f c d) (hn : d ≤ N*c)
  (hg : Encoded f hζ b g) (ht : t ∈ cellOf x)
open Carry Kummer MeasureTheory
variable {a : Profile K α} {w : ℝ → Gal(K/ℚ) → ℝ}
open Relief
open scoped ArithmeticFunction.vonMangoldt
variable (V : ∀ v : FinPlace K, Mosaic v.resPrime f) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    {Q : Finset Nat.Primes}
variable {u s : ℝ} {z : ZMod M}
open Energy

lemma base_measureFS (k : Cover) (hc : 0 < c) (h₁ : c ≤ 1) (hd : 175 ≤ d) :
    Scored c d (baseFnFS k) (RFS k) := by
  exact (((cell_measureFS hc h₁ hd low_coreFS (by norm_num [LFS])).add
      (cell_measureFS hc h₁ hd mid_coreFS (by norm_num [MFS]))).add
      (cell_measureFS hc h₁ hd high_coreFS (by norm_num [HFS]))).congr (by linarith)
        fun _ ht => (base_cellFS k (hc.trans_le ht.1)).symm

lemma depicts_massFS {q : α → ℕ} {k : Cover} (he : Graph.DepictsFS f q k) (hs : Apart f) :
    Graph.weightR f q = RFS k := by
  obtain ⟨c,d,hf,hc,hd⟩ := any_spanFS f
  have h := score_partition hf (y:=fun i => (q i:ℝ)) (Y:=baseFnFS k) hs
    (fun i t ht => by rw [baseFnFS,he.val i t ht]) (by
      intro t _ hh
      have he' : Column.multiplicityFS k t = 0 := Nat.eq_zero_of_not_pos
        fun h => (not_exists.mpr hh) (he.cover t h)
      simp [baseFnFS,he'])
  exact (sum_congr rfl (fun _ _ => mul_comm _ _)).trans
    (h.unique (base_measureFS k hf.start hc hd))

end OrderTriple.Torus
end

/-
The scaled multiplicities on the unit mesh and their central shift.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
def shapeFS (_k : Cover) (i : ℕ) : ℕ :=
  if i < 34 then 0 else if i < 44 then 1 else if i < 89 then 2 else if i < 104 then 1 else 0

lemma shape_shortFS (h : 174 ≤ i) : shapeFS c i = 0 := by
  simp only [shapeFS]; split_ifs <;> omega

lemma shape_leFS (i : ℕ) : shapeFS c i ≤ 2 := by
  simp only [shapeFS]; split_ifs <;> omega

lemma depicts_shapeFS (hN : 174 ≤ N) : DepictsFS (units N) (fun i => shapeFS c i.val) c where
  val i y hy := by
    obtain ⟨he,ht⟩ := (units_mem i).mp hy
    have h₁ := edge_iff he ht 34
    have h₂ := edge_iff he ht 44
    have h₃ := edge_iff he ht 89
    have h₄ := edge_iff he ht 104
    norm_num at h₁ h₂ h₃ h₄
    simp [shapeFS,Column.multiplicityFS,h₁,h₂,h₃,h₄]
  cover y hy := by
    have h : 1 ≤ y ∧ y < 175 := by
      simp only [Column.multiplicityFS] at hy
      split_ifs at hy <;> first | contradiction | exact ⟨by linarith,by linarith⟩
    apply units_cover h.1
    exact lt_of_lt_of_le h.2 ((show (175:ℝ) ≤ edge 174 by norm_num [edge]).trans
      (edge_mono.monotone hN))

lemma beam_domFS (hB : 174 ≤ B) (r : ℕ) : shapeFS c r ≤ 2 * beamFS B r := by
  by_cases hl : r < 34
  · rw [shapeFS,ite_eq_left hl]
    exact Nat.zero_le _
  by_cases hr : r < 174
  · rw [beamFS,ite_eq_left (hr.trans_le hB)]
    exact (shape_leFS c r).trans (by have := brightness_posFS r (by omega) hr; omega)
  rw [shape_shortFS c (le_of_not_gt hr)]
  exact Nat.zero_le _

def targetRecipeFS (hB : 174 ≤ B) (hZ : 8*l ≤ Z) : Recipe B l Z where
  base := shapeFS c
  shift r := 2*l*beamFS B r - l*shapeFS c r
  away r hr := by simp [shape_shortFS c (hB.trans hr),beamFS,hr.not_gt]
  size r := by
    have he : l * shapeFS c r ≤ 2*l*beamFS B r :=
      (Nat.mul_le_mul_left l (beam_domFS c hB r)).trans_eq (by ring)
    have hv := Nat.mul_le_mul_left (2*l) (beam_leFS B r)
    have hw := Nat.mul_le_mul_left l (shape_leFS c r)
    rw [show shapeFS c r * (2*l) = 2*(l*shapeFS c r) by ring]
    omega

lemma target_midFS (hB : 174 ≤ B) (hZ : 8*l ≤ Z) (r : ℕ) :
    (targetRecipeFS c hB hZ).atLevel l r = 2*l*beamFS B r := by
  change 2*l*beamFS B r - l*shapeFS c r + shapeFS c r*l = _
  rw [mul_comm (shapeFS c r),Nat.sub_add_cancel]
  exact (Nat.mul_le_mul_left l (beam_domFS c hB r)).trans_eq (by ring)

end OrderTriple.Realization
end

/-
Telescoping the scaled unit grid to four endpoints.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
lemma sumEdgeFS {m : ℕ} (hm : m ≤ N) (G : ℕ → ℝ) :
    ∑ i : Fin N, (if i.val < m then G i.val - G (i.val+1) else 0) = G 0-G m := by
  rw [sum_first hm (fun t => G t - G (t+1))]
  clear hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last] at *
    rw [ih]
    ring

def kernelFS (k : Bool) (i j : ℕ) :=
  if k then -hook (anchor i - anchor j) else hook (anchor i + anchor j)

lemma kernel_splitFS (k : Bool) (i j : ℕ) :
    rateEnd k i (anchor j) = kernelFS k i j-kernelFS k (i+1) j := by
  cases k <;> simp [rateEnd,endValue,kernelFS]; ring

def diffFS (G : ℕ → ℝ) := G 34+G 44-G 89-G 104

lemma lineFS (hN : 174 ≤ N) (G : ℕ → ℝ) :
    ∑ i : Fin N, bandVec (shapeFS c) N i * (G i.val - G (i.val+1)) = diffFS G := by
  let H : ℕ → Fin N → ℝ := fun m i => if i.val < m then G i.val - G (i.val+1) else 0
  have hh (m) (hm : m ≤ N) : ∑ i, H m i = G 0-G m := sumEdgeFS hm G
  trans ∑ i : Fin N, (H 104 i+H 89 i-H 44 i-H 34 i)
  · refine sum_congr rfl (fun i _ => ?_)
    simp only [H,bandVec,shapeFS]
    split_ifs <;> first | omega | norm_num
    ring
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,
    hh 34 (by omega),hh 44 (by omega),hh 89 (by omega),hh 104 (by omega)]
  unfold diffFS
  ring

def directFS := Torus.start (anchor 34)+3*Torus.start (anchor 44)-3*Torus.start (anchor 89)-Torus.start (anchor 104)

lemma straightFS (hN : 174 ≤ N) : straight (bandVec (shapeFS c) N) = directFS := by
  let G : ℕ → ℝ := fun i => Torus.start (anchor i)
  let H : ℕ → Fin N → ℝ := fun m i => if i.val < m then G i.val - G (i.val+1) else 0
  have hh (m) (hm : m ≤ N) : ∑ i, H m i = G 0-G m := sumEdgeFS hm G
  trans ∑ i : Fin N, (H 104 i+3*H 89 i-3*H 44 i-H 34 i)
  · refine sum_congr rfl (fun i _ => ?_)
    simp only [H,G,bandVec,shapeFS]
    split_ifs <;> first | omega | norm_num
    ring
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    hh 34 (by omega),hh 44 (by omega),hh 89 (by omega),hh 104 (by omega)]
  unfold directFS G
  ring

def turnFS (k : Bool) := diffFS (fun i => diffFS (kernelFS k i))

lemma bentFS (hN : 174 ≤ N) (k : Bool) : bend (bandVec (shapeFS c) N) k = turnFS k := by
  rw [bend,turnFS,← lineFS c hN (fun i => diffFS (kernelFS k i))]
  refine sum_congr rfl (fun i _ => ?_)
  have he (j : ℕ) : inc k i.val j = rateEnd k i.val (anchor j) -
      rateEnd k i.val (anchor (j+1)) := rfl
  simp_rw [mul_assoc,he]
  rw [← mul_sum,lineFS c hN (fun t => rateEnd k i.val (anchor t))]
  simp only [diffFS,kernel_splitFS]
  ring

end OrderTriple.Realization
end

/-
The two spectral contributions at the four mesh endpoints.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Edges.Patch OrderTriple.Energy
variable {l Z i : ℕ} (c : Cover)
def diagonalFS (_ : Cover) := directFS - turnFS true / 2
def reflectedFS (_ : Cover) := -(turnFS false / 2)

lemma diagonal_subFS : diagonalFS c - reflectedFS c = 2*archFS c := by
  norm_num [diagonalFS,reflectedFS,directFS,turnFS,diffFS,kernelFS,anchor,edge,hook,
    Torus.start,Kummer.offset,Energy.archFS,Energy.same,Energy.cross,Energy.reflection,Energy.F,
    HFS,MFS,LFS,Γ]
  ring

lemma solo_valueFS (hN : 174 ≤ N) : solo (bandVec (shapeFS c) N) = diagonalFS c := by
  rw [solo,straightFS c hN,bentFS c hN,diagonalFS]

lemma duet_valueFS (hN : 174 ≤ N) : duet (bandVec (shapeFS c) N) = reflectedFS c := by
  rw [duet,bentFS c hN,reflectedFS]

end OrderTriple.Realization
end

/-
Spectral comparison on a square lattice for the scaled quartic profile.
-/
noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : EndowmentFS K} {A₁ : TariffFS E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffFS E G rank)

def centralFS (h : H) : Profile K α := meanField a.base (extraOrderFS a h) (rank h)

omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_oneFS (h : H) (u : α) (σ : Gal(K/ℚ)) :
    ∑ i : N (rank h), (a.orders u σ ⟨h,i⟩:ℝ) =
      (rank h + 1:ℝ) * centralFS G a h u σ := by
  simp only [TariffFS.orders,countAt,TariffFS.profile,Nat.cast_add,Nat.cast_mul,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul,← sum_mul,sum_coords,centralFS,meanField,extraOrderFS]
  simp only [N,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  ring

omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_squareFS (h : H) (u : α) (σ : Gal(K/ℚ)) :
    ∑ i : N (rank h), (a.orders u σ ⟨h,i⟩:ℝ)^2 =
      (rank h + 1:ℝ) * (centralFS G a h u σ)^2 + index (rank h)/2 * (a.base u:ℝ)^2 := by
  let m := centralFS G a h u σ
  let l (i : N (rank h)) := (i.val:ℝ)-(rank h:ℝ)/2
  have h₀ : ∑ i, l i = 0 := by
    simp only [l,sum_sub_distrib,sum_coords,sum_const,card_univ,nsmul_eq_mul]
    simp only [N,Fintype.card_fin,Nat.cast_add,Nat.cast_one]; ring
  have h₁ : ∑ i, (l i)^2 = index (rank h)/2 := by rw [index_square]; unfold l; ring
  have he (i : N (rank h)) : (a.orders u σ ⟨h,i⟩:ℝ)^2 =
      m^2 + 2*m*a.base u * l i + (l i)^2 * (a.base u:ℝ)^2 := by
    simp only [TariffFS.orders,countAt,TariffFS.profile,Nat.cast_add,Nat.cast_mul,m,
      centralFS,meanField,extraOrderFS,l]
    ring
  simp only [he,sum_add_distrib,← mul_sum,h₀,mul_zero,add_zero,← sum_mul,h₁,
    sum_const,nsmul_eq_mul,card_univ]
  simp [m,N]

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : EndowmentFS K} {A₁ : TariffFS E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffFS E G rank)
omit [LinearOrder H] [Fintype H] [IsTotallyComplex K] in
lemma central_massFS (hs : Function.Surjective a.residueFS) (h : H) :
    mass (tile G a.origin) (centralFS G a h) = finrank ℚ K * a.discount h := by
  let L (x : (ZMod a.m)ˣ) : Layers α := ⟨a.profile.band,a.offset h x⟩
  have he (σ : Gal(K/ℚ)) :
      ∑ i, (tile G a.origin i).width * centralFS G a h i σ =
      (L (a.residueFS σ)).R + (rank h:ℝ) * (a.profile.R/2) := by
    simp only [Layers.R,sum_div,mul_sum,← sum_add_distrib,centralFS,meanField,L,extraOrderFS]
    refine sum_congr rfl fun i _ => ?_
    change (tile G a.origin i).width * _ =
      (a.offset h (a.residueFS σ) i:ℝ) * (tile G a.origin i).width +
      (rank h:ℝ) * ((a.base i:ℝ) * (tile G a.origin i).width / 2)
    ring
  simp only [mass,mul_sum]
  rw [sum_comm]
  simp only [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    quotient_average a.residueFS hs (fun j => (L j).R)]
  rw [← Nat.card_eq_fintype_card,IsGalois.card_aut_eq_finrank,TariffFS.discount,Short.delta,
    Scalar.mean,mul_add]

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : EndowmentFS K} {A₁ : TariffFS E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffFS E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)

include D in
omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma trace_oneFS (u : α) (σ : Gal(K/ℚ)) :
    ∑ j, packet (Y (sym j).val) u σ = ∑ h, (rank h+1:ℝ) * centralFS G a h u σ := by
  have ht := trace_power (D u σ).toPassage 1
  simp only [pow_one,count_output,Fintype.sum_sigma,central_oneFS] at ht
  exact ht

include D in
omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma trace_twoFS (u : α) (σ : Gal(K/ℚ)) :
    ∑ j, packet (Y (sym j).val) u σ * packet (Y (sym j).val) u σ =
      (∑ h, (rank h+1:ℝ) * (centralFS G a h u σ * centralFS G a h u σ)) +
      totalIndex rank/2 * (a.base u:ℝ)^2 := by
  have ht := trace_power (D u σ).toPassage 2
  simp only [count_output,Fintype.sum_sigma,central_squareFS,sum_add_distrib,
    ← sum_mul,← sum_div] at ht
  simp only [← sq]
  exact ht

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : EndowmentFS K} {A₁ : TariffFS E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffFS E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
include D in
omit [IsTotallyComplex K] in
lemma row_squaresFS :
    (∑ j, inner (tile G a.origin) (packet (Y (sym j).val)) (packet (Y (sym j).val))) =
    (∑ h, (rank h+1:ℝ) * inner (tile G a.origin) (centralFS G a h) (centralFS G a h)) +
    totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base) := by
  let f := tile G a.origin
  let y (j : J) := packet (Y (sym j).val)
  let g (j : J) : Profile K α := fun i σ => y j i σ * y j i σ
  let p (h : H) : Profile K α := fun i σ => centralFS G a h i σ * centralFS G a h i σ
  let m (h : H) : Profile K α := fun i σ => (rank h+1:ℝ) * p h i σ
  let b : Profile K α := fun i _ => (a.base i:ℝ)^2
  have he : (fun i σ => ∑ j, g j i σ) =
      fun i σ => (∑ h, m h i σ) + totalIndex rank/2 * b i σ :=
    funext fun i => funext fun σ => trace_twoFS G Y sym a D i σ
  have hm (h : H) : mass f (m h) = (rank h+1:ℝ) * mass f (p h) := mass_times f (p h) _
  change ∑ j, mass f (g j) = _
  rw [← mass_family,he,mass_plus f _ (fun i σ => totalIndex rank/2 * b i σ),mass_family,
    mass_times f b]
  simp only [hm,b,flat_square]
  rfl

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : EndowmentFS K} {A₁ : TariffFS E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffFS E G rank)
omit [LinearOrder H] [Fintype H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_lengthFS (h : H) :
    (∑ i : N (rank h), assigned G a.orders ⟨h,i⟩) =
      (rank h + 1:ℝ)*length (tile G a.origin) (centralFS G a h) := by
  unfold assigned length
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  have he : (tile G a.origin u).len = G.step u := by rw [Press.tile,Arc.band_len]; rfl
  rw [he,mul_sum,mul_sum]
  exact sum_congr rfl fun σ _ => by rw [← mul_sum,central_oneFS,mul_left_comm]

omit [LinearOrder H] [IsGalois ℚ K] [IsTotallyComplex K] in
lemma central_payFS :
    intervalPayFS a =
      ∑ h, (rank h+1:ℝ) * (a.discount h * length (tile G a.origin) (centralFS G a h)) := by
  rw [intervalPayFS,Fintype.sum_sigma]
  exact sum_congr rfl fun h _ => by dsimp only; rw [← mul_sum,central_lengthFS,mul_left_comm]

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : EndowmentFS K} {A₁ : TariffFS E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffFS E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
include D in
omit [IsTotallyComplex K] in
lemma row_volumesFS (hs : Function.Surjective a.residueFS) :
    (∑ j, mass (tile G a.origin) (packet (Y (sym j).val))) = fullRateFS a := by
  let f := tile G a.origin
  let y (j : J) := packet (Y (sym j).val)
  let m (h : H) : Profile K α := fun i σ => (rank h+1:ℝ) * centralFS G a h i σ
  have he : (fun i σ => ∑ j, y j i σ) = fun i σ => ∑ h, m h i σ :=
    funext fun i => funext fun σ => trace_oneFS G Y sym a D i σ
  change ∑ j, mass f (y j) = _
  rw [← mass_family,he,mass_family,fullRateFS,Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [show mass f (m h) = _ from mass_times f (centralFS G a h) (rank h+1:ℝ),
    central_massFS G a hs]
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]
  simp [N]

include D in
omit [IsTotallyComplex K] in
lemma match_rowsFS (hs : Function.Surjective a.residueFS) (hem : ∀ k, Y 0 k = ∅) :
    MatchesFS a Y sym := by
  rw [MatchesFS,pure_volumes rank hem,volumes]
  simpa only [packet_mass] using! row_volumesFS G Y sym a D hs

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : EndowmentFS K} {A₁ : TariffFS E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffFS E G rank)

def exposureFS (E : EndowmentFS K) :=
  (finrank ℚ K:ℝ) * ∑ v ∈ E.core, v.place.weight * (E.flag v).w

omit [IsGalois ℚ K] [IsTotallyComplex K] [LinearOrder H] in
lemma flags_boundFS (E : EndowmentFS K) (rank : H → ℕ) (hq : E.core ⊆ places K Q) :
    localSum Q (flagErrorFS E rank) ≤ exposureFS E * spanSize rank := by
  have he (v : FinPlace K) : v.place.weight * flagErrorFS E rank v ≤
      (finrank ℚ K:ℝ) * (v.place.weight * (E.flag v).w) * spanSize rank := by
    have h := mul_le_mul_of_nonneg_left (unsigned_bound rank (E.flag v))
      (mul_nonneg v.place.weight_pos.le (Nat.cast_nonneg (finrank ℚ K)))
    unfold flagErrorFS
    linear_combination h
  rw [exposureFS,mul_sum,sum_mul]
  refine (sum_le_sum (s:=places K Q) fun v _ => he v).trans ?_
  apply le_of_eq
  symm
  apply sum_subset hq
  intro v _ hv
  have hz : (E.flag v).w = 0 := mul_eq_zero_of_left (E.core_includes v hv) _
  simp [hz]

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : EndowmentFS K} {A₁ : TariffFS E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffFS E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
open OrderTriple.Mass
variable [Nonempty J] {w B Z : ℝ} {r : FinPlace K → ℝ}
omit [IsTotallyComplex K] [Nonempty J] in
include D in
lemma allowance_boundFS (hs : Function.Surjective a.residueFS) :
    ∀ᶠ Q in atTop, allowanceFS a Q ≤ (∑ j, mass (tile G a.origin) (packet (Y (sym j).val))) +
      exposureFS E * spanSize rank := by
  filter_upwards [enough_primes E.finite] with Q hQ
  rw [Press.allowanceFS,row_volumesFS G Y sym a D hs]
  exact add_le_add le_rfl (flags_boundFS Q E rank
    (fun v hv => hQ v (Set.Finite.mem_toFinset _ |>.mp hv)))

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : EndowmentFS K} {A₁ : TariffFS E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffFS E G rank)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))

omit [LinearOrder H] [IsTotallyComplex K] in
lemma mean_accountFS (hs : Function.Surjective a.residueFS) :
    2 * (intervalPayFS a -
      localSum Q (fun v => means ((ground v).prism K) (U v) rank a.base (extraOrderFS a))) ≤
    (∑ h, (rank h + 1:ℝ) * blockCost (tile G a.origin) (augmented U ground hζ Q) (centralFS G a h))
      - duty (ground (K:=K)) Q *
        ∑ h, (rank h+1:ℝ) * inner (tile G a.origin) (centralFS G a h) (centralFS G a h) := by
  rw [central_payFS]
  simp only [means,local_sum,local_mul,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun h _ => ?_
  have hb := basic_le U ground hζ Q (centralFS G a h)
  rw [basic,joint,debt_spectrum,central_massFS G a hs] at hb
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  rw [mul_div_cancel_left₀ _ hn,div_mul_eq_mul_div,← mul_assoc,mul_right_comm _ (finrank ℚ K:ℝ),
    mul_div_cancel_right₀ _ hn] at hb
  unfold blockCost
  change 2 * (_ - (rank h + 1:ℝ) * localSum Q (fun v =>
    Graph.spectrum (U v) ((ground v).prism K) (centralFS G a h))) ≤ _
  linear_combination (rank h + 1:ℝ) * hb

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : EndowmentFS K} {A₁ : TariffFS E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffFS E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
omit [LinearOrder H] [DecidableEq J] in
include hζ in
lemma decomposeFS (he : DepictsFS (tile G a.origin) a.base E.cover) :
    2 * (Press.creditFS a Y sym - Press.residueFS a Y sym U Q) =
      2 * netInput G a.origin Q U Y sym rank +
      2 * (intervalPayFS a - localSum Q
        (fun v => means ((ground v).prism K) (U v) rank a.base (extraOrderFS a))) -
      duty (ground (K:=K)) Q *
        (totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base)) := by
  have hb : localSum Q (fun v => totalIndex rank * (finrank ℚ K *
        (Energy.contactFS E.cover v.resPrime/2) + residualBase (U v) (ground v) a.base)) * 2 =
      duty (ground (K:=K)) Q *
        (totalIndex rank/2 * (finrank ℚ K * squareR (tile G a.origin) a.base)) := by
    rw [localSum,duty,sum_mul,sum_mul]
    exact sum_congr rfl fun v _ => by rw [base_debitFS (hζ:=hζ) _ _ he]; ring
  unfold Press.creditFS Press.residueFS netInput
  simp only [residualAtFS,local_add,local_sub]
  rw [← hb]
  ring

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : EndowmentFS K} {A₁ : TariffFS E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffFS E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))

include D in
theorem balance_creditFS (he : DepictsFS (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueFS) (hem : ∀ k, Y 0 k = ∅) :
    ∀ᶠ Q in atTop, 2 * (Press.creditFS a Y sym - Press.residueFS a Y sym U Q) ≤
      totalCost (tile G a.origin) (augmented U ground hζ Q)
        (fun j => Y (sym j).val) rank (centralFS G a) := by
  filter_upwards [duty_lower (ground (K:=K))] with Q hQ
  rw [decomposeFS G Q Y sym hζ a U he,totalCost]
  have hp := whole_input G a.origin Q U Y sym hζ rank hem hQ
  rw [row_squaresFS G Y sym a D] at hp
  have hm := mean_accountFS G Q hζ a U hs
  linear_combination hp + hm

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : EndowmentFS K} {A₁ : TariffFS E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffFS E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))

omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma includes_eventuallyFS (E : EndowmentFS K) :
    ∀ᶠ Q in atTop, E.includes (places K Q) := by
  filter_upwards [enough_primes E.finite] with Q hQ v hv
  exact of_not_not fun h => hv (hQ v h)

include D in
omit [IsTotallyComplex K] in
lemma open_sessionFS (hs : Function.Surjective a.residueFS) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val)) : ∀ᶠ Q in atTop, SessionFS a Y sym Q := by
  filter_upwards [prime_product,includes_eventuallyFS E] with Q hQ hi
  refine ⟨match_rowsFS G Y sym a D hs hem,?_,hi,hem,hQ⟩
  intro l τ f
  simp only [Graph.symbols,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fin.val_zero]
  rw [show (∑ j, ∑ i ∈ row (Y (sym j).val) l τ, f i) = _ from hb l τ f]
  simp [row,hem]

end OrderTriple.Torus
end

noncomputable section
namespace OrderTriple.Torus
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OAI.NumberTheory.Beal.Sensor OAI.NumberTheory.Beal.PowerPrice
open OAI.NumberTheory.Transcendence.Arith
open Placement OrderTriple.Tree Edges Broad Real Finset Filter NumberField
open scoped Classical Topology BigOperators
open OrderTriple.Press ProbeCalculus Module Atlas Relief Terrace OrderTriple.Graph
variable {K α : Type} [Field K] [NumberField K] [LinearOrder α] [Fintype α] {T : Layout}
    (G : Mesh α) (z : ℝ) (Y : Row K α) (l : T.Loc)
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Transcendence.Arith.Local
variable [IsGalois ℚ K] [IsTotallyComplex K] (Q : Finset Nat.Primes)
    (V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G z)) (L : ∀ v : FinPlace K, Fontaine v.resPrime)
    (X : Pattern T K α)
variable {H J : Type} [Fintype H] [Fintype J] [LinearOrder H] [DecidableEq J]
    {n : ℕ} {rank : H → ℕ} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
    {E : EndowmentFS K} {A₁ : TariffFS E G rank}
variable {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
open OrderTriple.Sym OrderTriple.Short
variable (a : TariffFS E G rank)
variable {C : RationalForms K J rank} (D : Delivery C E.z Y sym a.orders)
variable (U : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin))
open OrderTriple.Mass
variable [Nonempty J] {w B Z : ℝ} {r : FinPlace K → ℝ}
def roomFS (E : EndowmentFS K) (f : α → Band) (X : J → Pattern T K α) (rank : H → ℕ) :=
  (∑ j, mass f (packet (X j))) + exposureFS E * spanSize rank

include D in
theorem compare_allFS (he : DepictsFS (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueFS) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val))
    (hc : (Fintype.card (Channel J rank):ℝ) ≤ exp w)
    (hF : StableFrame C .square Z) (hg : 0 ≤ w) (hz : 0 ≤ Z)
    (hpay : ∀ v, AcceptFS E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport)
    (hp : ∀ {A} (e : Enlargement C (Reduction.bare G Y (Graph.symbols rank sym)) A),
      totalPrice D e G a.origin ≤ quotaFS a + B) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressureFS E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q)
        (fun j => Y (sym j).val) rank (centralFS G a) +
      2 * (B + (Z+w+1+w) * roomFS E (tile G a.origin) (fun j => Y (sym j).val) rank) := by
  obtain ⟨V,hV⟩ := witnessesFS (A₁:=a) hpay he
  refine ⟨V,?_⟩
  have ht := metric_transferFS D hV (open_sessionFS G Y sym a D hs hem hb) hc hF hg
    (depicts_massFS he (tile_apart' G a.origin)) hpay hfin hp
  filter_upwards [ht,balance_creditFS G Y sym hζ a D V he hs hem,
    allowance_boundFS G Y sym a D hs] with Q ht' hu ha
  unfold roomFS
  have h₁ := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ Z+w+1+w)
  linear_combination 2 * ht' + hu + 2 * h₁

end OrderTriple.Torus
end

/-
Using the verified square frame for the scaled orders.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentFS K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffFS E G rank)
omit [LinearOrder H] [Fintype H] in
lemma orders_risingFS (u : α) (τ : Gal(K/ℚ)) : Rising (a.orders u τ) := by
  intro h i j hij
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hij) _

omit [LinearOrder H] in
lemma orders_logFS (u : α) (τ : Gal(K/ℚ)) :
    ∑ i : BlockIndex rank, (a.orders u τ i:ℝ) * logsize (heightRowGP E.z) i.snd =
      totalIndex rank * a.base u * heightRowGP E.z +
      ∑ h, centralFS G a h u τ * totalLog (rank h) := by
  rw [Fintype.sum_sigma,totalIndex,sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  change ∑ i : N (rank h), ((a.offset h (a.residueFS τ) u + i.val*a.base u : ℕ):ℝ)
    * logsize (heightRowGP E.z) i = _
  simp only [Nat.cast_add,Nat.cast_mul]
  simp_rw [add_comm (a.offset h (a.residueFS τ) u:ℝ),mul_comm _ (a.base u:ℝ)]
  simpa only [centralFS,meanField,extraOrderFS,mul_comm (a.base u:ℝ) (Sym.index (rank h))]
    using packet_logsize (rank h) (heightRowGP E.z) (a.base u) (a.offset h (a.residueFS τ) u)

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentFS K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffFS E G rank)
variable (F : ∀ h, BlockFormGP E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAtGP F τ (L u τ) C)
def assemblyFS (ha : ∀ u τ, FacesAtGP F τ (L u τ) C) : Delivery (rawFormGP F C) E.z Y sym a.orders :=
  fun u τ => chartGP F (orders_risingFS a u τ) (L u τ) (ha u τ)

end OrderTriple.Exchange
end

/-
Applying the exchange comparison to tariffs with the scaled profile.
-/
noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentFS K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffFS E G rank)
variable [IsGalois ℚ K]
omit [LinearOrder H] in
lemma log_quotaFS (he : DepictsFS (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueFS) :
    widthSum (tile G a.origin)
      (fun u τ => ∑ i : BlockIndex rank, (a.orders u τ i:ℝ)*logsize (heightRowGP E.z) i.snd) =
      quotaFS a := by
  simp only [widthSum,orders_logFS,sum_add_distrib,mul_add,Press.quotaFS,add_comm (tracePriceFS a)]
  congr 1
  · have ht := depicts_massFS he (tile_apart' G a.origin)
    rw [← ht,mainSize,weightR,Layers.R,sum_mul, mul_sum]
    simp only [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
    exact sum_congr rfl fun _ _ => by ring
  have hh (u : α) :
      ∑ τ, ∑ h, centralFS G a h u τ * totalLog (rank h) =
        ∑ h, (∑ τ, centralFS G a h u τ) * totalLog (rank h) := by
    rw [sum_comm]
    simp only [sum_mul]
  simp only [hh,mul_sum,← mul_assoc]
  rw [sum_comm,tracePriceFS,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_mul,← mul_assoc,← central_massFS G a hs h]
  simp only [Torus.mass,mul_sum]

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentFS K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffFS E G rank)
variable (F : ∀ h, BlockFormGP E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAtGP F τ (L u τ) C)
variable [IsGalois ℚ K]
lemma assembly_priceFS (he : DepictsFS (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueFS)
    {size : Channel J rank → ℝ} {A : ℝ} (e : Enlargement (rawFormGP F C) size A) :
    totalPrice (assemblyFS Y sym a F L ha) e G a.origin ≤ Press.quotaFS a := by
  rw [← log_quotaFS a he hs]
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun τ _ => ?_) (Band.width_pos _).le
  exact chart_priceGP F (orders_risingFS a u τ) (L u τ) (ha u τ) e _ (fun _ => layers_le)

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentFS K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffFS E G rank)
variable (F : ∀ h, BlockFormGP E.z (rank h))
   (L : ∀ u τ, Lift K (a.orders u τ) (Graph.counts Y sym u τ))
   (ha : ∀ u τ, FacesAtGP F τ (L u τ) C)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [Nonempty α]
    {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    {D : ℝ} {r : FinPlace K → ℝ}
include ha in
lemma use_chartFS (he : DepictsFS (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueFS) (hem : ∀ k, Y 0 k = ∅)
    (hb : BalancedRows (fun j => Y (sym j).val))
    (hc : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (hC : Hinge C D)
    (hpay : ∀ v, AcceptFS E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressureFS E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q)
        (fun j => Y (sym j).val) rank (centralFS G a) +
      (8*D+10) * roomFS E (tile G a.origin) (fun j => Y (sym j).val) rank := by
  have heq := Fintype.card_congr (L (Classical.arbitrary α) 1).tag
  have hbc : (Fintype.card (BlockIndex rank):ℝ) ≤ exp D := heq.symm ▸ hc
  have hcc : (Fintype.card (Channel J rank):ℝ) ≤ exp (D+1) := by
    rw [Fintype.card_sum,heq,Nat.cast_add,exp_add]
    have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (exp_pos D).le
    linarith
  obtain ⟨V,hV⟩ := compare_allFS G Y sym hζ a (assemblyFS Y sym a F L ha) he hs hem hb hcc
    (stable_formGP F hbc hC) (by positivity) (by positivity) hpay hfin
    (B:=0) (fun e => by rw [add_zero]; exact assembly_priceFS Y sym a F L ha he hs e)
  refine ⟨V,?_⟩
  filter_upwards [hV] with Q hh using hh.trans_eq (by ring)

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentFS K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffFS E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K] [IsTotallyComplex K] [Nonempty J] [Nonempty α]
    {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
    {D : ℝ} {r : FinPlace K → ℝ} {s : H → ℤ}
    (F : ∀ h, BlockFormGP E.z (rank h)) (X : J → Pattern T K α)
lemma use_stepFS (he : DepictsFS (tile G a.origin) a.base E.cover)
    (hs : Function.Surjective a.residueFS) (hb : BalancedRows X)
    (hc : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (S : Step (fromPatterns X) (fullModelGP F a.orders) (gradeBy rank s) D)
    (hord : Monotone s)
    (hpay : ∀ v, AcceptFS E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G a.origin),
    ∀ᶠ Q in atTop, 2 * mainSize K rank * pressureFS E r ≤
      totalCost (tile G a.origin) (augmented V ground hζ Q) X rank (centralFS G a) +
      (8*D+10) * roomFS E (tile G a.origin) X rank := by
  have hp : fromPatterns X = Space.plain K
      (fun ω : α × Gal(K/ℚ) => Graph.counts (catalogue X) identifier ω.1 ω.2) :=
    congrArg (Space.plain K) (funext fun ω => funext fun i => (tally_counts X ω i).symm)
  rw [hp] at S
  let L := fun u τ => S.link (u,τ)
  have ha : ∀ u τ, FacesAtGP F τ (L u τ) S.coord := by
    intro u τ i j hij
    have h := S.lead (u,τ) i j (hord hij)
    simp only [Space.plain,Matrix.mul_one] at h
    exact h
  have hh : (fun j : J => catalogue X (identifier j).val) = X := funext (catalogue_get X)
  have h := use_chartFS (catalogue X) identifier a F L ha hζ he hs (fun _ => rfl)
    (by rw [hh]; exact hb) hc hd S.tame hpay hfin
  rwa [hh] at h

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentFS K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffFS E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsFS (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
def takeTariffFS (hζ : IsPrimitiveRoot ζ M) (n : ℕ) (he : DepictsFS (tile G u) v E.cover)
    (d : α → ℕ) (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) :
    TariffFS E G (mixed n : Parts K I → ℕ) where
  origin := u
  base := v
  enough := (depicts_massFS he (tile_apart' G u)).ge
  m := M
  nz := inferInstance
  residueFS := project hζ
  law := Quadratic.frob_residues hζ
  offset j q := extras d o j q⁻¹

omit [Fintype I] [DecidableEq I] in
lemma tariff_ordersFS (n : ℕ) :
    (takeTariffFS hζ n he d o).orders = prescribed (Torus.shade hζ) v d o n := by
  ext a σ i
  rfl

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentFS K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffFS E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsFS (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] [Nonempty J] [Nonempty α]
   {D : ℝ} {r : FinPlace K → ℝ}
   (R : ReferenceGP E.z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
   (X : J → Pattern T K α)
lemma use_mixedFS (hb : BalancedRows X) (hx : (Fintype.card J:ℝ) ≤ exp D) (hd : 0 ≤ D)
    (S : Step (fromPatterns X) ((shiftedFamily (mainFamilyGP R hc v d)).plus
        (finalRows (Torus.shade hζ) o)) (label _ (whole st)) D)
    (hpay : ∀ v, AcceptFS E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G u),
    ∀ᶠ Q in atTop, 2 * mainSize K (mixed n : Parts K I → ℕ) * pressureFS E r ≤
      totalCost (tile G u) (augmented V ground hζ Q) X (mixed n)
        (centralFS G (takeTariffFS hζ n he d o)) +
      (8*D+10) * roomFS E (tile G u) X (mixed n : Parts K I → ℕ) := by
  let s : Parts K I → ℤ := collapse (whole st)
  obtain ⟨ord,ho⟩ := order_refines s
  let _ : DecidableEq (Parts K I) := ord.toDecidableEq
  let B := formsAtGP I R hc
  let a := takeTariffFS hζ n he d o
  let U : Step (fromPatterns X) (fullModelGP B a.orders) (gradeBy _ s) D := by
    rw [show a.orders = _ from tariff_ordersFS hζ he o n]
    apply S.pull (Same.refl _) (togetherFinalGP (Torus.shade hζ) R hc v d o)
    intro i j hij
    change label _ (whole st) (flattenMixed n i) ≤ label _ (whole st) (flattenMixed n j)
    rw [collapse_order,collapse_order]
    exact hij
  exact use_stepFS a hζ B X he (project_onto hζ) hb hx hd U ho hpay hfin

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentFS K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffFS E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsFS (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)

omit [DecidableEq I] in
lemma active_costFS (n : ℕ) (W : Profile K α → Profile K α → ℝ) :
    (∑ j : Parts K I, (mixed n j+1:ℝ)*blockCost (tile G u) W
        (centralFS G (takeTariffFS hζ n he d o) j)) =
      Fintype.card Gal(K/ℚ) * ((n+1:ℝ) * blockCost (tile G u) W (midpoint n v d)) +
      ∑ i, residualCost (tile G u) hζ W (o i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sigma]
  congr 1
  · rw [← nsmul_eq_mul,← card_univ,← sum_const]
    exact sum_congr rfl fun _ _ => rfl
  refine sum_congr rfl fun i _ => sum_congr rfl fun g _ => ?_
  have h : centralFS G (takeTariffFS hζ n he d o) (.inr ⟨i,g⟩) =
      terminalProfile hζ (o i) g := by
    funext a τ
    change (↑(0:ℕ):ℝ)/2 * v a + _ = _
    rw [Nat.cast_zero,zero_div,zero_mul,zero_add]
    rfl
  rw [h,show mixed n (Sum.inr (⟨i,g⟩ : Σ _ : I, Gal(K/ℚ)) : Parts K I) = 0 from rfl]
  simp

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentFS K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffFS E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsFS (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] {f : α → Band} {B H₀ p c D : ℝ}
variable {ι₀ ρ : (α × Gal(K/ℚ) → ℕ) → ℝ → Prop}
    (P : Deck ι₀) (R₀ : Deck ρ) (X : P.I → Pattern T K α)
    (L : ∀ i, Terminal (Torus.shade hζ) (R₀.ord i) H₀)
    (hx : ∀ i, feasibleInput f hζ B (P.fee i) (X i))
    (hl : ∀ i, feasibleOutput f hζ (R₀.fee i) (L i).value)

omit [LinearOrder α] [IsTotallyComplex K] in
include hx in
omit [DecidableEq I] in
lemma room_boundFS (E : EndowmentFS K) (n : ℕ) (hB : 0 ≤ B) (hp : P.count ≤ p) :
    roomFS E f (inputsOf P X) (mixed n : Parts K I → ℕ) ≤
      Fintype.card Gal(K/ℚ)*(p*B+exposureFS E*((n+1:ℝ)*n)) := by
  rw [Torus.roomFS,scaled_span,mul_add,mul_left_comm (Fintype.card Gal(K/ℚ):ℝ) (exposureFS E)]
  apply add_le_add_left
  apply (sum_le_sum (g:=fun _ => B) fun j _ => (hx j.fst).1 j.snd).trans
  rw [sum_const,card_univ,nsmul_eq_mul,card_copies,mul_assoc]
  gcongr

end OrderTriple.Exchange
end

noncomputable section
namespace OrderTriple.Exchange
open OrderTriple.Sym OrderTriple.Graph Matrix Finset NumberField Real Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic OAI.NumberTheory.Beal.Spectral
open scoped Classical BigOperators Matrix Topology ComplexConjugate
variable {K I J : Type} [Field K] [NumberField K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {n : ℕ} {z : K} {w : ℝ} {σ τ : Gal(K/ℚ)} {v : InfinitePlace K}
open OrderTriple.Neutral OrderTriple.Short
variable {φ : K →+* ℂ} {i j : N n}
open OrderTriple.Press OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Prism
variable {H : Type} [Fintype H] [LinearOrder H] {rank : H → ℕ}
  {b : BlockIndex rank → ℕ} {q : J → ℕ}
  {C : RationalForms K J rank} (B : ∀ h, BlockFormGP z (rank h))
open OrderTriple.Torus OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.WindowPrice
open OrderTriple.Tree Placement Placement.Terrace Module
variable {α : Type} [Fintype α] [LinearOrder α] {G : Mesh α} {E : EndowmentFS K}
  {T : Layout} (Y : ℕ → Pattern T K α) (sym : J → Fin (n+1))
  (a : TariffFS E G rank)
open OAI.NumberTheory.Transcendence.Arith OrderTriple.Mass OrderTriple.Atlas
variable [IsGalois ℚ K]
   {M : ℕ} [Fact M.Prime] {ζ : K} (hζ : IsPrimitiveRoot ζ M)
   {u : ℝ} {v d : α → ℕ} (he : DepictsFS (tile G u) v E.cover)
   (o : I → Gal(K/ℚ) → UnitsM M → α → ℕ) (st : I → Gal(K/ℚ) → ℤ)
variable [IsTotallyComplex K] {f : α → Band} {B H₀ p c D : ℝ}
variable [Nonempty α]
   {r : FinPlace K → ℝ} {g₀ : ℝ}
   (R : ReferenceGP E.z n) (hc : (Fintype.card (N n):ℝ) ≤ exp (w-4))
   (A : Program (onMenu (tile G u) hζ T B) (mayExit (tile G u) hζ H₀)
     (empty K (α × Gal(K/ℚ))) (mainFamilyGP R hc v d) p c D)
include A he in
lemma price_programFS (hg : 0 ≤ g₀) (hw : (Fintype.card Gal(K/ℚ):ℝ) ≤ exp g₀)
    (hB : 0 ≤ B) (hH : 0 ≤ H₀)
    (hpay : ∀ v, AcceptFS E.cover E.y v (E.w v) (r v) (E.f v))
    (hfin : r.HasFiniteSupport) :
    ∃ V : ∀ v : FinPlace K, Mosaic v.resPrime (tile G u),
    ∀ᶠ Q in atTop, 2 * (finrank ℚ K * Sym.index n) * pressureFS E r ≤
      c + (n+1:ℝ)*blockCost (tile G u) (augmented V ground hζ Q) (midpoint n v d) +
      (8*(D+H₀+(D+g₀))+10) * (p*B+exposureFS E*((n+1:ℝ)*n)) := by
  choose X hX hx using A.P.valid
  choose L hl using A.R.valid
  let _ : Nonempty (Copies A.P) := A.hasPackets
  let o' := fun i => (L i).value
  let t' := fine A.stamp (fun i => (L i).stamp)
  let Y := inputsOf A.P X
  let U : Step (fromPatterns Y) ((shiftedFamily (mainFamilyGP R hc v d)).plus
      (finalRows (Torus.shade hζ) o')) (label _ (whole t')) (D+H₀+(D+g₀)) :=
    (A.finished L hH hw).pull (matchInputs A.P X hX) (Same.refl _) (fun _ _ h => h)
  have hd : 0 ≤ D := zero_le_one.trans A.pos
  have hu := (A.inputBound hw).trans (exp_le_exp.mpr (by linarith : D+g₀ ≤ D+H₀+(D+g₀)))
  obtain ⟨V,hV⟩ := use_mixedFS hζ he o' t' R hc Y (input_balanced _ _) hu
    (by positivity) U hpay hfin
  refine ⟨V,?_⟩
  filter_upwards [hV,all_packets hζ A.P X hx V,all_outputs hζ A.R L hl V] with Q h₁ h₂ h₃
  rw [scaled_size,totalCost,active_costFS] at h₁
  exact cancel_copies h₁ h₂ h₃ A.cost
    (room_boundFS (I:=A.R.I) hζ A.P X hx E n hB A.amount)
    (by positivity) (by positivity)

end OrderTriple.Exchange
end

/-
The global spectral comparison for the three-band profile.
-/
noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 174 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)

omit [IsGalois ℚ K] [IsTotallyComplex K] in
lemma center_targetFS : centerOrder K (targetRecipeFS c hB hZ) N =
    cut N (((2*l : ℕ):ℝ) • beamStreamFS K B) := by
  rw [centerOrder,mid_plate]
  funext i σ
  simp only [plate,mem_univ,ite_true,Recipe.central,target_midFS,Nat.cast_mul,cut,
    Pi.smul_apply,smul_eq_mul,beamStreamFS]

include hn in
lemma center_costFS (V : ∀ v : FinPlace K, Mosaic v.resPrime (units N)) :
    ∀ᶠ Q in atTop,
      blockCost (units N) (augmented V ground hζ Q) (centerOrder K (targetRecipeFS c hB hZ) N) =
        Fintype.card Gal(K/ℚ) * (((2*l:ℕ):ℝ)^2 * traceLimitFS B -
          (solo ((targetRecipeFS c hB hZ).central N) + duet ((targetRecipeFS c hB hZ).central N))) := by
  filter_upwards [beam_valueFS hζ (show 0 < B by omega) hn V] with Q hQ
  rw [blockCost,centerOrder,mid_real]
  rw [← centerOrder]
  rw [center_targetFS]
  change energy hζ _ _ ⟨N,V,Q⟩ - _ = _
  rw [energy_square,hQ]
  ring

end OrderTriple.Realization
end

noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 174 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentFS K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
def pricedFS (E : EndowmentFS K) (r : FinPlace K → ℝ)
    (B Z l d₀ j : ℕ) (w : ℝ) (s : Rates) :=
  let e := Fintype.card Gal(K/ℚ)
  e * Sym.index (2*l) * (2*pressureFS E r - archFS E.cover) ≤
    costMain e l d₀ (traceLimitFS B) (reflectedFS E.cover) (s.costQuota j) +
      matrixError B Z e l j w (s.packetQuota j) (exposureFS E)

include hb hB hn in
lemma realized_priceFS [NeZero N] (hz : 8*l ≤ s.Z) (hj : j*d₀ = l)
    (hc : (Fintype.card (MonoIdx l):ℝ) ≤ exp (w-4)) (hc' : Capacity (MonoIdx l) s w)
    (hp : ∀ v, AcceptFS E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport) :
    pricedFS E r B Z l d₀ j w s := by
  let a := targetRecipeFS E.cover hB hz
  let R := chooseRefGP E.z (2*l)
  obtain ⟨A⟩ := run_districts a hb (R.bases hc) hc' hj
  have he : DepictsFS (tile (grid N) 0) (a.orders N) E.cover :=
    depicts_shapeFS E.cover (hB.trans hn)
  obtain ⟨V,hV⟩ := price_programFS (G:=grid N) (u:=0) (E:=E) (T:=T.tree)
    (B:=leafBudget K T.tree) (H₀:=sortSize K) (d:=a.shifts N)
    hζ he R hc A (by positivity) (cast_le_exp (Fintype.card Gal(K/ℚ)))
    (by unfold leafBudget; positivity) (by unfold sortSize; positivity) hp hf
  obtain ⟨Q,hQ,hcQ⟩ := (hV.and (center_costFS hζ E.cover hB hz hn V)).exists
  have hs : solo (a.coeff N) = diagonalFS E.cover := solo_valueFS E.cover (hB.trans hn)
  have hd : duet (a.coeff N) = reflectedFS E.cover := duet_valueFS E.cover (hB.trans hn)
  have he' : Exchange.midpoint (K:=K) (2*l) (a.orders N) (a.shifts N) =
      centerOrder K (targetRecipeFS E.cover hB hz) N := rfl
  unfold units at hcQ
  rw [int_degree,he',hcQ,hs,hd,← count_rows,leaf_price] at hQ
  exact simplify_price rfl (diagonal_subFS E.cover) hQ

end OrderTriple.Realization
end

noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 174 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentFS K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, AcceptFS E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)
include hp hf hB
lemma dyadic_priceFS {h : ℕ} (hz : 8*l ≤ 2^h-1) (hl : 1 ≤ l) (hj : j*d₀ = l)
    (hw : wide M B) (h₀ : 0 ≤ C) (hr : 2*(2^h-1) ≤ k*H)
    (hd : Module.finrank ℚ K ≤ d*M) (hC : CoreBound hζ B C)
    (hc : (Fintype.card (MonoIdx l):ℝ) ≤ exp (w-4))
    (hc' : Capacity (MonoIdx l) (charges hw h₀ d hr) w) :
    pricedFS E r B (2^h-1) l d₀ j w (charges hw h₀ d hr) := by
  let _ : NeZero (2^h-1) := ⟨by omega⟩
  obtain ⟨L⟩ := leaf_map (Portions B (2^h-1)) h
  obtain ⟨n,hb,hn⟩ := ((all_banks hζ hw L h₀ hr hd hC).and (eventually_ge_atTop B)).exists
  let _ : NeZero n := ⟨by omega⟩
  exact realized_priceFS hζ hB hn hb hz hj hc hc' hp hf

end OrderTriple.Realization
end

noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 174 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentFS K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, AcceptFS E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)
include hζ hp hf hB
lemma field_estimateFS (hw : wide M B) (hd : Module.finrank ℚ K ≤ d*M)
    (hδ : 0 < δ) (hz : 4*traceLimitFS B ≤ δ)
    (hj : 1 ≤ j) (hβ : 2 * |reflectedFS E.cover| ≤ δ*j)
    (ht : leakage B d M ≤ tolerance δ j) :
    2*pressureFS E r ≤ archFS E.cover + 8*δ := by
  obtain ⟨C,h₀,hC⟩ := core_quadratic hζ B
  have hη := tolerance_pos hδ j
  obtain ⟨k,hk,hK⟩ := choose_depth C hη
  obtain ⟨U,hU⟩ := exists_tall hj k
  let e := Fintype.card Gal(K/ℚ)
  have he : 1 ≤ e := Fintype.card_pos
  let D := matrixFactor e j (4+U) * loadScale B e k j (exposureFS E)
  obtain ⟨a,h,H,ha,hl,hL,hL',hr,hr',hc,hD⟩ := choose_sizes hδ hη hk hj C D
  let s := charges hw h₀ d hr
  have hq : Quiet s (tolerance δ j) :=
    charges_quiet hw h₀ hr ht hη hk hK hc (by omega) hr'
  obtain ⟨hw₁,hw₂⟩ := hU.sufficient ha (show s.k = k from rfl)
  have hP := dyadic_priceFS hζ hB hp hf hL hl rfl hw h₀ hr hd hC hw₁ hw₂
  have hR := small_matrix hδ he ha hU rfl hL' (show s.k = k from rfl) hD
  exact four_errors hδ he hl rfl hz hβ (quota_bound hq hδ hL') hR hP

end OrderTriple.Realization
end

noncomputable section
namespace OrderTriple.Realization
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cone
open NumberField Real Filter Finset OrderTriple.Press OrderTriple.Placement OrderTriple.Torus
open OrderTriple.Atlas OrderTriple.Graph OrderTriple.Carry
open scoped Classical BigOperators Topology
variable {K : Type} [Field K] [NumberField K] {M : ℕ} [Fact M.Prime] {ζ : K}
    {N B : ℕ} {t : ℝ}
open OrderTriple.Exchange
variable (hζ : IsPrimitiveRoot ζ M) (P : Pulse M) {σ : Gal(K/ℚ)}
open OAI.NumberTheory.Transcendence.Arith
variable [IsGalois ℚ K] {a b : Stream K} {y : ℝ → Gal(K/ℚ) → ℝ}
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Fontaine
variable {p : Nat.Primes} {v : FinPlace K} {Q : Finset Nat.Primes}
open OrderTriple.Mass OrderTriple.Sym OrderTriple.Energy OAI.NumberTheory.Beal.Spectral
variable [IsTotallyComplex K] {l Z d₀ j : ℕ} (c : Cover)
    (hB : 174 ≤ B) (hZ : 8*l ≤ Z) (hn : B ≤ N)
variable {E : EndowmentFS K} {r : FinPlace K → ℝ}
    {w : ℝ} [NeZero B] {hw : wide M B}
    {s : Rates} {T : LeafMap Z (Portions B Z)}
    (hb : AllBanks hζ hw T s N)
variable {d H k : ℕ} {C U δ : ℝ}
    (hp : ∀ v, AcceptFS E.cover E.y v (E.w v) (r v) (E.f v)) (hf : r.HasFiniteSupport)

lemma cutoff_existsFS (hδ : 0 < δ) : ∃ B : ℕ, 174 ≤ B ∧ 4*traceLimitFS B ≤ δ := by
  have ht : Tendsto (fun B => 4 * traceLimitFS B) atTop (𝓝 0) := by
    simpa using trace_zeroFS.const_mul 4
  obtain ⟨B,hB,h⟩ := ((eventually_ge_atTop 174).and (ht.eventually (gt_mem_nhds hδ))).exists
  exact ⟨B,hB,h.le⟩

lemma clips_existFS (c : Cover) (hδ : 0 < δ) :
    ∃ j : ℕ, 1 ≤ j ∧ 2 * |reflectedFS c| ≤ δ*j := by
  obtain ⟨j,hj⟩ := exists_nat_ge (2 * |reflectedFS c| / δ)
  exact ⟨j+1,Nat.succ_pos _,(div_le_iff₀' hδ).mp (hj.trans (by simp))⟩

theorem suffices_boundFS (c : Cover) : Completion.SufficesFS c := by
  intro ε hε d
  let δ := ε/8
  have hδ : 0 < δ := div_pos hε (by norm_num)
  obtain ⟨B,hB,hz⟩ := cutoff_existsFS hδ
  obtain ⟨j,hj,hβ⟩ := clips_existFS c hδ
  obtain ⟨M,hp,hw,ht⟩ := prime_choice B d (tolerance_pos hδ j)
  refine ⟨M,hp,?_⟩
  let _ : Fact M.Prime := ⟨hp⟩
  let _ : NeZero B := ⟨by omega⟩
  intro K _ _ _ _ ζ hζ hd
  refine Completion.neededFS ?_ hε
  intro E hc r ha hf
  rw [← hc] at hβ
  have h := field_estimateFS hζ hB ha hf hw hd hδ hz hj hβ ht
  exact h.trans_eq (by unfold δ; ring)

end OrderTriple.Realization
end
