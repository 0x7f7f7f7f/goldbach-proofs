import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup065CoverFrameWeight
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup064CoverTwistFrame
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping

section zCoverPeak

/-! The least common divisor-count bound is attained by a nonzero polynomial in the window. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

lemma peak_exists (K : Type) [Field K] [Fintype K] (d : ℕ) :
    ∃ Y : ℝ, DivisorCap K d Y ∧ ∀ Z, DivisorCap K d Z → Y≤Z := by
  let S := (V K (d+1)).erase 0
  have hh : S.Nonempty := ⟨1,mem_erase.mpr ⟨one_ne_zero,
    CuspWindow.mem_iff.mpr (.inr (by simp))⟩⟩
  obtain ⟨f,hf,hg⟩ := exists_max_image S (fun f => ((divs f).card:ℝ)) hh
  refine ⟨(divs f).card,?_,?_⟩
  · intro g hn hd
    exact hg g (mem_erase.mpr ⟨hn,CuspWindow.mem_iff.mpr (.inr (by omega))⟩)
  intro Z hZ
  obtain ⟨hn,hh'⟩ := mem_erase.mp hf
  have := (CuspWindow.mem_iff.mp hh').resolve_left hn
  exact hZ f hn (by omega)

def peak (K : Type) [Field K] [Fintype K] (d : ℕ) := Classical.choose (peak_exists K d)

lemma peak_cap (K : Type) [Field K] [Fintype K] (d : ℕ) : DivisorCap K d (peak K d) :=
  (Classical.choose_spec (peak_exists K d)).1

lemma peak_le {Y : ℝ} (h : DivisorCap K d Y) : peak K d ≤ Y :=
  (Classical.choose_spec (peak_exists K d)).2 Y h

lemma peak_nonneg (K : Type) [Field K] [Fintype K] (d : ℕ) : 0≤peak K d :=
  cap_nonneg (peak_cap K d)

end DSWBlock.Cover

end

end zCoverPeak

section zCoverPeakRate

/-! Arbitrarily small exponential loss in the divisor bound preserves the upper rate. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable {L B q : ℝ}

lemma small_exponent (hq : 1 < q) (hB : 1 < B) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ,
      q^(δ*(↑(2*(m*d)):ℝ))=B^(2*m) := by
  have h₁ := Real.log_pos hq
  have h₂ := Real.log_pos hB
  refine ⟨Real.log B/(Real.log q*d),by positivity,?_⟩
  intro m
  rw [← Real.rpow_natCast B,Real.rpow_def_of_pos (by linarith : 0 < q),
    Real.rpow_def_of_pos (by linarith : 0 < B)]
  congr 1
  push_cast
  field_simp

lemma peak_rate (ho : Odd (Fintype.card K)) (hl : 0 < L) (hd : 0 < d) :
    UpperRate L (fun m => L^(2*m)*peak K (2*(m*d))) := by
  intro B hb
  have hq : 1 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.one_lt_card (α:=K)
  obtain ⟨δ,hδ,h⟩ := small_exponent hq ((one_lt_div hl).mpr hb) hd
  obtain ⟨A,hA,hc⟩ := divisor_cap ho hδ
  refine ⟨A,hA,fun m => ?_⟩
  have hx := peak_le (hc (2*(m*d)))
  rw [h m] at hx
  refine (mul_le_mul_of_nonneg_left hx (pow_nonneg hl.le (2*m))).trans_eq ?_
  rw [mul_left_comm,← mul_pow,mul_div_cancel₀ _ hl.ne']

lemma rate_linear {a : ℕ → ℝ} (hl : 0 < L) (h : UpperRate L a) :
    UpperRate L (fun m => ((↑(2*m:ℕ):ℝ)+1)*a m) := by
  intro B hb
  obtain ⟨b,hb',hB⟩ := exists_between hb
  obtain ⟨A,hA,hc⟩ := h b hb'
  refine slow_rate (a:=fun m => ((↑(2*m:ℕ):ℝ)+1)*a m) (hl.trans hb') hA.le ?_ B hB
  intro m
  rw [mul_assoc,mul_comm (b^(2*m))]
  exact mul_le_mul_of_nonneg_left (hc m) (by positivity)

end DSWBlock.Cover

end

end zCoverPeakRate

section zCoverPolyRate

/-! Growth-rate estimates stable under fixed powers of the index and the number of heights. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable {L : ℝ} {a : ℕ → ℝ}

lemma rate_power (hl : 0 < L) (h : UpperRate L a) (d : ℕ) :
    UpperRate L (fun m => ((↑(2*m+1:ℕ):ℝ)^d)*a m) := by
  induction d with
  | zero => simpa
  | succ d ih =>
    have ht := rate_linear hl ih
    simp only [Nat.cast_add,Nat.cast_one,pow_succ',mul_assoc] at ht ⊢
    exact ht

lemma rate_heights (hl : 0 < L) (h : UpperRate L a) (ha : ∀ m, 0 ≤ a m) (r k : ℕ) :
    UpperRate L (fun m => (↑(r+m*k):ℝ)*a m) := by
  have hc : 0 < (r:ℝ)+k+1 := by positivity
  refine ((rate_linear hl h).scale hc).tail hl 0 ?_
  intro m _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (ha m)
  push_cast
  nlinarith [show 0 ≤ (m:ℝ)*r by positivity,show 0 ≤ (m:ℝ)*k by positivity]

variable [Fintype (AdjoinRoot Q)]

def squareCost (Q P : K[X]) [Fintype (AdjoinRoot Q)] (r m : ℕ) :=
  outCost Q P r m (peak K (2*(m*P.natDegree)))

lemma square_rate (Q : K[X]) [Fintype (AdjoinRoot Q)] (ho : Odd (Fintype.card K))
    (hd : 0 < P.natDegree) (r : ℕ) : UpperRate (rootSize P) (squareCost Q P r) := by
  have hl := rootSize_pos P
  have hf : 0 < outFactor Q := by unfold outFactor pairSize;positivity
  have ht := (rate_power hl (peak_rate ho hl hd) P.natDegree).scale hf
  unfold squareCost outCost
  simp only [mul_assoc (outFactor Q)]
  refine rate_heights hl ht ?_ _ _
  intro m
  have := peak_nonneg K (2*(m*P.natDegree))
  positivity

end DSWBlock.Cover

end

end zCoverPolyRate

section zCoverRawRate

/-! An upper rate for the twisted return over the extension descends to ordinary returns. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable {E : Type} [Field E] [Fintype E] {a₀ : E} [Fintype (AdjoinRoot Q)]

theorem ordinary_raw_rate (κ : K →+* E) [Fintype (AdjoinRoot (Q.map κ))]
    (hq : Q.Monic) (hc : IsCoprime Q P) (hp : Irreducible P) (hm : P.Monic)
    (ha : (P.map κ).eval a₀=0) (he : Fintype.card E=Fintype.card K^P.natDegree)
    (ho : Odd (Fintype.card K)) (hd : 2≤P.natDegree) (hr : 0<r)
    (ht : UpperRate (rootSize P) (totalRaw (powerHom κ) (residuePower κ Q) (X-C a₀) r)) :
    UpperRate (rootSize P) (ordinaryRaw Q P r) := by
  have hl : 0 < P.natDegree := by omega
  refine ((ht.plus (plain_rate P r)).plus (square_rate Q ho hl r)).tail (rootSize_pos P) 1 ?_
  intro m h
  obtain ⟨F,hF,j,hj⟩ := compare_raw κ hq hc hp hm ha he (two_ne ho) hd h hr
  refine hj.trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · exact plain_compare _ hp hm (irreducible_X_sub_C a₀) (monic_X_sub_C a₀)
      (natDegree_X_sub_C _) he h r
  exact omitted_le _ (two_ne ho) hm (Nat.mul_pos h hl) (peak_cap K _) _

end DSWBlock.Cover

end

end zCoverRawRate

section zCoverRawCost

/-! Undoing the second-order difference costs only a linear factor in the exponent. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable {L A : ℝ} {y : ℕ → ℝ}

def rawCost (L A : ℝ) (m : ℕ) := (↑(2*m:ℕ)+1 : ℝ)*L^(2*m)*A

lemma rawCost_pos (ha : 0≤A) (m : ℕ) : 0≤rawCost L A m := by
  rw [rawCost,pow_mul]
  positivity

lemma rawCost_rate (hl : 0 < L) (ha : 0≤A) : UpperRate L (rawCost L A) :=
  slow_rate hl ha (fun _ => le_rfl)

lemma rawCost_guard (ha : 0≤A) (h₀ : y 0 ≤ A)
    (h : ∀ m, y (m+1)-L^2*y m ≤ L^(2*(m+1))*A) (m : ℕ) :
    y m ≤ rawCost L A m := by
  induction m with
  | zero => simpa [rawCost]
  | succ m ih =>
    have ht := mul_le_mul_of_nonneg_left ih (sq_nonneg L)
    have hn : 0≤L^(2*(m+1))*A := by rw [pow_mul];positivity
    refine (show y (m+1) ≤ L^2*rawCost L A m + 2*L^(2*(m+1))*A by
      linarith only [ht,h m,hn]).trans_eq ?_
    rw [rawCost,rawCost,Nat.mul_succ,pow_add]
    push_cast
    ring

lemma rate_rows {T : ℕ → ℕ → ℝ} (hl : 0<L) (ha : 0≤A)
    (h : ∀ s m, T s m ≤ rawCost L A m) (r k : ℕ) :
    UpperRate L (fun m => ∑ s ∈ range (r+m*k), T s m) := by
  refine (rate_heights hl (rawCost_rate hl ha) (rawCost_pos ha) r k).tail hl 0 ?_
  intro m _
  have ht := sum_le_sum (s:=range (r+m*k)) fun s _ => h s m
  rwa [sum_const,card_range,nsmul_eq_mul] at ht

end DSWBlock.Cover

end

end zCoverRawCost

section zCoverTwistedZero

/-! A twisted packet of determinant one is contained in the automorphism group. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable [Fintype (AdjoinRoot Q)]

lemma zero_packet (P : K[X]) (D : Arr K) (s : ℕ) :
    twistedPacket P D s 0 ⊆ autos K s 0 := by
  intro A ha
  obtain ⟨hd,hb⟩ := mem_bases.mp (mem_filter.mp ha).1
  apply mem_autos.mpr
  simpa using And.intro hd hb.toShape

lemma twisted_zero (P : K[X]) (ρ : AdjoinRoot Q →+* AdjoinRoot Q) (hq : Q.Monic)
    (D : Arr K) (s : ℕ) :
    volume K s * twistedSum (res Q) P (resPair ρ) D s 0 ≤ pairSize Q := by
  have := quotient_artinian hq
  have ht : ∀ A ∈ twistedPacket P D s 0,
      twistedDeviation (resPair ρ) (A.map (res Q)) ≤ pairSize Q := by
    intro A ha
    have hu : IsUnit (A.map (res Q)).det := by
      rw [Arr.det_map,(mem_autos.mp (zero_packet P D s ha)).1,map_one]
      exact isUnit_one
    rw [deviation_lines ρ hu]
    exact (sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr (card_le_univ _))
  have hh := sum_le_sum ht
  rw [sum_const,nsmul_eq_mul] at hh
  rw [twistedSum,volume,invAut]
  dsimp only
  rw [inv_mul_le_iff₀ (card_autos_pos K s 0)]
  exact hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card (zero_packet P D s))) (Nat.cast_nonneg _))

end DSWBlock.Cover

end

end zCoverTwistedZero

section zCoverTwistedRaw

/-! A prime norm estimate gives the required upper rate for twisted raw sums with arbitrary coefficient and residue actions. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable [Fintype (AdjoinRoot Q)]

lemma twisted_raw_bound (ρ : AdjoinRoot Q →+* AdjoinRoot Q) (hq : Q.Monic)
    (hp : Irreducible P) (hm : P.Monic) (hc : IsCoprime Q P) (hb : PrimeBound (res Q) P)
    (D : Arr K) (s m : ℕ) :
    volume K s * twistedSum (res Q) P (resPair ρ) D s m ≤
      rawCost (rootSize P) (pairSize Q + twistedCharge (resPair ρ)) m := by
  have ht : 0 ≤ twistedCharge (resPair ρ) := sum_nonneg fun _ _ => by positivity
  have hq' : 0 ≤ pairSize Q := Nat.cast_nonneg _
  refine rawCost_guard
    (y:=fun i => volume K s * twistedSum (res Q) P (resPair ρ) D s i)
    (add_nonneg hq' ht) ((twisted_zero P ρ hq D s).trans (le_add_of_nonneg_right ht)) ?_ _
  intro i
  rw [rootSize_sq,mul_left_comm _ (volume K s),← mul_sub,← twistedStep]
  have ha := hb.twisted_le hp hm (unit_mk hc) (correct_res ρ) D s (i+1)
  exact (le_abs_self _).trans (ha.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left hq') (pow_nonneg (rootSize_pos P).le _)))

theorem twisted_raw_rate (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (hq : Q.Monic) (hp : Irreducible P) (hm : P.Monic) (hc : IsCoprime Q P)
    (hb : PrimeBound (res Q) P) (r : ℕ) :
    UpperRate (rootSize P) (totalRaw θ ρ P r) := by
  let A := pairSize Q + twistedCharge (resPair ρ)
  have ha : 0 ≤ A := add_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => by positivity)
  unfold totalRaw
  refine rate_rows (T:=rawSum θ ρ P) (rootSize_pos P)
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (SL K))) ha) ?_ _ _
  intro s m
  have hh := sum_le_sum (s:=(univ : Finset (SL K)))
    fun g _ => twisted_raw_bound ρ hq hp hm hc hb (offsetFrame θ g) s m
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hh
  refine hh.trans_eq ?_
  unfold A rawCost
  ring

end DSWBlock.Cover

end

end zCoverTwistedRaw

section zCoverRawHeight

/-! A uniform lower bound for each unsigned Chebyshev trace recovers the upper rate at any one height. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable {L A : ℝ} {T : ℕ → ℕ → ℝ}

lemma separate_height (hl : 0<L) (ha : 0≤A) (hk : 0<k)
    (h : ∀ s m, -T s m ≤ rawCost L A m)
    (ht : UpperRate L (fun m => ∑ s ∈ range (r+m*k), T s m)) (s : ℕ) :
    UpperRate L (T s) := by
  have hh := rate_heights hl (rawCost_rate hl ha) (rawCost_pos ha) r k
  refine (ht.plus hh).tail hl (s+1) ?_
  intro m hm
  have hk' := Nat.le_mul_of_pos_right m hk
  have hp (i : ℕ) : 0 ≤ T i m + rawCost L A m := by linarith only [h i m]
  have hx := single_le_sum (f:=fun i => T i m + rawCost L A m)
    (fun i _ => hp i) (mem_range.mpr (show s<r+m*k by omega))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hx
  exact (le_add_of_nonneg_right (rawCost_pos ha m)).trans hx

variable {R : Type} [CommRing R] [Fintype R] {V : ℕ → FamilyEnd K R}

lemma height_guard (h : GramLaw k L V) (s m : ℕ) :
    -heightTrace V s m ≤ rawCost L (2*heightCharge R) m := by
  have ha := mul_nonneg (by norm_num : (0:ℝ)≤2) (charge_pos R)
  refine rawCost_guard (y:=fun m => -heightTrace V s m) ha ?_ ?_ m
  · refine le_trans (neg_nonpos.mpr ?_) ha
    rw [heightTrace,Nat.mul_zero]
    apply div_nonneg _ (volume_pos K s).le
    exact sum_nonneg fun x hx => h.base_pos (origin_clean hx s) (origin_stops K s x)
  intro i
  have ht := h.height_lower s (i+1)
  rw [heightDiff] at ht
  linarith only [ht]

end DSWBlock.Cover

end

end zCoverRawHeight

section zCoverRawPrime

/-! The raw upper rate suffices for the sharp prime norm, via the trace criterion at fixed height. -/
noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock.Cover
open Plane Congruence Transfer
open OddEulerRemoval (divs)
variable {K : Type} [Field K] [Fintype K] {P Q H f g : K[X]} {θ : K →+* K}
  {s t n m i r k u v b d : ℕ} {D : Arr K} {a : K}

variable [Fintype (AdjoinRoot Q)]

lemma height_move (hu : IsUnit (res Q P)) (s m : ℕ) :
    heightTrace (fun j => move (res Q) (P^j)) s m =
    volume K s * lineSum (res Q) (finitePacket P s m) := by
  have hf : ∀ {X}, Clean X → Clean (move (res Q) (P^(2*m)) X) :=
    fun {_} hx => hx.move (res Q) (by rw [map_pow]; exact hu.pow _)
  rw [heightTrace,matrix_return (packet_unit hu s m) hf (move_identity_frame (res Q) P s m)]
  field_simp [(volume_pos K s).ne']

lemma raw_height_eq (hu : IsUnit (res Q P)) (r m : ℕ) :
    ordinaryRaw Q P r m = (Fintype.card (SL K):ℝ) *
      ∑ s ∈ range (r+m*P.natDegree), heightTrace (fun j => move (res Q) (P^j)) s m := by
  rw [ordinaryRaw,totalRaw,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [height_move hu,rawSum]
  simp only [offset_id,sum_const,card_univ,nsmul_eq_mul]
  rw [mul_left_comm]
  rfl

theorem prime_of_raw (hp : Irreducible P) (hm : P.Monic) (hc : IsCoprime Q P)
    (ht : UpperRate (rootSize P) (ordinaryRaw Q P r)) : PrimeBound (res Q) P := by
  have hu := unit_mk hc
  have hs : 0 < (Fintype.card (SL K):ℝ) := by positivity
  have he := ht.scale (inv_pos.mpr hs)
  simp only [raw_height_eq hu,inv_mul_cancel_left₀ hs.ne'] at he
  apply (finiteTrace_iff hp hm hu).mp
  intro s
  have hh := separate_height (rootSize_pos P)
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (charge_pos (AdjoinRoot Q)))
    hp.natDegree_pos (height_guard (gram_move hp hm hu)) he s
  have hv := hh.scale (inv_pos.mpr (volume_pos K s))
  simpa only [height_move hu,inv_mul_cancel_left₀ (volume_pos K s).ne'] using hv

end DSWBlock.Cover

end

end zCoverRawPrime

section zOrbitStarts

/-! Uniform bound for the mass of a two-step return at any height. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence
variable [Fintype (AdjoinRoot Q)] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

lemma entries_plain (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (H : K[X]) (s n : ℕ) :
    volume K s * (entries θ ρ H s n).card ≤
      unmarked θ H s n * Fintype.card (AdjoinRoot Q × AdjoinRoot Q) := by
  rw [entries_card,Nat.cast_sum,unmarked,mul_assoc,sum_mul]
  apply mul_le_mul_of_nonneg_left _ (volume_pos ..).le
  refine sum_le_sum fun g _ => ?_
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun M _ => by exact_mod_cast card_le_univ _

lemma first_height (hp : Irreducible P) (hm : P.Monic) (hd : P.natDegree=1)
    (θ : K →+* K) (s : ℕ) :
    unmarked θ (P^(2*1)) s 1 ≤ ((Fintype.card K:ℝ)+1)*(Fintype.card K:ℝ)^2 := by
  have hq : (1:ℝ)≤Fintype.card K := by exact_mod_cast (Fintype.card_pos (α:=K))
  refine (unmarked_linear θ hp hm hd 1 s).trans ?_
  calc
    _ ≤ frameWeight K s * (Fintype.card K:ℝ)^(s+2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by omega)) (frameWeight_pos ..).le
    _ ≤ _ := by
      rw [pow_add,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (frameWeight_bound ..) (sq_nonneg _)

lemma first_mass (hp : Irreducible P) (hm : P.Monic) (hd : P.natDegree=1)
    (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q) :
    ∃ c : ℝ, 0<c ∧ ∀ k : ℕ, fullMass P (markings θ ρ) k 1 ≤ k*c := by
  refine ⟨((Fintype.card K:ℝ)+1)*(Fintype.card K:ℝ)^2 *
    Fintype.card (AdjoinRoot Q × AdjoinRoot Q),by positivity,fun k => ?_⟩
  rw [marked_full hd,count_pack,← nsmul_eq_mul,← card_range k,← sum_const,card_range]
  exact sum_le_sum fun s _ => (entries_plain ..).trans
    (mul_le_mul_of_nonneg_right (first_height hp hm hd θ s) (by positivity))

end DSWBlock.Cover

end

end zOrbitStarts

section zOrbitEnvelope

/-! An envelope compatible with the cyclic trace recurrence, absorbing every linear boundary cost. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K] {W : ℕ → Arr K[X] → ℝ}

def expected (q : ℝ) (n : ℕ) := q^n*mainSeries q n

lemma expected_succ (q : ℝ) (n : ℕ) :
    expected q (n+1)=2*(q^(n+1))^2+q*expected q n := by
  have he : mainSeries q (n+1)=2*q^(n+1) + mainSeries q n := by
    rw [mainSeries,sum_range_succ',Nat.sub_zero]
    simp only [mainSeries,Nat.add_sub_add_right,add_comm]
  rw [expected,he,expected,pow_succ]
  ring

def envelope (q c : ℝ) (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => max (a (n+1)) 0+c+q*envelope q c a n

variable {a : ℕ → ℝ} {c q : ℝ}

lemma envelope_nonneg (hq : 0 ≤ q) (hc : 0<c) (a : ℕ → ℝ) (n : ℕ) :
    0 ≤ envelope q c a n := by
  induction n with
  | zero => rw [envelope]
  | succ i ih =>
    rw [envelope]
    exact add_nonneg (add_nonneg (le_max_right _ _) hc.le) (mul_nonneg hq ih)

lemma envelope_rate {L : ℝ} (he : q=L^2) (hq : 1 ≤ q) (hl : 0<L)
    (hc : 0<c) (ha : UpperRate L a) : UpperRate L (envelope q c a) := by
  have ht : UpperRate L (fun m => max (a m) 0) := by
    intro B hb
    obtain ⟨C,hC,h⟩ := ha B hb
    have := hl.trans hb
    exact ⟨C,hC,fun m => max_le (h m) (by positivity)⟩
  have hh : UpperRate L (fun _ => c) := by
    intro B hb
    have hx : 1 ≤ B := by nlinarith
    exact ⟨c,hc,fun m => le_mul_of_one_le_right hc.le (one_le_pow₀ hx)⟩
  apply (ht.plus hh).feedback hl
  intro m
  rw [envelope,← he]

end DSWBlock.Cover

end

end zOrbitEnvelope

section zOrbitGrowth

/-! A bound on cyclic counts bounds all returns with exactly the geometric main term. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K] {W : ℕ → Arr K[X] → ℝ}

variable {a : ℕ → ℝ} {c : ℝ}

lemma growth_step (q : ℝ) (hc : 0<c) (a : ℕ → ℝ) (n k : ℕ) :
    (2*(q^(n+1))^2+a (n+1))+
      q*(expected q n + (↑(k+1+n:ℕ):ℝ)*envelope q c a n)+(k:ℝ)*c ≤
      expected q (n+1) + (↑(k+(n+1):ℕ):ℝ)*envelope q c a (n+1) := by
  rw [expected_succ,envelope]
  push_cast
  have h₁ := mul_nonneg (show 0 ≤ (k:ℝ)+n by positivity)
    (le_max_right (a (n+1)) (0:ℝ))
  have h₂ : 0 ≤ ((n:ℝ)+1)*c := by positivity
  linarith only [h₁,h₂,le_max_left (a (n+1)) (0:ℝ)]

lemma growth_start (q : ℝ) (hc : 0<c) (a : ℕ → ℝ) (k : ℕ) :
    (k:ℝ)*c ≤ expected q 1 + (↑(k+1:ℕ):ℝ)*envelope q c a 1 := by
  rw [show (1:ℕ)=0+1 from rfl,expected_succ,envelope,envelope]
  simp only [expected,mainSeries,range_zero,sum_empty,mul_zero,pow_one,
    Nat.zero_add,Nat.cast_add,Nat.cast_one]
  have := le_max_right (a 1) (0:ℝ)
  nlinarith

theorem growth (hp : Irreducible P) (hm : P.Monic) (hd : P.natDegree=1)
    (ht : P.map θ=P) (h : PathWeight θ P W) (hc : 0<c)
    (hz : ∀ k : ℕ, fullMass P W k 1 ≤ k*c)
    (ha : ∀ n k, 2≤n → loopMass θ P W k n ≤ 2*((Fintype.card K:ℝ)^n)^2+a n)
    (k n : ℕ) (hn : 0<n) :
    fullMass P W k n ≤ expected (Fintype.card K) n +
      (↑(k+n:ℕ):ℝ)*envelope (Fintype.card K) c a n := by
  induction n, hn using Nat.le_induction generalizing k with
  | base => exact (hz k).trans (growth_start _ hc a k)
  | succ i hi ih =>
    refine (full_from_loop hp hm hd ht h k i).trans ?_
    exact (add_le_add (add_le_add (ha _ _ (by omega))
      (mul_le_mul_of_nonneg_left (ih (k+1)) (by positivity))) (hz k)).trans
      (growth_step _ hc a i k)

end DSWBlock.Cover

end

end zOrbitGrowth

section zOrbitExcess

/-! Removing the unmarked contribution at a linear prime, including the error from the end heights. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence
variable [Fintype (AdjoinRoot Q)] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

lemma raw_excess (hp : Irreducible P) (hm : P.Monic) (hd : P.natDegree=1)
    (hq : Q.Monic) (hc : IsCoprime Q P) (n : ℕ) :
    ordinaryRaw Q P 0 n ≤
      fullMass P (markings (RingHom.id K) (RingHom.id (AdjoinRoot Q))) n n -
        expected (Fintype.card K) n +
        (Fintype.card K:ℝ)^n*(n*((Fintype.card K:ℝ)+1)) := by
  have he := pack_decompose (RingHom.id K) (RingHom.id (AdjoinRoot Q)) hq hc 0 n
  rw [hd,mul_one,zero_add] at he
  rw [marked_full hd,he,ordinaryRaw,expected]
  have hh := plain_lower hp hm 0 n
  dsimp only at hh
  rw [hd,pow_one,mul_sub] at hh
  linarith only [hh]

lemma prime_excess_rate (hd : P.natDegree=1) :
    UpperRate (rootSize P) (fun n => (Fintype.card K:ℝ)^n*(n*((Fintype.card K:ℝ)+1))) := by
  apply slow_rate (rootSize_pos P) (C:=(Fintype.card K:ℝ)+1) (by positivity)
  intro m
  rw [pow_mul,rootSize_sq,hd,pow_one,← mul_assoc,mul_comm ((Fintype.card K:ℝ)^m)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  push_cast
  linarith

end DSWBlock.Cover

end

end zOrbitExcess

section zOrbitCriterion

/-! The cyclic trace criterion for the rational Hecke bound. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence
variable [Fintype (AdjoinRoot Q)] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

theorem prime_of_cycles (hp : Irreducible P) (hm : P.Monic) (hd : P.natDegree=1)
    (hq : Q.Monic) (hc : IsCoprime Q P) {a : ℕ → ℝ} (ha : UpperRate (rootSize P) a)
    (hg : ∀ n k, 2≤n →
      count (cycles (RingHom.id K) (RingHom.id (AdjoinRoot Q)) P n k) ≤
      2*((Fintype.card K:ℝ)^n)^2+a n) :
    PrimeBound (res Q) P := by
  have hq' : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast (Fintype.card_pos (α:=K))
  have hs : (Fintype.card K:ℝ)=(rootSize P)^2 := by rw [rootSize_sq,hd,pow_one]
  have ht := marked_weight hm (show P.map (RingHom.id K)=P by simp) hq hc (id_honors Q)
  obtain ⟨c,hc',hz⟩ := first_mass hp hm hd (RingHom.id K) (RingHom.id (AdjoinRoot Q))
  have hl := rootSize_pos P
  have hy := envelope_rate hs hq' hl hc' ha
  have he := rate_heights hl hy (envelope_nonneg (by positivity) hc' a) 0 2
  have hg' := growth hp hm hd (show P.map (RingHom.id K)=P by simp) ht hc' hz
    (a:=a) (fun n k h => by rw [marked_loops hd];exact hg n k h)
  apply prime_of_raw (r:=0) hp hm hc
  apply (he.plus (prime_excess_rate hd)).tail hl 1
  intro n hn
  refine (raw_excess hp hm hd hq hc n).trans (add_le_add_left ?_ _)
  rw [zero_add,mul_two]
  exact sub_le_iff_le_add'.mpr (hg' n n hn)

end DSWBlock.Cover

end

end zOrbitCriterion

section zOrbitPair

/-! Cyclic reduction on a product of two edges is symmetric under twisted rotation. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}

lemma cyclic_product (hp : Irreducible P) (ht : P.map θ=P) (hb : B.det=P)
    (ha : A.det=P) :
    cyclic θ P (A*B) = primitive P (A*B)*primitive P (B.map (frob θ)*A) := by
  by_cases he : Div P (A*B)
  · simp [cyclic,primitive,he,Tail.of_div θ he]
  rw [cyclic,primitive,primitive,rotated_tail hp ht hb (dvd_of_eq ha.symm) he,
    ite_eq_right he,one_mul]

lemma cyclic_flip (hp : Irreducible P) (ht : P.map θ=P) (hb : B.det=P)
    (ha : A.det=P) :
    cyclic θ P (A*B) = cyclic θ P (B.map (frob θ)*A) := by
  have hu : (B.map (frob θ)).det=P := by rw [det_map,hb]; exact ht
  rw [cyclic_product hp ht hb ha,cyclic_product hp ht ha hu,← Arr.map_mul,mul_comm]
  simp only [primitive,div_frob ht]

lemma triangular_tail (hp : Irreducible P) (ht : P.map θ=P)
    (hd : P.natDegree=1) (he : M.det=P*P)
    (hs : Bound s s 1 M) (hx : M.c=0) :
    Tail (frob θ) P M := by
  rw [Arr.det,hx,mul_zero,sub_zero] at he
  have hn := mul_ne_zero hp.ne_zero hp.ne_zero
  rw [← he] at hn
  have ha := hs.a.resolve_left (left_ne_zero_of_mul hn)
  have hb := hs.d.resolve_left (right_ne_zero_of_mul hn)
  have hy := congrArg natDegree he
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    natDegree_mul hp.ne_zero hp.ne_zero] at hy
  have ha' := pos_factor hp (show 0<M.a.natDegree by omega)
    (n:=2) (by rw [pow_two,← he];exact dvd_mul_right ..)
  have hb' := pos_factor hp (show 0<M.d.natDegree by omega)
    (n:=2) (by rw [pow_two,← he];exact dvd_mul_left ..)
  have hg : P ∣ M.a.map θ := ht ▸ map_dvd θ ha'
  rw [Tail,div_iff_blank]
  simp only [Arr.Blank,Arr.map,mul_a,mul_b,mul_c,mul_d,AdjoinRoot.mk_eq_zero,hx,
    dswRoot_map_zero,zero_mul,mul_zero,add_zero,zero_add,true_and]
  exact ⟨dvd_mul_of_dvd_right ha' _,dvd_add (dvd_mul_of_dvd_left hg _) (dvd_mul_of_dvd_right hb' _),
    dvd_mul_of_dvd_right hb' _⟩

end DSWBlock.Cover

end

end zOrbitPair

section zOrbitTwo

/-! The parity symmetry of a length-two cyclic return follows by rotating the first edge. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K]
open Congruence
variable [Fintype (AdjoinRoot Q)] {ρ : AdjoinRoot Q →+* AdjoinRoot Q}

def twoEdges (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q) (P : K[X]) (s t : ℕ) : ℝ :=
  volume K s * (volume K t * ∑ B ∈ links s t P, ∑ A ∈ links t s P,
    cyclic θ P (A*B)*markings θ ρ s (A*B))

lemma loop_two (hp : Irreducible P) (θ : K →+* K) (ρ : AdjoinRoot Q →+* AdjoinRoot Q)
    (s : ℕ) :
    loopAt θ P (markings θ ρ) (P*P) s =
    ∑ t ∈ range (s+P.natDegree+1), twoEdges θ ρ P s t := by
  have h := path_sum hp P s s (fun M => cyclic θ P M * markings θ ρ s M)
  have he : (∑ M ∈ links s s (P*P), if (M.map (AdjoinRoot.mk P)).Blank
      then cyclic θ P M * markings θ ρ s M else 0)=0 := by
    refine sum_eq_zero fun M _ => ?_
    rw [← div_iff_blank]
    split
    next hv => simp [cyclic,Tail.of_div θ hv]
    rfl
  rw [he,nsmul_zero,add_zero] at h
  rw [loopAt,← h,mul_sum]
  exact sum_congr rfl fun _ _ => rfl

lemma twoEdges_swap (hp : Irreducible P) (hm : P.Monic) (ht : P.map θ=P)
    (hq : Q.Monic) (hc : IsCoprime Q P) (hr : Honors (res Q) (frob θ) ρ) (s t : ℕ) :
    twoEdges θ ρ P s t=twoEdges θ ρ P t s := by
  have := quotient_artinian hq
  rw [twoEdges,twoEdges,mul_left_comm,sum_comm]
  refine congrArg (fun z => volume K t*(volume K s*z)) ?_
  refine sum_congr rfl fun A ha => ?_
  refine Eq.trans ?_ (sum_links_frob (s:=s) (t:=t) ht (fun D => cyclic θ P (D*A)*markings θ ρ t (D*A)))
  refine sum_congr rfl fun B hb => ?_
  exact congrArg₂ (· * ·) (cyclic_flip hp ht (link_det hb) (link_det ha)) (markings_rotate hm ht hc hr ha hb)

end DSWBlock.Cover

end

end zOrbitTwo
