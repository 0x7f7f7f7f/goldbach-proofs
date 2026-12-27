import Conjectures.Erdos.P787.Interface
import Conjectures.Erdos.P787.Samples
import Conjectures.Erdos.P787.Ball
import Conjectures.Erdos.P787.Counting

section
noncomputable section

namespace AV787
open Finset Erdos787Beker
open scoped BigOperators Pointwise NNReal ZMod

variable {m : ℕ} [NeZero m]

theorem uavg (S : Finset (ZMod m)) (f : ZMod m → ℝ) :
    (∑ x, uniformMass S x * f x) = av S f := by
  simp [uniformMass, av, ite_mul, sum_ite_mem, ← mul_sum, div_eq_inv_mul]

omit [NeZero m] in
theorem pair_formula (X Y S : Finset (ZMod m)) (w : ZMod m) :
    pairMass X Y S w =
      av X (fun x => av Y (fun y => if x+y-w ∈ S then 1 else 0)) := by
  unfold pairMass av
  rw [← sum_boole (R := ℝ), sum_product]
  rw [← sum_div, div_mul_eq_div_div, div_right_comm]

omit [NeZero m] in
theorem pair_comm (X Y S : Finset (ZMod m)) (w : ZMod m) :
    pairMass X Y S w = pairMass Y X S w := by
  rw [pair_formula, pair_formula]
  simp only [av, ← sum_div]
  rw [sum_comm, div_right_comm]
  simp only [add_comm]

theorem pair_conv (X Y S : Finset (ZMod m)) :
    massConv (massConv (uniformMass Y)
      (fun x => if x ∈ -S then 1 else 0)) (uniformMass X) = pairMass X Y S := by
  funext w
  rw [pair_formula, ← uavg]
  unfold massConv
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm _ (uniformMass X x), ← uavg]
  congr 1
  refine Fintype.sum_equiv (Equiv.subLeft (w-x)) _ _ fun z => ?_
  simp only [Equiv.subLeft_apply, mem_neg, neg_eq_iff_eq_neg, exists_eq_right]
  rw [show x+(w-x-z)-w = -z by abel]

theorem pair_kernel (X Y S : Finset (ZMod m)) (t : ZMod m) :
    smoothedPairing (uniformMass Y) (uniformMass X) (uniformMass S) t =
    pairMass X Y S t / S.card := by
  rw [pair_comm, pair_formula, ← uavg, Finset.sum_div]
  unfold smoothedPairing
  refine sum_congr rfl fun y _ => ?_
  rw [← uavg, mul_div_assoc, Finset.sum_div]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [add_comm x y, mul_div_assoc]
  simp [uniformMass, ite_div]

theorem kernel_step (u w g f : ZMod m → ℝ) :
    smoothedPairing (massConv u w) g f = massConv u (smoothedPairing w g f) := by
  funext t
  rw [massConv_comm u (smoothedPairing w g f) t]
  have eq : massConv u w = massConv w u := funext (massConv_comm _ _)
  rw [eq]
  simp only [massConv, smoothedPairing, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun z => ?_
  simp only [Equiv.subRight_apply, show ∀ x : ZMod m, x+(z-a)-(t-a) = x+z-t from
    fun x => by abel]
  ring

theorem kernel_iter (u : ZMod m → ℝ) (X Y S : Finset (ZMod m)) (p : ℕ) (t : ZMod m) :
    smoothedPairing (smoothMass u (uniformMass Y) p) (uniformMass X) (uniformMass S) t =
      smoothMass u (pairMass X Y S) p t / S.card := by
  induction p generalizing t with
  | zero => exact pair_kernel X Y S t
  | succ p ih =>
    rw [smoothMass, smoothMass, kernel_step]
    simp only [massConv, ih, ← mul_div_assoc, ← sum_div]

theorem scaled_sqrt {x s a : ℝ} (hx : 0 < x) (hs : 0 < s)
    (h : a * Real.sqrt (s/x) ≤ 1/8) :
    (a / Real.sqrt (s*x)) * s ≤ 1/8 := by
  rw [Real.sqrt_div hs.le] at h
  rw [Real.sqrt_mul hs.le]
  refine le_trans (le_of_eq ?_) h
  have hn := Real.sqrt_pos.2 hx
  have hm := Real.sqrt_pos.2 hs
  field_simp
  nlinarith [congrArg ((· * a) : ℝ → ℝ) (Real.sq_sqrt hs.le)]

theorem vary_pair_mass (X Y S N : Finset (ZMod m)) (hX : X.Nonempty) (hY : Y.Nonempty)
    (hS : S.Nonempty) (p : ℕ) (t : ZMod m) (ν : ℝ) (hv : 0 ≤ ν)
    (hb : (ν + 2 * (1/2 : ℝ)^p) * Real.sqrt ((S.card : ℝ)/X.card) ≤ 1/8)
    (hphase : ∀ k : ZMod m, 1 / 2 ≤ ‖ZMod.dft (fun x => (uniformMass N x : ℂ)) k‖ →
      ‖ZMod.stdAddChar (k * t) - 1‖ ≤ ν)
    (hsm : ∀ x, |smoothMass (uniformMass N) (pairMass X Y S) p x - pairMass X Y S x| ≤ 1/16)
    (h0 : 3/4 ≤ pairMass X Y S 0) : 1/2 ≤ pairMass X Y S t := by
  have hpos : (0:ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have hi := smoothed_pairing_variation S X N (uniformMass Y)
    (uniformMass_nonneg Y) (sum_uniformMass hY) p t hv hphase
  dsimp only at hi
  rw [kernel_iter, kernel_iter, ← sub_div, abs_div, abs_of_pos hpos] at hi
  have hw := (div_le_iff₀ hpos).mp hi
  have hle := scaled_sqrt (Nat.cast_pos.mpr hX.card_pos) hpos hb
  linarith [(abs_le.mp (hw.trans hle)).1, (abs_le.mp (hsm 0)).1, (abs_le.mp (hsm t)).2]

end AV787
end
end

section
noncomputable section

namespace AV787
open Finset Erdos787Beker
open scoped Pointwise NNReal ZMod

variable {m : ℕ} [NeZero m]

set_option maxRecDepth 4096 in
def ScaleOK (r : ℕ) : Prop :=
  let K := (2 : ℝ)^r
  ∀ (b c : ℝ), 0 < b → 0 < c → b ≤ 2 * K^(220*r) * c →
    ((Dim b c r : ℕ) : ℝ) ≤ (r : ℝ)^9 ∧
    (1 / K^(300*r) + 2 * (1 / 2 : ℝ)^(1000*r^2)) * Real.sqrt (b/c) ≤ 1/8

set_option maxRecDepth 4096 in
theorem spectral_period {r : ℕ} (hr : 1 ≤ r)
    (hest : RadiusEstimate r) (scale : ScaleOK r)
    {X Y S B : Finset (ZMod m)} (hX : X.Nonempty) (hY : Y.Nonempty) (hS : S.Nonempty)
    {l : ℝ} (hB : Ball B l) (hl : l ≤ (r:ℝ)^20)
    (hbase : (S.card:ℝ) ≤ 2*((2:ℝ)^r)^(220*r) * X.card)
    (hsmall : ((Y+B).card:ℝ) ≤ ((2:ℝ)^r)^(250*r) * Y.card)
    (h0 : 3/4 ≤ pairMass X Y S 0) :
    ∃ W : Finset (ZMod m), Ball W (l + (r:ℝ)^9) ∧ W ⊆ B ∧
      ∀ t ∈ W, 1/2 ≤ pairMass X Y S t := by
  classical
  obtain ⟨B₀,ρ,rfl,hB₀⟩ := hB
  let K := (2:ℝ)^r
  let ν := (1 / K^(300*r)).toNNReal
  have hν : (ν:ℝ) = 1 / K^(300*r) := Real.coe_toNNReal _ (by unfold K; positivity)
  have hν₁ : ν ≤ 1 := by
    change (ν:ℝ) ≤ 1
    rw [hν]
    exact (div_le_one (by unfold K; positivity)).2 (one_le_pow₀ (one_le_pow₀ (by norm_num)))
  have hb := scale S.card X.card (Nat.cast_pos.mpr hS.card_pos) (Nat.cast_pos.mpr hX.card_pos) hbase
  have hcard : (-S).card = S.card := card_neg S
  have hsn : (-S).Nonempty := card_pos.mp (by rw [hcard]; exact hS.card_pos)
  have hp : 0 < r := by omega
  obtain ⟨N,J,R,ρ',_,_,hfreq,hJ,hw,hρ',hphase,hsm⟩ :=
    asymmetric_structured_sampling B₀ hB₀.1 Y (-S) X hY hsn hX
      (by norm_num : (0:ℝ)<1/16) (by positivity) hsmall (1000*r^2)
      (by positivity) ρ ν hB₀.2.2.2.1 hν₁ (by intro γ _; exact (hB₀.2.2.2.2.2 γ).symm.le)
  have hd : ((sampleDimensionBound (-S) X (1/16) (K^(250*r)) (1000*r^2) : ℕ):ℝ) ≤ (r:ℝ)^9 := by
    change (Dim (-S).card X.card r : ℝ) ≤ _
    rw [hcard]
    exact hb.1
  obtain ⟨W,hW,hWB,hWR⟩ := narrow hest hr B₀ R J ρ ν ρ' _ hB₀ hl hν hfreq hJ hd hw hρ'
  refine ⟨W,hW,hWB,?_⟩
  intro t ht
  dsimp only at hsm
  rw [pair_conv] at hsm
  apply vary_pair_mass X Y S N hX hY hS (1000*r^2) t (ν:ℝ) ν.coe_nonneg _ (hphase t (hWR ht)) hsm h0
  rw [hν]
  exact hb.2

end AV787
end
end

section
noncomputable section

namespace AV787
open Finset Filter
open scoped Pointwise

theorem level_bounds {r l l' : ℝ} (hr : 4 ≤ r) (hl : l ≤ 2*r^19)
    (hl' : l' ≤ l + 2*r^4) :
    l' ≤ r^20 ∧ l' + r^9 ≤ l + r^10 := by
  have h1 : 1 ≤ r := by linarith
  have h4 : r^4 ≤ r^9 := pow_le_pow_right₀ h1 (by decide)
  have h9 : r^9 ≤ r^19 := pow_le_pow_right₀ h1 (by decide)
  constructor
  · rw [show (20:ℕ) = 19+1 by rfl, pow_succ]
    linarith [mul_le_mul_of_nonneg_left hr (show 0≤r^19 from (one_le_pow₀ h1).trans' (by norm_num))]
  · rw [show r^10 = r^9 * r from pow_succ r 9]
    have hpos : 0 ≤ r^9 := (one_le_pow₀ h1).trans' (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hr hpos]

theorem sums_size {r : ℕ} {K : ℝ} (hk : 2 ≤ K) (hr : 1 ≤ r) {m : ℕ}
    {Y B C : Finset (ZMod m)} (hCB : ((C+B).card:ℝ) ≤ 2*C.card)
    (hYC : Y ⊆ C) (hY : (C.card:ℝ) ≤ K^(220*r) * Y.card) :
    ((Y+B).card:ℝ) ≤ K^(250*r) * Y.card := by
  have hp : 2*K^(220*r) ≤ K^(250*r) := by
    have k1 : 1 ≤ K := by linarith
    calc
      _ ≤ K * K^(220*r) := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = K^(220*r+1) := (pow_succ' _ _).symm
      _ ≤ K^(250*r) := pow_le_pow_right₀ k1 (by omega)
  have sub : Y+B ⊆ C+B := add_subset_add hYC Subset.rfl
  calc
    _ ≤ ((C+B).card:ℝ) := Nat.cast_le.mpr (card_le_card sub)
    _ ≤ 2*C.card := hCB
    _ ≤ 2*(K^(220*r) * Y.card) := by gcongr
    _ ≤ K^(250*r) * Y.card := by rw [← mul_assoc]; gcongr

set_option maxRecDepth 4096 in
theorem build_frames (hb : CanMakeBalls) (hscale : HasScales) :
    ∀ᶠ r : ℕ in atTop, ∀ (m : ℕ) [NeZero m], Odd m →
      (r:ℝ)^100 ≤ Real.log (m:ℝ) →
      Nonempty (Frame m r ((2:ℝ)^r) (1 / ((2:ℝ)^r)^(r^2))) := by
  unfold CanMakeBalls at hb
  unfold HasScales at hscale
  have si := sifter
  unfold CanSift at si
  filter_upwards [hb, hscale, si, eventually_ge_atTop (10^6)] with r hbr hs hsi hr
  intro m hm odd big
  have b := hbr m odd big
  let K := (2:ℝ)^r
  let ε := 1 / K^(r^2)
  have hr1 : 1 ≤ r := by omega
  have hr4 : (4:ℝ) ≤ r := by exact_mod_cast (show 4 ≤ r by omega)
  have hk : 2 ≤ K := le_self_pow₀ (by norm_num) (by omega)
  have rad : RadiusEstimate r := by
    intro l b' d ρ
    exact radius_bound hr
  refine ⟨{ ball := Ball
            initial := b.initial
            level := b.level
            nonempty := b.nonempty
            symmetric := b.symmetric
            large := b.large
            double := b.double
            shrink := ?_
            concentrate := ?_ }⟩
  · intro D l hD hl
    obtain ⟨C,c,hC,hc,hshift,_⟩ := b.shrink hD hl
    exact ⟨C,c,hC,hc,hshift⟩
  intro D l U T hD hl hU hT hut hot
  have top := level_bounds hr4 hl (show l ≤ l + 2*(r:ℝ)^4 from le_add_of_nonneg_right (by positivity))
  obtain ⟨C,c,hC,hc,hDC,hcov⟩ := b.shrink hD top.1
  obtain ⟨B,t,hB,ht,hCB,hcov'⟩ := b.shrink hC
    (level_bounds hr4 hl (show c ≤ l + 2*(r:ℝ)^4 by linarith [sq_nonneg ((r:ℝ)^2)])).1
  have hbnd := level_bounds hr4 hl (show t ≤ l + 2*(r:ℝ)^4 by linarith)
  obtain ⟨X,hx,Y,hy,hX,hY,hDX,hCY,h0⟩ :=
    hsi m D C U T (b.nonempty hD) (b.nonempty hC) hDC hU hT hut hot
  let S := goodSums K D C U T
  have h0' : 3/4 ≤ pairMass X Y S 0 := h0
  have hS : S.Nonempty := by
    by_contra! he
    norm_num [he,pairMass] at h0'
  have hbase : (S.card:ℝ) ≤ 2*K^(220*r) * X.card := by
    have sub : S ⊆ D+C := filter_subset _ _
    refine le_trans (Nat.cast_le.mpr (card_le_card sub)) (hcov.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hDX (by norm_num)
  have hsum := sums_size hk hr1 hcov' hy hCY
  obtain ⟨W,hW,hWB,hpair⟩ := spectral_period hr1 rad hs hX hY hS hB hbnd.1 hbase hsum h0'
  obtain ⟨z,hz,havg⟩ := fix_sum hk (b.symmetric hD) hDC.1 hx hy hX hY (b.nonempty hW) hT hpair
  have hWC := hWB.trans hCB.1
  exact ⟨W,_,z,hW,hbnd.2,⟨hWC.trans hDC.1,fun v hv => hDC.2 v (hWC hv)⟩,hz,havg⟩

end AV787
end
end
