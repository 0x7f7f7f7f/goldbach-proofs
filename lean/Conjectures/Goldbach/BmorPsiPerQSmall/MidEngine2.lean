import Conjectures.Goldbach.BmorPsiPerQSmall.MidEngine1

noncomputable section
namespace Conjectures.Goldbach.BmorPsiPerQSmall

open Finset Bmor10797aCore.Edges Bmor10797aCore.Density Bmor10797aCore.SparsePeriod
open Bmor10797aCore.SparseScan Bmor10797aCore.EndpointRank Bmor10797aCore.LogShort
open Bmor10797aCore.AtomTuples Bmor10797aCore.BinTransfer Bmor10797aCore.ShortMass
open Bmor10797aCore.Stage3Bridge Bmor10797aCore.WheelSheets Bmor10797aCore.Stage1Bridge
open Bmor10797aCore.RegState Bmor10797aCore.IntegerNode Bmor10797aCore.Grid
open Bmor10797aCore.Boxes Bmor10797aConv Bmor10797aCore.FastMu Bmor10797aCore.Center
open Bmor10797aCore.SharpLong Bmor10797aCore.WheelCert Bmor10797aCore Bmor10797aEngine

theorem interpolate_1042 {q a x0 x1 j M n resv : ℕ} (hq : 0 < q) (hM : 0 < M)
    (hx0_2 : 2 ≤ x0) (_h01 : x0 ≤ x1) (hn0 : x0 ≤ n) (hn1 : n ≤ x1)
    (hlog : Real.log (x1 : ℝ) < ((j : ℝ) + 2) / M)
    (hlo : -((M : ℝ) * x0 / (1042 * ((j : ℝ) + 2))) + (resv : ℝ) ≤ (psi q a x0 - x0 / q.totient) - ((x1 : ℝ) - x0) / q.totient)
    (hhi : (psi q a x1 - x1 / q.totient) + ((x1 : ℝ) - x0) / q.totient + (resv : ℝ) ≤ (M : ℝ) * x0 / (1042 * ((j : ℝ) + 2))) :
    |psi q a n - (n : ℝ) / q.totient| + (resv : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hx0_pos : (0 : ℝ) < x0 := by exact_mod_cast (by omega : 0 < x0)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hphi_pos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_le : Real.log (n : ℝ) ≤ Real.log (x1 : ℝ) := Real.log_le_log hn_pos (by exact_mod_cast hn1)
  have hMlog : (M : ℝ) * Real.log (n : ℝ) ≤ (j : ℝ) + 2 := by
    have := (lt_div_iff₀ hM_pos).mp hlog
    nlinarith
  have hx0_r : (x0 : ℝ) ≤ n := by exact_mod_cast hn0
  have hn_r : (n : ℝ) ≤ x1 := by exact_mod_cast hn1
  have hbound : (M : ℝ) * x0 / (1042 * ((j : ℝ) + 2)) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (M : ℝ) * x0 * (1042 * Real.log (n : ℝ))
        = (x0 : ℝ) * 1042 * ((M : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ (n : ℝ) * 1042 * ((j : ℝ) + 2) := by gcongr
      _ = (n : ℝ) * (1042 * ((j : ℝ) + 2)) := by ring
  have hpsi_lo : psi q a x0 ≤ psi q a n := psi_mono hn0
  have hpsi_hi : psi q a n ≤ psi q a x1 := psi_mono hn1
  have hdiv_lo : (n : ℝ) / q.totient ≤ (x1 : ℝ) / q.totient := div_le_div_of_nonneg_right hn_r hphi_pos.le
  have hdiv_hi : (x0 : ℝ) / q.totient ≤ (n : ℝ) / q.totient := div_le_div_of_nonneg_right hx0_r hphi_pos.le
  have habs : |psi q a n - (n : ℝ) / q.totient| ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) - (resv : ℝ) := by
    apply abs_le.mpr
    constructor
    · have h1 : (psi q a x0 - x0 / q.totient) - ((x1 : ℝ) - x0) / q.totient = psi q a x0 - (x1 : ℝ) / q.totient := by
        field_simp [hphi_pos.ne']; ring
      linarith
    · have h1 : (psi q a x1 - x1 / q.totient) + ((x1 : ℝ) - x0) / q.totient = psi q a x1 - (x0 : ℝ) / q.totient := by
        field_simp [hphi_pos.ne']; ring
      linarith
  linarith

theorem between_mid_1042_grid {loBound q a M N resv hiBound : ℕ} {edge g : ℕ → ℕ}
    (hq0 : 0 < q) (hM : 0 < M) (hnPos : 0 < N)
    (hg_mono : ∀ t < N, g t < g (t + 1))
    (hlow : edge (g 0) ≤ loBound) (hhigh : hiBound ≤ edge (g N))
    (hx2 : ∀ t ≤ N, 2 ≤ edge (g t)) (hmono : ∀ t < N, edge (g t) ≤ edge (g (t + 1)))
    (hlog : ∀ t < N, Real.log (edge (g (t + 1)) : ℝ) < ((g (t + 1) : ℝ) + 1) / M)
    (hnodes : ∀ t < N,
      (-((M : ℝ) * edge (g t) / (1042 * ((g (t + 1) : ℝ) + 1))) + (resv : ℝ) ≤
        (psi q a (edge (g t)) - edge (g t) / q.totient) - ((edge (g (t + 1)) : ℝ) - edge (g t)) / q.totient) ∧
      ((psi q a (edge (g (t + 1))) - edge (g (t + 1)) / q.totient) + ((edge (g (t + 1)) : ℝ) - edge (g t)) / q.totient + (resv : ℝ) ≤
        (M : ℝ) * edge (g t) / (1042 * ((g (t + 1) : ℝ) + 1)))) :
    ∀ n : ℕ, loBound < n → n < hiBound →
      |psi q a n - (n : ℝ) / q.totient| + (resv : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  intro n h1 h2
  have hge : edge (g 0) ≤ n := le_trans hlow (by omega)
  have hle : n ≤ edge (g N) := le_trans h2.le hhigh
  let T := (Finset.range N).filter (fun t => edge (g t) ≤ n)
  have hTne : T.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hnPos, hge⟩⟩
  let t := T.max' hTne
  have htT : t ∈ T := Finset.max'_mem T hTne
  have ht_lt : t < N := Finset.mem_range.mp (Finset.mem_filter.mp htT).1
  have hn0 : edge (g t) ≤ n := (Finset.mem_filter.mp htT).2
  have hn1 : n ≤ edge (g (t + 1)) := by
    by_cases hlast : t + 1 = N
    · rw [hlast]; exact hle
    · by_contra hgt
      have hle_max := Finset.le_max' T (t + 1) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
      omega
  have hge1 : 1 ≤ g (t + 1) := by have := Nat.lt_of_le_of_lt (Nat.zero_le (g t)) (hg_mono t ht_lt); omega
  have hj_cast : (((g (t + 1) - 1 : ℕ) : ℝ) + 2) = (g (t + 1) : ℝ) + 1 := by
    exact_mod_cast show (g (t + 1) - 1) + 2 = g (t + 1) + 1 by omega
  have hhi' : (psi q a (edge (g (t + 1))) - edge (g (t + 1)) / q.totient) +
      ((edge (g (t + 1)) : ℝ) - edge (g t)) / q.totient + (resv : ℝ) ≤
      (M : ℝ) * edge (g t) / (1042 * (((g (t + 1) - 1 : ℕ) : ℝ) + 2)) := by rw [hj_cast]; exact (hnodes t ht_lt).2
  have hlo' : -((M : ℝ) * edge (g t) / (1042 * (((g (t + 1) - 1 : ℕ) : ℝ) + 2))) + (resv : ℝ) ≤
      (psi q a (edge (g t)) - edge (g t) / q.totient) - ((edge (g (t + 1)) : ℝ) - edge (g t)) / q.totient := by
    rw [hj_cast]; exact (hnodes t ht_lt).1
  have hlog' : Real.log (edge (g (t + 1)) : ℝ) < (((g (t + 1) - 1 : ℕ) : ℝ) + 2) / M := by rw [hj_cast]; exact hlog t ht_lt
  exact interpolate_1042 hq0 hM (hx2 t ht_lt.le) (hmono t ht_lt) hn0 hn1 hlog' hlo' hhi'

private theorem lower_bound_weaken_1042 {M q j S S' x xNext xNext' resv : ℕ} {ψ : ℝ}
    (hM : 0 < M) (hq : 0 < q) (hS : S' ≤ S) (hxn : xNext' ≤ xNext)
    (hlo : -((M : ℝ) * x / (1042 * ((j : ℝ) + S + 1))) + (resv : ℝ) ≤
      (ψ - x / q.totient) - ((xNext : ℝ) - x) / q.totient) :
    -((M : ℝ) * x / (1042 * ((j : ℝ) + S' + 1))) + (resv : ℝ) ≤
      (ψ - x / q.totient) - ((xNext' : ℝ) - x) / q.totient := by
  have h1 : (M : ℝ) * x / (1042 * ((j : ℝ) + S + 1)) ≤ (M : ℝ) * x / (1042 * ((j : ℝ) + S' + 1)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
  have h2 : ((xNext' : ℝ) - x) / q.totient ≤ ((xNext : ℝ) - x) / q.totient :=
    div_le_div_of_nonneg_right (by linarith [show (xNext' : ℝ) ≤ xNext by exact_mod_cast hxn]) (by positivity)
  linarith

private theorem shl81_hiDiff_sub_1042 (mBlk : ℕ) (g : ℕ → ℕ) (hg : ∀ m < mBlk, g m ≤ 2 ^ 73) :
    Nat.sub (Nat.mul (fastOnes 81 mBlk) (Nat.shiftLeft 1 73)) (Nat.shiftLeft (word (2 ^ 81) mBlk g) 0) =
      word (2 ^ 81) mBlk (fun m => 2 ^ 73 - g m) := by
  change fastOnes 81 mBlk * 2 ^ 73 - word (2 ^ 81) mBlk g = word (2 ^ 81) mBlk (fun m => 2 ^ 73 - g m)
  rw [word_const_mul 81 mBlk (2 ^ 73)]
  exact Bmor10797aEngine.word_sub (2 ^ 81) mBlk g (fun _ => 2 ^ 73) hg

private theorem fastEdge_mono_tile_1042 {M0v b0 nMax j1 j2 : ℕ} {unit : ℕ × ℕ} {loWord hiWord : ℕ}
    (hM : 0 < M0v) (hu : Covers M0v 1 unit) (hm : checkMicro unit loWord hiWord = true)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (h1a : b0 ≤ j1 / 256) (h1b : j1 / 256 < b0 + nMax)
    (h2a : b0 ≤ j2 / 256) (h2b : j2 / 256 < b0 + nMax) (hle : j1 ≤ j2) :
    fastEdge unit (atIndex (atIndex unit 256)) j1 ≤ fastEdge unit (atIndex (atIndex unit 256)) j2 := by
  have hpos2 : 0 < fastEdge unit (atIndex (atIndex unit 256)) j2 := by
    have hge := fastEdge_ge_exp hM hu hm (seedPow_covers hu) (hp _ h2a h2b)
    have h0 : (0 : ℝ) < Real.exp ((j2 : ℝ) / M0v) := Real.exp_pos _
    exact_mod_cast h0.trans_le hge
  have hj2_le : j2 ≤ logBin M0v (fastEdge unit (atIndex (atIndex unit 256)) j2) :=
    (fastEdge_le_index hM hu hm (seedPow_covers hu) (hp _ h2a h2b) hpos2).mp le_rfl
  exact (fastEdge_le_index hM hu hm (seedPow_covers hu) (hp _ h1a h1b) hpos2).mpr (hle.trans hj2_le)

private theorem node_bounds_from_short_1042 {loBound M0v bb wd D q resv W winBase mBlk jMin jMax hiBound b0 nMax : ℕ}
    {unit : ℕ × ℕ} {loWord hiWord : ℕ} {E E0 : ℝ} {loFn2 hiDiffFn2 : ℕ → ℕ} {a : ℕ}
    (hM : 0 < M0v) (hM_lt : M0v < 100000) (hu : Covers M0v 1 unit) (hm : checkMicro unit loWord hiWord = true)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hwb_lt : winBase < 2 ^ 22) (hwinLen_ub : 3 * mBlk < 2 ^ 19)
    (hwd : 0 < wd) (hW : wheel ∣ W) (hWeq : ∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel))
    (hw1 : 1 < W) (hq : 1 < q) (hdiv : q ∣ W ^ 6)
    (hden : ErrorBound q W ((phiWheel : ℝ) / wd) E) (ep : AtEndpoint q W ((phiWheel : ℝ) / wd) B0 E0)
    (hE : 0 ≤ E) (he : 0 ≤ E0) (hD : 4 * E + 3 * E0 ≤ 3 * D)
    (hjMin : jMin = winBase + 8)
    (hj_tile : ∀ j, jMin ≤ j → j ≤ jMax → b0 ≤ j / 256 ∧ j / 256 < b0 + nMax)
    (hB0_log : Contains ⟨bb, (bb : ℤ) + 1⟩ ((M0v : ℝ) * Real.log (B0 : ℝ)))
    (ha : a < q) (hc : a.Coprime q)
    (hs3 : ∀ m < mBlk,
      let u := 3 * m + 2
      let j := winBase + u
      let L := fun k => lowTerm q wheel B0 (logBin M0v) k a j
      let U := fun k => highTerm q wheel B0 (logBin M0v) k a j
      ((loFn2 m : ℤ) - (B_ref + B_winLo winBase u) ≤
        420 * (L 1 : ℤ) - 210 * U 2 + 140 * L 3 - 105 * U 4 + 84 * L 5 - 70 * U 6 + 60 * L 7) ∧
      (420 * (U 1 : ℤ) - 210 * L 2 + 140 * U 3 - 105 * L 4 + 84 * U 5 - 70 * L 6 + 60 * U 7 ≤
        ((2 ^ 73 - hiDiffFn2 m : ℕ) : ℤ) - (B_ref + B_winHi winBase u)))
    (nd : ℕ × ℕ × ℕ) (hm_lt : nd.2.1 < mBlk) (hjt_lo : jMin ≤ nd.1) (hjt_hi : nd.1 ≤ jMax)
    (hzn : ZoneNodeOk1042 loBound M0v bb wd D q resv W winBase jMin jMax hiBound
      (fun j => fastEdge unit (atIndex (atIndex unit 256)) j) loFn2 hiDiffFn2 nd.1 nd.2.1 nd.2.2) :
    let edge := fun j => fastEdge unit (atIndex (atIndex unit 256)) j
    let x := edge nd.1
    let xNext := edge (nd.1 + 3 * nd.2.2)
    (-((M0v : ℝ) * x / (1042 * ((nd.1 : ℝ) + (3 * nd.2.2 : ℕ) + 1))) + (resv : ℝ) ≤
      (psi q a x - x / q.totient) - ((xNext : ℝ) - x) / q.totient) ∧
    ((psi q a x - x / q.totient) + ((x : ℝ) - edge (nd.1 - 3 * nd.2.2)) / q.totient + (resv : ℝ) ≤
      (M0v : ℝ) * edge (nd.1 - 3 * nd.2.2) / (1042 * ((nd.1 : ℝ) + 1))) := by
  dsimp only
  have hshort := hs3 nd.2.1 hm_lt
  dsimp only at hshort
  rw [hzn.1.symm] at hshort
  have hx_100k : 100000 ≤ fastEdge unit (atIndex (atIndex unit 256)) nd.1 := hzn.2.1
  have hx_le : fastEdge unit (atIndex (atIndex unit 256)) nd.1 ≤ 1200000000000 := hzn.2.2.1
  obtain ⟨rNode, hr_cor, hr_chk⟩ := hzn.2.2.2.2.2.2.2.2
  have htile_j := hj_tile nd.1 hjt_lo hjt_hi
  have hcont_j := contains_log_of_fastEdge hM hu hm (seedPow_covers hu)
    (hp _ htile_j.1 htile_j.2) (Nat.succ_le_of_lt (lt_of_lt_of_le hM_lt hx_100k))
  have hsb := short_bounds (W := W) hM B0_pos hWeq hc
    (le_trans (by decide : 7 ≤ 8) (le_trans (hjMin ▸ Nat.le_add_left 8 winBase) hjt_lo))
    (fastEdge_ge_exp hM hu hm (seedPow_covers hu) (hp _ htile_j.1 htile_j.2))
    (by
      have hlt := fastEdge_lt_exp_succ hM hu (seedPow_covers hu) (Nat.succ_le_of_lt (lt_of_lt_of_le hM_lt hx_100k))
      exact (Real.log_lt_iff_lt_exp (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 100000) hx_100k)).mpr hlt)
  dsimp only at hsb
  have hM0_pos_r : (0 : ℝ) < 420 * M0v := by positivity
  let u := 3 * nd.2.1 + 2
  have hu_ub19 : u < 2 ^ 19 := by dsimp [u]; omega
  have hbiasLo_lt : B_ref + B_winLo winBase u < bias := B_winLo_lt_bias hwb_lt hu_ub19
  have hbiasHi_lt : B_ref + B_winHi winBase u < bias := B_winHi_lt_bias hwb_lt hu_ub19
  have hlo_nn : 0 ≤ ((loFn2 nd.2.1 : ℕ) : ℤ) - (B_ref + B_winLo winBase u : ℕ) + bias := by
    have hlt : ((B_ref + B_winLo winBase u : ℕ) : ℤ) < bias := by exact_mod_cast hbiasLo_lt
    omega
  have hshortLo_Z : (((((loFn2 nd.2.1 : ℕ) : ℤ) - (B_ref + B_winLo winBase u : ℕ) + bias).toNat : ℤ) - bias : ℤ) ≤
      420 * (lowTerm q wheel B0 (logBin M0v) 1 a nd.1 : ℤ) -
        210 * highTerm q wheel B0 (logBin M0v) 2 a nd.1 +
        140 * lowTerm q wheel B0 (logBin M0v) 3 a nd.1 -
        105 * highTerm q wheel B0 (logBin M0v) 4 a nd.1 +
        84 * lowTerm q wheel B0 (logBin M0v) 5 a nd.1 -
        70 * highTerm q wheel B0 (logBin M0v) 6 a nd.1 +
        60 * lowTerm q wheel B0 (logBin M0v) 7 a nd.1 := by
    rw [Int.toNat_of_nonneg hlo_nn, add_sub_cancel_right]
    exact hshort.1
  have hhi_nn : 0 ≤ ((2 ^ 73 - hiDiffFn2 nd.2.1 : ℕ) : ℤ) - (B_ref + B_winHi winBase u : ℕ) + bias := by
    have hlt : ((B_ref + B_winHi winBase u : ℕ) : ℤ) < bias := by exact_mod_cast hbiasHi_lt
    omega
  have hshortHi_Z : (420 * (highTerm q wheel B0 (logBin M0v) 1 a nd.1 : ℤ) -
        210 * lowTerm q wheel B0 (logBin M0v) 2 a nd.1 +
        140 * highTerm q wheel B0 (logBin M0v) 3 a nd.1 -
        105 * lowTerm q wheel B0 (logBin M0v) 4 a nd.1 +
        84 * highTerm q wheel B0 (logBin M0v) 5 a nd.1 -
        70 * lowTerm q wheel B0 (logBin M0v) 6 a nd.1 +
        60 * highTerm q wheel B0 (logBin M0v) 7 a nd.1 : ℤ) ≤
      (((((2 ^ 73 - hiDiffFn2 nd.2.1 : ℕ) : ℤ) - (B_ref + B_winHi winBase u : ℕ) + bias).toNat : ℤ) - bias : ℤ) := by
    rw [Int.toNat_of_nonneg hhi_nn, add_sub_cancel_right]
    exact hshort.2
  have hshortLo : ((((((loFn2 nd.2.1 : ℕ) : ℤ) - (B_ref + B_winLo winBase u : ℕ) + bias).toNat : ℤ) - bias : ℤ) : ℝ) / (420 * M0v) ≤
      ∑ k ∈ (Finset.range (fastEdge unit (atIndex (atIndex unit 256)) nd.1 + 1)).filter (fun n => n % q = a % q),
        short W B0 k := by
    rw [div_le_iff₀ hM0_pos_r, mul_comm _ (420 * (M0v : ℝ))]
    exact (Int.cast_le.mpr hshortLo_Z).trans hsb.1
  have hshortHi : (∑ k ∈ (Finset.range (fastEdge unit (atIndex (atIndex unit 256)) nd.1 + 1)).filter (fun n => n % q = a % q),
        short W B0 k) ≤
      ((((((2 ^ 73 - hiDiffFn2 nd.2.1 : ℕ) : ℤ) - (B_ref + B_winHi winBase u : ℕ) + bias).toNat : ℤ) - bias : ℤ) : ℝ) / (420 * M0v) := by
    rw [le_div_iff₀ hM0_pos_r, mul_comm _ (420 * (M0v : ℝ))]
    exact hsb.2.trans (Int.cast_le.mpr hshortHi_Z)
  have hnd_r := nodeCheck1042Stride_sound hM B0_pos hW hWeq hw1 hwd (by omega) hdiv ha hc
    (by omega : 3 ≤ fastEdge unit (atIndex (atIndex unit 256)) nd.1)
    (lt_of_le_of_lt hx_le (by decide : 1200000000000 < (B0 + 1) * (B0 + 1)))
    (lt_of_le_of_lt hx_le (by decide : 1200000000000 < 37 ^ 8))
    ((Nat.pow_le_pow_left hx_le 2).trans (by decide : 1200000000000 ^ 2 ≤ B0 ^ 3))
    hden ep hE he hD hr_cor hcont_j hB0_log hshortLo hshortHi hr_chk
  have hpsi_eq : psi q a (fastEdge unit (atIndex (atIndex unit 256)) nd.1) =
      ∑ k ∈ (Finset.range (fastEdge unit (atIndex (atIndex unit 256)) nd.1 + 1)).filter (fun n : ℕ => n % q = a % q),
        ArithmeticFunction.vonMangoldt k := by
    rw [psi, Nat.mod_eq_of_lt ha]
  rw [← hpsi_eq] at hnd_r
  exact hnd_r

theorem between_of_s3_zones_1042_sound {loBound M0v off bb lenB winBase mBlk kBits nCol63 len2 len3 len4 len5 len6 len7 len7s : ℕ}
    {wd D q phiQ dDen fWd c420phi c420FphiB W resv jMin jMax hiBound dMaxBatch b0 nMax winTileLo nTilesWin fuel : ℕ}
    {zones : List (ℕ × ℕ)}
    (hM : 0 < M0v) (hM_lt : M0v < 100000) (hbM : M0v ≤ bb)
    {unit : ℕ × ℕ} (hu : Covers M0v 1 unit)
    {loWord hiWord : ℕ} (hm : checkMicro unit loWord hiWord = true)
    (hp : ∀ t, b0 ≤ t → t < b0 + nMax → tilePasses loWord hiWord (atIndex (atIndex unit 256)) t = true)
    (hoff_rng : b0 ≤ off / 256 ∧ off / 256 < b0 + nMax)
    (hoff_pos : 1 ≤ off) (hoff_37 : fastEdge unit (atIndex (atIndex unit 256)) off ≤ 37)
    (hbb_rng : b0 ≤ bb / 256 ∧ bb / 256 < b0 + nMax ∧ b0 ≤ (bb + 1) / 256 ∧ (bb + 1) / 256 < b0 + nMax)
    (hbb_le : fastEdge unit (atIndex (atIndex unit 256)) bb ≤ B0)
    (hbb_gt : B0 < fastEdge unit (atIndex (atIndex unit 256)) (bb + 1))
    (hbb_eq : off + lenB = bb + 1) (hwb_ge : bb + 1 ≤ winBase) (hwb_lt : winBase < 2 ^ 22)
    (hmBlk_pos : 0 < mBlk) (hmBlk_lt : mBlk < 2 ^ 18) (hmBlk_kB : mBlk ≤ 2 ^ kBits)
    (hnCol : nCol63 ≤ 520000) (hlenB_col : lenB ≤ 3 * nCol63)
    (hwd : 0 < wd) (hW : wheel ∣ W) (hWeq : ∀ n : ℕ, n.Coprime q → (n.Coprime W ↔ n.Coprime wheel))
    (hw1 : 1 < W) (hq : 1 < q) (hdiv : q ∣ W ^ 6) (hphi : phiQ = q.totient)
    (hdDen : dDen = 420 * M0v * F * wd) (hfWd : fWd = F * wd)
    (hc1 : c420phi = 420 * phiWheel) (hc2 : c420FphiB = 420 * F * phiWheel * B0)
    (hdMax_lt : dMaxBatch < 9409)
    {E E0 : ℝ} (hden : ErrorBound q W ((phiWheel : ℝ) / wd) E) (ep : AtEndpoint q W ((phiWheel : ℝ) / wd) B0 E0)
    (hE : 0 ≤ E) (he : 0 ≤ E0) (hD : 4 * E + 3 * E0 ≤ 3 * D)
    (hM_wb : M0v ≤ winBase) (hjMin : jMin = winBase + 8) (hjLt : jMin < jMax)
    (hchkZ : checkZonesValid jMin jMax zones = true)
    (hs0_jMin : 3 * firstZoneStride zones ≤ jMin)
    (hwinLen_ub : 3 * mBlk + 3 * firstZoneStride zones < 2 ^ 19)
    (hjMax_ub : jMax + 1 ≤ winBase + 3 * mBlk)
    (hj_tile : ∀ j, jMin ≤ j → j ≤ jMax → b0 ≤ j / 256 ∧ j / 256 < b0 + nMax)
    (hb_win : b0 ≤ winTileLo) (hw_win : winTileLo + nTilesWin ≤ b0 + nMax) (h16 : b0 + nMax < 16384)
    (htLo_le : winTileLo ≤ (jMin - 3 * firstZoneStride zones) / 256)
    (htHi_lt : (jMax + 3 * firstZoneStride zones) / 256 < winTileLo + nTilesWin)
    (dims : List ℕ) (hv : ValidDims dims) (h : ℕ) (genVals : List ℕ) (hh : 0 < h)
    (hchkU : checkUnitTable q dims h genVals = true)
    (ctx : S3BCtx21)
    (hctx_off : ctx.off = off) (hctx_wb : ctx.winBase = winBase) (hctx_mBlk : ctx.mBlk = mBlk)
    (hpref2 : ctx.pref2 = winBase - 2 * off) (hpref3 : ctx.pref3 = winBase - 3 * off)
    (hpref4 : ctx.pref4 = winBase - 4 * off) (hpref5 : ctx.pref5 = winBase - 5 * off)
    (hpref6 : ctx.pref6 = winBase - 6 * off) (hsh7 : ctx.sh7 = 7 * off - winBase)
    (hwb2 : 2 * off + 2 ≤ winBase) (hwb3 : 3 * off + 3 ≤ winBase)
    (hwb4 : 4 * off + 4 ≤ winBase) (hwb5 : 5 * off + 5 ≤ winBase)
    (hwb6 : 6 * off + 6 ≤ winBase) (hwb7 : winBase ≤ 7 * off)
    (hl2 : ctx.pref2 + 3 * mBlk = len2) (hl3 : ctx.pref3 + 3 * mBlk = len3)
    (hl4 : ctx.pref4 + 3 * mBlk = len4) (hl5 : ctx.pref5 + 3 * mBlk = len5)
    (hl6 : ctx.pref6 + 3 * mBlk = len6) (hl7 : ctx.sh7 + len7 = 3 * mBlk) (hl7s : len7s + 7 = len7)
    (hp2_col : ctx.pref2 ≤ 3 * nCol63) (hp3_col : ctx.pref3 ≤ 3 * nCol63)
    (hp4_col : ctx.pref4 ≤ 3 * nCol63) (hp5_col : ctx.pref5 ≤ 3 * nCol63) (hp6_col : ctx.pref6 ≤ 3 * nCol63)
    (hoW1 : ctx.oW1 = fastOnes 81 (mBlk + 1)) (hoWhi1 : ctx.oWhi1 = ctx.oW1 <<< 80)
    (hmW81 : ctx.mW81 = (1 <<< (81 * (mBlk + 1))) - 1)
    (hmW1_63 : ctx.mW_w1_63 = fastOnes 63 (mBlk + 1) * (2 ^ 21 - 1))
    (hb29_63 : ctx.b29_63 = fastOnes 63 (mBlk + 1) * (1 <<< 29))
    (hb32_63 : ctx.b32_63 = fastOnes 63 (mBlk + 1) * (1 <<< 32))
    (hmWin : ctx.mWin = (1 <<< (21 * (3 * mBlk))) - 1) (hmT7s : ctx.mT7s = (1 <<< (21 * len7s)) - 1)
    (hmP2 : ctx.mPref2 = (1 <<< (21 * ctx.pref2)) - 1) (hmP3 : ctx.mPref3 = (1 <<< (21 * ctx.pref3)) - 1)
    (hmP4 : ctx.mPref4 = (1 <<< (21 * ctx.pref4)) - 1) (hmP5 : ctx.mPref5 = (1 <<< (21 * ctx.pref5)) - 1)
    (hmP6 : ctx.mPref6 = (1 <<< (21 * ctx.pref6)) - 1)
    (hmCol63 : ctx.mCol63 = fastOnes 63 nCol63 * (2 ^ 21 - 1))
    (hB63 : ctx.B63m1 = 2 ^ 63 - 1) (hB63Sq : ctx.B63m1Sq = ctx.B63m1 * ctx.B63m1)
    (hbms1_63 : ctx.bmsK1_63 = (mkBitSelMasksK 63 kBits mBlk).map fun p => (p.1, Nat.shiftLeft p.2 63))
    (hwMasks : ctx.wMasks63_81 = mkFastWidenMasksAux 63 81 (kBits + 1) (kBits + 1))
    (hphi_ub : 2 * dims.prod * h ≤ 256)
    (ewinTiles dLogList : List ℕ)
    (hewin : ewinTiles = buildTileWords loWord (atIndex unit 256) winTileLo nTilesWin)
    (hdLen : dLogList.length = dMaxBatch + 1)
    (hdGet : ∀ d, 37 ≤ d → d ≤ dMaxBatch → dLogList.getD d 0 = logBin M0v d)
    (dCur : ℕ) (rCur : RegNat)
    (hinv : rCur.Inv c420FphiB (bb - M0v)) (hcor : Reg.Correct M0v W dCur rCur.toReg)
    (hdCur : dCur ≤ dMaxBatch) (hfuel : 2 ^ 19 ≤ 2 ^ fuel)
    (st : RefZonesAcc)
    (hst_def : st = buildRefZones1042 loBound fuel M0v (bb - M0v) D phiQ dDen fWd c420phi c420FphiB (Nat.mul 420 fWd)
      (dDen.mul (phiQ.mul M0v)) (resv.mul phiQ) (Nat.mul 1042 phiQ) (winBase.mul B_A) ((winBase.mul B_A).add B_C)
      W winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo
      (Nat.sub (Nat.shiftLeft 1 288) 1) ewinTiles dLogList zones dCur (dLogList.drop (dCur + 1)) rCur)
    (hst_ok : st.ok = true)
    (hctx_lo2 : ctx.refLo2Sh = Nat.shiftLeft st.loW 81)
    (hctx_hi2 : ctx.refHi2Sh = Nat.add (Nat.sub (Nat.shiftLeft 1 75) 1)
      (Nat.shiftLeft (Nat.sub (Nat.mul (fastOnes 81 mBlk) (Nat.shiftLeft 1 73)) st.hiDiffW) 81))
    (T1 T2 T3 T4 T5 T6 T7 : List ℕ)
    (hT1_len : T1.length = 2 * dims.prod * h)
    (hT1_eq : ∀ i < 2 * dims.prod * h, T1.getD i 0 = word (2 ^ 21) lenB (fun r => count q wheel B0 (logBin M0v) 1 (unitElem q dims h genVals i % q) (off + r)))
    (hT2_eq : ∀ i < 2 * dims.prod * h, T2.getD i 0 = word (2 ^ 21) len2 (fun r => count q wheel B0 (logBin M0v) 2 (unitElem q dims h genVals i % q) (2 * off + r)))
    (hT3_eq : ∀ i < 2 * dims.prod * h, T3.getD i 0 = word (2 ^ 21) len3 (fun r => count q wheel B0 (logBin M0v) 3 (unitElem q dims h genVals i % q) (3 * off + r)))
    (hT4_eq : ∀ i < 2 * dims.prod * h, T4.getD i 0 = word (2 ^ 21) len4 (fun r => count q wheel B0 (logBin M0v) 4 (unitElem q dims h genVals i % q) (4 * off + r)))
    (hT5_eq : ∀ i < 2 * dims.prod * h, T5.getD i 0 = word (2 ^ 21) len5 (fun r => count q wheel B0 (logBin M0v) 5 (unitElem q dims h genVals i % q) (5 * off + r)))
    (hT6_eq : ∀ i < 2 * dims.prod * h, T6.getD i 0 = word (2 ^ 21) len6 (fun r => count q wheel B0 (logBin M0v) 6 (unitElem q dims h genVals i % q) (6 * off + r)))
    (hT7_eq : ∀ i < 2 * dims.prod * h, T7.getD i 0 = word (2 ^ 21) len7 (fun r => count q wheel B0 (logBin M0v) 7 (unitElem q dims h genVals i % q) (7 * off + r)))
    (hT1_lt : ∀ i < 2 * dims.prod * h, ∀ r < lenB, count q wheel B0 (logBin M0v) 1 (unitElem q dims h genVals i % q) (off + r) < 2 ^ 20)
    (hT2_lt : ∀ i < 2 * dims.prod * h, ∀ r < len2, count q wheel B0 (logBin M0v) 2 (unitElem q dims h genVals i % q) (2 * off + r) < 2 ^ 20)
    (hT3_lt : ∀ i < 2 * dims.prod * h, ∀ r < len3, count q wheel B0 (logBin M0v) 3 (unitElem q dims h genVals i % q) (3 * off + r) < 2 ^ 21)
    (hT4_lt : ∀ i < 2 * dims.prod * h, ∀ r < len4, count q wheel B0 (logBin M0v) 4 (unitElem q dims h genVals i % q) (4 * off + r) < 2 ^ 21)
    (hT5_lt : ∀ i < 2 * dims.prod * h, ∀ r < len5, count q wheel B0 (logBin M0v) 5 (unitElem q dims h genVals i % q) (5 * off + r) < 2 ^ 20)
    (hT6_lt : ∀ i < 2 * dims.prod * h, ∀ r < len6, count q wheel B0 (logBin M0v) 6 (unitElem q dims h genVals i % q) (6 * off + r) < 2 ^ 20)
    (hT7_lt : ∀ i < 2 * dims.prod * h, ∀ r < len7, count q wheel B0 (logBin M0v) 7 (unitElem q dims h genVals i % q) (7 * off + r) < 2 ^ 20)
    (hloop : loopS3B21 ctx 1 T1 T2 T3 T4 T5 T6 T7 = true) :
    ∀ a < q, a.Coprime q → ∀ n : ℕ, loBound < n → n < hiBound →
      |psi q a n - (n : ℝ) / q.totient| + (resv : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hst_ok' : (buildRefZones1042 loBound fuel M0v (bb - M0v) D phiQ dDen fWd c420phi c420FphiB (Nat.mul 420 fWd)
      (dDen.mul (phiQ.mul M0v)) (resv.mul phiQ) (Nat.mul 1042 phiQ) (winBase.mul B_A) ((winBase.mul B_A).add B_C)
      W winBase jMin jMax hiBound dMaxBatch (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73) winTileLo
      (Nat.sub (Nat.shiftLeft 1 288) 1) ewinTiles dLogList zones dCur (dLogList.drop (dCur + 1)) rCur).ok = true := by
    rw [← hst_def]; exact hst_ok
  have hzones := buildRefZones1042_sound hfuel hM hbM hwd hW (by omega) hphi hdDen hfWd hc1 hc2 rfl rfl rfl rfl rfl rfl
    hdMax_lt hwb_lt hM_wb hjMin hjLt hchkZ hs0_jMin hwinLen_ub hjMax_ub hu hm hb_win hw_win h16 hp
    ewinTiles dLogList hewin htLo_le htHi_lt hdLen hdGet dCur rCur hinv hcor hdCur hst_ok'
  rcases hzones with ⟨loFn2, hiDiffFn2, nodes, hst_lo, hst_hi, hbounds, hlen_ge2, hhead_jMin, hhead_s0, hlast_jMax, hadj, hnodes_list⟩
  rw [← hst_def] at hst_lo hst_hi
  let hiFn2 : ℕ → ℕ := fun m => 2 ^ 73 - hiDiffFn2 m
  have hlo2_w : ctx.refLo2Sh = word (2 ^ 81) mBlk loFn2 <<< 81 := by rw [hctx_lo2, hst_lo]; rfl
  have hhi2_w : ctx.refHi2Sh = (2 ^ 75 - 1) + (word (2 ^ 81) mBlk hiFn2 <<< 81) := by
    have hhi_sub_eq : Nat.sub (Nat.mul (fastOnes 81 mBlk) (Nat.shiftLeft 1 73)) st.hiDiffW = word (2 ^ 81) mBlk hiFn2 := by
      rw [hst_hi]; exact shl81_hiDiff_sub_1042 mBlk hiDiffFn2 (fun m hm => (hbounds m hm).2)
    rw [hctx_hi2, hhi_sub_eq, show Nat.sub (Nat.shiftLeft 1 75) 1 = 2 ^ 75 - 1 by decide]; rfl
  have hlt_ref : ∀ m < mBlk, loFn2 m < 2 ^ 74 ∧ hiFn2 m < 2 ^ 74 := fun m hm =>
    ⟨(hbounds m hm).1.trans (by decide), lt_of_le_of_lt (Nat.sub_le _ _) (by decide)⟩
  have hloop_get := (loopS3B21_get ctx 1 T1 T2 T3 T4 T5 T6 T7 hloop).2.2.2.2.2.2
  have hbij := unitElem_bij q dims hv h hh genVals hchkU
  have hB0_log : Contains ⟨bb, (bb : ℤ) + 1⟩ ((M0v : ℝ) * Real.log (B0 : ℝ)) :=
    contains_B0_of_fastEdge hM hu hm (seedPow_covers hu)
      (hp _ hbb_rng.1 hbb_rng.2.1) (hp _ hbb_rng.2.2.1 hbb_rng.2.2.2) hbb_le hbb_gt (hM_lt.le.trans (by decide))
  intro a ha hc
  obtain ⟨i, hi_lt, hi_eq⟩ := hbij.2.2 a (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha, hc⟩)
  have ha_mod : unitElem q dims h genVals i % q = a := by rw [hi_eq, Nat.mod_eq_of_lt ha]
  have hs3 := checkOneRes21_sound hM hu hm b0 nMax hp hoff_rng hoff_pos hoff_37
    ⟨hbb_rng.2.2.1, hbb_rng.2.2.2⟩ hbb_gt hbb_eq hwb_ge hwb_lt
    hmBlk_pos hmBlk_lt hmBlk_kB hnCol hlenB_col (by omega : 1 + i < 512) q a ctx
    hctx_off hctx_wb hctx_mBlk hpref2 hpref3 hpref4 hpref5 hpref6 hsh7
    hwb2 hwb3 hwb4 hwb5 hwb6 hwb7 hl2 hl3 hl4 hl5 hl6 hl7 hl7s
    hp2_col hp3_col hp4_col hp5_col hp6_col
    loFn2 hiFn2 hoW1 hoWhi1 hmW81 hmW1_63 hb29_63 hb32_63 hmWin hmT7s hmP2 hmP3 hmP4 hmP5 hmP6 hmCol63 hB63 hB63Sq hbms1_63 hwMasks
    hlo2_w hhi2_w hlt_ref
    (T1.getD i 0) (T2.getD i 0) (T3.getD i 0) (T4.getD i 0) (T5.getD i 0) (T6.getD i 0) (T7.getD i 0)
    (by simpa [ha_mod] using hT1_eq i hi_lt) (by simpa [ha_mod] using hT2_eq i hi_lt)
    (by simpa [ha_mod] using hT3_eq i hi_lt) (by simpa [ha_mod] using hT4_eq i hi_lt)
    (by simpa [ha_mod] using hT5_eq i hi_lt) (by simpa [ha_mod] using hT6_eq i hi_lt)
    (by simpa [ha_mod] using hT7_eq i hi_lt)
    (by simpa [ha_mod] using hT1_lt i hi_lt) (by simpa [ha_mod] using hT2_lt i hi_lt)
    (by simpa [ha_mod] using hT3_lt i hi_lt) (by simpa [ha_mod] using hT4_lt i hi_lt)
    (by simpa [ha_mod] using hT5_lt i hi_lt) (by simpa [ha_mod] using hT6_lt i hi_lt)
    (by simpa [ha_mod] using hT7_lt i hi_lt)
    (hloop_get i (hT1_len ▸ hi_lt))
  let N := nodes.length - 1
  have hnPos : 0 < N := by dsimp [N]; omega
  let g : ℕ → ℕ := fun t => (nodes.getD t (0, 0, 0)).1
  let edge := fun j => fastEdge unit (atIndex (atIndex unit 256)) j
  have hmem_getD : ∀ t < nodes.length, nodes.getD t (0, 0, 0) ∈ nodes := fun t ht => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht, Option.getD_some]; exact List.getElem_mem ht
  have hg_zero : g 0 = jMin := by dsimp [g]; rw [← hhead_jMin]; cases nodes with | nil => simp at hlen_ge2 | cons _ _ => rfl
  have hg_N : g N = jMax := by
    dsimp [g, N]; rw [← hlast_jMax, List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]; rfl
  have hg_mono : ∀ t < N, g t < g (t + 1) := fun t ht => by
    have ha' := hadj t (by dsimp [N] at ht; omega); dsimp only at ha'; dsimp [g]; omega
  have hg_jMin_le : ∀ t ≤ N, jMin ≤ g t := fun t ht => by
    induction t with
    | zero => rw [hg_zero]
    | succ t ih => exact le_trans (ih (Nat.le_of_succ_le ht)) (hg_mono t (Nat.lt_of_succ_le ht)).le
  have hg_le_jMax : ∀ t ≤ N, g t ≤ jMax := fun t ht => by
    have hstep : ∀ k, t + k ≤ N → g t ≤ g (t + k) := fun k hk => by
      induction k with | zero => simp | succ k ih => exact le_trans (ih (Nat.le_of_succ_le hk)) (hg_mono (t + k) hk).le
    have hdiff := hstep (N - t) (Nat.le_of_eq (Nat.add_sub_of_le ht))
    rwa [Nat.add_sub_of_le ht, hg_N] at hdiff
  have hnd_get : ∀ t ≤ N,
      let nd := nodes.getD t (0, 0, 0)
      nd.2.1 < mBlk ∧ ZoneNodeOk1042 loBound M0v bb wd D q resv W winBase jMin jMax hiBound edge loFn2 hiDiffFn2 nd.1 nd.2.1 nd.2.2 :=
    fun t ht => hnodes_list _ (hmem_getD t (by dsimp [N] at ht; omega))
  have hS_le_s0 : ∀ t ≤ N, (nodes.getD t (0, 0, 0)).2.2 ≤ firstZoneStride zones := fun t ht => by
    have h0 : (nodes.getD t (0, 0, 0)).2.2 ≤ (nodes.getD 0 (0, 0, 0)).2.2 := by
      induction t with | zero => exact le_rfl | succ k ih => exact le_trans (hadj k (by dsimp [N] at ht; omega)).2.2 (ih (Nat.le_of_succ_le ht))
    have hhd : nodes.getD 0 (0, 0, 0) = nodes.head! := by cases nodes with | nil => simp at hlen_ge2 | cons _ _ => rfl
    exact le_trans h0 (by rw [hhd]; exact le_of_eq hhead_s0)
  have hnode_r : ∀ t ≤ N,
      let nd := nodes.getD t (0, 0, 0)
      let x := edge nd.1
      let xNext := edge (nd.1 + 3 * nd.2.2)
      (-((M0v : ℝ) * x / (1042 * ((nd.1 : ℝ) + (3 * nd.2.2 : ℕ) + 1))) + (resv : ℝ) ≤
        (psi q a x - x / q.totient) - ((xNext : ℝ) - x) / q.totient) ∧
      ((psi q a x - x / q.totient) + ((x : ℝ) - edge (nd.1 - 3 * nd.2.2)) / q.totient + (resv : ℝ) ≤
        (M0v : ℝ) * edge (nd.1 - 3 * nd.2.2) / (1042 * ((nd.1 : ℝ) + 1))) := fun t ht =>
    node_bounds_from_short_1042 hM hM_lt hu hm hp hwb_lt (by omega) hwd hW hWeq hw1 hq hdiv hden ep hE he hD
      hjMin hj_tile hB0_log ha hc hs3 (nodes.getD t (0, 0, 0)) (hnd_get t ht).1 (hg_jMin_le t ht) (hg_le_jMax t ht) (hnd_get t ht).2
  refine between_mid_1042_grid (Nat.zero_lt_of_lt hq) hM hnPos hg_mono
    ((hnd_get 0 (Nat.zero_le N)).2.2.2.2.2.2.2.1 hg_zero)
    ((hnd_get N (le_refl N)).2.2.2.2.2.2.2.2.1 hg_N)
    (fun t ht => (hnd_get t ht).2.2.1.trans' (by decide))
    (fun t ht => by
      have ht0 := hj_tile (g t) (hg_jMin_le t ht.le) (hg_le_jMax t ht.le)
      have ht1 := hj_tile (g (t + 1)) (hg_jMin_le (t + 1) ht) (hg_le_jMax (t + 1) ht)
      exact fastEdge_mono_tile_1042 hM hu hm hp ht0.1 ht0.2 ht1.1 ht1.2 (hg_mono t ht).le)
    (fun t ht => by
      have hx_100k := (hnd_get (t + 1) ht).2.2.1
      have hlt := fastEdge_lt_exp_succ hM hu (seedPow_covers hu) (j := g (t + 1)) (Nat.succ_le_of_lt (lt_of_lt_of_le hM_lt hx_100k))
      have hpos : (0 : ℝ) < edge (g (t + 1)) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 100000) hx_100k)
      simpa [Nat.cast_add] using (Real.log_lt_iff_lt_exp hpos).mpr hlt)
    (fun t ht => by
      have ha_step := hadj t (by dsimp [N] at ht; omega); dsimp only at ha_step
      let ndA := nodes.getD t (0, 0, 0); let ndB := nodes.getD (t + 1) (0, 0, 0)
      have hs_le : 3 * ndB.2.2 ≤ 3 * ndA.2.2 := Nat.mul_le_mul_left 3 ha_step.2.2
      have hgt1_tile := hj_tile (g (t + 1)) (hg_jMin_le (t + 1) ht) (hg_le_jMax (t + 1) ht)
      have hnext_tile : b0 ≤ (ndA.1 + 3 * ndA.2.2) / 256 ∧ (ndA.1 + 3 * ndA.2.2) / 256 < b0 + nMax := by
        have hmin_le : (jMin - 3 * firstZoneStride zones) / 256 ≤ (ndA.1 + 3 * ndA.2.2) / 256 :=
          Nat.div_le_div_right ((Nat.sub_le jMin _).trans ((hg_jMin_le t ht.le).trans (Nat.le_add_right _ _)))
        have hmax_le : (ndA.1 + 3 * ndA.2.2) / 256 ≤ (jMax + 3 * firstZoneStride zones) / 256 :=
          Nat.div_le_div_right (Nat.add_le_add (hg_le_jMax t ht.le) (Nat.mul_le_mul_left 3 (hS_le_s0 t ht.le)))
        exact ⟨le_trans (le_trans hb_win htLo_le) hmin_le, lt_of_le_of_lt hmax_le (lt_of_lt_of_le htHi_lt hw_win)⟩
      have hex_le : edge (g (t + 1)) ≤ edge (ndA.1 + 3 * ndA.2.2) :=
        fastEdge_mono_tile_1042 hM hu hm hp hgt1_tile.1 hgt1_tile.2 hnext_tile.1 hnext_tile.2
          (by rw [show g (t + 1) = ndB.1 from rfl, ha_step.1]; exact Nat.add_le_add_left hs_le ndA.1)
      constructor
      · have hw1_s := lower_bound_weaken_1042 hM (Nat.zero_lt_of_lt hq) hs_le hex_le (hnode_r t ht.le).1
        have heq_den : (ndA.1 : ℝ) + (3 * ndB.2.2 : ℕ) + 1 = (g (t + 1) : ℝ) + 1 := by
          exact_mod_cast congrArg (· + 1) ha_step.1.symm
        rw [heq_den] at hw1_s; exact hw1_s
      · have hsub_eq : ndB.1 - 3 * ndB.2.2 = g t := by rw [ha_step.1, Nat.add_sub_cancel]
        have hrB := (hnode_r (t + 1) ht).2; rw [hsub_eq] at hrB; exact hrB)

private theorem buildModRefZones1042_spec {loBound : ℕ} {b : BucketCfg} {dLogWord : ℕ} {ewinTiles : List ℕ} {m : ModCfg21}
    {st : RefZonesAcc} (hst_def : st = buildModRefZones1042 loBound b dLogWord ewinTiles m) (hst_ok : st.ok = true) :
    let phiQ := 2 * m.dims.prod * m.h
    let dDen := 420 * b.M * F * m.wd
    let fWd := F * m.wd
    let dLogList := unpack24Tree 14 dLogWord (b.dMaxBatch + 1) []
    ∃ dCur dLogs rCur,
      advanceRegNat m.W (420 * F * phiWheel * B0) (b.bb - b.M) 36 0 (dLogList.drop 1) RegNat.empty =
        some (dCur, dLogs, rCur) ∧
      st = buildRefZones1042 loBound 20 b.M (b.bb - b.M) m.D phiQ dDen fWd (420 * phiWheel)
        (420 * F * phiWheel * B0) (Nat.mul 420 fWd) (dDen.mul (phiQ.mul b.M))
        (m.resv.mul phiQ) (Nat.mul 1042 phiQ) (m.winBase.mul B_A) ((m.winBase.mul B_A).add B_C)
        m.W m.winBase m.jMin m.jMax m.hiBound b.dMaxBatch (Nat.shiftLeft 1 72) (Nat.shiftLeft 1 73)
        b.winTileLo (Nat.sub (Nat.shiftLeft 1 288) 1) ewinTiles dLogList m.zones dCur dLogs rCur := by
  dsimp only
  unfold buildModRefZones1042 at hst_def
  dsimp only at hst_def
  generalize hadv : advanceRegNat m.W (420 * F * phiWheel * B0) (b.bb - b.M) 36 0
      (dropN 1 (unpack24Tree 14 dLogWord (b.dMaxBatch + 1) [])) RegNat.empty = adv at hst_def
  cases adv with
  | none => rw [hst_def] at hst_ok; cases hst_ok
  | some p =>
    rcases p with ⟨dCur, dLogs, rCur⟩
    rw [dropN_eq] at hadv
    exact ⟨dCur, dLogs, rCur, hadv, hst_def⟩

private theorem lane_lt_20_of_mask {len : ℕ} {vs : List ℕ} {f : ℕ → ℕ → ℕ}
    (hmask : checkWordMask (fastOnes 21 len * (2 ^ 20 - 1)) vs = true)
    (hvs_eq : ∀ i < vs.length, vs.getD i 0 = word (2 ^ 21) len (f i))
    (h21 : ∀ i < vs.length, ∀ r < len, f i r < 2 ^ 21) :
    ∀ i < vs.length, ∀ r < len, f i r < 2 ^ 20 := by
  intro i hi r hr
  have hcw := (checkWordMask_sound 21 20 len (fastOnes 21 len * (2 ^ 20 - 1)) (by decide) (by decide) rfl vs hmask i hi).2 r hr
  rw [hvs_eq i hi, Bmor10797aConv.lane_word 21 len (f i) (h21 i hi) hr] at hcw
  exact hcw

private theorem conv_T2_T7_1042_sound {b : BucketCfg} {m : ModCfg21} {st : RefZonesAcc} {T1 : List ℕ}
    (hM_pos : 0 < b.M) (hu : Covers b.M 1 b.unit) (hm : checkMicro b.unit b.loWord b.hiWord = true)
    (hp : ∀ t, b.b0 ≤ t → t < b.b0 + b.nMax → tilePasses b.loWord b.hiWord (atIndex (atIndex b.unit 256)) t = true)
    (hoff_rng : b.b0 ≤ b.off / 256 ∧ b.off / 256 < b.b0 + b.nMax)
    (hbb_rng' : b.b0 ≤ (b.bb + 1) / 256 ∧ (b.bb + 1) / 256 < b.b0 + b.nMax)
    (hoff_pos : 1 ≤ b.off) (hoff_37 : fastEdge b.unit (atIndex (atIndex b.unit 256)) b.off ≤ 37)
    (hbb_gt : B0 < fastEdge b.unit (atIndex (atIndex b.unit 256)) (b.bb + 1)) (hbb_eq : b.off + b.lenB = b.bb + 1)
    (hlenB_pos : 0 < b.lenB) (hq1 : 1 < m.q) (hv_dims : ValidDims m.dims) (hh_pos : 0 < m.h)
    (hchkU : checkUnitTable m.q m.dims m.h m.genVals = true) (hphi_ub : 2 * m.dims.prod * m.h ≤ 256)
    (hmBlk_pos : 0 < m.mBlk)
    (hwb2 : 2 * b.off + 2 ≤ m.winBase) (hwb3 : 3 * b.off + 3 ≤ m.winBase) (hwb4 : 4 * b.off + 4 ≤ m.winBase)
    (hwb5 : 5 * b.off + 5 ≤ m.winBase) (hwb6 : 6 * b.off + 6 ≤ m.winBase) (_hwb7 : m.winBase ≤ 7 * b.off)
    (hsh7_le : 7 * b.off - m.winBase ≤ 3 * m.mBlk) (hlen7_ge : 7 ≤ 3 * m.mBlk - (7 * b.off - m.winBase))
    (hnCol63 : (max b.lenB (m.winBase - 2 * b.off + 3 * m.mBlk) + 2) / 3 ≤ 520000)
    (hlen2_cap : m.winBase - 2 * b.off + 3 * m.mBlk ≤ 2097152)
    (hlen2_le : m.winBase - 2 * b.off + 3 * m.mBlk ≤ b.lenB + b.lenB)
    (hT1_len : T1.length = 2 * m.dims.prod * m.h)
    (hT1_ext : ∀ i < 2 * m.dims.prod * m.h,
      T1.getD i 0 = word (2 ^ 21) b.lenB (fun r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (b.off + r)) ∧
      ∀ r < b.lenB, count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (b.off + r) < 64)
    (hok : verifyModCore21_1042 b m st T1 = true) :
    let winLen := 3 * m.mBlk
    let len2 := m.winBase - 2 * b.off + winLen
    let len3 := m.winBase - 3 * b.off + winLen
    let len4 := m.winBase - 4 * b.off + winLen
    let len5 := m.winBase - 5 * b.off + winLen
    let len6 := m.winBase - 6 * b.off + winLen
    let len7 := winLen - (7 * b.off - m.winBase)
    let len7s := len7 - 7
    let nCol63 := (max b.lenB len2 + 2) / 3
    let phiQ := 2 * m.dims.prod * m.h
    ∃ T2 T3 T4 T5 T6 T7 : List ℕ,
      (∀ i < phiQ, T1.getD i 0 = word (2 ^ 21) b.lenB (fun r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i % m.q) (b.off + r))) ∧
      (∀ i < phiQ, T2.getD i 0 = word (2 ^ 21) len2 (fun r => count m.q wheel B0 (logBin b.M) 2 (unitElem m.q m.dims m.h m.genVals i % m.q) (2 * b.off + r))) ∧
      (∀ i < phiQ, T3.getD i 0 = word (2 ^ 21) len3 (fun r => count m.q wheel B0 (logBin b.M) 3 (unitElem m.q m.dims m.h m.genVals i % m.q) (3 * b.off + r))) ∧
      (∀ i < phiQ, T4.getD i 0 = word (2 ^ 21) len4 (fun r => count m.q wheel B0 (logBin b.M) 4 (unitElem m.q m.dims m.h m.genVals i % m.q) (4 * b.off + r))) ∧
      (∀ i < phiQ, T5.getD i 0 = word (2 ^ 21) len5 (fun r => count m.q wheel B0 (logBin b.M) 5 (unitElem m.q m.dims m.h m.genVals i % m.q) (5 * b.off + r))) ∧
      (∀ i < phiQ, T6.getD i 0 = word (2 ^ 21) len6 (fun r => count m.q wheel B0 (logBin b.M) 6 (unitElem m.q m.dims m.h m.genVals i % m.q) (6 * b.off + r))) ∧
      (∀ i < phiQ, T7.getD i 0 = word (2 ^ 21) len7 (fun r => count m.q wheel B0 (logBin b.M) 7 (unitElem m.q m.dims m.h m.genVals i % m.q) (7 * b.off + r))) ∧
      (∀ i < phiQ, ∀ r < b.lenB, count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i % m.q) (b.off + r) < 2 ^ 20) ∧
      (∀ i < phiQ, ∀ r < len2, count m.q wheel B0 (logBin b.M) 2 (unitElem m.q m.dims m.h m.genVals i % m.q) (2 * b.off + r) < 2 ^ 20) ∧
      (∀ i < phiQ, ∀ r < len3, count m.q wheel B0 (logBin b.M) 3 (unitElem m.q m.dims m.h m.genVals i % m.q) (3 * b.off + r) < 2 ^ 21) ∧
      (∀ i < phiQ, ∀ r < len4, count m.q wheel B0 (logBin b.M) 4 (unitElem m.q m.dims m.h m.genVals i % m.q) (4 * b.off + r) < 2 ^ 21) ∧
      (∀ i < phiQ, ∀ r < len5, count m.q wheel B0 (logBin b.M) 5 (unitElem m.q m.dims m.h m.genVals i % m.q) (5 * b.off + r) < 2 ^ 20) ∧
      (∀ i < phiQ, ∀ r < len6, count m.q wheel B0 (logBin b.M) 6 (unitElem m.q m.dims m.h m.genVals i % m.q) (6 * b.off + r) < 2 ^ 20) ∧
      (∀ i < phiQ, ∀ r < len7, count m.q wheel B0 (logBin b.M) 7 (unitElem m.q m.dims m.h m.genVals i % m.q) (7 * b.off + r) < 2 ^ 20) ∧
      loopS3B21 (mkModS3BCtx21 b.off nCol63 m len7s st) 1 T1 T2 T3 T4 T5 T6 T7 = true := by
  dsimp only
  let phiQ := 2 * m.dims.prod * m.h
  let winLen := 3 * m.mBlk
  let len2 := m.winBase - 2 * b.off + winLen
  let len3 := m.winBase - 3 * b.off + winLen
  let len4 := m.winBase - 4 * b.off + winLen
  let len5 := m.winBase - 5 * b.off + winLen
  let len6 := m.winBase - 6 * b.off + winLen
  let len7 := winLen - (7 * b.off - m.winBase)
  let len7s := len7 - 7
  let nCol63 := (max b.lenB len2 + 2) / 3
  let l1_2 := Nat.min b.lenB len2
  let l1_3 := Nat.min b.lenB len3
  let l1_5 := Nat.min b.lenB len5
  let l1_7 := Nat.min b.lenB len7
  have hbij := unitElem_bij m.q m.dims hv_dims m.h hh_pos m.genVals hchkU
  have hlen_ord : len7 ≤ len6 ∧ len6 ≤ len5 ∧ len5 ≤ len4 ∧ len4 ≤ len3 ∧ len3 ≤ len2 := by
    dsimp [len2, len3, len4, len5, len6, len7, winLen]; omega
  have hlen_pos : 0 < len2 ∧ 0 < len3 ∧ 0 < len4 ∧ 0 < len5 ∧ 0 < len6 ∧ 0 < len7 := by
    dsimp [len2, len3, len4, len5, len6, len7, winLen]; omega
  have hlen_cap : len2 ≤ 2097152 ∧ len3 ≤ 2097152 ∧ len4 ≤ 2097152 ∧ len5 ≤ 2097152 ∧ len6 ≤ 2097152 ∧ len7 ≤ 2097152 := by omega
  have hlen_col : b.lenB ≤ 3 * nCol63 ∧ len2 ≤ 3 * nCol63 ∧ len3 ≤ 3 * nCol63 ∧ len4 ≤ 3 * nCol63 ∧
      len5 ≤ 3 * nCol63 ∧ len6 ≤ 3 * nCol63 ∧ len7 ≤ 3 * nCol63 := by
    have hdm : max b.lenB len2 ≤ 3 * nCol63 := by dsimp [nCol63]; omega
    omega
  have hnCol_le_700k : nCol63 ≤ 700000 := le_trans hnCol63 (by decide)
  unfold verifyModCore21_1042 at hok
  dsimp only at hok
  simp only [fBeq_eq, Bmor10797aEngine.forceListN_eq, forceS3BCtx21_eq, Bool.and_eq_true, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, and_assoc] at hok
  rcases hok with ⟨hs2_m, hs3_m, hs4_m, hs5_m, hs6_m, hs7_m, hd2, hd3, hd4, hd5, hd6, hd7, hm2, hm5, hm6, hm7, hloop⟩
  set s1w := widenWord 21 80 (Nat.log2 b.lenB + 1) (sumT1Vec T1)
  set s2w := sMulStep80 s1w s1w (Nat.min b.lenB len2) (Nat.min b.lenB len2) len2
  set s3w := sMulStep80 s2w s1w (Nat.min len2 len3) (Nat.min b.lenB len3) len3
  set s4w := sMulStep80 s2w s2w (Nat.min len2 len4) (Nat.min len2 len4) len4
  set s5w := sMulStep80 s4w s1w (Nat.min len4 len5) (Nat.min b.lenB len5) len5
  set s6w := sMulStep80 s5w s1w (Nat.min len5 len6) (Nat.min b.lenB len6) len6
  set s7w := sMulStep80 s6w s1w (Nat.min len6 len7) (Nat.min b.lenB len7) len7
  set T2 := runSq21 m.dims m.h (21 * (l1_2 + l1_2) + 16) len2 (truncVec21 l1_2 T1)
  set T3 := runCyc21 m.dims m.h (21 * (len3 + l1_3) + 16) len3 (truncVec21 len3 T2) (truncVec21 l1_3 T1)
  set T4 := runSq21 m.dims m.h (21 * (len4 + len4) + 16) len4 (truncVec21 len4 T2)
  set T5 := runCyc21 m.dims m.h (21 * (len5 + l1_5) + 16) len5 (truncVec21 len5 T4) (truncVec21 l1_5 T1)
  set T6 := runSq21 m.dims m.h (21 * (len6 + len6) + 16) len6 (truncVec21 len6 T3)
  set T7 := runCyc21 m.dims m.h (21 * (len7 + l1_7) + 16) len7 (truncVec21 len7 T6) (truncVec21 l1_7 T1)
  have hT1_eq : ∀ i < phiQ, T1.getD i 0 = word (2 ^ 21) b.lenB (fun r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i % m.q) (b.off + r)) := fun i hi => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using (hT1_ext i hi).1
  have hT1_lt20 : ∀ i < phiQ, ∀ r < b.lenB, count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i % m.q) (b.off + r) < 2 ^ 20 := fun i hi r hr => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); rw [Nat.mod_eq_of_lt him.1]; exact ((hT1_ext i hi).2 r hr).trans (by decide)
  have hT1_lt21 : ∀ i < phiQ, ∀ r < b.lenB, count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (b.off + r) < 2 ^ 21 := fun i hi r hr =>
    ((hT1_ext i hi).2 r hr).trans (by decide)
  have hc1_21 : ∀ a ∈ unitsFinset m.q, ∀ r < b.lenB, count m.q wheel B0 (logBin b.M) 1 a (b.off + r) < 2 ^ 21 := fun a ha r hr => by
    obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha; exact hT1_lt21 i hi r hr
  have hs1_eq : sumT1Vec T1 = word (2 ^ 21) b.lenB (fun r => totalCount m.q b.M 1 (b.off + r)) :=
    sumT1Vec_eq_21 m.q b.off b.lenB b.M m.dims hv_dims m.h m.genVals hchkU hh_pos hq1 T1 hT1_len hT1_eq
  have htc1_21 : ∀ r < b.lenB, totalCount m.q b.M 1 (b.off + r) < 2 ^ 21 := fun r hr => by
    unfold totalCount
    have hcard : (unitsFinset m.q).card ≤ phiQ := by
      have hsub : unitsFinset m.q ⊆ (Finset.range phiQ).image (unitElem m.q m.dims m.h m.genVals) := fun a ha => by
        obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha; exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
      exact (Finset.card_le_card hsub).trans Finset.card_image_le |>.trans (by simp)
    have hle : ∀ c ∈ unitsFinset m.q, count m.q wheel B0 (logBin b.M) 1 c (b.off + r) ≤ 64 := fun c hc => by
      obtain ⟨i, hi, rfl⟩ := hbij.2.2 c hc; exact ((hT1_ext i hi).2 r hr).le
    calc ∑ c ∈ unitsFinset m.q, count m.q wheel B0 (logBin b.M) 1 c (b.off + r)
        ≤ ∑ _c ∈ unitsFinset m.q, 64 := Finset.sum_le_sum hle
      _ = (unitsFinset m.q).card * 64 := by simp
      _ ≤ 256 * 64 := Nat.mul_le_mul_right _ (hcard.trans hphi_ub)
      _ < 2 ^ 21 := by decide
  have htc1_27 : ∀ r < b.lenB, totalCount m.q b.M 1 (b.off + r) < 2 ^ 27 := fun r hr => (htc1_21 r hr).trans (by decide)
  have hs1w_eq : s1w = word (2 ^ 80) b.lenB (fun r => totalCount m.q b.M 1 (b.off + r)) := by
    dsimp [s1w]; rw [hs1_eq]
    let dW := Nat.log2 b.lenB + 1
    have hlen_lt : b.lenB ≤ 2 ^ dW := ((Nat.log2_lt hlenB_pos.ne').mp (Nat.lt_succ_self _)).le
    let g := fun r => if r < b.lenB then totalCount m.q b.M 1 (b.off + r) else 0
    have hext : word (2 ^ 21) b.lenB (fun r => totalCount m.q b.M 1 (b.off + r)) = word (2 ^ 21) (2 ^ dW) g := by
      rw [word_congr _ _ _ _ fun r hr => (ite_eq_left hr).symm]
      exact word_zero_tail (2 ^ 21) b.lenB (2 ^ dW) g hlen_lt (fun k hk _ => ite_eq_right (by omega))
    have hext_out : word (2 ^ 80) b.lenB (fun r => totalCount m.q b.M 1 (b.off + r)) = word (2 ^ 80) (2 ^ dW) g := by
      rw [word_congr _ _ _ _ fun r hr => (ite_eq_left hr).symm]
      exact word_zero_tail (2 ^ 80) b.lenB (2 ^ dW) g hlen_lt (fun k hk _ => ite_eq_right (by omega))
    have hg : ∀ r < 2 ^ dW, g r < 2 ^ 21 := fun r _ => by dsimp [g]; split_ifs with h; exact htc1_21 r h; positivity
    exact (hext ▸ Bmor10797aConv.widenWord_eq 21 80 dW (word (2 ^ 21) (2 ^ dW) g) g (by decide) hg rfl).trans hext_out.symm
  obtain ⟨u2, hs2_w, htc2_u, hu2_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
    hlenB_pos hlenB_pos hlen_pos.1 hlen_cap.1 (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hs1w_eq hs1w_eq htc1_27 htc1_27 (fun _ _ => by rw [one_mul]) (fun _ _ => by rw [one_mul]) hs2_m
  obtain ⟨u3, hs3_w, htc3_u, hu3_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
    hlen_pos.1 hlenB_pos hlen_pos.2.1 hlen_cap.2.1 (Or.inr hlen_ord.2.2.2.2) (Or.inl ⟨rfl, rfl⟩) hs2_w hs1w_eq hu2_27 htc1_27 htc2_u (fun _ _ => by rw [one_mul]) hs3_m
  obtain ⟨u4, hs4_w, htc4_u, hu4_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
    hlen_pos.1 hlen_pos.1 hlen_pos.2.2.1 hlen_cap.2.2.1 (Or.inr (hlen_ord.2.2.2.1.trans hlen_ord.2.2.2.2)) (Or.inr (hlen_ord.2.2.2.1.trans hlen_ord.2.2.2.2)) hs2_w hs2_w hu2_27 hu2_27 htc2_u htc2_u hs4_m
  obtain ⟨u5, hs5_w, htc5_u, hu5_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
    hlen_pos.2.2.1 hlenB_pos hlen_pos.2.2.2.1 hlen_cap.2.2.2.1 (Or.inr hlen_ord.2.2.1) (Or.inl ⟨rfl, rfl⟩) hs4_w hs1w_eq hu4_27 htc1_27 htc4_u (fun _ _ => by rw [one_mul]) hs5_m
  obtain ⟨u6, hs6_w, htc6_u, hu6_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
    hlen_pos.2.2.2.1 hlenB_pos hlen_pos.2.2.2.2.1 hlen_cap.2.2.2.2.1 (Or.inr hlen_ord.2.1) (Or.inl ⟨rfl, rfl⟩) hs5_w hs1w_eq hu5_27 htc1_27 htc5_u (fun _ _ => by rw [one_mul]) hs6_m
  obtain ⟨u7, hs7_w, htc7_u, hu7_27⟩ := sMul_bound_step hM_pos hu hm hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq hq1
    hlen_pos.2.2.2.2.1 hlenB_pos hlen_pos.2.2.2.2.2 hlen_cap.2.2.2.2.2 (Or.inr hlen_ord.1) (Or.inl ⟨rfl, rfl⟩) hs6_w hs1w_eq hu6_27 htc1_27 htc6_u (fun _ _ => by rw [one_mul]) hs7_m
  have hT1_eq' : ∀ i < phiQ, T1.getD i 0 = word (2 ^ 21) b.lenB (fun r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (1 * b.off + r)) :=
    fun i hi => by simpa only [one_mul] using (hT1_ext i hi).1
  have htr1 (lOut : ℕ) (hle : lOut ≤ b.lenB) :
      let v := truncVec21 lOut T1
      v.length = phiQ ∧
      ∀ i < phiQ, v.getD i 0 = word (2 ^ 21) lOut (fun r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (1 * b.off + r)) := by
    have hs := truncVec21_sound b.lenB lOut hle T1 (fun i r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (1 * b.off + r))
      (fun i hi r hr => by simpa [one_mul] using hT1_lt21 i (Nat.lt_of_lt_of_eq hi hT1_len) r hr)
      (fun i hi => hT1_eq' i (Nat.lt_of_lt_of_eq hi hT1_len))
    exact ⟨hs.1.trans hT1_len, fun i hi => hs.2 i (Nat.lt_of_lt_of_eq hi hT1_len.symm)⟩
  have hlen1_cond (lk : ℕ) : 1 = 1 ∧ Nat.min b.lenB lk = b.lenB ∨ lk ≤ Nat.min b.lenB lk := by
    by_cases hle : b.lenB ≤ lk
    · left; exact ⟨rfl, min_eq_left hle⟩
    · right; exact le_of_eq (min_eq_right (by omega)).symm
  have htr1_2 := htr1 l1_2 (Nat.min_le_left _ _); have htr1_3 := htr1 l1_3 (Nat.min_le_left _ _)
  have htr1_5 := htr1 l1_5 (Nat.min_le_left _ _); have htr1_7 := htr1 l1_7 (Nat.min_le_left _ _)
  obtain ⟨hT2_len, hT2_raw⟩ := runSq21_raw hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
    m.q 1 l1_2 len2 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.1
    (by by_cases hle : b.lenB ≤ len2 <;> [rw [show l1_2 = b.lenB from min_eq_left hle]; rw [show l1_2 = len2 from min_eq_right (by omega)]]; omega; omega)
    (hlen1_cond len2) (truncVec21 l1_2 T1) htr1_2.1 htr1_2.2
    (fun a ha r hr => by simpa only [one_mul] using hc1_21 a ha r (lt_of_lt_of_le hr (Nat.min_le_left _ _))) T2 rfl
  have hsd2 : (∑ i ∈ Finset.range phiQ, ∑ r ∈ Finset.range len2, lane 21 r (T2.getD i 0)) = ∑ r ∈ Finset.range len2, u2 r := by
    rw [show phiQ = 2 * m.dims.prod * m.h from rfl, ← hT2_len,
      ← sumDigits21_63_eq nCol63 len2 hnCol_le_700k hlen_col.2.1 T2 (fun i hi => by rw [hT2_raw i (hT2_len ▸ hi)]; exact Nat.mod_lt _ (by positivity)),
      ← word_mod_80_sum len2 u2 hlen_cap.1 hu2_27, ← hs2_w]
    exact hd2
  obtain ⟨hc2_u21, hT2_raw_w⟩ := word21_of_digit_sum m.dims hv_dims m.h m.genVals hh_pos hchkU T2 hT2_len hT2_raw u2 htc2_u hsd2
  have hc2_21 : ∀ a ∈ unitsFinset m.q, ∀ r < len2, count m.q wheel B0 (logBin b.M) 2 a (2 * b.off + r) < 2 ^ 21 := fun a ha r hr => by
    obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha; exact hc2_u21 i hi r hr
  have htr2_3 := truncVec21_sound len2 len3 hlen_ord.2.2.2.2 T2
    (fun i r => count m.q wheel B0 (logBin b.M) 2 (unitElem m.q m.dims m.h m.genVals i) (2 * b.off + r))
    (fun i hi r hr => hc2_u21 i (hT2_len ▸ hi) r hr) (fun i hi => hT2_raw_w i (hT2_len ▸ hi))
  have htr2_4 := truncVec21_sound len2 len4 (by omega) T2
    (fun i r => count m.q wheel B0 (logBin b.M) 2 (unitElem m.q m.dims m.h m.genVals i) (2 * b.off + r))
    (fun i hi r hr => hc2_u21 i (hT2_len ▸ hi) r hr) (fun i hi => hT2_raw_w i (hT2_len ▸ hi))
  obtain ⟨hT3_len, hT3_raw⟩ := runCyc21_raw hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
    m.q 2 1 len3 l1_3 len3 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.1 (by omega)
    (Or.inr le_rfl) (hlen1_cond len3) (truncVec21 len3 T2) (truncVec21 l1_3 T1) (by simpa [hT2_len] using htr2_3.1) htr1_3.1
    (fun i hi => htr2_3.2 i (hT2_len ▸ hi)) htr1_3.2
    (fun a ha r hr => hc2_21 a ha r (lt_of_lt_of_le hr hlen_ord.2.2.2.2))
    (fun a ha r hr => by simpa only [one_mul] using hc1_21 a ha r (lt_of_lt_of_le hr (Nat.min_le_left _ _))) T3 rfl
  have hsd3 : (∑ i ∈ Finset.range phiQ, ∑ r ∈ Finset.range len3, lane 21 r (T3.getD i 0)) = ∑ r ∈ Finset.range len3, u3 r := by
    rw [show phiQ = 2 * m.dims.prod * m.h from rfl, ← hT3_len,
      ← sumDigits21_63_eq nCol63 len3 hnCol_le_700k hlen_col.2.2.1 T3 (fun i hi => by rw [hT3_raw i (hT3_len ▸ hi)]; exact Nat.mod_lt _ (by positivity)),
      ← word_mod_80_sum len3 u3 hlen_cap.2.1 hu3_27, ← hs3_w]
    exact hd3
  obtain ⟨hc3_u21, hT3_raw_w⟩ := word21_of_digit_sum m.dims hv_dims m.h m.genVals hh_pos hchkU T3 hT3_len hT3_raw u3 htc3_u hsd3
  have hc3_21 : ∀ a ∈ unitsFinset m.q, ∀ r < len3, count m.q wheel B0 (logBin b.M) 3 a (3 * b.off + r) < 2 ^ 21 := fun a ha r hr => by
    obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha; exact hc3_u21 i hi r hr
  obtain ⟨hT4_len, hT4_raw⟩ := runSq21_raw hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
    m.q 2 len4 len4 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.1 (by omega)
    (Or.inr le_rfl) (truncVec21 len4 T2) (by simpa [hT2_len] using htr2_4.1) (fun i hi => htr2_4.2 i (hT2_len ▸ hi))
    (fun a ha r hr => hc2_21 a ha r (lt_of_lt_of_le hr (by omega))) T4 rfl
  have hsd4 : (∑ i ∈ Finset.range phiQ, ∑ r ∈ Finset.range len4, lane 21 r (T4.getD i 0)) = ∑ r ∈ Finset.range len4, u4 r := by
    rw [show phiQ = 2 * m.dims.prod * m.h from rfl, ← hT4_len,
      ← sumDigits21_63_eq nCol63 len4 hnCol_le_700k hlen_col.2.2.2.1 T4 (fun i hi => by rw [hT4_raw i (hT4_len ▸ hi)]; exact Nat.mod_lt _ (by positivity)),
      ← word_mod_80_sum len4 u4 hlen_cap.2.2.1 hu4_27, ← hs4_w]
    exact hd4
  obtain ⟨hc4_u21, hT4_raw_w⟩ := word21_of_digit_sum m.dims hv_dims m.h m.genVals hh_pos hchkU T4 hT4_len hT4_raw u4 htc4_u hsd4
  have hc4_21 : ∀ a ∈ unitsFinset m.q, ∀ r < len4, count m.q wheel B0 (logBin b.M) 4 a (4 * b.off + r) < 2 ^ 21 := fun a ha r hr => by
    obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha; exact hc4_u21 i hi r hr
  have htr4_5 := truncVec21_sound len4 len5 hlen_ord.2.2.1 T4
    (fun i r => count m.q wheel B0 (logBin b.M) 4 (unitElem m.q m.dims m.h m.genVals i) (4 * b.off + r))
    (fun i hi r hr => hc4_u21 i (hT4_len ▸ hi) r hr) (fun i hi => hT4_raw_w i (hT4_len ▸ hi))
  obtain ⟨hT5_len, hT5_raw⟩ := runCyc21_raw hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
    m.q 4 1 len5 l1_5 len5 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.2.1 (by omega)
    (Or.inr le_rfl) (hlen1_cond len5) (truncVec21 len5 T4) (truncVec21 l1_5 T1) (by simpa [hT4_len] using htr4_5.1) htr1_5.1
    (fun i hi => htr4_5.2 i (hT4_len ▸ hi)) htr1_5.2
    (fun a ha r hr => hc4_21 a ha r (lt_of_lt_of_le hr hlen_ord.2.2.1))
    (fun a ha r hr => by simpa only [one_mul] using hc1_21 a ha r (lt_of_lt_of_le hr (Nat.min_le_left _ _))) T5 rfl
  have hsd5 : (∑ i ∈ Finset.range phiQ, ∑ r ∈ Finset.range len5, lane 21 r (T5.getD i 0)) = ∑ r ∈ Finset.range len5, u5 r := by
    rw [show phiQ = 2 * m.dims.prod * m.h from rfl, ← hT5_len,
      ← sumDigits21_63_eq nCol63 len5 hnCol_le_700k hlen_col.2.2.2.2.1 T5 (fun i hi => by rw [hT5_raw i (hT5_len ▸ hi)]; exact Nat.mod_lt _ (by positivity)),
      ← word_mod_80_sum len5 u5 hlen_cap.2.2.2.1 hu5_27, ← hs5_w]
    exact hd5
  obtain ⟨hc5_u21, hT5_raw_w⟩ := word21_of_digit_sum m.dims hv_dims m.h m.genVals hh_pos hchkU T5 hT5_len hT5_raw u5 htc5_u hsd5
  have htr3_6 := truncVec21_sound len3 len6 (by omega) T3
    (fun i r => count m.q wheel B0 (logBin b.M) 3 (unitElem m.q m.dims m.h m.genVals i) (3 * b.off + r))
    (fun i hi r hr => hc3_u21 i (hT3_len ▸ hi) r hr) (fun i hi => hT3_raw_w i (hT3_len ▸ hi))
  obtain ⟨hT6_len, hT6_raw⟩ := runSq21_raw hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
    m.q 3 len6 len6 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.2.2.1 (by omega)
    (Or.inr le_rfl) (truncVec21 len6 T3) (by simpa [hT3_len] using htr3_6.1) (fun i hi => htr3_6.2 i (hT3_len ▸ hi))
    (fun a ha r hr => hc3_21 a ha r (lt_of_lt_of_le hr (by omega))) T6 rfl
  have hsd6 : (∑ i ∈ Finset.range phiQ, ∑ r ∈ Finset.range len6, lane 21 r (T6.getD i 0)) = ∑ r ∈ Finset.range len6, u6 r := by
    rw [show phiQ = 2 * m.dims.prod * m.h from rfl, ← hT6_len,
      ← sumDigits21_63_eq nCol63 len6 hnCol_le_700k hlen_col.2.2.2.2.2.1 T6 (fun i hi => by rw [hT6_raw i (hT6_len ▸ hi)]; exact Nat.mod_lt _ (by positivity)),
      ← word_mod_80_sum len6 u6 hlen_cap.2.2.2.2.1 hu6_27, ← hs6_w]
    exact hd6
  obtain ⟨hc6_u21, hT6_raw_w⟩ := word21_of_digit_sum m.dims hv_dims m.h m.genVals hh_pos hchkU T6 hT6_len hT6_raw u6 htc6_u hsd6
  have hc6_21 : ∀ a ∈ unitsFinset m.q, ∀ r < len6, count m.q wheel B0 (logBin b.M) 6 a (6 * b.off + r) < 2 ^ 21 := fun a ha r hr => by
    obtain ⟨i, hi, rfl⟩ := hbij.2.2 a ha; exact hc6_u21 i hi r hr
  have htr6_7 := truncVec21_sound len6 len7 hlen_ord.1 T6
    (fun i r => count m.q wheel B0 (logBin b.M) 6 (unitElem m.q m.dims m.h m.genVals i) (6 * b.off + r))
    (fun i hi r hr => hc6_u21 i (hT6_len ▸ hi) r hr) (fun i hi => hT6_raw_w i (hT6_len ▸ hi))
  obtain ⟨hT7_len, hT7_raw⟩ := runCyc21_raw hM_pos hu hm b.b0 b.nMax b.off b.bb b.lenB hp hoff_rng hbb_rng' hoff_pos hoff_37 hbb_gt hbb_eq
    m.q 6 1 len7 l1_7 len7 hq1 m.dims hv_dims m.h m.genVals hh_pos hchkU hphi_ub hlen_pos.2.2.2.2.2 (by omega)
    (Or.inr le_rfl) (hlen1_cond len7) (truncVec21 len7 T6) (truncVec21 l1_7 T1) (by simpa [hT6_len] using htr6_7.1) htr1_7.1
    (fun i hi => htr6_7.2 i (hT6_len ▸ hi)) htr1_7.2
    (fun a ha r hr => hc6_21 a ha r (lt_of_lt_of_le hr hlen_ord.1))
    (fun a ha r hr => by simpa only [one_mul] using hc1_21 a ha r (lt_of_lt_of_le hr (Nat.min_le_left _ _))) T7 rfl
  have hsd7 : (∑ i ∈ Finset.range phiQ, ∑ r ∈ Finset.range len7, lane 21 r (T7.getD i 0)) = ∑ r ∈ Finset.range len7, u7 r := by
    rw [show phiQ = 2 * m.dims.prod * m.h from rfl, ← hT7_len,
      ← sumDigits21_63_eq nCol63 len7 hnCol_le_700k hlen_col.2.2.2.2.2.2 T7 (fun i hi => by rw [hT7_raw i (hT7_len ▸ hi)]; exact Nat.mod_lt _ (by positivity)),
      ← word_mod_80_sum len7 u7 hlen_cap.2.2.2.2.2 hu7_27, ← hs7_w]
    exact hd7
  obtain ⟨hc7_u21, hT7_raw_w⟩ := word21_of_digit_sum m.dims hv_dims m.h m.genVals hh_pos hchkU T7 hT7_len hT7_raw u7 htc7_u hsd7
  have hT2_eq : ∀ i < phiQ, T2.getD i 0 = word (2 ^ 21) len2 (fun r => count m.q wheel B0 (logBin b.M) 2 (unitElem m.q m.dims m.h m.genVals i % m.q) (2 * b.off + r)) := fun i hi => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT2_raw_w i hi
  have hT3_eq : ∀ i < phiQ, T3.getD i 0 = word (2 ^ 21) len3 (fun r => count m.q wheel B0 (logBin b.M) 3 (unitElem m.q m.dims m.h m.genVals i % m.q) (3 * b.off + r)) := fun i hi => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT3_raw_w i hi
  have hT4_eq : ∀ i < phiQ, T4.getD i 0 = word (2 ^ 21) len4 (fun r => count m.q wheel B0 (logBin b.M) 4 (unitElem m.q m.dims m.h m.genVals i % m.q) (4 * b.off + r)) := fun i hi => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT4_raw_w i hi
  have hT5_eq : ∀ i < phiQ, T5.getD i 0 = word (2 ^ 21) len5 (fun r => count m.q wheel B0 (logBin b.M) 5 (unitElem m.q m.dims m.h m.genVals i % m.q) (5 * b.off + r)) := fun i hi => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT5_raw_w i hi
  have hT6_eq : ∀ i < phiQ, T6.getD i 0 = word (2 ^ 21) len6 (fun r => count m.q wheel B0 (logBin b.M) 6 (unitElem m.q m.dims m.h m.genVals i % m.q) (6 * b.off + r)) := fun i hi => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT6_raw_w i hi
  have hT7_eq : ∀ i < phiQ, T7.getD i 0 = word (2 ^ 21) len7 (fun r => count m.q wheel B0 (logBin b.M) 7 (unitElem m.q m.dims m.h m.genVals i % m.q) (7 * b.off + r)) := fun i hi => by
    have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hT7_raw_w i hi
  refine ⟨T2, T3, T4, T5, T6, T7, hT1_eq, hT2_eq, hT3_eq, hT4_eq, hT5_eq, hT6_eq, hT7_eq, hT1_lt20, ?_, ?_, ?_, ?_, ?_, ?_, hloop⟩
  · have hl := lane_lt_20_of_mask hm2 (fun i hi => hT2_eq i (Nat.lt_of_lt_of_eq hi hT2_len)) (fun i hi r hr => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT2_len)); simpa [Nat.mod_eq_of_lt him.1] using hc2_u21 i (Nat.lt_of_lt_of_eq hi hT2_len) r hr)
    intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT2_len.symm) r hr
  · intro i hi r hr; have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hc3_u21 i hi r hr
  · intro i hi r hr; have him := mem_unitsFinset_iff.mp (hbij.1 i hi); simpa [Nat.mod_eq_of_lt him.1] using hc4_u21 i hi r hr
  · have hl := lane_lt_20_of_mask hm5 (fun i hi => hT5_eq i (Nat.lt_of_lt_of_eq hi hT5_len)) (fun i hi r hr => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT5_len)); simpa [Nat.mod_eq_of_lt him.1] using hc5_u21 i (Nat.lt_of_lt_of_eq hi hT5_len) r hr)
    intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT5_len.symm) r hr
  · have hl := lane_lt_20_of_mask hm6 (fun i hi => hT6_eq i (Nat.lt_of_lt_of_eq hi hT6_len)) (fun i hi r hr => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT6_len)); simpa [Nat.mod_eq_of_lt him.1] using hc6_u21 i (Nat.lt_of_lt_of_eq hi hT6_len) r hr)
    intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT6_len.symm) r hr
  · have hl := lane_lt_20_of_mask hm7 (fun i hi => hT7_eq i (Nat.lt_of_lt_of_eq hi hT7_len)) (fun i hi r hr => by
      have him := mem_unitsFinset_iff.mp (hbij.1 i (Nat.lt_of_lt_of_eq hi hT7_len)); simpa [Nat.mod_eq_of_lt him.1] using hc7_u21 i (Nat.lt_of_lt_of_eq hi hT7_len) r hr)
    intro i hi r hr; exact hl i (Nat.lt_of_lt_of_eq hi hT7_len.symm) r hr

private theorem bucket_eval_T1_1042 {b : BucketCfg}
    {chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))} {m : ModCfg21} {modGroups : List ℕ} {modSlots : List (ℕ × ℕ)}
    (hb : checkBucketMeta b = true)
    (hmicro : checkMicroFast (Nat.shiftLeft 1 113) b.unit b.loWord b.hiWord = true)
    (htiles : checkTilesAt b.loWord b.hiWord (atIndex b.unit 256) b.nMax b.b0 = true)
    (hchunks : ChunksEvalOk21Q
      (b.specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
      b.maxSpan (p72Of b.n72) (p72Log b.n72) b.loWord (atIndex b.unit 256) b.dTile b.groups b.chunkMeta chunkBanksQ)
    (hmem_sp_b : specInListB m.q m.baseGrp m.gi b.specs = true)
    (hmod_slots_chk : checkModPackSlots m.q m.baseGrp m.dims m.h m.genVals b.groups modGroups modSlots = true)
    (hh_pos : 0 < m.h) (hv_dims : ValidDims m.dims)
    (hchkU : checkUnitTable m.q m.dims m.h m.genVals = true) :
    Covers b.M 1 b.unit ∧ checkMicro b.unit b.loWord b.hiWord = true ∧
    (∀ t, b.b0 ≤ t → t < b.b0 + b.nMax → tilePasses b.loWord b.hiWord (atIndex (atIndex b.unit 256)) t = true) ∧
    let T1 := unpackModT1From21Q b.dTile b.skip0 b.lenB (b.chunkMeta.map Prod.snd) chunkBanksQ modGroups modSlots
    T1.length = 2 * m.dims.prod * m.h ∧
    ∀ i < 2 * m.dims.prod * m.h,
      T1.getD i 0 = word (2 ^ 21) b.lenB (fun r => count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (b.off + r)) ∧
      ∀ r < b.lenB, count m.q wheel B0 (logBin b.M) 1 (unitElem m.q m.dims m.h m.genVals i) (b.off + r) < 64 := by
  have hb' := hb; unfold checkBucketMeta at hb'
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, and_assoc] at hb'
  rcases hb' with ⟨hmOk, hM_pos, _, _, _, hbd_16k, _, _, _, _,
    _, hoff_le_bb, hoff_b0, hbb_nMax, hbb_eq, _, _, _, _, _, _,
    _, _, _, hpg_b0, hpg_hi, hoff_pg, hsk_cov, hn72_lo, hn72_hi, hspanCap,
    hspecs, hG_ub, hgrps_ok, hcm_ok, hcm_len, hspecs_span⟩
  rw [nat_shl_eq, Nat.shiftLeft_eq, one_mul] at hpg_hi hsk_cov
  have hu : Covers b.M 1 b.unit := by
    apply unit_covers_of_M b.M b.unit
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hmOk
    rcases hmOk with (((((h | h) | h) | h) | h) | h) | h
    · exact Or.inl ⟨h.1.1, Prod.ext h.1.2 h.2⟩
    · exact Or.inr (Or.inl ⟨h.1.1, Prod.ext h.1.2 h.2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h.1.1, Prod.ext h.1.2 h.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1, Prod.ext h.1.2 h.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1, Prod.ext h.1.2 h.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1, Prod.ext h.1.2 h.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1.1, Prod.ext h.1.2 h.2⟩)))))
  have hm := checkMicro_of_fast b.unit b.loWord b.hiWord hmicro
  have hp : ∀ t, b.b0 ≤ t → t < b.b0 + b.nMax → tilePasses b.loWord b.hiWord (atIndex (atIndex b.unit 256)) t = true :=
    checkTilesAt_ok (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt hbd_16k)) (Nat.le_of_lt hbd_16k) htiles
  have hsp_c := checkSpecsAux_sound 0 b.specs ((b.specs.map fun t => t.2.2).sum) hspecs
  have hp72_sp := p72Of_spec b.n72 hn72_lo (by simpa using hn72_hi)
  have hp72_pos := p72Of_pos b.n72 hn72_lo (by simpa using hn72_hi)
  have hG_p72 : (b.specs.map fun t => t.2.2).sum ≤ 3 * p72Of b.n72 := hG_ub
  have hgs_ok := checkGroupsValid_sound (p72Of b.n72) b.groups hgrps_ok
  have hcm_sound := checkChunksContig_sound b.bPageLo b.dTile b.nPages b.chunkMeta hcm_ok
  have hqSpan : ∀ q bg gi, (q, bg, gi) ∈ b.specs → 1 < q ∧ b.maxSpan ≤ 253 * q := fun q bg gi hmem => by
    have h' := List.all_eq_true.mp hspecs_span (q, bg, gi) hmem
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at h'; exact h'
  have hpg_mono : ∀ j, 256 * b.bPageLo ≤ j → j < 256 * (b.bPageLo + b.nPages * 2 ^ b.dTile) →
      clampEdge (fastEdge b.unit (atIndex (atIndex b.unit 256)) j) ≤
      clampEdge (fastEdge b.unit (atIndex (atIndex b.unit 256)) (j + 1)) := fun j hj1 hj2 => by
    have ht0 : b.b0 ≤ j / 256 ∧ j / 256 < b.b0 + b.nMax := ⟨by omega, by omega⟩
    have ht1 : b.b0 ≤ (j + 1) / 256 ∧ (j + 1) / 256 < b.b0 + b.nMax := ⟨by omega, by omega⟩
    exact clampEdge_mono (fastEdge_mono_tile_1042 hM_pos hu hm hp ht0.1 ht0.2 ht1.1 ht1.2 (Nat.le_succ j))
  have hcb_sp := ChunksEvalOk21Q.spec hchunks
  have hcb_eval_spec : ∀ c < b.chunkMeta.length,
      let (bC, nPC) := b.chunkMeta.getD c (0, 0)
      let bkQ := chunkBanksQ.getD c []
      bkQ.length = b.groups.length ∧
      (∀ g ∈ b.groups, ∀ sl ∈ g, ∀ r < nPC * 2 ^ (8 + b.dTile),
        ((batchCellGroupVal b.specs (atIndex (atIndex b.unit 256)) b.unit (256 * bC + r) (3 * sl.1) +
          2 ^ 24 * batchCellGroupVal b.specs (atIndex (atIndex b.unit 256)) b.unit (256 * bC + r) (3 * sl.1 + 1) +
          2 ^ 48 * batchCellGroupVal b.specs (atIndex (atIndex b.unit 256)) b.unit (256 * bC + r) (3 * sl.1 + 2)) >>> sl.2) % 2 ^ 8 < 2 ^ 6) ∧
      (∀ idx < b.groups.length, ∀ q3 < 4, quadElem (bkQ.getD idx (0, 0, 0, 0)) q3 =
        word (2 ^ 21) (nPC * 2 ^ (8 + b.dTile)) (fun r =>
          (slotRowVal b.specs (atIndex (atIndex b.unit 256)) b.unit (256 * bC + r) (b.groups.getD idx []) >>> (18 * q3)) % 2 ^ 18)) ∧
      (∀ r < nPC * 2 ^ (8 + b.dTile),
        clampEdge (fastEdge b.unit (atIndex (atIndex b.unit 256)) (256 * bC + r + 1)) -
          clampEdge (fastEdge b.unit (atIndex (atIndex b.unit 256)) (256 * bC + r)) ≤ b.maxSpan) := fun c hc => by
    have hcm_c := hcm_sound.2 c hc; have hce := hcb_sp.2 c hc
    rcases hb_p : b.chunkMeta.getD c (0, 0) with ⟨bC, nPC⟩
    rw [hb_p] at hcm_c hce; dsimp only at hcm_c hce ⊢
    have hm288 : Nat.sub (Nat.shiftLeft 1 288) 1 = 2 ^ 288 - 1 := by simp [Nat.shiftLeft_eq]
    have hm48 : Nat.sub (Nat.shiftLeft 1 48) 1 = 2 ^ 48 - 1 := by simp [Nat.shiftLeft_eq]
    rw [hm288, hm48] at hce
    exact evalChunkPack21Q_eq hu hm _ b.specs b.maxSpan (p72Of b.n72) (p72Log b.n72) hp72_sp.2.2
      rfl hsp_c.1 hG_p72 hp72_pos hp72_sp.2.1 hspanCap hqSpan b.bPageLo (b.nPages * 2 ^ b.dTile) (by omega)
      (fun t ht1 ht2 => hp t (by omega) (by omega)) hpg_mono b.dTile bC nPC b.groups hgs_ok
      (chunkBanksQ.getD c []) hcm_c.1 hcm_c.2.1 hce.1 hcm_c.2.2.1 hcm_c.2.2.2.2 hce.2
  have hmem := specInListB_sound m.q m.baseGrp m.gi b.specs hmem_sp_b
  have hbij := unitElem_bij m.q m.dims hv_dims m.h hh_pos m.genVals hchkU
  have hfe_rng : ∀ r < b.lenB, b.b0 ≤ (b.off + r) / 256 ∧ (b.off + r) / 256 < b.b0 + b.nMax ∧
      b.b0 ≤ (b.off + r + 1) / 256 ∧ (b.off + r + 1) / 256 < b.b0 + b.nMax := fun r hr =>
    ⟨by omega, by omega, by omega, by omega⟩
  have hbij_units : ∀ i < 2 * m.dims.prod * m.h, 1 ≤ unitElem m.q m.dims m.h m.genVals i ∧ unitElem m.q m.dims m.h m.genVals i < m.q := fun i hi => by
    have hi' := mem_unitsFinset_iff.mp (hbij.1 i hi)
    refine ⟨?_, hi'.1⟩; by_contra h0; have hz : unitElem m.q m.dims m.h m.genVals i = 0 := by omega
    have := hi'.2; rw [hz] at this; simp at this; have := (hqSpan m.q m.baseGrp m.gi hmem).1; omega
  have hT1_sp := unpackModT1From21Q_eq hM_pos hu hm b.specs hsp_c.1 (p72Of b.n72) b.b0 b.nMax b.maxSpan
    b.bPageLo b.nPages b.dTile b.off b.skip0 b.lenB hG_p72 hqSpan hp hfe_rng (fun _ _ => by omega) hoff_pg hsk_cov
    b.groups hgs_ok b.chunkMeta chunkBanksQ hcm_len hcb_sp.1 hcm_sound.1
    (fun c hc => ⟨(hcm_sound.2 c hc).1, (hcm_sound.2 c hc).2.2.2.1⟩)
    hcb_eval_spec m.q m.baseGrp m.gi hmem m.dims m.h m.genVals hbij_units modGroups modSlots hmod_slots_chk
  exact ⟨hu, hm, hp, hT1_sp⟩

private theorem mkModS3BCtx21_refHi2Sh (off nCol63 : ℕ) (m : ModCfg21) (len7s : ℕ) (st : RefZonesAcc) :
    (mkModS3BCtx21 off nCol63 m len7s st).refHi2Sh =
      Nat.add (Nat.sub (Nat.shiftLeft 1 75) 1)
        (Nat.shiftLeft (Nat.sub (Nat.mul (fastOnes 81 m.mBlk) (Nat.shiftLeft 1 73)) st.hiDiffW) 81) := by
  dsimp only [mkModS3BCtx21]

private theorem mkModS3BCtx21_specs (off nCol63 : ℕ) (m : ModCfg21) (len7s : ℕ) (st : RefZonesAcc) :
    let ctx := mkModS3BCtx21 off nCol63 m len7s st
    ctx.off = off ∧ ctx.winBase = m.winBase ∧ ctx.mBlk = m.mBlk ∧
    ctx.pref2 = m.winBase - 2 * off ∧ ctx.pref3 = m.winBase - 3 * off ∧
    ctx.pref4 = m.winBase - 4 * off ∧ ctx.pref5 = m.winBase - 5 * off ∧
    ctx.pref6 = m.winBase - 6 * off ∧ ctx.sh7 = 7 * off - m.winBase ∧
    ctx.oW1 = fastOnes 81 (m.mBlk + 1) ∧ ctx.oWhi1 = ctx.oW1 <<< 80 ∧
    ctx.mW81 = (1 <<< (81 * (m.mBlk + 1))) - 1 ∧
    ctx.mW_w1_63 = fastOnes 63 (m.mBlk + 1) * (2 ^ 21 - 1) ∧
    ctx.b29_63 = fastOnes 63 (m.mBlk + 1) * (1 <<< 29) ∧
    ctx.b32_63 = fastOnes 63 (m.mBlk + 1) * (1 <<< 32) ∧
    ctx.mWin = (1 <<< (21 * (3 * m.mBlk))) - 1 ∧ ctx.mT7s = (1 <<< (21 * len7s)) - 1 ∧
    ctx.mPref2 = (1 <<< (21 * ctx.pref2)) - 1 ∧ ctx.mPref3 = (1 <<< (21 * ctx.pref3)) - 1 ∧
    ctx.mPref4 = (1 <<< (21 * ctx.pref4)) - 1 ∧ ctx.mPref5 = (1 <<< (21 * ctx.pref5)) - 1 ∧
    ctx.mPref6 = (1 <<< (21 * ctx.pref6)) - 1 ∧
    ctx.mCol63 = fastOnes 63 nCol63 * (2 ^ 21 - 1) ∧
    ctx.B63m1 = 2 ^ 63 - 1 ∧ ctx.B63m1Sq = ctx.B63m1 * ctx.B63m1 ∧
    ctx.bmsK1_63 = ((mkBitSelMasksK 63 m.kBits m.mBlk).map fun p => (p.1, Nat.shiftLeft p.2 63)) ∧
    ctx.wMasks63_81 = mkFastWidenMasksAux 63 81 (m.kBits + 1) (m.kBits + 1) ∧
    ctx.refLo2Sh = Nat.shiftLeft st.loW 81 ∧
    ctx.refHi2Sh = Nat.add (Nat.sub (Nat.shiftLeft 1 75) 1)
      (Nat.shiftLeft (Nat.sub (Nat.mul (fastOnes 81 m.mBlk) (Nat.shiftLeft 1 73)) st.hiDiffW) 81) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   mkModS3BCtx21_refHi2Sh off nCol63 m len7s st⟩

theorem verifyModFromBank1042_sound {loBound : ℕ} {b : BucketCfg} {tileUnit : ℕ × ℕ} {dLogWord : ℕ} {ewinTiles : List ℕ}
    {chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))} {m : ModCfg21} {modGroups : List ℕ} {modSlots : List (ℕ × ℕ)}
    (hb : checkBucketMeta b = true)
    (hmicro : checkMicroFast (Nat.shiftLeft 1 113) b.unit b.loWord b.hiWord = true)
    (htile : tileUnit = atIndex b.unit 256)
    (htiles : checkTilesAt b.loWord b.hiWord tileUnit b.nMax b.b0 = true)
    (hdlog : checkDLogPack24 b.loWord tileUnit b.b0 b.nTilesDLog b.dMaxBatch dLogWord = true)
    (hewin : ewinTiles = buildTileWords b.loWord tileUnit b.winTileLo b.nTilesWin)
    (hchunks : ChunksEvalOk21Q
      (b.specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
      b.maxSpan (p72Of b.n72) (p72Log b.n72) b.loWord tileUnit b.dTile b.groups b.chunkMeta chunkBanksQ)
    (hPer : periodOK m.q m.base m.phiBase m.errNum = true)
    (hok : verifyModFromBank1042 loBound b dLogWord ewinTiles chunkBanksQ m modGroups modSlots = true) :
    ∀ a < m.q, a.Coprime m.q → ∀ n : ℕ, loBound < n → n < m.hiBound →
      |psi m.q a n - (n : ℝ) / m.q.totient| + (m.resv : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  subst htile
  unfold verifyModFromBank1042 at hok
  rw [forceRefZonesAcc_eq] at hok
  generalize hst_def : buildModRefZones1042 loBound b dLogWord ewinTiles m = st at hok
  by_cases hms : (verifyMod21Meta b m modGroups modSlots && st.ok) = true
  · simp only [hms, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bmor10797aEngine.forceListN_eq] at hok
    rcases (Bool.and_eq_true _ _).mp hms with ⟨hmeta, hst_ok⟩
    have hb' := hb; unfold checkBucketMeta at hb'
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, and_assoc] at hb'
    rcases hb' with ⟨_, hM_pos, hM_lt, hbM, _, hbd_16k, _, hdMax37, hdMax9409, hdl_bd,
      hoff_pos, hoff_le_bb, hoff_b0, hbb_nMax, hbb_eq, _, _, _, hoff_37, hbb_le, hbb_gt,
      hwin_lo, hwin_hi, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have hmeta' := hmeta; unfold verifyMod21Meta at hmeta'; dsimp only at hmeta'
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, nat_add_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, and_assoc] at hmeta'
    rcases hmeta' with ⟨hh_pos, hphi_ub, hv_d, hchkU, hmem_sp_b, hmod_slots_chk, hwb_ge, hwb_lt, hmBlk_pos,
      hwinLen_s0, hmBlk_kB, _, hwb2, hwb3, hwb4, hwb5, hwb6, hwb7, hsh7_le, hlen7_ge, hnCol63,
      hlen2_cap, hlen2_le, _, _, hs0_jMin, hjMin, hjLt, hchkZ, hjMax_ub, _,
      hj_b0, hj_nMax, hwin_tLo_le, hwin_tHi_lt, hep_ok, hden_ok⟩
    have hv_dims := validDimsB_sound m.dims hv_d
    obtain ⟨hu, hm, hp, hT1_sp⟩ := bucket_eval_T1_1042 hb hmicro htiles hchunks hmem_sp_b hmod_slots_chk hh_pos hv_dims hchkU
    have hdl_sound := checkDLogPack24_sound hM_pos hu hm b.b0 b.nTilesDLog b.dMaxBatch (by omega)
      (fun t ht1 ht2 => hp t ht1 (by omega)) dLogWord hdlog
    rcases hdl_sound with ⟨hdLen, hdGet⟩
    obtain ⟨E, hW, hWeq, hdiv, hden, hE0, hD⟩ := checkDensityCfgOfPeriod_sound hPer hden_ok
    obtain ⟨hq1, hwd, hW1, hep⟩ := checkEndpointCfg_sound hep_ok
    have hw1 : 1 < m.W := lt_of_lt_of_le (by decide : 1 < wheel) (Nat.le_of_dvd hW1 hW)
    have hoff_rng : b.b0 ≤ b.off / 256 ∧ b.off / 256 < b.b0 + b.nMax :=
      ⟨hoff_b0, lt_of_le_of_lt (Nat.div_le_div_right (by omega)) hbb_nMax⟩
    have hbb_rng : b.b0 ≤ b.bb / 256 ∧ b.bb / 256 < b.b0 + b.nMax ∧
        b.b0 ≤ (b.bb + 1) / 256 ∧ (b.bb + 1) / 256 < b.b0 + b.nMax :=
      ⟨by omega, by omega, by omega, hbb_nMax⟩
    have hlenB_pos : 0 < b.lenB := by
      have h37 := (fastEdge_le_index hM_pos hu hm (seedPow_covers hu)
        (by simpa [tileSize] using hp _ hoff_rng.1 hoff_rng.2) (by decide : 0 < 37)).mp hoff_37
      have hbb := fastEdge_le_index hM_pos hu hm (seedPow_covers hu)
        (by simpa [tileSize] using hp _ hbb_rng.2.2.1 hbb_rng.2.2.2) (by decide : 0 < 37)
      have h37_lt : 37 < fastEdge b.unit (atIndex (atIndex b.unit 256)) (b.bb + 1) :=
        lt_of_le_of_lt (by decide : 37 ≤ B0) hbb_gt
      by_contra hnot; have := hbb.mpr ((by omega : b.bb + 1 ≤ b.off).trans h37); omega
    have hphiQ : 2 * m.dims.prod * m.h = m.q.totient := by
      have hchk' := hchkU; unfold checkUnitTable at hchk'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk'
      have htot := hchk'.1.2; rw [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at htot
      calc 2 * m.dims.prod * m.h = m.dims.prod * (2 * m.h) := by ring
        _ = m.q.totient := htot
    obtain ⟨T2, T3, T4, T5, T6, T7, hT1_e, hT2_e, hT3_e, hT4_e, hT5_e, hT6_e, hT7_e,
      hT1_l, hT2_l, hT3_l, hT4_l, hT5_l, hT6_l, hT7_l, hloop⟩ :=
      conv_T2_T7_1042_sound hM_pos hu hm hp hoff_rng ⟨hbb_rng.2.2.1, hbb_rng.2.2.2⟩ hoff_pos hoff_37 hbb_gt hbb_eq
        hlenB_pos hq1 hv_dims hh_pos hchkU hphi_ub hmBlk_pos hwb2 hwb3 hwb4 hwb5 hwb6 hwb7 hsh7_le hlen7_ge hnCol63
        hlen2_cap hlen2_le hT1_sp.1 hT1_sp.2 hok
    let dLogList := unpack24Tree 14 dLogWord (b.dMaxBatch + 1) []
    rcases buildModRefZones1042_spec (st := st) hst_def.symm hst_ok with ⟨dCur, dLogs, rCur, hadv, hst_def'⟩
    obtain ⟨hd_eq, hdl_eq, hinv_36, hcor_36⟩ := advanceRegNat_sound hM_pos hW hdMax9409 dLogList hdLen hdGet 36 0 (dLogList.drop 1)
      RegNat.empty rCur dCur dLogs (by omega) rfl (RegNat.empty_inv _ _)
      (by rw [RegNat.empty_toReg]; exact Reg.empty_correct b.M m.W) hadv
    have hd36 : dCur = 36 := by omega
    subst hd36
    have hdl36 : dLogs = dLogList.drop (36 + 1) := by simpa using hdl_eq
    subst hdl36
    let nCol63 := (b.lenB.max (m.winBase - 2 * b.off + 3 * m.mBlk) + 2) / 3
    have hdm : b.lenB.max (m.winBase - 2 * b.off + 3 * m.mBlk) ≤ 3 * nCol63 := by dsimp [nCol63]; omega
    have hlenB_c : b.lenB ≤ 3 * nCol63 := (Nat.le_max_left _ _).trans hdm
    have hlen2_c : m.winBase - 2 * b.off + 3 * m.mBlk ≤ 3 * nCol63 := (Nat.le_max_right _ _).trans hdm
    have hmBlk_lt18 : m.mBlk < 2 ^ 18 := by omega
    have hp2_c : m.winBase - 2 * b.off ≤ 3 * nCol63 := by omega
    have hp3_c : m.winBase - 3 * b.off ≤ 3 * nCol63 := by omega
    have hp4_c : m.winBase - 4 * b.off ≤ 3 * nCol63 := by omega
    have hp5_c : m.winBase - 5 * b.off ≤ 3 * nCol63 := by omega
    have hp6_c : m.winBase - 6 * b.off ≤ 3 * nCol63 := by omega
    let len7s := 3 * m.mBlk - (7 * b.off - m.winBase) - 7
    let ctx := mkModS3BCtx21 b.off nCol63 m len7s st
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29⟩ :=
      mkModS3BCtx21_specs b.off nCol63 m len7s st
    exact between_of_s3_zones_1042_sound (loBound := loBound) (resv := m.resv) (zones := m.zones)
      (fuel := 20) (phiQ := 2 * m.dims.prod * m.h)
      (dDen := 420 * b.M * F * m.wd) (fWd := F * m.wd) (c420phi := 420 * phiWheel)
      (c420FphiB := 420 * F * phiWheel * B0)
      hM_pos hM_lt hbM hu hm hp hoff_rng hoff_pos hoff_37 hbb_rng hbb_le hbb_gt hbb_eq
      hwb_ge hwb_lt hmBlk_pos hmBlk_lt18 hmBlk_kB hnCol63 hlenB_c hwd hW hWeq hw1 hq1 hdiv hphiQ rfl rfl rfl rfl hdMax9409
      hden hep hE0 (by positivity) hD (hbM.trans ((Nat.le_succ b.bb).trans hwb_ge)) hjMin hjLt hchkZ
      hs0_jMin hwinLen_s0 hjMax_ub
      (fun j hj1 hj2 =>
        ⟨le_trans hj_b0 (Nat.div_le_div_right ((Nat.sub_le m.jMin _).trans hj1)),
         lt_of_le_of_lt (Nat.div_le_div_right (hj2.trans (Nat.le_add_right m.jMax _))) hj_nMax⟩)
      hwin_lo hwin_hi hbd_16k hwin_tLo_le hwin_tHi_lt
      m.dims hv_dims m.h m.genVals hh_pos hchkU ctx
      c1 c2 c3 c4 c5 c6 c7 c8 c9 hwb2 hwb3 hwb4 hwb5 hwb6 hwb7
      (by rw [c4]) (by rw [c5]) (by rw [c6]) (by rw [c7]) (by rw [c8])
      (by rw [c9]; exact Nat.add_sub_of_le hsh7_le) (Nat.sub_add_cancel hlen7_ge)
      (c4.symm ▸ hp2_c) (c5.symm ▸ hp3_c) (c6.symm ▸ hp4_c) (c7.symm ▸ hp5_c) (c8.symm ▸ hp6_c)
      c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 hphi_ub
      ewinTiles dLogList hewin hdLen hdGet 36 rCur hinv_36 hcor_36 (Nat.le_of_succ_le hdMax37)
      (by decide : 2 ^ 19 ≤ 2 ^ 20) st hst_def' hst_ok c28 c29
      _ T2 T3 T4 T5 T6 T7 hT1_sp.1 hT1_e hT2_e hT3_e hT4_e hT5_e hT6_e hT7_e
      hT1_l hT2_l hT3_l hT4_l hT5_l hT6_l hT7_l hloop
  · simp only [hms, Bool.not_false, ↓reduceIte] at hok; cases hok

theorem loopS3B21_of_chunk (ctx : S3BCtx21) :
    ∀ k salt T1 T2 T3 T4 T5 T6 T7,
      loopS3B21Chunk ctx salt k T1 T2 T3 T4 T5 T6 T7 = true →
      loopS3B21 ctx (salt + k) (T1.drop k) (T2.drop k) (T3.drop k) (T4.drop k) (T5.drop k) (T6.drop k) (T7.drop k) = true →
      loopS3B21 ctx salt T1 T2 T3 T4 T5 T6 T7 = true
  | 0, _, _, _, _, _, _, _, _, _, hR => by simpa using hR
  | k + 1, salt, _ :: r1, _ :: r2, _ :: r3, _ :: r4, _ :: r5, _ :: r6, _ :: r7, hL, hR => by
    unfold loopS3B21Chunk at hL
    rw [Bmor10797aEngine.forceN_eq, Bool.and_eq_true] at hL
    unfold loopS3B21
    rw [Bmor10797aEngine.forceN_eq, Bool.and_eq_true]
    refine ⟨hL.1, loopS3B21_of_chunk ctx k (Nat.add salt 1) r1 r2 r3 r4 r5 r6 r7 hL.2 ?_⟩
    have hs : Nat.add salt 1 + k = salt + (k + 1) := by change (salt + 1) + k = salt + (k + 1); omega
    rw [hs]
    simpa only [List.drop_succ_cons] using hR
  | _ + 1, _, [], _, _, _, _, _, _, hL, _ => by simp [loopS3B21Chunk] at hL
  | _ + 1, _, _ :: _, [], _, _, _, _, _, hL, _ => by simp [loopS3B21Chunk] at hL
  | _ + 1, _, _ :: _, _ :: _, [], _, _, _, _, hL, _ => by simp [loopS3B21Chunk] at hL
  | _ + 1, _, _ :: _, _ :: _, _ :: _, [], _, _, _, hL, _ => by simp [loopS3B21Chunk] at hL
  | _ + 1, _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, hL, _ => by simp [loopS3B21Chunk] at hL
  | _ + 1, _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, hL, _ => by simp [loopS3B21Chunk] at hL
  | _ + 1, _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], hL, _ => by simp [loopS3B21Chunk] at hL

theorem loopS3B21_step (ctx : S3BCtx21) (salt off k : ℕ) (T1 T2 T3 T4 T5 T6 T7 : List ℕ)
    (hL : loopS3B21Chunk ctx salt k (T1.drop off) (T2.drop off) (T3.drop off) (T4.drop off) (T5.drop off) (T6.drop off) (T7.drop off) = true)
    (hR : loopS3B21 ctx (salt + k) (T1.drop (off + k)) (T2.drop (off + k)) (T3.drop (off + k)) (T4.drop (off + k)) (T5.drop (off + k)) (T6.drop (off + k)) (T7.drop (off + k)) = true) :
    loopS3B21 ctx salt (T1.drop off) (T2.drop off) (T3.drop off) (T4.drop off) (T5.drop off) (T6.drop off) (T7.drop off) = true := by
  apply loopS3B21_of_chunk ctx k salt _ _ _ _ _ _ _ hL
  simpa only [List.drop_drop, Nat.add_comm k off] using hR

theorem verifyModStaged1042_sound {loBound : ℕ} {b : BucketCfg} {tileUnit : ℕ × ℕ} {dLogWord : ℕ} {ewinTiles : List ℕ}
    {chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))} {m : ModCfg21} {modGroups : List ℕ} {modSlots : List (ℕ × ℕ)}
    {T1 T2 T3 T4 T5 T6 T7 : List ℕ}
    (hb : checkBucketMeta b = true)
    (hmicro : checkMicroFast (Nat.shiftLeft 1 113) b.unit b.loWord b.hiWord = true)
    (htile : tileUnit = atIndex b.unit 256)
    (htiles : checkTilesAt b.loWord b.hiWord tileUnit b.nMax b.b0 = true)
    (hdlog : checkDLogPack24 b.loWord tileUnit b.b0 b.nTilesDLog b.dMaxBatch dLogWord = true)
    (hewin : ewinTiles = buildTileWords b.loWord tileUnit b.winTileLo b.nTilesWin)
    (hchunks : ChunksEvalOk21Q
      (b.specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
      b.maxSpan (p72Of b.n72) (p72Log b.n72) b.loWord tileUnit b.dTile b.groups b.chunkMeta chunkBanksQ)
    (hPer : periodOK m.q m.base m.phiBase m.errNum = true)
    (hT1 : T1 = unpackModT1From21Q b.dTile b.skip0 b.lenB (b.chunkMeta.map Prod.snd) chunkBanksQ modGroups modSlots)
    (hT2 : let len2 := Nat.add (Nat.sub m.winBase (Nat.mul 2 b.off)) (Nat.mul 3 m.mBlk)
           let l1_2 := Nat.min b.lenB len2
           T2 = runSq21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21 l1_2 T1))
    (hT3 : let len3 := Nat.add (Nat.sub m.winBase (Nat.mul 3 b.off)) (Nat.mul 3 m.mBlk)
           let l1_3 := Nat.min b.lenB len3
           T3 = runCyc21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21 len3 T2) (truncVec21 l1_3 T1))
    (hT4 : let len4 := Nat.add (Nat.sub m.winBase (Nat.mul 4 b.off)) (Nat.mul 3 m.mBlk)
           T4 = runSq21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21 len4 T2))
    (hT5 : let len5 := Nat.add (Nat.sub m.winBase (Nat.mul 5 b.off)) (Nat.mul 3 m.mBlk)
           let l1_5 := Nat.min b.lenB len5
           T5 = runCyc21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21 len5 T4) (truncVec21 l1_5 T1))
    (hT6 : let len6 := Nat.add (Nat.sub m.winBase (Nat.mul 6 b.off)) (Nat.mul 3 m.mBlk)
           T6 = runSq21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21 len6 T3))
    (hT7 : let len7 := Nat.sub (Nat.mul 3 m.mBlk) (Nat.sub (Nat.mul 7 b.off) m.winBase)
           let l1_7 := Nat.min b.lenB len7
           T7 = runCyc21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21 len7 T6) (truncVec21 l1_7 T1))
    (hok : verifyModStaged1042 loBound b dLogWord ewinTiles m modGroups modSlots T1 T2 T3 T4 T5 T6 T7 = true) :
    ∀ a < m.q, a.Coprime m.q → ∀ n : ℕ, loBound < n → n < m.hiBound →
      |psi m.q a n - (n : ℝ) / m.q.totient| + (m.resv : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hok' : verifyModFromBank1042 loBound b dLogWord ewinTiles chunkBanksQ m modGroups modSlots = true := by
    unfold verifyModFromBank1042
    unfold verifyModStaged1042 at hok
    simp only [forceRefZonesAcc_eq, Bmor10797aEngine.forceListN_eq] at hok ⊢
    rw [← hT1]
    split at hok
    · cases hok
    · rename_i hneg
      rw [if_neg hneg]
      unfold verifyModCore21_1042
      unfold verifyModCore21_1042_staged verifyModCore21_1042_hdr at hok
      dsimp only at hT2 hT3 hT4 hT5 hT6 hT7 hok ⊢
      simp only [fBeq_eq, Bmor10797aEngine.forceListN_eq, forceS3BCtx21_eq] at hok ⊢
      rw [← hT2, ← hT3, ← hT4, ← hT5, ← hT6, ← hT7]
      simpa only [Bool.and_assoc] using hok
  exact verifyModFromBank1042_sound hb hmicro htile htiles hdlog hewin hchunks hPer hok'

theorem verifyModStaged1042_split_sound {loBound : ℕ} {b : BucketCfg} {tileUnit : ℕ × ℕ} {dLogWord : ℕ} {ewinTiles : List ℕ}
    {chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))} {m : ModCfg21} {modGroups : List ℕ} {modSlots : List (ℕ × ℕ)}
    {st : RefZonesAcc} {ctx : S3BCtx21} {T1 T2 T3 T4 T5 T6 T7 : List ℕ}
    (hb : checkBucketMeta b = true)
    (hmicro : checkMicroFast (Nat.shiftLeft 1 113) b.unit b.loWord b.hiWord = true)
    (htile : tileUnit = atIndex b.unit 256)
    (htiles : checkTilesAt b.loWord b.hiWord tileUnit b.nMax b.b0 = true)
    (hdlog : checkDLogPack24 b.loWord tileUnit b.b0 b.nTilesDLog b.dMaxBatch dLogWord = true)
    (hewin : ewinTiles = buildTileWords b.loWord tileUnit b.winTileLo b.nTilesWin)
    (hchunks : ChunksEvalOk21Q
      (b.specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
      b.maxSpan (p72Of b.n72) (p72Log b.n72) b.loWord tileUnit b.dTile b.groups b.chunkMeta chunkBanksQ)
    (hPer : periodOK m.q m.base m.phiBase m.errNum = true)
    (hT1 : T1 = unpackModT1From21Q b.dTile b.skip0 b.lenB (b.chunkMeta.map Prod.snd) chunkBanksQ modGroups modSlots)
    (hT2 : let len2 := Nat.add (Nat.sub m.winBase (Nat.mul 2 b.off)) (Nat.mul 3 m.mBlk)
           let l1_2 := Nat.min b.lenB len2
           T2 = runSq21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21 l1_2 T1))
    (hT3 : let len3 := Nat.add (Nat.sub m.winBase (Nat.mul 3 b.off)) (Nat.mul 3 m.mBlk)
           let l1_3 := Nat.min b.lenB len3
           T3 = runCyc21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21 len3 T2) (truncVec21 l1_3 T1))
    (hT4 : let len4 := Nat.add (Nat.sub m.winBase (Nat.mul 4 b.off)) (Nat.mul 3 m.mBlk)
           T4 = runSq21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21 len4 T2))
    (hT5 : let len5 := Nat.add (Nat.sub m.winBase (Nat.mul 5 b.off)) (Nat.mul 3 m.mBlk)
           let l1_5 := Nat.min b.lenB len5
           T5 = runCyc21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21 len5 T4) (truncVec21 l1_5 T1))
    (hT6 : let len6 := Nat.add (Nat.sub m.winBase (Nat.mul 6 b.off)) (Nat.mul 3 m.mBlk)
           T6 = runSq21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21 len6 T3))
    (hT7 : let len7 := Nat.sub (Nat.mul 3 m.mBlk) (Nat.sub (Nat.mul 7 b.off) m.winBase)
           let l1_7 := Nat.min b.lenB len7
           T7 = runCyc21 m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21 len7 T6) (truncVec21 l1_7 T1))
    (hst : st = buildModRefZones1042 loBound b dLogWord ewinTiles m)
    (hmeta : (verifyMod21Meta b m modGroups modSlots && st.ok) = true)
    (hhdr : verifyModCore21_1042_hdr b m T1 T2 T3 T4 T5 T6 T7 = true)
    (hctx : let len2 := Nat.add (Nat.sub m.winBase (Nat.mul 2 b.off)) (Nat.mul 3 m.mBlk)
            let len7s := Nat.sub (Nat.sub (Nat.mul 3 m.mBlk) (Nat.sub (Nat.mul 7 b.off) m.winBase)) 7
            let nCol63 := Nat.div (Nat.add (Nat.max b.lenB len2) 2) 3
            ctx = mkModS3BCtx21 b.off nCol63 m len7s st)
    (hloop : loopS3B21 ctx 1 T1 T2 T3 T4 T5 T6 T7 = true) :
    ∀ a < m.q, a.Coprime m.q → ∀ n : ℕ, loBound < n → n < m.hiBound →
      |psi m.q a n - (n : ℝ) / m.q.totient| + (m.resv : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  have hok : verifyModStaged1042 loBound b dLogWord ewinTiles m modGroups modSlots T1 T2 T3 T4 T5 T6 T7 = true := by
    unfold verifyModStaged1042
    rw [forceRefZonesAcc_eq, ← hst, hmeta]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold verifyModCore21_1042_staged
    dsimp only at hctx ⊢
    rw [forceS3BCtx21_eq, ← hctx, hhdr, hloop]
    rfl
  exact verifyModStaged1042_sound hb hmicro htile htiles hdlog hewin hchunks hPer hT1 hT2 hT3 hT4 hT5 hT6 hT7 hok

private lemma v4_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma v4_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma v4_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma v4_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

private theorem extractChunkGroupRows_eq (rowBase : ℕ) (modGroups : List ℕ) :
    ∀ (ps : List ℕ) (bks : List (List (ℕ × ℕ × ℕ × ℕ))),
      extractChunkGroupRows rowBase modGroups ps bks =
        (ps.zip bks).map fun (nP, bkQ) =>
          (Nat.mul nP rowBase, modGroups.map fun gIdx => bkQ.getD gIdx (0, 0, 0, 0))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | nP :: ps, bkQ :: bks => by
    unfold extractChunkGroupRows
    rw [fBeq_eq, forceQuadListF_eq, extractChunkGroupRows_eq rowBase modGroups ps bks]
    rfl

private theorem unpackSlotsForced_eq (mask6_21 : ℕ) (quads : List (ℕ × ℕ × ℕ × ℕ)) :
    ∀ slots : List (ℕ × ℕ),
      unpackSlotsForced mask6_21 quads slots =
        slots.map fun (locG, sIdx) => unpackSlotFromQuad21 mask6_21 quads locG sIdx
  | [] => rfl
  | (locG, sIdx) :: rest => by
    unfold unpackSlotsForced
    rw [fBeq_eq, unpackSlotsForced_eq mask6_21 quads rest]
    rfl

private theorem unpackModT1Turbo_eq (dTile skip0 lenB : ℕ) (chunkPages : List ℕ)
    (chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))) (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) :
    unpackModT1Turbo dTile skip0 lenB chunkPages chunkBanksQ modGroups modSlots =
      unpackModT1From21Q dTile skip0 lenB chunkPages chunkBanksQ modGroups modSlots := by
  unfold unpackModT1Turbo unpackModT1From21Q
  have hpSub : Bool.rec (Nat.add (Nat.log2 (Nat.sub lenB 1)) 1) 1 (Nat.ble lenB 1) =
      (if Nat.ble lenB 1 then 1 else Nat.add (Nat.log2 (Nat.sub lenB 1)) 1) := by
    cases Nat.ble lenB 1 <;> rfl
  rw [hpSub]
  simp only [fBeq_eq, forceQuadListF_eq, unpackSlotsForced_eq, extractChunkGroupRows_eq]
  have hquads :
      ((List.range modGroups.length).map fun locG =>
        (mergeOneQuadFromRows skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1)
          ((chunkPages.zip chunkBanksQ).map fun (nP, bkQ) =>
            (Nat.mul nP (Nat.shiftLeft 1 (Nat.add 8 dTile)),
             modGroups.map fun gIdx => bkQ.getD gIdx (0, 0, 0, 0))) locG 0,
         mergeOneQuadFromRows skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1)
          ((chunkPages.zip chunkBanksQ).map fun (nP, bkQ) =>
            (Nat.mul nP (Nat.shiftLeft 1 (Nat.add 8 dTile)),
             modGroups.map fun gIdx => bkQ.getD gIdx (0, 0, 0, 0))) locG 1,
         mergeOneQuadFromRows skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1)
          ((chunkPages.zip chunkBanksQ).map fun (nP, bkQ) =>
            (Nat.mul nP (Nat.shiftLeft 1 (Nat.add 8 dTile)),
             modGroups.map fun gIdx => bkQ.getD gIdx (0, 0, 0, 0))) locG 2,
         mergeOneQuadFromRows skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1)
          ((chunkPages.zip chunkBanksQ).map fun (nP, bkQ) =>
            (Nat.mul nP (Nat.shiftLeft 1 (Nat.add 8 dTile)),
             modGroups.map fun gIdx => bkQ.getD gIdx (0, 0, 0, 0))) locG 3)) =
      (modGroups.map fun gIdx =>
        (mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1)
          (Nat.shiftLeft 1 (Nat.add 8 dTile)) chunkPages chunkBanksQ gIdx 0,
         mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1)
          (Nat.shiftLeft 1 (Nat.add 8 dTile)) chunkPages chunkBanksQ gIdx 1,
         mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1)
          (Nat.shiftLeft 1 (Nat.add 8 dTile)) chunkPages chunkBanksQ gIdx 2,
         mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1)
          (Nat.shiftLeft 1 (Nat.add 8 dTile)) chunkPages chunkBanksQ gIdx 3)) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      have hOne : ∀ q3 : ℕ,
          mergeOneQuadFromRows skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1)
            ((chunkPages.zip chunkBanksQ).map fun (nP, bkQ) =>
              (Nat.mul nP (Nat.shiftLeft 1 (Nat.add 8 dTile)),
               modGroups.map fun gIdx => bkQ.getD gIdx (0, 0, 0, 0))) i q3 =
          mergeOneQuadSlice21 skip0 (Nat.sub (Nat.shiftLeft 1 (Nat.mul 21 lenB)) 1)
            (Nat.shiftLeft 1 (Nat.add 8 dTile)) chunkPages chunkBanksQ (modGroups[i]'(by simpa using hi1)) q3 := by
        intro q3
        unfold mergeOneQuadFromRows mergeOneQuadSlice21
        simp only [fBeq_eq, List.map_map]
        congr 4
        funext p
        rcases p with ⟨nP, bkQ⟩
        have hi_mg : i < modGroups.length := by simpa using hi1
        simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi_mg]
      rw [hOne 0, hOne 1, hOne 2, hOne 3]
  rw [hquads]

private theorem getD_map_unpack (mask18 : ℕ) (tbl21 : List (ℕ × ℕ × ℕ)) (bk : List ℕ) (gIdx : ℕ) :
    (bk.map (unpackGroupQuads21Fast mask18 tbl21)).getD gIdx (0, 0, 0, 0) =
      unpackGroupQuads21Fast mask18 tbl21 (bk.getD gIdx 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bk[gIdx]? with
  | none => rfl
  | some w => rfl

private theorem extractChunkGroupRows72_eq (rowBase mask18 : ℕ) (tbl21 : List (ℕ × ℕ × ℕ)) (modGroups : List ℕ) :
    ∀ (ps : List ℕ) (bks72 : List (List ℕ)),
      extractChunkGroupRows72 rowBase mask18 tbl21 modGroups ps bks72 =
        extractChunkGroupRows rowBase modGroups ps (bks72.map fun bk => bk.map (unpackGroupQuads21Fast mask18 tbl21))
  | [], _ => rfl
  | _ :: _, [] => rfl
  | nP :: ps, bk :: bks => by
    unfold extractChunkGroupRows72 extractChunkGroupRows
    simp only [fBeq_eq, forceQuadListF_eq, extractChunkGroupRows72_eq rowBase mask18 tbl21 modGroups ps bks]
    congr 2; apply List.map_congr_left; intro gIdx _; exact (getD_map_unpack mask18 tbl21 bk gIdx).symm

theorem unpackModT1Turbo72_eq (dTile skip0 lenB : ℕ) (chunkPages : List ℕ)
    (chunkBanks72 : List (List ℕ)) (modGroups : List ℕ) (modSlots : List (ℕ × ℕ)) :
    unpackModT1Turbo72 dTile skip0 lenB chunkPages chunkBanks72 modGroups modSlots =
      unpackModT1From21Q dTile skip0 lenB chunkPages (unpackChunkBanks72To21Q dTile chunkBanks72) modGroups modSlots := by
  rw [← unpackModT1Turbo_eq]
  unfold unpackModT1Turbo72 unpackModT1Turbo unpackChunkBanks72To21Q
  simp only [fBeq_eq, forceTables_eq, forceQuadListF_eq, extractChunkGroupRows72_eq]

private theorem fastOnes_mul_shr (W a b c : ℕ) (_hW : 0 < W) (hc : c < 2 ^ W) (hle : b ≤ a) :
    Nat.shiftRight (Nat.mul (fastOnes W a) c) (Nat.mul W (Nat.sub a b)) =
      Nat.mul (fastOnes W b) c := by
  have hw_eq : ∀ n, Nat.mul (fastOnes W n) c = word (2 ^ W) n (fun _ => c) := fun n => by
    change fastOnes W n * c = _
    rw [fastOnes_eq]
    simp only [word, Finset.sum_mul, one_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ c
  rw [hw_eq a, hw_eq b]
  change (word (2 ^ W) a (fun _ => c)) >>> (W * (a - b)) = _
  rw [Nat.shiftRight_eq_div_pow]
  have hsp : word (2 ^ W) a (fun _ => c) =
      word (2 ^ W) (a - b) (fun _ => c) + 2 ^ (W * (a - b)) * word (2 ^ W) b (fun _ => c) := by
    conv_lhs => rw [show a = (a - b) + b by omega]
    rw [word_split (2 ^ W) (a - b) b (fun _ => c), ← pow_mul]
  have hlt : word (2 ^ W) (a - b) (fun _ => c) < 2 ^ (W * (a - b)) := by
    rw [pow_mul]
    exact word_bound (2 ^ W) (a - b) (fun _ => c) (Nat.two_pow_pos W) (fun _ _ => hc)
  rw [hsp, mul_comm (2 ^ (W * (a - b))), Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hlt, zero_add]

private theorem sSigned_eq {A : Type} (x : SignedNat) (f : SignedNat → A) :
    sSigned x f = f x := by
  rcases x with ⟨neg, mag⟩
  unfold sSigned
  dsimp only
  rw [Bmor10797aConv.strictN_eq]
  cases neg <;> rfl

private theorem sTree_eq {A : Type} (t : STree) (k : STree → A) :
    sTree t k = k t := by
  induction t generalizing k with
  | leaf x => unfold sTree; exact sSigned_eq x _
  | n2 a0 a1 ih0 ih1 => unfold sTree; rw [ih0]; simp only [ih1]
  | n3 a0 a1 a2 ih0 ih1 ih2 => unfold sTree; rw [ih0]; simp only [ih1, ih2]
  | n4 a0 a1 a2 a3 ih0 ih1 ih2 ih3 => unfold sTree; rw [ih0]; simp only [ih1, ih2, ih3]

private theorem normSH_eq (neg : Bool) (mag : ℕ) : normSH neg mag = normS neg mag := by
  unfold normSH normS
  cases Nat.beq mag 0 <;> rfl

private theorem negSH_eq (x : SignedNat) : negSH x = negS x := by
  unfold negSH negS
  cases Nat.beq x.mag 0 <;> rfl

private theorem addSH_eq (a b : SignedNat) : addSH a b = addS a b := by
  unfold addSH addS
  simp only [Bmor10797aConv.forceN_eq, normSH_eq]
  cases (a.neg == b.neg)
  · cases Nat.ble b.mag a.mag <;> rfl
  · rfl

private theorem subSH_eq (a b : SignedNat) : subSH a b = subS a b := by
  unfold subSH subS
  rw [addSH_eq, negSH_eq]

private theorem mulSH_eq (a b : SignedNat) : mulSH a b = mulS a b := by
  unfold mulSH mulS
  rw [Bmor10797aConv.forceN_eq]
  dsimp only
  cases Nat.beq (Nat.mul a.mag b.mag) 0 <;> rfl

private theorem div2SH_eq (a : SignedNat) : div2SH a = div2S a := by
  unfold div2SH div2S
  rw [Bmor10797aConv.forceN_eq, normSH_eq]

private theorem div3SH_eq (a : SignedNat) : div3SH a = div3S a := by
  unfold div3SH div3S
  rw [Bmor10797aConv.forceN_eq, normSH_eq]

private theorem addTH_eq (a b : STree) : addTH a b = addT a b := by
  induction a generalizing b with
  | leaf x => cases b <;> simp [addTH, addT, addSH_eq]
  | n2 a0 a1 ih0 ih1 => cases b <;> simp [addTH, addT, ih0, ih1]
  | n3 a0 a1 a2 ih0 ih1 ih2 => cases b <;> simp [addTH, addT, ih0, ih1, ih2]
  | n4 a0 a1 a2 a3 ih0 ih1 ih2 ih3 => cases b <;> simp [addTH, addT, ih0, ih1, ih2, ih3]

private theorem subTH_eq (a b : STree) : subTH a b = subT a b := by
  induction a generalizing b with
  | leaf x => cases b <;> simp [subTH, subT, subSH_eq]
  | n2 a0 a1 ih0 ih1 => cases b <;> simp [subTH, subT, ih0, ih1]
  | n3 a0 a1 a2 ih0 ih1 ih2 => cases b <;> simp [subTH, subT, ih0, ih1, ih2]
  | n4 a0 a1 a2 a3 ih0 ih1 ih2 ih3 => cases b <;> simp [subTH, subT, ih0, ih1, ih2, ih3]

private theorem div2TH_eq (a : STree) : div2TH a = div2T a := by
  induction a with
  | leaf x => simp [div2TH, div2T, div2SH_eq]
  | n2 a0 a1 ih0 ih1 => simp [div2TH, div2T, ih0, ih1]
  | n3 a0 a1 a2 ih0 ih1 ih2 => simp [div2TH, div2T, ih0, ih1, ih2]
  | n4 a0 a1 a2 a3 ih0 ih1 ih2 ih3 => simp [div2TH, div2T, ih0, ih1, ih2, ih3]

private theorem div3TH_eq (a : STree) : div3TH a = div3T a := by
  induction a with
  | leaf x => simp [div3TH, div3T, div3SH_eq]
  | n2 a0 a1 ih0 ih1 => simp [div3TH, div3T, ih0, ih1]
  | n3 a0 a1 a2 ih0 ih1 ih2 => simp [div3TH, div3T, ih0, ih1, ih2]
  | n4 a0 a1 a2 a3 ih0 ih1 ih2 ih3 => simp [div3TH, div3T, ih0, ih1, ih2, ih3]

private theorem mulTH_eq : ∀ (ds : List ℕ) (a b : STree), mulTH ds a b = mulT ds a b
  | [], .leaf a, .leaf b => by unfold mulTH mulT; rw [sSigned_eq, mulSH_eq]
  | [], .leaf _, .n2 _ _ => rfl
  | [], .leaf _, .n3 _ _ _ => rfl
  | [], .leaf _, .n4 _ _ _ _ => rfl
  | [], .n2 _ _, _ => rfl
  | [], .n3 _ _ _, _ => rfl
  | [], .n4 _ _ _ _, _ => rfl
  | 2 :: ds, .n2 a0 a1, .n2 b0 b1 => by
    unfold mulTH mulT
    simp only [sTree_eq, forceT_eq, addTH_eq, subTH_eq, div2TH_eq, mulTH_eq ds]
  | 2 :: _, .n2 _ _, .leaf _ => rfl
  | 2 :: _, .n2 _ _, .n3 _ _ _ => rfl
  | 2 :: _, .n2 _ _, .n4 _ _ _ _ => rfl
  | 2 :: _, .leaf _, _ => rfl
  | 2 :: _, .n3 _ _ _, _ => rfl
  | 2 :: _, .n4 _ _ _ _, _ => rfl
  | 3 :: ds, .n3 a0 a1 a2, .n3 b0 b1 b2 => by
    unfold mulTH mulT
    simp only [sTree_eq, forceT_eq, addTH_eq, subTH_eq, div3TH_eq, mulTH_eq ds]
  | 3 :: _, .n3 _ _ _, .leaf _ => rfl
  | 3 :: _, .n3 _ _ _, .n2 _ _ => rfl
  | 3 :: _, .n3 _ _ _, .n4 _ _ _ _ => rfl
  | 3 :: _, .leaf _, _ => rfl
  | 3 :: _, .n2 _ _, _ => rfl
  | 3 :: _, .n4 _ _ _ _, _ => rfl
  | 4 :: ds, .n4 a0 a1 a2 a3, .n4 b0 b1 b2 b3 => by
    unfold mulTH mulT
    simp only [sTree_eq, forceT_eq, addTH_eq, subTH_eq, div2TH_eq, mulTH_eq ds]
  | 4 :: _, .n4 _ _ _ _, .leaf _ => rfl
  | 4 :: _, .n4 _ _ _ _, .n2 _ _ => rfl
  | 4 :: _, .n4 _ _ _ _, .n3 _ _ _ => rfl
  | 4 :: _, .leaf _, _ => rfl
  | 4 :: _, .n2 _ _, _ => rfl
  | 4 :: _, .n3 _ _ _, _ => rfl
  | 0 :: _, _, _ => rfl
  | 1 :: _, _, _ => rfl
  | (_ + 5) :: _, _, _ => rfl

private theorem sqTH_eq : ∀ (ds : List ℕ) (a : STree), sqTH ds a = sqT ds a
  | [], .leaf a => by unfold sqTH sqT; rw [sSigned_eq, mulSH_eq]
  | [], .n2 _ _ => rfl
  | [], .n3 _ _ _ => rfl
  | [], .n4 _ _ _ _ => rfl
  | 2 :: ds, .n2 a0 a1 => by
    unfold sqTH sqT
    simp only [sTree_eq, forceT_eq, addTH_eq, subTH_eq, div2TH_eq, sqTH_eq ds]
  | 2 :: _, .leaf _ => rfl
  | 2 :: _, .n3 _ _ _ => rfl
  | 2 :: _, .n4 _ _ _ _ => rfl
  | 3 :: ds, .n3 a0 a1 a2 => by
    unfold sqTH sqT
    simp only [sTree_eq, forceT_eq, addTH_eq, subTH_eq, div3TH_eq, sqTH_eq ds]
  | 3 :: _, .leaf _ => rfl
  | 3 :: _, .n2 _ _ => rfl
  | 3 :: _, .n4 _ _ _ _ => rfl
  | 4 :: ds, .n4 a0 a1 a2 a3 => by
    unfold sqTH sqT
    simp only [sTree_eq, forceT_eq, addTH_eq, subTH_eq, div2TH_eq, sqTH_eq ds]
  | 4 :: _, .leaf _ => rfl
  | 4 :: _, .n2 _ _ => rfl
  | 4 :: _, .n3 _ _ _ => rfl
  | 0 :: _, _ => rfl
  | 1 :: _, _ => rfl
  | (_ + 5) :: _, _ => rfl

private theorem joinBlocksH_eq (S : ℕ) : ∀ fuel xs, joinBlocksH S fuel xs = joinBlocksAux S fuel xs
  | 0, _ => rfl
  | fuel + 1, xs => by
    unfold joinBlocksH joinBlocksAux
    by_cases h : xs.length ≤ 1
    · have hb : Nat.ble xs.length 1 = true := Nat.ble_eq.mpr h
      simp [h, hb]
    · have hb : Nat.ble xs.length 1 = false := Bool.eq_false_iff.mpr (fun hc => h (Nat.ble_eq.mp hc))
      simp [h, hb, Bmor10797aConv.forceN_eq, joinBlocksH_eq S fuel]

private theorem buildSTreeH_eq (S : ℕ) : ∀ (ds : List ℕ) (xs : List (List ℕ)),
    buildSTreeH S ds xs = buildSTree S ds xs
  | [], [] => rfl
  | [], [x] => by
    unfold buildSTreeH buildSTree joinBlocks
    dsimp only
    rw [Bmor10797aConv.strictN_eq, joinBlocksH_eq]
  | [], _ :: _ :: _ => rfl
  | 2 :: ds, xs => by unfold buildSTreeH buildSTree; simp only [buildSTreeH_eq S ds]
  | 3 :: ds, xs => by unfold buildSTreeH buildSTree; simp only [buildSTreeH_eq S ds]
  | 4 :: ds, xs => by unfold buildSTreeH buildSTree; simp only [buildSTreeH_eq S ds]
  | 0 :: _, _ => rfl
  | 1 :: _, _ => rfl
  | (_ + 5) :: _, _ => rfl

private theorem extractTreeH_eq (S nMask : ℕ) :
    ∀ fuel word cnt, extractTreeH S nMask fuel word cnt = extractXTreeAux S nMask fuel word cnt
  | 0, _, _ => rfl
  | fuel + 1, word, cnt => by
    unfold extractTreeH extractXTreeAux
    cases hc0 : Nat.beq cnt 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hc1 : Nat.beq cnt 1
      · simp only [Bool.false_eq_true, ↓reduceIte, Bmor10797aConv.strictN_eq, Bmor10797aConv.forceN_eq, extractTreeH_eq S nMask fuel]
      · simp only [↓reduceIte, Bmor10797aConv.strictN_eq]
    · simp only [↓reduceIte]

private theorem unpackCycListH_eq (S nMask h : ℕ) : ∀ ws : List ℕ,
    unpackCycListH S nMask h (Nat.add (Nat.log2 h) 2) ws = unpackCycList S nMask h ws
  | [] => rfl
  | w :: ws => by
    unfold unpackCycListH unpackCycList extractXTree
    rw [Bmor10797aConv.strictN_eq, extractTreeH_eq, unpackCycListH_eq S nMask h ws]

private theorem runSq21H_eq (dims : List ℕ) (h S lenOut : ℕ) (vL : List ℕ) :
    runSq21H dims h S lenOut vL = runSq21 dims h S lenOut vL := by
  unfold runSq21H runSq21 runStepSq
  simp only [forceT_eq, Bmor10797aConv.forceN_eq, Bmor10797aConv.forceListN_eq,
    buildSTreeH_eq, sqTH_eq, unpackCycListH_eq]

private theorem runCyc21H_eq (dims : List ℕ) (h S lenOut : ℕ) (vL vR : List ℕ) :
    runCyc21H dims h S lenOut vL vR = runCyc21 dims h S lenOut vL vR := by
  unfold runCyc21H runCyc21 runStep
  simp only [forceT_eq, Bmor10797aConv.forceN_eq, Bmor10797aConv.forceListN_eq,
    buildSTreeH_eq, mulTH_eq, unpackCycListH_eq]

private theorem truncVec21_rec_eq (m : ℕ) :
    ∀ xs : List ℕ,
      @List.rec ℕ (fun _ => List ℕ) [] (fun x _ ih =>
        fBeq (Nat.land x m) fun y => y :: ih) xs =
      xs.map (fun x => Nat.land x m)
  | [] => rfl
  | x :: xs => by
    change fBeq (Nat.land x m) (fun y => y :: _) = _
    rw [fBeq_eq]
    exact congrArg (Nat.land x m :: ·) (truncVec21_rec_eq m xs)

private theorem truncVec21H_eq (lenOut : ℕ) (xs : List ℕ) :
    truncVec21H lenOut xs = truncVec21 lenOut xs := by
  unfold truncVec21H truncVec21
  rw [fBeq_eq, truncVec21_rec_eq]

private theorem applyWidenPure_eq : ∀ (ms : List (ℕ × ℕ × ℕ)) (z : ℕ),
    applyWidenPure ms z = applyFastWiden ms z
  | [], _ => rfl
  | (_, _, _) :: rest, z => by
    unfold applyWidenPure applyFastWiden
    rw [Bmor10797aConv.forceN_eq, applyWidenPure_eq rest]

private theorem checkWordMaskPure_aux (mask : ℕ) : ∀ (vs : List ℕ),
    checkWordMaskPure mask vs = vs.all (fun z => Nat.beq (Nat.land z mask) z)
  | [] => rfl
  | z :: zs => by
    unfold checkWordMaskPure
    rw [List.all_cons, checkWordMaskPure_aux mask zs]
    cases Nat.beq (Nat.land z mask) z <;> rfl

private theorem checkWordMaskPure_eq (mask : ℕ) (vs : List ℕ) :
    checkWordMaskPure mask vs = checkWordMask mask vs := by
  unfold checkWordMask
  rw [Bmor10797aConv.forceN_eq, checkWordMaskPure_aux]

private theorem sumDigitsPureAux_eq (mCol B63m1 : ℕ) : ∀ (xs : List ℕ) (acc : ℕ),
    sumDigitsPureAux mCol B63m1 xs acc = sumDigits21_63Aux mCol B63m1 xs acc
  | [], _ => rfl
  | _ :: zs, acc => by
    unfold sumDigitsPureAux sumDigits21_63Aux
    simp only [fBeq_eq]
    exact sumDigitsPureAux_eq mCol B63m1 zs _

private theorem foldPQPure63_eq (mCol63 B1 : ℕ) (z : ℕ) :
    foldPQPure63 mCol63 B1 (B1 * B1) z = foldPQMod3_63 mCol63 B1 (B1 * B1) z := by
  unfold foldPQPure63 foldPQMod3_63
  simp only [fBeq_eq]
  let B2 := B1 * B1
  set c0 := Nat.land z mCol63
  set c1 := Nat.land (Nat.shiftRight z 21) mCol63
  set c2 := Nat.land (Nat.shiftRight z 42) mCol63
  have hs : ((c0 + c1) + c2) % B2 = ((c0 % B2 + c1 % B2) + c2 % B2) % B2 := by
    have h01 : (c0 % B2 + c1 % B2) % B2 = (c0 + c1) % B2 := (Nat.add_mod c0 c1 B2).symm
    rw [Nat.add_mod (c0 % B2 + c1 % B2) _, h01, Nat.mod_mod, ← Nat.add_mod]
  have hr : (c1 + 2 * c2) % B1 = (c1 % B2 + 2 * (c2 % B2)) % B1 := by
    have h1 : (c1 % B2) % B1 = c1 % B1 := Nat.mod_mod_of_dvd c1 (dvd_mul_right B1 B1)
    have h2 : (c2 % B2) % B1 = c2 % B1 := Nat.mod_mod_of_dvd c2 (dvd_mul_right B1 B1)
    rw [Nat.add_mod (c1 % B2) _, Nat.mul_mod 2 (c2 % B2), h1, h2, ← Nat.mul_mod 2 c2, ← Nat.add_mod]
  change (((c0 + c1) + c2) % B2 % B1, 3 * (((c0 + c1) + c2) % B2 / B1) + (c1 + 2 * c2) % B1) =
    (((c0 % B2 + c1 % B2) + c2 % B2) % B2 % B1,
     3 * (((c0 % B2 + c1 % B2) + c2 % B2) % B2 / B1) + (c1 % B2 + 2 * (c2 % B2)) % B1)
  rw [hs, hr]

private theorem shr21_shr21 (x : ℕ) : Nat.shiftRight (Nat.shiftRight x 21) 21 = Nat.shiftRight x 42 := by
  change (x >>> 21) >>> 21 = x >>> 42
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add]

private theorem evalBranchPure_eq (isLo : Bool) (ctx : S3BCtx21) (salt pref w2 w3 w4 w5 w6 w7 : ℕ) :
    evalBranchPure isLo ctx salt pref w2 w3 w4 w5 w6 w7 =
      evalOneRes21Branch isLo ctx salt pref w2 w3 w4 w5 w6 w7 := by
  unfold evalBranchPure evalOneRes21Branch
  simp only [shr21_shr21, fBeq_eq, applyWidenPure_eq]
  cases isLo <;> rfl

private theorem shr_tail_21 (t p j : ℕ) (hpj : j ≤ p) :
    Nat.shiftRight (Nat.shiftRight t (Nat.mul 21 (Nat.sub p j))) (21 * j) =
      Nat.shiftRight t (Nat.mul 21 p) := by
  change (t >>> (21 * (p - j))) >>> (21 * j) = t >>> (21 * p)
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, ← pow_add, show 21 * (p - j) + 21 * j = 21 * p by omega]

private theorem checkResPure_eq {ctx : S3BCtx21}
    (hB2 : ctx.B63m1Sq = ctx.B63m1 * ctx.B63m1)
    (hp2 : 2 ≤ ctx.pref2) (hp3 : 3 ≤ ctx.pref3) (hp4 : 4 ≤ ctx.pref4)
    (hp5 : 5 ≤ ctx.pref5) (hp6 : 6 ≤ ctx.pref6)
    (salt t1 t2 t3 t4 t5 t6 t7 : ℕ) :
    checkResPure ctx salt t1 t2 t3 t4 t5 t6 t7 =
      checkOneRes21 ctx salt t1 t2 t3 t4 t5 t6 t7 := by
  unfold checkResPure checkOneRes21
  rw [hB2]
  simp only [foldPQPure63_eq, forcePair_eq, fBeq_eq]
  cases h1 : (Nat.ble _ _ && Nat.ble _ _)
  · simp
  · dsimp only
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases h2 : (Nat.blt _ _ && Nat.blt _ _)
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      unfold checkOneRes21Win checkOneRes21Core
      simp only [fBeq_eq,
        show (42 : ℕ) = 21 * 2 from rfl, shr_tail_21 t2 ctx.pref2 2 hp2,
        show (63 : ℕ) = 21 * 3 from rfl, shr_tail_21 t3 ctx.pref3 3 hp3,
        show (84 : ℕ) = 21 * 4 from rfl, shr_tail_21 t4 ctx.pref4 4 hp4,
        show (105 : ℕ) = 21 * 5 from rfl, shr_tail_21 t5 ctx.pref5 5 hp5,
        show (126 : ℕ) = 21 * 6 from rfl, shr_tail_21 t6 ctx.pref6 6 hp6,
        evalBranchPure_eq]

private theorem loopPure_eq {ctx : S3BCtx21}
    (hB2 : ctx.B63m1Sq = ctx.B63m1 * ctx.B63m1)
    (hp2 : 2 ≤ ctx.pref2) (hp3 : 3 ≤ ctx.pref3) (hp4 : 4 ≤ ctx.pref4)
    (hp5 : 5 ≤ ctx.pref5) (hp6 : 6 ≤ ctx.pref6) :
    ∀ T1 salt T2 T3 T4 T5 T6 T7,
      loopPure ctx salt T1 T2 T3 T4 T5 T6 T7 =
        loopS3B21 ctx salt T1 T2 T3 T4 T5 T6 T7
  | [], _ => by
    intro T2 T3 T4 T5 T6 T7
    cases T2 <;> cases T3 <;> cases T4 <;> cases T5 <;> cases T6 <;> cases T7 <;> rfl
  | t1 :: r1, salt => by
    intro T2 T3 T4 T5 T6 T7
    cases T2 with
    | nil => rfl
    | cons t2 r2 =>
      cases T3 with
      | nil => rfl
      | cons t3 r3 =>
        cases T4 with
        | nil => rfl
        | cons t4 r4 =>
          cases T5 with
          | nil => rfl
          | cons t5 r5 =>
            cases T6 with
            | nil => rfl
            | cons t6 r6 =>
              cases T7 with
              | nil => rfl
              | cons t7 r7 =>
                unfold loopPure loopS3B21
                rw [checkResPure_eq hB2 hp2 hp3 hp4 hp5 hp6, Bmor10797aEngine.forceN_eq,
                  loopPure_eq hB2 hp2 hp3 hp4 hp5 hp6 r1]
                cases checkOneRes21 ctx salt t1 t2 t3 t4 t5 t6 t7 <;> rfl

private theorem hdrPure_eq {b : BucketCfg} {m : ModCfg21}
    (hwb6 : 6 * b.off ≤ m.winBase)
    (hwb7 : m.winBase ≤ 7 * b.off)
    (hsh7 : 7 * b.off - m.winBase ≤ 3 * m.mBlk)
    (T1 T2 T3 T4 T5 T6 T7 : List ℕ) :
    hdrPure b m T1 T2 T3 T4 T5 T6 T7 =
      verifyModCore21_1042_hdr b m T1 T2 T3 T4 T5 T6 T7 := by
  let len2 := Nat.add (Nat.sub m.winBase (Nat.mul 2 b.off)) (Nat.mul 3 m.mBlk)
  let len3 := Nat.add (Nat.sub m.winBase (Nat.mul 3 b.off)) (Nat.mul 3 m.mBlk)
  let len4 := Nat.add (Nat.sub m.winBase (Nat.mul 4 b.off)) (Nat.mul 3 m.mBlk)
  let len5 := Nat.add (Nat.sub m.winBase (Nat.mul 5 b.off)) (Nat.mul 3 m.mBlk)
  let len6 := Nat.add (Nat.sub m.winBase (Nat.mul 6 b.off)) (Nat.mul 3 m.mBlk)
  let len7 := Nat.sub (Nat.mul 3 m.mBlk) (Nat.sub (Nat.mul 7 b.off) m.winBase)
  have hlen3_le : len3 ≤ len2 := by dsimp [len3, len2]; omega
  have hlen4_le : len4 ≤ len2 := by dsimp [len4, len2]; omega
  have hlen5_le : len5 ≤ len2 := by dsimp [len5, len2]; omega
  have hlen6_le : len6 ≤ len2 := by dsimp [len6, len2]; omega
  have hlen7_le : len7 ≤ len2 := by dsimp [len7, len2]; omega
  unfold hdrPure verifyModCore21_1042_hdr sumT1Vec sumDigits21_63
  dsimp only
  simp only [fBeq_eq, sumDigitsPureAux_eq, checkWordMaskPure_eq]
  rw [fastOnes_mul_shr 80 len2 len3 (Nat.sub (2 ^ 27) 1) (by decide) (by decide) hlen3_le,
    fastOnes_mul_shr 80 len2 len4 (Nat.sub (2 ^ 27) 1) (by decide) (by decide) hlen4_le,
    fastOnes_mul_shr 80 len2 len5 (Nat.sub (2 ^ 27) 1) (by decide) (by decide) hlen5_le,
    fastOnes_mul_shr 80 len2 len6 (Nat.sub (2 ^ 27) 1) (by decide) (by decide) hlen6_le,
    fastOnes_mul_shr 80 len2 len7 (Nat.sub (2 ^ 27) 1) (by decide) (by decide) hlen7_le,
    fastOnes_mul_shr 21 len2 len5 (Nat.sub (2 ^ 20) 1) (by decide) (by decide) hlen5_le,
    fastOnes_mul_shr 21 len2 len6 (Nat.sub (2 ^ 20) 1) (by decide) (by decide) hlen6_le,
    fastOnes_mul_shr 21 len2 len7 (Nat.sub (2 ^ 20) 1) (by decide) (by decide) hlen7_le]
  simp only [Bool.and_assoc]
  rfl

private theorem meta_v4_bounds {b : BucketCfg} {m : ModCfg21} {modGroups : List ℕ} {modSlots : List (ℕ × ℕ)}
    (hmeta : verifyMod21Meta b m modGroups modSlots = true) :
    (6 * b.off ≤ m.winBase) ∧ (m.winBase ≤ 7 * b.off) ∧ (7 * b.off - m.winBase ≤ 3 * m.mBlk) ∧
    (2 ≤ m.winBase - 2 * b.off) ∧ (3 ≤ m.winBase - 3 * b.off) ∧ (4 ≤ m.winBase - 4 * b.off) ∧
    (5 ≤ m.winBase - 5 * b.off) ∧ (6 ≤ m.winBase - 6 * b.off) := by
  unfold verifyMod21Meta at hmeta; dsimp only at hmeta
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq,
    v4_add_eq, v4_mul_eq, v4_sub_eq, v4_div_eq, and_assoc] at hmeta
  rcases hmeta with ⟨_, _, _, _, _, _, _, _, _, _, _, _,
    hwb2, hwb3, hwb4, hwb5, hwb6, hwb7, hsh7_le, _, _, _, _, _, _⟩
  exact ⟨by omega, hwb7, hsh7_le, by omega, by omega, by omega, by omega, by omega⟩

theorem verifyModStagedV4_1042_sound {loBound : ℕ} {b : BucketCfg} {tileUnit : ℕ × ℕ} {dLogWord : ℕ} {ewinTiles : List ℕ}
    {chunkBanksQ : List (List (ℕ × ℕ × ℕ × ℕ))} {m : ModCfg21} {modGroups : List ℕ} {modSlots : List (ℕ × ℕ)}
    {T1 T2 T3 T4 T5 T6 T7 : List ℕ}
    (hb : checkBucketMeta b = true)
    (hmicro : checkMicroFast (Nat.shiftLeft 1 113) b.unit b.loWord b.hiWord = true)
    (htile : tileUnit = atIndex b.unit 256)
    (htiles : checkTilesAt b.loWord b.hiWord tileUnit b.nMax b.b0 = true)
    (hdlog : checkDLogPack24 b.loWord tileUnit b.b0 b.nTilesDLog b.dMaxBatch dLogWord = true)
    (hewin : ewinTiles = buildTileWords b.loWord tileUnit b.winTileLo b.nTilesWin)
    (hchunks : ChunksEvalOk21Q
      (b.specs.map fun (q, bg, _) => (q, Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1, Nat.mul 24 bg))
      b.maxSpan (p72Of b.n72) (p72Log b.n72) b.loWord tileUnit b.dTile b.groups b.chunkMeta chunkBanksQ)
    (hPer : periodOK m.q m.base m.phiBase m.errNum = true)
    (hT1 : T1 = unpackModT1From21Q b.dTile b.skip0 b.lenB (b.chunkMeta.map Prod.snd) chunkBanksQ modGroups modSlots)
    (hT2 : let len2 := Nat.add (Nat.sub m.winBase (Nat.mul 2 b.off)) (Nat.mul 3 m.mBlk)
           let l1_2 := Nat.min b.lenB len2
           T2 = runSq21H m.dims m.h (Nat.add (Nat.mul 21 (Nat.add l1_2 l1_2)) 16) len2 (truncVec21H l1_2 T1))
    (hT3 : let len3 := Nat.add (Nat.sub m.winBase (Nat.mul 3 b.off)) (Nat.mul 3 m.mBlk)
           let l1_3 := Nat.min b.lenB len3
           T3 = runCyc21H m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len3 l1_3)) 16) len3 (truncVec21H len3 T2) (truncVec21H l1_3 T1))
    (hT4 : let len4 := Nat.add (Nat.sub m.winBase (Nat.mul 4 b.off)) (Nat.mul 3 m.mBlk)
           T4 = runSq21H m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len4 len4)) 16) len4 (truncVec21H len4 T2))
    (hT5 : let len5 := Nat.add (Nat.sub m.winBase (Nat.mul 5 b.off)) (Nat.mul 3 m.mBlk)
           let l1_5 := Nat.min b.lenB len5
           T5 = runCyc21H m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len5 l1_5)) 16) len5 (truncVec21H len5 T4) (truncVec21H l1_5 T1))
    (hT6 : let len6 := Nat.add (Nat.sub m.winBase (Nat.mul 6 b.off)) (Nat.mul 3 m.mBlk)
           T6 = runSq21H m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len6 len6)) 16) len6 (truncVec21H len6 T3))
    (hT7 : let len7 := Nat.sub (Nat.mul 3 m.mBlk) (Nat.sub (Nat.mul 7 b.off) m.winBase)
           let l1_7 := Nat.min b.lenB len7
           T7 = runCyc21H m.dims m.h (Nat.add (Nat.mul 21 (Nat.add len7 l1_7)) 16) len7 (truncVec21H len7 T6) (truncVec21H l1_7 T1))
    (hok : verifyModStagedV4_1042 loBound b dLogWord ewinTiles m modGroups modSlots T1 T2 T3 T4 T5 T6 T7 = true) :
    ∀ a < m.q, a.Coprime m.q → ∀ n : ℕ, loBound < n → n < m.hiBound →
      |psi m.q a n - (n : ℝ) / m.q.totient| + (m.resv : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ)) := by
  unfold verifyModStagedV4_1042 at hok
  dsimp only at hok hT2 hT3 hT4 hT5 hT6 hT7
  simp only [runSq21H_eq, runCyc21H_eq, truncVec21H_eq] at hT2 hT3 hT4 hT5 hT6 hT7
  cases hms : (verifyMod21Meta b m modGroups modSlots && (buildModRefZones1042 loBound b dLogWord ewinTiles m).ok)
  · rw [hms] at hok; cases hok
  · rw [hms] at hok; dsimp only at hok
    rcases (Bool.and_eq_true _ _).mp hms with ⟨hmeta, _⟩
    obtain ⟨hwb6, hwb7, hsh7, hp2, hp3, hp4, hp5, hp6⟩ := meta_v4_bounds hmeta
    rw [hdrPure_eq hwb6 hwb7 hsh7] at hok
    set st := buildModRefZones1042 loBound b dLogWord ewinTiles m
    set len2 := Nat.add (Nat.sub m.winBase (Nat.mul 2 b.off)) (Nat.mul 3 m.mBlk)
    set len7s := Nat.sub (Nat.sub (Nat.mul 3 m.mBlk) (Nat.sub (Nat.mul 7 b.off) m.winBase)) 7
    set nCol63 := Nat.div (Nat.add (Nat.max b.lenB len2) 2) 3
    set ctx := mkModS3BCtx21 b.off nCol63 m len7s st
    rw [loopPure_eq (ctx := ctx) rfl hp2 hp3 hp4 hp5 hp6] at hok
    rcases (Bool.and_eq_true _ _).mp hok with ⟨hhdr, hloop⟩
    exact verifyModStaged1042_split_sound hb hmicro htile htiles hdlog hewin hchunks hPer
      hT1 hT2 hT3 hT4 hT5 hT6 hT7 rfl hms hhdr rfl hloop

theorem real_of_nat_1042 {q a : ℕ} {x : ℝ} {lo hi : ℕ}
    (hq3 : 3 ≤ q) (ha : a.Coprime q) (hlo : 2 * 10 ^ 9 ≤ lo)
    (hx_lo : (lo : ℝ) ≤ x) (hx_hi : x ≤ (hi : ℝ))
    (hnat : ∀ a' < q, a'.Coprime q → ∀ n : ℕ, lo - 1 < n → n < hi + 1 →
      |psi q a' n - (n : ℝ) / q.totient| + (0 : ℝ) ≤ (n : ℝ) / (1042 * Real.log (n : ℝ))) :
    |(∑ n ∈ Finset.range (Nat.floor x + 1),
        if n % q = a % q then ArithmeticFunction.vonMangoldt n else 0) - x / (q.totient : ℝ)| ≤
      (9600 : ℝ) / 10 ^ 7 * x / Real.log x := by
  have hq0 : 0 < q := by omega
  set n := Nat.floor x
  have hx_nn : 0 ≤ x := le_trans (by positivity) hx_lo
  have hn_le : (n : ℝ) ≤ x := Nat.floor_le hx_nn
  have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn_lo : lo ≤ n := Nat.le_floor hx_lo
  have hn_hi : n ≤ hi := Nat.floor_le_of_le hx_hi
  have hn_2e9 : 2 * 10 ^ 9 ≤ n := le_trans hlo hn_lo
  have hcop' : (a % q).Coprime q := by
    unfold Nat.Coprime at ha ⊢; rw [← Nat.gcd_rec, Nat.gcd_comm]; exact ha
  have hbn := hnat (a % q) (Nat.mod_lt a hq0) hcop' n (by omega) (by omega)
  rw [add_zero] at hbn
  have hpsi_eq : (∑ k ∈ Finset.range (n + 1),
      if k % q = a % q then ArithmeticFunction.vonMangoldt k else 0) = psi q (a % q) n := by
    unfold psi; rw [Finset.sum_filter, Nat.mod_mod]
  rw [hpsi_eq]
  have hphi_ge2 : (2 : ℝ) ≤ (q.totient : ℝ) := by
    have hq2 : 2 ≤ q.totient :=
      Nat.le_of_dvd (Nat.totient_pos.mpr hq0) (Nat.totient_even (by omega : 2 < q)).two_dvd
    exact_mod_cast hq2
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by linarith
  have hdiff_x : |x / (q.totient : ℝ) - (n : ℝ) / (q.totient : ℝ)| ≤ 1 := by
    rw [← sub_div, abs_of_nonneg (div_nonneg (by linarith) hphi_pos.le)]
    rw [div_le_one hphi_pos]; linarith
  have htri : |psi q (a % q) n - x / (q.totient : ℝ)| ≤
      |psi q (a % q) n - (n : ℝ) / (q.totient : ℝ)| + |x / (q.totient : ℝ) - (n : ℝ) / (q.totient : ℝ)| := by
    have heq : psi q (a % q) n - x / (q.totient : ℝ) =
        (psi q (a % q) n - (n : ℝ) / (q.totient : ℝ)) - (x / (q.totient : ℝ) - (n : ℝ) / (q.totient : ℝ)) := by ring
    rw [heq]; exact abs_sub _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le hn_pos hn_le
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith [show (1 : ℝ) < (n : ℝ) by exact_mod_cast (by omega : 1 < n)])
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have he1 : Real.exp 1 ≤ (n : ℝ) :=
      le_trans (le_of_lt (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)))
        (by exact_mod_cast (by omega : 3 ≤ n))
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) he1
  have hnx_ratio : (n : ℝ) / Real.log (n : ℝ) ≤ x / Real.log x := by
    rw [div_le_div_iff₀ hlogn_pos hlogx_pos]
    have hlog_step : Real.log x - Real.log (n : ℝ) ≤ (x - (n : ℝ)) / (n : ℝ) := by
      rw [← Real.log_div hx_pos.ne' hn_pos.ne']
      exact (Real.log_le_sub_one_of_pos (div_pos hx_pos hn_pos)).trans_eq (div_sub_one hn_pos.ne')
    have hmul : (n : ℝ) * (Real.log x - Real.log (n : ℝ)) ≤ x - (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_step hn_pos.le
      rwa [mul_div_cancel₀ _ hn_pos.ne'] at h1
    have h2 : x - (n : ℝ) ≤ (x - (n : ℝ)) * Real.log (n : ℝ) :=
      le_mul_of_one_le_right (by linarith) hlogn_ge1
    linarith
  have hlogx_ub : Real.log x ≤ x / 3500000 := by
    set y := Real.sqrt (Real.sqrt (Real.sqrt x))
    have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx_pos))
    have hy8 : y ^ 8 = x := by
      have h1 : y ^ 2 = Real.sqrt (Real.sqrt x) := Real.sq_sqrt (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg _)
      have h3 : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_nn
      calc y ^ 8 = ((y ^ 2) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (Real.sqrt x) ^ 2) ^ 2 := by rw [h1]
        _ = Real.sqrt x ^ 2 := by rw [h2]
        _ = x := h3
    have hlog_y : Real.log x ≤ 8 * y := by
      have h1 : Real.log x = 8 * Real.log y := by
        conv_lhs => rw [← hy8, Real.log_pow]
        norm_num
      have h2 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
      linarith
    have hy_ge14 : (14 : ℝ) ≤ y := by
      have hx_ge : (14 : ℝ) ^ 8 ≤ x := by
        have : (2 * 10 ^ 9 : ℝ) ≤ x := le_trans (by exact_mod_cast hn_2e9) hn_le
        linarith [show (14 : ℝ) ^ 8 ≤ 2 * 10 ^ 9 by norm_num]
      by_contra hlt
      push Not at hlt
      have : y ^ 8 < (14 : ℝ) ^ 8 := pow_lt_pow_left₀ hlt hy_nn (by decide : 8 ≠ 0)
      linarith
    have hpow7 : (14 : ℝ) ^ 7 * y ≤ x := by
      have h7 : (14 : ℝ) ^ 7 ≤ y ^ 7 := pow_le_pow_left₀ (by norm_num) hy_ge14 7
      have := mul_le_mul_of_nonneg_right h7 hy_nn
      linarith [show y ^ 7 * y = x by rw [← pow_succ, hy8]]
    have hc : (8 : ℝ) * 3500000 ≤ (14 : ℝ) ^ 7 := by norm_num
    have h8y : 8 * 3500000 * y ≤ x := by
      have := mul_le_mul_of_nonneg_right hc hy_nn
      linarith
    linarith
  have hgap : (1 : ℝ) ≤ ((9600 : ℝ) / 10 ^ 7 - 1 / 1042) * x / Real.log x := by
    rw [le_div_iff₀ hlogx_pos]
    have hcoeff : (1 : ℝ) / 3500000 ≤ (9600 : ℝ) / 10 ^ 7 - 1 / 1042 := by norm_num
    have := mul_le_mul_of_nonneg_right hcoeff hx_nn
    linarith
  have h1042 : (n : ℝ) / (1042 * Real.log (n : ℝ)) ≤ x / (1042 * Real.log x) := by
    have h1 : (n : ℝ) / (1042 * Real.log (n : ℝ)) = (1 / 1042) * ((n : ℝ) / Real.log (n : ℝ)) := by ring
    have h2 : x / (1042 * Real.log x) = (1 / 1042) * (x / Real.log x) := by ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left hnx_ratio (by norm_num)
  have hsum : x / (1042 * Real.log x) + ((9600 : ℝ) / 10 ^ 7 - 1 / 1042) * x / Real.log x =
      (9600 : ℝ) / 10 ^ 7 * x / Real.log x := by ring
  linarith

end Conjectures.Goldbach.BmorPsiPerQSmall
end
