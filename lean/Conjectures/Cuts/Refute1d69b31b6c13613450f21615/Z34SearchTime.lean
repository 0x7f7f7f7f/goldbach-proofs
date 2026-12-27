import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z33Rental

section PartSearchTime
noncomputable section
namespace Twist.Arena
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} (A : Arena K) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G) {v : ℝ} {i : ℕ} {g : Many.Grid K} {d : Tune}

def probe (v : ℝ) := A.R.L*v*Real.log K

lemma probe_eq (v : ℝ) : A.probe v / Real.log K = A.R.L*v :=
  mul_div_cancel_right₀ _ A.hp.ne'
lemma probe_cap (hv : v ∈ Set.Icc (1:ℝ) 2) :
    A.probe v / Real.log K ≤ A.b.w 3000000 := (A.probe_eq v).trans_le (A.R.pulse.low hv)

lemma probe_low (hv : v ∈ Set.Icc (1:ℝ) 2) :
    Real.log (2*Real.pi) - 3/10 ≤ A.probe v - 2*logAt (epoch K) := by
  have hl : 3 ≤ A.R.L := (A.rich.num (show (3:ℝ) ≤ 10^80 by norm_num)).trans
    ((A.b.le (by decide)).trans_eq A.R.rate.symm)
  have ht : 3 ≤ A.R.L*v := hl.trans (le_mul_of_one_le_right A.R.Lp.le hv.1)
  rw [probe,log_epoch]
  linarith [mul_le_mul_of_nonneg_right ht A.hp.le,A.tall,
    Real.log_le_sub_one_of_pos (by positivity : 0 < 2*Real.pi),Real.pi_lt_four]

lemma pane (hv : v ∈ Set.Icc (1:ℝ) 2) : Pane K (epoch K) (extent K) (A.probe v) :=
  A.time.pane (A.probe_low hv)

def atIndex (g : Many.Grid K) (d : Tune) (i : ℕ) := Many.setup g hg (epoch K) (extent K) d i

include A in
lemma startPane : Pane K (epoch K) (extent K) (2*Real.log K) :=
  ⟨A.large,A.tall,le_rfl,A.time.high.le,A.time.extent.1,A.time.extent.2,le_rfl⟩

lemma receive (hc : Chamber g A.b) (hi : i < K) (d : Tune) :
    Many.Hall (atIndex hg g d i) A.b (radius K) 2 := by
  have hh : 2*Real.log K/Real.log K = 2 := mul_div_cancel_right₀ _ A.hp.ne'
  have hu := open_window A.startPane hc hg (by rw [hh];exact A.b.w2.trans (A.b.le (by decide))) hi d
  rwa [hh] at hu

def station (hi : i < K) (hd : d=A.D.swing A.b ∨ d=0) : Frame K :=
  ⟨A.b,A.D,A.big,atIndex hg A.g d i,atIndex hg A.u d i,A.u.n,A.sync,radius K,rfl,rfl,hd,0,
    A.low,A.receive hg A.left hi d,A.receive hg A.right hi d⟩
end Twist.Arena
end
end PartSearchTime

section PartProfit
noncomputable section
namespace Twist.Arena
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} (A : Arena K) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G) {v : ℝ} {i : ℕ} {g : Many.Grid K} {d : Tune}

def income (d : Tune) (i : ℕ) (v : ℝ) :=
  rent (atIndex hg A.u d i) (radius K) A.R.L v -
    rent (atIndex hg A.g d i) (radius K) A.R.L v

def profit (i : ℕ) (v : ℝ) := A.income hg (A.D.swing A.b) i v - A.income hg 0 i v

lemma profit_int (hi : i < K) : Integrable (A.profit hg i) :=
  ((A.station hg hi (Or.inl rfl)).spread_int A.R).sub
    ((A.station hg hi (Or.inr rfl)).spread_int A.R)

lemma profit_lower (hi : i < K) : A.b.w 1678300 ≤ ∫ v, A.profit hg i v := by
  let V := A.station hg hi (Or.inl rfl)
  let W := A.station hg hi (Or.inr rfl)
  change A.b.w 1678300 ≤ ∫ v, V.spreadRent A.R.L v - W.spreadRent A.R.L v
  rw [integral_sub (V.spread_int A.R) (W.spread_int A.R),le_sub_iff_add_le]
  refine le_trans ?_ (V.spread_up A.R A.goods rfl)
  exact A.b.add_le le_rfl (show (∫ v, W.spreadRent A.R.L v) ≤ A.b.w 1676700 from
    W.spread_down A.R A.goods rfl) (by decide) (by decide)

def result (v : ℝ) := ∑ i ∈ range K, A.profit hg i v

lemma result_int : Integrable (A.result hg) :=
  integrable_finsetSum _ fun _ hi => A.profit_int hg (mem_range.mp hi)

lemma result_lower : K*A.b.w 1678300 ≤ ∫ v, A.result hg v := by
  unfold result
  rw [integral_finsetSum _ (fun i hi => A.profit_int hg (mem_range.mp hi))]
  refine le_trans ?_ (sum_le_sum (s := range K) (fun i hi => A.profit_lower hg (mem_range.mp hi)))
  rw [sum_const,card_range,nsmul_eq_mul]

lemma result_off (hv : v ∉ Set.Icc (1:ℝ) 2) : A.result hg v = 0 := by
  have hh : feel v = 0 := by simpa using feel_off v hv (h := 0) le_rfl (by norm_num)
  have he : bump v = 0 := Complex.ofReal_eq_zero.mp hh
  simp [result,profit,income,rent,he]
end Twist.Arena
end
end PartProfit

section PartMargin
noncomputable section
namespace Twist.Arena
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} (A : Arena K) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G) {v : ℝ} {i : ℕ} {g : Many.Grid K} {d : Tune}

lemma inner (hc : Chamber g A.b) (hv : v ∈ Set.Icc (1:ℝ) 2)
    (hi : 1 ≤ i) (hj : i+2 ≤ K) (d : Tune) :
    rent (atIndex hg g d i) (radius K) A.R.L v =
      bump v * ∫ x, Many.windowAt G K g.Q (epoch K) (extent K) (A.probe v) d i x ∂law K := by
  have he := (A.pane hv).clear hi hj
  have hu : i < K := by omega
  rw [single_window (A.pane hv) hc hg (A.probe_cap hv) hu,A.probe_eq]
  rw [A.probe_eq] at he
  exact rent_raw (A.receive hg hc hu d) A.R.pulse hv he

def edgeCost (g : Many.Grid K) (v : ℝ) (i : ℕ) :=
  rent (atIndex hg g (A.D.swing A.b) i) (radius K) A.R.L v -
  rent (atIndex hg g 0 i) (radius K) A.R.L v -
  bump v * Many.deltaAt G K g.Q (epoch K) (extent K) (A.probe v) (A.D.swing A.b) 0 i

lemma margin_zero (hc : Chamber g A.b) (hv : v ∈ Set.Icc (1:ℝ) 2)
    (hi : 1 ≤ i) (hj : i+2 ≤ K) : A.edgeCost hg g v i = 0 := by
  rw [edgeCost,A.inner hg hc hv hi hj,A.inner hg hc hv hi hj,Many.deltaAt,mul_sub,sub_self]

lemma multiply {u : ℝ} (v : ℝ) : |bump v*u| ≤ |u| := by
  rw [abs_mul,abs_of_nonneg bump.nonneg]
  exact mul_le_of_le_one_left (abs_nonneg _) bump.le_one

lemma margin_bound (hc : Chamber g A.b) (hv : v ∈ Set.Icc (1:ℝ) 2)
    (hi : i < K) : |A.edgeCost hg g v i| ≤ A.b.w 4800022 := by
  have hu := Many.window_law (A.pane hv) hc hg (A.probe_cap hv)
  have hs := A.receive hg hc hi (A.D.swing A.b)
  have hz := A.receive hg hc hi 0
  rw [edgeCost,rent_raw hs A.R.pulse hv (zero_clear _ _),
    rent_raw hz A.R.pulse hv (zero_clear _ _),← mul_sub]
  apply (abs_sub ..).trans
  exact A.b.add_le ((multiply v).trans
    ((retune hs A.R.pulse hv).raw_crude (retune hz A.R.pulse hv) 0 0))
    ((multiply v).trans (hu.crude _ hi _ _)) (by decide) (by decide)
end Twist.Arena
end
end PartMargin

section PartEdgePay
noncomputable section
namespace Twist.Arena
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} (A : Arena K) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G) {v : ℝ} {i : ℕ} {g : Many.Grid K} {d : Tune}

lemma edge_total (hc : Chamber g A.b) (hv : v ∈ Set.Icc (1:ℝ) 2) :
    |∑ i ∈ range K, A.edgeCost hg g v i| ≤ A.b.w 4800023 := by
  let s : Finset ℕ := {0,K-1}
  have hs : s ⊆ range K := by
    intro j hj
    simp only [s,mem_insert,mem_singleton] at hj
    rw [mem_range];have := A.large;omega
  have hm : (s.card:ℝ) ≤ A.b.w 1 := by
    apply le_trans _ A.b.w2
    exact_mod_cast (show s.card ≤ 2 from card_le_two)
  have he : (∑ i ∈ range K, A.edgeCost hg g v i) = ∑ i ∈ s, A.edgeCost hg g v i := by
    symm;apply sum_subset hs
    intro i hi hn
    simp only [s,mem_insert,mem_singleton] at hn
    rw [mem_range] at hi
    exact A.margin_zero hg hc hv (by omega) (by omega)
  rw [he]
  exact (abs_sum_le_sum_abs ..).trans
    (A.b.sum_bound hm (fun _ hi => A.margin_bound hg hc hv (mem_range.mp (hs hi))) le_rfl)

def swingAvg (G : ℂ → ℂ) (Q : ℕ) (v : ℝ) :=
  (∫ x, Many.obsAt G K Q (epoch K) (extent K) (A.probe v) (A.D.swing A.b) x ∂law K) -
    ∫ x, Many.obsAt G K Q (epoch K) (extent K) (A.probe v) 0 x ∂law K

def balance (G : ℂ → ℂ) (v : ℝ) := A.swingAvg G 3 v - A.swingAvg G 2 v

include hg in
lemma swing_avg (hc : Chamber g A.b) (hv : v ∈ Set.Icc (1:ℝ) 2) :
    A.swingAvg G g.Q v = ∑ i ∈ range K, Many.deltaAt G K g.Q (epoch K)
      (extent K) (A.probe v) (A.D.swing A.b) 0 i := by
  have hu := Many.window_law (A.pane hv) hc hg (A.probe_cap hv)
  rw [swingAvg,hu.obs_avg,hu.obs_avg,← sum_sub_distrib];rfl

lemma result_balance (hv : v ∈ Set.Icc (1:ℝ) 2) :
    |A.result hg v - bump v * A.balance G v| ≤ A.b.w 4800024 := by
  have he : A.result hg v - bump v * A.balance G v =
      (∑ i ∈ range K, A.edgeCost hg A.u v i) - ∑ i ∈ range K, A.edgeCost hg A.g v i := by
    have hu : A.swingAvg G A.u.Q v = A.swingAvg G 3 v := congrArg (fun q => A.swingAvg G q v) A.sync.three
    have ht : A.swingAvg G A.g.Q v = A.swingAvg G 2 v := congrArg (fun q => A.swingAvg G q v) A.sync.two
    rw [result,balance,← hu,← ht,A.swing_avg hg A.right hv,
      A.swing_avg hg A.left hv,← sum_sub_distrib,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold profit income edgeCost
    ring
  rw [he]
  exact (abs_sub ..).trans (A.b.add_le (A.edge_total hg A.right hv)
    (A.edge_total hg A.left hv) le_rfl le_rfl)
end Twist.Arena
end
end PartEdgePay

section PartBands
noncomputable section
namespace Twist.Arena
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} (A : Arena K) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G) {v : ℝ} {i : ℕ} {g : Many.Grid K} {d : Tune}

def bands := range (⌊2*A.R.L⌋₊+1)
def band (m : ℕ) := Set.Icc (2*m/A.R.L-A.b.w (-2300000)) (2*m/A.R.L+A.b.w (-2300000))

lemma band_count : (A.bands.card:ℝ) ≤ A.b.w 60002 := by
  rw [bands,card_range]
  push_cast
  exact A.b.add_le (A.b.mul_le A.b.w2 A.R.rate.le A.R.Lp.le
    (k := 60001) (by decide) |>.trans' (Nat.floor_le (by have := A.R.Lp;positivity)))
    A.b.w0.ge le_rfl (by decide)

lemma band_mem (m : ℕ) (hv : v ∈ Set.Icc (1:ℝ) 2)
    (he : A.probe v-2*Real.log K ∈ Set.Icc
      (2*((m:ℝ)-1)*Real.log K-2*m*Real.log 16)
      (2*((m:ℝ)-1)*Real.log K+m/2)) :
    m ∈ A.bands ∧ v ∈ A.band m := by
  have hl : Real.log 16 ≤ 16 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (16:ℝ))]
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hh : (m:ℝ)*Real.log K ≤ A.probe v := by
    linarith only [he.1,mul_le_mul_of_nonneg_left hl hm,mul_le_mul_of_nonneg_left A.tall hm,hm]
  have hu : (m:ℝ) ≤ 2*A.R.L := by
    rw [probe] at hh
    apply ((mul_le_mul_iff_left₀ A.hp).mp hh).trans
    rw [mul_comm 2];exact mul_le_mul_of_nonneg_left hv.2 A.R.Lp.le
  refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hu)),?_⟩
  have hx : 100 ≤ A.b.w (-2300000)*Real.log K := by
    rw [A.log,A.b.prod]
    exact (A.rich.num (by norm_num)).trans (A.b.le (by decide))
  have hp : 100*A.R.L ≤ A.b.w (-2300000)*A.R.L*Real.log K := by
    rw [mul_right_comm (A.b.w _)]
    exact mul_le_mul_of_nonneg_right hx A.R.Lp.le
  rw [band,Set.mem_Icc,sub_le_iff_le_add]
  have hlo := mul_le_mul_of_nonneg_left hl hm
  unfold probe at he
  constructor
  · rw [div_le_iff₀ A.R.Lp]
    apply (mul_le_mul_iff_left₀ A.hp).mp
    linarith only [he.1,hlo,hu,hp,A.R.Lp]
  rw [← sub_le_iff_le_add,le_div_iff₀ A.R.Lp]
  apply (mul_le_mul_iff_left₀ A.hp).mp
  linarith only [he.2,hp,hu,A.R.Lp]
end Twist.Arena
end
end PartBands

section PartBlockage
noncomputable section
namespace Twist.Arena
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} (A : Arena K) {G : ℂ → ℂ} (hg : Rsv.IsLogGamma G) {v : ℝ} {i : ℕ} {g : Many.Grid K} {d : Tune}

def stripe (m : ℕ) := (A.band m).indicator (fun _ => (1:ℝ))
def block (v : ℝ) := ∑ m ∈ A.bands, A.stripe m v
lemma stripe_nn (m : ℕ) (v : ℝ) : 0 ≤ A.stripe m v :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _
lemma block_nn (v : ℝ) : 0 ≤ A.block v := sum_nonneg fun _ _ => A.stripe_nn _ _

lemma stripe_int (m : ℕ) : Integrable (A.stripe m) :=
  (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
lemma block_int : Integrable A.block :=
  integrable_finsetSum _ fun _ _ => A.stripe_int _

lemma stripe_size (m : ℕ) : (∫ v, A.stripe m v) ≤ A.b.w (-2299999) := by
  unfold stripe band
  rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc,
    smul_eq_mul,mul_one,max_eq_left (by linarith [A.b.p (-2300000)])]
  linarith only [A.b.add (i := -2300000) (j := -2300000) (k := -2299999) (by decide) (by decide)]

lemma block_size : (∫ v, A.block v) ≤ A.b.w (-2239997) := by
  unfold block
  rw [integral_finsetSum _ (fun _ _ => A.stripe_int _)]
  exact A.b.sum_bound A.band_count (fun _ _ => A.stripe_size _) (by decide)

lemma blocked (hv : v ∈ Set.Icc (1:ℝ) 2)
    (he : ¬allowed (logAt (epoch K)) (A.probe v)) : 1 ≤ A.block v := by
  rw [allowed,log_epoch] at he
  push Not at he
  obtain ⟨m,_,hm⟩ := he
  obtain ⟨hl,hu⟩ := A.band_mem m hv hm
  apply le_trans _ (single_le_sum (f := fun m => A.stripe m v) (fun m _ => A.stripe_nn m v) hl)
  rw [stripe,Set.indicator_of_mem hu]
end Twist.Arena
end
end PartBlockage
