import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Basic
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Counts.Spectrum
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.FinalCoreA

noncomputable section
namespace Annulus
namespace Counts

section
/- Littlewood's estimate is used only at a fixed positive length.
Its error constant may therefore depend on the prescribed width. -/

open Filter Finset MGWLS
open AM110Seed (ord root_re positiveOrdinates positiveOrdinates_spec ord_pos_iff critPt_re)

def number (G : Finset ℝ) (a b : ℝ) :=
  ∑ y ∈ G.filter (fun y => a < y ∧ y ≤ b), (mult y : ℝ)

def model (t : ℝ) := t / (2*Real.pi) * Real.log (t / (2*Real.pi*Real.exp 1))

def slopeAt (t : ℝ) := (Real.log t - Real.log (2*Real.pi)) / (2*Real.pi)

def rate (T : ℝ) := Real.log T / (2*Real.pi)

def Accurate (T H : ℝ) (G : Finset ℝ) : Prop :=
  ∀ a b : ℝ, T ≤ a → a ≤ b → b ≤ 2*T →
    |number G a b - (b-a) * rate T| ≤ (b-a+2)*(Real.log T / H^2)

variable {T H a b : ℝ} {G : Finset ℝ}

lemma number_eq (rh : RiemannHypothesis) (ht : 0 ≤ T) (hg : Complete T G)
    (ha : T ≤ a) (hab : a ≤ b) (hb : b ≤ 2*T) :
    number G a b = Nz b - Nz a := by
  have he : G.filter (fun y => a < y ∧ y ≤ b) =
      (positiveOrdinates rh b).filter (fun y => a < y) := by
    ext y
    rw [mem_filter,mem_filter,positiveOrdinates_spec,Set.mem_Ioc]
    constructor
    · intro h
      exact ⟨⟨⟨(ht.trans ha).trans_lt h.2.1,h.2.2⟩,hg.2 _ h.1⟩,h.2.1⟩
    · intro h
      have hz := ((ord_pos_iff y).mp h.1.2).1
      exact ⟨(hg.1 y).mpr ⟨ha.trans_lt h.2,by linarith [h.1.1.2],hz⟩,h.2,h.1.1.2⟩
  have he' : (positiveOrdinates rh b).filter (fun y => ¬ a < y) =
      positiveOrdinates rh a := by
    ext y
    rw [mem_filter,positiveOrdinates_spec,positiveOrdinates_spec,not_lt,Set.mem_Ioc,Set.mem_Ioc]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,fun h =>
      ⟨⟨⟨h.1.1,h.1.2.trans hab⟩,h.2⟩,h.1.2⟩⟩
  rw [number,he,eq_sub_iff_add_eq,G1_Nz_eq,G1_Nz_eq,← AM110Proof.ordinates_mass rh,
    ← AM110Proof.ordinates_mass rh,← he']
  exact sum_filter_add_sum_filter_not _ _ (fun y => (ord y:ℝ))

private lemma model_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt model (slopeAt t) t := by
  have he : model = fun u =>
      u / (2*Real.pi) * (Real.log u - Real.log (2*Real.pi) - 1) := by
    funext u
    by_cases hu : u = 0
    · simp [model,hu]
    rw [model,Real.log_div hu (by positivity),Real.log_mul (by positivity)
      (Real.exp_pos 1).ne',Real.log_exp]
    ring
  rw [he]
  have h := ((hasDerivAt_id' t).div_const (2*Real.pi)).mul
    (((Real.hasDerivAt_log ht.ne').sub_const (Real.log (2*Real.pi))).sub_const 1)
  convert h using 1
  unfold slopeAt
  field_simp
  ring

private lemma slope_bound (ht : 0 < T) {t : ℝ} (ha : T ≤ t) (hb : t ≤ 2*T) :
    |slopeAt t - rate T| ≤ 2 := by
  have h₁ := Real.log_le_log ht ha
  have h₂ := Real.log_le_log (ht.trans_le ha) hb
  rw [Real.log_mul (by norm_num) ht.ne'] at h₂
  have h₃ := Real.log_pos (show 1 < 2*Real.pi by linarith [Real.pi_gt_three])
  have h₄ := Real.log_le_sub_one_of_pos (show 0 < 2*Real.pi by positivity)
  rw [slopeAt,rate,← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi),
    div_le_iff₀ (by positivity),abs_le]
  constructor <;> linarith [Real.log_two_lt_d9,Real.pi_gt_three]

lemma model_increment (ht : 0 < T) (ha : T ≤ a) (hab : a ≤ b) (hb : b ≤ 2*T) :
    |model b - model a - (b-a)*rate T| ≤ (b-a)*2 := by
  rcases hab.eq_or_lt with rfl|h
  · simp
  have hp := ht.trans_le ha
  obtain ⟨t,ht',he⟩ := exists_hasDerivAt_eq_slope model slopeAt h
    (fun t ht => (model_deriv (hp.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => model_deriv (hp.trans ht.1))
  have he' := (eq_div_iff (sub_pos.mpr h).ne').mp he
  rw [← he',mul_comm (slopeAt t),← mul_sub,abs_mul,abs_of_pos (sub_pos.mpr h)]
  exact mul_le_mul_of_nonneg_left
    (slope_bound ht (ha.trans ht'.1.le) (ht'.2.le.trans hb)) (sub_pos.mpr h).le

lemma eventually_serr (rh : RiemannHypothesis) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ T : ℝ in atTop, ∀ t ∈ Set.Icc T (2*T), |Nz t - model t| ≤ β * Real.log T := by
  have hr : RHyp := fun s h0 h1 h => root_re rh (ρ := s) ⟨h,h0,h1⟩
  obtain ⟨A,N,hA⟩ := Serr_littlewood hr
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop N,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop ((2*|A|+1)/β)]
    with T ht hn hll
  intro t h
  have hp : 0 < T := by linarith
  have hl := Real.log_pos (show 1 < T by linarith)
  have hlt := Real.log_le_log hp h.1
  have h₂ := Real.log_le_log (hp.trans_le h.1) h.2
  rw [Real.log_mul (by norm_num) hp.ne'] at h₂
  have h₃ := Real.log_le_log (by norm_num : (0:ℝ) < 2) ht
  have h₄ : (2*|A|+1)/β ≤ Real.log (Real.log t) :=
    hll.trans (Real.log_le_log hl hlt)
  have htll := lt_of_lt_of_le (by positivity : 0 < (2*|A|+1)/β) h₄
  apply (hA t (hn.trans h.1)).trans
  rw [← mul_div_assoc,div_le_iff₀ htll]
  have h₅ := (div_le_iff₀ hβ).mp h₄
  calc
    _ ≤ |A| * Real.log t := mul_le_mul_of_nonneg_right (le_abs_self _) (hl.le.trans hlt)
    _ ≤ |A| * (2*Real.log T) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h₅ hl.le]

theorem accurate (rh : RiemannHypothesis) (hh : 1 ≤ H) :
    ∀ᶠ T : ℝ in atTop, ∀ G : Finset ℝ, Complete T G → Accurate T H G := by
  have hh' : 0 < H := by linarith
  filter_upwards [eventually_gt_atTop (0:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2*H^2),
    eventually_serr rh (show 0 < 1/H^2 by positivity)] with T ht hl hs
  intro G hg a b ha hab hb
  have h₁ := hs a ⟨ha,hab.trans hb⟩
  have h₂ := hs b ⟨ha.trans hab,hb⟩
  have h₃ := model_increment ht ha hab hb
  have h₄ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity : 0 < H^2)).mpr hl)
    (sub_nonneg.mpr hab)
  rw [number_eq rh ht.le hg ha hab hb,abs_le]
  rw [one_div,inv_mul_eq_div] at h₁ h₂
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2,h₄]

end

section
/- The reference interval is right-closed. At the upper end of the
dyadic band we charge all its mass to the last unit interval. -/

open Finset

variable {T H X D p q w : ℝ} {G : Finset ℝ}

lemma rate_bounds (ht : 4 ≤ T) : 0 ≤ rate T ∧ rate T ≤ Real.log T := by
  have hl := Real.log_pos (show 1 < T by linarith)
  exact ⟨by unfold rate; positivity,div_le_self hl.le (by linarith [Real.pi_gt_three])⟩

lemma number_upper (ht : 4 ≤ T) (hh : 1 ≤ H) (hg : Accurate T H G)
    {a b : ℝ} (ha : T ≤ a) (hab : a ≤ b) (hb : b ≤ 2*T) :
    number G a b ≤ (2*(b-a)+2)*Real.log T := by
  have hl := Real.log_pos (show 1 < T by linarith)
  have hr := (rate_bounds ht).2
  have he : Real.log T / H^2 ≤ Real.log T := div_le_self hl.le (one_le_pow₀ hh)
  linarith only [(abs_le.mp (hg a b ha hab hb)).2,
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_left he (show 0 ≤ b-a+2 by linarith)]

lemma total_wt (ht : 4 ≤ T) (hh : 1 ≤ H) (hc : Complete T G) (hg : Accurate T H G) :
    (∑ y ∈ G, wt y) ≤ 3*T*Real.log T := by
  have he : number G T (2*T) = ∑ y ∈ G, wt y := by
    have hf : G.filter (fun y => T < y ∧ y ≤ 2*T) = G := by
      apply filter_true_of_mem
      intro y hy
      obtain ⟨h₁,h₂,_⟩ := (hc.1 y).mp hy
      exact ⟨h₁,by linarith⟩
    rw [number,hf]
    rfl
  rw [← he]
  refine (number_upper ht hh hg le_rfl (by linarith) le_rfl).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by linarith))

lemma last_wt (ht : 4 ≤ T) (hh : 1 ≤ H) (hc : Complete T G) (hg : Accurate T H G) :
    (∑ y ∈ G.filter (fun y => 2*T-1 < y), wt y) ≤ 4 * Real.log T := by
  have he : G.filter (fun y => 2*T-1 < y ∧ y ≤ 2*T) = G.filter (fun y => 2*T-1 < y) := by
    ext y
    rw [mem_filter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by linarith [((hc.1 y).mp h.1).2.1]⟩⟩
  have hu := number_upper ht hh hg (a := 2*T-1) (b := 2*T) (by linarith) (by linarith) le_rfl
  rw [number,he] at hu
  exact hu.trans_eq (by ring)

lemma wide_number (G : Finset ℝ) (hx : 0 < X) (H y : ℝ) :
    tally G X (wide (X/H)) y = number G y (y+1/H) := by
  rw [tally,number,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  have he : - (X/H) ≤ X*(y-z) ∧ X*(y-z) < 0 ↔ y < z ∧ z ≤ y+1/H := by
    rw [show -(X/H) = X*(-(1/H)) by ring,mul_le_mul_iff_right₀ hx,
      show X*(y-z) < 0 ↔ y-z < 0 by
        simpa only [mul_zero] using (mul_lt_mul_iff_right₀ hx : X*(y-z) < X*0 ↔ y-z < 0)]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [wide,if_congr he rfl rfl]
  split <;> simp [wt]

lemma wide_interior (ht : 4 ≤ T) (hh : 1 ≤ H) (hg : Accurate T H G)
    (h : Matched p q (scaleX T/H) w) (hl : q-p ≤ D*H)
    {y : ℝ} (hy : T ≤ y) (hy' : y ≤ 2*T-1) :
    |w * tally G (scaleX T) (wide (scaleX T/H)) y - w * (1/H * rate T)| ≤ 12*D := by
  have hp : 0 < H := by linarith
  have hlog := Real.log_pos (show 1 < T by linarith)
  have hx : 0 < scaleX T := by unfold scaleX; positivity
  have hr : 1/H ≤ 1 := div_le_self (by norm_num) hh
  have ha := hg y (y+1/H) hy (le_add_of_nonneg_right (by positivity)) (by linarith)
  rw [show y+1/H-y=1/H by ring] at ha
  rw [wide_number _ hx,← mul_sub,abs_mul,abs_of_nonneg h.nonneg]
  calc
    _ ≤ w * ((1/H+2)*(Real.log T/H^2)) := mul_le_mul_of_nonneg_left ha h.nonneg
    _ ≤ w * (3*(Real.log T/H^2)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h.nonneg
    _ = 12*((q-p)/H) := by rw [← h.balance]; unfold scaleX; ring
    _ ≤ 12*D := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mpr hl) (by norm_num)

lemma wide_end (ht : 4 ≤ T) (hh : 1 ≤ H) (hc : Complete T G) (hg : Accurate T H G)
    (h : Matched p q (scaleX T/H) w) {y : ℝ} (hy : 2*T-1 < y) :
    |w * tally G (scaleX T) (wide (scaleX T/H)) y - w * (1/H * rate T)| ≤ 5*Real.log T := by
  have hp : 0 < H := by linarith
  have hlog := Real.log_pos (show 1 < T by linarith)
  have hx : 0 < scaleX T := by unfold scaleX; positivity
  have hr : 1/H ≤ 1 := div_le_self (by norm_num) hh
  have ha : number G y (y+1/H) ≤ 4*Real.log T := by
    refine le_trans ?_ (last_wt ht hh hc hg)
    unfold number
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => wt_nonneg z)
    intro z hz
    obtain ⟨hz,hz',_⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hy.trans hz'⟩
  have hb : 0 ≤ number G y (y+1/H) := sum_nonneg fun _ _ => by positivity
  have hu := mul_le_of_le_one_left hb h.small
  have hh₁ := (rate_bounds ht).1
  have hh₂ := ((mul_le_of_le_one_left hh₁ hr).trans (rate_bounds ht).2)
  have hw := mul_le_of_le_one_left (show 0 ≤ 1/H * rate T by positivity) h.small
  rw [wide_number _ hx,abs_le]
  constructor <;> linarith only [ha,hu,hh₂,hw,hlog,mul_nonneg h.nonneg hb,
    mul_nonneg h.nonneg (show 0 ≤ 1/H * rate T by positivity)]

theorem wide_sum (ht : 4 ≤ T) (hh : 1 ≤ H) (hd : 1 ≤ D)
    (hc : Complete T G) (hg : Accurate T H G)
    (h : Matched p q (scaleX T/H) w) (hl : q-p ≤ D*H) :
    (∑ y ∈ G, wt y * |w * tally G (scaleX T) (wide (scaleX T/H)) y -
      4*(q-p)/(2*Real.pi)|) ≤ (36*D+20)*(T*Real.log T) := by
  have hlog := Real.log_pos (show 1 < T by linarith)
  have hd' : 0 < D := by linarith
  have he : 4*(q-p)/(2*Real.pi) = w*(1/H * rate T) := by
    rw [← h.balance]
    unfold rate scaleX
    ring
  rw [he]
  calc
    _ ≤ ∑ y ∈ G, wt y * (12*D + if 2*T-1 < y then 5*Real.log T else 0) := by
      refine sum_le_sum fun y hy => mul_le_mul_of_nonneg_left ?_ (wt_nonneg _)
      split
      · rename_i hlast
        exact (wide_end ht hh hc hg h hlast).trans (le_add_of_nonneg_left (by positivity))
      · rename_i hint
        rw [add_zero]
        exact wide_interior ht hh hg h hl ((hc.1 _).mp hy).1.le (not_lt.mp hint)
    _ = (∑ y ∈ G, wt y) * (12*D) +
        (∑ y ∈ G.filter (fun y => 2*T-1 < y), wt y) * (5*Real.log T) := by
      simp only [sum_mul,sum_filter,mul_add,mul_ite,ite_mul,zero_mul,mul_zero,sum_add_distrib]
    _ ≤ 3*T*Real.log T * (12*D) + 4*Real.log T * (5*Real.log T) := add_le_add
      (mul_le_mul_of_nonneg_right (total_wt ht hh hc hg) (by positivity))
        (mul_le_mul_of_nonneg_right (last_wt ht hh hc hg) (by positivity))
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right
        (Real.log_le_self (show 0 ≤ T by linarith)) hlog.le]

end

/- Both orientations of the original half-open interval are allowed. -/

open MeasureTheory Filter Finset

def mark (H a b s d : ℝ) : ℝ :=
  if a < s*(4*d)/H ∧ s*(4*d)/H ≤ b then 1 else 0

lemma mark_eq (G : Finset ℝ) (T H a b y s : ℝ) :
    halfDisc G T H a b y s =
      |tally G (scaleX T) (mark H a b s) y - H*(b-a)/(2*Real.pi)| := by
  have he (v : ℝ) : 4*(scaleX T*(y-v)) = Real.log T*(y-v) := by unfold scaleX; ring
  rw [halfDisc,tally,sum_filter]
  simp only [mark,he,mul_ite,mul_one,mul_zero,wt]

variable {T D H p q a b s w : ℝ} {G : Finset ℝ}

lemma mark_box (hh : 1 ≤ H) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D) (hs : |s| = 1) :
    ∃ p q : ℝ, -(D*H) ≤ p ∧ p ≤ q ∧ q ≤ D*H ∧ q-p ≤ D*H ∧
      4*(q-p) = H*(b-a) ∧ Box p q (mark H a b s) := by
  have hp : 0 < H := by linarith
  have h₁ := mul_nonneg ha hp.le
  have h₂ := mul_le_mul_of_nonneg_right hab hp.le
  have h₃ := mul_le_mul_of_nonneg_right hb hp.le
  have hv (d t : ℝ) : mark H a b t d = 0 ∨ mark H a b t d = 1 := by
    unfold mark
    split <;> simp
  rcases (abs_eq (show (0:ℝ) ≤ 1 by norm_num)).mp hs with rfl|rfl
  · refine ⟨a*H/4,b*H/4,by linarith,by linarith,by linarith,by linarith,by ring,
      (fun d => hv d 1),?_,?_⟩
    · intro d hl hr
      apply ite_eq_left
      rw [one_mul,lt_div_iff₀ hp,div_le_iff₀ hp]
      constructor <;> linarith
    · intro d hout
      apply ite_eq_right
      rw [one_mul,lt_div_iff₀ hp,div_le_iff₀ hp]
      rintro ⟨h₄,h₅⟩
      rcases hout with h|h <;> linarith
  · refine ⟨-(b*H/4),-(a*H/4),by linarith,by linarith,by linarith,by linarith,by ring,
      (fun d => hv d (-1)),?_,?_⟩
    · intro d hl hr
      apply ite_eq_left
      rw [lt_div_iff₀ hp,div_le_iff₀ hp]
      constructor <;> linarith
    · intro d hout
      apply ite_eq_right
      rw [lt_div_iff₀ hp,div_le_iff₀ hp]
      rintro ⟨h₄,h₅⟩
      rcases hout with h|h <;> linarith

lemma eventually_large (A C : ℝ) (ha : 0 ≤ A) (hc : 0 ≤ C) :
    ∀ᶠ j : ℕ in atTop, A*(21+4*((80*j:ℕ):ℝ)) + C ≤ (2:ℝ)^(20*j) := by
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (show (1:ℝ) < 2 by norm_num)).eventually_ge_atTop (320*A+C)] with j hj
  have hj' : 1+(j:ℝ) ≤ (2:ℝ)^j := by
    simpa only [mul_one,one_add_one_eq_two] using
      one_add_mul_le_pow (show (-2:ℝ) ≤ 1 by norm_num) j
  calc
    _ ≤ (320*A+C)*(1+(j:ℝ)) := by
      push_cast
      linarith only [ha,mul_nonneg hc (Nat.cast_nonneg (α := ℝ) j)]
    _ ≤ (2:ℝ)^j * 2^j := mul_le_mul hj hj' (by positivity) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma short_bound {B : ℝ} {j : ℕ} (h : Matched p q (scaleX T/H) w)
    {f : ℝ → ℝ} (hf : Box p q f)
    (hs : area G (scaleX T) + cost G (scaleX T) (delta p q (scaleX T/H) w) ≤
      B*(21+4*(j:ℝ))*(T*Real.log T)) :
    (∑ y ∈ G, wt y * |tally G (scaleX T) f y - w * tally G (scaleX T) (wide (scaleX T/H)) y|) ≤
      ((128*moment+1)*B/mass)*(21+4*(j:ℝ))*(T*Real.log T) := by
  have hn : 0 ≤ cost G (scaleX T) (delta p q (scaleX T/H) w) :=
    intervalIntegral.integral_nonneg (by norm_num)
      (fun _ _ => mul_nonneg (ZeroWindows.energy_nonneg _ _) (sq_nonneg _))
  have hm : 1 ≤ 128*moment+1 := by linarith [moment_nonneg]
  apply le_of_mul_le_mul_left _ mass_pos
  refine (dual_sharp G (scaleX T) h hf).trans ?_
  have hb := mul_le_mul_of_nonneg_left hs (show 0 ≤ 128*moment+1 by linarith)
  refine le_trans ?_ (hb.trans_eq ?_)
  · rw [mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left hn hm)
  · have hne := mass_pos.ne'
    field_simp

lemma combine (ht : 4 ≤ T) (hd : 1 ≤ D) (hh : 1 ≤ H) (hg : Complete T G)
    (hgood : Accurate T H G) {U : ℝ} (hx : D*H*H ≤ scaleX T)
    (hspec : ∀ p q w : ℝ, Matched p q (scaleX T/H) w → q-p ≤ D*H → Box p q (mark H a b s) →
      (∑ y ∈ G, wt y * |tally G (scaleX T) (mark H a b s) y -
        w * tally G (scaleX T) (wide (scaleX T/H)) y|) ≤ U * (T*Real.log T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D) (hs : |s| = 1) :
    (∑ y ∈ G, wt y * halfDisc G T H a b y s) ≤
      (U+(36*D+20))*(T*Real.log T) := by
  obtain ⟨p,q,hp,hpq,hq,hl,he,hf⟩ := mark_box hh ha hab hb hs
  have hp' : 0 < H := by linarith
  have hr : D*H ≤ scaleX T/H := (le_div_iff₀ hp').mpr hx
  have hd' : 0 < D := by linarith
  have hr' : 0 < scaleX T/H := lt_of_lt_of_le (by positivity) hr
  let w := (q-p)/(scaleX T/H)
  have h : Matched p q (scaleX T/H) w :=
    ⟨hpq,hr',by linarith,hq.trans hr,div_nonneg (sub_nonneg.mpr hpq) hr'.le,
      (div_le_iff₀ hr').mpr (by rw [one_mul]; exact hl.trans hr),div_mul_cancel₀ _ hr'.ne'⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (hspec p q w h hl hf) (wide_sum ht hh hd hg hgood h hl))
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [mark_eq,he,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (wt_nonneg _)

end Counts

open Counts Filter

theorem average_counts (rh : RiemannHypothesis) (D : ℝ) (hd : 1 ≤ D) :
    ∀ᶠ j : ℕ in Filter.atTop, ∀ᶠ T : ℝ in Filter.atTop, ∀ G : Finset ℝ, Complete T G →
      ∀ a b s : ℝ, 0 ≤ a → a ≤ b → b ≤ D → |s| = 1 →
        (∑ y ∈ G, (mult y:ℝ) * halfDisc G T (width j) a b y s) ≤
          (2:ℝ)^(20*j) * (T * Real.log T) := by
  obtain ⟨B,hb,hspec⟩ := spectrum_bound rh hd
  let A := (128*moment+1)*B/mass
  have hA : 0 ≤ A := by
    have hm := moment_nonneg
    have hp := mass_pos
    unfold A
    positivity
  filter_upwards [eventually_large A (36*D+20) hA (by linarith)] with j hj
  have hh : 1 ≤ width j := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  filter_upwards [eventually_ge_atTop (4:ℝ),accurate rh hh,
    Real.tendsto_log_atTop.eventually_ge_atTop (4*(D*width j*width j))] with T ht hg hl
  intro G hc a b s ha hab hb' hs
  have ht' : 0 < T := by linarith
  have hlog := Real.log_pos (show 1 < T by linarith)
  have hx : D*width j*width j ≤ scaleX T := by unfold scaleX; linarith
  have hx' : D*width j ≤ scaleX T :=
    (le_mul_of_one_le_right (show 0 ≤ D*width j by
      linarith [one_le_mul_of_one_le_of_one_le hd hh]) hh).trans hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ T*Real.log T))
  refine combine ht hd hh hc (hg G hc) hx ?_ ha hab hb' hs
  intro p q w h hlen hf
  exact short_bound h hf (hspec T ht G hc (80*j) hx' p q w h hlen)

end Annulus
