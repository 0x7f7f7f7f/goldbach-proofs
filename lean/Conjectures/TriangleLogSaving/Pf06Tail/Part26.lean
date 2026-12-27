import Conjectures.TriangleLogSaving.Pf06Tail.Part25
import Conjectures.TriangleLogSaving.Pf06Tail.Part17

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

theorem log_quota : ∀ᶠ X : ℕ in atTop, 32768*(L X)^8 ≤ quota X := by
  filter_upwards [size_economy,quota_factor,good_logs,height_eventually] with X s q i j
  have l := i.2.1
  have t : 65536*(L X)^8 ≤ exp (L X/2) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_exp,log_mul (by norm_num)
      (by positivity),log_pow,show log (L X) = F X from rfl]
    push_cast
    have h : 100000*F X ≤ L X := j.roomy
    have f : 1000000000000 ≤ F X := j.high
    linarith only [h,f,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<65536)]
  have y : base X ≤ 2*quota X := (div_le_iff₀ l).mpr (by linarith only [q])
  linarith only [t,s.2.2.1,y]

theorem masks_total : ∀ᶠ X : ℕ in atTop,
    (((range (cols X 2)).powerset.card):ℝ) ≤ 16*(L X)^4*quota X := by
  filter_upwards [critical_width,good_logs,eventually_size,quota_factor] with X a g v q
  have x : (0:ℝ) < X := by exact_mod_cast (Nat.zero_lt_of_lt g.1)
  have l := g.2.1
  rw [card_powerset,card_range,Nat.cast_pow,Nat.cast_ofNat]
  have y : (2:ℝ)^cols X 2 ≤ (X:ℝ)*(L X)^2 := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_mul x.ne' (by positivity),log_pow]
    push_cast
    exact a 2 (by norm_num) le_rfl
  have n : (X:ℝ) ≤ 8*size X*L X := v.2.2.1
  have b : (X:ℝ) ≤ 16*(L X)^2*quota X := by
    linarith only [n,mul_le_mul_of_nonneg_right q l.le]
  exact y.trans ((mul_le_mul_of_nonneg_right b (sq_nonneg _)).trans_eq (by ring))

def Roundable (k m : ℕ) (R : ℝ) :=
  2 ≤ (m:ℝ)/R ∧ (m:ℝ)*((range k).powerset.card:ℝ)*(2048*m) ≤ ((m:ℝ)/R)^4

theorem roundable {θ : ℝ} (b : θ ≤ 1) : ∀ᶠ X : ℕ in atTop,
    Roundable (cols X 2) (quota X) (saving θ X) := by
  filter_upwards [masks_total,log_quota,good_logs,size_economy] with X a t g s
  have l := g.2.1
  have p : 0 < saving θ X := exp_pos _
  have u : saving θ X ≤ L X := by
    rw [saving_log l]
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le s.1 b
  have e : L X ≤ (L X)^8 := by simpa using pow_le_pow_right₀ s.1 (by decide : 1 ≤ 8)
  refine ⟨(le_div_iff₀ p).mpr (by linarith only [u,e,t,l]),?_⟩
  rw [div_pow,le_div_iff₀ (by positivity)]
  have w := mul_le_mul a (pow_le_pow_left₀ p.le u 4) (by positivity) (by positivity)
  have y : ((range (cols X 2)).powerset.card:ℝ)*2048*saving θ X^4 ≤ (quota X:ℝ)^2 := by
    linarith only [w,mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α := ℝ) (quota X))]
  linarith only [mul_le_mul_of_nonneg_right y (sq_nonneg (quota X:ℝ))]

variable {X k z h m : ℕ} {D : Masks} {R : ℝ}

theorem Progress.accuracy (s : Progress X k z h m m D R)
    (y : Roundable k m R) :
    ∃ A B : Finset ℕ, Choice X z m D A B ∧
      ∀ U ∈ (range k).powerset, |(rawRead A U:ℝ) - rawRead B U| ≤ 3*(m/R) := by
  obtain ⟨A,B,g,a,_,u,v⟩ := s
  rw [sub_self] at v
  refine ⟨A,B,a,?_⟩
  intro U t
  have l := ((energy_controls t).trans v).trans y.2
  have b := le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (show (0:ℝ) ≤ m/R by
    linarith only [y.1]) l
  have p := abs_le.mp (u U t)
  unfold residual at b
  have e := abs_le.mp b
  exact abs_le.mpr (by constructor <;> linarith only [e.1,e.2,p.1,p.2,y.1])

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

def lanes (M : ℕ) := M^2
def letters (X : ℕ) := ⌈exp (F X/8)⌉₊
def bins (X : ℕ) := (letters X)^2
def scaleCount (M X : ℕ) := ⌊L X/(16*M)⌋₊
def amplitude (M X : ℕ) (i : Fin (scaleCount M X)) : ℝ := (L X)^4 * exp M ^ i.val
def ceiling (X : ℕ) := exp (L X/4)
def baseSize (X : ℕ) := (size X:ℝ)/(64*bins X)

variable {r M X : ℕ}

structure Pace (r M : ℕ) : Prop where
  many : 65536 ≤ (M:ℝ)
  ratio : 16*lanes M*rate r ≤ exp M - 1

theorem choose_pace (r : ℕ) (C : ℝ) : ∃ M, Pace r M ∧ C ≤ (M:ℝ)/2048 := by
  obtain ⟨M,x⟩ := exists_nat_gt (max (65536 + 96*rate r) (2048*C))
  obtain ⟨p,v⟩ := max_lt_iff.mp x
  have y : 0 ≤ rate r := by unfold rate; positivity
  have q : 65536 ≤ (M:ℝ) := by linarith
  have d := Real.pow_div_factorial_le_exp M (Nat.cast_nonneg _) 3
  norm_num [Nat.factorial] at d
  refine ⟨M,⟨q,?_⟩,by linarith only [v]⟩
  rw [lanes,Nat.cast_pow]
  have z := mul_le_mul_of_nonneg_right (show 96*rate r + 6 ≤ (M:ℝ) by linarith)
    (sq_nonneg (M:ℝ))
  nlinarith only [z,d,show 1 ≤ (M:ℝ)^2 by nlinarith]

theorem range_powers {t : ℕ} (k : Fin t) (R : ℝ) :
    ∑ i ∈ Iio k, R^i.val = ∑ i ∈ range k.val, R^i := by
  refine sum_bij (fun i _ => i.val) (fun i hi => mem_range.mpr (show i < k from mem_Iio.mp hi))
    (fun _ _ _ _ e => Fin.ext e) ?_ (fun _ _ => rfl)
  intro a ha
  have p := mem_range.mp ha
  exact ⟨⟨a,p.trans k.isLt⟩,mem_Iio.mpr p,rfl⟩

theorem Pace.spaced (s : Pace r M) (X : ℕ) :
    Spaced (lanes M) (rate r) (amplitude M X) := by
  intro k
  let R := exp M
  have m : 0 ≤ ∑ i ∈ range k.val, R^i := sum_nonneg fun _ _ => pow_nonneg (exp_pos _).le _
  have p := mul_le_mul_of_nonneg_left s.ratio m
  rw [geom_sum_mul] at p
  simp only [amplitude,← mul_sum,range_powers]
  linarith only [mul_le_mul_of_nonneg_left p (show 0 ≤ (L X)^4 by positivity),
    show 0 ≤ (L X)^4 by positivity]

theorem letter_log (X : ℕ) : F X/8 ≤ log (letters X) := by
  have i : exp (F X/8) ≤ (letters X:ℝ) := Nat.le_ceil _
  simpa only [log_exp] using log_le_log (exp_pos _) i

theorem letters_top : Tendsto letters atTop atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp
    (F_top.atTop_div_const (by norm_num : (0:ℝ) < 8)))

theorem bins_top : Tendsto bins atTop atTop := by
  exact tendsto_atTop_mono (fun X => Nat.le_self_pow (by decide : 2 ≠ 0) (letters X)) letters_top

theorem bins_limit : ∀ᶠ X : ℕ in atTop, ((bins X:ℝ)^3 ≤ L X) := by
  filter_upwards [F_top.eventually (eventually_ge_atTop 64),good_logs] with X f l
  have y : 1 ≤ exp (F X/8) := Real.one_le_exp_iff.mpr (by linarith)
  have k : (letters X:ℝ) ≤ 2*exp (F X/8) := by
    have u : (letters X:ℝ) < exp (F X/8) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    linarith
  rw [bins,Nat.cast_pow,← pow_mul]
  apply le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) k _)
  rw [← log_le_log_iff (by positivity) l.2.1,log_pow,log_mul (by norm_num)
    (exp_pos _).ne',log_exp,show log (L X) = F X from rfl]
  push_cast
  linarith [Real.log_two_lt_d9]

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal
variable {M X r : ℕ}

theorem Pace.scales (s : Pace r M) (p : 32*(M:ℝ) ≤ L X) :
    L X ≤ 32*(M:ℝ)*scaleCount M X ∧ (scaleCount M X:ℝ)*(16*M) ≤ L X ∧
    (scaleCount M X:ℝ) ≤ L X := by
  have t : 0 < (M:ℝ) := by linarith only [s.many]
  have y : 0 ≤ L X := by linarith
  have u : (scaleCount M X:ℝ)*(16*M) ≤ L X :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have l : L X/(16*M) < (scaleCount M X:ℝ)+1 := Nat.lt_floor_add_one _
  have g := (div_lt_iff₀ (by positivity : (0:ℝ) < 16*M)).mp l
  exact ⟨by linarith,u,by nlinarith only [u,s.many,Nat.cast_nonneg (α := ℝ) (scaleCount M X)]⟩

theorem error_log {t h E : ℕ} (a : 64 ≤ L X) (p : (t:ℝ) ≤ L X)
    (q : (h:ℝ) ≤ L X) (e : (E:ℝ) ≤ (L X)^2) :
    log ((2*(t*h*E)+1:ℕ):ℝ) ≤ 5*F X := by
  have u : 1 ≤ L X := by linarith
  have b : (0:ℝ) < L X := by linarith
  have k : (t:ℝ)*h*E ≤ L X*L X*((L X)^2) := by gcongr
  have m : ((2*(t*h*E)+1:ℕ):ℝ) ≤ L X ^ 5 := by
    push_cast
    have l := mul_le_mul_of_nonneg_right a (pow_nonneg b.le 4)
    linarith only [k,l,one_le_pow₀ u (n := 4)]
  have v := log_le_log (by positivity) m
  rw [log_pow] at v
  norm_num [F] at v ⊢
  exact v

theorem Pace.more (s : Pace r M) (f : 0 < F X)
    (a : 64 ≤ L X) (p : 32*(M:ℝ) ≤ L X) (b : (lanes M:ℝ) ≤ L X)
    {d E : ℕ} (u : (d:ℝ) ≤ ((M:ℝ)/2048)*L X) (e : (E:ℝ) ≤ (L X)^2) :
    (2*(scaleCount M X*lanes M*E)+1)^d < ((letters X)^lanes M)^(scaleCount M X) := by
  have t := s.scales p
  have l : 0 < L X := by linarith
  have z : 0 < letters X := Nat.ceil_pos.mpr (exp_pos _)
  have y := error_log a t.2.2 b e
  let m := 2*(scaleCount M X*lanes M*E)+1
  have v : (d:ℝ)*log (m:ℝ) ≤ ((M:ℝ)/2048)*L X*(5*F X) :=
    (mul_le_mul_of_nonneg_left y (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right u (by positivity))
  have w : ((M:ℝ)/2048)*L X*(5*F X) < (scaleCount M X:ℝ) * (lanes M * (F X/8)) := by
    rw [lanes,Nat.cast_pow]
    have g := mul_le_mul_of_nonneg_right t.1 (show 0 ≤ (M:ℝ)*F X by positivity)
    have k := mul_pos (show 0 < (M:ℝ) by linarith only [s.many]) (mul_pos l f)
    linarith only [g,k]
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,← log_lt_log_iff (by positivity)
      (by positivity),log_pow,log_pow,log_pow]
  exact (v.trans_lt w).trans_le (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (letter_log X) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

variable {M X r : ℕ}

theorem quota_room : ∀ᶠ X : ℕ in atTop, (L X)^2 * ceiling X ≤ (quota X:ℝ)/2 := by
  filter_upwards [size_economy,quota_factor,good_logs,height_eventually]
    with X s q i j
  have l := i.2.1
  have u : base X ≤ 2*quota X := (div_le_iff₀ l).mpr (by linarith only [q])
  have v : 4 * ((L X)^2 * ceiling X) ≤ exp (L X/2) := by
    unfold ceiling
    rw [← log_le_log_iff (by positivity) (exp_pos _),log_exp,log_mul (by norm_num)
      (by positivity),log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp,
      show log (L X) = F X from rfl]
    push_cast
    have a : 100000*F X ≤ L X := j.roomy
    have b : 1000000000000 ≤ F X := j.high
    linarith only [a,b,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [v,s.2.2.1,u]

structure Horizon (M r X : ℕ) : Prop where
  first : 64 ≤ L X
  second : 0 < F X
  slack : 64*F X ≤ L X
  scale : 32*(M:ℝ) ≤ L X
  group : (lanes M:ℝ) ≤ L X
  amount : rate r ≤ L X
  length : width (lanes M) (rate r) ≤ L X
  degree : 2*(r:ℝ) ≤ L X
  energy : 32*(r:ℝ)^4 ≤ L X
  count : lanes M * r ≤ letters X
  high : 128 ≤ (bins X:ℝ)
  low : (bins X:ℝ)^3 ≤ L X
  window : 2*(16*lanes M*(r:ℝ)^2)^2*r ≤ bins X
  quota : (L X)^2*ceiling X ≤ (PF06.quota X:ℝ)/2
  prime : 0 < size X
  few : 2*PF06.quota X ≤ size X

theorem horizon (M r : ℕ) : ∀ᶠ X : ℕ in atTop, Horizon M r X := by
  have B : Tendsto (fun X => (bins X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp bins_top
  filter_upwards [height_eventually,good_logs,bins_limit,quota_room,size_economy,
    eventually_quota,L_top.eventually (eventually_ge_atTop 64),
    L_top.eventually (eventually_ge_atTop (32*(M:ℝ))),
    L_top.eventually (eventually_ge_atTop (lanes M:ℝ)),
    L_top.eventually (eventually_ge_atTop (rate r)),
    L_top.eventually (eventually_ge_atTop (width (lanes M) (rate r))),
    L_top.eventually (eventually_ge_atTop (2*(r:ℝ))),
    L_top.eventually (eventually_ge_atTop (32*(r:ℝ)^4)),
    letters_top.eventually (eventually_ge_atTop (lanes M*r)),
    B.eventually (eventually_ge_atTop 128),
    B.eventually (eventually_ge_atTop (2*(16*lanes M*(r:ℝ)^2)^2*r))]
    with X y i z q g p a b c d e f k l m n
  have u : 100000*F X ≤ L X := y.roomy
  exact ⟨a,i.2.2,by linarith only [u,i.2.2],b,c,d,e,f,k,l,m,z,n,q,g.2.1,p.2⟩

theorem Horizon.bin_le (a : Horizon M r X) : (bins X:ℝ) ≤ L X := by
  have p : 1 ≤ (bins X:ℝ) := by linarith only [a.high]
  exact (le_self_pow₀ p (by decide : 3 ≠ 0)).trans a.low

theorem Horizon.window_le (a : Horizon M r X) :
    (Fintype.card (Windows (lanes M) (letters X) r):ℝ) ≤ bins X := by
  simp only [Windows,Slot,Fintype.card_prod,Fintype.card_fin]
  apply Nat.cast_le.mpr
  rw [bins,sq,mul_right_comm]
  exact Nat.mul_le_mul_right _ a.count

theorem Pace.group (s : Pace r M) : 1 ≤ (lanes M:ℝ) := by
  rw [lanes,Nat.cast_pow]
  exact one_le_pow₀ (by linarith only [s.many])

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

variable {M X r : ℕ}

theorem Horizon.order (a : Horizon M r X) : 1 ≤ L X := by linarith only [a.first]

theorem Horizon.positive (a : Horizon M r X) : 0 < L X := zero_lt_one.trans_le a.order

theorem Horizon.capacity (a : Horizon M r X) : ceiling X ≤ (PF06.quota X:ℝ)/2 :=
  (le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ a.order)).trans a.quota

theorem lower_amplitude (M X : ℕ) (i : Fin (scaleCount M X)) :
    (L X)^4 ≤ amplitude M X i :=
  le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Real.one_le_exp_iff.mpr (Nat.cast_nonneg _)))

theorem square_amplitude (s : Pace r M) (a : Horizon M r X)
    (i : Fin (scaleCount M X)) : (amplitude M X i)^2 ≤ ceiling X := by
  have y : (i.val:ℝ)*(16*M) ≤ L X :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) (by positivity)).trans
      (s.scales a.scale).2.1
  have l := a.positive
  unfold amplitude ceiling
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_mul (by positivity)
    (by positivity),log_pow,log_pow,log_exp,log_exp,show log (L X) = F X from rfl]
  push_cast
  linarith only [a.slack,y]

theorem times_amplitude (s : Pace r M) (a : Horizon M r X)
    (i : Fin (scaleCount M X)) {C : ℝ} (b : C ≤ L X) : C*amplitude M X i ≤ ceiling X := by
  have m := lower_amplitude M X i
  have k := b.trans ((le_self_pow₀ a.order (by decide : 4 ≠ 0)).trans m)
  apply le_trans _ (square_amplitude s a i)
  rw [sq]
  exact mul_le_mul_of_nonneg_right k ((by positivity : 0 ≤ (L X)^4).trans m)

theorem Horizon.items_le (a : Horizon M r X) {ι : Type} [Fintype ι]
    (e : (Fintype.card ι:ℝ) ≤ ((M:ℝ)/2048)*L X) :
    (items ι (Windows (lanes M) (letters X) r):ℝ) ≤ (L X)^2 := by
  unfold items
  push_cast
  linarith only [a.window_le.trans a.bin_le,e,a.first,
    mul_le_mul_of_nonneg_right a.scale a.positive.le,
    mul_le_mul_of_nonneg_right a.first a.positive.le]

theorem parameters {ι : Type} [Fintype ι] (s : Pace r M) (a : Horizon M r X)
    (e : (Fintype.card ι:ℝ) ≤ ((M:ℝ)/2048)*L X) :
    Parameters ι (lanes M) (letters X) r (quota X) (amplitude M X) (ceiling X) := by
  have n := a.items_le e
  have l := a.positive
  have g : 0 < (lanes M:ℝ) := zero_lt_one.trans_le s.group
  refine ⟨(exp_pos _).le,fun i => ?_,s.spaced X,s.more a.second a.first a.scale a.group e n,
    fun i => times_amplitude s a i a.amount,
    fun i => (times_amplitude s a i a.length).trans a.capacity,fun i => ?_⟩
  · exact (pow_pos l 4).trans_le (lower_amplitude _ _ _)
  · rw [le_div_iff₀ (by positivity)]
    apply le_trans _ (lower_amplitude _ _ _)
    apply le_trans (mul_le_mul n (mul_le_mul_of_nonneg_left a.group (by norm_num : (0:ℝ) ≤ 16))
      (by positivity) (by positivity))
    linarith only [mul_le_mul_of_nonneg_right a.first (pow_nonneg l.le 3),pow_nonneg l.le 3]

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

variable {M X r : ℕ}

theorem Horizon.bins_pos (a : Horizon M r X) : 0 < (bins X:ℝ) := by linarith only [a.high]

theorem Horizon.base_pos (a : Horizon M r X) : 0 < baseSize X := by
  have y := a.bins_pos
  have n := a.prime
  unfold baseSize
  positivity

theorem Horizon.base_eq (a : Horizon M r X) :
    64*bins X*baseSize X = (size X:ℝ) := by
  have p := a.bins_pos
  unfold baseSize
  exact mul_div_cancel₀ _ (by positivity)

theorem Horizon.base_small (a : Horizon M r X) : 64*baseSize X ≤ (size X:ℝ) := by
  have s : 1 ≤ (bins X:ℝ) := by linarith only [a.high]
  linarith only [a.base_eq,mul_le_mul_of_nonneg_right s a.base_pos.le]

theorem Horizon.base_large (a : Horizon M r X) :
    2*bins X*PF06.quota X ≤ baseSize X := by
  have g := a.positive
  have n := a.bins_pos
  have q : (PF06.quota X:ℝ)*L X ≤ size X :=
    (le_div_iff₀ g).mp (Nat.floor_le (by positivity))
  have h := mul_le_mul_of_nonneg_right a.high (sq_nonneg (bins X:ℝ))
  have x : 128*(bins X:ℝ)^2 ≤ L X := by linarith only [h,a.low]
  rw [baseSize,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℝ) (PF06.quota X)),q]

theorem Horizon.base_quota (a : Horizon M r X) : (PF06.quota X:ℝ) ≤ baseSize X := by
  have s : 1 ≤ 2*(bins X:ℝ) := by linarith only [a.high]
  exact (le_mul_of_one_le_left (Nat.cast_nonneg _) s).trans a.base_large

theorem deletion_le (k : 0 < r) (s : Pace r M) (a : Horizon M r X) :
    deletion (scaleCount M X) (lanes M) (letters X) r (quota X) (ceiling X) ≤ baseSize X := by
  have l := a.positive
  have c : 0 < ceiling X := exp_pos _
  have e : (lanes M:ℝ)*letters X ≤ bins X := by
    have y := a.window_le
    simp only [Windows,Slot,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at y
    exact (le_mul_of_one_le_right (by positivity)
      (show (1:ℝ) ≤ r by exact_mod_cast k)).trans y
  have y : work (scaleCount M X) (lanes M) (letters X) (ceiling X) ≤ (quota X:ℝ)/2 := by
    simp only [work,Cell,Slot,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    apply le_trans _ a.quota
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (s.scales a.scale).2.2 (e.trans a.bin_le) (by positivity) l.le) c.le
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right a.window_le
    (Nat.cast_nonneg (α := ℝ) (quota X))) y)
  have j : 1 ≤ (bins X:ℝ) := by linarith only [a.high]
  linarith only [a.base_large,
    le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (quota X)) j, Nat.cast_nonneg (α := ℝ) (quota X)]

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

variable {M X r : ℕ} {N : ℝ}

theorem correction_fits (s : Pace r M) (a : Horizon M r X) (n : (size X:ℝ) ≤ 8*N)
    (i : Fin (scaleCount M X)) :
    Correction.Fits N (baseSize X) (lanes M) (amplitude M X i) r := by
  have p := a.positive
  have q : 2*(quota X:ℝ) ≤ size X := by exact_mod_cast a.few
  have v : (quota X:ℝ) ≤ 4*N := by linarith only [n,q]
  refine ⟨s.group,(pow_pos p _).trans_le (lower_amplitude M X i),?_,?_,?_⟩
  · have u := (times_amplitude s a i a.degree).trans a.capacity
    linarith only [u,a.base_quota,a.base_pos]
  · have e := mul_le_mul_of_nonneg_left (square_amplitude s a i)
      (show 0 ≤ 32*(r:ℝ)^4 by positivity)
    have l := a.energy.trans (le_self_pow₀ a.order (by decide : 2 ≠ 0))
    have m := mul_le_mul_of_nonneg_right l (show 0 ≤ ceiling X from (exp_pos _).le)
    linarith only [e,m,v,a.quota,Nat.cast_nonneg (α := ℝ) (quota X)]
  · have e := mul_le_mul_of_nonneg_right a.window a.base_pos.le
    linarith only [a.base_eq,n,e,Nat.cast_nonneg (α := ℝ) (size X)]

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {P : Finset ℕ} {U : ι → Finset ℕ}
  {W : Windows (lanes M) (letters X) r → Finset ℕ}

structure Supply (X r : ℕ) (P : Finset ℕ) {κ : Type} (W : κ → Finset ℕ)
    (U : ι → Finset ℕ) : Prop where
  large : (size X:ℝ) ≤ 4*P.card
  apart : Pairwise (fun i j => Disjoint (W i) (W j))
  many : ∀ i, 2*baseSize X ≤ (P ∩ W i).card
  upper : ∀ i, ((P ∩ W i).card:ℝ) ≤ r*baseSize X
  energy : ∀ Q ⊆ P, ∀ i, (∑ l, (read (fun _ => 1) (Q ∩ W i) (U l))^2) ≤ (r*baseSize X)^2
  spread : ∀ Q ⊆ P, 256*Correction.defect Q U < r*(size X:ℝ)^2

theorem Supply.reduce {κ : Type} {T : κ → Finset ℕ} (u : Supply X r P T U)
    (a : Horizon M r X) (B : Finset ℕ) (b : (B.card:ℝ) ≤ baseSize X) :
    Correction.Room (P \ B) T U r (baseSize X) ∧ (size X:ℝ) ≤ 8*(P \ B).card := by
  have m (S : Finset ℕ) : (S.card:ℝ) ≤ (S \ B).card + (B.card:ℝ) := by
    have w : S ⊆ S \ B ∪ B := by
      intro x hx
      by_cases h : x ∈ B
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    have q := (card_le_card w).trans (card_union_le _ _)
    exact_mod_cast q
  have n : (size X:ℝ) ≤ 8*(P \ B).card := by linarith only [u.large,m P,b,a.base_small]
  have l : 0 < (size X:ℝ) := by exact_mod_cast a.prime
  refine ⟨⟨by linarith only [l,n],a.base_pos,u.apart,?_,u.energy _ sdiff_subset,?_⟩,n⟩
  · intro i
    have h : (P \ B) ∩ T i = (P ∩ T i) \ B := by ext; simp [and_right_comm]
    rw [h]
    exact ⟨by linarith only [m (P ∩ T i),u.many i,b],
      (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (u.upper i)⟩
  · have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l.le n 2) (Nat.cast_nonneg (α := ℝ) r)
    linarith only [h,u.spread (P \ B) sdiff_subset]

theorem exact_supply (s : Pace r M) (a : Horizon M r X) (p : 0 < r)
    (e : (Fintype.card ι:ℝ) ≤ ((M:ℝ)/2048)*L X) (u : Supply X r P W U) :
    ∃ v f, Gain P U (W v) (8*width (lanes M) (rate r)) f ∧
      (quota X:ℝ)/2 ≤ cost P f ∧ cost P f ≤ quota X := by
  apply finite_exact (b := baseSize X) (parameters s a e)
  intro B v
  obtain ⟨q,z⟩ := u.reduce a B (v.trans (deletion_le p s a))
  exact ⟨q,correction_fits s a z⟩

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

def hits (H : Masks) (p : ℕ) := H.filter fun U => p ∈ U

def Degree (H : Masks) (s : ℕ) := ∀ p, (hits H p).card ≤ s

def light (H : Masks) (k : ℕ) := H.filter fun U => 16*U.card ≤ k
def heavy (H : Masks) (k : ℕ) := H.filter fun U => ¬16*U.card ≤ k

variable {H : Masks} {s k : ℕ} {T : Finset ℕ}

theorem Degree.sub {G : Masks} (a : Degree H s) (b : G ⊆ H) : Degree G s :=
  fun p => (card_le_card (filter_subset_filter _ b)).trans (a p)

theorem Degree.incidence (a : Degree H s) (b : ∀ U ∈ H, U ⊆ T) :
    ∑ U ∈ H, U.card ≤ T.card*s := by
  have e (U : Finset ℕ) (h : U ∈ H) : U.card = ∑ p ∈ T, if p ∈ U then 1 else 0 := by
    have y : T.filter (fun p => p ∈ U) = U :=
      ext fun i => by rw [mem_filter,and_iff_right_of_imp (fun q => b U h q)]
    simp only [← sum_filter,y,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  rw [sum_congr rfl e,sum_comm,show T.card*s = ∑ _ ∈ T, s by simp]
  refine sum_le_sum fun p _ => ?_
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
  exact a p

theorem Degree.card (a : Degree H s) (b : ∀ U ∈ H, U ⊆ T) :
    H.card ≤ T.card*s+1 := by
  have u : (H.erase ∅).card ≤ ∑ U ∈ H.erase ∅, U.card := by
    simpa using sum_le_sum (s := H.erase ∅) (fun U h =>
      show 1 ≤ U.card from card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1))
  have v := u.trans ((a.sub (erase_subset _ _)).incidence
    (fun U h => b U (mem_erase.mp h).2))
  rw [card_erase_eq_ite] at v
  split at v <;> omega

theorem Degree.large (a : Degree H s) (b : ∀ U ∈ H, U ⊆ T) (m : T.card ≤ k) :
    (heavy H k).card ≤ 16*s := by
  have u := ((a.sub (show heavy H k ⊆ H from filter_subset _ _)).incidence
    (fun U h => b U (mem_filter.mp h).1)).trans (Nat.mul_le_mul_right s m)
  have y (U : Finset ℕ) (h : U ∈ heavy H k) : k+1 ≤ 16*U.card :=
    Nat.succ_le_iff.mpr (lt_of_not_ge (mem_filter.mp h).2)
  have z := sum_le_sum y
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum] at z
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
  exact (z.trans (Nat.mul_le_mul_left 16 u)).trans (by
    rw [Nat.succ_eq_add_one]
    nlinarith only [Nat.zero_le s])

theorem light_sub (H : Masks) (k : ℕ) : light H k ⊆ H := filter_subset _ _

theorem heavy_sub (H : Masks) (k : ℕ) : heavy H k ⊆ H := filter_subset _ _

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

def delta (z : Finset ℕ × Finset ℕ) := z.1 ∆ z.2

def differences (G H : Masks) := (G ×ˢ H).image delta

variable {H G : Masks} {s k : ℕ} {T V : Finset ℕ}

theorem Degree.multiplicity (a : Degree H s) (b : V.Nonempty) :
    (H.offDiag.filter fun z => delta z = V).card ≤ 2*s := by
  obtain ⟨p,hp⟩ := b
  let L : Finset ℕ → Finset ℕ × Finset ℕ := fun U => (U,U ∆ V)
  let R : Finset ℕ → Finset ℕ × Finset ℕ := fun U => (U ∆ V,U)
  have sub : (H.offDiag.filter fun z => delta z = V) ⊆
      (hits H p).image L ∪ (hits H p).image R := by
    rintro ⟨U,W⟩ e
    obtain ⟨y,z⟩ := mem_filter.mp e
    obtain ⟨u,w,_⟩ := mem_offDiag.mp y
    change U ∆ W = V at z
    rw [← z] at hp
    rcases mem_symmDiff.mp hp with c|c
    · exact mem_union_left _ (mem_image.mpr ⟨U,mem_filter.mpr ⟨u,c.1⟩,by
        simp only [L,← z,symmDiff_symmDiff_cancel_left]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨W,mem_filter.mpr ⟨w,c.1⟩,by
        simp only [R,← z,symmDiff_comm U W,symmDiff_symmDiff_cancel_left]⟩)
  apply le_trans (card_le_card sub)
  apply le_trans (card_union_le _ _)
  rw [two_mul]
  exact Nat.add_le_add (card_image_le.trans (a p)) (card_image_le.trans (a p))

theorem Degree.charge (a : Degree H s) (f : Coeff) :
    ∑ z ∈ H.offDiag, f (delta z)^2 ≤ (2*s:ℝ) * ∑ V ∈ differences H H, f V ^ 2 := by
  let D := H.offDiag.image delta
  have i (z) (hz : z ∈ H.offDiag) : delta z ∈ D := mem_image_of_mem _ hz
  have u : D ⊆ differences H H := by
    apply image_mono
    intro z hz
    exact mem_product.mpr ⟨(mem_offDiag.mp hz).1,(mem_offDiag.mp hz).2.1⟩
  rw [← sum_fiberwise_of_maps_to' i (fun V => f V ^ 2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg u (fun V _ _ => sq_nonneg (f V))) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun V hv => ?_
  have m : V.Nonempty := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
    exact nonempty_iff_ne_empty.mpr fun e => (mem_offDiag.mp hz).2.2 (symmDiff_eq_empty.mp e)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast a.multiplicity m) (sq_nonneg _)

theorem difference_bound (f : Coeff) (H : Masks) (k : ℕ) :
    ∑ V ∈ differences H H, f V ^ 2 ≤
      (∑ V ∈ differences (light H k) (light H k), f V ^ 2) +
      ∑ U ∈ heavy H k, ∑ V ∈ H, f (U ∆ V) ^ 2 := by
  let A := differences (light H k) (light H k)
  let B := differences (heavy H k) H
  have sub : differences H H ⊆ A ∪ B := by
    intro x hx
    obtain ⟨⟨U,V⟩,m,rfl⟩ := mem_image.mp hx
    obtain ⟨u,v⟩ := mem_product.mp m
    by_cases p : 16*U.card ≤ k
    · by_cases q : 16*V.card ≤ k
      · exact mem_union_left _ (mem_image.mpr ⟨(U,V),mem_product.mpr
          ⟨mem_filter.mpr ⟨u,p⟩,mem_filter.mpr ⟨v,q⟩⟩,rfl⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨(V,U),mem_product.mpr
          ⟨mem_filter.mpr ⟨v,q⟩,u⟩,symmDiff_comm V U⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(U,V),mem_product.mpr
        ⟨mem_filter.mpr ⟨u,p⟩,v⟩,rfl⟩)
  have p := sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => sq_nonneg (f x))
  have z : (∑ x ∈ A ∪ B, f x ^ 2) + ∑ x ∈ A ∩ B, f x ^ 2 =
      (∑ x ∈ A, f x ^ 2) + ∑ x ∈ B, f x ^ 2 := sum_union_inter
  have e := sum_nonneg (s := A ∩ B) (fun x _ => sq_nonneg (f x))
  apply p.trans
  apply le_trans ((le_add_of_nonneg_right e).trans z.le)
  apply add_le_add le_rfl
  have y : ∑ V ∈ B, f V ^ 2 ≤ ∑ z ∈ heavy H k ×ˢ H, f (delta z)^2 :=
    sum_image_le_of_nonneg (fun _ _ => sq_nonneg _)
  rw [sum_product] at y
  exact y

end Signal

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

namespace Signal

def family (H : Masks) (i : ↥H) : Finset ℕ := i.val

def tally (Q : Finset ℕ) := read (fun _ => 1) Q

theorem tally_square (Q : Finset ℕ) (U : Finset ℕ) :
    (tally Q U)^2 ≤ (Q.card:ℝ)^2 := by
  have p : |tally Q U| ≤ Q.card := by
    apply (abs_sum_le_sum_abs _ _).trans
    simp [sign_norm]
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) p 2

theorem tally_delta (Q U V : Finset ℕ) :
    tally Q (U ∆ V) = read (signAt U) Q V := by
  simp only [tally,read,one_mul,sign_diff]

theorem defect_sum (Q : Finset ℕ) (H : Masks) :
    Correction.defect Q (family H) = ∑ z ∈ H.offDiag, (tally Q (delta z))^2 := by
  have eq : H.offDiag = (H ×ˢ H).filter (fun z => z.1 ≠ z.2) := by
    ext; simp [and_assoc]
  rw [eq,sum_filter,sum_product,← sum_attach H]
  unfold Correction.defect
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_attach H]
  refine sum_congr rfl fun j _ => ?_
  by_cases e : i = j
  · subst j
    simp [gram,family,read_empty]
  · have t : i.val ≠ j.val := fun q => e (Subtype.ext q)
    simp [gram,e,t,family,tally,delta]

theorem read_family (Q : Finset ℕ) (H : Masks) (f : ℕ → ℝ) :
    (∑ i, (read f Q (family H i))^2) = ∑ V ∈ H, (read f Q V)^2 :=
  sum_attach H (fun V => (read f Q V)^2)

def Controlled (Q : Finset ℕ) (G : Masks) (Z : ℝ) :=
  ∀ f : ℕ → ℝ, (∀ x, |f x| = 1) → ∑ U ∈ G, (read f Q U)^2 ≤ Z^2

variable {Q : Finset ℕ} {H : Masks} {s k : ℕ} {Z : ℝ}

theorem extend (q : Controlled Q (light H k) Z) (m : (heavy H k).card ≤ 16*s)
    (p : (Q.card:ℝ) ≤ Z) (f : ℕ → ℝ) (a : ∀ x, |f x| = 1) :
    (∑ U ∈ H, (read f Q U)^2) ≤ (1+16*s)*Z^2 := by
  have b (U : Finset ℕ) (_ : U ∈ heavy H k) : (read f Q U)^2 ≤ Z^2 := by
    have h : |read f Q U| ≤ Q.card := by
      apply (abs_sum_le_sum_abs _ _).trans
      simp [abs_mul,a,sign_norm]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.trans p) 2
  have y := sum_le_sum b
  rw [sum_const,nsmul_eq_mul] at y
  have g := y.trans (mul_le_mul_of_nonneg_right
    (show ((heavy H k).card:ℝ) ≤ 16*s by exact_mod_cast m) (sq_nonneg _))
  rw [← sum_filter_add_sum_filter_not H (fun U => 16*U.card ≤ k),add_mul,one_mul]
  exact add_le_add (q f a) g

def factor (s : ℕ) : ℝ := 2*s*(1+16*s*(1+16*s))

theorem defect_le (a : Degree H s) (m : (heavy H k).card ≤ 16*s) (p : (Q.card:ℝ) ≤ Z)
    (q : Controlled Q (light H k) Z)
    (d : Controlled Q (differences (light H k) (light H k)) Z) :
    Correction.defect Q (family H) ≤ factor s * Z^2 := by
  rw [defect_sum]
  have u (U : Finset ℕ) (_ : U ∈ heavy H k) :
      (∑ V ∈ H, (tally Q (U ∆ V))^2) ≤ (1+16*s)*Z^2 := by
    simp only [tally_delta]
    exact extend q m p (signAt U) (sign_norm U)
  have g := sum_le_sum u
  rw [sum_const,nsmul_eq_mul] at g
  have v := g.trans (mul_le_mul_of_nonneg_right
    (show ((heavy H k).card:ℝ) ≤ 16*s by exact_mod_cast m) (by positivity))
  have y := d (fun _ => 1) (by simp)
  have z := (difference_bound (tally Q) H k).trans (add_le_add y v)
  apply (a.charge _).trans
  apply le_trans (mul_le_mul_of_nonneg_left z (by positivity))
  unfold factor
  exact le_of_eq (by ring)

end Signal

end
end GoldbachResearchTail.PF06.Balance
