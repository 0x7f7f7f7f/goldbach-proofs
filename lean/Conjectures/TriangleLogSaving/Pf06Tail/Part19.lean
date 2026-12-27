import Conjectures.TriangleLogSaving.Pf06Tail.Part18
import Conjectures.TriangleLogSaving.Pf06Tail.Part03
import Conjectures.TriangleLogSaving.Pf06Tail.Part15

namespace GoldbachResearchTail.PF06
open Filter Real
noncomputable section

namespace Height
variable {L F G : ℝ} (u : Height L F G)
include u

theorem degree_steps {s : ℕ} (hs : (s-1)*chunk L F G ≤ 2*degree L F G) :
    s * log 2 ≤ headroom G + 4 := by
  have p : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have f := u.fp
  have g := u.gp
  have q : 0 < G-2 := by linarith [u.large]
  have h : (s:ℝ)*chunk L F G ≤ 2*(degree L F G:ℝ)+chunk L F G := by
    have t := Nat.mul_le_mul_right (chunk L F G) (show s ≤ s-1+1 by omega)
    rw [add_mul,one_mul] at t
    exact_mod_cast (show s*chunk L F G ≤ 2*degree L F G + chunk L F G by omega)
  by_cases a : 1 ≤ (s:ℝ)
  · have t : ((s:ℝ)-1)*(G-2)*log 2 ≤ headroom G * G := by
      apply le_of_mul_le_mul_right _ u.lp
      have v := mul_le_mul_of_nonneg_left u.chunk_range.1 (by positivity : 0 ≤ ((s:ℝ)-1)*log 2)
      have w := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ F*G*log 2)
      have z := mul_le_mul_of_nonneg_right u.degree_range.2 g.le
      linarith
    apply le_of_mul_le_mul_right _ q
    nlinarith [u.headroom_range.2,u.large,Real.log_two_lt_d9]
  · nlinarith [u.headroom_range.1,Real.log_two_lt_d9]

theorem degree_exp {s : ℕ} (hs : (s-1)*chunk L F G ≤ 2*degree L F G) :
    (2:ℝ)^s * (2^20 * G^3) ≤ F := by
  have f := u.fp
  have g := u.gp
  apply (Real.log_le_log_iff (by positivity) f).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,u.next_log]
  push_cast
  have v := u.degree_steps hs
  unfold headroom at v
  linarith [Real.log_two_lt_d9]

theorem amp_schedule : Schedule L F (reserve L F G) (chunk L F G)
    (2 * degree L F G) (precision L F G) := by
  have e := u.room
  refine ⟨e.big,e.high,e.tiny,e.plenty,e.lower,e.upper,e.joint,e.width,?_⟩
  intro s hs
  have p := u.degree_exp hs
  have f := u.fp
  have g := u.gp
  have q : (1:ℝ) ≤ G^3 := one_le_pow₀ (by linarith [u.large])
  have z : (2:ℝ)^s ≤ F := le_trans (le_mul_of_one_le_right (by positivity)
    (by linarith : 1 ≤ 2^20 * G^3)) p
  refine ⟨?_,z,?_⟩
  · exact le_trans (by exact_mod_cast (Nat.lt_two_pow_self (n := s)).le) z
  · unfold precision
    rw [← mul_div_assoc,div_le_iff₀ f]
    apply le_of_mul_le_mul_right _ g
    linarith [mul_le_mul_of_nonneg_left p u.lp.le,
      mul_le_mul_of_nonneg_right u.reserve_range.1 f.le,mul_pos u.lp f]

theorem amp_budget :
    50 * (fan F G:ℝ)^(degree L F G) ≤ exp (precision L F G) := by
  have h : (0:ℝ) < fan F G := by exact_mod_cast u.fan_pos
  have f := u.fp
  have g := u.gp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_exp]
  apply (le_div_iff₀ f).mpr
  have a := mul_le_mul_of_nonneg_left u.fan_log.2 (by positivity : 0 ≤ degree L F G * F)
  have b := mul_le_mul_of_nonneg_right u.degree_size g.le
  have c := mul_le_mul_of_nonneg_right (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<50)) f.le
  have d : L ≤ L * G^2 := le_mul_of_one_le_right u.lp.le (one_le_pow₀ (by linarith [u.large]))
  linarith [u.roomy]

theorem amp_profit : exp (profit L F G) ≤ (fan F G:ℝ)^(degree L F G) := by
  have p : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have h : (0:ℝ) < fan F G := by exact_mod_cast u.fan_pos
  have f := u.fp
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_exp,Real.log_pow]
  apply (div_le_iff₀ (by positivity : 0 < 2 * F * log 2)).mpr
  have a := mul_le_mul_of_nonneg_left u.fan_log.1
    (by positivity : 0 ≤ degree L F G * (2*F*log 2))
  have b := mul_le_mul_of_nonneg_right u.degree_range.1
    (by linarith [u.headroom_range.1] : 0 ≤ headroom G - 1)
  linarith

end Height
end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Finset Real Filter
noncomputable section

def inspectCount (Y : ℕ) := 2 * breadth (log Y)
def exponentAt (Y : ℕ) := profit (log Y) (log (log Y)) (log (log (log Y)))

theorem inspect_le {Y : ℕ} {F G : ℝ} (u : Height (log Y) F G) :
    (inspectCount Y : ℝ) * 4 ≤ log Y := by
  rw [inspectCount,Nat.cast_mul,Nat.cast_ofNat]
  linarith [u.breadth_range.2]

theorem same_sparse {Y : ℕ} (hy : 0 < Y)
    (u : Height (log Y) (log (log Y)) (log (log (log Y))))
    {A : Finset ℕ} (ha : A ⊆ range Y) (hs : SameColumn (inspectCount Y) A) :
    (A.card:ℝ) * exp (exponentAt Y) ≤ 16 * Y := by
  have z := inspect_le u
  have t := (u.valid hy (k := inspectCount Y) (by linarith [u.lp])).2.1
  obtain ⟨c,sub,big⟩ := late_spec u.amp_space.1 (le_refl (inspectCount Y))
  have s := few_patterns u.amp_schedule (t.subset sub) hy big u.fan_pos u.degree_pos
    (by rw [c]; exact u.amp_space.2) le_rfl u.amp_budget ha sub hs
  exact (mul_le_mul_of_nonneg_left u.amp_profit (Nat.cast_nonneg _)).trans s

theorem positive_sparse : ∀ᶠ Y : ℕ in atTop,
    ((positiveRow Y (inspectCount Y)).card:ℝ) * exp (exponentAt Y) ≤ 16 * Y := by
  classical
  filter_upwards [height_eventually,eventually_ge_atTop 1] with Y u hy
  exact same_sparse hy u (show positiveRow Y (inspectCount Y) ⊆ range Y from filter_subset _ _)
    (same_positive _ _)

theorem critical_size : ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t → log X ≤ cols X t := by
  filter_upwards [eventually_size,eventually_quota,height_eventually] with X hx q u
  obtain ⟨a,b,c,_⟩ := hx
  intro t ht
  have h : 1 ≤ size X := by omega
  have n : 0 < (size X:ℝ) := by exact_mod_cast h
  have l := u.lp
  have r := (column_bounds (by linarith : 1 ≤ log X) h ht).2
  have z := (le_mul_of_one_le_right n.le (Real.one_le_rpow (by linarith : 1 ≤ log X) ht)).trans_lt r
  have e := Real.log_lt_log n z
  have p : 0 < X := by omega
  have w := Real.log_le_log (by positivity : 0 < (X:ℝ)) c
  rw [Real.log_mul (by positivity) l.ne',Real.log_mul (by norm_num) n.ne'] at w
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at e
  have v := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) (cols X t))
  linarith [u.roomy,u.high,Real.log_two_lt_d9,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

theorem inspect_valid : ∀ᶠ X : ℕ in atTop, ∀ Y : ℕ, X ≤ Y → Y ≤ 8*X^2 →
    Valid X (inspectCount Y) ∧ ∀ t : ℝ, 0 ≤ t → inspectCount Y ≤ cols X t := by
  obtain ⟨N,g⟩ := eventually_atTop.mp height_eventually
  filter_upwards [critical_size,height_eventually,eventually_ge_atTop N,eventually_ge_atTop 1]
    with X e u n x
  intro Y h k
  have y := g Y (n.trans h)
  have t : 0 < X := x
  have yp : 0 < Y := t.trans_le h
  have v := Real.log_le_log (by positivity : 0 < (Y:ℝ))
    (show (Y:ℝ) ≤ 8 * (X:ℝ)^2 by exact_mod_cast k)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at v
  push_cast at v
  have r : (inspectCount Y:ℝ) ≤ log X := by
    linarith [inspect_le y,u.roomy,u.high,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  exact ⟨(u.valid t r).1,fun a ha => by exact_mod_cast r.trans (e a ha)⟩

theorem critical_fibre : ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
    ∀ v : Word (cols X t), (freq (row primeTable (cols X t)) (primes X) v:ℝ) *
      exp (exponentAt (3*X)) ≤ 48*X := by
  obtain ⟨N,g⟩ := eventually_atTop.mp height_eventually
  filter_upwards [inspect_valid,eventually_ge_atTop 2,eventually_ge_atTop N] with X h hx hn
  have t : (3*X) ≤ 8*X^2 := by nlinarith
  obtain ⟨v,w⟩ := h (3*X) (by omega) t
  intro a ha y
  have sub : ((primes X).filter fun q => row primeTable (cols X a) q = y) ⊆ range (3*X) := by
    intro q hq
    have u := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
    exact mem_range.mpr (by omega)
  have b := same_sparse (by omega) (g (3*X) (by omega)) sub (same_prime hx v (w a ha) y)
  push_cast at b
  unfold freq
  linarith

theorem critical_pairs : ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
    ((size X:ℝ) + pairs X (cols X t)) * exp (exponentAt (8*X^2)) ≤ 256*(X:ℝ)^2 := by
  obtain ⟨N,g⟩ := eventually_atTop.mp positive_sparse
  filter_upwards [inspect_valid,eventually_ge_atTop 2,eventually_ge_atTop N] with X h hx hn
  have v : X ≤ 8*X^2 := by nlinarith
  obtain ⟨a,b⟩ := h (8*X^2) v le_rfl
  intro t ht
  have p := pair_product_bound hx a (b t ht) (show 4*X^2 < 8*X^2 by nlinarith)
  rw [edges_diag] at p
  have u : (size X:ℝ) + pairs X (cols X t) ≤
      2 * ((positiveRow (8*X^2) (inspectCount (8*X^2))).card:ℝ) := by
    unfold size pairs
    exact_mod_cast p
  have m := mul_le_mul_of_nonneg_right u (Real.exp_pos (exponentAt (8*X^2))).le
  have y := g (8*X^2) (hn.trans v)
  push_cast at y
  linarith

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06
open Filter Real
noncomputable section

def margin (G : ℝ) := G - 4 * log G - 49
def rate (L F G : ℝ) := L * margin G ^ 2 / (2 * F * log 2)
def rateAt (X : ℕ) := rate (log X) (log (log X)) (log (log (log X)))
def unitAt (X : ℕ) := log X * log (log (log X))^2 / log (log X)

namespace Height
variable {L F G : ℝ} (u : Height L F G)
include u

theorem margin_bounds : 2 ≤ margin G ∧ margin G ≤ G := by
  have a := Real.log_nonneg (by linarith [u.large] : 1 ≤ G)
  unfold margin
  constructor <;> linarith [u.slow,u.large]

theorem length_logs {l : ℝ} (a : L ≤ l) (b : l ≤ 4*L) :
    F ≤ log l ∧ log l ≤ F + 2 ∧ G ≤ log (log l) ∧ log (log l) ≤ 2*G := by
  have p := u.lp
  have f := u.fp
  have l1 := u.exact_log.ge.trans (Real.log_le_log p a)
  have r := Real.log_le_log (p.trans_le a) b
  rw [Real.log_mul (by norm_num) p.ne',u.exact_log,
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at r
  push_cast at r
  have l2 : log l ≤ F + 2 := by linarith [Real.log_two_lt_d9]
  have l3 := u.next_log.ge.trans (Real.log_le_log f l1)
  have l4 := Real.log_le_log (f.trans_le l1) (show log l ≤ 2*F by linarith [u.high])
  rw [Real.log_mul (by norm_num) f.ne',u.next_log] at l4
  exact ⟨l1,l2,l3,by linarith [u.large,Real.log_two_lt_d9]⟩

theorem length_margin {l : ℝ} (a : L ≤ l) (b : l ≤ 4*L) :
    (margin G)^2 * log l + F ≤ (headroom (log (log l)) - 1)^2 * F := by
  obtain ⟨_,h,g,z⟩ := u.length_logs a b
  have w := Real.log_le_log (u.gp.trans_le g) z
  rw [Real.log_mul (by norm_num) u.gp.ne'] at w
  have e : margin G + 2 ≤ headroom (log (log l)) - 1 := by
    unfold margin headroom
    linarith [Real.log_two_lt_d9,Real.log_nonneg (by linarith [u.large] : 1 ≤ G)]
  have c : margin G ^ 2 ≤ F := by nlinarith [u.margin_bounds,u.square,u.large]
  have d : margin G ^ 2 + 3 ≤ (headroom (log (log l)) - 1)^2 := by
    nlinarith [u.margin_bounds.1]
  linarith [mul_le_mul_of_nonneg_right d u.fp.le,
    mul_le_mul_of_nonneg_left h (sq_nonneg (margin G))]

theorem gain_scale {l d : ℝ} (hd : 1 ≤ d) (a : d*L ≤ l) (b : l ≤ 4*L) :
    d * (rate L F G + 1000 * F) ≤ profit l (log l) (log (log l)) := by
  have t := (le_mul_of_one_le_left u.lp.le hd).trans a
  have f := u.fp
  have p : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  obtain ⟨v,w,_⟩ := u.length_logs t b
  have r := f.trans_le v
  have q : 2000 * F * log l * log 2 ≤ L := by
    have x : F^2 ≤ F^4 := pow_le_pow_right₀ (by linarith [u.high]) (by decide)
    have y : F * log l ≤ 2 * F^2 := by nlinarith [u.high]
    have z := mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
      (mul_pos f r).le
    linarith [u.fourth,sq_nonneg F]
  have s : rate L F G + 1000 * F ≤ L * (headroom (log (log l)) - 1)^2 / (2 * log l * log 2) := by
    unfold rate
    rw [div_add' _ _ _ (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 1 / (2 * log 2))
    field_simp
    linarith [mul_le_mul_of_nonneg_left (u.length_margin t b) u.lp.le,
      mul_le_mul_of_nonneg_right q f.le]
  apply le_trans (mul_le_mul_of_nonneg_left s (show 0 ≤ d by linarith))
  unfold profit
  rw [← mul_div_assoc,← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right a (sq_nonneg _)) (by positivity)

end Height
theorem scale_exp (X : ℕ) (u : Height (log X) (log (log X)) (log (log (log X))))
    (hx : 16 ≤ X) :
    rateAt X + 1000 * log (log X) ≤ exponentAt (3*X) ∧
    2 * (rateAt X + 1000 * log (log X)) ≤ exponentAt (8*X^2) := by
  have p : 0 < X := by omega
  have t : log (3*X : ℕ) = log 3 + log X := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity)]
  have v : log (8*X^2 : ℕ) = log 8 + 2 * log X := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
  constructor
  · rw [← one_mul (rateAt X + _)]
    apply u.gain_scale (by norm_num) <;>
      linarith [u.roomy,u.high,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3),
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  · apply u.gain_scale (by norm_num) <;>
      linarith [u.roomy,u.high,Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8),
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]

theorem size_exp : ∀ᶠ X : ℕ in atTop,
    48*(X:ℝ) ≤ size X * exp (1000 * log (log X)) := by
  filter_upwards [eventually_size,height_eventually] with X h u
  have w : 384 * log X ≤ exp (1000 * log (log X)) := by
    apply (Real.log_le_log_iff (mul_pos (by norm_num) u.lp) (by positivity)).mp
    rw [Real.log_mul (by norm_num) u.lp.ne',Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 384),u.high]
  linarith [h.2.2.1,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (size X))]

theorem normalized_sparse : ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
    (∀ v : Word (cols X t), (freq (row primeTable (cols X t)) (primes X) v:ℝ) *
      exp (rateAt X) ≤ size X) ∧
    ((size X:ℝ) + pairs X (cols X t)) * exp (2 * rateAt X) ≤ (size X:ℝ)^2 := by
  filter_upwards [size_exp,critical_fibre,critical_pairs,height_eventually,eventually_ge_atTop 16]
    with X s r p u x
  obtain ⟨e,f⟩ := scale_exp X u x
  intro t ht
  constructor
  · intro v
    apply le_of_mul_le_mul_right _ (Real.exp_pos (1000 * log (log X)))
    rw [mul_assoc,← Real.exp_add]
    exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e) (Nat.cast_nonneg _))
      ((r t ht v).trans s)
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < (exp (1000 * log (log X)))^2)
    rw [mul_assoc,← mul_pow,← Real.exp_nat_mul,← Real.exp_add]
    have g : (16*(X:ℝ))^2 ≤ (size X * exp (1000 * log (log X)))^2 := by
      apply pow_le_pow_left₀ (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ) X]
    apply le_trans _ g
    apply le_trans _ ((p t ht).trans (by ring_nf; exact le_rfl))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    push_cast
    linarith

theorem margin_eventually {c : ℝ} (hc : c < 1 / log 2) :
    ∀ᶠ G : ℝ in atTop, c * log 2 * G^2 ≤ (margin G)^2 := by
  have p : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have d : 0 < 1 - c * log 2 := sub_pos.mpr ((lt_div_iff₀ p).mp hc)
  have a := Real.isLittleO_log_id_atTop.bound (by linarith : 0 < (1-c*log 2)/16)
  have t : Tendsto (fun G : ℝ => (1-c*log 2)*G) atTop atTop :=
    tendsto_id.const_mul_atTop d
  filter_upwards [a,eventually_ge_atTop 1,t.eventually (eventually_ge_atTop 196)] with G h u v
  simp only [id_eq,Real.norm_of_nonneg (Real.log_nonneg u),Real.norm_of_nonneg
    (show 0 ≤ G by linarith)] at h
  change 196 ≤ (1-c*log 2)*G at v
  have f : 2*(4*log G + 49) ≤ (1-c*log 2)*G := by linarith
  unfold margin
  linarith [mul_le_mul_of_nonneg_right f (show 0 ≤ G by linarith),sq_nonneg (4*log G + 49)]

theorem rate_eventually {c : ℝ} (hc : c < 1 / log 2) :
    ∀ᶠ X : ℕ in atTop, c * unitAt X ≤ 2 * rateAt X := by
  have t : Tendsto (fun X : ℕ => log (log (log X))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  filter_upwards [t.eventually (margin_eventually hc),height_eventually] with X a u
  have p : 0 < log 2 := by linarith [Real.log_two_gt_d9]
  have f := u.fp
  unfold unitAt rateAt rate
  field_simp
  linarith [mul_le_mul_of_nonneg_left a u.lp.le]

theorem critical_sparse {c : ℝ} (hc : c < 1 / log 2) :
    ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
      (∀ v : Word (cols X t), (freq (row primeTable (cols X t)) (primes X) v:ℝ) *
        exp (c / 2 * unitAt X) ≤ size X) ∧
      ((size X:ℝ) + pairs X (cols X t)) * exp (c * unitAt X) ≤ (size X:ℝ)^2 := by
  filter_upwards [normalized_sparse,rate_eventually hc] with X a b
  intro t ht
  obtain ⟨v,w⟩ := a t ht
  constructor
  · intro j
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith :
      c/2 * unitAt X ≤ rateAt X)) (Nat.cast_nonneg _)).trans (v j)
  · exact le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr b) (by positivity)) w

end
end GoldbachResearchTail.PF06

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

structure Subspace (S : Finset ℕ) (H : Masks) : Prop where
  zero : ∅ ∈ H
  sub : ∀ U ∈ H, U ⊆ S
  add : ∀ U ∈ H, ∀ V ∈ H, U ∆ V ∈ H

def enlarge (U : Finset ℕ) (H : Masks) := H ∪ H.image (U ∆ ·)

variable {H J : Masks} {U V S : Finset ℕ}

theorem Subspace.step (h : Subspace S H) (s : U ⊆ S) : Subspace S (enlarge U H) := by
  refine ⟨mem_union_left _ h.zero,?_,?_⟩
  · intro A a
    rcases mem_union.mp a with b|b
    · exact h.sub A b
    · obtain ⟨B,c,rfl⟩ := mem_image.mp b
      exact symmDiff_subset_union.trans (union_subset s (h.sub B c))
  · intro A a B b
    rcases mem_union.mp a with v|v <;> rcases mem_union.mp b with w|w
    · exact mem_union_left _ (h.add _ v _ w)
    · obtain ⟨C,c,rfl⟩ := mem_image.mp w
      rw [symmDiff_comm A,symmDiff_assoc]
      exact mem_union_right _ (mem_image_of_mem _ (h.add _ c _ v))
    · obtain ⟨C,c,rfl⟩ := mem_image.mp v
      rw [symmDiff_assoc]
      exact mem_union_right _ (mem_image_of_mem _ (h.add _ c _ w))
    · obtain ⟨C,c,rfl⟩ := mem_image.mp v
      obtain ⟨D,d,rfl⟩ := mem_image.mp w
      rw [symmDiff_comm U C,symmDiff_assoc,symmDiff_symmDiff_cancel_left]
      exact mem_union_left _ (h.add _ c _ d)

theorem generate (s : ∀ U ∈ J, U ⊆ S) :
    ∃ H : Masks, Subspace S H ∧ J ⊆ H ∧ H.card ≤ 2^J.card := by
  induction J using Finset.induction_on with
  | empty =>
    exact ⟨{∅},by constructor <;> simp,empty_subset _,by simp⟩
  | @insert U J n ih =>
    obtain ⟨H,h,y,e⟩ := ih (fun _ a => s _ (mem_insert_of_mem a))
    refine ⟨enlarge U H,h.step (s _ (mem_insert_self _ _)),?_,?_⟩
    · apply insert_subset
      · apply mem_union_right
        exact mem_image.mpr ⟨∅,h.zero,by simp⟩
      · exact y.trans subset_union_left
    · rw [card_insert_of_notMem n,pow_succ]
      apply (card_union_le _ _).trans
      have x : (H.image (U ∆ ·)).card ≤ H.card := card_image_le
      omega

theorem Subspace.translate (h : Subspace S H) (u : U ∈ H) (f : Finset ℕ → ℝ) :
    (∑ V ∈ H, f (U ∆ V)) = ∑ V ∈ H, f V := by
  exact sum_nbij' (U ∆ ·) (U ∆ ·) (h.add U u) (h.add U u)
    (fun _ _ => symmDiff_symmDiff_cancel_left _ _)
    (fun _ _ => symmDiff_symmDiff_cancel_left _ _) (fun _ _ => rfl)

theorem Subspace.energy (h : Subspace S H) (w : ℕ → ℝ) (A : Finset ℕ) :
    quadratic w A H (fun _ => 1) = H.card * ∑ U ∈ H, read w A U^2 := by
  simp only [quadratic,one_mul]
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ u => h.translate u (fun V => read w A V^2)

def detect (H : Masks) (x y : ℕ) := test H (fun _ => 1) x y

theorem Subspace.against (h : Subspace S H) {x y : ℕ} (u : U ∈ H) :
    detect H x y = signAt U x * signAt U y * detect H x y := by
  have g := h.translate u (fun V => signAt V x * signAt V y)
  simp only [detect,test,one_mul,mul_sum]
  conv_lhs => rw [← g]
  exact sum_congr rfl fun V _ => by rw [← sign_diff,← sign_diff];ring

theorem Subspace.identical (h : Subspace S H) {x y : ℕ} (n : detect H x y ≠ 0)
    (u : U ∈ H) : signAt U x = signAt U y := by
  have e : 1 = signAt U x * signAt U y :=
    mul_right_cancel₀ n (by rw [one_mul];exact h.against u)
  have a : signAt U y ^ 2 = 1 := by rw [← sq_abs,sign_norm,one_pow]
  exact (mul_right_cancel₀ (show signAt U y ≠ 0 by intro z; simp [z] at a)
    (by rw [← e,← sq,a]))

theorem Subspace.read_upper {A : Finset ℕ} {k : ℕ} {α M E : ℝ} {w : ℕ → ℝ}
    (h : Subspace S H) (a : 1/2 < α) (i : 0 < k) (p : ∀ x ∈ A, 0 ≤ w x)
    (t : S.card ≤ k) (u : ∑ x ∈ A, w x ≤ M)
    (e : ∀ U ⊆ S, U.Nonempty → (U.card:ℝ) ≤ α*k → |read w A U| ≤ E) :
    ∑ U ∈ H, read w A U^2 ≤ penalty α * (M^2 + H.card * E^2) := by
  have b := pair_bound a i p h.sub t (c := fun _ => 1) (fun _ _ => zero_le_one) u e
  rw [h.energy] at b
  simp only [one_pow,sum_const,nsmul_eq_mul,mul_one] at b
  have j : 0 < H.card := card_pos.mpr ⟨_,h.zero⟩
  apply le_of_mul_le_mul_left _ (show 0 < (H.card:ℝ) by positivity)
  exact b.trans_eq (by ring)

theorem Subspace.read_lower (h : Subspace S H) (A : Finset ℕ) :
    (A.card:ℝ)^2 ≤ ∑ U ∈ H, read (fun _ => 1) A U ^ 2 := by
  have x := single_le_sum (f := fun U => read (fun _ => 1) A U ^ 2)
    (fun _ _ => sq_nonneg _) h.zero
  simpa only [read_empty,sum_const,nsmul_eq_mul,mul_one] using x

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

theorem cover_sum {ι : Type} (I : Finset ℕ) (F : Finset ι) (W : ℕ → Finset ι)
    {f g : ι → ℝ} (p : ∀ x, 0 ≤ g x)
    (le : ∀ x ∈ F, f x ≤ g x)
    (c : ∀ x ∈ F, f x ≠ 0 → ∃ i ∈ I, x ∈ W i) :
    ∑ x ∈ F, f x ≤ ∑ i ∈ I, ∑ x ∈ W i, g x := by
  let a (x : ι) (i : ℕ) := if x ∈ W i then g x else 0
  have z (x : ι) (i : ℕ) (_ : i ∈ I) : 0 ≤ a x i := by unfold a;split;exact p _;rfl
  have t (x : ι) (h : x ∈ F) : f x ≤ ∑ i ∈ I, a x i := by
    by_cases u : f x = 0
    · exact u.le.trans (sum_nonneg (z x))
    obtain ⟨i,m,e⟩ := c x h u
    apply le_trans _ (single_le_sum (z x) m)
    rw [show a x i = g x by simp [a,e]];exact le x h
  apply (sum_le_sum t).trans
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  unfold a
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun x u => (mem_filter.mp u).2) (fun x _ _ => p x)

variable {H : Masks} {A S I : Finset ℕ} {w : ℕ → ℝ} {W : ℕ → Finset ℕ} {B : ℝ}

theorem Subspace.localize (h : Subspace S H) (p : ∀ x, 0 ≤ w x) (z : ∀ x ∈ A, 1 ≤ w x)
    (c : ∀ x ∈ A, ∀ y ∈ A, (∀ U ∈ H, signAt U x = signAt U y) →
      ∃ i ∈ I, x ∈ W i ∧ y ∈ W i) :
    quadratic (fun _ => 1) A H (fun _ => 1) ≤
      ∑ i ∈ I, quadratic w (W i) H (fun _ => 1) := by
  let f (s : ℕ × ℕ) := (detect H s.1 s.2)^2
  let g (s : ℕ × ℕ) := w s.1 * w s.2 * f s
  have b (s : ℕ × ℕ) (v : s ∈ A ×ˢ A) : f s ≤ g s := by
    obtain ⟨u,t⟩ := mem_product.mp v
    exact le_mul_of_one_le_left (sq_nonneg _)
      (one_le_mul_of_one_le_of_one_le (z _ u) (z _ t))
  have y (s : ℕ × ℕ) (v : s ∈ A ×ˢ A) (u : f s ≠ 0) :
      ∃ i ∈ I, s ∈ W i ×ˢ W i := by
    have n : detect H s.1 s.2 ≠ 0 := fun a => u (by simp [f,a])
    obtain ⟨j,e,l⟩ := c _ (mem_product.mp v).1 _ (mem_product.mp v).2
      (fun _ a => h.identical n a)
    exact ⟨j,e,mem_product.mpr l⟩
  have e := cover_sum I (A ×ˢ A) (fun j => W j ×ˢ W j)
    (fun s => mul_nonneg (mul_nonneg (p s.1) (p s.2)) (sq_nonneg _)) b y
  simpa only [quadratic_eq,sum_product,g,f,detect,one_mul] using e

theorem Subspace.grid (h : Subspace S H) (p : ∀ x, 0 ≤ w x) (z : ∀ x ∈ A, 1 ≤ w x)
    (c : ∀ x ∈ A, ∀ y ∈ A, (∀ U ∈ H, signAt U x = signAt U y) →
      ∃ i ∈ I, x ∈ W i ∧ y ∈ W i)
    (b : ∀ i ∈ I, ∑ U ∈ H, read w (W i) U^2 ≤ B) :
    (A.card:ℝ)^2 ≤ I.card * B := by
  have y := h.localize p z c
  simp only [h.energy,← mul_sum] at y
  have j : 0 < H.card := card_pos.mpr ⟨_,h.zero⟩
  apply (h.read_lower A).trans
  apply (le_of_mul_le_mul_left y (by positivity)).trans
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum b

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

def length (X J : ℕ) := X/J+1
def indices (X J : ℕ) := range (2*X/length X J+1)
def slabFactor (α C : ℝ) := penalty α * ((32*C+1)^2+1)

variable {X J k : ℕ} {α C γ : ℝ} {w : ℕ → ℝ} {H : Masks}

theorem length_le (_p : 0 < J) (x : J ≤ X) : (length X J:ℝ)*J ≤ 2*X := by
  exact_mod_cast (show length X J*J ≤ 2*X by
    rw [length,add_mul,one_mul]
    have := Nat.div_mul_le_self X J
    omega)

theorem lengths (p : 0 < J) (X : ℕ) :
    (indices X J).card ≤ 3*J ∧ X/length X J+2 ≤ 3*J := by
  have a : X < length X J * J := by
    rw [mul_comm];exact Nat.lt_mul_div_succ X p
  have b : 0 < length X J := Nat.succ_pos _
  have c : 2*X/length X J ≤ 2*J := by
    apply Nat.le_of_mul_le_mul_right _ b
    apply (Nat.div_mul_le_self _ _).trans
    rw [mul_assoc,mul_comm J];exact Nat.mul_le_mul_left _ a.le
  have d : X/length X J ≤ J := by
    apply Nat.le_of_mul_le_mul_right _ b
    rw [mul_comm J]
    exact (Nat.div_mul_le_self _ _).trans a.le
  rw [indices,card_range]
  omega

theorem Control.slab_sum (h : Control X k α γ C w) (c : 0 < C)
    (p : 0 < J) (x : J ≤ X) (l : (J:ℝ) ≤ L X) (n : (X:ℝ) ≤ 8*size X*L X) (i : ℕ) :
    ∑ q ∈ slab X (length X J) i, w q ≤ (32*C+1)*((size X:ℝ)/J) := by
  have r : (0:ℝ) < J := by positivity
  have a := r.trans_le l
  let W := length X J
  have d : ((min ((i+2)*W) (2*X)-i*W:ℕ):ℝ) ≤ 2*W := by
    exact_mod_cast (show min ((i+2)*W) (2*X)-i*W ≤ 2*W by rw [add_mul];omega)
  have y : base X ≤ (size X:ℝ)/J :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) r l
  have z : C*((min ((i+2)*W) (2*X)-i*W:ℕ):ℝ)/L X ≤ 32*C*((size X:ℝ)/J) := by
    rw [← mul_div_assoc,div_le_div_iff₀ a r]
    have t : (W:ℝ)*J ≤ 2*X := length_le p x
    have b := mul_le_mul_of_nonneg_right d r.le
    have u : ((min ((i+2)*W) (2*X)-i*W:ℕ):ℝ)*J ≤ 32*size X*L X := by
      linarith only [b,t,n]
    linarith only [mul_le_mul_of_nonneg_left u c.le]
  exact (h.full (i*W) (min ((i+2)*W) (2*X))).trans
    ((add_le_add z y).trans_eq (by ring))

theorem slabFactor_pos (a : 1/2 < α) (C : ℝ) : 0 < slabFactor α C :=
  mul_pos (penalty_pos a) (by positivity)

theorem Subspace.slab_bound (v : Subspace (testPrimes k 8) H)
    (h : Control X k α γ C w) (c : 0 < C) (a : 1/2 < α) (b : 0 < k)
    (p : 0 < J) (x : J ≤ X) (l : (J:ℝ) ≤ L X) (n : (X:ℝ) ≤ 8*size X*L X)
    (y : H.card * tiny γ X ^ 2 ≤ 1) (i : ℕ) :
    ∑ U ∈ H, read w (slab X (length X J) i) U ^ 2 ≤
      slabFactor α C * ((size X:ℝ)/J)^2 := by
  have r : (0:ℝ) < J := by positivity
  have g := r.trans_le l
  have d : 0 ≤ base X := by unfold base; positivity
  have e : base X ≤ (size X:ℝ)/J := div_le_div_of_nonneg_left (Nat.cast_nonneg _) r l
  have t : H.card * (base X * tiny γ X)^2 ≤ ((size X:ℝ)/J)^2 :=
    (show H.card * (base X * tiny γ X)^2 ≤ (base X)^2 by
      linarith only [mul_le_mul_of_nonneg_left y (sq_nonneg (base X))]).trans
        (pow_le_pow_left₀ d e _)
  apply (v.read_upper a b (fun q _ => h.pos q) (test_size k 8)
    (h.slab_sum c p x l n i) (E := base X * tiny γ X)
    (fun U u e r => h.small U u e r _ _ (min_le_right _ _))).trans
  rw [slabFactor,mul_assoc (penalty α)]
  apply mul_le_mul_of_nonneg_left _ (penalty_pos a).le
  linarith only [t]

theorem Subspace.cover_bound {A : Finset ℕ} (v : Subspace (testPrimes k 8) H)
    (h : Control X k α γ C w) (c : 0 < C) (a : 1/2 < α) (b : 0 < k)
    (p : 0 < J) (x : J ≤ X) (l : (J:ℝ) ≤ L X) (n : (X:ℝ) ≤ 8*size X*L X)
    (y : H.card * tiny γ X ^ 2 ≤ 1) (z : 192 * slabFactor α C ≤ J)
    (u : A ⊆ primes X)
    (e : ∀ q ∈ A, ∀ r ∈ A, (∀ U ∈ H, signAt U q = signAt U r) →
      ∃ i ∈ indices X J, q ∈ slab X (length X J) i ∧ r ∈ slab X (length X J) i) :
    8*A.card ≤ size X := by
  have s := v.grid h.pos (fun _ t => h.cover _ (u t)) e
    (fun i _ => v.slab_bound h c a b p x l n y i)
  have i : ((indices X J).card:ℝ) ≤ 3*J := by exact_mod_cast (lengths p X).1
  have f := slabFactor_pos a C
  have d : ((indices X J).card:ℝ) * slabFactor α C ≤ (J:ℝ)^2/64 := by
    linarith only [mul_le_mul_of_nonneg_right i f.le,
      mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α := ℝ) J)]
  rw [← mul_assoc] at s
  have t := s.trans (mul_le_mul_of_nonneg_right d (sq_nonneg _))
  rw [show (J:ℝ)^2/64 * ((size X:ℝ)/J)^2 = (size X:ℝ)^2/64 by field_simp] at t
  have y : 8*(A.card:ℝ) ≤ size X := by nlinarith [Nat.cast_nonneg (α := ℝ) (size X)]
  exact_mod_cast y

end
end GoldbachResearchTail.PF06.Balance

namespace GoldbachResearchTail.PF06.Balance
open Real Finset Filter Strata
open scoped Pointwise Topology symmDiff Classical
noncomputable section

abbrev Phase := Bool × Bool
abbrev Tag (H : Masks) := Phase × (H → Bool)

def phase (q : ℕ) : Phase := (decide (jacobiSym 2 q = 1),decide (q % 4 = 3))
def tag (H : Masks) (q : ℕ) : Tag H :=
  (phase q,fun u => decide (signAt u.val q = 1))

variable {X J k q r : ℕ} {α C γ : ℝ} {w : ℕ → ℝ} {H : Masks}

theorem common_tag (p : phase q = phase r) (s : ∀ U ∈ H, signAt U q = signAt U r) :
    tag H q = tag H r := by
  apply Prod.ext p
  funext u
  simp only [tag,s _ u.property]

theorem tag_twist (x : 2 ≤ X) (u : q ∈ primes X) (v : r ∈ primes X) (e : tag H q = tag H r)
    (j : Bool × Bool) : twist j q = twist j r := by
  have i := congrArg Prod.fst (congrArg Prod.fst e)
  have l := congrArg Prod.snd (congrArg Prod.fst e)
  simp only [tag,phase] at i l
  have a := prime_sign u Nat.prime_two x
  have b := prime_sign v Nat.prime_two x
  norm_num at a b
  have d : jacobiSym 2 q = jacobiSym 2 r := by
    rcases a with a|a <;> rcases b with b|b <;> simp_all
  rw [twist,twist,l,d]

theorem tag_read (x : 2 ≤ X) (o : Valid X k) (u : q ∈ primes X) (v : r ∈ primes X)
    (e : tag H q = tag H r) {U : Finset ℕ} (s : U ⊆ range k) (h : oddPart U ∈ H) :
    walsh (primeTable q) U = walsh (primeTable r) U := by
  have g := congrFun (congrArg Prod.snd e) ⟨oddPart U,h⟩
  simp only [tag,decide_eq_decide] at g
  have b : signAt (oddPart U) q = signAt (oddPart U) r := by
    have a := sign_norm (oddPart U) q
    have c := sign_norm (oddPart U) r
    rw [abs_eq (by norm_num : (0:ℝ) ≤ 1)] at a c
    rcases a with a|a <;> rcases c with c|c <;> simp only [a,c] at g <;> first | exact a.trans c.symm | norm_num at g
  have y : (walsh (primeTable q) U:ℝ) = (walsh (primeTable r) U:ℝ) := by
    rw [real_identity x o u s,real_identity x o v s,tag_twist x u v e,b]
  exact_mod_cast y

theorem Subspace.strip_bound (v : Subspace (testPrimes k 8) H)
    (h : Control X k α γ C w) (c : 0 < C) (a : 1/2 < α) (b : 0 < k)
    (p : 0 < J) (x : J ≤ X) (l : (J:ℝ) ≤ L X) (n : (X:ℝ) ≤ 8*size X*L X)
    (y : H.card * tiny γ X ^ 2 ≤ 1) (z : 192 * slabFactor α C ≤ J) (hx : 2 ≤ X)
    (d : Tag H → ℕ) : 2 * (strip (tag H) (primes X) d (length X J)).card ≤ size X := by
  let W := length X J
  have wp : 0 < W := Nat.succ_pos _
  let G := strip (tag H) (primes X) d W
  let A (t : Phase) := G.filter fun q => phase q = t
  have inc (t : Phase) : A t ⊆ primes X := (filter_subset _ _).trans (filter_subset _ _)
  have each (t : Phase) (_ : t ∈ univ) : 8*(A t).card ≤ size X := by
    apply v.cover_bound h c a b p x l n y z (inc t)
    intro q u r f k'
    obtain ⟨v,g⟩ := mem_filter.mp u
    obtain ⟨r',g'⟩ := mem_filter.mp f
    have same := common_tag (g.trans g'.symm) k'
    have m := (mem_filter.mp v).2
    have t' := (mem_filter.mp r').2
    rw [← same] at t'
    have q' := slab_mem wp m.1 m.2 (row_lt_twice hx (inc t u))
    exact ⟨_,q'.1,q'.2,(slab_mem wp t'.1 t'.2 (row_lt_twice hx (inc t f))).2⟩
  have total : G.card = ∑ t, (A t).card :=
    card_eq_sum_card_fiberwise (f := phase) fun _ _ => mem_univ _
  have r := sum_le_sum each
  rw [← mul_sum,← total,sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,smul_eq_mul] at r
  change 2*G.card ≤ size X
  omega

theorem Subspace.peak_bound (v : Subspace (testPrimes k 8) H)
    (h : Control X k α γ C w) (c : 0 < C) (a : 1/2 < α) (b : 0 < k)
    (p : 0 < J) (x : J ≤ X) (l : (J:ℝ) ≤ L X) (n : (X:ℝ) ≤ 8*size X*L X)
    (y : H.card * tiny γ X ^ 2 ≤ 1) (z : 192 * slabFactor α C ≤ J) (hx : 2 ≤ X) :
    size X ≤ 12 * J * peak (tag H) (primes X) (cuts X) := by
  obtain ⟨d,e⟩ := median_cover (tag H) (P := primes X) (X := X)
    (filter_subset _ _) (show 0 < length X J from Nat.succ_pos _)
  have r := v.strip_bound h c a b p x l n y z hx d
  have m := Nat.mul_le_mul_right (peak (tag H) (primes X) (cuts X))
    (Nat.mul_le_mul_left 2 (lengths p X).2)
  rw [show 12*J = 2*(2*(3*J)) by ring,mul_assoc 2]
  change size X ≤ _ at e
  omega

end
end GoldbachResearchTail.PF06.Balance
