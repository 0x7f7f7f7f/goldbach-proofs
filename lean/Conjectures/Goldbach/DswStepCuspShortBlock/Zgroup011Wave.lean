import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup010FlatBound
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup001Basic

section zWave

/-! The time slices update by reflections at every other site. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R]
variable (π : K[X] →+* R) {F : Vec R} {s t : ℕ}

def wave (F : Vec R) (t s : ℕ) : Vec R :=
  if s ≤ t then front π F s ((t-s)/2) else 0

lemma wave_at (ht : s ≤ t) : wave π F t s = front π F s ((t-s)/2) := ite_eq_left ht

lemma wave_past (ht : t < s) : wave π F t s = 0 := ite_eq_right ht.not_ge

lemma wave_fix (F : Vec R) (t s : ℕ) :
    P π (s+1) (wave π F t s) = wave π F t s := by
  by_cases h : s ≤ t
  · rw [wave_at π h, P_front]
  rw [wave_past π (by omega),map_zero]

lemma wave_idle (he : (t+s) % 2 = 0) : wave π F (t+1) s = wave π F t s := by
  by_cases hs : s ≤ t
  · rw [wave_at π (by omega),wave_at π hs,show (t+1-s)/2 = (t-s)/2 by omega]
  rw [wave_past π (by omega),wave_past π (by omega)]

lemma wave_reflect (he : (t+(s+1)) % 2 = 1) :
    wave π F (t+1) (s+1) + wave π F t (s+1) =
      P π (s+2) (wave π F t s) + wave π F t (s+2) := by
  rcases lt_trichotomy s t with h|h|h
  · rw [wave_at π (by omega),wave_at π (by omega),wave_at π (by omega),wave_at π (by omega)]
    let n := (t-(s+1))/2
    rw [show (t+1-(s+1))/2 = n+1 by unfold n; omega,
        show (t-s)/2 = n+1 by unfold n; omega, show (t-(s+2))/2 = n by unfold n; omega]
    exact front_step π F s n
  · subst s
    rw [wave_at π le_rfl,wave_at π (s := t) le_rfl,wave_past π (by omega),
      wave_past π (by omega),tsub_self,tsub_self,Nat.zero_div,front_first]
  rw [wave_past π (by omega),wave_past π (by omega),wave_past π (by omega),
    wave_past π (by omega),map_zero]

variable [Fintype R]

lemma front_isRoot (h : Regular F) (ht : total F = 0) (hi : invariant π F) (n : ℕ) :
    Root π (front π F 0 (n+1)) := by
  rw [front_root π h.scale hi]
  exact root_starOp π (h.U π _) (total_U π _ h.scale ht)
    (PU π _ h.scale) (hi.U π h.scale _)

lemma wave_root (h : Regular F) (ht : total F = 0) (hi : invariant π F) (ht' : 2 ≤ t) :
    Root π (wave π F t 0) := by
  rw [wave_at π (Nat.zero_le t),show (t-0)/2 = (t/2-1)+1 by omega]
  exact front_isRoot π h ht hi _

lemma front_root_step (h : Regular F) (ht : total F = 0) (hi : invariant π F) (n : ℕ) :
    front π F 0 (n+2) + front π F 0 (n+1) = starOp π (front π F 1 (n+1)) := by
  have hh := congrArg (starOp π) (U_front π h.scale hi n)
  rw [map_sub,map_smul,map_sub,map_smul,← front_root π h.scale hi,
    ← front_root π h.scale hi,(front_isRoot π h ht hi n).starOp_self π] at hh
  have eq : (Fintype.card K:ℂ) • (front π F 0 (n+2) + front π F 0 (n+1)) =
      (Fintype.card K:ℂ) • starOp π (front π F 1 (n+1)) := by
    rw [add_smul,one_smul] at hh
    rw [smul_add]
    linear_combination (norm := abel) hh
  simpa only [inv_smul_smul₀ (q_ne K)] using
    congrArg (fun x => (Fintype.card K:ℂ)⁻¹ • x) eq

lemma wave_root_reflect (h : Regular F) (ht : total F = 0) (hi : invariant π F)
    (ht' : 2 ≤ t) (he : t % 2 = 1) :
    wave π F (t+1) 0 + wave π F t 0 = starOp π (wave π F t 1) := by
  let n := t/2-1
  rw [wave_at π (by omega),wave_at π (by omega),wave_at π (by omega),
    show (t+1-0)/2 = n+2 by unfold n; omega,
    show (t-0)/2 = n+1 by unfold n; omega,
    show (t-1)/2 = n+1 by unfold n; omega]
  exact front_root_step π h ht hi n

end DSWBlock.Plane

end

end zWave

section zWaveConserve

/-! Conservation is unconditional on the square-invariant component. -/

noncomputable section
open Polynomial Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {F : Vec R} {t : ℕ}

omit [Fintype R] in
lemma nonadjacent (F : Vec R) (t s : ℕ) :
    wave π F (t+1) s = wave π F t s ∨ wave π F (t+1) (s+1) = wave π F t (s+1) := by
  by_cases hh : (t+s) % 2 = 0
  · exact Or.inl (wave_idle π hh)
  exact Or.inr (wave_idle π (by omega))

def flux (F : Vec R) (t s : ℕ) : ℝ :=
  ⟪wave π F t (s+1),wave π F (t+1) s - wave π F t s⟫_ℝ

lemma local_flux (F : Vec R) (t s : ℕ) :
    localCost (wave π F (t+1)) s - localCost (wave π F t) s =
    flux π F t (s+1) - flux π F t s := by
  rw [local_diff (nonadjacent π F t s),flux,flux]
  congr 1
  by_cases he : (t+(s+1)) % 2 = 0
  · rw [wave_idle π he,sub_self,inner_zero_right,inner_zero_right]
  rw [wave_reflect π (by omega),inner_sub_left,inner_add_left,P_real,map_sub,
    wave_fix π _ _ (s+1),wave_fix π _ _ (s+1)]
  ring

lemma root_flux (h : Regular F) (ht : total F = 0) (hi : invariant π F) (ht' : 2 ≤ t) :
    ‖wave π F (t+1) 0‖^2 - ‖wave π F t 0‖^2 = ((Fintype.card K:ℝ)+1) * flux π F t 0 := by
  by_cases he : (t+0) % 2 = 0
  · rw [flux,wave_idle π he,sub_self,sub_self,inner_zero_right,mul_zero]
  have hu := (wave_root π h ht hi (t := t+1) (by omega)).sub π (wave_root π h ht hi ht')
  rw [diff_square,wave_root_reflect π h ht hi ht' (by omega),hu.inner π,flux]

theorem wave_conserved (h : Regular F) (ht : total F = 0) (hi : invariant π F) (ht' : 2 ≤ t) :
    waveEnergy (Fintype.card K) (t+1) (wave π F (t+1)) =
      waveEnergy (Fintype.card K) t (wave π F t) := by
  have he : (∑ s ∈ range (t+1), localCost (wave π F (t+1)) s) -
      (∑ s ∈ range (t+1), localCost (wave π F t) s) = -flux π F t 0 := by
    rw [← sum_sub_distrib]
    simp_rw [local_flux]
    rw [sum_range_sub]
    have hz : flux π F t (t+1) = 0 := by rw [flux,wave_past π (by omega),inner_zero_left]
    rw [hz,zero_sub]
  rw [← energy_extend (n := t) (x := wave π F t) _ (wave_past π (by omega)),
    waveEnergy,waveEnergy]
  linear_combination root_flux π h ht hi ht' + ((Fintype.card K:ℝ)+1)*he

lemma wave_energy_eq (h : Regular F) (ht : total F = 0) (hi : invariant π F) (ht' : 2 ≤ t) :
    waveEnergy (Fintype.card K) t (wave π F t) =
      waveEnergy (Fintype.card K) 2 (wave π F 2) := by
  induction t,ht' using Nat.le_induction with
  | base => rfl
  | succ t ht' ih => exact (wave_conserved π h ht hi ht').trans ih

end DSWBlock.Plane

end

end zWaveConserve

section zWaveInit

/-! Uniform initial data for the wave. -/

noncomputable section
open Polynomial Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {F : Vec R}

def amplitude (K : Type) [Fintype K] : ℝ :=
  5 * ((Fintype.card K:ℝ)+1) * ((1+(Fintype.card K:ℝ))*Fintype.card K)

lemma amplitude_ge (K : Type) [Field K] [Fintype K] :
    ((1+(Fintype.card K:ℝ))*Fintype.card K) ≤ amplitude K := by
  rw [amplitude]
  exact le_mul_of_one_le_left (by positivity) (by linarith [show (0:ℝ) ≤ Fintype.card K by positivity])

lemma amplitude_q (K : Type) [Field K] [Fintype K] : (Fintype.card K:ℝ) ≤ amplitude K :=
  le_trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
    (amplitude_ge K)

lemma wave_two (h : hom F) (hi : invariant π F) (s : ℕ) :
    ‖wave π F 2 s‖ ≤ ((1+(Fintype.card K:ℝ))*Fintype.card K)*‖F‖ := by
  rcases lt_or_ge 2 s with hs|hs
  · rw [wave_past π hs,norm_zero]
    positivity
  rw [wave_at π hs]
  by_cases hz : s = 0
  · subst s
    change ‖front π F 0 1‖ ≤ _
    rw [front_root π h hi 0,starOp_def]
    apply (norm_add_le _ _).trans
    rw [norm_smul,Complex.norm_natCast]
    have h1 := U_one_norm π h
    refine (add_le_add h1 (mul_le_mul_of_nonneg_left
      ((P_norm π 1 _).trans ((W_norm _).trans_le h1)) (by positivity))).trans_eq ?_
    ring
  rw [show (2-s)/2 = 0 by omega,front_zero,norm_smul,Complex.norm_natCast]
  rw [mul_assoc]
  apply le_trans _ (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
  exact mul_le_mul_of_nonneg_left ((P_norm π _ _).trans_eq (W_norm _)) (by positivity)

omit [CommRing R] in
lemma local_cost_le {x : ℕ → Vec R} {B : ℝ} (hx : ∀ s, ‖x s‖ ≤ B) (s : ℕ) :
    localCost x s ≤ 2 * B^2 := by
  have hz : 0 ≤ B := (norm_nonneg _).trans (hx s)
  have h : -⟪x s,x (s+1)⟫_ℝ ≤ ‖x s‖ * ‖x (s+1)‖ := by
    simpa using (re_inner_le_norm (𝕜 := ℝ) (-(x s)) (x (s+1)))
  have h' := h.trans (mul_le_mul (hx _) (hx _) (norm_nonneg _) hz)
  rw [localCost]
  nlinarith only [h',pow_le_pow_left₀ (norm_nonneg _) (hx (s+1)) 2]

lemma initial_energy (h : hom F) (hi : invariant π F) :
    waveEnergy (Fintype.card K) 2 (wave π F 2) ≤ (amplitude K * ‖F‖)^2 := by
  let q := (Fintype.card K:ℝ)
  let B := ((1+q)*q)*‖F‖
  have he : ∀ s, ‖wave π F 2 s‖ ≤ B := wave_two π h hi
  have h0 := pow_le_pow_left₀ (norm_nonneg _) (he 0) 2
  rw [waveEnergy,sum_range_succ,sum_range_one]
  apply (add_le_add h0 (mul_le_mul_of_nonneg_left (add_le_add
    (local_cost_le he 0) (local_cost_le he 1)) (by positivity))).trans
  have hh : amplitude K * ‖F‖ = 5 * (q+1) * B := by rw [amplitude]; unfold B q; ring
  rw [hh]
  have hq : 0 ≤ q := by unfold q; positivity
  apply le_trans (b := (1+(q+1)*4) * B^2) (le_of_eq (by unfold q; ring))
  rw [mul_pow (5*(q+1)) B]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [sq_nonneg q]

end DSWBlock.Plane

end

end zWaveInit

section zWaveGrowth

/-! The difference of consecutive time slices has no adjacent nonzero entries.
Thus energy conservation and positivity control every one-step increment. -/

noncomputable section
open Polynomial Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {F : Vec R} {t : ℕ}

lemma wave_change (hp : EnergyPos π) (h : Regular F) (ht : total F = 0)
    (hi : invariant π F) (ht' : 2 ≤ t) (s : ℕ) :
    ‖wave π F (t+1) s - wave π F t s‖ ≤ 2 * (amplitude K * ‖F‖) := by
  have hc := le_trans (Nat.cast_nonneg (α := ℝ) (Fintype.card K)) (amplitude_q K)
  by_cases hs : s ≤ t+1
  · have hadd := hp (wave π F (t+1) + wave π F t)
      ((wave_root π h ht hi (t := t+1) (by omega)).add π (wave_root π h ht hi ht'))
      (fun i => by rw [Pi.add_apply,map_add,wave_fix,wave_fix]) (t+1)
    have hn : ∀ j, (wave π F (t+1)-wave π F t) j = 0 ∨
        (wave π F (t+1)-wave π F t) (j+1) = 0 := by
      intro j
      simp only [Pi.sub_apply,sub_eq_zero]
      exact nonadjacent π F t j
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    apply (wave_single (Fintype.card K) hn hs).trans
    apply le_trans (le_add_of_nonneg_left hadd)
    rw [wave_parallel,wave_conserved π h ht hi ht',energy_extend _ (wave_past π (by omega)),
      wave_energy_eq π h ht hi ht']
    nlinarith only [initial_energy π h.scale hi]
  rw [wave_past π (by omega),wave_past π (by omega),sub_zero,norm_zero]
  positivity

lemma wave_growth (hp : EnergyPos π) (h : Regular F) (ht : total F = 0)
    (hi : invariant π F) (ht' : 2 ≤ t) (s : ℕ) :
    ‖wave π F t s‖ ≤ ((t:ℝ)+1)*(2*(amplitude K * ‖F‖)) := by
  have hc := le_trans (Nat.cast_nonneg (α := ℝ) (Fintype.card K)) (amplitude_q K)
  induction t,ht' using Nat.le_induction with
  | base =>
    apply (wave_two π h.scale hi s).trans
    apply (mul_le_mul_of_nonneg_right (amplitude_ge K) (norm_nonneg _)).trans
    have h0 : 0 ≤ amplitude K * ‖F‖ := by positivity
    norm_num
    linarith
  | succ t ht' ih =>
    have h1 := norm_le_norm_sub_add (wave π F (t+1) s) (wave π F t s)
    apply (h1.trans (add_le_add (wave_change π hp h ht hi ht' s) ih)).trans_eq
    rw [Nat.cast_succ]
    ring

lemma front_growth (hp : EnergyPos π) (h : Regular F) (ht : total F = 0)
    (hi : invariant π F) (n s : ℕ) (hs : s ≤ 1) :
    ‖front π F s (n+1)‖ ≤ 4*((n:ℝ)+2)*(amplitude K*‖F‖) := by
  have h0 := wave_growth π hp h ht hi (t := 2*n+3) (by omega) s
  rw [wave_at π (by omega),show (2*n+3-s)/2 = n+1 by omega] at h0
  apply h0.trans_eq
  push_cast
  ring

end DSWBlock.Plane

end

end zWaveGrowth

section zWaveBound

/-! Energy positivity gives a linear bound at arbitrary levels. -/

noncomputable section
open Polynomial Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {F : Vec R}

lemma U_front_bound (h : hom F) (hi : invariant π F) (n : ℕ) :
    (Fintype.card K:ℝ) * ‖U π (n+2) F‖ ≤
    (Fintype.card K:ℝ) * ‖front π F 1 (n+1)‖ + ‖front π F 0 (n+1)‖ + ‖U π (n+1) F‖ := by
  have hh := sub_eq_iff_eq_add.mp (U_front π h hi n)
  have hs := norm_add_le ((Fintype.card K:ℂ) • front π F 1 (n+1) - front π F 0 (n+1))
    (U π (n+1) F)
  have h1 := hs.trans (add_le_add (norm_sub_le _ _) le_rfl)
  rwa [← hh,norm_smul,norm_smul,Complex.norm_natCast] at h1

lemma q_two (K : Type) [Field K] [Fintype K] : (2:ℝ) ≤ Fintype.card K := by
  exact_mod_cast Fintype.one_lt_card (α := K)

lemma U_wave_invariant (hp : EnergyPos π) (h : Regular F) (ht : total F = 0)
    (hi : invariant π F) (n : ℕ) :
    ‖U π n F‖ ≤ ((n:ℝ)+1)*(12*amplitude K)*‖F‖ := by
  have hq := q_two K
  have h1 := amplitude_q K
  have hc : 0 ≤ amplitude K := by linarith
  induction n with
  | zero =>
    rw [U_zero]
    apply le_mul_of_one_le_left (norm_nonneg _)
    rw [Nat.cast_zero]
    linarith
  | succ n ih =>
    cases n with
    | zero =>
      apply (U_one_norm π h.scale).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      norm_num
      linarith
    | succ n =>
      have hq0 : 0 < (Fintype.card K:ℝ) := by positivity
      apply le_of_mul_le_mul_left _ hq0
      apply (U_front_bound π h.scale hi n).trans
      have hh := add_le_add (add_le_add (mul_le_mul_of_nonneg_left
        (front_growth π hp h ht hi n 1 le_rfl) hq0.le)
        (front_growth π hp h ht hi n 0 (by omega))) ih
      apply hh.trans
      push_cast
      linarith only [mul_le_mul_of_nonneg_right hq (show
        0 ≤ ((n:ℝ)+2)*(amplitude K*‖F‖) by positivity),
        show 0 ≤ (Fintype.card K:ℝ)*amplitude K*‖F‖ by positivity]

theorem U_energy_bound (hp : EnergyPos π) (h : Regular F) (ht : total F = 0) (n : ℕ) :
    ‖U π n F‖ ≤ ((n:ℝ)+1)*(14*amplitude K)*‖F‖ := by
  have h0 := le_trans (Nat.cast_nonneg (α := ℝ) (Fintype.card K)) (amplitude_q K)
  have h1 := U_wave_invariant π hp (h.part π) (part_total π ht) (invariant_part π F) n
  have hu := h1.trans (mul_le_mul_of_nonneg_left (part_norm π F) (by positivity))
  have h2 : F = F - invariantPart π F + invariantPart π F := (sub_add_cancel _ _).symm
  conv_lhs => rw [h2,map_add]
  apply (norm_add_le _ _).trans
  apply (add_le_add (remainder_norm π n h) hu).trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [amplitude_q K,show 0 ≤ (n:ℝ) * amplitude K by positivity]

end DSWBlock.Plane

end

end zWaveBound

section zFiniteGap

/-! Once a window covers the ring the remaining reciprocal weights telescope. -/

noncomputable section
open Polynomial Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {m n : ℕ}

def limitWindow (X : Vec R) (m : ℕ) : ℝ := window π X m + ‖A X‖^2 / (m+1)

def FiniteGap (m : ℕ) : Prop :=
  ∀ X : Vec R, Root π X →
    ((Fintype.card K:ℝ)+1) * limitWindow π X m ≤ 2*‖X‖^2

lemma window_mono (X : Vec R) (hm : m ≤ n) : window π X m ≤ window π X n :=
  sum_le_sum_of_subset_of_nonneg (range_mono hm) fun _ _ _ => by positivity

lemma limit_succ (X : Vec R) (hp : P π (m+2) X = A X) :
    limitWindow π X (m+1) = limitWindow π X m := by
  rw [limitWindow,limitWindow,window_succ,hp,Nat.cast_succ]
  have h1 : 0 < (m:ℝ)+1 := by positivity
  have h2 : 0 < (m:ℝ)+2 := by positivity
  rw [show (m:ℝ)+1+1 = m+2 by ring]
  field_simp
  ring

lemma window_limit_le (X : Vec R) (hp : ∀ Y, P π (m+2) Y = A Y) (n : ℕ) :
    window π X n ≤ limitWindow π X m := by
  rcases le_total n m with h|h
  · exact (window_mono π X h).trans (le_add_of_nonneg_right (by positivity))
  have he : limitWindow π X n = limitWindow π X m := by
    induction n,h using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      have hh : P π (n+2) X = A X := by
        rw [← PP_le π (Nat.add_le_add_right h 2) X,hp,AP]
      exact (limit_succ π X hh).trans ih
  rw [← he]
  exact le_add_of_nonneg_right (by positivity)

theorem FiniteGap.gap (hg : FiniteGap π m) (hp : ∀ Y, P π (m+2) Y = A Y) : Gap π := by
  intro X h n
  exact (mul_le_mul_of_nonneg_left (window_limit_le π X hp n) (by positivity)).trans (hg X h)

lemma A_real (X Y : Vec R) : ⟪A X,Y⟫_ℝ = ⟪X,A Y⟫_ℝ := by
  rw [real_re,real_re X,A_inner]

lemma Root.Z_eq {F : Vec R} (h : Root π F) :
    Z π F = ((Fintype.card K:ℂ)-1) • F := by
  have he := bruhat π h.regular.scale h.fix
  rw [h.flip,h.fix,h.flip,h.fix,ZW π h.regular.scale,h.flip,← ZP,h.fix] at he
  have he' := congrArg (fun y => (Fintype.card K:ℂ) • y) he
  simp only [smul_inv_smul₀ (q_ne K)] at he'
  rw [sub_smul,one_smul,he']
  abel

lemma Root.inv {F : Vec R} (h : Root π F) : invariant π F := by
  intro u
  have he := DZ π u F
  rw [h.Z_eq π,← card_unit,map_smul] at he
  simpa only [inv_smul_smul₀ (card_ne Kˣ)] using
    congrArg (fun x => (Fintype.card Kˣ:ℂ)⁻¹ • x) he

lemma Root.starOp_sq {F : Vec R} (h : Root π (starOp π F)) (hf : P π 1 F = F) :
    ‖starOp π F‖^2 = ((Fintype.card K:ℝ)+1) * (‖F‖^2+(Fintype.card K:ℝ)*⟪W F,F⟫_ℝ)
    := by
  have he := h.inner π F
  rw [real_inner_self_eq_norm_sq,starOp_def π F,inner_add_right,
    real_inner_self_eq_norm_sq,← Complex.ofReal_natCast,Complex.coe_smul,
    real_inner_smul_right,real_inner_comm _ F, P_real,hf] at he
  exact he

end DSWBlock.Plane

end

end zFiniteGap

section zFlatGap

/-! The terminal projection obeys the sharp inequality over every finite
residue algebra. In particular this covers the whole test in degree two. -/

noncomputable section
open Polynomial Finset
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable (π : K[X] →+* R) {X Y : Vec R}

lemma Root.test (h : Root π X) (hy : Root π (starOp π Y)) (hp : P π 1 Y = Y)
    (h1 : ‖Y‖^2 + (Fintype.card K:ℝ) * ⟪W Y,Y⟫_ℝ ≤ 2*⟪Y,X⟫_ℝ) :
    ((Fintype.card K:ℝ)+1) * ⟪Y,X⟫_ℝ ≤ 2*‖X‖^2 := by
  have he := sq_nonneg ‖starOp π Y - (2:ℝ) • X‖
  rw [norm_sub_sq_real,hy.starOp_sq π hp,real_inner_smul_right,h.inner π Y,norm_smul,
    Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  linarith only [he,mul_le_mul_of_nonneg_left h1 (show 0 ≤ (Fintype.card K:ℝ)+1 by positivity)]

lemma Root.invariant_P (h : Root π X) (s : ℕ) : invariant π (P π s X) := by
  intro u
  rw [← PD,h.inv π u]

lemma Root.starOp_P (h : Root π X) {s : ℕ} (hs : 1 ≤ s) :
    Root π (starOp π (P π s X)) :=
  root_starOp π (h.regular.P π _) (by rw [total_P,h.centered]) (PP_le π hs _)
    (h.invariant_P π s)

lemma Root.top [Nontrivial R] (h : Root π X) {s : ℕ} (hs : 1 ≤ s)
    (hp : ∀ F, P π s F = A F) :
    ((Fintype.card K:ℝ)+1) * ‖A X‖^2 ≤ 2*‖X‖^2 := by
  have hy := h.starOp_P π hs
  rw [hp] at hy
  have he : ⟪A X,X⟫_ℝ = ‖A X‖^2 := by
    rw [← real_inner_self_eq_norm_sq, ← A_real (A X) _, AA]
  rw [← he]
  apply h.test π hy (PA π 1 _)
  rw [he]
  have hu := mix_finite (π.comp C) _ h.regular.A (by rw [total_A,h.centered]) (AA _)
  have ht : ⟪W (A X),A X⟫_ℝ ≤ ‖A (W (A X))‖ * ‖A X‖ := by
    have hc := re_inner_le_norm (𝕜 := ℝ) (A (W (A X))) (A X)
    change ⟪A (W (A X)),A X⟫_ℝ ≤ _ at hc
    rwa [A_real, AA] at hc
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Fintype.card K)),
    mul_le_mul_of_nonneg_right hu (norm_nonneg (A X))]

theorem Flat.gap [Nontrivial R] (h : Flat π) : Gap π := by
  apply FiniteGap.gap π (m := 0) _ h
  intro X hx
  simpa [limitWindow,window] using hx.top π (s := 2) (by omega) h

end DSWBlock.Plane

end

end zFlatGap

section zShell

/-! Splitting the modulus Q*b. The residual incidence is a linear fractional
relation over the level Q, including for composite Q and for b sharing factors with Q. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K]
variable {ψ : K → ℂ} {Q H b z w a t : K[X]}

def connects (Q H b z w a t : K[X]) : Prop :=
  Q ∣ (z+b*a)*t+w*a+(z*w-H)/b

def admissible (H b z w : K[X]) : Prop :=
  IsCoprime w b ∧ b ∣ z*w-H

lemma split_det (hb : b ≠ 0) (Q H z w a t : K[X]) :
    Q*b ∣ (z+b*a)*(w+b*t)-H ↔ b ∣ z*w-H ∧ connects Q H b z w a t := by
  have he : (z+b*a)*(w+b*t)-H = z*w-H + b*((z+b*a)*t+w*a) := by ring
  by_cases hd : b ∣ z*w-H
  · have he' : (z+b*a)*(w+b*t)-H = b*((z+b*a)*t+w*a+(z*w-H)/b) := by
      rw [he, mul_add b _ ((z*w-H)/b), EuclideanDomain.mul_div_cancel' hb hd, add_comm]
    rw [he', mul_comm Q b, mul_dvd_mul_iff_left hb, and_iff_right hd, connects]
  · simp only [he,hd,false_and,iff_false]
    exact fun h => (hd ((dvd_add_left (dvd_mul_right b _)).mp ((dvd_mul_left b Q).trans h))).elim

lemma split_primitive (hb : b ≠ 0) (hH : IsCoprime Q H) (z w a t : K[X]) :
    (IsCoprime (w+b*t) (Q*b) ∧ Q*b ∣ (z+b*a)*(w+b*t)-H) ↔
      admissible H b z w ∧ connects Q H b z w a t := by
  constructor
  · rintro ⟨h,hd⟩
    obtain ⟨he,hc⟩ := (split_det hb Q H z w a t).mp hd
    exact ⟨⟨h.of_mul_right_right.of_add_mul_left_left,he⟩,hc⟩
  · rintro ⟨⟨h,he⟩,hc⟩
    have hd := (split_det hb Q H z w a t).mpr ⟨he,hc⟩
    have hq := coprime_det hH ((dvd_mul_right Q b).trans hd)
    exact ⟨hq.mul_right (h.add_mul_left_left t), hd⟩

variable [Fintype K]

lemma short_E (hψ : Good ψ) (hQ : Q ≠ 0) (hb : b ≠ 0)
    (ha : a ∈ V K Q.natDegree) (hz : z ∈ V K b.natDegree) :
    E ψ (Q*b) (a*z) = 1 := by
  have h0 := zero_char ψ hψ.add hψ.norm
  rcases mem_iff.mp ha with rfl|ha
  · simp [E,h0]
  rcases mem_iff.mp hz with rfl|hz
  · simp [E,h0]
  by_cases h : a*z = 0
  · simp [E,h,h0]
  have hd : (a*z).natDegree < (Q*b).natDegree-1 := by
    rw [natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), natDegree_mul hQ hb]
    omega
  have hx := CuspFiber.lower (mul_ne_zero hQ hb) (x := a*z)
    (mem_iff.mpr (Or.inr (by omega)))
  rw [E, hx, coeff_eq_zero_of_natDegree_lt hd, h0]

lemma lift_E (hψ : Good ψ) (hQ : Q ≠ 0) (hb : b.Monic)
    (ha : a ∈ V K Q.natDegree) (hz : z ∈ V K b.natDegree) (x : K[X]) :
    E ψ (Q*b) (a*(z+b*x)) = E ψ Q (a*x) := by
  rw [mul_add, hψ.E_add, short_E hψ hQ hb.ne_zero ha hz, one_mul, mul_left_comm a b x,
    mul_comm Q b, CuspFiber.mult_char ψ hb hQ]

def incidence (Q H b z w a t : K[X]) (u : ℂ) :=
  if admissible H b z w ∧ connects Q H b z w a t then u else 0

lemma kl_split (hψ : Good ψ) (hQ : Q ≠ 0) (hb : b.Monic) (hH : IsCoprime Q H)
    {m l : K[X]} (hm : m ∈ V K Q.natDegree) (hl : l ∈ V K Q.natDegree) :
    Kl ψ (Q*b) (H*m) l =
    ∑ z ∈ V K b.natDegree, ∑ a ∈ V K Q.natDegree,
      ∑ w ∈ V K b.natDegree, ∑ t ∈ V K Q.natDegree,
        incidence Q H b z w a t (E ψ Q (m*a) * E ψ Q (l*t)) := by
  rw [kl_primitive (mul_ne_zero hQ hb.ne_zero)]
  rw [CuspFiber.lifts Q b hQ hb.ne_zero]
  refine sum_congr rfl fun z hz => sum_congr rfl fun a _ => ?_
  rw [CuspFiber.lifts Q b hQ hb.ne_zero]
  refine sum_congr rfl fun w hw => sum_congr rfl fun t _ => ?_
  simp only [incidence, split_primitive hb.ne_zero hH, hψ.E_add,
    lift_E hψ hQ hb hm hz, lift_E hψ hQ hb hl hw]

end DSWBlock

end

end zShell

section zSingle

/-! A single modulus acts with norm at most its size on any injective row set. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {c Q H : K[X]} {i j r d : ℕ}

lemma kl_ft (hψ : Good ψ) (hj : j ≤ c.natDegree) (f : K[X] → ℂ) (t : K[X]) :
    (∑ l ∈ V K j, f l * Kl ψ c t l) =
      ft ψ c (invSum c (ft ψ c (cut (V K j) f))) t := by
  unfold Kl
  simp_rw [mul_sum]
  rw [sum_comm, ft]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, invSum, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : c ∣ x*y-1
  · simp only [ite_eq_left h]
    rw [ft, sum_cut (V_subset hj), sum_mul]
    refine sum_congr rfl fun l _ => ?_
    rw [hψ.E_add, mul_comm l y]
    ring
  · simp [h]

lemma sample_mass (hc : c ≠ 0) (s : Finset K[X]) (w : K[X] → K[X])
    (hi : Set.InjOn (fun m => w m % c) ↑s) (g : K[X] → ℂ) :
    mass s (fun m => ft ψ c g (w m)) ≤ mass (V K c.natDegree) (ft ψ c g) := by
  apply sum_le_sum_of_injOn (fun m => w m % c) hi
  · intro x hx
    obtain ⟨m, _, rfl⟩ := mem_image.mp hx
    exact mod_mem hc _
  · intro m _
    rw [ft_mod hc]
  · exact fun _ _ _ => sq_nonneg _

lemma single_bound (hψ : Good ψ) (hc : c ≠ 0) (s : Finset K[X]) (w : K[X] → K[X])
    (hi : Set.InjOn (fun m => w m % c) ↑s) (hj : j ≤ c.natDegree) (f : K[X] → ℂ) :
    mass s (fun m => ∑ l ∈ V K j, f l * Kl ψ c (w m) l) ≤
      (Fintype.card K : ℝ)^(2*c.natDegree) * mass (V K j) f := by
  simp_rw [kl_ft hψ hj f]
  apply le_trans (sample_mass hc s w hi _)
  rw [parseval hψ hc, two_mul, pow_add, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans (inv_contraction hc _)
  rw [parseval hψ hc, mass_cut (V_subset hj)]

lemma single_level (hψ : Good ψ) (hQ : Q.Monic) (hr : Q.natDegree = r)
    (hH : IsCoprime Q H) (hi : i ≤ r) (hj : j ≤ r) (hd : r ≤ d)
    (hc : c ∈ mods Q d) (f : K[X] → ℂ) :
    mass ((V K i).erase 0) (fun m => ∑ l ∈ V K j, f l * Kl ψ c (H*m) l) ≤
      (Fintype.card K : ℝ)^(2*d) * mass (V K j) f := by
  obtain ⟨⟨hm, he⟩, hdvd⟩ := mem_mods.mp hc
  rw [← he]
  apply single_bound hψ hm.ne_zero _ (H * ·) _ (by omega)
  apply Set.InjOn.mono _ (mul_mod_inj hQ.ne_zero hH hdvd (i := i) (by omega))
  exact fun _ hx => erase_subset _ _ hx

lemma cs_sum_sq {α : Type} (s : Finset α) (g : α → ℂ) :
    ‖∑ a ∈ s, g a‖^2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖g a‖^2 := by
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s g) 2).trans sq_sum_le_card_mul_sum_sq

omit [Fintype K] in
lemma mass_sum_bound {α : Type} (s : Finset K[X]) (u : Finset α) (g : α → K[X] → ℂ)
    (L : ℝ) (h : ∀ c ∈ u, mass s (g c) ≤ L) :
    mass s (fun m => ∑ c ∈ u, g c m) ≤ (u.card : ℝ)^2 * L := by
  calc
    _ ≤ ∑ m ∈ s, ((u.card : ℝ) * ∑ c ∈ u, ‖g c m‖^2) :=
      sum_le_sum fun m _ => cs_sum_sq u (fun c => g c m)
    _ = (u.card : ℝ) * ∑ c ∈ u, mass s (g c) := by
      rw [← mul_sum, sum_comm]
      rfl
    _ ≤ _ := by
      rw [sq, mul_assoc, ← nsmul_eq_mul u.card L]
      exact mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ h) (by positivity)

lemma block_eq (ψ : K → ℂ) (Q H : K[X]) (j d : ℕ) (f : K[X] → ℂ) (m : K[X]) :
    block ψ Q H j d f m = ∑ c ∈ mods Q d, ∑ l ∈ V K j, f l * Kl ψ c (H*m) l := by
  simp only [block, mul_sum]
  rw [sum_comm]

lemma crude (hψ : Good ψ) (hQ : Q.Monic) (hr : Q.natDegree = r)
    (hH : IsCoprime Q H) (hi : i ≤ r) (hj : j ≤ r) (hd : r ≤ d) (f : K[X] → ℂ) :
    mass ((V K i).erase 0) (block ψ Q H j d f) ≤
      (Fintype.card K : ℝ) ^ (2*(d-r) + 2*d) * mass (V K j) f := by
  have hu := mass_sum_bound ((V K i).erase 0) (mods Q d)
    (fun c m => ∑ l ∈ V K j, f l * Kl ψ c (H*m) l) _
    (fun _ hc => single_level hψ hQ hr hH hi hj hd hc f)
  rw [card_mods hQ hr hd, Nat.cast_pow, ← mul_assoc, ← pow_mul, Nat.mul_comm (d-r),
    ← pow_add] at hu
  rw [show block ψ Q H j d f = _ from funext (block_eq ψ Q H j d f)]
  exact hu

lemma near_level (hψ : Good ψ) (hQ : Q.Monic) (hr : Q.natDegree = r)
    (hH : IsCoprime Q H) (hi : i ≤ r) (hj : j ≤ r) (hd : r ≤ d)
    {ε : ℝ} (hε : (d : ℝ) - r ≤ ε*d) (f : K[X] → ℂ) :
    mass ((V K i).erase 0) (block ψ Q H j d f) ≤
      Real.rpow (Fintype.card K : ℝ) (2*(1+ε)*d) * mass (V K j) f := by
  apply (crude hψ hQ hr hH hi hj hd f).trans
  apply mul_le_mul_of_nonneg_right _ (mass_nonneg _ _)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (Fintype.one_lt_card (α := K)).le
  · push_cast [Nat.cast_sub hd]
    linarith

end DSWBlock

end

end zSingle

section zWalk

/-! A sum of restricted permutations on the residue ring of the level. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q H b z w a a' t t' : K[X]} {j d : ℕ}

lemma connects_col (hQ : Q ≠ 0) (hH : IsCoprime Q H) (hb : b ≠ 0)
    (hz : admissible H b z w) (h : connects Q H b z w a t)
    (h' : connects Q H b z w a t') (ht : t ∈ V K Q.natDegree)
    (ht' : t' ∈ V K Q.natDegree) : t = t' := by
  have hd := (dvd_mul_right Q b).trans ((split_det hb Q H z w a t).mpr ⟨hz.2,h⟩)
  rw [mul_comm (z+b*a)] at hd
  have hc := coprime_det hH hd
  apply (dvd_sub_iff hQ ht ht').mp
  apply hc.symm.dvd_of_dvd_mul_left
  unfold connects at h h'
  simpa only [sub_mul, mul_sub, add_sub_add_right_eq_sub] using dvd_sub h h'

lemma connects_row (hQ : Q ≠ 0) (hH : IsCoprime Q H) (hb : b ≠ 0)
    (hz : admissible H b z w) (h : connects Q H b z w a t)
    (h' : connects Q H b z w a' t) (ha : a ∈ V K Q.natDegree)
    (ha' : a' ∈ V K Q.natDegree) : a = a' := by
  have hd := (dvd_mul_right Q b).trans ((split_det hb Q H z w a t).mpr ⟨hz.2,h⟩)
  have hc := coprime_det hH hd
  apply (dvd_sub_iff hQ ha ha').mp
  apply hc.symm.dvd_of_dvd_mul_left
  unfold connects at h h'
  convert dvd_sub h h' using 1
  ring

def shell (Q H b : K[X]) (F : K[X] → ℂ) (a : K[X]) : ℂ :=
  ∑ z ∈ V K b.natDegree, ∑ w ∈ V K b.natDegree,
    ∑ t ∈ V K Q.natDegree, incidence Q H b z w a t (F t)

def walk (Q H : K[X]) (k : ℕ) (F : K[X] → ℂ) (a : K[X]) : ℂ :=
  ∑ b ∈ M K k, shell Q H b F a

lemma kl_split' (hψ : Good ψ) (hQ : Q ≠ 0) (hb : b.Monic) (hH : IsCoprime Q H)
    {m l : K[X]} (hm : m ∈ V K Q.natDegree) (hl : l ∈ V K Q.natDegree) :
    Kl ψ (Q*b) (H*m) l =
    ∑ a ∈ V K Q.natDegree, ∑ z ∈ V K b.natDegree, ∑ w ∈ V K b.natDegree,
      ∑ t ∈ V K Q.natDegree, incidence Q H b z w a t (E ψ Q (m*a) * E ψ Q (l*t)) := by
  rw [kl_split hψ hQ hb hH hm hl, sum_comm]

lemma shell_ft (hψ : Good ψ) (hQ : Q ≠ 0) (hb : b.Monic) (hH : IsCoprime Q H)
    {m : K[X]} (hm : m ∈ V K Q.natDegree) (hj : j ≤ Q.natDegree) (f : K[X] → ℂ) :
    (∑ l ∈ V K j, f l * Kl ψ (Q*b) (H*m) l) =
      ft ψ Q (shell Q H b (ft ψ Q (cut (V K j) f))) m := by
  calc
    _ = ∑ l ∈ V K j, f l * (∑ a ∈ V K Q.natDegree, ∑ z ∈ V K b.natDegree,
        ∑ w ∈ V K b.natDegree, ∑ t ∈ V K Q.natDegree,
          incidence Q H b z w a t (E ψ Q (m*a) * E ψ Q (l*t))) :=
      sum_congr rfl fun _ hl => congrArg _ (kl_split' hψ hQ hb hH hm (V_subset hj hl))
    _ = _ := by
      simp only [mul_sum]
      rw [sum_comm, ft]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm, shell, sum_mul]
      refine sum_congr rfl fun z _ => ?_
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun w _ => ?_
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun t _ => ?_
      by_cases h : admissible H b z w ∧ connects Q H b z w a t
      · simp only [incidence, ite_eq_left h]
        rw [ft, sum_cut (V_subset hj), sum_mul]
        refine sum_congr rfl fun l _ => ?_
        rw [mul_comm t l]
        ring
      · simp [incidence, h]

lemma block_ft (hψ : Good ψ) (hQ : Q.Monic) (hH : IsCoprime Q H)
    {m : K[X]} (hm : m ∈ V K Q.natDegree) (hj : j ≤ Q.natDegree) (hd : Q.natDegree ≤ d)
    (f : K[X] → ℂ) :
    block ψ Q H j d f m =
      ft ψ Q (walk Q H (d-Q.natDegree) (ft ψ Q (cut (V K j) f))) m := by
  rw [block_eq, mods_eq hQ rfl hd, sum_image (mul_right_injective₀ hQ.ne_zero).injOn]
  rw [ft]
  simp only [walk, sum_mul]
  rw [sum_comm (s := V K Q.natDegree)]
  exact sum_congr rfl fun _ hb =>
    shell_ft hψ hQ.ne_zero (mem_M.mp hb).1 hH hm hj f

end DSWBlock

end

end zWalk
