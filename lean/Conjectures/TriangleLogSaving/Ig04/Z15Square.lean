import Conjectures.TriangleLogSaving.Ig04.M14Repair
import Conjectures.TriangleLogSaving.Ig04.M12Rows
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z39Batch
import Conjectures.Cuts.Refute6ba79041d61b00b969e1703c.Z41UniformTest

/- Odd rows add generators. In the logarithm of their Euler factors a
   quadratic term has to be placed at twice the original row index. -/
noncomputable section
namespace Weave
open Shape Quarter Finset PowerSeries BH04
open scoped Classical
variable {K j M : ℕ}

def twiceWave (f : Wave) : Wave := fun t => f (2*t)

lemma smooth_twice {l u B : ℝ} {f : Wave} (h : Smooth l u B f) :
    Smooth (2*l) (2*u) B (twiceWave f) := by
  refine ⟨?_,h.nn,?_⟩
  · have he : twiceWave f = Shape.average MeasureTheory.volume (Shape.density f) (fun x => 2*x) := by
      ext t : 1
      change f (2*t) = _
      calc
        _ = Shape.average MeasureTheory.volume (Shape.density f) id (2*t) := by rw [h.inverse]
        _ = _ := by
          unfold Shape.average
          simp only [id_eq,Shape.atom_scale]
    rw [he]
    refine (encl_average (h.supp.density_int h.int) (by fun_prop) ?_).supp
    filter_upwards with x hx
    have hu : x ∈ Set.Icc l u := Classical.byContradiction fun hv =>
      hx (h.supp.density_out h.int hv)
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  · intro t
    apply (h.decay (2*t)).trans
    apply div_le_div_of_nonneg_left h.nn (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg t]

def doubled (f : ℕ → Wave) (j : ℕ) : Wave :=
  if j/2+j/2 = j ∧ Odd (j/2) then f (j/2) else 0

def meanQ (K j : ℕ) := doubled (fun i => twiceWave (layer K i)) j

lemma Strong.amp_double (h : Strong K) (j : ℕ) : amp K j ≤ purse K (j+j) := by
  have hv : seedBase K ≤ basis K :=
    le_mul_of_one_le_right (seedBase_pos _).le (one_le_pow₀ h.gate_one)
  refine le_trans ?_ (pow_le_pow_left₀ (seedBase_pos K).le hv (j+j))
  rw [seedBase,←Real.exp_nat_mul,amp,Real.exp_le_exp,Nat.cast_add]
  have he : ((j:ℝ)+j)*(firstRate*blockL K) = 2*firstRate*ledge K j := by
    unfold ledge;ring
  rw [he,firstRate,chip]
  linarith only [h.large j]

lemma Strong.mean_smooth (h : Strong K) (hj : 1 ≤ j) :
    Smooth (ledge K j) (wall K j) (purse K j) (meanQ K j) := by
  rw [meanQ,doubled]
  split
  · rename_i hh
    set i := j/2
    have hi : 1 ≤ i := by omega
    have he := hh.1
    have hs := smooth_twice (h.layer_smooth hi)
    refine ⟨hs.supp.mono ?_ ?_,(h.purse_pos _).le,?_⟩
    · rw [←he,ledge_add,two_mul]
    · rw [←he,wall,Nat.cast_add,ceilL]
      nlinarith [Nat.cast_nonneg (α:=ℝ) i]
    · intro t
      refine (hs.decay t).trans (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
      rw [←he]
      exact h.amp_double i
  · refine ⟨(encl_zero ..).supp,(h.purse_pos j).le,?_⟩
    intro t
    rw [Pi.zero_apply,norm_zero]
    exact div_nonneg (h.purse_pos _).le (sq_nonneg _)

lemma Strong.twin_purse (h : Strong K) (hj : 1 ≤ j) :
    2*purse K j * tax ≤ Real.exp ((1/4+fat/10)*(age K j:ℝ)) := by
  have htwo : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  rw [mul_assoc]
  refine (mul_le_mul htwo (mul_le_mul_of_nonneg_left (h.toScale.qabsorbs hj h.pay)
    (h.purse_pos j).le) (mul_pos (h.purse_pos _) tax_pos).le (Real.exp_pos _).le).trans ?_
  rw [purse,basis,seedBase,h.toScale.gex,←Real.exp_nat_mul _ 5,←Real.exp_add,←Real.exp_nat_mul,
    ←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  have hh : (j:ℝ)*(firstRate*blockL K+↑(5:ℕ)*(rho*blockL K)) =
      (firstRate+5*rho)*ledge K j := by unfold ledge;push_cast;ring
  rw [hh]
  have ht := h.toScale.ledge_hi j
  unfold top dust at ht
  unfold firstRate chip dust rho fat
  linarith [h.toScale.age_huge hj]

lemma Strong.twin_toll (h : Strong K) (hj : 1 ≤ j) :
    toll (ledge K j) (16*j) (2*purse K j) ≤ Real.exp (-(age K j:ℝ)/5) := by
  have hn := normal_pos
  have hf := fare_pos
  have ht := tax_pos
  have h0 := h.purse_pos j
  unfold toll
  apply (mul_le_mul (mul_le_mul
    (mul_le_mul (h.toScale.qabsorbs hj h.toScale.shape) (h.toScale.count_slots hj) (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_right (h.toScale.qabsorbs hj h.toScale.fee) (by positivity))
    (by positivity) (by positivity)) (h.twin_purse hj) (by positivity) (by positivity)).trans
  simp only [←Real.exp_add,Real.exp_le_exp]
  have hh := (h.toScale.room j).1
  unfold dust fat
  linarith [h.toScale.age_huge hj,Nat.cast_nonneg (α:=ℝ) j]

namespace ArrayP
variable {a : ArrayP K} {ω : a.Toss}

def adjust (a : ArrayP K) (ω : a.Toss) (j : ℕ) :=
  PowerSeries.coeff j (reflect (a.repair ω)) - meanQ K j

lemma Calm.signed_smooth (h : a.Calm ω) (j : ℕ) :
    Smooth (ledge K j) (wall K j) (purse K j) (PowerSeries.coeff j (reflect (a.repair ω))) := by
  rw [reflect_coeff]
  split
  · refine ⟨(h.smooth j).supp.neg,(h.smooth j).nn,fun t => ?_⟩
    rw [Pi.neg_apply,norm_neg]
    exact (h.smooth j).decay t
  · exact h.smooth j

lemma Calm.adjust_smooth (h : a.Calm ω) (hj : 1 ≤ j) :
    Smooth (ledge K j) (wall K j) (2*purse K j) (a.adjust ω j) := by
  rw [two_mul,adjust]
  exact (h.signed_smooth j).sub (a.scale.mean_smooth hj)

def chorus (a : ArrayP K) (ω : a.Toss) (j : ℕ) :=
  ∑ i ∈ a.row j, Shape.val (bit (ω i)) * atom (Real.log (a.p i))

lemma Exact.chorus_eq (he : a.Exact M) (hq : a.Priced) (hj : 1 ≤ j) (hm : j ≤ M) :
    a.chorus ω j = Weave.deposit K j - a.note ω j := by
  rw [←he.deposit hq hj hm,chorus,note,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  ext t : 1
  simp only [ink,etaE,bit,Pi.sub_apply,Pi.mul_apply,Shape.val,Complex.ofReal_neg,
    Complex.ofReal_sub]
  ring

lemma Calm.chorus_bound (h : a.Calm ω) (hr : RiemannHypothesis) (he : a.Exact M)
    (hq : a.Priced) (hj : 1 ≤ j) (hm : j ≤ M) (t : ℝ) :
    ‖a.chorus ω j t - layer K j t‖ ≤ Real.exp (0.255 * ledge K j) * growth t := by
  have hg := (growth_pos t).le
  have hp : Real.exp (3*chip*ledge K j) ≤ sigmaB K j := by
    rw [sigmaB,Real.exp_le_exp,chip]
    linarith only [a.scale.large j]
  have hb : 2*sigmaB K j ≤ Real.exp (0.255 * ledge K j) := by
    apply (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1] :
      (2:ℝ) ≤ Real.exp 1) (sigmaB_pos _ _).le).trans
    rw [sigmaB,←Real.exp_add,Real.exp_le_exp,chip]
    linarith only [a.scale.long hj]
  rw [he.chorus_eq hq hj hm,Pi.sub_apply,sub_right_comm]
  refine (norm_sub_le ..).trans ((add_le_add ((a.scale.deposit_diff hr hj t).trans
    (mul_le_mul_of_nonneg_right hp hg)) (h j hj t)).trans ?_)
  rw [←add_mul,←two_mul]
  exact mul_le_mul_of_nonneg_right hb hg

lemma odd_composite (a : ArrayP K) (i : a.key) (hi : Odd (a.d i)) : ¬(a.p i).Prime := by
  obtain ⟨p,hp,_,he⟩ := a.prime i
  rw [he,show tag (a.d i) = true by simp [tag,hi]]
  exact mount_prime hp

lemma even_prime (a : ArrayP K) (i : a.key) (hi : ¬ Odd (a.d i)) : (a.p i).Prime := by
  obtain ⟨p,hp,_,he⟩ := a.prime i
  rw [he,show tag (a.d i) = false by simp [tag,hi]]
  exact hp

def squareJet (a : ArrayP K) (ω : a.Toss) : PS :=
  ∑ i, mon (a.d i + a.d i) (Shape.val (rising (a.p i) (ω i)) *
    atom (2*Real.log (a.p i)))

lemma square_zero (a : ArrayP K) (ω : a.Toss) : constantCoeff (a.squareJet ω) = 0 := by
  rw [squareJet,map_sum]
  refine sum_eq_zero fun i _ => mon_const ?_ _
  have := a.pos i
  omega

def doubledChorus (a : ArrayP K) (ω : a.Toss) (j : ℕ) : Wave :=
  ∑ i ∈ a.row j, Shape.val (bit (ω i)) * atom (2*Real.log (a.p i))

lemma doubledChorus_eval (a : ArrayP K) (ω : a.Toss) (j : ℕ) (t : ℝ) :
    a.doubledChorus ω j t = a.chorus ω j (2*t) := by
  simp only [doubledChorus,chorus,wave_sum,Pi.mul_apply,Shape.val,Shape.atom_scale]

lemma square_coeff (a : ArrayP K) (ω : a.Toss) (j : ℕ) :
    PowerSeries.coeff j (a.squareJet ω) = doubled (a.doubledChorus ω) j := by
  rw [squareJet,map_sum,doubled]
  split
  · rename_i hh
    rw [doubledChorus,row,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    rw [read_mon]
    by_cases hi : a.d i = j/2
    · have hodd : Odd (a.d i) := hi.symm ▸ hh.2
      rw [ite_eq_left (show j = a.d i + a.d i by omega),ite_eq_left hi,
        rising,ite_eq_right (a.odd_composite i hodd)]
    · rw [ite_eq_right (show j ≠ a.d i + a.d i by omega),ite_eq_right hi]
  · rename_i hh
    refine sum_eq_zero fun i _ => ?_
    rw [read_mon]
    split
    · rename_i he
      have hi : ¬Odd (a.d i) := by
        intro ho
        exact hh ⟨by omega, (show a.d i = j/2 by omega) ▸ ho⟩
      rw [rising,ite_eq_left (a.even_prime i hi)]
      ext t : 1
      simp [Shape.val]
    · rfl

lemma Calm.square_mass (h : a.Calm ω) (hj : 1 ≤ j) :
    Encl (age K (j+j)) (top (age K (j+j))) (packetMass (age K (j+j)))
      (a.doubledChorus ω j) := by
  have hQ : 2*ceilingQ K j ≤ packetMass (age K (j+j)) := by
    apply (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1] :
      (2:ℝ) ≤ Real.exp 1) (ceilingQ_pos _ _).le).trans
    rw [ceilingQ,packetMass,←Real.exp_add,Real.exp_le_exp,age_add,Nat.cast_add,chip,fat]
    have hu := a.scale.toScale.ledge_hi j
    unfold top dust at hu
    linarith only [hu,a.scale.toScale.age_huge hj]
  refine Encl.mono ?_ le_rfl le_rfl ((h.taken j).trans hQ)
  rw [doubledChorus,ArrayP.taken]
  refine Encl.sum _ _ _ fun i hi => ?_
  have hw := a.window i
  rw [a.in_row.mp hi] at hw
  change _ ∧ Real.log (a.p i) ≤ ceilL K j at hw
  have hl : (age K (j+j) : ℝ) ≤ 2*Real.log (a.p i) := by
    rw [age_add,Nat.cast_add];linarith [a.scale.age_le j,hw.1]
  have hu : 2*Real.log (a.p i) ≤ top (age K (j+j)) := by
    rw [age_add,top,Nat.cast_add]
    have hn := a.scale.ceil_le j
    unfold top at hn
    linarith [hw.2,Nat.cast_nonneg (α:=ℝ) j]
  have hh := ((encl_atom _).mono hl hu le_rfl).smul (bit (ω i))
  rw [mul_one,abs_of_nonneg (bit_nonneg _)] at hh
  exact hh

lemma Calm.square_encl (h : a.Calm ω) (hj : 1 ≤ j) :
    Encl (age K j) (top (age K j)) (packetMass (age K j))
      (PowerSeries.coeff j (a.squareJet ω)) := by
  rw [a.square_coeff,doubled]
  split
  · rename_i hh
    have hu := h.square_mass (show 1 ≤ j/2 by omega)
    rw [hh.1] at hu
    exact hu
  exact (encl_zero ..).mono le_rfl le_rfl (packetMass_pos _).le

lemma Calm.square_diff (h : a.Calm ω) (hr : RiemannHypothesis) (he : a.Exact M)
    (hq : a.Priced) (hj : 1 ≤ j) (hm : j ≤ M) (t : ℝ) :
    ‖PowerSeries.coeff j (a.squareJet ω) t - meanQ K j t‖ ≤
      Real.exp (0.13 * (age K j:ℝ)) * growth t := by
  rw [a.square_coeff,meanQ,doubled,doubled]
  by_cases ha : j/2+j/2 = j ∧ Odd (j/2)
  · rw [ite_eq_left ha,ite_eq_left ha,a.doubledChorus_eval,twiceWave]
    have hi : 1 ≤ j/2 := by omega
    have hu : 2*Real.exp (0.255*ledge K (j/2)) ≤ Real.exp (0.13*(age K j:ℝ)) := by
      apply (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1] :
        (2:ℝ) ≤ Real.exp 1) (Real.exp_pos _).le).trans
      have hrel : (age K j:ℝ) = (age K (j/2):ℝ) + age K (j/2) := by
        rw [←Nat.cast_add,←age_add,ha.1]
      rw [←Real.exp_add,Real.exp_le_exp,hrel]
      have hl := a.scale.toScale.ledge_hi (j/2)
      unfold top dust at hl
      linarith only [hl,a.scale.toScale.age_huge hi]
    apply (h.chorus_bound hr he hq hi (by omega) (2*t)).trans
    apply (mul_le_mul_of_nonneg_left (growth_double t) (Real.exp_pos _).le).trans
    rw [mul_left_comm,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (growth_pos _).le
  · rw [ite_eq_right ha,ite_eq_right ha,sub_self,norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (growth_pos _).le

end ArrayP
end Weave
end
