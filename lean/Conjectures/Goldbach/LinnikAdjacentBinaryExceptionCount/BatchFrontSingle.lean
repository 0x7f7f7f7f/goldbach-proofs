import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchFrontInput
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitSlant
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

section FileFrontSingle

/-! Common scale bounds and the estimate at one divisor of a level. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical
noncomputable section

variable {t : Stage} {X A Z₀ ρ Z R b ε σ : ℝ} {k : ℕ} {g : Rule} {i : TripleKey} {q : Duo}


def frontFee (a : ℝ) := (10:ℝ)^50 * a^6

theorem fee_front : Fee frontFee :=
  (fee_const (show (1:ℝ) ≤ 10^50 by norm_num)).mul (fee_id.pow 6)

lemma frontFee_bound (hA : 1 ≤ A) (hb : 1 ≤ b) (hZ : 1 ≤ Z) :
    (10:ℝ)^50 * (b^2 * Z^4) ≤ frontFee (A+b+Z) := by
  have ha : 0 ≤ A := by linarith
  have hz : 0 ≤ Z := by linarith
  have hc : 0 ≤ b := by linarith
  unfold frontFee
  rw [show (6:ℕ) = 2+4 from rfl,pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul (pow_le_pow_left₀ hc (by linarith : b ≤ A+b+Z) 2)
    (pow_le_pow_left₀ hz (by linarith : Z ≤ A+b+Z) 4) (by positivity) (by positivity)

lemma Valid.front_E (ht : Valid t X A ρ Z₀ k) : 1 ≤ (t.E:ℝ) := by
  exact_mod_cast Nat.pos_of_dvd_of_pos ht.E ht.e.1

lemma Valid.front_Q (ht : Valid t X A ρ Z₀ k) : 0 < t.Q ∧ t.Q ≤ X^2 := by
  have he := ht.front_E
  have he' : 0 < (t.E:ℝ) := by linarith
  have hv : 0 < t.V := by linarith [ht.V.1]
  unfold Q
  refine ⟨by positivity,(div_le_self (sq_nonneg _) he).trans ?_⟩
  exact pow_le_pow_left₀ (by positivity) ht.V.2 2

lemma Valid.front_q (ht : Valid t X A ρ Z₀ k) (hq : q ∈ t.pairs) :
    t.Q ≤ ((q.1*q.2:ℕ):ℝ) ∧ ((q.1*q.2:ℕ):ℝ) ≤ 4*t.Q := by
  have h₁ := (ht.pair q hq).left
  have h₂ := (ht.pair q hq).right
  have hv : 0 < t.V := by linarith [ht.V.1]
  have he : 0 < (t.E:ℝ) := by linarith [ht.front_E]
  unfold Q
  rw [div_le_iff₀ he,← mul_div_assoc,le_div_iff₀ he]
  have eq : ((q.1*q.2:ℕ):ℝ)*t.E = (q.1:ℝ)*t.E₁*((q.2:ℝ)*t.E₂) := by
    unfold Stage.E
    push_cast
    ring
  rw [eq,show 4*t.V^2 = 2*t.V*(2*t.V) by ring,sq]
  constructor
  · exact mul_le_mul h₁.1 h₂.1 (by positivity) (by positivity)
  · exact mul_le_mul h₁.2 h₂.2 (by positivity) (by positivity)

lemma front_floor (hx : 1000 ≤ X) : X^10 ≤ (⌊X^100⌋₊:ℝ) := by
  have hx' : 1 ≤ X := by linarith
  have h₁ := pow_le_pow_right₀ hx' (show 11 ≤ (100:ℕ) by decide)
  have h₂ : X^10 + 1 ≤ X^11 := by
    rw [show X^11 = X^10*X by ring]
    nlinarith [show 1 ≤ X^10 from one_le_pow₀ hx']
  linarith [Nat.lt_floor_add_one (X^100)]

lemma Valid.front_Y (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X) :
    2*200^4*t.Y ≤ (⌊X^100⌋₊:ℝ) := by
  have h₁ := ht.d.1
  have h₂ := ht.e.1
  have hx₀ : 0 < X := by linarith
  have hU : 1/2 ≤ t.U := by
    unfold U
    rw [le_div_iff₀ (by positivity : 0 < (t.e:ℝ))]
    linarith [ht.e.2]
  have hB := ht.B
  have hs : 1/4 ≤ t.s := by
    unfold s
    apply Real.le_sqrt_of_sq_le
    nlinarith
  have hC : t.C ≤ X^3 := by
    have h₃ : 1 ≤ (t.d:ℝ)*t.e :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast h₁) (by exact_mod_cast h₂)
    have hp : 0 < t.P := by linarith [ht.P.1]
    have hv : 0 < t.V := by linarith [ht.V.1]
    apply (div_le_self (by positivity : 0 ≤ t.P*t.V^2) h₃).trans
    rw [show X^3 = X*X^2 by ring]
    exact mul_le_mul ht.P.2 (pow_le_pow_left₀ (by positivity) ht.V.2 2) (sq_nonneg _) (by positivity)
  have hr : t.r ≤ 4*X^3 := by
    unfold r
    rw [div_le_iff₀ (by linarith : 0 < t.s)]
    nlinarith [show 0 ≤ X^3 by positivity]
  have hr' := ht.front_r
  refine le_trans ?_ (front_floor hx)
  calc
    _ ≤ 2*200^4*(4*X^3)^2 := by unfold Y; gcongr
    _ = (32*200^4)*X^6 := by ring
    _ ≤ X^4*X^6 := mul_le_mul_of_nonneg_right
      (le_trans (by norm_num : (32:ℝ)*200^4 ≤ 1000^4) (pow_le_pow_left₀ (by norm_num) hx 4))
      (by positivity)
    _ = _ := by ring

lemma front_floor_small (hx : 1000 ≤ X) : 8*X^2 ≤ (⌊X^100⌋₊:ℝ) := by
  refine le_trans ?_ (front_floor hx)
  rw [show X^10 = X^8*X^2 by ring]
  exact mul_le_mul_of_nonneg_right
    (le_trans (by norm_num : (8:ℝ) ≤ 1000^8) (pow_le_pow_left₀ (by norm_num) hx 8))
    (sq_nonneg _)

lemma negatives_sum {M : Type*} [AddCommMonoid M] (S : Finset ℕ) (f : ℤ → M) :
    (∑ i ∈ negatives S, f i) = ∑ n ∈ S, f (-(n:ℤ)) := by
  unfold negatives
  apply sum_image
  intro a _ c _ h
  change -(a:ℤ) = -(c:ℤ) at h
  exact_mod_cast (neg_inj.mp h)

lemma scaled_sq (t : Stage) (b : ℝ) (S : Finset ℕ) :
    (∑ i ∈ negatives S, (t.headWeight b i)^2) =
      (∑ n ∈ S, ‖t.ω n‖^2)*(b/t.r)^2 := by
  rw [negatives_sum,sum_mul]
  simp [headWeight,mul_pow]

lemma scaled_mass (t : Stage) (b : ℝ) (S : Finset ℕ) :
    (∑ i ∈ negatives S, t.headWeight b i) =
      (∑ n ∈ S, ‖t.ω n‖)*(b/t.r) := by
  rw [negatives_sum,sum_mul]
  simp [headWeight]

lemma scaled_energy (hr : 0 < t.r) (b : ℝ) (S : Finset ℕ) :
    16*200^5*t.r^2*(∑ i ∈ negatives S, (t.headWeight b i)^2) =
      16*200^5*b^2*(∑ n ∈ S, ‖t.ω n‖^2) := by
  rw [scaled_sq]
  field_simp

lemma energy_nn (t : Stage) : 0 ≤ t.energy := by
  unfold energy
  positivity

lemma mass_nn (t : Stage) : 0 ≤ t.mass := by
  unfold mass
  positivity

lemma front_factor (hA : 1 ≤ A) (hb : 1 ≤ b) (hZ : 1 ≤ Z) :
    16*200^5*b^2 ≤ frontFee (A+b+Z) ∧
    1600*(16*200^5)*b^2*Z^2 ≤ frontFee (A+b+Z) := by
  have hz : 0 ≤ Z := by linarith
  have hf := frontFee_bound hA hb hZ
  rw [← mul_assoc] at hf
  constructor
  · refine le_trans ?_ hf
    exact le_trans (mul_le_mul_of_nonneg_right (by norm_num : (16:ℝ)*200^5 ≤ 10^50)
      (sq_nonneg b)) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hZ))
  · refine le_trans ?_ hf
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (by norm_num : (1600:ℝ)*(16*200^5) ≤ 10^50) (sq_nonneg b))
      (pow_le_pow_right₀ hZ (by decide)) (sq_nonneg _) (by positivity)

theorem head_full (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X) (hA : 1 ≤ A) (hZ : 1 ≤ Z)
    (hτ : ∀ d : ℕ, (d:ℝ) ≤ X^100 → (d.divisors.card:ℝ) ≤ Z)
    (h : KernelRule g R b ε k) (hi : i ∈ g.triples) (hq : q ∈ t.pairs)
    {T : ℕ} (hT : T ∣ q.1*q.2) :
    form (tag T) (t.head g i q) (t.head g i q) ≤
      frontFee (A+b+Z) * (t.energy + t.mass^2 * Real.sqrt t.Y / T) := by
  have hq₀ := (ht.pair q hq).square.ne_zero
  have ht₀ := Nat.pos_of_dvd_of_pos hT (Nat.pos_of_ne_zero hq₀)
  have hr := ht.front_r
  have hY : 0 ≤ t.Y := sq_nonneg _
  have h₁ : 2*200^2*t.Y ≤ X^100 :=
    le_trans (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)*200^2 ≤ 2*200^4) hY)
      ((ht.front_Y hx).trans (Nat.floor_le (by positivity)))
  have h₂ (m : ℤ) (hm : m ∈ t.headSet q) : (m.natAbs.divisors.card:ℝ) ≤ Z := by
    apply hτ
    unfold headSet negatives at hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    simpa only [Int.natAbs_neg,Int.natAbs_natCast] using
      (ht.freq n (mem_filter.mp hn).1).2.1.trans
        (le_self_pow₀ (by linarith : 1 ≤ X) (by decide))
  have hz : 0 ≤ Z := by linarith
  have h₃ := (head_packet ht h hi q).full ht₀.ne' ((head_admissible ht q).dvd hT)
    (show 2*200^2*t.r*t.r ≤ 2*200^2*t.Y by unfold Y; exact le_of_eq (by ring))
    hz (fun d hd => hτ d (hd.trans h₁)) h₂
  have h₄ : Real.sqrt (2*200^2*t.Y) ≤ 400 * Real.sqrt t.Y := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2*200^2)]
    gcongr
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have he : (∑ n ∈ t.terms q, ‖t.ω n‖^2) ≤ t.energy :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  have hm : (∑ n ∈ t.terms q, ‖t.ω n‖) ≤ t.mass :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  have hb := h.cost
  have hb₀ : 0 < b := by linarith
  obtain ⟨ha,hb'⟩ := front_factor hA hb hZ
  apply h₃.trans
  rw [headSet,scaled_energy hr,scaled_mass,mul_add]
  refine add_le_add (mul_le_mul ha he (by positivity) (by exact le_trans (by positivity) ha)) ?_
  calc
    _ ≤ 16*200^5*t.r^2*Z^2*(4*(400*Real.sqrt t.Y)/T)*(t.mass*(b/t.r))^2 := by gcongr
    _ = 1600*(16*200^5)*b^2*Z^2*(t.mass^2*Real.sqrt t.Y/T) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb' (by positivity)

end
end AdjacentPair.Projective.Stage

end FileFrontSingle

section FileFrontAverage

/-! Möbius removal of the masks on the first packet. Each divisor selects
one signal independent of the level, so the two intervals are summed before
summing the energies of the selected frequency sets. -/
namespace AdjacentPair.Projective.Stage
open Finset Filter
open scoped Classical
noncomputable section

variable {t : Stage} {X A Z₀ ρ Z R b ε σ : ℝ} {k : ℕ} {g : Rule} {i : TripleKey} {q : Duo}

open ArithmeticFunction
def clipped (t : Stage) (d : ℕ) : Stage := { t with ω := fun n => (moebius d : ℂ) * t.ω n }

lemma clipped_r (t : Stage) (d : ℕ) : (t.clipped d).r = t.r := rfl

def multiples (t : Stage) (d : ℕ) := t.F.filter (fun n => d ∣ n)

def slice (t : Stage) (g : Rule) (i : TripleKey) (d : ℕ) :=
  packet (negatives (t.multiples d)) ((t.clipped d).headSignal g i)

lemma slice_packet (ht : Valid t X A ρ Z₀ k)
    (h : KernelRule g R b ε k) (hi : i ∈ g.triples) (d : ℕ) :
    Packet (negatives (t.multiples d)) ((t.clipped d).headSignal g i) t.r 200
      (t.headWeight b) := by
  refine ⟨ht.front_r,by norm_num,?_,fun m _ => head_vertical _ _ _ _⟩
  intro m _
  have hr : 0 < (t.clipped d).r := ht.front_r
  have hb : 0 < b := by linarith [h.cost]
  apply (front_term hr h hi m).raise
  have hr' := ht.front_r
  change ‖(moebius d : ℂ) * t.ω m.natAbs‖ * (b / t.r) ≤ ‖t.ω m.natAbs‖ * (b / t.r)
  rw [norm_mul]
  have hμ : ‖(moebius d : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast (abs_moebius_le_one (n := d))
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hμ) (by positivity)

lemma slice_eq (t : Stage) (g : Rule) (i : TripleKey) (d : ℕ) :
    t.slice g i d = ∑ n ∈ t.multiples d,
      (moebius d : ℂ) • note (-(n:ℤ)) (t.headSignal g i (-(n:ℤ))) := by
  rw [slice,packet,negatives_sum]
  refine sum_congr rfl fun n _ => ?_
  funext x
  by_cases hx : Strip x
  · simp only [note,Pi.smul_apply,smul_eq_mul,trim_on hx]
    simp only [tune,headSignal,clipped_r]
    simp [clipped] <;> ring
  · simp [note,trim_off hx]

lemma indicator_coeff (n : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ m ∈ d.divisors, if m ∣ n then (moebius m : ℂ) else 0) =
      if n.Coprime d then 1 else 0 := by
  have hg : Nat.gcd n d ≠ 0 := (Nat.gcd_pos_of_pos_right n hd).ne'
  have he : d.divisors.filter (fun m => m ∣ n) = (Nat.gcd n d).divisors := by
    ext m
    simp [Nat.mem_divisors,Nat.dvd_gcd_iff,hg,hd.ne',and_comm]
  rw [← sum_filter,he]
  have h := congrArg (fun F : ArithmeticFunction ℂ => F (Nat.gcd n d))
    (coe_moebius_mul_coe_zeta (R := ℂ))
  simpa only [coe_mul_zeta_apply,intCoe_apply,ArithmeticFunction.one_apply,
    Nat.coprime_iff_gcd_eq_one] using h

lemma head_slices (t : Stage) (g : Rule) (i : TripleKey) (hq : q.1*q.2 ≠ 0) :
    t.head g i q = ∑ d ∈ (q.1*q.2).divisors, t.slice g i d := by
  rw [head,headSet,packet,negatives_sum,terms,sum_filter]
  simp_rw [slice_eq,multiples,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [show ∀ (d : ℕ) (a : Signal), (if d ∣ n then (moebius d : ℂ) • a else 0) =
       (if d ∣ n then (moebius d : ℂ) else 0) • a from
       fun d a => by split <;> simp]
  rw [← sum_smul,indicator_coeff n (Nat.pos_of_ne_zero hq)]
  split <;> simp

def levels (t : Stage) := t.pairs.image fun q => q.1*q.2

def screen (t : Stage) := t.pairs.biUnion fun q => (q.1*q.2).divisors

lemma level_in (hq : q ∈ t.pairs) : q.1*q.2 ∈ t.levels :=
  mem_image.mpr ⟨q,hq,rfl⟩

lemma front_height (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X)
    {m : ℕ} (hm : m ∈ t.levels) : 0 < m ∧ (m:ℝ) ≤ X^100 := by
  unfold levels at hm
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  refine ⟨Nat.pos_of_ne_zero (ht.pair q hq).square.ne_zero,?_⟩
  have h₁ := (ht.front_q hq).2
  have h₂ := ht.front_Q.2
  exact le_trans (by linarith [sq_nonneg X] : ((q.1*q.2:ℕ):ℝ) ≤ 8*X^2)
    ((front_floor_small hx).trans (Nat.floor_le (by positivity)))

lemma screen_bound (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X)
    (hτ : ∀ d : ℕ, (d:ℝ) ≤ X^100 → (d.divisors.card:ℝ) ≤ Z)
    (h : KernelRule g R b ε k) (hi : i ∈ g.triples) (hq : q ∈ t.pairs) :
    form (component 1 (q.1*q.2)) (t.head g i q) (t.head g i q) ≤
      Z * ∑ d ∈ t.screen, form (component 1 (q.1*q.2)) (t.slice g i d) (t.slice g i d) := by
  have hp := front_height ht hx (level_in hq)
  have hs (d : ℕ) : Seed (t.slice g i d) := (slice_packet ht h hi d).seed
  have hw : Positive (component 1 (q.1*q.2)) := fun _ hf =>
    form_layer_nn hf one_ne_zero _
  rw [head_slices t g i hp.1.ne']
  apply (hw.sum_bound (fun d _ => hs d)).trans
  apply mul_le_mul (hτ _ hp.2) _ (sum_nonneg fun d _ => hw _ (hs d))
    (le_trans (by positivity) (hτ _ hp.2))
  exact sum_le_sum_of_subset_of_nonneg
    (subset_biUnion_of_mem (fun v : Duo => (v.1*v.2).divisors) hq)
    (fun d _ _ => hw _ (hs d))

lemma level_card (t : Stage) {m : ℕ} (hm : 0 < m) :
    (t.pairs.filter (fun q => q.1*q.2 = m)).card ≤ m.divisors.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro q hq
    have h : q.1*q.2 = m := (mem_filter.mp hq).2
    exact Nat.mem_divisors.mpr ⟨⟨q.2,h.symm⟩,hm.ne'⟩
  · intro q hq q' hq' he
    have h : q.1*q.2 = m := (mem_filter.mp hq).2
    have h' : q'.1*q'.2 = m := (mem_filter.mp hq').2
    have hp : 0 < q.1 := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn,zero_mul] at h
      exact hm.ne' h.symm
    apply Prod.ext he
    exact Nat.eq_of_mul_eq_mul_left hp (h.trans (by rw [he]; exact h'.symm))

lemma regroup_levels (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X)
    (hτ : ∀ d : ℕ, (d:ℝ) ≤ X^100 → (d.divisors.card:ℝ) ≤ Z)
    (F : ℕ → ℝ) (hF : ∀ m, 0 ≤ F m) :
    (∑ q ∈ t.pairs, F (q.1*q.2)) ≤ Z * ∑ m ∈ t.levels, F m := by
  have hin : ∀ q ∈ t.pairs, q.1*q.2 ∈ t.levels := fun _ hq => level_in hq
  rw [← sum_fiberwise_of_maps_to' (g := fun q : Duo => q.1*q.2) hin F,mul_sum]
  apply sum_le_sum
  intro m hm
  have h := front_height ht hx hm
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (level_card t h.1)).trans (hτ m h.2)) (hF m)

lemma screen_energy (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X)
    (hτ : ∀ d : ℕ, (d:ℝ) ≤ X^100 → (d.divisors.card:ℝ) ≤ Z) :
    (∑ d ∈ t.screen, ∑ n ∈ t.multiples d, ‖t.ω n‖^2) ≤ Z * t.energy := by
  simp_rw [multiples,sum_filter]
  rw [sum_comm,energy,mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hp,hn',_⟩ := ht.freq n hn
  have hs : (t.screen.filter fun d => d ∣ n) ⊆ n.divisors :=
    fun _ hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hp.ne'⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs)).trans
    (hτ n (hn'.trans (le_self_pow₀ (by linarith : 1 ≤ X) (by decide))))) (sq_nonneg _)

lemma interval_cost {W : ℝ} (hQ : 0 < t.Q) (hw : t.Q ≤ W) (hw' : W ≤ 8*t.Q) :
    bandSize (2*200^4*t.r^2) 1 W ≤ 10^10 * t.Q * (1+t.Y/t.Q^2) := by
  have hy : 0 ≤ t.Y := sq_nonneg _
  have hw₀ : 0 < W := hQ.trans_le hw
  rw [bandSize,Nat.cast_one,one_mul]
  calc
    _ ≤ 8*t.Q+2*200^4*t.Y/t.Q := add_le_add hw' (div_le_div_of_nonneg_left (by positivity) hQ hw)
    _ ≤ 10^10*t.Q+10^10*t.Y/t.Q := by
      apply add_le_add (mul_le_mul_of_nonneg_right (by norm_num) hQ.le)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hy) hQ.le
    _ = _ := by field_simp

lemma at_interval (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X)
    (hu : Uniform ⌊X^100⌋₊ σ) (hz : (⌊X^100⌋₊:ℝ)^σ ≤ Z)
    {f : Signal} (hb : Broad f t.r 200) (hf : Seed f)
    {W : ℝ} {S : Finset ℕ} (h₁ : 1 ≤ W) (h₂ : t.Q ≤ W) (h₃ : W ≤ 8*t.Q)
    (hS : ∀ n ∈ S, W ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*W) :
    (∑ n ∈ S, form (component 1 n) f f) ≤
      broadCost 200 * (Z * (10^10 * t.Q * (1+t.Y/t.Q^2))) * raw f := by
  have h₄ : W ≤ (⌊X^100⌋₊:ℝ) :=
    h₃.trans ((mul_le_mul_of_nonneg_left ht.front_Q.2 (by norm_num : (0:ℝ) ≤ 8)).trans
      (front_floor_small hx))
  have h₅ := hu.broad_folded hb hf (one_ne_zero : (1:ℕ) ≠ 0)
    (ht.front_Y hx) h₁ h₄ (J := S) (fun n hn =>
      ⟨(hS n hn).1,(hS n hn).2,Nat.coprime_one_left _⟩)
  simp only [one_mul] at h₅
  refine h₅.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (raw_nn _))
  exact mul_le_mul hz (interval_cost ht.front_Q.1 h₂ h₃)
    (by unfold bandSize; positivity) (le_trans (by positivity) hz)

lemma levels_cost (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X)
    (hu : Uniform ⌊X^100⌋₊ σ) (hz : (⌊X^100⌋₊:ℝ)^σ ≤ Z)
    (hne : t.pairs.Nonempty) {f : Signal} (hb : Broad f t.r 200) (hf : Seed f) :
    (∑ n ∈ t.levels, form (component 1 n) f f) ≤
      2 * (broadCost 200 * (Z * (10^10 * t.Q * (1+t.Y/t.Q^2))) * raw f) := by
  obtain ⟨q,hq⟩ := hne
  have hp : 1 ≤ ((q.1*q.2:ℕ):ℝ) := by
    exact_mod_cast (front_height ht hx (level_in hq)).1
  have hQ := ht.front_Q.1
  let W := max 1 t.Q
  have h₁ : 1 ≤ W := le_max_left _ _
  have h₂ : t.Q ≤ W := le_max_right _ _
  have h₃ : W ≤ 4*t.Q := max_le (hp.trans (ht.front_q hq).2) (by linarith)
  rw [two_mul,← sum_filter_add_sum_filter_not (s := t.levels)
    (p := fun n : ℕ => (n:ℝ) ≤ 2*W)]
  apply add_le_add
  · apply at_interval ht hx hu hz hb hf h₁ h₂ (by linarith)
    intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    exact ⟨max_le (by exact_mod_cast (front_height ht hx (level_in hv)).1)
      (ht.front_q hv).1,h⟩
  · apply at_interval ht hx hu hz hb hf (W := 2*W) (by linarith) (by linarith) (by linarith)
    intro n hn
    obtain ⟨hn,h⟩ := mem_filter.mp hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    exact ⟨le_of_not_ge h, (ht.front_q hv).2.trans (by linarith)⟩

theorem head_average (ht : Valid t X A ρ Z₀ k) (hx : 1000 ≤ X) (hA : 1 ≤ A) (hZ : 1 ≤ Z)
    (hτ : ∀ d : ℕ, (d:ℝ) ≤ X^100 → (d.divisors.card:ℝ) ≤ Z)
    (hu : Uniform ⌊X^100⌋₊ σ) (hz : (⌊X^100⌋₊:ℝ)^σ ≤ Z)
    (h : KernelRule g R b ε k) (hi : i ∈ g.triples) (hne : t.pairs.Nonempty) :
    (∑ q ∈ t.pairs, form (component 1 (q.1*q.2)) (t.head g i q) (t.head g i q)) ≤
      frontFee (A+b+Z) * t.Q * t.energy * (1+t.Y/t.Q^2) := by
  have hQ := ht.front_Q.1
  have hy : 0 ≤ t.Y := sq_nonneg _
  have he := t.energy_nn
  have hb := h.cost
  have hz' : 0 ≤ Z := by linarith
  let C := broadCost 200 * (Z * (10^10 * t.Q * (1+t.Y/t.Q^2)))
  let B := Z * (2 * (C * (16*200^5*b^2)))
  have hc : 0 ≤ C := by unfold C broadCost; positivity
  have hb' : 0 ≤ B := by unfold B; positivity
  let F (d n : ℕ) := form (component 1 n) (t.slice g i d) (t.slice g i d)
  have bound (d : ℕ) :
      (∑ q ∈ t.pairs, F d (q.1*q.2)) ≤ B * ∑ n ∈ t.multiples d, ‖t.ω n‖^2 := by
    have hp := slice_packet ht h hi d
    have hs : Seed (t.slice g i d) := hp.seed
    have hp' : ∀ n, 0 ≤ F d n := fun n => form_layer_nn hs one_ne_zero n
    have hr := hp.raw_le
    rw [scaled_energy ht.front_r] at hr
    apply (regroup_levels ht hx hτ (F d) hp').trans
    apply (mul_le_mul_of_nonneg_left (levels_cost ht hx hu hz hne hp.broad hs) hz').trans
    unfold B
    rw [mul_assoc Z,mul_assoc 2,mul_assoc C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hr hc) (by norm_num)) hz'
  calc
    _ ≤ ∑ q ∈ t.pairs, Z * ∑ d ∈ t.screen, F d (q.1*q.2) :=
      sum_le_sum fun _ hq => screen_bound ht hx hτ h hi hq
    _ = Z * ∑ d ∈ t.screen, ∑ q ∈ t.pairs, F d (q.1*q.2) := by
      rw [← mul_sum,sum_comm]
    _ ≤ Z * ∑ d ∈ t.screen, B * ∑ n ∈ t.multiples d, ‖t.ω n‖^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => bound d) hz'
    _ ≤ Z * (B * (Z * t.energy)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (screen_energy ht hx hτ) hb') hz'
    _ = (2 * broadCost 200 * 10^10 * (16*200^5) * (b^2*Z^4)) *
        t.Q * t.energy * (1+t.Y/t.Q^2) := by unfold B C; ring
    _ ≤ _ := by
      have HF : 2 * broadCost 200 * 10^10 * (16*200^5) * (b^2*Z^4) ≤ frontFee (A+b+Z) :=
        (mul_le_mul_of_nonneg_right (by unfold broadCost; norm_num)
          (by positivity : 0 ≤ b^2*Z^4)).trans (frontFee_bound hA hb hZ)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HF hQ.le) he) (by positivity)

end
end AdjacentPair.Projective.Stage

end FileFrontAverage
