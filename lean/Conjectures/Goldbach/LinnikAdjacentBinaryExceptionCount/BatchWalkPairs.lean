import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchWalkBarrier
import Conjectures.Goldbach.ChenProgressionsNThirtieth.MertensCore
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrdQuantile

section FileWalkPairs

namespace AdjacentPair.Walk
open Finset
noncomputable section

variable {α ι κ : Type*}

def av (S : Finset ι) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun := avg S
  map_add' := by intros; simp [avg,sum_add_distrib,add_div]
  map_smul' := by intros; simp [avg,← mul_sum,mul_div_assoc]

theorem av_apply (S : Finset ι) (f : ι → ℝ) :
    av S f = (∑ i ∈ S, f i) / S.card := rfl

theorem av_mono {S : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ S, f i ≤ g i) :
    av S f ≤ av S g := div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem av_pos {S : Finset ι} {f : ι → ℝ} (h : ∀ i ∈ S, 0 ≤ f i) :
    0 ≤ av S f := div_nonneg (sum_nonneg h) (by positivity)

theorem av_congr {S : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ S, f i = g i) :
    av S f = av S g := by rw [av_apply,av_apply,sum_congr rfl h]

theorem av_const {S : Finset ι} (h : S.Nonempty) (r : ℝ) :
    av S (fun _ => r) = r := by
  have hn := h.card_pos
  rw [av_apply,sum_const,nsmul_eq_mul,mul_comm]
  exact mul_div_cancel_right₀ _ (by positivity)

theorem av_add (S : Finset ι) (f g : ι → ℝ) :
    av S (fun i => f i + g i) = av S f + av S g := map_add _ _ _

theorem av_sub (S : Finset ι) (f g : ι → ℝ) :
    av S (fun i => f i - g i) = av S f - av S g := map_sub _ _ _

theorem av_mul (S : Finset ι) (r : ℝ) (f : ι → ℝ) :
    av S (fun i => r * f i) = r * av S f := map_smul (av S) r f

theorem av_mul' (S : Finset ι) (f : ι → ℝ) (r : ℝ) :
    av S (fun i => f i * r) = av S f * r := by simp_rw [mul_comm _ r,av_mul]

theorem av_comm (S : Finset ι) (R : Finset κ) (f : ι → κ → ℝ) :
    av S (fun i => av R (f i)) = av R (fun j => av S (fun i => f i j)) := by
  simp only [av_apply,← sum_div]
  rw [sum_comm,div_right_comm]

theorem av_exchange (E : (α → ℝ) →ₗ[ℝ] ℝ) (S : Finset ι) (f : ι → α → ℝ) :
    E (fun x => av S (fun i => f i x)) = av S (fun i => E (f i)) := by
  rw [show (fun x => av S (fun i => f i x)) = (S.card:ℝ)⁻¹ • (∑ i ∈ S, f i) by
    ext x; simp [av_apply,div_eq_inv_mul]]
  rw [map_smul,map_sum,av_apply,div_eq_inv_mul,smul_eq_mul]

theorem av_product (S : Finset ι) (R : Finset κ) (f : ι × κ → ℝ) :
    av (S ×ˢ R) f = av S (fun i => av R (fun j => f (i,j))) := by
  simp only [av_apply,sum_product,card_product,Nat.cast_mul,← sum_div]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem av_sum (S : Finset ι) (R : Finset κ) (f : ι → κ → ℝ) :
    av S (fun i => ∑ j ∈ R, f i j) = ∑ j ∈ R, av S (fun i => f i j) := by
  simp only [av_apply,← sum_div]
  rw [sum_comm]

theorem av_abs_le {S : Finset ι} {f : ι → ℝ} : |av S f| ≤ av S (fun i => |f i|) := by
  rw [av_apply,av_apply,abs_div,abs_of_nonneg (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

namespace Law

def mean (p : Law) (f : ℤ → ℝ) : ℝ :=
  ∑ d ∈ p.support, p.w d * f d

theorem mean_mono (p : Law) {f g : ℤ → ℝ} (h : ∀ d ∈ p.support, f d ≤ g d) :
    p.mean f ≤ p.mean g :=
  sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d hd) (p.nonneg d)

theorem mean_congr (p : Law) {f g : ℤ → ℝ} (h : ∀ d ∈ p.support, f d = g d) :
    p.mean f = p.mean g := by unfold mean; exact sum_congr rfl fun d hd => by rw [h d hd]

theorem mean_const (p : Law) (r : ℝ) : p.mean (fun _ => r) = r := by
  rw [mean,← sum_mul,p.total,one_mul]

theorem mean_add (p : Law) (f g : ℤ → ℝ) :
    p.mean (fun d => f d + g d) = p.mean f + p.mean g := by
  simp [mean,mul_add,sum_add_distrib]

theorem mean_mul (p : Law) (r : ℝ) (f : ℤ → ℝ) :
    p.mean (fun d => r * f d) = r * p.mean f := by
  unfold mean
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

def fibre (S : Finset ι) (d : ι → ℤ) (a : ℤ) : Finset ι :=
  S.filter fun i => d i = a

@[simp] theorem mem_fibre {S : Finset ι} {d : ι → ℤ} {a : ℤ} {i : ι} :
    i ∈ fibre S d a ↔ i ∈ S ∧ d i = a := mem_filter

def ofMap {S : Finset ι} (hs : S.Nonempty) (d : ι → ℤ) : Law where
  support := S.image d
  w := fun a => ((fibre S d a).card:ℝ) / S.card
  nonneg := fun _ => by positivity
  outside := by
    intro a ha
    have ht : fibre S d a = ∅ := eq_empty_of_forall_notMem fun i hi => ha
      (mem_image.mpr ⟨i,mem_fibre.mp hi⟩)
    rw [ht,card_empty,Nat.cast_zero,zero_div]
  total := by
    have h := sum_fiberwise_of_maps_to (s := S) (t := S.image d)
      (g := d) (fun i hi => mem_image_of_mem d hi) (fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one] at h
    rw [← sum_div]
    unfold fibre
    rw [h]
    exact div_self (by have := hs.card_pos; positivity)

variable {S : Finset ι} (hs : S.Nonempty) (d : ι → ℤ)

theorem fibre_nonempty {a : ℤ} (ha : a ∈ (ofMap hs d).support) :
    (fibre S d a).Nonempty := by
  obtain ⟨i,hi,he⟩ := mem_image.mp ha
  exact ⟨i,mem_fibre.mpr ⟨hi,he⟩⟩

theorem condition (f : ι → ℝ) :
    (ofMap hs d).mean (fun a => av (fibre S d a) f) = av S f := by
  have h := sum_fiberwise_of_maps_to (s := S) (t := S.image d)
    (g := d) (fun i hi => mem_image_of_mem d hi) f
  rw [mean,av_apply,← h,sum_div]
  apply sum_congr rfl
  intro a ha
  have hh := (fibre_nonempty hs d ha).card_pos
  change (fibre S d a).card / (S.card:ℝ) * av (fibre S d a) f = (∑ i ∈ fibre S d a, f i) / (S.card:ℝ)
  rw [av_apply]
  have hh' := hs.card_pos
  field_simp

theorem push (f : ℤ → ℝ) :
    (ofMap hs d).mean f = av S (fun i => f (d i)) := by
  rw [← condition hs d]
  apply mean_congr
  intro a ha
  rw [← av_const (fibre_nonempty hs d ha) (f a)]
  apply av_congr
  intro i hi
  rw [(mem_fibre.mp hi).2]

/-- A conditional second moment. The denominator is the exact fibre cardinality. -/
def twins (f : ι → ι → ℝ) : ℝ :=
  (ofMap hs d).mean fun a => av (fibre S d a) fun i => av (fibre S d a) (f i)

theorem twins_mono {f g : ι → ι → ℝ}
    (h : ∀ i ∈ S, ∀ j ∈ S, d i = d j → f i j ≤ g i j) :
    twins hs d f ≤ twins hs d g := by
  apply mean_mono
  intro a _
  apply av_mono
  intro i hi
  apply av_mono
  intro j hj
  obtain ⟨hi,hi'⟩ := mem_fibre.mp hi
  obtain ⟨hj,hj'⟩ := mem_fibre.mp hj
  exact h i hi j hj (hi'.trans hj'.symm)

theorem twins_add (f g : ι → ι → ℝ) :
    twins hs d (fun i j => f i j + g i j) = twins hs d f + twins hs d g := by
  unfold twins
  simp_rw [av_add,mean_add]

theorem twins_mul (r : ℝ) (f : ι → ι → ℝ) :
    twins hs d (fun i j => r * f i j) = r * twins hs d f := by
  unfold twins
  simp_rw [av_mul,mean_mul]

theorem twins_left (f : ι → ℝ) :
    twins hs d (fun i _ => f i) = av S f := by
  rw [twins,← condition hs d f]
  apply mean_congr
  intro a ha
  simp_rw [av_const (fibre_nonempty hs d ha)]

theorem twins_right (f : ι → ℝ) :
    twins hs d (fun _ j => f j) = av S f := by
  rw [twins,← condition hs d f]
  apply mean_congr
  intro a ha
  rw [av_const (fibre_nonempty hs d ha)]

theorem twins_const (r : ℝ) : twins hs d (fun _ _ => r) = r := by
  rw [twins_left, av_const hs]

theorem twins_cross {f : ι → ι → ℝ} {b : ℝ}
    (hf : ∀ i ∈ S, av (fibre S d (d i)) (f i) * (ofMap hs d).w (d i) ≤ b) :
    twins hs d f ≤ (ofMap hs d).support.card * b := by
  rw [twins,mean,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro a ha
  rw [← av_mul,← av_const (fibre_nonempty hs d ha) b]
  apply av_mono
  intro i hi
  obtain ⟨hi,he⟩ := mem_fibre.mp hi
  rw [mul_comm,← he]
  exact hf i hi

theorem twins_congr {f g : ι → ι → ℝ}
    (h : ∀ i ∈ S, ∀ j ∈ S, d i = d j → f i j = g i j) :
    twins hs d f = twins hs d g :=
  le_antisymm (twins_mono hs d fun i hi j hj he => (h i hi j hj he).le)
    (twins_mono hs d fun i hi j hj he => (h i hi j hj he).ge)

theorem twins_pos (A : Kernel α) (W : ℤ → α → ℝ)
    (hw : ∀ a, 0 ≤ W a) (f : ι → α → ℝ) :
    0 ≤ twins hs d (fun i j => A.E (W (d i) * f i * f j)) := by
  apply sum_nonneg
  intro a _
  apply mul_nonneg ((ofMap hs d).nonneg a)
  let R := fibre S d a
  have he : av R (fun i => av R (fun j => A.E (W (d i) * f i * f j))) =
      av R (fun i => av R (fun j => A.E (W a * f i * f j))) := by
    apply av_congr
    intro i hi
    rw [(mem_fibre.mp hi).2]
  change 0 ≤ av R (fun i => av R (fun j => A.E (W (d i) * f i * f j)))
  rw [he]
  simp_rw [← av_exchange A.E]
  apply A.positive
  intro x
  simp only [Pi.mul_apply, Pi.zero_apply]
  simp_rw [av_mul, av_mul', av_mul]
  rw [mul_assoc]
  exact mul_nonneg (hw a x) (mul_self_nonneg _)

theorem twins_cauchy (A : Kernel α) (W h : ℤ → α → ℝ) (f : ι → α → ℝ)
    (hw : ∀ a, 0 ≤ W a) :
    (av S (fun i => A.E (W (d i) * h (d i) * f i))) ^ 2 ≤
       av S (fun i => A.E (W (d i) * h (d i) ^ 2)) *
       twins hs d (fun i j => A.E (W (d i) * f i * f j)) := by
  let U := av S (fun i => A.E (W (d i) * h (d i) ^ 2))
  let V := av S (fun i => A.E (W (d i) * h (d i) * f i))
  let Y := twins hs d (fun i j => A.E (W (d i) * f i * f j))
  have hx (t : ℝ) : 0 ≤ U * (t*t) + 2 * V * t + Y := by
    let g := fun i => t • h (d i) + f i
    have hp := twins_pos hs d A W hw g
    have hh : twins hs d (fun i j => A.E (W (d i) * g i * g j)) =
        twins hs d (fun i j => (t*t) * A.E (W (d i) * h (d i)^2) +
         t * A.E (W (d i) * h (d i) * f i) + t * A.E (W (d j) * h (d j) * f j) +
         A.E (W (d i) * f i * f j)) := by
      apply twins_congr
      intro i _ j _ he
      unfold g
      rw [← he,← smul_eq_mul (t*t),← smul_eq_mul t (A.E _),← smul_eq_mul t (A.E _),
        ← map_smul,← map_smul,← map_smul,← map_add,← map_add,← map_add]
      congr 1
      ext x
      simp only [Pi.mul_apply,Pi.smul_apply,Pi.add_apply,Pi.pow_apply,smul_eq_mul]
      ring
    rw [hh, twins_add,twins_add,twins_add,twins_mul,twins_mul,twins_mul,
      twins_left,twins_left,twins_right] at hp
    change 0 ≤ (t*t)*U + t*V + t*V + Y at hp
    linarith only [hp]
  have ht := discrim_le_zero hx
  unfold discrim at ht
  change V ^ 2 ≤ U * Y
  linarith only [ht]

end Law

namespace Kernel
variable (A : Kernel α) {ν : α → ℝ}

def sand (ν : α → ℝ) : Module.End ℝ (α → ℝ) :=
  A.T * (LinearMap.mul ℝ (α → ℝ) (ν - 1)) * A.T * (LinearMap.mul ℝ (α → ℝ) ν)

theorem sand_apply (ν f : α → ℝ) :
    A.sand ν f = A.T ((ν - 1) * A.T (ν * f)) := rfl

theorem sand_sym (ν : α → ℝ) : Sym (A.weight ν) (A.sand ν) := by
  intro f g
  rw [weight_apply,weight_apply,← mul_assoc, sand_apply,sand_apply,A.symm,
    show ν * (A.T ((ν-1) * A.T (ν*f)) * g) =
      (ν*g) * A.T ((ν-1) * A.T (ν*f)) by ring, A.symm]
  congr 1
  ring

theorem sand_form (ν f : α → ℝ) :
    A.weight ν (f * A.sand ν f) = A.E (ν * A.T (ν*f)^2) - A.E (A.T (ν*f)^2) := by
  rw [weight_apply,← mul_assoc,sand_apply,A.symm,← map_sub]
  congr 1
  ring

theorem sand_test {H ε : ℝ} (hH : 0 < H) (he : 0 < ε)
    (hν : ∀ x, 1 ≤ 2 * ν x) (hm : A.E ν ≤ 2) (j : ℕ)
    (h : ∀ f : α → ℝ, Small f 1 →
      A.weight ν (f * ((A.sand ν)^(2^j)) f) ^ 2 ≤ ((ε / (2*H)^2)^(2^j))^2) :
    A.Quadratic ν H ε := by
  intro F hF
  have hn : 0 ≤ ν := by
    intro x
    change 0 ≤ ν x
    linarith only [hν x]
  let f := fun x => F x / (2 * H * ν x)
  have hpos (x : α) : 0 < ν x := by linarith only [hν x]
  have hf (x : α) : |f x| ≤ 1/2 := by
    unfold f
    have hx := hpos x
    rw [abs_div,abs_of_pos (show 0 < 2*H*ν x by positivity),div_le_iff₀ (by positivity)]
    linarith only [hF x]
  have hsmall : Small f 1 := fun x => (hf x).trans (by norm_num)
  have hnorm : A.weight ν (f^2) ≤ 1 := by
    have hmono := A.mono (show ν * f ^ 2 ≤ (1/4:ℝ) • ν from by
      intro x
      change ν x * f x ^ 2 ≤ (1/4:ℝ) * ν x
      rw [mul_comm (ν x)]
      have hh := pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
      rw [sq_abs] at hh
      exact mul_le_mul_of_nonneg_right (by linarith only [hh]) (hn x))
    rw [map_smul,smul_eq_mul] at hmono
    rw [weight_apply]
    linarith only [hmono,hm]
  have h1 := (A.sand_sym ν).dyadic (A.weight_pos hn) f hnorm j
  have h2 := h f hsmall
  have h3 : A.weight ν (f * A.sand ν f) ≤ ε / (2*H)^2 := by
    apply le_of_pow_le_pow_left₀ (by positivity : 2^j ≠ (0:ℕ)) (by positivity)
    exact h1.trans (le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0:ℕ)) (by positivity) h2)
  rw [A.sand_form,le_div_iff₀ (by positivity)] at h3
  have hrep : F = (2*H) • (ν * f) := by
    ext x
    have hx := hpos x
    simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,f]
    field_simp
  rw [hrep,map_smul,smul_pow,mul_smul_comm,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul]
  linarith only [h3]

end Kernel

namespace Kernel
open Law
variable (A : Kernel ℤ) {ν : ℤ → ℝ}

def ends (ν : ℤ → ℝ) (a : ℤ) (x : ℤ) : ℝ := ν x * ν (x+a)

/-- Use the same sampled endpoint twice. The two exceptional events are
measured on the single path and on one fibre of the other path respectively. -/
theorem by_twins {S : Finset ι} (hs : S.Nonempty) (d : ι → ℤ)
    (k : ι → ℤ → ℝ) (self : ι → ℝ) (cross : ι → ι → ℝ)
    {H ε U L η b c : ℝ} (hH : 0 < H) (he : 0 < ε)
    (hν : ∀ x, 1 ≤ 2 * ν x) (hm : A.E ν ≤ 2) (j : ℕ)
    (htrace : ∀ f, A.weight ν (f * ((A.sand ν)^(2^j)) f) =
      av S (fun i => A.E (ends ν (d i) * (f * slide f (d i)) * k i)))
    (hU : 0 ≤ U) (hL : 0 ≤ L)
    (hends : av S (fun i => A.E (ends ν (d i))) ≤ U)
    (hself : av S self ≤ b)
    (hcross : ∀ i ∈ S, av (fibre S d (d i)) (cross i) * (ofMap hs d).w (d i) ≤ c)
    (hpair : ∀ i ∈ S, ∀ l ∈ S, d i = d l →
      A.E (ends ν (d i) * k i * k l) ≤ η + L * (self i + self l + cross i l))
    (hcost : U * (η + L * (b+b+(ofMap hs d).support.card*c)) ≤
       ((ε / (2*H)^2)^(2^j))^2) :
    A.Quadratic ν H ε := by
  apply A.sand_test hH he hν hm j
  intro f hf
  have hv (x : ℤ) : 0 ≤ ν x := by linarith only [hν x]
  have hw : ∀ a, 0 ≤ ends ν a := fun a x => mul_nonneg (hv x) (hv (x+a))
  let B := fun a => f * slide f a
  let W := ends ν
  have h1 : av S (fun i => A.E (W (d i) * B (d i) ^ 2)) ≤ U := by
    refine (av_mono (g := fun i => A.E (W (d i))) ?_).trans hends
    intro i _
    apply A.mono
    intro x
    apply mul_le_of_le_one_right (hw _ _)
    change (f x * f (x+d i)) ^ 2 ≤ 1
    rw [← sq_abs,abs_mul]
    exact pow_le_one₀ (by positivity) ((mul_le_of_le_one_left (abs_nonneg _) (hf x)).trans (hf _))
  have h2 := twins_mono hs d hpair
  rw [twins_add,twins_const,twins_mul,twins_add,twins_add,twins_left,twins_right] at h2
  have h3 := h2.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hself hself) (twins_cross hs d hcross)) hL) _)
  rw [htrace]
  have hp := twins_pos hs d A W hw k
  exact (twins_cauchy hs d A W B k hw).trans
    ((mul_le_mul h1 h3 hp hU).trans hcost)

end Kernel

end
end AdjacentPair.Walk

end FileWalkPairs

section FileWalkCycle

namespace AdjacentPair.Walk.Selberg
open Finset
open scoped Classical
noncomputable section

variable {p M : ℕ}
def Per (p : ℕ) (f : ℤ → ℝ) := ∀ x y : ℤ, x ≡ y [ZMOD (p : ℤ)] → f x = f y

def cycle (p : ℕ) (f : ℤ → ℝ) := av (range p) (fun i => f i)

theorem blocks (p t : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (p*t), f i = ∑ i ∈ range p, ∑ j ∈ range t, f (i+p*j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ (n:=t),sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by rw [Nat.add_comm]

theorem cycle_mul (M p : ℕ) (f : ℤ → ℝ) :
    cycle (M*p) f = cycle M (fun x => cycle p (fun y => f (x+M*y))) := by
  simp only [cycle,av_apply,card_range,Nat.cast_mul]
  rw [blocks, ← sum_div, div_div]
  push_cast
  ring

theorem cycle_affine (hp : 0 < p) (hm : p.Coprime M)
    {f : ℤ → ℝ} (hf : Per p f) (a : ℤ) :
    cycle p (fun y => f (a+M*y)) = cycle p f := by
  let g (i : ℕ) := ((a+(M:ℤ)*i) % p).toNat
  have hg (i : ℕ) : (g i : ℤ) = (a+(M:ℤ)*i) % p :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))
  have hi : Set.InjOn g ↑(range p) := by
    intro i hi j hj he
    have h : a+(M:ℤ)*i ≡ a+(M:ℤ)*j [ZMOD (p:ℤ)] := by
      change _ % _ = _ % _
      rw [← hg,← hg,he]
    have h' : M*i ≡ M*j [MOD p] := by
      rw [← Int.natCast_modEq_iff]
      push_cast
      exact Int.ModEq.add_left_cancel' _ h
    have he' := Nat.ModEq.cancel_left_of_coprime hm.gcd_eq_one h'
    change i % p = j % p at he'
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at he'
  have hR : (range p).image g = range p := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injOn hi).ge
    intro i hi'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi'
    apply mem_range.mpr
    rw [← Int.ofNat_lt,hg]
    exact Int.emod_lt_of_pos _ (by positivity)
  unfold cycle
  rw [av_apply,av_apply]
  congr 1
  calc
    _ = ∑ i ∈ range p, f (g i) := by
      apply sum_congr rfl
      intro i _
      apply hf
      rw [hg]
      exact (Int.mod_modEq _ _).symm
    _ = _ := by rw [← sum_image (f := fun i : ℕ => f i) hi,hR]

def g (p : ℕ) : ℝ := 1 / ((p:ℝ)-1)
def digit (p : ℕ) (x : ℤ) : ℝ := if (p:ℤ) ∣ x then -1 else g p

theorem digit_mod (p : ℕ) : Per p (digit p) := by
  intro x y h
  unfold digit
  simp only [h.dvd_iff]

theorem digit_avg (hp : p.Prime) (f : ℝ → ℝ) :
    cycle p (fun y => f (digit p y)) = (f (-1) + ((p:ℝ)-1) * f (g p)) / p := by
  rw [cycle,av_apply,card_range]
  have he : ∀ i ∈ range p, f (digit p i) =
      (if i = 0 then f (-1) - f (g p) else 0) + f (g p) := by
    intro i hi
    have hd : (p:ℤ) ∣ i ↔ i = 0 := by
      rw [Int.natCast_dvd_natCast]
      exact ⟨fun h => by_contra fun hn => (mem_range.mp hi).not_ge
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h),by rintro rfl; exact dvd_zero _⟩
    by_cases h : i = 0 <;> simp [h, digit,hd]
  rw [sum_congr rfl he, sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul,card_range,
    ite_eq_left (mem_range.mpr hp.pos)]
  ring

theorem prime_two (hp : p.Prime) : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le

theorem g_pos (hp : p.Prime) : 0 < g p := by
  have h := prime_two hp
  unfold g
  exact one_div_pos.mpr (by linarith)

theorem g_le (hp : p.Prime) : g p ≤ 1 := by
  have h := prime_two hp
  exact one_div_le_one_div_of_le (by norm_num) (by linarith : (1:ℝ) ≤ p-1)
    |>.trans_eq (by norm_num)

theorem g_two (hp : p.Prime) : g p ≤ 2 / p := by
  have h := prime_two hp
  unfold g
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem digit_bound (hp : p.Prime) (x : ℤ) : |digit p x| ≤ 1 := by
  unfold digit
  split
  · norm_num
  · rw [abs_of_pos (g_pos hp)]
    exact g_le hp

theorem digit_l1 (hp : p.Prime) (a : ℤ) :
    cycle p (fun x => |digit p (x+a)|) = 2 / p := by
  have h := cycle_affine hp.pos (Nat.coprime_one_right p)
    (f := fun y => |digit p y|) (fun i j h => congrArg abs (digit_mod _ _ _ h)) a
  simp only [Nat.cast_one,one_mul,add_comm a] at h
  rw [h, digit_avg hp (fun x => |x|), abs_of_pos (g_pos hp),abs_neg,abs_one]
  have hp' := prime_two hp
  unfold g
  have h0 : (p:ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

abbrev Flag := Bool × Bool

def part (u : Flag) (z : ℝ) : ℝ :=
  (if u.1 then z else 1) * (if u.2 then z else 1)

def partMean (p : ℕ) (u : Flag) :=
  if u.1 = u.2 then (if u.1 then g p else 1) else (0:ℝ)

@[simp] theorem part_off (z : ℝ) : part (false,false) z = 1 := by simp [part]
@[simp] theorem mean_off (p : ℕ) : partMean p (false,false) = 1 := rfl

theorem part_avg (hp : p.Prime) (u : Flag) (a : ℤ) :
    cycle p (fun x => part u (digit p (x+a))) = partMean p u := by
  have h := cycle_affine hp.pos (Nat.coprime_one_right p)
    (f := fun y => part u (digit p y)) (fun i j h => congrArg _ (digit_mod _ _ _ h)) a
  simp only [Nat.cast_one,one_mul,add_comm a] at h
  rw [h,digit_avg hp (part u)]
  have hp' := prime_two hp
  have h0 : (p:ℝ)-1 ≠ 0 := by linarith
  have h1 : (p:ℝ) ≠ 0 := by linarith
  obtain ⟨b,c⟩ := u
  cases b <;> cases c <;> simp [part,partMean,g,hp.ne_zero] <;> field_simp <;> ring

theorem part_unit (hp : p.Prime) (u : Flag) (x : ℤ) : |part u (digit p x)| ≤ 1 := by
  obtain ⟨b,c⟩ := u
  have h := digit_bound hp x
  cases b <;> cases c <;> simp only [part,Bool.false_eq_true,ite_true,ite_false,one_mul,mul_one,abs_one,le_refl,h]
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) h).trans h

theorem part_small (hp : p.Prime) {u : Flag} (hu : u ≠ (false,false)) (x : ℤ) :
    |part u (digit p x)| ≤ |digit p x| := by
  obtain ⟨b,c⟩ := u
  cases b <;> cases c <;> simp_all only [ne_eq,Prod.mk.injEq,not_true_eq_false,
    and_self,part,Bool.false_eq_true,ite_false,ite_true,one_mul,mul_one,le_refl]
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (digit_bound hp _)

theorem mean_pos (hp : p.Prime) (u : Flag) : 0 ≤ partMean p u := by
  unfold partMean
  have h := g_pos hp
  split_ifs <;> positivity

theorem mean_unit (hp : p.Prime) (u : Flag) : partMean p u ≤ 1 := by
  unfold partMean
  split_ifs <;> try norm_num
  exact g_le hp

theorem mean_small (hp : p.Prime) {u : Flag} (hu : u ≠ (false,false)) :
    partMean p u ≤ g p := by
  obtain ⟨b,c⟩ := u
  cases b <;> cases c
  · exact (hu rfl).elim
  · exact (g_pos hp).le
  · exact (g_pos hp).le
  · exact le_rfl

theorem digit_pair (hp : p.Prime) (a b : ℤ) :
    cycle p (fun x => |digit p (x+a)| * |digit p (x+b)|) ≤
      8 / (p:ℝ)^2 + (if (p:ℤ) ∣ a-b then 2 / (p:ℝ) else 0) := by
  split
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [← digit_l1 hp a]
    exact av_mono fun _ _ => mul_le_of_le_one_right (abs_nonneg _) (digit_bound hp _)
  rename_i h
  rw [add_zero]
  have hh : cycle p (fun x => |digit p (x+a)| * |digit p (x+b)|) ≤
      cycle p (fun x => g p * (|digit p (x+a)| + |digit p (x+b)|)) := by
    apply av_mono
    intro x _
    by_cases hd : (p:ℤ) ∣ (x:ℤ)+a
    · have hnd : ¬(p:ℤ) ∣ (x:ℤ)+b := by
        intro he
        have ht := dvd_sub hd he
        rw [add_sub_add_left_eq_sub] at ht
        exact h ht
      simp only [digit,hnd,ite_false,abs_of_pos (g_pos hp)]
      rw [mul_comm _ (g p)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (g_pos hp).le) (g_pos hp).le
    · simp only [digit,hd,ite_false,abs_of_pos (g_pos hp)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (g_pos hp).le) (g_pos hp).le
  apply hh.trans
  change av _ _ ≤ _
  rw [av_mul,av_add]
  change g p * (cycle p (fun x => |digit p (x+a)|) +
    cycle p (fun x => |digit p (x+b)|)) ≤ _
  rw [digit_l1 hp,digit_l1 hp]
  exact (mul_le_mul_of_nonneg_right (g_two hp) (by positivity)).trans_eq (by ring)

variable {ι : Type*} [Fintype ι]

theorem prod_pair_bound {f : ι → ℝ} (hp : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ 1)
    {i j : ι} (h : i ≠ j) : ∏ k, f k ≤ f i * f j := by
  classical
  rw [← mul_prod_erase _ f (mem_univ i),← mul_prod_erase _ f
    (mem_erase.mpr ⟨h.symm,mem_univ j⟩)]
  apply mul_le_mul_of_nonneg_left _ (hp i)
  exact mul_le_of_le_one_right (hp j)
    (prod_le_one₀ (fun k _ => hp k) (fun k _ => hb k))

def localPart (a : ι → ℤ) (u : ι → Flag) (p : ℕ) (x : ℤ) :=
  ∏ i, part (u i) (digit p (x+a i))

def localMean (u : ι → Flag) (p : ℕ) := ∏ i, partMean p (u i)

def localCost (a : ι → ℤ) (p : ℕ) : ℝ :=
  12 / (p:ℝ)^2 + ∑ i, ∑ j, if i ≠ j ∧ (p:ℤ) ∣ a i-a j then 2 / (p:ℝ) else 0

theorem cost_pos (a : ι → ℤ) (p : ℕ) : 0 ≤ localCost a p := by
  apply add_nonneg (by positivity)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity

theorem local_mod (a : ι → ℤ) (u : ι → Flag) (p : ℕ) : Per p (localPart a u p) := by
  intro x y h
  exact prod_congr rfl fun i _ => congrArg _ (digit_mod p _ _ (h.add_right _))

theorem local_gap (a : ι → ℤ) (u : ι → Flag) (hp : p.Prime) :
    |cycle p (localPart a u p) - localMean u p| ≤ localCost a p := by
  by_cases h : ∃ i j, i ≠ j ∧ u i ≠ (false,false) ∧ u j ≠ (false,false)
  · obtain ⟨i,j,hij,hi,hj⟩ := h
    have h1 : |cycle p (localPart a u p)| ≤
        8 / (p:ℝ)^2 + (if (p:ℤ) ∣ a i-a j then 2 / (p:ℝ) else 0) := by
      refine av_abs_le.trans (le_trans ?_ (digit_pair hp _ _))
      apply av_mono
      intro x _
      unfold localPart
      rw [abs_prod]
      refine (prod_pair_bound (fun k => abs_nonneg _)
        (fun k => part_unit hp (u k) ((x:ℤ)+a k)) hij).trans ?_
      exact mul_le_mul (part_small hp hi _) (part_small hp hj _) (abs_nonneg _) (abs_nonneg _)
    have h2 : |localMean u p| ≤ 4 / (p:ℝ)^2 := by
      rw [abs_of_nonneg (show 0 ≤ localMean u p from prod_nonneg fun k _ => mean_pos hp _)]
      refine (prod_pair_bound (fun k => mean_pos hp (u k))
        (fun k => mean_unit hp (u k)) hij).trans ?_
      exact (mul_le_mul ((mean_small hp hi).trans (g_two hp)) ((mean_small hp hj).trans
        (g_two hp)) (mean_pos hp _) (by positivity)).trans_eq (by ring)
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
    unfold localCost
    rw [add_right_comm,← add_div,show (8:ℝ)+4 = 12 by norm_num]
    apply add_le_add_right
    refine le_trans ?_ (single_le_sum (f := fun i => ∑ j, if i ≠ j ∧ (p:ℤ) ∣ a i-a j
      then 2/(p:ℝ) else 0) (fun i _ => sum_nonneg fun _ _ => by split <;> positivity)
      (mem_univ i))
    have he := single_le_sum (f := fun j => if i ≠ j ∧ (p:ℤ) ∣ a i-a j
      then 2/(p:ℝ) else 0) (fun j _ => by split <;> positivity) (mem_univ j)
    simpa only [hij,ne_eq,not_false_eq_true,true_and] using he
  have he : cycle p (localPart a u p) = localMean u p := by
    by_cases hu : ∃ i, u i ≠ (false,false)
    · obtain ⟨i,hi⟩ := hu
      have hj : ∀ j, j ≠ i → u j = (false,false) := fun j hji =>
        by_contra fun he => h ⟨i,j,hji.symm,hi,he⟩
      have hf : localPart a u p = fun x => part (u i) (digit p (x+a i)) := by
        ext x
        exact prod_eq_single_of_mem i (mem_univ _) (fun j _ hji => by rw [hj j hji,part_off])
      rw [hf,part_avg hp,localMean,prod_eq_single_of_mem i (mem_univ _)
        (fun j _ hji => by rw [hj j hji,mean_off])]
    push Not at hu
    simp only [cycle,localPart,localMean,hu,part_off,mean_off,prod_const_one]
    exact av_const ⟨0,mem_range.mpr hp.pos⟩ _
  rw [he,sub_self,abs_zero]
  exact cost_pos _ _

end
end AdjacentPair.Walk.Selberg

end FileWalkCycle

section FileWalkProduct

namespace AdjacentPair.Walk.Selberg
open Finset
open scoped Classical
noncomputable section

abbrev Pool := Finset ℕ
abbrev Sizes := ℕ × ℕ

def PrimePool (P : Pool) := ∀ p ∈ P, Nat.Prime p
def modulus (P : Pool) := ∏ p ∈ P, p
def divs (P : Pool) (R : ℕ) := P.powerset.filter fun S => modulus S ≤ R
def feature (P : Pool) (x : ℤ) := ∏ p ∈ P, digit p x
def seed (P : Pool) (R : ℕ) (x : ℤ) := ∑ S ∈ divs P R, feature S x
def H (P : Pool) (R : ℕ) := ∑ S ∈ divs P R, ∏ p ∈ S, g p
def paired (P : Pool) (r : Sizes) (x : ℤ) := seed P r.1 x * seed P r.2 x
def norm (P : Pool) (r : Sizes) := H P (min r.1 r.2)
def lower (p : ℕ) (r : Sizes) (u : Flag) : Sizes :=
  (if u.1 then r.1 / p else r.1, if u.2 then r.2 / p else r.2)

variable {P : Pool} {p R : ℕ}

theorem modulus_pos (hP : PrimePool P) : 0 < modulus P :=
  prod_pos fun _ hp => (hP _ hp).pos

theorem dvd_modulus (h : p ∈ P) : p ∣ modulus P := dvd_prod_of_mem _ h

theorem coprime_modulus (hP : PrimePool P) (hp : p.Prime) (hn : p ∉ P) :
    p.Coprime (modulus P) := by
  apply Nat.Coprime.prod_right
  intro q hq
  exact (Nat.coprime_primes hp (hP q hq)).mpr fun he => hn (he ▸ hq)

theorem mem_divs {S : Pool} : S ∈ divs P R ↔ S ⊆ P ∧ modulus S ≤ R := by
  simp [divs]

theorem cut_split (hp : p.Prime) (hn : p ∉ P) (f : Pool → ℝ) (R : ℕ) :
    ∑ S ∈ divs (insert p P) R, f S =
      ∑ S ∈ divs P R, f S + ∑ S ∈ divs P (R/p), f (insert p S) := by
  simp only [divs,sum_filter]
  rw [sum_powerset_insert hn]
  congr 1
  apply sum_congr rfl
  intro S hs
  have hn' := mt (show p ∈ S → p ∈ P from fun h => mem_powerset.mp hs h) hn
  simp only [modulus,prod_insert hn',Nat.le_div_iff_mul_le hp.pos,mul_comm p]

theorem seed_insert (hp : p.Prime) (hn : p ∉ P) (R : ℕ) (x : ℤ) :
    seed (insert p P) R x = seed P R x + digit p x * seed P (R/p) x := by
  unfold seed
  rw [cut_split hp hn,mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hs
  exact prod_insert (show p ∉ S from fun h => hn ((mem_divs.mp hs).1 h))

theorem H_insert (hp : p.Prime) (hn : p ∉ P) (R : ℕ) :
    H (insert p P) R = H P R + g p * H P (R/p) := by
  unfold H
  rw [cut_split hp hn,mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hs
  exact prod_insert (show p ∉ S from fun h => hn ((mem_divs.mp hs).1 h))

theorem paired_insert (hp : p.Prime) (hn : p ∉ P) (r : Sizes) (x : ℤ) :
    paired (insert p P) r x = ∑ u : Flag, part u (digit p x) * paired P (lower p r u) x := by
  simp [paired,lower,part,Fintype.sum_prod_type,seed_insert hp hn]
  ring

theorem norm_insert (hp : p.Prime) (hn : p ∉ P) (r : Sizes) :
    norm (insert p P) r = ∑ u : Flag, partMean p u * norm P (lower p r u) := by
  have he : min r.1 r.2 / p = min (r.1/p) (r.2/p) := by
    rcases le_total r.1 r.2 with h|h
    · rw [min_eq_left h,min_eq_left (Nat.div_le_div_right h)]
    · rw [min_eq_right h,min_eq_right (Nat.div_le_div_right h)]
  simp [norm,H_insert hp hn,Fintype.sum_prod_type,partMean,lower,he,add_comm]

theorem H_pos (hP : PrimePool P) (R : ℕ) : 0 ≤ H P R :=
  sum_nonneg fun _ h => prod_nonneg fun _ h' => (g_pos (hP _ ((mem_divs.mp h).1 h'))).le

theorem H_mono (hP : PrimePool P) : Monotone (H P) := by
  intro r s hrs
  apply sum_le_sum_of_subset_of_nonneg
  · intro S h
    exact mem_divs.mpr ⟨(mem_divs.mp h).1,(mem_divs.mp h).2.trans hrs⟩
  · exact fun _ h _ => prod_nonneg fun _ h' => (g_pos (hP _ ((mem_divs.mp h).1 h'))).le

theorem norm_lower (hP : PrimePool P) (r : Sizes) (u : Flag) :
    norm P (lower p r u) ≤ norm P r := by
  apply H_mono hP
  apply min_le_min <;> simp [lower] <;> split <;> first | exact le_rfl | exact Nat.div_le_self _ _

theorem seed_period (P : Pool) (R : ℕ) : Per (modulus P) (seed P R) := by
  intro x y h
  apply sum_congr rfl
  intro S hS
  apply prod_congr rfl
  intro p hp
  exact digit_mod p _ _ (h.of_dvd (Int.natCast_dvd_natCast.mpr
    (dvd_modulus ((mem_divs.mp hS).1 hp))))

variable {ι : Type*} [Fintype ι]

def batch (P : Pool) (a : ι → ℤ) (r : ι → Sizes) (x : ℤ) :=
  ∏ i, paired P (r i) (x+a i)

def ideal (P : Pool) (r : ι → Sizes) := ∏ i, norm P (r i)

def step (p : ℕ) (r : ι → Sizes) (u : ι → Flag) (i : ι) := lower p (r i) (u i)

theorem batch_insert (hp : p.Prime) (hn : p ∉ P) (a : ι → ℤ) (r : ι → Sizes) (x : ℤ) :
    batch (insert p P) a r x =
      ∑ u : ι → Flag, localPart a u p x * batch P a (step p r u) x := by
  unfold batch
  simp_rw [paired_insert hp hn]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun u _ => prod_mul_distrib

theorem ideal_insert (hp : p.Prime) (hn : p ∉ P) (r : ι → Sizes) :
    ideal (insert p P) r =
      ∑ u : ι → Flag, localMean u p * ideal P (step p r u) := by
  unfold ideal
  simp_rw [norm_insert hp hn]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun u _ => prod_mul_distrib

theorem batch_period (P : Pool) (a : ι → ℤ) (r : ι → Sizes) :
    Per (modulus P) (batch P a r) := by
  intro x y h
  refine prod_congr rfl (fun i _ => ?_)
  exact congrArg₂ (· * ·) (seed_period _ _ _ _ (h.add_right _))
    (seed_period _ _ _ _ (h.add_right _))

theorem cycle_batch (hP : PrimePool P) (hp : p.Prime) (hn : p ∉ P)
    (a : ι → ℤ) (r : ι → Sizes) :
    cycle (modulus (insert p P)) (batch (insert p P) a r) =
      ∑ u : ι → Flag, cycle p (localPart a u p) *
        cycle (modulus P) (batch P a (step p r u)) := by
  have hM : modulus (insert p P) = modulus P * p := by
    unfold modulus
    rw [prod_insert hn,mul_comm]
  rw [hM,cycle_mul]
  have hh (x : ℤ) :
      cycle p (fun y => batch (insert p P) a r (x + modulus P * y)) =
        ∑ u : ι → Flag, cycle p (localPart a u p) * batch P a (step p r u) x := by
    unfold cycle
    simp_rw [batch_insert hp hn]
    rw [av_sum]
    apply sum_congr rfl
    intro u _
    rw [← av_mul']
    have he := cycle_affine hp.pos (coprime_modulus hP hp hn) (local_mod a u p) x
    unfold cycle at he
    rw [av_mul',← he,← av_mul']
    apply av_congr
    intro y _
    rw [batch_period P a (step p r u) _ x (Int.modEq_iff_dvd.mpr (by
      rw [show x - (x + (modulus P:ℤ) * y) = -(modulus P * (y:ℤ)) by ring]
      exact dvd_neg.mpr (dvd_mul_right _ _)))]
  simp_rw [hh]
  unfold cycle
  rw [av_sum]
  exact sum_congr rfl fun _ _ => av_mul _ _ _

def premium (P : Pool) (a : ι → ℤ) :=
  ∏ p ∈ P, (1 + (Fintype.card (ι → Flag) : ℝ) * localCost a p)

theorem premium_one (P : Pool) (a : ι → ℤ) : 1 ≤ premium P a :=
  one_le_prod₀ fun _ _ => le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (cost_pos _ _))

theorem ideal_pos (hP : PrimePool P) (r : ι → Sizes) : 0 ≤ ideal P r :=
  prod_nonneg fun _ _ => H_pos hP _

theorem ideal_step (hP : PrimePool P) (hp : p.Prime) (hn : p ∉ P)
    (r : ι → Sizes) (u : ι → Flag) :
    ideal P (step p r u) ≤ ideal (insert p P) r := by
  refine prod_le_prod₀ (fun _ _ => H_pos hP _) (fun i _ =>
    (norm_lower hP (r i) (u i)).trans ?_)
  unfold norm
  rw [H_insert hp hn]
  exact le_add_of_nonneg_right (mul_nonneg (g_pos hp).le (H_pos hP _))

theorem complete (hP : PrimePool P) (a : ι → ℤ) (r : ι → Sizes) :
    |cycle (modulus P) (batch P a r) - ideal P r| ≤
      (premium P a - 1) * ideal P r := by
  induction P using Finset.induction_on generalizing r with
  | empty =>
    have he (d : Sizes) (x : ℤ) : paired ∅ d x = norm ∅ d := by
      unfold paired norm H seed divs
      rw [sum_filter,sum_filter,sum_filter]
      simp [feature,modulus,le_min_iff]
      split_ifs <;> simp_all
      rfl
    simp only [cycle,modulus,prod_empty,batch,he,ideal,premium]
    rw [av_const ⟨0,mem_range.mpr (by decide)⟩]
    simp
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have hP' : PrimePool P := fun q hq => hP _ (mem_insert_of_mem hq)
    let v := ideal (insert p P) r
    let D := premium P a
    let t := localCost a p
    have hd : 1 ≤ D := premium_one _ _
    have ht : 0 ≤ t := cost_pos _ _
    have hloc (u : ι → Flag) :
        |cycle p (localPart a u p) * cycle (modulus P) (batch P a (step p r u)) -
          localMean u p * ideal P (step p r u)| ≤
          t * (D*v) + (D-1) * (localMean u p * ideal P (step p r u)) := by
      let w := cycle (modulus P) (batch P a (step p r u))
      let z := ideal P (step p r u)
      have hz : 0 ≤ z := ideal_pos hP' _
      have hz' : z ≤ v := ideal_step hP' hp hn _ _
      have he : |w-z| ≤ (D-1)*z := ih hP' _
      have hw : |w| ≤ D*v := by
        have h := abs_le.mp he
        have hu := mul_le_mul_of_nonneg_left hz' (by linarith : 0 ≤ D)
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      have hm : 0 ≤ localMean u p := prod_nonneg fun _ _ => mean_pos hp _
      calc
        _ = |(cycle p (localPart a u p) - localMean u p) * w +
            localMean u p * (w-z)| := by
          change |cycle p (localPart a u p) * w - localMean u p * z| = _
          congr 1
          ring
        _ ≤ _ := by
          apply le_trans (abs_add_le _ _)
          rw [abs_mul,abs_mul (localMean _ _),abs_of_nonneg hm,mul_left_comm (D-1)]
          exact add_le_add (mul_le_mul (local_gap a u hp) hw (abs_nonneg _) ht)
            (mul_le_mul_of_nonneg_left he hm)
    rw [cycle_batch hP' hp hn,ideal_insert hp hn,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun u _ => hloc u)).trans_eq ?_)
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum,← ideal_insert hp hn]
    unfold premium
    rw [prod_insert hn]
    change _ + (D-1)*v = ((1+_ * t)*D-1)*v
    ring

theorem sub_pool (hP : PrimePool P) {S : Pool} (h : S ⊆ P) : PrimePool S :=
  fun _ hx => hP _ (h hx)

theorem modulus_sub {S T : Pool} (hS : PrimePool S) (hT : PrimePool T)
    (he : modulus S ∣ modulus T) : S ⊆ T := by
  intro p hp
  by_contra h
  exact ((hS _ hp).coprime_iff_not_dvd.mp (coprime_modulus hT (hS _ hp) h))
    ((dvd_modulus hp).trans he)

theorem divs_card (hP : PrimePool P) (R : ℕ) : (divs P R).card ≤ R := by
  have h : (divs P R).card ≤ (Icc 1 R).card := by
    apply card_le_card_of_injOn modulus
    · intro S hs
      exact mem_Icc.mpr ⟨modulus_pos (sub_pool hP (mem_divs.mp hs).1),(mem_divs.mp hs).2⟩
    intro S hs T ht he
    have hS := sub_pool hP (mem_divs.mp hs).1
    have hT := sub_pool hP (mem_divs.mp ht).1
    exact Subset.antisymm (modulus_sub hS hT (dvd_of_eq he)) (modulus_sub hT hS (dvd_of_eq he.symm))
  simpa using h

theorem H_one (hP : PrimePool P) (hr : 0 < R) : 1 ≤ H P R := by
  have he : (∅:Pool) ∈ divs P R := mem_divs.mpr ⟨empty_subset _,by simpa [modulus]⟩
  simpa [H] using single_le_sum (f := fun S => ∏ p ∈ S, g p)
    (fun _ h => prod_nonneg fun _ h' => (g_pos (hP _ ((mem_divs.mp h).1 h'))).le) he

theorem feature_unit (hP : PrimePool P) (x : ℤ) : |feature P x| ≤ 1 := by
  rw [feature,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ h => digit_bound (hP _ h) _)

theorem seed_size (hP : PrimePool P) (R : ℕ) (x : ℤ) : |seed P R x| ≤ R := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun S h => feature_unit (sub_pool hP (mem_divs.mp h).1) x)).trans ?_
  simpa using (divs_card hP R)

theorem seed_rough (R : ℕ) {x : ℤ} (hx : ∀ p ∈ P, ¬(p:ℤ) ∣ x) :
    seed P R x = H P R := by
  apply sum_congr rfl
  intro S h
  exact prod_congr rfl fun p hp => ite_eq_right (hx p ((mem_divs.mp h).1 hp))

theorem seed_even (P : Pool) (R : ℕ) (x : ℤ) : seed P R (-x) = seed P R x := by
  simp [seed,feature,digit]

end
end AdjacentPair.Walk.Selberg

end FileWalkProduct

section FileWalkMass

/-! The two prime sum estimates and the Euler product limit below use
the verified Mertens estimates in ChenProgressionsNThirtieth.MertensCore. -/

namespace AdjacentPair.Walk.Selberg
open Finset Real Filter ChenMertens
open scoped Classical
noncomputable section

def primes (z : ℝ) : Pool := (range ⌈z⌉₊).filter Nat.Prime
def pool (z : ℝ) (W : ℕ) := primes z \ W.primeFactors
def euler (P : Pool) := ∏ p ∈ P, (1 + g p)
def logs (P : Pool) := ∑ p ∈ P, log p / (p:ℝ)

variable {P : Pool} {p W : ℕ} {z : ℝ}

theorem mem_primes : p ∈ primes z ↔ (p:ℝ) < z ∧ Nat.Prime p := by
  simp [primes,Nat.lt_ceil]

theorem prime_primes (z : ℝ) : PrimePool (primes z) :=
  fun _ h => (mem_primes.mp h).2

theorem prime_pool (z : ℝ) (W : ℕ) : PrimePool (pool z W) :=
  sub_pool (prime_primes _) sdiff_subset

theorem pool_coprime (z : ℝ) (hw : 0 < W) : ∀ p ∈ pool z W, Nat.Coprime p W := by
  intro p hp
  apply (prime_pool _ _ p hp).coprime_iff_not_dvd.mpr
  exact fun h => (mem_sdiff.mp hp).2 (Nat.mem_primeFactors.mpr
    ⟨prime_pool _ _ _ hp,h,hw.ne'⟩)

theorem euler_pos (hP : PrimePool P) : 0 < euler P :=
  prod_pos fun _ hp => add_pos zero_lt_one (g_pos (hP _ hp))

theorem euler_cancel (hP : PrimePool P) :
    euler P * (∏ p ∈ P, (1 - 1 / (p:ℝ))) = 1 := by
  rw [euler,← prod_mul_distrib]
  apply prod_eq_one
  intro p hp
  have h := prime_two (hP p hp)
  have h1 : (p:ℝ) ≠ 0 := by linarith
  have h2 : (p:ℝ)-1 ≠ 0 := by linarith
  unfold g
  field_simp
  ring

theorem euler_wheel (hw : 0 < W) :
    euler W.primeFactors * ((W.totient:ℝ) / W) = 1 := by
  have hv : (W.totient:ℝ) = W * ∏ p ∈ W.primeFactors, (1 - 1 / (p:ℝ)) := by
    have h := congrArg (fun t : ℚ => (t:ℝ)) (Nat.totient_eq_mul_prod_factors W)
    simpa [one_div] using h
  rw [hv,mul_div_cancel_left₀ _ (by positivity : (W:ℝ) ≠ 0)]
  exact euler_cancel (fun _ h => (Nat.mem_primeFactors.mp h).1)

theorem euler_pool (z : ℝ) (hw : 0 < W) :
    euler (primes z) * ((W.totient:ℝ)/W) ≤ euler (pool z W) := by
  have h : euler (primes z) ≤ euler (pool z W) * euler W.primeFactors := by
    unfold euler pool
    rw [← prod_union sdiff_disjoint]
    apply prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      by_cases h : p ∈ W.primeFactors
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩)
    · exact fun _ h => add_nonneg zero_le_one (g_pos (prime_primes _ _ h)).le
    intro p hp _
    have hp' : p.Prime := by
      rcases mem_union.mp hp with h|h
      · exact prime_pool _ _ _ h
      · exact (Nat.mem_primeFactors.mp h).1
    exact le_add_of_nonneg_right (g_pos hp').le
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq
    (by rw [mul_assoc,euler_wheel hw,mul_one])

theorem euler_sum (P : Pool) :
    euler P = ∑ S ∈ P.powerset, ∏ p ∈ S, g p := prod_one_add _

theorem euler_log (hP : PrimePool P) :
    ∑ S ∈ P.powerset, (∏ p ∈ S, g p) * log (modulus S) = euler P * logs P := by
  induction P using Finset.induction_on with
  | empty => simp [euler,logs,modulus]
  | @insert p P hn ih =>
    have hp := hP _ (mem_insert_self _ _)
    have hP' : PrimePool P := fun _ h => hP _ (mem_insert_of_mem h)
    have he : g p = (1 + g p) / (p:ℝ) := by
      have h := prime_two hp
      have h1 : (p:ℝ) ≠ 0 := by linarith
      have h2 : (p:ℝ)-1 ≠ 0 := by linarith
      unfold g
      field_simp
      ring
    have he' (S : Pool) (hs : S ∈ P.powerset) :
        (∏ q ∈ insert p S, g q) * log (modulus (insert p S)) =
        g p * ((∏ q ∈ S, g q) * log (modulus S)) +
        (g p * log p) * ∏ q ∈ S, g q := by
      have hn' : p ∉ S := fun h => hn ((mem_powerset.mp hs) h)
      have h1 := hp.pos
      have h2 := modulus_pos (sub_pool hP' (mem_powerset.mp hs))
      rw [prod_insert hn',show modulus (insert p S) = p * modulus S from prod_insert hn',
        Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
      ring
    rw [sum_powerset_insert hn,sum_congr rfl he',sum_add_distrib,
      ← mul_sum,← mul_sum,ih hP',← euler_sum]
    rw [show euler (insert p P) = (1+g p)*euler P from prod_insert hn,
      show logs (insert p P) = log p / (p:ℝ) + logs P from sum_insert hn]
    linear_combination log p * euler P * he

theorem H_large (hP : PrimePool P) {T : ℝ} (ht : 1 < T)
    (hm : logs P ≤ log T / 2) : euler P / 2 ≤ H P ⌊T⌋₊ := by
  have hL := log_pos ht
  have hs : euler P * log T ≤ H P ⌊T⌋₊ * log T + euler P * logs P := by
    rw [← euler_log hP,H,euler_sum,divs,sum_filter,sum_mul,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro S hs
    have hS := sub_pool hP (mem_powerset.mp hs)
    have h0 : 0 ≤ ∏ p ∈ S, g p := prod_nonneg fun _ h => (g_pos (hS _ h)).le
    split
    · exact le_add_of_nonneg_right (mul_nonneg h0 (log_natCast_nonneg _))
    · rename_i hh
      have hh' : T < modulus S := lt_of_not_ge
        fun h => hh ((Nat.le_floor_iff (by linarith)).mpr h)
      rw [zero_mul,zero_add]
      exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) hh'.le) h0
  apply le_of_mul_le_mul_right _ hL
  nlinarith only [hs,mul_le_mul_of_nonneg_left hm (euler_pos hP).le]

def C₀ := Real.exp (-Real.eulerMascheroniConstant) + 1
theorem C₀_pos : 0 < C₀ := by unfold C₀; positivity

theorem main_lower :
    ∀ᶠ z : ℝ in atTop, log z ≤ C₀ * euler (primes z) := by
  filter_upwards [mertens_third_asymptotic.eventually (gt_mem_nhds
    (show Real.exp (-Real.eulerMascheroniConstant) < C₀ by unfold C₀;linarith))] with z hz
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz.le (euler_pos (prime_primes z)).le)
  change log z ≤ log z * (∏ p ∈ primes z, (1-1/(p:ℝ))) * euler (primes z)
  rw [mul_assoc,mul_comm _ (euler _),euler_cancel (prime_primes z),mul_one]

theorem logs_pool :
    ∃ C : ℝ, ∀ W : ℕ, ∀ z : ℝ, 1 ≤ z → logs (pool z W) ≤ log z + C := by
  obtain ⟨C,hC⟩ : ∃ C : ℝ, ∀ z : ℝ, 1 ≤ z → |primeLogDivSum z - log z| ≤ C :=
    ⟨_,fun _ h => mertens_first h⟩
  refine ⟨C,fun W z hz => ?_⟩
  apply le_trans _ (sub_le_iff_le_add'.mp (abs_le.mp (hC z hz)).2)
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨h1,h2⟩ := mem_primes.mp (mem_sdiff.mp hp).1
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_floor_iff (zero_le_one.trans hz)).mpr h1.le)), h2⟩
  · exact fun _ _ _ => div_nonneg (log_natCast_nonneg _) (by positivity)

def sift (X W : ℕ) (r : ℝ) := pool ((X:ℝ)^(r/4)) W
def cut (X : ℕ) (r : ℝ) := ⌊(X:ℝ)^r⌋₊
def scale (r : ℝ) := 8*C₀/r

theorem scale_pos {r : ℝ} (hr : 0 < r) : 0 < scale r :=
  div_pos (mul_pos (by norm_num) C₀_pos) hr

theorem mass_bound {r : ℝ} (hr : 0 < r) :
    ∀ᶠ X : ℕ in atTop, 0 < cut X r ∧ ∀ W : ℕ, 0 < W →
      (W.totient:ℝ)/W * log X ≤ scale r * H (sift X W r) (cut X r) := by
  obtain ⟨C,hC⟩ := logs_pool
  have hs : Tendsto (fun X : ℕ => (X:ℝ)^(r/4)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun X : ℕ => log X) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, hs.eventually main_lower,
    hs.eventually_ge_atTop 1,hl.eventually_ge_atTop (4*C/r)] with X hx hz hz' hl'
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have ht := Real.one_lt_rpow hx' hr
  refine ⟨(Nat.one_le_floor_iff _).mpr ht.le, fun W hw => ?_⟩
  let z := (X:ℝ)^(r/4)
  have hp : 0 < (X:ℝ) := zero_lt_one.trans hx'
  have hh : logs (sift X W r) ≤ log ((X:ℝ)^r) / 2 := by
    apply (hC W z hz').trans
    unfold z
    rw [Real.log_rpow hp,Real.log_rpow hp]
    linarith only [(div_le_iff₀ hr).mp hl']
  have hm := H_large (prime_pool z W) ht hh
  have he := euler_pool z hw
  have hu : log z * ((W.totient:ℝ)/W) ≤ C₀ * (2 * H (sift X W r) (cut X r)) := by
    rw [← div_le_iff₀' C₀_pos]
    rw [mul_div_right_comm]
    exact (mul_le_mul_of_nonneg_right ((div_le_iff₀' C₀_pos).mpr hz)
      (by positivity)).trans (he.trans ((div_le_iff₀' (by norm_num : (0:ℝ)<2)).mp hm))
  unfold z at hu
  rw [Real.log_rpow hp] at hu
  unfold scale
  rw [div_mul_eq_mul_div (8*C₀),le_div_iff₀ hr]
  linarith only [hu]

end
end AdjacentPair.Walk.Selberg

end FileWalkMass

section FileWalkSingular

namespace AdjacentPair.Walk.Selberg
open Finset Real Filter ChenMertens
open scoped Classical Topology
noncomputable section

variable {ε : ℝ}

def threshold (X : ℕ) := log X / (log (log X))^2

theorem log_top : Tendsto (fun X : ℕ => log X) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem loglog_top : Tendsto (fun X : ℕ => log (log X)) atTop atTop :=
  tendsto_log_atTop.comp log_top

theorem logarithms {a : ℝ} (ha : 0 < a) :
    ∀ᶠ X : ℕ in atTop, log (log (log X)) ≤ a * log (log X) := by
  filter_upwards [loglog_top.eventually_ge_atTop 1,
    loglog_top.eventually (isLittleO_log_id_atTop.bound ha)] with X hx h
  simpa [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hx),
    abs_of_nonneg (zero_le_one.trans hx)] using h

theorem threshold_good :
    ∀ᶠ X : ℕ in atTop, 1 ≤ threshold X ∧ threshold X ≤ log X ∧
      log (threshold X) = log (log X) - 2 * log (log (log X)) ∧
      log (log X) / 2 ≤ log (threshold X) := by
  filter_upwards [log_top.eventually_gt_atTop 0,loglog_top.eventually_ge_atTop 1,
    logarithms (by norm_num : (0:ℝ)<1/4)] with X h1 h2 h3
  have hl : 0 < log (log X) := zero_lt_one.trans_le h2
  have hp : 0 < threshold X := by unfold threshold; positivity
  have he : log (threshold X) = log (log X) - 2 * log (log (log X)) := by
    unfold threshold
    rw [log_div (by positivity) (by positivity),log_pow]
    norm_num
  have hh : log (log X) / 2 ≤ log (threshold X) := by linarith
  have hr : threshold X ≤ log X := div_le_self h1.le (one_le_pow₀ h2)
  exact ⟨(log_le_log_iff zero_lt_one hp).mp (by rw [log_one];linarith),hr,he,hh⟩

theorem threshold_top : Tendsto threshold atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [threshold_good,loglog_top.eventually_ge_atTop (2 * log (max 1 b))]
    with X h h'
  apply le_trans (le_max_right 1 b)
  apply (log_le_log_iff (by positivity) (by linarith [h.1])).mp
  exact le_trans (by linarith only [h']) h.2.2.2

def firstSet (x : ℝ) := (range (⌊x⌋₊+1)).filter Nat.Prime

theorem firstSet_mem {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ firstSet x ↔ (p:ℝ) ≤ x ∧ p.Prime := by
  simp [firstSet,Nat.le_floor_iff hx]

theorem near_sum (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ P : Pool, PrimePool P →
      (∀ p ∈ P, threshold X < p ∧ (p:ℝ) ≤ log X) →
      (∑ p ∈ P, 1 / (p:ℝ)) ≤ ε := by
  obtain ⟨C,hC⟩ : ∃ C : ℝ, ∀ z : ℝ, 1 ≤ z → |primeLogDivSum z - log z| ≤ C :=
    ⟨_,fun _ h => mertens_first h⟩
  filter_upwards [threshold_good,loglog_top.eventually_gt_atTop 0,
    logarithms (by positivity : 0 < ε/8),
    loglog_top.eventually_ge_atTop (8*C/ε)] with X h h0 h1 h2 P hP hp
  obtain ⟨hy,hl,heq,hg⟩ := h
  have hy' := zero_le_one.trans hy
  have hl' := hy'.trans hl
  have hs : P ⊆ firstSet (log X) \ firstSet (threshold X) := by
    intro p hm
    rw [Finset.mem_sdiff, firstSet_mem hl',firstSet_mem hy']
    exact ⟨⟨(hp p hm).2,hP _ hm⟩,fun hh => (hp p hm).1.not_ge hh.1⟩
  have ht : firstSet (threshold X) ⊆ firstSet (log X) := by
    intro p hm
    obtain ⟨ha,hb⟩ := (firstSet_mem hy').mp hm
    exact (firstSet_mem hl').mpr ⟨ha.trans hl,hb⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < log (log X) / 2)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, log p / p := by
      apply sum_le_sum
      intro p hm
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right
        (hg.trans (log_le_log (by linarith) (hp p hm).1.le)) (by positivity)
    _ ≤ ∑ p ∈ firstSet (log X) \ firstSet (threshold X), log p / p :=
      sum_le_sum_of_subset_of_nonneg hs fun p _ _ => div_nonneg (log_natCast_nonneg _) (by positivity)
    _ = primeLogDivSum (log X) - primeLogDivSum (threshold X) := sum_sdiff_eq_sub ht
    _ ≤ _ := by
      linarith only [(abs_le.mp (hC _ hy)).1,(abs_le.mp (hC _ (hy.trans hl))).2,
        heq,h1,(div_le_iff₀ he).mp h2]

theorem far_sum (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℤ, d ≠ 0 → |d| ≤ 8*X → ∀ P : Pool, PrimePool P →
      (∀ p ∈ P, log X < p ∧ (p:ℤ) ∣ d) →
      (∑ p ∈ P, 1 / (p:ℝ)) ≤ ε := by
  filter_upwards [log_top.eventually_gt_atTop 0,loglog_top.eventually_ge_atTop (2/ε),
    eventually_ge_atTop 8] with X hh h0 hx d hd hd' P hP hp
  have hh' := (by positivity : 0 < 2/ε).trans_le h0
  have ha : P ⊆ d.natAbs.primeFactors := by
    intro p hm
    exact Nat.mem_primeFactors.mpr ⟨hP _ hm,Int.natCast_dvd.mp (hp p hm).2,by simpa⟩
  have hm : modulus P ≤ d.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hd) ((prod_dvd_prod_of_subset _ _ _ ha).trans
      (Nat.prod_primeFactors_dvd d.natAbs))
  have hm' : modulus P ≤ X^2 := hm.trans (by
    have hh1 : d.natAbs ≤ 8*X := by rw [← Int.ofNat_le,Int.natCast_natAbs];exact_mod_cast hd'
    rw [sq]
    exact hh1.trans (Nat.mul_le_mul_right _ hx))
  have ht := modulus_pos hP
  apply le_of_mul_le_mul_left _ (mul_pos hh hh')
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, log p := by
      apply sum_le_sum
      intro p hm
      rw [mul_one_div,div_le_iff₀ (hh.trans (hp p hm).1)]
      rw [mul_comm (log (p:ℝ))]
      exact mul_le_mul (hp p hm).1.le (log_le_log hh (hp p hm).1.le) hh'.le (by positivity)
    _ = log (modulus P) := by
      rw [modulus,Nat.cast_prod,log_prod]
      exact fun p hm => Nat.cast_ne_zero.mpr (hP p hm).ne_zero
    _ ≤ log ((X:ℝ)^2) := log_le_log (by positivity) (by exact_mod_cast hm')
    _ ≤ _ := by
      rw [log_pow]
      push_cast
      linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp h0) hh.le]

theorem divisor_sum (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℤ, d ≠ 0 → |d| ≤ 8*X → ∀ P : Pool, PrimePool P →
      (∀ p ∈ P, threshold X < p) →
      (∑ p ∈ P, if (p:ℤ) ∣ d then 2 / (p:ℝ) else 0) ≤ ε := by
  filter_upwards [near_sum (by positivity : 0 < ε/4), far_sum (by positivity : 0 < ε/4)]
    with X hn hf d hd hd' P hP hp
  let T : Pool := P.filter (fun p : ℕ => (p:ℤ) ∣ d)
  let S : Pool := T.filter (fun p : ℕ => (p:ℝ) ≤ log X)
  have hT : T ⊆ P := filter_subset _ _
  have hS : S ⊆ T := filter_subset _ _
  have h1 := hn S (sub_pool hP (hS.trans hT)) (fun p h =>
    ⟨hp p (hT (hS h)),(mem_filter.mp h).2⟩)
  have h2 := hf d hd hd' (T \ S) (sub_pool hP (sdiff_subset.trans hT)) (by
    intro p h
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    exact ⟨lt_of_not_ge fun hb => h2 (mem_filter.mpr ⟨h1,hb⟩),(mem_filter.mp h1).2⟩)
  rw [← sum_filter]
  change (∑ p ∈ T, 2 / (p:ℝ)) ≤ ε
  simp_rw [show ∀ p : ℕ, (2:ℝ) / p = 2 * (1 / (p:ℝ)) from fun p => by ring]
  rw [← mul_sum,← sum_sdiff hS]
  linarith only [h1,h2]

theorem square_sum (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ P : Pool, (∀ p ∈ P, threshold X < p) →
      (∑ p ∈ P, 12 / (p:ℝ)^2) ≤ ε := by
  let f (p : ℕ) := 12 / (p:ℝ)^2
  have hs : Summable f := by
    simpa [f,div_eq_mul_inv] using (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left
      (12:ℝ)
  let A := ∑' p, f p
  have hh : ∀ᶠ Q : Pool in atTop, A - ε < ∑ p ∈ Q, f p :=
    hs.hasSum.eventually (lt_mem_nhds (by linarith : A-ε < A))
  obtain ⟨Q,hQ⟩ := hh.exists
  filter_upwards [threshold_top.eventually_ge_atTop ((Q.sup id : ℕ):ℝ)] with X hx P hp
  have hd : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hm hn
    have h : p ≤ Q.sup id := le_sup (f := id) hn
    exact (hp p hm).not_ge ((Nat.cast_le.mpr h).trans hx)
  have hu : ∑ p ∈ P ∪ Q, f p ≤ A :=
    hs.sum_le_tsum _ (fun p _ => by unfold f;positivity)
  rw [sum_union hd] at hu
  change (∑ p ∈ P, f p) ≤ ε
  linarith only [hu,hQ]

theorem local_total {X : ℕ} {P : Pool} {ι : Type*} [Fintype ι] (he : 0 ≤ ε)
    (c : ι → ℤ) (hc : Function.Injective c) (hs : ∀ i, |c i| ≤ 4*X)
    (hd : ∀ d : ℤ, d ≠ 0 → |d| ≤ 8*X →
      (∑ p ∈ P, if (p:ℤ) ∣ d then 2 / (p:ℝ) else 0) ≤ ε)
    (hq : (∑ p ∈ P, 12 / (p:ℝ)^2) ≤ ε) :
    ∑ p ∈ P, localCost c p ≤ ε + (Fintype.card ι:ℝ) * ((Fintype.card ι:ℝ) * ε) := by
  unfold localCost
  rw [sum_add_distrib,sum_comm (s := P)]
  apply add_le_add hq
  have hv (i j : ι) :
      (∑ p ∈ P, if i ≠ j ∧ (p:ℤ) ∣ c i - c j then 2 / (p:ℝ) else 0) ≤ ε := by
    by_cases h : i = j
    · simp [h,he]
    simp only [h,ne_eq,not_false_eq_true,true_and]
    apply hd _ (sub_ne_zero.mpr (hc.ne h))
    exact (abs_sub _ _).trans ((add_le_add (hs i) (hs j)).trans_eq (by ring))
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, ε := by
      apply sum_le_sum
      intro i _
      rw [sum_comm]
      exact sum_le_sum (fun j _ => hv i j)
    _ = _ := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ]

theorem premium_small (m : ℕ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ r : ℝ, ∀ T : Finset ℤ, T.card ≤ m →
      (∀ t ∈ T, |t| ≤ 4*X) →
      premium (sift X (Ord.wheel X) r) (fun t : ↥T => (t:ℤ)) - 1 ≤ ε := by
  let C := (4:ℝ)^m * (1 + (m:ℝ)*m)
  have hc : 0 < C := by unfold C;positivity
  let δ := log (1+ε) / C
  have hd : 0 < δ := div_pos (log_pos (by linarith)) hc
  filter_upwards [square_sum hd,divisor_sum hd] with X hs hf r T ht hT
  let P := sift X (Ord.wheel X) r
  have hp : PrimePool P := prime_pool _ _
  have hh : ∀ p ∈ P, threshold X < p := by
    intro p hm
    apply lt_of_not_ge
    rw [threshold,← Ord.wheel_mem X (hp p hm)]
    exact (hp p hm).coprime_iff_not_dvd.mp (pool_coprime _ (Ord.wheel_pos X) p hm)
  let c := fun t : ↥T => (t:ℤ)
  have hv := local_total hd.le c (fun _ _ he => Subtype.ext he)
    (fun i => hT i i.2) (fun d hn hb => hf d hn hb P hp hh) (hs P hh)
  unfold premium
  refine sub_le_iff_le_add.mpr ((Real.prod_one_add_le_exp_sum _ (fun p =>
    mul_nonneg (Nat.cast_nonneg _) (cost_pos _ _))).trans ?_)
  rw [← mul_sum,add_comm ε,← Real.exp_log (by linarith : 0 < 1+ε)]
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  simp only [Fintype.card_fun,Fintype.card_coe,Flag,Fintype.card_prod,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  have heq : log (1+ε) = (4:ℝ)^m * (δ + (m:ℝ) * ((m:ℝ)*δ)) := by
    rw [show (4:ℝ)^m * (δ + (m:ℝ) * ((m:ℝ)*δ)) = C*δ by unfold C;ring]
    exact (mul_div_cancel₀ _ hc.ne').symm
  rw [heq,show (2:ℝ)*2=4 by norm_num]
  have ht' : (T.card:ℝ) ≤ m := Nat.cast_le.mpr ht
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) ht)
    (add_le_add le_rfl (mul_le_mul ht' (mul_le_mul_of_nonneg_right ht' hd.le)
      (mul_nonneg (Nat.cast_nonneg _) hd.le) (Nat.cast_nonneg _)))
      (add_nonneg hd.le (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hd.le)))
      (pow_nonneg (by norm_num) _)

end
end AdjacentPair.Walk.Selberg

end FileWalkSingular
