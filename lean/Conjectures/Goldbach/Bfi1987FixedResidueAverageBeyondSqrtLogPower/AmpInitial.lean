import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.AmpSetup
-- SPDX-License-Identifier: Apache-2.0

/- Adapted for version 4.36.0 from Brice Pouly, Apache-2.0.
https://github.com/Vulkin-prog/kloosterman-complements-lean
revision 03d13468acce76381a1b53d26b7c9a3f2d86f605
https://doi.org/10.5281/zenodo.25686544
The original sections are grouped here with explicit local dependencies.
Includes code from https://github.com/Vulkin-prog/bilinear-sampling-lean
revision 777aaf2d00b02f57bdf23c3f2cc244663a3a67af, Apache-2.0.
-/

/- KloostermanComplements.KeyPairs -/
section
/-! # Cauchy over a key and expansion into ordered pairs -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {ι κ : Type*} [DecidableEq κ] {s : Finset ι} {t : Finset κ} {M : ℝ}

def matching (s : Finset ι) (key : ι → κ) :=
  (s ×ˢ s).filter fun z => key z.1 = key z.2

theorem mem_matching {z : ι × ι} {key : ι → κ} :
    z ∈ matching s key ↔ z.1 ∈ s ∧ z.2 ∈ s ∧ key z.1 = key z.2 := by
  rw [matching,mem_filter,mem_product,and_assoc]

def doubled (F : ι → ℂ) (z : ι × ι) := F z.1 * conj (F z.2)

theorem grouped (key : ι → κ) (hh : ∀ i ∈ s, key i ∈ t) (u : κ → ℂ) (F : ι → ℂ) :
    ∑ i ∈ s, u (key i) * F i =
      ∑ a ∈ t, u a * ∑ i ∈ s with key i = a, F i := by
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem doubled_sum (key : ι → κ) (hh : ∀ i ∈ s, key i ∈ t) (F : ι → ℂ) :
    ∑ z ∈ matching s key, doubled F z =
      ((∑ a ∈ t, ‖∑ i ∈ s with key i = a, F i‖^2:ℝ):ℂ) := by
  have ha (z : ι × ι) (hz : z ∈ matching s key) : key z.1 ∈ t :=
    hh _ (mem_matching.mp hz).1
  rw [← sum_fiberwise_of_maps_to ha,Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => ?_
  have he : ((matching s key).filter fun z => key z.1 = a) =
      (s.filter fun i => key i = a) ×ˢ (s.filter fun i => key i = a) := by
    ext z
    simp only [mem_filter,mem_matching,mem_product]
    exact ⟨fun ⟨⟨hx,hy,hxy⟩,he⟩ => ⟨⟨hx,he⟩,hy,hxy.symm.trans he⟩,
      fun ⟨⟨hx,ha⟩,hy,hb⟩ => ⟨⟨hx,hy,ha.trans hb.symm⟩,ha⟩⟩
  rw [he,sum_product,Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by rw [mul_sum];rfl

theorem square_by (key : ι → κ) (hh : ∀ i ∈ s, key i ∈ t) (ht : (t.card:ℝ) ≤ M)
    (u : κ → ℂ) (hu : ∀ a, ‖u a‖ ≤ 1) (F : ι → ℂ) :
    ‖∑ i ∈ s, u (key i) * F i‖^2 ≤ M * ‖∑ z ∈ matching s key, doubled F z‖ := by
  rw [grouped key hh,doubled_sum key hh,Complex.norm_real,Real.norm_eq_abs]
  exact (square_mean_le _ _ _ hu).trans
    (mul_le_mul ht (le_abs_self _) (by positivity) ((Nat.cast_nonneg _).trans ht))

theorem trim [DecidableEq ι] {u : Finset ι} (h : u ⊆ s) (F : ι → ℂ) (hf : ∀ i ∈ s, ‖F i‖ ≤ 1)
    (hh : ((s \ u).card:ℝ) ≤ M) :
    ‖∑ i ∈ s, F i‖ ≤ M + ‖∑ i ∈ u, F i‖ := by
  rw [← sum_sdiff h]
  refine (norm_add_le ..).trans (add_le_add ?_ le_rfl)
  refine (norm_sum_le _ _).trans ?_
  have he := sum_le_card_nsmul (s \ u) (fun i => ‖F i‖) 1
    (fun i hi => hf i (mem_sdiff.mp hi).1)
  simpa only [nsmul_eq_mul,mul_one] using he.trans (by simpa using hh : _ ≤ M)

end Amplification

end
end
end Complements
end

/- KloostermanComplements.SampleSet -/
section
/-! # The exact set of amplified summands and its first pairing -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

structure Atom where
  q : ℤ
  n : ℤ
  m : ℤ
  p : ℤ
deriving DecidableEq

theorem Atom.ext {x y : Atom} (h0 : x.q = y.q) (h1 : x.n = y.n) (h2 : x.m = y.m) (h3 : x.p = y.p) : x = y := by
  cases x
  cases y
  simp_all only [Atom.mk.injEq, and_self]

structure Admits (w : Setting) (a : Atom) : Prop where
  q : a.q ∈ dyad w.Q
  n : a.n ∈ dyad w.N
  m : a.m ∈ dyad w.M
  p : a.p ∈ w.pool
  cop : IsCoprime a.q w.a
  rel : a.q ∣ a.m*a.n-w.a

def pack (z : ℤ × ℤ × ℤ × ℤ) := Atom.mk z.1 z.2.1 z.2.2.1 z.2.2.2

theorem pack_inj : Function.Injective pack := by
  rintro ⟨q,n,m,p⟩ ⟨q',n',m',p'⟩
  simp [pack]

def samples (w : Setting) :=
  (((dyad w.Q ×ˢ dyad w.N ×ˢ dyad w.M ×ˢ w.pool).image pack).filter
    (fun a => IsCoprime a.q w.a ∧ a.q ∣ a.m*a.n-w.a))

abbrev Link := Atom × Atom
def key (a : Atom) := (a.n,a.q*a.p % a.n)
def links (w : Setting) := matching (samples w) key

variable {w : Setting} {a : Atom} {e : Link}

@[simp] theorem mem_samples : a ∈ samples w ↔ Admits w a := by
  rw [samples,mem_filter]
  constructor
  · rintro ⟨hh,hc,hr⟩
    obtain ⟨⟨q,n,m,p⟩,hi,rfl⟩ := mem_image.mp hh
    simp only [mem_product] at hi
    exact ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2,hc,hr⟩
  · intro h
    exact ⟨mem_image.mpr ⟨(a.q,a.n,a.m,a.p),mem_product.mpr ⟨h.q,
      mem_product.mpr ⟨h.n,mem_product.mpr ⟨h.m,h.p⟩⟩⟩,rfl⟩,h.cop,h.rel⟩

namespace Admits
variable (ha : Admits w a)
include ha

theorem qpos : 0 < a.q := w.positive w.qRange ha.q
theorem npos : 0 < a.n := w.positive w.nRange ha.n
theorem mpos : 0 < a.m := w.positive w.mRange ha.m
theorem ppos : 0 < a.p := w.pool_pos ha.p
theorem prime : Prime a.p := (w.pool_prime ha.p).1

theorem qm : IsCoprime a.q a.m := (coprime_on_support ha.cop ha.rel).1
theorem qn : IsCoprime a.q a.n := (coprime_on_support ha.cop ha.rel).2

theorem qsize : w.lower < (a.q:ℝ) ∧ (a.q:ℝ) ≤ w.upper := w.bounds w.qRange ha.q
theorem nsize : w.lower < (a.n:ℝ) ∧ (a.n:ℝ) ≤ w.upper := w.bounds w.nRange ha.n
theorem msize : w.lower < (a.m:ℝ) ∧ (a.m:ℝ) ≤ w.upper := w.bounds w.mRange ha.m
theorem psize : w.L < (a.p:ℝ) ∧ (a.p:ℝ) ≤ 64*w.L := (w.pool_prime ha.p).2

end Admits

def productDiff (e : Link) := e.1.q*e.1.p - e.2.q*e.2.p
def ratio (e : Link) := productDiff e / e.1.n
def companion (w : Setting) (e : Link) :=
  second w.a e.1.q e.1.p (ratio e) e.1.n e.1.m
def offset (w : Setting) (e : Link) :=
  slope e.2.q e.1.p (ratio e) (companion w e) e.2.m

structure Linked (w : Setting) (e : Link) : Prop where
  left : Admits w e.1
  right : Admits w e.2
  common : e.1.n = e.2.n
  congr : e.1.n ∣ productDiff e

@[simp] theorem mem_links : e ∈ links w ↔ Linked w e := by
  rw [links,mem_matching,mem_samples,mem_samples,key,key,Prod.mk.injEq]
  constructor
  · rintro ⟨ha,hb,hn,he⟩
    rw [← hn] at he
    exact ⟨ha,hb,hn,Int.modEq_iff_dvd.mp (Int.ModEq.symm he)⟩
  · intro h
    refine ⟨h.left,h.right,h.common,?_⟩
    rw [← h.common]
    exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr h.congr)

end Amplification

end
end
end Complements
end

/- KloostermanComplements.AmplifiedSum -/
section
/-! # Linearization and the first Cauchy inequality with a common pool of primes -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

def response (M N : ℝ) (a : ℤ) (F ξ : ℤ → ℂ) (q : ℤ) :=
  ∑ n ∈ dyad N, ∑ m ∈ dyad M with q ∣ m*n-a, F m * ξ n

def raw (M N Q : ℝ) (a : ℤ) (F ξ : ℤ → ℂ) :=
  ∑ q ∈ dyad Q with IsCoprime q a, ‖response M N a F ξ q‖

def polar (z : ℂ) := conj z / (‖z‖:ℂ)

theorem polar_norm (z : ℂ) : ‖polar z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [polar,hz]
  simp [polar,norm_ne_zero_iff.mpr hz]

theorem polar_apply (z : ℂ) : polar z * z = (‖z‖:ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  rw [polar,div_mul_eq_mul_div,mul_comm,Complex.mul_conj,← Complex.sq_norm,
    Complex.ofReal_pow,sq,mul_div_cancel_right₀ _ (by simpa using hz)]

variable (w : Setting) (F ξ γ : ℤ → ℂ)

def signalA (F γ : ℤ → ℂ) (a : Atom) := γ a.q * F a.m

theorem amplify :
    (∑ a ∈ samples w, ξ (key a).1 * signalA F γ a) =
      (w.pool.card:ℂ) * ∑ q ∈ dyad w.Q with IsCoprime q w.a,
        γ q * response w.M w.N w.a F ξ q := by
  rw [samples,sum_filter,sum_image pack_inj.injOn,sum_product,sum_filter,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [sum_product,pack,key,signalA]
  by_cases hc : IsCoprime q w.a
  · simp only [hc,true_and,ite_true,response,mul_sum,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    refine sum_congr rfl fun m _ => ?_
    simp [mul_assoc,mul_comm,mul_left_comm]
  · simp [hc]

theorem amplify_raw :
    ∃ γ : ℤ → ℂ, (∀ q, ‖γ q‖ ≤ 1) ∧
    ‖∑ a ∈ samples w, ξ (key a).1 * signalA F γ a‖ =
      w.pool.card * raw w.M w.N w.Q w.a F ξ := by
  let γ (q : ℤ) := polar (response w.M w.N w.a F ξ q)
  refine ⟨γ,fun _ => polar_norm _,?_⟩
  rw [amplify,norm_mul,Complex.norm_natCast,raw]
  simp only [γ,polar_apply,← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]

def keys (w : Setting) := Plane.axis w.upper ×ˢ Plane.axis w.upper

theorem key_mem (a : Atom) (ha : a ∈ samples w) : key a ∈ keys w := by
  rw [mem_samples] at ha
  have hn := ha.npos
  have he := Int.emod_nonneg (a.q*a.p) hn.ne'
  have hl := Int.emod_lt_of_pos (a.q*a.p) hn
  rw [keys,key,mem_product,mem_axis,mem_axis]
  have hm : (0:ℝ) ≤ ((a.q*a.p % a.n:ℤ):ℝ) := by exact_mod_cast he
  rw [abs_of_pos (by exact_mod_cast hn : 0 < (a.n:ℝ)),abs_of_nonneg hm]
  exact ⟨ha.nsize.2,(Int.cast_le.mpr hl.le).trans ha.nsize.2⟩

theorem key_card : ((keys w).card:ℝ) ≤ w.Y^2*w.x^13 := by
  have hh : 1 ≤ w.upper := one_le_mul_of_one_le_of_one_le w.yone (one_le_pow₀ w.xone)
  have he := square_size hh
  refine he.trans ?_
  have hy := w.yp
  have hx := w.xp
  unfold Setting.upper
  calc
    _ ≤ w.x*(w.Y*w.x^6)^2 := mul_le_mul_of_nonneg_right (by linarith [w.big]) (sq_nonneg _)
    _ = _ := by ring

theorem first_square (hx : ∀ n, ‖ξ n‖ ≤ 1) :
    ∃ γ : ℤ → ℂ, (∀ q, ‖γ q‖ ≤ 1) ∧
      (w.pool.card * raw w.M w.N w.Q w.a F ξ : ℝ)^2 ≤
        w.Y^2*w.x^13*‖∑ e ∈ links w, doubled (signalA F γ) e‖ := by
  obtain ⟨γ,hg,he⟩ := amplify_raw w F ξ
  refine ⟨γ,hg,?_⟩
  rw [← he]
  exact square_by key (key_mem w) (key_card w) (fun u => ξ u.1) (fun _ => hx _) _

end Amplification

end
end
end Complements
end

/- KloostermanComplements.Retained -/
section
/-! # The good part of the first square and its congruence identities -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {e y : Link}

def apart (e : Link) :=
  productDiff e ≠ 0 ∧ e.1.p ≠ e.2.p ∧ ¬ e.1.p ∣ e.2.q ∧ ¬ e.2.p ∣ e.1.q

def regular (w : Setting) (e : Link) :=
  w.L/w.H ≤ |(ratio e:ℝ)| ∧ (e.1.m.gcd (ratio e):ℝ) ≤ w.H

def retained (w : Setting) := (links w).filter fun e => apart e ∧ regular w e

structure Good (w : Setting) (e : Link) : Prop extends Linked w e where
  diff : productDiff e ≠ 0
  distinct : e.1.p ≠ e.2.p
  left_prime : ¬ e.1.p ∣ e.2.q
  right_prime : ¬ e.2.p ∣ e.1.q
  long : w.L/w.H ≤ |(ratio e:ℝ)|
  reduced : (e.1.m.gcd (ratio e):ℝ) ≤ w.H

@[simp] theorem mem_retained : e ∈ retained w ↔ Good w e := by
  rw [retained,mem_filter,mem_links]
  exact ⟨fun ⟨h,⟨a,b,c,d⟩,f,g⟩ => ⟨h,a,b,c,d,f,g⟩,
    fun h => ⟨h.toLinked,⟨h.diff,h.distinct,h.left_prime,h.right_prime⟩,h.long,h.reduced⟩⟩

namespace Linked
variable (h : Linked w e)
include h

theorem identity : ratio e * e.1.n = e.1.q*e.1.p - e.2.q*e.2.p :=
  Int.ediv_mul_cancel h.congr

theorem right_rel : e.2.q ∣ e.2.m*e.1.n-w.a := by rw [h.common];exact h.right.rel

theorem second_identity :
    e.1.q*companion w e = e.2.q*e.2.p*e.1.m+w.a*ratio e :=
  second_eq h.identity h.left.rel

theorem offset_identity :
    ratio e*(e.1.p*e.2.m-companion w e) = e.2.q*offset w e :=
  slope_eq h.identity h.second_identity h.right_rel h.right.cop

omit h in
theorem eliminates : ratio e ∣ e.1.p*e.1.m-companion w e := by
  unfold companion second
  rw [sub_sub_cancel]
  exact dvd_mul_right _ _

theorem q_relation : e.1.q*(e.1.p*e.1.m-companion w e) = ratio e*(e.1.m*e.1.n-w.a) :=
  (quotient_eq h.identity h.second_identity).symm

end Linked

namespace Good
variable (h : Good w e)
include h

theorem rnz : ratio e ≠ 0 := by
  intro he
  exact h.diff (by rw [productDiff,← h.identity,he,zero_mul])

theorem coprime_prime : ¬ e.1.p ∣ ratio e := by
  intro hd
  have he := dvd_mul_of_dvd_left hd e.1.n
  rw [h.identity] at he
  have hb := (h.left.prime.dvd_or_dvd
    ((dvd_sub_right (dvd_mul_left _ _)).mp he)).resolve_left h.left_prime
  rw [h.left.prime.dvd_prime_iff_associated h.right.prime,Int.associated_iff_natAbs,
    Int.natAbs_eq_natAbs_iff] at hb
  have hl := h.left.ppos
  have hr := h.right.ppos
  exact h.distinct (by omega)

theorem final_test :
    ratio e^2 ∣ e.1.q * offset w e + ratio e * e.2.p * (e.1.m-e.2.m) :=
  (right_test h.right.qpos.ne' h.rnz h.identity h.second_identity h.offset_identity).mp h.right_rel

theorem not_equal : e.1.p*e.1.m-companion w e ≠ 0 := by
  have ha := w.small
  have hm := h.left.mpos
  have hn := h.left.nsize.1
  have he : w.x < (e.1.n:ℝ) :=
    (w.xpow (n := 2) (by decide)).trans_lt ((w.lower_le (by decide)).trans_lt hn)
  have hz : w.a < e.1.m*e.1.n := by
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left h.left.npos.le hm)
    exact_mod_cast ((le_abs_self _).trans ha).trans_lt he
  intro hi
  have hh := h.q_relation
  rw [hi,mul_zero] at hh
  exact (mul_ne_zero h.rnz (sub_ne_zero.mpr hz.ne')) hh.symm

end Good

end Amplification

end
end
end Complements
end

/- KloostermanComplements.LinkBounds -/
section
/-! # Uniform bounds for the unreduced difference and the second column -/

namespace Complements
open Finset Real
open scoped Classical

section
noncomputable section

namespace Amplification

open Plane Plane.Columns Sampling.Cubes
open scoped BigOperators ComplexConjugate

variable {w : Setting} {e y : Link}

theorem Setting.high {w : Setting} {M : ℝ} {a : ℤ} (hb : balanced w.Y w.x M)
    (ha : a ∈ dyad M) : (a:ℝ) ≤ 2*w.Y*w.x^5 :=
  (mem_dyad.mp ha).2.trans ((mul_le_mul_of_nonneg_left hb.2 (by norm_num)).trans_eq (by ring))

theorem Setting.span_le {w : Setting} {M : ℝ} (hb : balanced w.Y w.x M) :
    M ≤ w.lower * w.x^10 := by
  have hx := w.xp
  exact hb.2.trans_eq (by unfold lower;field_simp)

namespace Admits
variable {a : Atom} (ha : Admits w a)
include ha

set_option maxRecDepth 6500 in
theorem prod_bound :
    0 < (a.q:ℝ)*a.p ∧ (a.q:ℝ)*a.p ≤ 128*w.Y*w.x^5*w.L := by
  have hq := w.lower_pos.trans ha.qsize.1
  have hp := w.Lpos.trans ha.psize.1
  exact ⟨by positivity,(mul_le_mul (Setting.high w.qRange ha.q) ha.psize.2 hp.le
    (by have := w.yp;have := w.xp;positivity)).trans_eq (by ring)⟩

end Admits

namespace Linked
variable (h : Linked w e)
include h

theorem diff_size : |(productDiff e:ℝ)| ≤ 128*w.Y*w.x^5*w.L := by
  rw [productDiff,Int.cast_sub,Int.cast_mul,Int.cast_mul,abs_le]
  obtain ⟨ha,hb⟩ := h.left.prod_bound
  obtain ⟨hc,hd⟩ := h.right.prod_bound
  constructor <;> linarith

set_option maxRecDepth 6500 in
theorem ratio_size : |(ratio e:ℝ)| ≤ w.x^11*w.L := by
  have hn := w.lower_pos.trans h.left.nsize.1
  have hl := w.Lpos
  have hx := w.xp
  have hy := w.yp
  apply le_of_mul_le_mul_right _ hn
  calc
    _ = |(productDiff e:ℝ)| := by
      conv_lhs => rhs;rw [← abs_of_pos hn]
      rw [← abs_mul,← Int.cast_mul,h.identity,productDiff]
    _ ≤ 128*w.Y*w.x^5*w.L := h.diff_size
    _ ≤ w.x*w.Y*w.x^5*w.L := by gcongr;linarith [w.big]
    _ = w.x^11*w.L*w.lower := by unfold Setting.lower;field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h.left.nsize.1.le (by positivity)

set_option maxRecDepth 6500 in
theorem product_error : |(w.a:ℝ)*(ratio e:ℝ)| ≤ w.Q*w.L*w.M/2 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hm := w.lower_pos.trans_le w.mRange.1
  have hq := w.lower_pos.trans_le w.qRange.1
  have hk : 2*w.x^12 ≤ w.Q*w.M := calc
    _ ≤ w.x*w.x^12 := mul_le_mul_of_nonneg_right w.two (by positivity)
    _ = w.x^12*w.x := by ring
    _ ≤ _ := mul_le_mul ((w.lower_le (by decide : 12+5 ≤ (1000000:ℕ))).trans w.qRange.1)
      (by have ht := w.lower_le (by decide : 2+5 ≤ (1000000:ℕ))
          exact ((w.xpow (by decide : 0 < (2:ℕ))).trans ht).trans w.mRange.1) hx.le hq.le
  rw [abs_mul]
  refine (mul_le_mul w.small h.ratio_size (abs_nonneg _) hx.le).trans ?_
  linarith [mul_le_mul_of_nonneg_right hk hl.le]

set_option maxRecDepth 6500 in
theorem companion_size :
    w.L*w.M/4 ≤ (companion w e:ℝ) ∧ (companion w e:ℝ) ≤ 257*w.L*w.M := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hm := w.lower_pos.trans_le w.mRange.1
  have hq := w.lower_pos.trans_le w.qRange.1
  obtain ⟨ha,hb⟩ := abs_le.mp h.product_error
  have he := congrArg (fun z : ℤ => (z:ℝ)) h.second_identity
  push_cast at he
  have hq' := w.lower_pos.trans h.left.qsize.1
  have hm' := w.lower_pos.trans h.left.msize.1
  have hp' := hl.trans h.right.psize.1
  have hQ := w.lower_pos.trans h.right.qsize.1
  obtain ⟨hc,hd⟩ := mem_dyad.mp h.right.q
  obtain ⟨hf,hg⟩ := mem_dyad.mp h.left.m
  obtain ⟨hi,hj⟩ := h.right.psize
  obtain ⟨hk,hn⟩ := mem_dyad.mp h.left.q
  have h₁ : w.Q*w.L*w.M ≤ (e.2.q:ℝ)*e.2.p*e.1.m := by gcongr
  have h₂ : (e.2.q:ℝ)*e.2.p*e.1.m ≤ (2*w.Q)*(64*w.L)*(2*w.M) := by gcongr
  constructor
  · apply le_of_mul_le_mul_left _ hq'
    linarith [mul_le_mul_of_nonneg_right hn (mul_nonneg hl.le hm.le)]
  apply le_of_mul_le_mul_left _ hq'
  linarith [mul_le_mul_of_nonneg_right hk.le (mul_nonneg hl.le hm.le)]

set_option maxRecDepth 6500 in
theorem companion_pos : 0 < companion w e := by
  have hm := w.lower_pos.trans_le w.mRange.1
  have hl := w.Lpos
  exact_mod_cast lt_of_lt_of_le (by positivity : 0 < w.L*w.M/4) h.companion_size.1

set_option maxRecDepth 6500 in
theorem short_difference {a : ℤ} (ha : a ∈ dyad w.M) :
    |(e.1.p:ℝ)*a-(companion w e:ℝ)| ≤ 385*w.L*w.M := by
  have hp := w.Lpos.trans h.left.psize.1
  have hm := w.lower_pos.trans (w.bounds w.mRange ha).1
  have hb : (0:ℝ) < companion w e := by exact_mod_cast h.companion_pos
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (mul_pos hp hm),abs_of_pos hb]
  have he := mul_le_mul h.left.psize.2 (mem_dyad.mp ha).2 hm.le (by have := w.Lpos;positivity)
  linarith [h.companion_size.2]

set_option maxRecDepth 6500 in
theorem offset_size : |(offset w e:ℝ)| ≤ w.x^22*w.L^2 := by
  have hx := w.xp
  have hy := w.yp
  have hl := w.Lpos
  have hm := w.lower_pos.trans_le w.mRange.1
  have hq := w.lower_pos.trans_le w.qRange.1
  have hu := w.lower_pos
  have ht := hu.trans h.right.qsize.1
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = |(ratio e:ℝ)*((e.1.p:ℝ)*e.2.m-(companion w e:ℝ))| := by
      conv_lhs => lhs;rw [← abs_of_pos ht]
      rw [← abs_mul,← Int.cast_mul,← h.offset_identity]
      push_cast
      rfl
    _ ≤ w.x^11*w.L*(385*w.L*w.M) := by
      rw [abs_mul]
      exact mul_le_mul h.ratio_size (h.short_difference h.right.m) (abs_nonneg _) (by positivity)
    _ ≤ w.x^11*w.L*(w.x*w.L*(w.lower*w.x^10)) := by
      have hh := Setting.span_le w.mRange
      gcongr;linarith [w.big]
    _ = w.lower*(w.x^22*w.L^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h.right.qsize.1.le (by positivity)

end Linked

end Amplification

end
end
end Complements
end
