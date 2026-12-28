import Mathlib
import Conjectures.TriangleLogSaving.Uh07r.Analytic

/-!
The three readings control a determinant on a short vertical band.
At the midpoint it suffices to bound the associated affine inverse.
A large coefficient h in the specified fibre serves as a reference.
For each index j we use a multiplicative weight supported on integers
whose prime factors divide h*j. On this support a basis of the rows
of the additive functions has at most 2 log₂ N elements, independently
of how many functions were supplied.

A circle estimate on the retained plane survives both the restriction
and the discarded mass. On a prime grid, differencing and averaging
control the cost of extracting one frequency in each selected row.
Apply this simultaneously to pairwise quotients of twists. The matrix
of determinants has rank at most N², so off-diagonal bounds control
the diagonal. Two coefficient extractions then compare j with h.
-/

noncomputable section
namespace Conjectures.TriangleLogSaving.DQ

/- The midpoint and the retained part of the fibre -/

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}

def middle (a c : ℕ → ℝ) (i : ℕ) := (a i+c i)/2

lemma middle_prob (ha : Prob N a) (hc : Prob N c) : Prob N (middle a c) := by
  constructor
  · intro i hi
    exact div_nonneg (add_nonneg (ha.1 i hi) (hc.1 i hi)) (by norm_num)
  · unfold middle
    rw [← sum_div,sum_add_distrib,ha.2,hc.2]
    norm_num

lemma middle_eq (a c : ℕ → ℝ) : middle a c = pencil a c (1/2) := by
  funext i;unfold middle pencil;ring

def membership (H : Finset ℕ) (n : ℕ) := if n ∈ H then 1 else (0:ℕ)

lemma piece_val {H : Finset ℕ} (a : ℕ → ℝ) (n : ℕ) :
    layer a (membership H) 1 n = if n ∈ H then a n else 0 := by
  by_cases h : n ∈ H <;> simp [h,layer,membership]

lemma piece_mass {H : Finset ℕ} (hh : H ⊆ Icc 1 N) (a : ℕ → ℝ) :
    layerMass N a (membership H) 1 = ∑ n ∈ H, a n := by
  have he : (Icc 1 N).filter (fun n => n ∈ H) = H := by
    ext n;exact mem_filter.trans (and_iff_right_of_imp (fun hn => hh hn))
  unfold layerMass
  simp_rw [piece_val]
  rw [← sum_filter,he]

lemma piece_flat {H G : Finset ℕ} {d : ℕ} (a : ℕ → ℝ)
    (hg : G ⊆ H) (hd : ∀ n ∈ H, d ∣ n)
    (hr : ∃ r s : ℕ → ℝ, ∀ n ∈ G, ∃ x y : ℝ, ∀ p : ℕ, Nat.Prime p → p ≤ N →
      ((n/d).factorization p:ℝ) = x*r p + y*s p) :
    FlatTwo N (layer a (membership G) 1) d := by
  obtain ⟨r,s,hr⟩ := hr
  refine ⟨r,s,fun n _ hn => ?_⟩
  have he : n ∈ G := by
    by_contra h
    exact hn (by rw [piece_val,ite_eq_right h])
  obtain ⟨x,y,hxy⟩ := hr n he
  refine ⟨hd n (hg he),x,y,fun p hp => ?_⟩
  have hpr := Nat.prime_of_mem_primeFactors hp
  exact hxy p hpr (hpr.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp))
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {G H : Finset ℕ} {m l q : ℕ}

lemma raise_one (hN : 2 ≤ N) {x y : ℝ} (h : 1 ≤ x*(N:ℝ)^l)
    (ht : 2*(x-y)*(N:ℝ)^l ≤ 1) : 1 ≤ y*(N:ℝ)^(l+1) := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hy : 0 ≤ y*(N:ℝ)^l := by linarith
  rw [pow_succ,← mul_assoc]
  exact le_trans (by linarith : 1 ≤ y*(N:ℝ)^l*2) (mul_le_mul_of_nonneg_left hn hy)

lemma piece_large (hN : 2 ≤ N) (hh : H ⊆ Icc 1 N) (hg : G ⊆ H)
    (hm : 1 ≤ (∑ i ∈ H, a i)*(N:ℝ)^m)
    (ht : 2*(∑ i ∈ H \ G, a i)*(N:ℝ)^m ≤ 1) :
    1 ≤ layerMass N a (membership G) 1 * (N:ℝ)^(m+1) := by
  rw [piece_mass (hg.trans hh)]
  apply raise_one hN hm
  rw [← sum_sdiff_eq_sub hg]
  exact ht

lemma piece_line (hh : H ⊆ Icc 1 N) (a : ℕ → ℝ) (q : ℕ) (t : ℝ) (z : ℂ) :
    line N (layer a (membership H) 1) q t z =
    ∑ i ∈ H, (a i:ℂ)*charAt t i*scaleChar q z i := by
  have he : (Icc 1 N).filter (fun n => n ∈ H) = H := by
    ext n;exact mem_filter.trans (and_iff_right_of_imp (fun hn => hh hn))
  refine Eq.trans ?_ (congrArg (fun F : Finset ℕ =>
    ∑ i ∈ F, (a i:ℂ)*charAt t i*scaleChar q z i) he)
  rw [line,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [piece_val]
  split <;> simp

lemma piece_loss (ha : Prob N a) (hh : H ⊆ Icc 1 N) (hg : G ⊆ H)
    (hq : Nat.Prime q) (t : ℝ) (hz : ‖z‖ ≤ 20) :
    ‖line N (layer a (membership G) 1) q t z‖ - ‖line N (layer a (membership H) 1) q t z‖ ≤
        (∑ i ∈ H \ G, a i)*(N:ℝ)^6 := by
  refine (norm_sub_norm_le _ _).trans ?_
  rw [norm_sub_rev,piece_line hh,piece_line (hg.trans hh),← sum_sdiff_eq_sub hg,sum_mul]
  refine norm_sum_le_of_le _ fun i hi => ?_
  have hi' := hh (mem_sdiff.mp hi).1
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha.1 i hi'),
    charAt,phase_norm,mul_one]
  exact mul_le_mul_of_nonneg_left ((scaleChar_bound hq hz (mem_Icc.mp hi').1).trans
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (mem_Icc.mp hi').2) _)) (ha.1 i hi')
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {G H : Finset ℕ} {m q j : ℕ} {B : ℝ} {M : ℝ}

lemma loss_small (hN : 2 ≤ N) (hj : j < m) (hm : M ≤ (N:ℝ)^(-(m:ℝ))) :
    2*M*(N:ℝ)^j ≤ 1 := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ) := by linarith
  rw [Real.rpow_neg hn'.le,Real.rpow_natCast] at hm
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity)) ?_
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (N:ℝ)^j)).trans
    ((pow_succ' (N:ℝ) j).symm.le.trans (pow_le_pow_right₀ (by linarith) hj))

lemma mass_lower (hN : 2 ≤ N) (hm : B ≤ m) (h : (N:ℝ)^(-B) ≤ M) :
    1 ≤ M*(N:ℝ)^m := by
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have he := (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (N:ℝ)) (neg_le_neg hm)).trans h
  rw [Real.rpow_neg (by linarith),Real.rpow_natCast,← one_div,div_le_iff₀ (by positivity)] at he
  exact he

lemma piece_circle (hN : 2 ≤ N) (ha : Prob N a) (hh : H ⊆ Icc 1 N) (hg : G ⊆ H)
    (hq : 0 < q) (hf : FlatTwo N (layer a (membership G) 1) q)
    (hm : 1 ≤ (∑ i ∈ H, a i)*(N:ℝ)^m)
    (ht : (∑ i ∈ H \ G, a i) ≤ (N:ℝ)^(-((m+110:ℕ):ℝ))) :
    ∃ p : ℕ, Nat.Prime p ∧ ∃ l : ℝ, 1/2 ≤ l ∧
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ 2 ∧ ∀ z : ℂ, ‖z‖ = r →
      ∀ t : ℝ, phase l t = 1 → 1 ≤ ‖line N (layer a (membership H) 1) p t z‖ * (N:ℝ)^(m+103) := by
  have he := piece_large hN hh hg hm (loss_small hN (by omega : m < m+110) ht)
  obtain ⟨p,hp,l,hl,hr⟩ := hf.plane hN hq
  obtain ⟨r,h1,h2,hu⟩ := plane_layer_circle hN ha hl hp hr he
  refine ⟨p,hp,l,hl,r,h1,h2,fun z hz t h => ?_⟩
  apply raise_one (l := m+1+101) hN (hu z hz t h)
  have hs := piece_loss ha hh hg hp t (hz.le.trans (h2.trans (by norm_num)))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans ?_
  rw [← mul_assoc, mul_assoc (2*_ : ℝ),← pow_add]
  exact loss_small hN (by omega) ht
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}

def live (N : ℕ) (a : ℕ → ℝ) := (Icc 1 N).filter (fun i => 0 < a i)

def CoordLaw (D : ℕ) (S : Finset ℕ) {k : ℕ} (f : Fin k → ℕ → ℤ) :=
  ∀ i, (∀ r s : ℕ, 1 ≤ r → 1 ≤ s → f i (r*s) = f i r + f i s) ∧
         (S.image (f i)).card ≤ D

def fiberSet (S : Finset ℕ) {k : ℕ} (f : Fin k → ℕ → ℤ) (b : Fin k → ℤ) :=
  S.filter (fun n => ∀ i, f i n = b i)
variable {k D m R : ℕ} {f : Fin k → ℕ → ℤ} {u : Fin k → ℤ}

lemma fiber_sub (N : ℕ) (a : ℕ → ℝ) (f : Fin k → ℕ → ℤ) (u : Fin k → ℤ) :
    fiberSet (live N a) f u ⊆ Icc 1 N :=
  (filter_subset _ _).trans (filter_subset _ _)
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {κ : Type} [Fintype κ]

def paint (θ : κ → ℝ) (u : κ → ℤ) := Complex.exp (I*(∑ i, θ i*(u i:ℝ):ℝ))

lemma paint_norm (θ : κ → ℝ) (u : κ → ℤ) : ‖paint θ u‖ = 1 := by
  rw [paint,Complex.norm_exp]
  simp

lemma paint_add (θ : κ → ℝ) (u v : κ → ℤ) :
    paint θ (u+v) = paint θ u * paint θ v := by
  unfold paint
  simp only [Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib,ofReal_add,Complex.exp_add]

def Spectrum (κ : Type) := ℕ → κ → ℤ
variable {k D : ℕ} {f : Fin k → ℕ → ℤ} {χ : ℕ → ℂ}

def dye (θ : Fin k → ℝ) (f : Fin k → ℕ → ℤ) (n : ℕ) := paint θ (fun j => f j n)

lemma dye_mul {S : Finset ℕ} (hf : CoordLaw D S f) (θ : Fin k → ℝ) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) : dye θ f (i*j) = dye θ f i * dye θ f j := by
  rw [dye,dye,dye,← paint_add]
  exact congrArg (paint θ) (funext fun s => (hf s).1 i j hi hj)
end

/- Finite grids and separated translates -/

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {p : ℕ} [Fact p.Prime]

def angle (x : ZMod p) := 2*Real.pi*(x.valMinAbs:ℝ)/(p:ℝ)

def tone (r : ℤ) (x : ZMod p) := ZMod.stdAddChar ((r:ZMod p)*x)

lemma tone_norm (r : ℤ) (x : ZMod p) : ‖tone r x‖ = 1 := by
  rw [tone,ZMod.stdAddChar_apply];simp

lemma tone_angle (r : ℤ) (x : ZMod p) : tone r x = phase r (angle x) := by
  have he : (r:ZMod p)*x = ((r*x.valMinAbs:ℤ):ZMod p) := by
    rw [Int.cast_mul,ZMod.coe_valMinAbs]
  rw [tone,he,ZMod.stdAddChar_coe,phase,angle]
  congr 1
  push_cast
  ring

lemma tone_add (r : ℤ) (x y : ZMod p) : tone r (x+y) = tone r x * tone r y := by
  simp only [tone,mul_add,AddChar.map_add_eq_mul]

lemma grid_gap (x : ZMod p) :
    4*|(x.valMinAbs:ℝ)| ≤ (p:ℝ)*‖ZMod.stdAddChar x - 1‖ := by
  have hp : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hh : |(x.valMinAbs:ℝ)| *2 ≤ p := by
    have hu := ZMod.natAbs_valMinAbs_le x
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast (by omega : x.valMinAbs.natAbs*2 ≤ p)
  have he : ZMod.stdAddChar x =
      Complex.exp (I*((2*Real.pi*(x.valMinAbs:ℝ)/p:ℝ):ℂ)) := by
    have h := ZMod.stdAddChar_coe (N := p) x.valMinAbs
    rw [ZMod.coe_valMinAbs] at h
    rw [h]
    congr 1;push_cast;ring
  have hb : |Real.pi*(x.valMinAbs:ℝ)/p| ≤ Real.pi/2 := by
    rw [abs_div,abs_of_pos hp,abs_mul,abs_of_pos Real.pi_pos,div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left hh Real.pi_pos.le]
  have hs := Real.mul_abs_le_abs_sin hb
  rw [abs_div,abs_of_pos hp,abs_mul,abs_of_pos Real.pi_pos,
    show 2/Real.pi * (Real.pi*|(x.valMinAbs:ℝ)|/p) = 2*|(x.valMinAbs:ℝ)|/p by
      have := Real.pi_pos;field_simp,div_le_iff₀ hp] at hs
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2),
      show 2*Real.pi*(x.valMinAbs:ℝ)/p/2 = Real.pi*x.valMinAbs/p by ring]
  linarith
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {p M : ℕ} [Fact p.Prime]

def overlap (E : Finset (ZMod p)) (h : ZMod p) := E.filter (fun x => x+h ∈ E)

lemma overlap_card (E : Finset (ZMod p)) : ∑ h, (overlap E h).card = E.card^2 := by
  simp only [overlap,card_filter]
  rw [sum_comm]
  have hs (x : ZMod p) : ∑ h : ZMod p, (if x+h ∈ E then 1 else 0 : ℕ) = E.card := by
    refine (Equiv.sum_comp (Equiv.addLeft x) (fun y => if y ∈ E then 1 else (0:ℕ))).trans ?_
    rw [← card_filter]
    simp
  simp_rw [hs]
  rw [sum_const,smul_eq_mul,pow_two]

lemma big_overlap {E B : Finset (ZMod p)} (he : p < M*E.card) (hb : 2*M*B.card ≤ p) :
    ∃ h ∉ B, p < (2*M^2)*(overlap E h).card := by
  by_contra! h
  have hp := (Fact.out : p.Prime).pos
  have he' : 0 < M*E.card := by omega
  have hu (x : ZMod p) : 2*M^2*(overlap E x).card ≤
      p + (if x ∈ B then 2*M^2*E.card else 0) := by
    split
    · exact (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans (Nat.le_add_left _ _)
    next hx => simpa using h _ hx
  have hs := sum_le_sum (s := univ) (fun x _ => hu x)
  rw [← mul_sum,overlap_card,sum_add_distrib,sum_const,card_univ,ZMod.card,smul_eq_mul,
    ← sum_filter] at hs
  have hh : univ.filter (fun x => x ∈ B) = B := by ext;simp
  rw [hh,sum_const,smul_eq_mul] at hs
  have hc := Nat.mul_le_mul_right (M*E.card) hb
  have ht := Nat.mul_lt_mul_of_pos_right he he'
  have hv := Nat.mul_lt_mul_of_pos_left he hp
  nlinarith only [hs,hc,ht,hv]
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {p M : ℕ} [Fact p.Prime] {r s : ℤ}

def narrow (p M : ℕ) [Fact p.Prime] (r s : ℤ) :=
  univ.filter (fun x : ZMod p => ‖tone r x-tone s x‖ * (4*M:ℝ) < 1)

lemma tone_gap (x : ZMod p) (r s : ℤ) :
    ‖tone r x-tone s x‖ = ‖ZMod.stdAddChar (((r:ZMod p)-(s:ZMod p))*x)-1‖ := by
  have he : tone r x = ZMod.stdAddChar (((r:ZMod p)-(s:ZMod p))*x)*tone s x := by
    rw [tone,tone,← AddChar.map_add_eq_mul,sub_mul,sub_add_cancel]
  rw [he,← sub_one_mul,norm_mul,tone_norm,mul_one]

lemma narrow_card (hM : 0 < M) (hp : 4*M ≤ p) (hne : (r:ZMod p) ≠ s) :
    2*M*(narrow p M r s).card ≤ p := by
  let d := p/(16*M)
  let f := fun x : ZMod p => (((r:ZMod p)-(s:ZMod p))*x).valMinAbs
  have hi : Function.Injective f := by
    intro x y he
    exact mul_left_cancel₀ (sub_ne_zero.mpr hne) (ZMod.valMinAbs_inj.mp he)
  have he : (narrow p M r s).image f ⊆ Icc (-(d:ℤ)) d := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    have hh := (mem_filter.mp hx).2
    rw [tone_gap] at hh
    have hg : 4*|(f x:ℝ)| ≤ (p:ℝ)*‖ZMod.stdAddChar (((r:ZMod p)-(s:ZMod p))*x)-1‖ := grid_gap _
    have hl : |(f x:ℝ)| *(16*M) ≤ (p:ℝ) := by
      linarith [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) M),
        mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg (α := ℝ) p)]
    have hn : (f x).natAbs ≤ d := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < 16*M)).mpr
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hl
      exact_mod_cast hl
    exact mem_Icc.mpr (by omega)
  have hc := card_le_card he
  rw [card_image_of_injective _ hi,Int.card_Icc] at hc
  have hu : (narrow p M r s).card ≤ 2*d+1 := by omega
  have hv : d*(16*M) ≤ p := Nat.div_mul_le_self _ _
  nlinarith [Nat.mul_le_mul_left M hu]

lemma good_shift {E : Finset (ZMod p)} (hM : 0 < M) (hp : 4*M ≤ p) (hne : (r:ZMod p) ≠ s)
    (he : p < M*E.card) :
    ∃ x : ZMod p, 1 ≤ ‖tone r x-tone s x‖ * (4*M:ℝ) ∧ p < 2*M^2*(overlap E x).card := by
  obtain ⟨x,hx,hu⟩ := big_overlap he (narrow_card hM hp hne)
  exact ⟨x,le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)),hu⟩
end

/- Eliminating a frequency by differencing -/

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}

def lossDeg : ℕ → ℕ
  | 0 => 1
  | d+1 => 2*lossDeg d+1

lemma loss_pos (d : ℕ) : 0 < lossDeg d := by
  cases d <;> simp [lossDeg]

lemma loss_step (M d : ℕ) :
    (8*(2*M^2))^lossDeg d*(8*M) ≤ (8*M)^lossDeg (d+1) := by
  rw [lossDeg,pow_succ (8*M) (2*lossDeg d),pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by nlinarith) _)
variable {p M : ℕ} [Fact p.Prime] {r s : ℤ}

def chordSum (A : Finset ℤ) (w : ℤ → ℂ) (x : ZMod p) :=
  ∑ r ∈ A, w r * tone r x

def diffWeight (w : ℤ → ℂ) (s : ℤ) (h : ZMod p) (r : ℤ) :=
  w r * (tone r h-tone s h)

lemma diff_sum (A : Finset ℤ) (w : ℤ → ℂ) (s : ℤ) (x h : ZMod p) :
    chordSum (A.erase s) (diffWeight w s h) x =
      chordSum A w (x+h) - tone s h * chordSum A w x := by
  unfold chordSum
  rw [mul_sum,← sum_sub_distrib]
  have hh : ∑ r ∈ A.erase s, diffWeight w s h r * tone r x =
      ∑ r ∈ A, diffWeight w s h r * tone r x := by
    apply sum_subset (erase_subset _ _)
    intro r hr he
    have : r = s := by by_contra h';exact he (mem_erase.mpr ⟨h',hr⟩)
    subst r
    simp [diffWeight]
  rw [hh]
  refine sum_congr rfl fun r _ => ?_
  rw [tone_add,diffWeight]
  ring

lemma sparse_turan {d : ℕ} {A : Finset ℤ} {E : Finset (ZMod p)}
    {δ : ℝ} {w : ℤ → ℂ} (ha : A.card ≤ d) (hr : r ∈ A)
    (hi : Set.InjOn (fun i : ℤ => (i:ZMod p)) A)
    (hp : (8*M)^lossDeg d ≤ p) (hm : 0 < M) (he : p < M*E.card)
    (hd : 0 ≤ δ) (hw : ∀ x ∈ E, ‖chordSum A w x‖ ≤ δ) :
    ‖w r‖ ≤ δ*(8*(M:ℝ))^lossDeg d := by
  induction d generalizing A E M δ w with
  | zero => have := card_pos.mpr ⟨r,hr⟩;omega
  | succ d ih =>
    have hu : 8*M ≤ p := le_trans
      (Nat.le_self_pow (loss_pos (d+1)).ne' (8*M)) hp
    rcases (A.erase r).eq_empty_or_nonempty with h0|⟨s,hs⟩
    · have hA : A = {r} := by rw [← insert_erase hr,h0];rfl
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (by omega : 0 < M*E.card))
      have hh := hw x hx
      rw [hA,chordSum,sum_singleton,norm_mul,tone_norm,mul_one] at hh
      exact hh.trans (le_mul_of_one_le_right hd (one_le_pow₀ (by exact_mod_cast
        (show 1 ≤ 8*M by omega))))
    obtain ⟨hsr,hs⟩ := mem_erase.mp hs
    have hn : (r:ZMod p) ≠ s := fun h => hsr (hi hr hs h).symm
    obtain ⟨h,hc,ho⟩ := good_shift hm (by omega : 4*M ≤ p) hn he
    have hl := (loss_step M d).trans hp
    have hh : (8*(2*M^2))^lossDeg d ≤ p :=
      le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hl
    have hw' (x : ZMod p) (hx : x ∈ overlap E h) :
        ‖chordSum (A.erase s) (diffWeight w s h) x‖ ≤ 2*δ := by
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      rw [diff_sum]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,tone_norm,one_mul]
      linarith [hw _ hx,hw _ hx']
    have hcard : (A.erase s).card ≤ d := by rw [card_erase_of_mem hs];omega
    have hrec := ih hcard (mem_erase.mpr ⟨hsr.symm,hr⟩) (hi.mono (erase_subset _ _))
      hh (by positivity) ho (by positivity) hw'
    rw [diffWeight,norm_mul] at hrec
    calc
      _ ≤ ‖w r‖*(‖tone r h-tone s h‖*(4*M)) := le_mul_of_one_le_right (norm_nonneg _) hc
      _ ≤ 2*δ*(8*(2*(M:ℝ)^2))^lossDeg d*(4*M) := by
        rw [← mul_assoc]
        push_cast at hrec
        exact mul_le_mul_of_nonneg_right hrec (by positivity)
      _ = δ*((8*(2*(M:ℝ)^2))^lossDeg d*(8*M)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast loss_step M d) hd
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {p M d : ℕ} [Fact p.Prime]

def badOne (A : Finset ℤ) (w : ℤ → ℂ) (r : ℤ) (M d : ℕ) (p : ℕ) [Fact p.Prime] :=
  univ.filter (fun x : ZMod p => ‖chordSum A w x‖ * (8*(M:ℝ))^lossDeg d < ‖w r‖)

lemma badOne_card {A : Finset ℤ} {w : ℤ → ℂ} {r : ℤ} (ha : A.card ≤ d) (hr : r ∈ A)
    (hi : Set.InjOn (fun i : ℤ => (i:ZMod p)) A)
    (hp : (8*M)^lossDeg d ≤ p) (hm : 0 < M) :
    M*(badOne A w r M d p).card ≤ p := by
  by_contra! h
  let E := badOne A w r M d p
  have he : E.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
    (lt_of_le_of_lt (Nat.zero_le p) h))
  obtain ⟨x,hx,he'⟩ := E.exists_max_image (fun x => ‖chordSum A w x‖) he
  exact ((mem_filter.mp hx).2).not_ge (sparse_turan ha hr hi hp hm h (norm_nonneg _) he')

lemma aggregate (S : Finset ℕ) (g : ℕ → ℤ) (w : ℕ → ℂ) (x : ZMod p) :
    ∑ i ∈ S, w i * tone (g i) x =
      chordSum (S.image g) (fun r => ∑ i ∈ S.filter (fun i => g i = r), w i) x := by
  rw [← sum_fiberwise_of_maps_to (show ∀ i ∈ S, g i ∈ S.image g from
      fun i hi => mem_image_of_mem g hi) (fun i => w i * tone (g i) x)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
end

/- Summation over scales -/

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {p d J : ℕ} [Fact p.Prime]

def enough (p d J : ℕ) := (8*4^J)^lossDeg d ≤ p

lemma toll_step {c : ZMod p → ℕ} {S : Finset (ZMod p)}
    (hc : (∑ x, c x)*2^J + 2*p ≤ 3*p*2^J)
    (hs : 4^J*S.card ≤ p) :
    (∑ x, (c x + if x ∈ S then 2^J else 0))*2^(J+1) + 2*p ≤ 3*p*2^(J+1) := by
  have he : univ.filter (fun x => x ∈ S) = S := by ext;simp
  rw [sum_add_distrib,← sum_filter,he,sum_const,smul_eq_mul,pow_succ]
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,Nat.mul_comm 2 J,pow_mul] at hs
  nlinarith only [hc,hs]

lemma one_toll {A : Finset ℤ} (w : ℤ → ℂ) {r : ℤ} (ha : A.card ≤ d) (hr : r ∈ A)
    (hi : Set.InjOn (fun i : ℤ => (i:ZMod p)) A) (hp : enough p d J) :
    ∃ c : ZMod p → ℕ, (∀ x, 1 ≤ c x) ∧ (∑ x, c x)*2^J + 2*p ≤ 3*p*2^J ∧
      ∀ x, 2^J ≤ c x ∨ ‖w r‖ ≤ ‖chordSum A w x‖ * (8*(c x:ℝ)^2)^lossDeg d := by
  induction J with
  | zero =>
    refine ⟨fun _ => 1,fun _ => le_rfl,?_,fun _ => Or.inl le_rfl⟩
    simp [ZMod.card];omega
  | succ J ih =>
    have hp' : enough p d J := le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8
      (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ J))) (lossDeg d)) hp
    obtain ⟨c,hc,hs,hh⟩ := ih hp'
    let S := badOne A w r (4^J) d p
    have hu : 4^J*S.card ≤ p := badOne_card ha hr hi hp' (by positivity)
    let e := fun x => c x + if x ∈ S then 2^J else 0
    have he (x : ZMod p) : c x ≤ e x := Nat.le_add_right _ _
    refine ⟨e,fun x => (hc x).trans (he x),toll_step hs hu,fun x => ?_⟩
    rcases hh x with h|h
    · by_cases hx : x ∈ S
      · left;unfold e;rw [ite_eq_left hx,pow_succ];omega
      right
      have hv : ‖w r‖ ≤ ‖chordSum A w x‖*(8*((4^J:ℕ):ℝ))^lossDeg d :=
        le_of_not_gt fun h' => hx (mem_filter.mpr ⟨mem_univ _,h'⟩)
      have hr' : 4^J ≤ e x ^ 2 := by
        rw [show (4:ℕ) = 2^2 by decide,← pow_mul,Nat.mul_comm 2 J,pow_mul]
        exact Nat.pow_le_pow_left (h.trans (he x)) _
      refine hv.trans ?_
      gcongr;exact_mod_cast hr'
    · right
      refine h.trans ?_
      gcongr;exact he x
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}

def bargain (d J : ℕ) (x y : ℝ) (n : ℕ) :=
  1 ≤ n ∧ (2^J ≤ n ∨ x ≤ y*(n:ℝ)^(2*lossDeg d))

lemma bargain_exists (d J : ℕ) (x y : ℝ) : ∃ n, bargain d J x y n :=
  ⟨2^J,one_le_pow₀ (by decide),Or.inl le_rfl⟩

def riskCost (d J : ℕ) (x y : ℝ) := Nat.find (bargain_exists d J x y)

lemma riskCost_spec (d J : ℕ) (x y : ℝ) : bargain d J x y (riskCost d J x y) :=
  Nat.find_spec (bargain_exists d J x y)

lemma riskCost_le {d J n : ℕ} {x y : ℝ} (h : bargain d J x y n) :
    riskCost d J x y ≤ n := Nat.find_min' (bargain_exists d J x y) h

lemma riskCost_one {d J : ℕ} {x y : ℝ} (h : x ≤ y) : riskCost d J x y ≤ 1 :=
  riskCost_le ⟨le_rfl,Or.inr (by simpa using h)⟩

lemma riskCost_trans (d J : ℕ) (x y z : ℝ) :
    riskCost d J x z ≤ riskCost d J x y * riskCost d J y z := by
  obtain ⟨ha,hb⟩ := riskCost_spec d J x y
  obtain ⟨hc,he⟩ := riskCost_spec d J y z
  apply riskCost_le
  refine ⟨ha.trans (Nat.le_mul_of_pos_right _ hc),?_⟩
  rcases hb with h|h
  · exact Or.inl (h.trans (Nat.le_mul_of_pos_right _ hc))
  rcases he with g|g
  · exact Or.inl (g.trans (Nat.le_mul_of_pos_left _ ha))
  right
  refine h.trans ((mul_le_mul_of_nonneg_right g (by positivity)).trans_eq ?_)
  rw [Nat.cast_mul,mul_pow]
  ring
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {p d J : ℕ} [Fact p.Prime]

lemma sum_riskCost {A : Finset ℤ} (w : ℤ → ℂ) {r : ℤ} (ha : A.card ≤ d) (hr : r ∈ A)
    (hi : Set.InjOn (fun i : ℤ => (i:ZMod p)) A) (hp : enough p d J) :
    ∑ x : ZMod p, riskCost d J ‖w r‖ ‖chordSum A w x‖ ≤ 12*p := by
  obtain ⟨c,hc,hs,hh⟩ := one_toll w ha hr hi hp
  have he : ∑ x, c x ≤ 3*p := Nat.le_of_mul_le_mul_right
    ((Nat.le_add_right _ _).trans hs) (by positivity)
  have hu (x : ZMod p) : riskCost d J ‖w r‖ ‖chordSum A w x‖ ≤ 4*c x := by
    refine riskCost_le ⟨(hc x).trans (Nat.le_mul_of_pos_left _ (by decide)),?_⟩
    rcases hh x with h|h
    · exact Or.inl (h.trans (Nat.le_mul_of_pos_left _ (by decide)))
    right
    rw [pow_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by nlinarith [sq_nonneg (c x:ℝ)]) _) (norm_nonneg _))
  refine (sum_le_sum (fun x _ => hu x)).trans ?_
  rw [← mul_sum]
  omega

lemma sum_riskCost_coeff {S : Finset ℕ} {g : ℕ → ℤ} (w : ℕ → ℂ) (r : ℤ)
    (hg : (S.image g).card ≤ d)
    (hi : Set.InjOn (fun i : ℤ => (i:ZMod p)) (S.image g)) (hp : enough p d J) :
    ∑ x : ZMod p, riskCost d J ‖∑ i ∈ S.filter (fun i => g i = r), w i‖
      ‖∑ i ∈ S, w i*tone (g i) x‖ ≤ 12*p := by
  by_cases hr : r ∈ S.image g
  · simp_rw [aggregate]
    exact sum_riskCost _ hg hr hi hp
  have hh : S.filter (fun i => g i = r) = ∅ := by
    refine eq_empty_of_forall_notMem fun i h => ?_
    exact hr (mem_image.mpr ⟨i,mem_filter.mp h⟩)
  rw [hh,sum_empty,norm_zero]
  refine (sum_le_sum (s := univ) (fun x _ => riskCost_one (d := d) (J := J)
    (norm_nonneg (∑ i ∈ S, w i*tone (g i) (x : ZMod p))))).trans ?_
  simp [ZMod.card];omega
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {p : ℕ} [Fact p.Prime] {κ : Type} [Fintype κ] [DecidableEq κ]

def color (ω : κ → ZMod p) (g : κ → ℤ) := ∏ i, tone (g i) (ω i)

omit [DecidableEq κ] in
lemma color_paint (ω : κ → ZMod p) (g : κ → ℤ) :
    color ω g = paint (fun i => angle (ω i)) g := by
  simp only [color,paint,tone_angle,phase,← Complex.exp_sum,ofReal_sum,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  push_cast
  ring

lemma color_change (ω : κ → ZMod p) (g : κ → ℤ) (i : κ) (x : ZMod p) :
    color (ω+(Pi.single i x : κ → ZMod p)) g = color ω g * tone (g i) x := by
  simp only [color,Pi.add_apply,tone_add,prod_mul_distrib]
  have he : ∏ j, tone (g j) ((Pi.single i x : κ → ZMod p) j) = tone (g i) x := by
    rw [prod_eq_single i]
    · rw [Pi.single_eq_same]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,tone,mul_zero,AddChar.map_zero_eq_one]
    · simp
  rw [he]

lemma average_translate (F : (κ → ZMod p) → ℕ) (i : κ) :
    ∑ ω, ∑ x : ZMod p, F (ω+(Pi.single i x : κ → ZMod p)) = p * ∑ ω, F ω := by
  rw [sum_comm]
  have hh (x : ZMod p) : ∑ ω, F (ω+(Pi.single i x : κ → ZMod p)) = ∑ ω, F ω :=
    Equiv.sum_comp (Equiv.addRight _) F
  simp_rw [hh]
  rw [sum_const,card_univ,ZMod.card,smul_eq_mul]
end

/- Averaged cost of a coordinate restriction -/

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {p d J : ℕ} [Fact p.Prime] {κ : Type} [Fintype κ] [DecidableEq κ]
variable {S : Finset ℕ} {g : Spectrum κ}

def evalGrid (S : Finset ℕ) (g : Spectrum κ) (w : ℕ → ℂ) (ω : κ → ZMod p) :=
  ∑ r ∈ S, w r * color ω (g r)

def totalRisk (p : ℕ) [Fact p.Prime] (d J : ℕ) (S : Finset ℕ) (g : Spectrum κ)
    (w : ℕ → ℂ) (X : (κ → ZMod p) → ℝ) :=
  ∑ ω : κ → ZMod p, riskCost d J (X ω) ‖evalGrid S g w ω‖

def rowFiber (S : Finset ℕ) (g : Spectrum κ) (i : κ) (r : ℤ) :=
  S.filter (fun n => g n i = r)

lemma risk_step (w : ℕ → ℂ) (X : (κ → ZMod p) → ℝ) (i : κ) (r : ℤ)
    (hx : ∀ ω x, X (ω+(Pi.single i x : κ → ZMod p)) = X ω)
    (hg : (S.image (fun n => g n i)).card ≤ d)
    (hi : Set.InjOn (fun a : ℤ => (a:ZMod p)) (S.image (fun n => g n i)))
    (hp : enough p d J) :
    totalRisk p d J S g w X ≤ 12 * totalRisk p d J (rowFiber S g i r) g w X := by
  let T := rowFiber S g i r
  let F := fun ω : κ → ZMod p => riskCost d J (X ω) ‖evalGrid S g w ω‖
  let G := fun ω : κ → ZMod p => riskCost d J (X ω) ‖evalGrid T g w ω‖
  have hh (ω : κ → ZMod p) :
      ∑ x : ZMod p, F (ω+(Pi.single i x : κ → ZMod p)) ≤ G ω*(12*p) := by
    have hu := sum_riskCost_coeff (fun n => w n*color ω (g n)) r hg hi hp
    refine le_trans ?_ (Nat.mul_le_mul_left (G ω) hu)
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have he : evalGrid S g w (ω+(Pi.single i x : κ → ZMod p)) =
        ∑ n ∈ S, w n*color ω (g n)*tone (g n i) x := by
      simp only [evalGrid,color_change,mul_assoc]
    unfold F
    rw [he,hx]
    exact riskCost_trans d J (X ω) ‖evalGrid T g w ω‖ _
  have hsum := sum_le_sum (s := univ) (fun ω _ => hh ω)
  rw [average_translate,← sum_mul] at hsum
  apply Nat.le_of_mul_le_mul_left _ (Fact.out : p.Prime).pos
  refine hsum.trans_eq ?_
  change (∑ ω, G ω)*(12*p) = p*(12*∑ ω, G ω)
  ring
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {p d J : ℕ} [Fact p.Prime] {κ : Type} [Fintype κ] [DecidableEq κ]
variable {S : Finset ℕ} {g : Spectrum κ}

def sectionOf (S : Finset ℕ) (g : Spectrum κ) (T : Finset κ) (b : κ → ℤ) :=
  S.filter (fun n => ∀ i ∈ T, g n i = b i)

lemma section_insert (i : κ) (T : Finset κ) (b : κ → ℤ) :
    sectionOf S g (insert i T) b = sectionOf (rowFiber S g i (b i)) g T b := by
  ext n
  simp only [sectionOf,rowFiber,mem_filter,forall_mem_insert,and_assoc]

lemma risk_many (w : ℕ → ℂ) (X : (κ → ZMod p) → ℝ) (T : Finset κ) (b : κ → ℤ)
    (hx : ∀ i ∈ T, ∀ ω x, X (ω+(Pi.single i x : κ → ZMod p)) = X ω)
    (hg : ∀ i, (S.image (fun n => g n i)).card ≤ d)
    (hi : ∀ i, Set.InjOn (fun a : ℤ => (a:ZMod p)) (S.image (fun n => g n i)))
    (hp : enough p d J) :
    totalRisk p d J S g w X ≤ 12^T.card * totalRisk p d J (sectionOf S g T b) g w X := by
  induction T using Finset.induction_on generalizing S with
  | empty => simp [sectionOf]
  | @insert i T h ih =>
    rw [section_insert,card_insert_of_notMem h,pow_succ',mul_assoc]
    refine (risk_step w X i (b i) (hx i (mem_insert_self _ _)) (hg i) (hi i) hp).trans ?_
    have he : rowFiber S g i (b i) ⊆ S := filter_subset _ _
    apply Nat.mul_le_mul_left
    exact ih (fun j hj => hx j (mem_insert_of_mem hj))
      (fun j => (card_le_card (image_mono (fun n => g n j) he)).trans (hg j))
      (fun j => (hi j).mono (show (rowFiber S g i (b i)).image (fun n => g n j) ⊆ S.image (fun n => g n j) from image_mono _ he))

lemma risk_face (w : ℕ → ℂ) (T : Finset κ) (b : κ → ℤ)
    (hg : ∀ i, (S.image (fun n => g n i)).card ≤ d)
    (hi : ∀ i, Set.InjOn (fun a : ℤ => (a:ZMod p)) (S.image (fun n => g n i)))
    (hp : enough p d J) :
    totalRisk p d J S g w (fun ω => ‖evalGrid (sectionOf S g T b) g w ω‖) ≤
      12^T.card * Fintype.card (κ → ZMod p) := by
  let U := sectionOf S g T b
  let X := fun ω : κ → ZMod p => ‖evalGrid U g w ω‖
  have hx (i : κ) (hi : i ∈ T) (ω : κ → ZMod p) (x : ZMod p) :
      X (ω+(Pi.single i x : κ → ZMod p)) = X ω := by
    have he : evalGrid U g w (ω+(Pi.single i x : κ → ZMod p)) =
        evalGrid U g w ω * tone (b i) x := by
      rw [evalGrid,evalGrid,sum_mul]
      refine sum_congr rfl fun n hn => ?_
      rw [color_change,(mem_filter.mp hn).2 i hi,mul_assoc]
    unfold X
    rw [he,norm_mul,tone_norm,mul_one]
  refine (risk_many w X T b hx hg hi hp).trans (Nat.mul_le_mul_left _ ?_)
  exact (sum_le_sum (s := univ) (fun ω _ => riskCost_one
    (d := d) (J := J) (le_refl (X ω)))).trans_eq (by simp)
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma pick_modulus (S : Finset ℕ) (g : ι → Spectrum κ) (d J : ℕ) :
    ∃ p : ℕ, Nat.Prime p ∧ enough p d J ∧ ∀ i j,
      Set.InjOn (fun a : ℤ => (a:ZMod p)) (S.image (fun n => g i n j)) := by
  let L := univ.sup (fun i : ι => univ.sup (fun j : κ => S.sup (fun n => (g i n j).natAbs)))
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (max ((8*4^J)^lossDeg d) (2*L+1))
  refine ⟨p,hpr,(le_max_left _ _).trans hp,?_⟩
  have hh (i : ι) (j : κ) (x : ℤ) (hx : x ∈ S.image (fun n => g i n j)) : x.natAbs ≤ L := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    exact le_trans (le_sup (f := fun n => (g i n j).natAbs) hn)
      (le_trans (le_sup (f := fun j => S.sup (fun n => (g i n j).natAbs)) (mem_univ j))
        (le_sup (f := fun i => univ.sup (fun j => S.sup (fun n => (g i n j).natAbs))) (mem_univ i)))
  intro i j x hx y hy he
  change (x:ZMod p) = (y:ZMod p) at he
  have hd : (p:ℤ) ∣ x-y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub,he,sub_self])
  have ht := (le_max_right _ (2*L+1)).trans hp
  have h1 := hh i j x hx
  have h2 := hh i j y hy
  by_contra hne
  have h3 := Nat.le_of_dvd (show 0 < (x-y).natAbs from Int.natAbs_pos.mpr (sub_ne_zero.mpr hne))
    (Int.natAbs_dvd_natAbs.mpr hd)
  omega
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
variable {p d J : ℕ} [Fact p.Prime] {S : Finset ℕ} {g : ι → Spectrum κ}

def queryCost (T : ι → Finset κ) : ℕ := ∑ i, 12^(T i).card

lemma joint_face_grid (T : ι → Finset κ) (w : ι → ℕ → ℂ) (b : ι → κ → ℤ)
    (hg : ∀ i j, (S.image (fun n => g i n j)).card ≤ d)
    (hi : ∀ i j, Set.InjOn (fun a : ℤ => (a:ZMod p)) (S.image (fun n => g i n j)))
    (hp : enough p d J) (hj : queryCost T < 2^J) :
    ∃ ω : κ → ZMod p, ∀ i, ‖evalGrid (sectionOf S (g i) (T i) (b i)) (g i) (w i) ω‖ ≤
      ‖evalGrid S (g i) (w i) ω‖*(queryCost T:ℝ)^(2*lossDeg d) := by
  let R := fun i ω => riskCost d J ‖evalGrid (sectionOf S (g i) (T i) (b i)) (g i) (w i)
    (ω : κ → ZMod p)‖ ‖evalGrid S (g i) (w i) ω‖
  have hh : ∑ ω, ∑ i, R i ω ≤ ∑ _ω : κ → ZMod p, queryCost T := by
    rw [sum_comm]
    refine (sum_le_sum (s := univ) (fun i _ => risk_face (w i) (T i) (b i)
      (hg i) (hi i) hp)).trans_eq ?_
    rw [← sum_mul,sum_const,card_univ,smul_eq_mul,mul_comm]
    rfl
  obtain ⟨ω,_,hω⟩ := exists_le_of_sum_le univ_nonempty hh
  refine ⟨ω,fun i => ?_⟩
  have hu : R i ω ≤ queryCost T := (single_le_sum (f := fun i => R i ω)
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hω
  have he : R i ω < 2^J := hu.trans_lt hj
  have ha := (riskCost_spec d J ‖evalGrid (sectionOf S (g i) (T i) (b i)) (g i) (w i) ω‖
    ‖evalGrid S (g i) (w i) ω‖).2.resolve_left he.not_ge
  exact ha.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Nat.cast_le.mpr hu) _) (norm_nonneg _))

def painted (S : Finset ℕ) (g : Spectrum κ) (w : ℕ → ℂ) (θ : κ → ℝ) :=
  ∑ n ∈ S, w n * paint θ (g n)

lemma joint_face (T : ι → Finset κ) (w : ι → ℕ → ℂ) (b : ι → κ → ℤ)
    (hg : ∀ i j, (S.image (fun n => g i n j)).card ≤ d) :
    ∃ θ : κ → ℝ, ∀ i, ‖painted (sectionOf S (g i) (T i) (b i)) (g i) (w i) θ‖ ≤
      ‖painted S (g i) (w i) θ‖*(queryCost T:ℝ)^(2*lossDeg d) := by
  obtain ⟨p,hp,he,hi⟩ := pick_modulus S g d (queryCost T)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨ω,hω⟩ := joint_face_grid T w b hg hi he Nat.lt_two_pow_self
  exact ⟨fun i => angle (ω i),fun i => by simpa only [evalGrid,color_paint,painted] using hω i⟩
end

/- A rank bound for pairwise twists -/

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}

abbrev RowSet (N : ℕ) := Fin (N^2+1)

def compareTwist (χ v w : ℕ → ℂ) (i : ℕ) := χ i * v i * conj (w i)

lemma twisted_W_diag {χ v : ℕ → ℂ} (hv : ∀ i, ‖v i‖ = 1) :
    compareTwist χ v v = χ := by
  funext i
  rw [compareTwist,mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hv,one_pow,ofReal_one,mul_one]

lemma frame_bound {χ : ℕ → ℂ} {V : RowSet N → ℕ → ℂ} {x B : ℝ} (_hb : 0 ≤ B)
    (hv : ∀ i n, ‖V i n‖ = 1)
    (he : ∀ i j, Controlled (compareTwist χ (V i) (V j)) 6)
    (hu : ∀ i j, i ≠ j → ‖W N a c (compareTwist χ (V i) (V j)) x 0‖ ≤ B) :
    ‖W N a c χ x 0‖ ≤ (N:ℝ)^2*B := by
  let U : Matrix (RowSet N) ↥(pairs N) ℂ := Matrix.of fun i p =>
    coeff a c (((x-0:ℝ):ℂ)*I) p.val *
      (charAt 0 (p.val.1*p.val.2) * (χ (p.val.1*p.val.2) * V i (p.val.1*p.val.2)))
  let Z : Matrix ↥(pairs N) (RowSet N) ℂ := Matrix.of fun p j =>
    conj (V j (p.val.1*p.val.2))
  have hz (i j : RowSet N) : (U*Z) i j = W N a c (compareTwist χ (V i) (V j)) x 0 := by
    rw [Matrix.mul_apply,W_sum (he i j)]
    conv_rhs => rw [← sum_attach]
    refine sum_congr rfl fun p _ => ?_
    simp only [U,Z,Matrix.of_apply,compareTwist,mul_assoc]
  by_contra! h
  have hh : (U*Z).det ≠ 0 := by
    apply det_ne_zero_of_sum_row_lt_diag
    intro i
    rw [hz,twisted_W_diag (hv i)]
    refine lt_of_le_of_lt ?_ h
    calc
      _ ≤ ∑ _j ∈ univ.erase i, B := by
        refine sum_le_sum fun j hj => ?_
        rw [hz]
        exact hu i j (mem_erase.mp hj).1.symm
      _ = _ := by simp [RowSet,card_erase_of_mem,nsmul_eq_mul]
  have hr := Matrix.rank_of_det_ne_zero hh
  have hl := (Matrix.rank_mul_le_left U Z).trans (Matrix.rank_le_card_width U)
  rw [hr,Fintype.card_coe] at hl
  simp [RowSet,pairs,card_product,Nat.card_Icc,pow_two] at hl
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {k : ℕ} {f : Fin k → ℕ → ℤ} {χ : ℕ → ℂ}

def amplitude (a : ℕ → ℝ) (χ : ℕ → ℂ) (t : ℝ) (i : ℕ) :=
  (a i:ℂ) * charAt t i * χ i

lemma wave_live (ha : Prob N a) (χ : ℕ → ℂ) (t : ℝ) :
    waveC N a χ t = ∑ n ∈ live N a, amplitude a χ t n := by
  symm
  apply sum_subset (filter_subset _ _)
  intro n hn he
  have hh : ¬ 0 < a n := fun h => he (mem_filter.mpr ⟨hn,h⟩)
  simp [amplitude,le_antisymm (le_of_not_gt hh) (ha.1 n hn)]

lemma wave_piece (a : ℕ → ℝ) (χ : ℕ → ℂ) (t : ℝ) {H : Finset ℕ} (hh : H ⊆ Icc 1 N) :
    waveC N (layer a (membership H) 1) χ t = ∑ n ∈ H, amplitude a χ t n := by
  have he : (Icc 1 N).filter (fun n => n ∈ H) = H := by
    ext n;exact mem_filter.trans (and_iff_right_of_imp (fun hn => hh hn))
  refine Eq.trans ?_ (congrArg (fun F : Finset ℕ => ∑ n ∈ F, amplitude a χ t n) he)
  rw [waveC,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [piece_val,amplitude]
  split <;> simp

abbrev TestIndex (N n : ℕ) := {u : RowSet N × RowSet N // u.1 ≠ u.2} × Fin (n+1)

lemma test_count (hN : 2 ≤ N) {n : ℕ} (hn : (n:ℝ) ≤ 4*(N:ℝ)^2) :
    Fintype.card (TestIndex N n) ≤ N^12 := by
  have h1 : n ≤ 4*N^2 := by exact_mod_cast hn
  have h2 : N^2+1 ≤ N^3 := by
    have hh := Nat.mul_le_mul_left (N^2) hN
    rw [pow_succ N 2];have : 1 ≤ N^2 := one_le_pow₀ (by omega)
    omega
  have h3 : n+1 ≤ N^6 := by
    have hh := Nat.pow_le_pow_left hN 4
    have ht := Nat.mul_le_mul_left (N^2) hh
    rw [show (6:ℕ) = 2+4 by decide,pow_add]
    have : 1 ≤ N^2 := one_le_pow₀ (by omega)
    omega
  rw [show N^12 = (N^3*N^3)*N^6 by ring]
  rw [Fintype.card_prod,Fintype.card_fin]
  refine Nat.mul_le_mul ((Fintype.card_subtype_le _).trans ?_) h3
  rw [Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_le_mul h2 h2
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {k D : ℕ} {f : Fin k → ℕ → ℤ} {χ : ℕ → ℂ}
variable {α : Type} [Fintype α] [DecidableEq α]

def contrast (u v : α) (p : Fin k → ℤ) (i : α × Fin k) : ℤ :=
  (if i.1 = u then p i.2 else 0) - (if i.1 = v then p i.2 else 0)

omit [Fintype α] in
lemma contrast_inj {u v : α} (hu : u ≠ v) : Function.Injective (contrast (k := k) u v) := by
  intro p q hh
  funext i
  have he := congrFun hh (u,i)
  simpa [contrast,hu] using he

def signRow (θ : α × Fin k → ℝ) (u : α) := fun i : Fin k => θ (u,i)

lemma paint_contrast (θ : α × Fin k → ℝ) (u v : α) (p : Fin k → ℤ) :
    paint θ (contrast u v p) = paint (signRow θ u) p * conj (paint (signRow θ v) p) := by
  have he : ∑ i, θ i*(contrast u v p i:ℝ) =
      (∑ j, signRow θ u j*(p j:ℝ)) - ∑ j, signRow θ v j*(p j:ℝ) := by
    rw [Fintype.sum_prod_type_right,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp [contrast,signRow,mul_sub,sum_sub_distrib]
  rw [paint,he,ofReal_sub,mul_sub,sub_eq_add_neg,Complex.exp_add]
  simp only [paint,← Complex.exp_conj,map_mul,conj_I,conj_ofReal,neg_mul]

omit [Fintype α] in
lemma contrast_range {S : Finset ℕ} (hf : CoordLaw D S f) (u v : α) (j : α × Fin k) :
    (S.image (fun i => contrast u v (fun t => f t i) j)).card ≤ D := by
  let g := fun t : ℤ => (if j.1 = u then t else 0)-(if j.1 = v then t else 0)
  have he : S.image (fun i => contrast u v (fun t => f t i) j) = (S.image (f j.2)).image g := by
    rw [image_image];rfl
  rw [he]
  exact card_image_le.trans (hf _).2

lemma dye_control {S : Finset ℕ} (hf : CoordLaw D S f) (hχ : Controlled χ 6)
    (θ φ : Fin k → ℝ) : Controlled (compareTwist χ (dye θ f) (dye φ f)) 6 := by
  constructor
  · intro i j hi hj
    simp only [compareTwist,hχ.mul hi hj,dye_mul hf _ hi hj,map_mul]
    ring
  · intro i hi
    rw [compareTwist,norm_mul,norm_mul,norm_conj,dye,dye,paint_norm,paint_norm,mul_one,mul_one]
    exact hχ.bound hi
end

/- Simultaneous control of the selected fibre -/

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev Query (κ : Type) := Finset κ × (κ → ℤ)

def queried (S : Finset ℕ) (g : Spectrum κ) (q : Query κ) :=
  sectionOf S g q.1 q.2

def Certified (S : Finset ℕ) (g : Spectrum κ) (b : κ → ℤ) (M : ℕ) :=
  ∃ Q : Finset (Query κ), (∑ q ∈ Q, (12:ℕ)^q.1.card) ≤ M ∧
    ∀ a : ℕ → ℂ, ∃ q ∈ Q,
      ‖∑ n ∈ S.filter (fun n => g n = b), a n‖ ≤ (M:ℝ)*‖∑ n ∈ queried S g q, a n‖

lemma certify_all {M : ℕ} (S : Finset ℕ) (g : Spectrum κ) (b : κ → ℤ)
    (hm : 12^Fintype.card κ ≤ M) : Certified S g b M := by
  let q := ((univ:Finset κ),b)
  refine ⟨{q},by simpa [q] using hm, fun a => ⟨q,mem_singleton_self _,?_⟩⟩
  have he : queried S g q = S.filter (fun n => g n = b) := by
    ext n
    simp [q,queried,sectionOf,funext_iff]
  rw [he]
  have h1 : 1 ≤ M := (one_le_pow₀ (by decide : (1:ℕ) ≤ 12)).trans hm
  exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast h1)

omit [DecidableEq κ] in
lemma paint_target (S : Finset ℕ) (g : Spectrum κ) (w : ℕ → ℂ) (b : κ → ℤ) (θ : κ → ℝ) :
    ‖∑ n ∈ S.filter (fun n => g n = b), w n * paint θ (g n)‖ =
      ‖∑ n ∈ S.filter (fun n => g n = b), w n‖ := by
  have hh : ∑ n ∈ S.filter (fun n => g n = b), w n * paint θ (g n) =
      (∑ n ∈ S.filter (fun n => g n = b), w n)*paint θ b := by
    rw [sum_mul]
    exact sum_congr rfl fun n hn => by rw [(mem_filter.mp hn).2]
  rw [hh,norm_mul,paint_norm,mul_one]
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}

def isolationExp (D C m : ℕ) := (12+C)*(2*lossDeg D)+C+m
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}

lemma joint_of_certified {D C m : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (S : Finset ℕ) (g : ι → Spectrum κ) (w : ι → ℕ → ℂ) (b : ι → κ → ℤ)
    (hh : ∀ i, Certified S (g i) (b i) (N^C)) (hi : Fintype.card ι ≤ N^12)
    (hg : ∀ i j, (S.image (fun n => g i n j)).card ≤ D)
    (T : ι → Finset ℕ) (ht : ∀ i n, n ∈ T i ↔ n ∈ S ∧ g i n = b i)
    (hb : ∀ i, 1 ≤ ‖∑ n ∈ T i, w i n‖*(N:ℝ)^m) :
    ∃ θ : κ → ℝ, ∀ i, 1 ≤ ‖∑ n ∈ S, w i n * paint θ (g i n)‖*(N:ℝ)^(isolationExp D C m) := by
  have hb' (i : ι) : 1 ≤ ‖∑ n ∈ S.filter (fun n => g i n = b i), w i n‖*(N:ℝ)^m := by
    have he : S.filter (fun n => g i n = b i) = T i := by ext n;rw [ht,mem_filter]
    rw [he]
    exact hb i
  unfold Certified at hh
  choose Q hq hu using hh
  let I := Σ i : ι, ↥(Q i)
  let T := fun i : I => i.2.val.1
  let u := fun i : I => i.2.val.2
  have he : queryCost T ≤ N^(12+C) := by
    unfold queryCost
    rw [Fintype.sum_sigma,pow_add]
    refine le_trans (b := ∑ _i : ι, N^C) (sum_le_sum ?_) ?_
    · intro i _
      exact (sum_attach (Q i) (fun q => (12:ℕ)^q.1.card)).trans_le (hq i)
    · rw [sum_const,card_univ,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hi
  obtain ⟨θ,hθ⟩ := joint_face (S := S) (d := D) (g := fun i : I => g i.1)
    T (fun i => w i.1) u (fun i => hg i.1)
  refine ⟨θ,fun i => ?_⟩
  obtain ⟨q,hqi,hq'⟩ := hu i (fun n => w i n * paint θ (g i n))
  rw [paint_target] at hq'
  have hc : ‖painted (queried S (g i) q) (g i) (w i) θ‖ ≤
      ‖painted S (g i) (w i) θ‖*((N:ℝ)^(12+C))^(2*lossDeg D) :=
    (hθ ⟨i,⟨q,hqi⟩⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by positivity) (by exact_mod_cast he) _) (norm_nonneg _))
  have hl := hq'.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  refine (hb' i).trans ((mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (N:ℝ)^m)).trans_eq ?_)
  rw [isolationExp,pow_add (N:ℝ) _ m,pow_add (N:ℝ) ((12+C)*(2*lossDeg D)) C,pow_mul (N:ℝ) (12+C),Nat.cast_pow]
  unfold painted
  ring
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {α : Type} [Fintype α] [DecidableEq α] {u v : α} {k M : ℕ}
variable {S : Finset ℕ} {g : Spectrum (Fin k)} {b : Fin k → ℤ}

def liftTag (u v : α) (q : Query (Fin k)) : Query (α × Fin k) :=
  (q.1.image (Prod.mk u),contrast u v q.2)

lemma Certified.lift (h : Certified S g b M) (hu : u ≠ v) :
    Certified S (fun n => contrast u v (g n)) (contrast u v b) M := by
  obtain ⟨Q,hq,hw⟩ := h
  refine ⟨Q.image (liftTag u v),?_,fun a => ?_⟩
  · have hinj : Function.Injective (liftTag (k := k) u v) := by
      intro q r he
      apply Prod.ext
      · have ht : q.1.image (Prod.mk u) = r.1.image (Prod.mk u) := congrArg Prod.fst he
        ext j
        have hh := congrArg (fun T => (u,j) ∈ T) ht
        simpa using hh
      · exact contrast_inj hu (congrArg Prod.snd he)
    rw [sum_image hinj.injOn]
    exact (sum_le_sum (fun q _ => Nat.pow_le_pow_right (by decide : 0 < 12)
      (show (liftTag u v q).1.card ≤ q.1.card from card_image_le))).trans hq
  · obtain ⟨q,hq',he⟩ := hw a
    refine ⟨_,mem_image_of_mem _ hq',?_⟩
    have hu' : queried S (fun n => contrast u v (g n)) (liftTag u v q) = queried S g q := by
      ext n
      simp [queried,sectionOf,liftTag,contrast,hu]
    rw [hu']
    simpa only [(contrast_inj hu).eq_iff] using he
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {D k m C : ℕ} {f : Fin k → ℕ → ℤ} {χ : ℕ → ℂ} {b' : Fin k → ℤ}

def certLayer (N C : ℕ) (a : ℕ → ℝ) (f : Fin k → ℕ → ℤ) (b' : Fin k → ℤ) :=
  Certified (live N a) (fun n i => f i n) b' (N^C)

lemma certLayer.frame (hj : certLayer N C a f b') (hN : 2 ≤ N) (ha : Prob N a)
    (hχ : Controlled χ 6) (hf : CoordLaw D (live N a) f)
    {d : ℝ} {n : ℕ} (hn : (n:ℝ) ≤ 4*(N:ℝ)^2)
    (hl : ∀ i ≤ n, 1 ≤ ‖waveC N (layer a (membership (fiberSet (live N a) f b')) 1) χ
      (i*d)‖ * (N:ℝ)^m) :
    ∃ V : RowSet N → ℕ → ℂ, (∀ i t, ‖V i t‖ = 1) ∧
      (∀ i j, Controlled (compareTwist χ (V i) (V j)) 6) ∧
      ∀ i j, i ≠ j → ∀ t ≤ n,
        1 ≤ ‖waveC N a (compareTwist χ (V i) (V j)) (t*d)‖*(N:ℝ)^(isolationExp D C m) := by
  let g := fun i : TestIndex N n => fun r : ℕ =>
    contrast i.1.val.1 i.1.val.2 (fun t => f t r)
  let w := fun i : TestIndex N n => amplitude a χ (i.2.val*d)
  let b := fun i : TestIndex N n => contrast i.1.val.1 i.1.val.2 b'
  let T := fun _i : TestIndex N n => fiberSet (live N a) f b'
  have ht (i : TestIndex N n) (r : ℕ) : r ∈ T i ↔ r ∈ live N a ∧ g i r = b i := by
    simp only [T,mem_filter,fiberSet,g,b,(contrast_inj i.1.property).eq_iff,funext_iff]
  have hb (i : TestIndex N n) : 1 ≤ ‖∑ r ∈ T i, w i r‖ * (N:ℝ)^m := by
    unfold w T
    rw [← wave_piece a χ (i.2.val*d) (fiber_sub N a f b')]
    exact hl i.2.val (Nat.le_of_lt_succ i.2.isLt)
  obtain ⟨θ,hθ⟩ := joint_of_certified (C := C) (D := D) (m := m) (κ := RowSet N × Fin k) (ι := TestIndex N n) (live N a) g w b
    (fun i => Certified.lift hj i.1.property) (test_count hN hn)
    (fun i j => contrast_range hf i.1.val.1 i.1.val.2 j) T ht hb
  refine ⟨fun i => dye (signRow θ i) f,fun i t => paint_norm _ _,
    fun i j => dye_control hf hχ _ _,?_⟩
  intro i j hij t ht
  let e : TestIndex N n := (⟨(i,j),hij⟩,⟨t,Nat.lt_succ_of_le ht⟩)
  rw [wave_live ha]
  refine (hθ e).trans_eq ?_
  congr 2
  apply sum_congr rfl
  intro r _
  simp only [w,g,e,paint_contrast,amplitude,compareTwist,dye,mul_assoc]
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {k D m C : ℕ} {f : Fin k → ℕ → ℤ} {u : Fin k → ℤ}

def walkCost (D C m : ℕ) := 2+(4*6+2*isolationExp D C m+7)

lemma certLayer.walk (hj : certLayer N C a f u)
    {χ : ℕ → ℂ} {B : ℝ} {d x : ℝ} {n : ℕ} (hb : 0 ≤ B)
    (hN : 2 ≤ N) (ha : Prob N a) (h : Band N a c 32 B) (hχ : Controlled χ 6)
    (hf : CoordLaw D (live N a) f) (hd : |d| ≤ 32) (hn : (n:ℝ) ≤ 4*(N:ℝ)^2)
    (hx : |x - n*d| ≤ 32)
    (hl : ∀ i ≤ n, 1 ≤ ‖waveC N (layer a (membership (fiberSet (live N a) f u)) 1) χ (i*d)‖ * (N:ℝ)^m) :
    ‖W N a c χ x 0‖ ≤ (N:ℝ)^(walkCost D C m) * B := by
  unfold walkCost
  obtain ⟨V,hv,he,hu⟩ := hj.frame hN ha hχ hf hn hl
  rw [pow_add,mul_assoc]
  exact frame_bound (by positivity) hv he
    (fun i j hij => h.walkC hb hN ha (he i j) hd hn hx (hu i j hij))
end

/- Localizing the coordinates to a set of primes -/

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {k D : ℕ} {S : Finset ℕ} {f : Fin k → ℕ → ℤ} {u : Fin k → ℤ}

def reducedRow (T : Finset (Fin k)) (i : Fin T.card) := (T.equivFin.symm i).val

def separates (P : Finset ℕ) (f : Fin k → ℕ → ℤ) (T : Finset (Fin k)) :=
  ∀ x y : ℕ, 0 < x → 0 < y → x.primeFactors ⊆ P → y.primeFactors ⊆ P →
    (∀ i ∈ T, f i x = f i y) → ∀ i, f i x = f i y

lemma reduced_eq {P : Finset ℕ} {T : Finset (Fin k)} {h : ℕ}
    (hs : S ⊆ Icc 1 N) (hh : h ∈ fiberSet S f u) (hp : h.primeFactors ⊆ P)
    (ht : separates P f T) {n : ℕ} (hn : n.primeFactors ⊆ P) :
    n ∈ fiberSet S (fun i => f (reducedRow T i)) (fun i => u (reducedRow T i)) ↔
      n ∈ fiberSet S f u := by
  obtain ⟨hh,he⟩ := mem_filter.mp hh
  simp only [fiberSet,mem_filter]
  constructor
  · rintro ⟨hns,hf⟩
    refine ⟨hns,fun j => ?_⟩
    have hu (i : Fin k) (hi : i ∈ T) : f i n = u i := by
      simpa [reducedRow] using hf (T.equivFin ⟨i,hi⟩)
    exact (ht n h (mem_Icc.mp (hs hns)).1 (mem_Icc.mp (hs hh)).1 hn hp
      (fun i hi => (hu i hi).trans (he i).symm) j).trans (he j)
  · exact fun ⟨hns,hf⟩ => ⟨hns, fun i => hf _⟩
end

/- A single reference coefficient survives localization -/

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {G H : Finset ℕ} {m q h : ℕ}

lemma choose_anchor (ha : Prob N a) (hh : H ⊆ Icc 1 N)
    (hm : 1 ≤ (∑ i ∈ H, a i)*(N:ℝ)^m) :
    ∃ h ∈ H, 1 ≤ a h*(N:ℝ)^(m+1) := by
  have hn : H.Nonempty := by
    by_contra! h
    norm_num [h] at hm
  obtain ⟨i,hi,hu⟩ := H.exists_max_image a hn
  refine ⟨i,hi,hm.trans ?_⟩
  rw [pow_succ',← mul_assoc,mul_comm (a i)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hc : H.card ≤ N := (card_le_card hh).trans_eq (by simp [Nat.card_Icc])
  refine (sum_le_sum hu).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (ha.1 i (hh hi))

def sifted (P H : Finset ℕ) := H.filter (fun n => n.primeFactors ⊆ P)

lemma sifted_sub (P H : Finset ℕ) : sifted P H ⊆ H := filter_subset _ _

lemma sifted_circle (hN : 2 ≤ N) (ha : Prob N a) (hh : H ⊆ Icc 1 N) (hg : G ⊆ H)
    (hq : 0 < q) (hf : FlatTwo N (layer a (membership G) 1) q)
    (hh' : h ∈ H) (hm : 1 ≤ a h*(N:ℝ)^m)
    (ht : (∑ i ∈ H \ G, a i) ≤ (N:ℝ)^(-((m+110:ℕ):ℝ)))
    (P : Finset ℕ) (hp : h.primeFactors ⊆ P) :
    ∃ p : ℕ, Nat.Prime p ∧ ∃ l : ℝ, 1/2 ≤ l ∧
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ 2 ∧ ∀ z : ℂ, ‖z‖ = r →
      ∀ t : ℝ, phase l t = 1 → 1 ≤ ‖line N (layer a (membership (sifted P H)) 1) p t z‖ * (N:ℝ)^(m+103) := by
  have hs : sifted P H ⊆ Icc 1 N := (sifted_sub _ _).trans hh
  have he : sifted P G ⊆ sifted P H := filter_subset_filter _ hg
  refine piece_circle (m := m) hN ha hs he hq ?_ ?_ ?_
  · obtain ⟨r,s,hu⟩ := hf
    refine ⟨r,s,fun n hn hne => hu n hn ?_⟩
    rw [piece_val] at hne ⊢
    by_cases hng : n ∈ sifted P G
    · rw [ite_eq_left hng] at hne
      rwa [ite_eq_left (sifted_sub P G hng)]
    · simp [hng] at hne
  · exact hm.trans (mul_le_mul_of_nonneg_right
      (single_le_sum (f := a) (fun n hn => ha.1 n (hs hn)) (mem_filter.mpr ⟨hh',hp⟩ : h ∈ sifted P H)) (by positivity))
  · refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => ha.1 i (hh (mem_sdiff.mp hi).1))) ht
    intro i hi
    obtain ⟨hi,hg'⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨sifted_sub P H hi,fun h => hg' (mem_filter.mpr ⟨h,(mem_filter.mp hi).2⟩)⟩
end

/- The multiplicative weight supported on the selected primes -/

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}

def sieveChar (P : Finset ℕ) (p : ℕ) (z : ℂ) (i : ℕ) :=
  if i.primeFactors ⊆ P then scaleChar p z i else 0
variable {P : Finset ℕ} {p i j m : ℕ} {r : ℝ}

lemma sieve_ctrl (hp : Nat.Prime p) (hz : ‖z‖ ≤ 20) :
    Controlled (sieveChar P p z) 6 := by
  constructor
  · intro i j hi hj
    simp only [sieveChar,Nat.primeFactors_mul hi.ne' hj.ne',union_subset_iff,scaleChar_mul hi hj]
    by_cases h : i.primeFactors ⊆ P <;> by_cases k : j.primeFactors ⊆ P <;> simp [h,k]
  · intro i hi
    unfold sieveChar
    split
    · exact scaleChar_bound hp hz hi
    · rw [norm_zero]; positivity

lemma sieve_one (p : ℕ) (hr : 1 ≤ r) (hi : i.primeFactors ⊆ P) :
    1 ≤ ‖sieveChar P p (r:ℂ) i‖ := by
  rw [sieveChar,ite_eq_left hi,scaleChar,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith : 0 ≤ r)]
  exact one_le_pow₀ hr

lemma sieve_zero (ha : Prob N a) (p : ℕ) (hr : 1 ≤ r) (hi : i ∈ Icc 1 N)
    (hu : i.primeFactors ⊆ P) : a i ≤ ‖waveC N a (sieveChar P p (r:ℂ)) 0‖ := by
  let w := fun n : ℕ => if n.primeFactors ⊆ P then r^n.factorization p else (0:ℝ)
  have he : waveC N a (sieveChar P p (r:ℂ)) 0 = (↑(∑ n ∈ Icc 1 N, a n * w n : ℝ):ℂ) := by
    rw [waveC,ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n.primeFactors ⊆ P <;> simp [w,sieveChar,h,scaleChar,charAt,phase]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans ?_ (le_abs_self _)
  have hr' : 0 ≤ r := by linarith
  refine le_trans ?_ (single_le_sum (f := fun n => a n * w n)
    (fun n hn => mul_nonneg (ha.1 n hn) (by unfold w; split <;> positivity)) hi)
  exact le_mul_of_one_le_right (ha.1 i hi) (by rw [show w i = r^i.factorization p from ite_eq_left hu];exact one_le_pow₀ hr)

lemma sieve_card (hi : i ∈ Icc 1 N) (hj : j ∈ Icc 1 N) :
    12^(i.primeFactors ∪ j.primeFactors).card ≤ N^8 := by
  obtain ⟨il,iu⟩ := mem_Icc.mp hi
  obtain ⟨jl,ju⟩ := mem_Icc.mp hj
  have hh : 2^(i*j).primeFactors.card ≤ N^2 := by
    rw [pow_two]
    refine le_trans ?_ (Nat.mul_le_mul iu ju)
    refine le_trans ?_ (Nat.le_of_dvd (Nat.mul_pos il jl) (Nat.prod_primeFactors_dvd _))
    rw [← prod_const]
    exact prod_le_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)
  rw [← Nat.primeFactors_mul (Nat.ne_of_gt il) (Nat.ne_of_gt jl)]
  refine (Nat.pow_le_pow_left (by decide : 12 ≤ 2^4) _).trans ?_
  rw [← pow_mul,Nat.mul_comm 4,pow_mul,show 8 = 2*4 by decide,pow_mul N]
  exact Nat.pow_le_pow_left hh _
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {k D m h p : ℕ} {f : Fin k → ℕ → ℤ} {u : Fin k → ℤ}
variable {P : Finset ℕ} {T : Finset (Fin k)} {B l r : ℝ}

lemma sifted_wave (hh : h ∈ fiberSet (live N a) f u) (hp : h.primeFactors ⊆ P)
    (ht : separates P f T) (p : ℕ) (z : ℂ) (t : ℝ) :
    waveC N (layer a (membership (fiberSet (live N a) (fun i => f (reducedRow T i))
        (fun i => u (reducedRow T i)))) 1) (sieveChar P p z) t =
    line N (layer a (membership (sifted P (fiberSet (live N a) f u))) 1) p t z := by
  apply sum_congr rfl
  intro i _
  rw [piece_val,piece_val,sieveChar]
  by_cases hi : i.primeFactors ⊆ P
  · have he := reduced_eq (S := live N a) (N := N) (filter_subset _ _) hh hp ht hi
    simp only [sifted,mem_filter,he,hi,and_true,ite_true]
  · simp [hi,sifted]

lemma sifted_bound (hN : 2 ≤ N) (ha : Prob N a) (hf : CoordLaw D (live N a) f)
    (hh : h ∈ fiberSet (live N a) f u) (hP : h.primeFactors ⊆ P)
    (ht : separates P f T) (hk : 12^T.card ≤ N^8) (hp : Nat.Prime p)
    (hl : 1/2 ≤ l) (hr : 1 ≤ r) (hr' : r ≤ 2)
    (hu : ∀ z : ℂ, ‖z‖ = r → ∀ t : ℝ, phase l t = 1 →
      1 ≤ ‖line N (layer a (membership (sifted P (fiberSet (live N a) f u))) 1) p t z‖ * (N:ℝ)^m)
    (hb : 0 ≤ B) (hd : Band N a c 4 B) (hx : |b| ≤ 4*(N:ℝ)^2) :
    ‖W N a c (sieveChar P p (r:ℂ)) b 0‖ ≤ (N:ℝ)^(walkCost D 8 m+122*3) * B := by
  have he : Band N a c 32 ((N:ℝ)^(122*3)*B) := by
    rw [show (32:ℝ) = 2^3*4 by norm_num]
    exact hd.iterate hN ha hb 3
  have hz : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have hw : certLayer N 8 a (fun i => f (reducedRow T i)) (fun i => u (reducedRow T i)) :=
    certify_all _ _ _ (by simpa only [Fintype.card_fin] using hk)
  obtain ⟨d,hz',hd',n,hn,hx'⟩ := freq_oriented hl b
  rw [pow_add,mul_assoc]
  refine hw.walk (D := D) (m := m) (by positivity) hN ha he
    (sieve_ctrl hp (hz.le.trans (hr'.trans (by norm_num))))
    (fun i => hf _) hd' (hn.trans hx) hx' ?_
  intro i _
  rw [sifted_wave hh hP ht]
  exact hu r hz _ (freq_nat hz' i)
end

/- Comparing two coefficients with the same weight -/

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a : ℕ → ℝ}

lemma fit_affine {m R h : ℕ} (hN : 2 ≤ N) (ha : Prob N a)
    (hh : h ∈ Icc 1 N) (hm : 1 ≤ a h*(N:ℝ)^m)
    (hw : ∀ c : ℕ → ℝ, ∀ B : ℝ, 0 ≤ B → Band N a c 4 B →
      ∀ j ∈ Icc 1 N, ∃ χ : ℕ → ℂ,
        1 ≤ ‖χ j‖ ∧ 1 ≤ ‖χ h‖ ∧
        1 ≤ ‖waveC N a χ 0‖*(N:ℝ)^m ∧
        ∀ x : ℝ, |x| ≤ 4*(N:ℝ)^2 →
          ‖W N a c χ x 0‖ ≤ (N:ℝ)^R*B) :
    AffineAt N a (R+m+m+3) := by
  intro c hc B hb hband
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) ≤ N := by positivity
  have ha1 (i : ℕ) (hi : i ∈ Icc 1 N) : a i ≤ 1 := by
    calc
      a i ≤ ∑ t ∈ Icc 1 N, a t := single_le_sum (fun t ht => ha.1 t ht) hi
      _ = 1 := ha.2
  have hcross (j : ℕ) (hj : j ∈ Icc 1 N) :
      ‖(a j:ℂ)*(c h:ℂ)-(c j:ℂ)*(a h:ℂ)‖ ≤
        2*((N:ℝ)^R*B)*(N:ℝ)^m := by
    obtain ⟨χ,hjχ,hhχ,hA,hW⟩ := hw c B hb hband j hj
    let A := waveC N a χ 0
    let C := waveC N c χ 0
    have hp (i : ℕ) (hi : i ∈ Icc 1 N) (hχ : 1 ≤ ‖χ i‖) :
        ‖(a i:ℂ)*C-(c i:ℂ)*A‖ ≤ (N:ℝ)^R*B := by
      have he := W_coeff χ 0 hW hi
      rw [norm_mul] at he
      exact (le_mul_of_one_le_right (norm_nonneg _) hχ).trans he
    have heq : ((a j:ℂ)*(c h:ℂ)-(c j:ℂ)*(a h:ℂ))*A =
        (a h:ℂ)*((a j:ℂ)*C-(c j:ℂ)*A) -
          (a j:ℂ)*((a h:ℂ)*C-(c h:ℂ)*A) := by ring
    have ht : ‖(a j:ℂ)*(c h:ℂ)-(c j:ℂ)*(a h:ℂ)‖ * ‖A‖ ≤
        2*((N:ℝ)^R*B) := by
      rw [← norm_mul,heq]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (ha.1 h hh),
        abs_of_nonneg (ha.1 j hj)]
      have hjp := hp j hj hjχ
      have hhp := hp h hh hhχ
      have hjb' : a h * ‖(a j:ℂ)*C-(c j:ℂ)*A‖ ≤ (N:ℝ)^R*B := by
        exact (mul_le_mul_of_nonneg_left hjp (ha.1 h hh)).trans
          (mul_le_of_le_one_left (by positivity) (ha1 h hh))
      have hhb' : a j * ‖(a h:ℂ)*C-(c h:ℂ)*A‖ ≤ (N:ℝ)^R*B := by
        exact (mul_le_mul_of_nonneg_left hhp (ha.1 j hj)).trans
          (mul_le_of_le_one_left (by positivity) (ha1 j hj))
      linarith
    calc
      _ ≤ ‖(a j:ℂ)*(c h:ℂ)-(c j:ℂ)*(a h:ℂ)‖ *
          (‖A‖*(N:ℝ)^m) := le_mul_of_one_le_right (norm_nonneg _) hA
      _ ≤ (2*((N:ℝ)^R*B))*(N:ℝ)^m := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ht (by positivity)
  have hs := sum_le_sum hcross
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hs
  have ht := (normalize_affine ha hc (a h:ℂ) (c h:ℂ)).trans
    (mul_le_mul_of_nonneg_left hs (by norm_num))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ha.1 h hh)] at ht
  have hl : L N a c ≤ 4*(N:ℝ)^(R+m+m+1)*B := by
    calc
      _ ≤ L N a c*(a h*(N:ℝ)^m) := le_mul_of_one_le_right L_nonneg hm
      _ ≤ (2*((N:ℝ)*(2*((N:ℝ)^R*B)*(N:ℝ)^m)))*(N:ℝ)^m := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ht (by positivity)
      _ = _ := by simp only [pow_add,pow_one]; ring
  refine hl.trans ?_
  have hn2 : (4:ℝ) ≤ (N:ℝ)^2 := by nlinarith
  calc
    _ ≤ (N:ℝ)^2 * (N:ℝ)^(R+m+m+1)*B := by gcongr
    _ = _ := by rw [← pow_add]; congr 2; omega
end

/- Extracting a basis of additive coordinates over the rationals -/

section
open Finset
open scoped Classical

private lemma additive_list (g : ℕ → ℤ)
    (hg : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → g (r*s) = g r + g s)
    (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) :
    g L.prod = (L.map g).sum := by
  induction L with
  | nil =>
      simp only [List.prod_nil, List.map_nil, List.sum_nil]
      have h := hg 1 1 (by omega) (by omega)
      simp only [mul_one] at h
      omega
  | cons p L ih =>
      have hp : 0 < p := hL p (by simp)
      have hl : ∀ t ∈ L, 0 < t := fun t ht => hL t (by simp [ht])
      simp only [List.prod_cons, List.map_cons, List.sum_cons]
      rw [hg p L.prod (by omega) (by have := List.prod_pos hl; omega), ih hl]

private def primeEvalAtom (P : Finset ℕ) (p : ℕ) : (↥P → ℚ) →ₗ[ℚ] ℚ :=
  if h : p ∈ P then LinearMap.proj ⟨p,h⟩ else 0

private def primeEval (P : Finset ℕ) (n : ℕ) : (↥P → ℚ) →ₗ[ℚ] ℚ :=
  (n.primeFactorsList.map (primeEvalAtom P)).sum

private lemma primeEval_row (P : Finset ℕ) (g : ℕ → ℤ) (n : ℕ)
    (hn : 0 < n) (hP : n.primeFactors ⊆ P)
    (hg : ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → g (r*s) = g r + g s) :
    primeEval P n (fun p : ↥P => (g p : ℚ)) = (g n : ℚ) := by
  have hl : ∀ p ∈ n.primeFactorsList, p ∈ P := by
    intro p hp
    exact hP (Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp)
  have he (L : List ℕ) (hL : ∀ p ∈ L, p ∈ P) :
      ((L.map (primeEvalAtom P)).sum) (fun p : ↥P => (g p : ℚ)) =
        ((L.map g).sum : ℚ) := by
    induction L with
    | nil => simp
    | cons p L ih =>
        have hp : p ∈ P := hL p (by simp)
        have ht : ∀ t ∈ L, t ∈ P := fun t ht => hL t (by simp [ht])
        simp [primeEvalAtom, hp, ih ht]
  rw [primeEval, he _ hl, ← additive_list g hg n.primeFactorsList
    (fun p hp => Nat.pos_of_mem_primeFactorsList hp), Nat.prod_primeFactorsList hn.ne']

lemma pick_rows {k : ℕ} (f : Fin k → ℕ → ℤ) (P : Finset ℕ) :
    ∃ T : Finset (Fin k), T.card ≤ P.card ∧
      ∀ x y : ℕ, 0 < x → 0 < y → x.primeFactors ⊆ P → y.primeFactors ⊆ P →
      (∀ i : Fin k, ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → f i (r*s) = f i r + f i s) →
      (∀ i ∈ T, f i x = f i y) → ∀ i, f i x = f i y := by
  classical
  let v : Fin k → (↥P → ℚ) := fun i p => (f i p : ℚ)
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' ℚ v
  let : Finite κ := hi.finite
  let : Fintype κ := Fintype.ofFinite κ
  let T : Finset (Fin k) := Finset.univ.image a
  refine ⟨T, ?_, ?_⟩
  · calc
      T.card ≤ Fintype.card κ := by simpa [T] using Finset.card_image_le (s := Finset.univ) (f := a)
      _ ≤ Module.finrank ℚ (↥P → ℚ) := hi.fintype_card_le_finrank
      _ = P.card := by simp
  · intro x y hx hy hxP hyP hf he i
    let L := primeEval P x - primeEval P y
    have hker : Submodule.span ℚ (Set.range (v ∘ a)) ≤ LinearMap.ker L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      change L (v (a j)) = 0
      change primeEval P x (v (a j)) - primeEval P y (v (a j)) = 0
      rw [primeEval_row P (f (a j)) x hx hxP (hf (a j)),
        primeEval_row P (f (a j)) y hy hyP (hf (a j))]
      exact sub_eq_zero.mpr (congrArg (fun z : ℤ => (z : ℚ)) (he (a j) (by simp [T])))
    have hv : v i ∈ Submodule.span ℚ (Set.range (v ∘ a)) := by
      rw [hs]
      exact Submodule.subset_span ⟨i,rfl⟩
    have hh := hker hv
    change primeEval P x (v i) - primeEval P y (v i) = 0 at hh
    rw [primeEval_row P (f i) x hx hxP (hf i),
      primeEval_row P (f i) y hy hyP (hf i)] at hh
    exact_mod_cast sub_eq_zero.mp hh
end

/- The local estimates give uniform affine stability -/

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}
variable {k D m q : ℕ} {f : Fin k → ℕ → ℤ} {u : Fin k → ℤ} {G : Finset ℕ}

def localCost (D m : ℕ) := walkCost D 8 (m+1+103)+122*3+(m+1)+(m+1)+3

lemma local_affine (hN : 2 ≤ N) (ha : Prob N a) (hf : CoordLaw D (live N a) f)
    (hg : G ⊆ fiberSet (live N a) f u)
    (hq : 0 < q) (hflat : FlatTwo N (layer a (membership G) 1) q)
    (hm : 1 ≤ (∑ i ∈ fiberSet (live N a) f u, a i)*(N:ℝ)^m)
    (ht : (∑ i ∈ fiberSet (live N a) f u \ G, a i) ≤ (N:ℝ)^(-((m+1+110:ℕ):ℝ))) :
    AffineAt N a (localCost D m) := by
  have hs := fiber_sub N a f u
  obtain ⟨h,hh,hm'⟩ := choose_anchor ha hs hm
  refine fit_affine (R := walkCost D 8 (m+1+103)+122*3) hN ha (hs hh) hm' ?_
  intro c B hb hd j hj
  let P := h.primeFactors ∪ j.primeFactors
  have hP : h.primeFactors ⊆ P := subset_union_left
  have jP : j.primeFactors ⊆ P := subset_union_right
  obtain ⟨T,hT,hsep⟩ := pick_rows f P
  have hu : separates P f T := fun x y hx hy xp yp =>
    hsep x y hx hy xp yp (fun i => (hf i).1)
  have hc : 12^T.card ≤ N^8 := (Nat.pow_le_pow_right (by decide : 0 < 12) hT).trans
    (sieve_card (hs hh) hj)
  obtain ⟨p,hp,l,hl,r,hr,hr',he⟩ := sifted_circle hN ha hs hg hq hflat hh hm' ht P hP
  refine ⟨sieveChar P p (r:ℂ),sieve_one p hr jP,sieve_one p hr hP,?_,?_⟩
  · exact hm'.trans (mul_le_mul_of_nonneg_right (sieve_zero ha p hr (hs hh) hP) (by positivity))
  · exact fun _ hx => sifted_bound hN ha hf hh hP hu hc hp hl hr hr' he hb hd hx
end

section
open Finset Complex Filter Topology
open scoped Classical ComplexConjugate
variable {N : ℕ} {a c : ℕ → ℝ} {b y : ℝ} {z : ℂ}

lemma full_solution : (open scoped Classical in
let P := fun (N : ℕ) (a : ℕ → ℝ) =>
 (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) ∧ (∑ n ∈ Finset.Icc 1 N, a n) = 1
let I := fun (N : ℕ) (a : ℕ → ℝ) (b y : ℝ) =>
 ‖∑ n ∈ Finset.Icc 1 N,
   (a n:ℂ) * Complex.exp (((b:ℂ)+Complex.I*y) * Real.log n)‖^2
∀ B : ℝ, 1 ≤ B → ∀ D : ℕ, 2 ≤ D →
∃ K A C : ℝ, 0 < K ∧ 0 < A ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
∀ a c, P N a → P N c →
let u := fun n : ℕ => (a n+c n)/2
let S := (Finset.Icc 1 N).filter fun n => 0 < u n
∀ k : ℕ, ∀ f : Fin k → ℕ → ℤ, ∀ b : Fin k → ℤ,
 (∀ i, (∀ r s : ℕ, 1 ≤ r → 1 ≤ s → f i (r*s) = f i r + f i s) ∧
         (S.image (f i)).card ≤ D) →
let H := S.filter fun n => ∀ i, f i n = b i
(N:ℝ)^(-B) ≤ ∑ n ∈ H, u n →
 (∃ q : ℕ, 0 < q ∧ (∀ n ∈ H, q ∣ n) ∧
  ∃ H' : Finset ℕ, H' ⊆ H ∧ (∑ n ∈ H \ H', u n) ≤ (N:ℝ)^(-K) ∧
   ∃ r s : ℕ → ℝ, ∀ n ∈ H', ∃ x y : ℝ, ∀ p : ℕ, Nat.Prime p → p ≤ N →
    ((n/q).factorization p : ℝ) = x*r p+y*s p) →
 ∀ δ : ℝ, 0 < δ →
 (∀ b ∈ ({0,1/2,Real.sqrt 2/2} : Finset ℝ), ∀ y : ℝ, |I N a b y - I N c b y| ≤ δ) →
 (∑ n ∈ Finset.Icc 1 N, |a n-c n|) ≤ C*(N:ℝ)^A * δ) := by
  intro P I B hB D hD
  obtain ⟨m,hm⟩ := exists_nat_ge B
  let R := localCost D m
  let A := finalExp (R+1)
  have hA : 0 < A := by unfold A finalExp;omega
  refine ⟨((m+1+110:ℕ):ℝ),(A:ℝ),2,by positivity,by positivity,by norm_num,?_⟩
  intro N hN a c ha hc u S k f b hf H hmass hflat δ hd hr
  obtain ⟨q,hq,hdv,G,hg,ht,hg'⟩ := hflat
  have hp : Prob N u := middle_prob ha hc
  have hs : H ⊆ Icc 1 N := fiber_sub N u f b
  have he := mass_lower hN hm hmass
  have hx := local_affine (u := b) hN hp (show CoordLaw D (live N u) f from hf) hg hq
    (piece_flat u hg hdv hg') he ht
  have ht' : 4*(N:ℝ)^(R) * L N u (pencil a c (1/2)) ≤ 1 := by
    rw [← middle_eq]
    change 4*(N:ℝ)^(R) * L N (middle a c) (middle a c) ≤ 1
    simp [L]
  rw [Real.rpow_natCast]
  exact affine_stability hN ha hc hd.le hr hp hx ht'
end

end Conjectures.TriangleLogSaving.DQ
end

theorem Conjectures.TriangleLogSaving.Uh07r : (open scoped Classical in
let P := fun (N : ℕ) (a : ℕ → ℝ) =>
 (∀ n ∈ Finset.Icc 1 N, 0 ≤ a n) ∧ (∑ n ∈ Finset.Icc 1 N, a n) = 1
let I := fun (N : ℕ) (a : ℕ → ℝ) (b y : ℝ) =>
 ‖∑ n ∈ Finset.Icc 1 N,
   (a n:ℂ) * Complex.exp (((b:ℂ)+Complex.I*y) * Real.log n)‖^2
∀ B : ℝ, 1 ≤ B → ∀ D : ℕ, 2 ≤ D →
∃ K A C : ℝ, 0 < K ∧ 0 < A ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
∀ a c, P N a → P N c →
let u := fun n : ℕ => (a n+c n)/2
let S := (Finset.Icc 1 N).filter fun n => 0 < u n
∀ k : ℕ, ∀ f : Fin k → ℕ → ℤ, ∀ b : Fin k → ℤ,
 (∀ i, (∀ r s : ℕ, 1 ≤ r → 1 ≤ s → f i (r*s) = f i r + f i s) ∧
         (S.image (f i)).card ≤ D) →
let H := S.filter fun n => ∀ i, f i n = b i
(N:ℝ)^(-B) ≤ ∑ n ∈ H, u n →
 (∃ q : ℕ, 0 < q ∧ (∀ n ∈ H, q ∣ n) ∧
  ∃ H' : Finset ℕ, H' ⊆ H ∧ (∑ n ∈ H \ H', u n) ≤ (N:ℝ)^(-K) ∧
   ∃ r s : ℕ → ℝ, ∀ n ∈ H', ∃ x y : ℝ, ∀ p : ℕ, Nat.Prime p → p ≤ N →
    ((n/q).factorization p : ℝ) = x*r p+y*s p) →
 ∀ δ : ℝ, 0 < δ →
 (∀ b ∈ ({0,1/2,Real.sqrt 2/2} : Finset ℝ), ∀ y : ℝ, |I N a b y - I N c b y| ≤ δ) →
 (∑ n ∈ Finset.Icc 1 N, |a n-c n|) ≤ C*(N:ℝ)^A * δ) := by
  exact Conjectures.TriangleLogSaving.DQ.full_solution
