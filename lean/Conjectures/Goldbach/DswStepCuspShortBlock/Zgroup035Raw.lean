import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup034Oriented

section zRaw

/-! Congruence sums with an arbitrary determinant. The divisor lift applies
before imposing primitivity on either coordinate. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {a b c H m l : K[X]}

def restricted (ψ : K → ℂ) (c b H m l : K[X]) : ℂ :=
  ∑ x ∈ V K c.natDegree, ∑ y ∈ V K c.natDegree,
    if c ∣ x*y-H ∧ b ∣ y then E ψ c (m*x+l*y) else 0

def raw (ψ : K → ℂ) (c H m l : K[X]) := restricted ψ c 1 H m l

lemma raw_comm (ψ : K → ℂ) (c H m l : K[X]) : raw ψ c H m l = raw ψ c H l m := by
  unfold raw restricted
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_comm y x,add_comm]
  simp only [one_dvd]

lemma kl_comm (ψ : K → ℂ) (c m l : K[X]) : Kl ψ c m l = Kl ψ c l m := by
  unfold Kl
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_comm y x,add_comm]

def vol (K : Type) [Fintype K] (n : ℕ) := (Fintype.card K:ℂ)^n

lemma lift_raw (hψ : Good ψ) (hb : b.Monic) (hc : c.Monic) (H m l : K[X]) :
    restricted ψ (b*c) b H m l =
      if b ∣ H ∧ b ∣ m then vol K b.natDegree * raw ψ c (H/b) (m/b) l else 0 :=
  Conjectures.Goldbach.DswStepCuspDivisorLift K ψ hψ.add hψ.norm hψ.nontrivial b c H m l hb hc

lemma kl_sieve (hc : c.Monic) (ψ : K → ℂ) (H m l : K[X]) :
    Kl ψ c (H*m) l = ∑ b ∈ divs c, mu b * restricted ψ c b H m l := by
  rw [kl_primitive hc.ne_zero]
  unfold restricted
  simp only [mul_sum]
  rw [sum_comm (s := divs c)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := divs c)]
  refine sum_congr rfl fun y _ => ?_
  by_cases hd : c ∣ x*y-H
  · simp only [hd,and_true,true_and,mul_ite,mul_zero,← sum_filter,← sum_mul,mu,
      coprime_sieve hc]
    split <;> simp
  simp [hd]

lemma lift_tower (hψ : Good ψ) (hb : b.Monic) (ha : a.Monic) (hc : c.Monic)
    (H m l : K[X]) :
    restricted ψ (b*(a*c)) (b*a) H m l = if b ∣ H ∧ b ∣ m then
      vol K b.natDegree * restricted ψ (a*c) a (H/b) (m/b) l else 0 := by
  rw [← mul_assoc, lift_raw hψ (hb.mul ha) hc, lift_raw hψ ha hc]
  by_cases hh : b ∣ H ∧ b ∣ m
  · rw [ite_eq_left hh,prod_dvd_iff hb.ne_zero hh.1,prod_dvd_iff hb.ne_zero hh.2]
    split
    · rename_i h
      have hdiv {x : K[X]} (h₀ : b ∣ x) (h₁ : a ∣ x/b) : x/(b*a) = x/b/a := by
        have hx := (prod_dvd_iff hb.ne_zero h₀).mpr h₁
        apply mul_left_cancel₀ (hb.mul ha).ne_zero
        rw [EuclideanDomain.mul_div_cancel' (hb.mul ha).ne_zero hx, mul_assoc,
          EuclideanDomain.mul_div_cancel' ha.ne_zero h₁,EuclideanDomain.mul_div_cancel' hb.ne_zero h₀]
      rw [hdiv hh.1 h.1,hdiv hh.2 h.2,natDegree_mul hb.ne_zero ha.ne_zero,
        vol,vol,vol,pow_add,mul_assoc]
    · rw [mul_zero]
  have hn : ¬(b*a ∣ H ∧ b*a ∣ m) := fun h => hh
    ⟨(dvd_mul_right b a).trans h.1,(dvd_mul_right b a).trans h.2⟩
  rw [ite_eq_right hh,ite_eq_right hn]

end DSWBlock

end

end zRaw

section zRawLift

/-! Exact forward and backward divisor transforms for a single modulus. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {ψ : K → ℂ} {a b c H : K[X]}

abbrev MatrixFn (K : Type) [Field K] := K[X] → K[X] → ℂ
abbrev Family (K : Type) [Field K] := K[X] → K[X] → MatrixFn K

def primitiveSum (ψ : K → ℂ) (c H m l : K[X]) := Kl ψ c (H*m) l

def descend (G : Family K) (c b H m l : K[X]) :=
  if b ∣ H ∧ b ∣ m then vol K b.natDegree * G (c/b) (H/b) (m/b) l else 0

lemma descend_raw (hψ : Good ψ) (hc : c.Monic) (hb : b ∈ divs c) (H m l : K[X]) :
    restricted ψ c b H m l = descend (raw ψ) c b H m l := by
  obtain ⟨h,hm⟩ := divs_quotient hc hb
  have hb' := ((divs_mem hc.ne_zero).mp hb).1
  have he := lift_raw hψ hb' h H m l
  rwa [hm] at he

lemma lift_tower' (hψ : Good ψ) (hc : c.Monic) (hb : b ∈ divs c)
    (ha : a ∈ divs (c/b)) (H m l : K[X]) :
    restricted ψ c (b*a) H m l = if b ∣ H ∧ b ∣ m then
      vol K b.natDegree * restricted ψ (c/b) a (H/b) (m/b) l else 0 := by
  obtain ⟨h,hm⟩ := divs_quotient hc hb
  obtain ⟨g,gn⟩ := divs_quotient h ha
  have he := lift_tower hψ ((divs_mem hc.ne_zero).mp hb).1 ((divs_mem h.ne_zero).mp ha).1 g H m l
  rwa [gn,hm] at he

lemma descend_primitive (hψ : Good ψ) (hc : c.Monic) (hb : b ∈ divs c) (H m l : K[X]) :
    (∑ a ∈ divs (c/b), mu a * restricted ψ c (b*a) H m l) =
      descend (primitiveSum ψ) c b H m l := by
  rw [descend, primitiveSum,kl_sieve (divs_quotient hc hb).1]
  by_cases h : b ∣ H ∧ b ∣ m
  · rw [ite_eq_left h,mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [lift_tower' hψ hc hb ha,ite_eq_left h,mul_left_comm]
  rw [ite_eq_right h]
  exact sum_eq_zero fun a ha => by rw [lift_tower' hψ hc hb ha,ite_eq_right h,mul_zero]

lemma forward (hψ : Good ψ) (hc : c.Monic) (H m l : K[X]) :
    primitiveSum ψ c H m l = ∑ b ∈ divs c, mu b * descend (raw ψ) c b H m l := by
  rw [primitiveSum,kl_sieve hc]
  exact sum_congr rfl fun b hb => by rw [descend_raw hψ hc hb]

lemma backward (hψ : Good ψ) (hc : c.Monic) (H m l : K[X]) :
    raw ψ c H m l = ∑ b ∈ divs c, (1:ℂ) * descend (primitiveSum ψ) c b H m l := by
  rw [raw,← unsieve hc (fun e => restricted ψ c e H m l)]
  exact sum_congr rfl fun b hb => by rw [one_mul,descend_primitive hψ hc hb]

end DSWBlock

end

end zRawLift

section zModuli

/-! Descending through the whole set of moduli preserves the level. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {ψ : K → ℂ} {a b c H Q : K[X]} {d : ℕ}

omit [Fintype K] in
lemma coprime_factor (h : IsCoprime Q H) (hd : b ∣ H) : IsCoprime Q b := by
  obtain ⟨a,rfl⟩ := hd
  exact h.of_mul_right_left

omit [Fintype K] in
lemma coprime_quotient (h : IsCoprime Q H) (hb : b ≠ 0) (hd : b ∣ H) : IsCoprime Q (H/b) := by
  have h' : IsCoprime Q (b*(H/b)) := by rwa [EuclideanDomain.mul_div_cancel' hb hd]
  exact h'.of_mul_right_right

lemma mods_dvd_image (hb : b.Monic) (h : IsCoprime Q b) (hd : b.natDegree ≤ d) :
    (mods Q d).filter (b ∣ ·) = (mods Q (d-b.natDegree)).image (b * ·) := by
  ext c
  rw [mem_filter,mem_mods,mem_image]
  constructor
  · rintro ⟨⟨⟨hc,he⟩,hq⟩,x,rfl⟩
    have hm := Monic.of_mul_monic_left hb hc
    rw [natDegree_mul hb.ne_zero hm.ne_zero] at he
    exact ⟨x,mem_mods.mpr ⟨⟨hm,by omega⟩,h.dvd_of_dvd_mul_left hq⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨⟨hm,he⟩,hq⟩ := mem_mods.mp hx
    exact ⟨⟨⟨hb.mul hm,by rw [natDegree_mul hb.ne_zero hm.ne_zero,he]; omega⟩,
      dvd_mul_of_dvd_right hq _⟩,dvd_mul_right _ _⟩

lemma mods_dvd_sum (hQ : Q ≠ 0) (hb : b.Monic) (h : IsCoprime Q b) (d : ℕ) (f : K[X] → ℂ) :
    (∑ c ∈ mods Q d, if b ∣ c then f (c/b) else 0) =
    if Q.natDegree+b.natDegree ≤ d then (∑ c ∈ mods Q (d-b.natDegree), f c) else 0 := by
  rw [← sum_filter]
  split
  · rename_i hd
    rw [mods_dvd_image hb h (by omega),sum_image (mul_right_injective₀ hb.ne_zero).injOn]
    exact sum_congr rfl fun x _ => by rw [poly_cancel hb.ne_zero]
  rename_i hd
  refine sum_eq_zero fun c hc => ?_
  obtain ⟨hm,hb'⟩ := mem_filter.mp hc
  obtain ⟨⟨hm,he⟩,hq⟩ := mem_mods.mp hm
  have hh := natDegree_le_of_dvd (h.mul_dvd hq hb') hm.ne_zero
  rw [natDegree_mul hQ hb.ne_zero,he] at hh
  exact (hd hh).elim

def aggregate (G : Family K) (Q H : K[X]) (d : ℕ) (m l : K[X]) :=
  ∑ c ∈ mods Q d, G c H m l

def rowTerm (G : Family K) (Q H : K[X]) (d : ℕ) (b m l : K[X]) :=
  if b ∣ m ∧ Q.natDegree + b.natDegree ≤ d then
    vol K b.natDegree * aggregate G Q (H/b) (d-b.natDegree) (m/b) l else 0

lemma common_descend (G : Family K) (w : K[X] → ℂ) (hc : c.Monic) (hn : H ≠ 0)
    (m l : K[X]) :
    (∑ b ∈ divs c, w b * descend G c b H m l) =
    ∑ b ∈ divs H, if b ∣ c then w b * descend G c b H m l else 0 := by
  have hs : (divs c).filter (· ∣ H) = (divs H).filter (· ∣ c) := by
    ext x
    simp only [mem_filter,divs_mem hc.ne_zero,divs_mem hn]
    tauto
  rw [← sum_filter,← hs]
  symm
  exact sum_subset (filter_subset _ _) (fun b hb he => by
    have hd : ¬b ∣ H := fun h => he (mem_filter.mpr ⟨hb,h⟩)
    simp [descend,hd])

end DSWBlock

end

end zModuli

section zTransforms

/-! The two divisor transforms at a fixed level. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {ψ : K → ℂ} {b H Q : K[X]}

lemma row_sum (G : Family K) (w : K[X] → ℂ) (hQ : Q ≠ 0) (hn : H ≠ 0)
    (hH : IsCoprime Q H) (hb : b ∈ divs H) (d : ℕ) (m l : K[X]) :
    (∑ c ∈ mods Q d, if b ∣ c then w b * descend G c b H m l else 0) =
      w b * rowTerm G Q H d b m l := by
  obtain ⟨hm,hd⟩ := (divs_mem hn).mp hb
  by_cases he : b ∣ m
  · have hu := mods_dvd_sum hQ hm (coprime_factor hH hd) d (fun x => G x (H/b) (m/b) l)
    simp only [descend,hd,he,true_and,ite_true,rowTerm,aggregate]
    simp_rw [← mul_ite_zero]
    rw [← mul_sum,← mul_sum,hu,mul_ite,mul_zero]
  simp [descend,he,rowTerm]

lemma transform {F G : Family K} {w : K[X] → ℂ} (hQ : Q ≠ 0) (hn : H ≠ 0)
    (hH : IsCoprime Q H) (d : ℕ)
    (h : ∀ c : K[X], c.Monic → ∀ m l : K[X],
      F c H m l = ∑ b ∈ divs c, w b * descend G c b H m l) (m l : K[X]) :
    aggregate F Q H d m l =
    ∑ b ∈ divs H, w b * rowTerm G Q H d b m l := by
  trans ∑ c ∈ mods Q d, ∑ b ∈ divs H,
    if b ∣ c then w b * descend G c b H m l else 0
  · refine sum_congr rfl fun c hc => ?_
    have hm := (mem_mods.mp hc).1.1
    exact (h c hm m l).trans (common_descend G w hm hn m l)
  rw [sum_comm]
  exact sum_congr rfl fun b hb => row_sum G w hQ hn hH hb d m l

lemma primitive_to_raw (hψ : Good ψ) (hQ : Q ≠ 0) (hn : H ≠ 0) (hH : IsCoprime Q H)
    (d : ℕ) (m l : K[X]) :
    aggregate (primitiveSum ψ) Q H d m l =
      ∑ b ∈ divs H, mu b * rowTerm (raw ψ) Q H d b m l :=
  transform hQ hn hH d (fun _ hc => forward hψ hc H) m l

lemma raw_to_primitive (hψ : Good ψ) (hQ : Q ≠ 0) (hn : H ≠ 0) (hH : IsCoprime Q H)
    (d : ℕ) (m l : K[X]) :
    aggregate (raw ψ) Q H d m l =
      ∑ b ∈ divs H, (1:ℂ) * rowTerm (primitiveSum ψ) Q H d b m l :=
  transform hQ hn hH d (fun _ hc => backward hψ hc H) m l

lemma aggregate_comm (ψ : K → ℂ) (Q H : K[X]) (d : ℕ) (m l : K[X]) :
    aggregate (raw ψ) Q H d m l = aggregate (raw ψ) Q H d l m :=
  sum_congr rfl fun _ _ => raw_comm _ _ _ _ _

lemma aggregate_absorb (ψ : K → ℂ) (Q H : K[X]) (d : ℕ) (m l : K[X]) :
    aggregate (primitiveSum ψ) Q H d m l =
      aggregate (primitiveSum ψ) Q 1 d (H*m) l := by
  simp only [aggregate,primitiveSum,one_mul]

end DSWBlock

end

end zTransforms

section zBilinear

/-! A bilinear norm compatible with restricting and relabelling either index. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical ComplexConjugate
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {M₀ M₁ : MatrixFn K} {i j : ℕ} {A B : ℝ}

def out (t : Finset K[X]) (T : MatrixFn K) (f : K[X] → ℂ) (m : K[X]) :=
  ∑ l ∈ t, f l * T m l

def pair (s t : Finset K[X]) (T : MatrixFn K) (g f : K[X] → ℂ) :=
  ∑ m ∈ s, g m * out t T f m

def Bil (i j : ℕ) (A : ℝ) (T : MatrixFn K) :=
  ∀ s t : Finset K[X], s ⊆ (V K i).erase 0 → t ⊆ (V K j).erase 0 →
  ∀ g f : K[X] → ℂ, ‖pair s t T g f‖ ≤ A * √(mass s g) * √(mass t f)

def MatrixBound (i j : ℕ) (A : ℝ) (T : MatrixFn K) :=
  ∀ f : K[X] → ℂ, f 0 = 0 → mass ((V K i).erase 0) (out (V K j) T f) ≤ A^2 * mass (V K j) f

lemma Bil.mono (h : Bil i j A M₀) (hA : A ≤ B) : Bil i j B M₀ := by
  intro s t hs ht g f
  exact (h s t hs ht g f).trans (by gcongr)

lemma Bil.transpose (h : Bil i j A M₀) : Bil j i A (fun m l => M₀ l m) := by
  intro s t hs ht g f
  have he : pair s t (fun m l => M₀ l m) g f = pair t s M₀ f g := by
    simp only [pair,out,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by ring
  rw [he,mul_right_comm]
  exact h t s ht hs f g

lemma Bil.congr (h : Bil i j A M₀) (he : ∀ m l, M₀ m l = M₁ m l) : Bil i j A M₁ :=
  (show M₀ = M₁ from funext fun m => funext (he m)) ▸ h

omit [Fintype K] in
lemma pair_cs (s t : Finset K[X]) (T : MatrixFn K) (g f : K[X] → ℂ) :
    ‖pair s t T g f‖ ≤ √(mass s g) * √(mass s (out t T f)) := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt s (fun x => ‖g x‖) (fun x => ‖out t T f x‖)

omit [Fintype K] in
lemma mass_mono {s t : Finset K[X]} (h : s ⊆ t) (f : K[X] → ℂ) :
    mass s f ≤ mass t f :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

lemma MatrixBound.bil (h : MatrixBound i j A M₀) (ha : 0 ≤ A) : Bil i j A M₀ := by
  intro s t hs ht g f
  have ht' : t ⊆ V K j := ht.trans (erase_subset _ _)
  have hn : (0:K[X]) ∉ t := fun h0 => (mem_erase.mp (ht h0)).1 rfl
  have hh := h (cut t f) (by simp [cut,hn])
  have he : out (V K j) M₀ (cut t f) = out t M₀ f := funext fun m =>
    sum_cut ht' f (M₀ m)
  rw [he, mass_cut ht'] at hh
  apply (pair_cs s t M₀ g f).trans
  rw [mul_comm A, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply (Real.sqrt_le_sqrt ((mass_mono hs _).trans hh)).trans_eq
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha]

lemma Bil.matrix (h : Bil i j A M₀) : MatrixBound i j A M₀ := by
  intro f hf
  let s := (V K i).erase 0
  let t := (V K j).erase 0
  let G := out (V K j) M₀ f
  let g := fun x => conj (G x)
  have he : pair s t M₀ g f = (mass s G : ℂ) := by
    rw [pair,mass,Complex.ofReal_sum]
    refine sum_congr rfl fun x _ => ?_
    have hh : out t M₀ f x = G x := sum_erase _ (by rw [hf,zero_mul])
    rw [hh,Complex.ofReal_pow]
    exact Complex.conj_mul' (G x)
  have hg : mass s g = mass s G := by simp only [mass,g,Complex.norm_conj]
  have ht : mass t f = mass (V K j) f := sum_erase _ (by simp [hf])
  have hh := h s t (Subset.refl _) (Subset.refl _) g f
  rw [he,hg,ht,Complex.norm_real,Real.norm_of_nonneg (mass_nonneg _ _),mul_right_comm] at hh
  change mass s G ≤ _
  have hG := mass_nonneg s G
  by_cases hu : mass s G = 0
  · rw [hu]
    exact mul_nonneg (sq_nonneg _) (mass_nonneg _ _)
  have hp := Real.sqrt_pos.mpr (lt_of_le_of_ne hG (Ne.symm hu))
  have hx : √(mass s G) ≤ A * √(mass (V K j) f) := by
    apply le_of_mul_le_mul_right _ hp
    rwa [Real.mul_self_sqrt hG]
  have hy := pow_le_pow_left₀ hp.le hx 2
  rwa [mul_pow,Real.sq_sqrt hG,Real.sq_sqrt (mass_nonneg _ _)] at hy

end DSWBlock

end

end zBilinear

section zRestriction

/-! Partial injections of the row set and addition of matrices. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {T : MatrixFn K} {i j k : ℕ} {A : ℝ} {a b : K[X]}

lemma Bil.restrict (h : Bil k j A T) (ha : 0 ≤ A)
    (p : K[X] → Prop) [DecidablePred p] (φ ρ : K[X] → K[X])
    (hm : ∀ x ∈ (V K i).erase 0, p x → φ x ∈ (V K k).erase 0)
    (hv : ∀ x, p x → ρ (φ x) = x) :
    Bil i j A (fun x y => if p x then T (φ x) y else 0) := by
  intro s t hs ht g f
  let u := s.filter p
  have hu : u ⊆ s := filter_subset _ _
  have hi : Set.InjOn φ ↑u := by
    intro x hx y hy he
    rw [← hv x (mem_filter.mp hx).2,← hv y (mem_filter.mp hy).2,he]
  have he : pair s t (fun x y => if p x then T (φ x) y else 0) g f =
      pair (u.image φ) t T (g ∘ ρ) f := by
    rw [pair,pair,sum_image hi]
    unfold u
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : p x
    · simp [out,hx,hv x hx]
    simp [out,hx]
  have hf : u.image φ ⊆ (V K k).erase 0 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hm x (hs (hu hx)) (mem_filter.mp hx).2
  have hm' : mass (u.image φ) (g ∘ ρ) = mass u g := by
    rw [mass,mass,sum_image hi]
    exact sum_congr rfl fun x hx => by rw [Function.comp_apply,hv x (mem_filter.mp hx).2]
  rw [he]
  apply (h _ _ hf ht _ _).trans
  rw [hm']
  have := mass_mono hu g
  gcongr

lemma Bil.multiply (h : Bil k j A T) (ha : 0 ≤ A) (hu : a ≠ 0) (hk : i + a.natDegree ≤ k) :
    Bil i j A (fun x y => T (a*x) y) := by
  have hh : ∀ x ∈ (V K i).erase 0, True → a*x ∈ (V K k).erase 0 := by
    intro x hx _
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    have h' := (mem_iff.mp hx).resolve_left hn
    exact mem_erase.mpr ⟨mul_ne_zero hu hn,mem_iff.mpr (.inr (by
      rw [natDegree_mul hu hn]; omega))⟩
  exact (h.restrict ha (fun _ => True) (a*·) (·/a) hh (fun _ _ => poly_cancel hu _)).congr
    fun x y => ite_true _ _

lemma Bil.divide (h : Bil k j A T) (ha : 0 ≤ A) (hb : b ≠ 0) (hk : i ≤ k+b.natDegree) :
    Bil i j A (fun x y => if b ∣ x then T (x/b) y else 0) := by
  refine h.restrict ha (b ∣ ·) (·/b) (b*·) ?_ (fun _ hd => EuclideanDomain.mul_div_cancel' hb hd)
  intro x hx hd
  obtain ⟨hn,hx⟩ := mem_erase.mp hx
  have hh := (mem_iff.mp hx).resolve_left hn
  have he := EuclideanDomain.mul_div_cancel' hb hd
  have hu : x/b ≠ 0 := fun h => hn (by rw [← he,h,mul_zero])
  have hdeg : b.natDegree + (x/b).natDegree = x.natDegree :=
    (natDegree_mul hb hu).symm.trans (congrArg natDegree he)
  exact mem_erase.mpr ⟨hu,mem_iff.mpr (.inr (by omega))⟩

lemma Bil.scale (h : Bil i j A T) (u : ℂ) :
    Bil i j (‖u‖ * A) (fun m l => u * T m l) := by
  intro s t hs ht g f
  have he : pair s t (fun m l => u * T m l) g f = u * pair s t T g f := by
    simp only [pair,out,mul_sum]
    exact sum_congr rfl fun m _ => sum_congr rfl fun l _ => by ring
  rw [he,norm_mul,mul_assoc,mul_assoc,← mul_assoc A]
  exact mul_le_mul_of_nonneg_left (h _ _ hs ht g f) (norm_nonneg _)

lemma bil_sum {α : Type} (S : Finset α) (M : α → MatrixFn K) (h : ∀ a ∈ S, Bil i j A (M a)) :
    Bil i j (S.card * A) (fun m l => ∑ a ∈ S, M a m l) := by
  intro s t hs ht g f
  have he : pair s t (fun m l => ∑ a ∈ S, M a m l) g f = ∑ a ∈ S, pair s t (M a) g f := by
    simp only [pair,out,mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_comm]
  rw [he,mul_assoc,mul_assoc,← mul_assoc A,← nsmul_eq_mul]
  exact (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun a ha => h a ha s t hs ht g f)

lemma bil_zero (i j : ℕ) (ha : 0 ≤ A) : Bil (K:=K) i j A (fun _ _ => 0) := by
  intro s t _ _ g f
  simp only [pair,out,mul_zero,sum_const_zero,norm_zero]
  positivity

end DSWBlock

end

end zRestriction

section zBilTransform

/-! Divisor weights cancel the loss from shortening the modulus. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {G : Family K} {w : K[X] → ℂ}
variable {ψ : K → ℂ} {Q H b : K[X]} {i j d : ℕ} {A : ℝ}

lemma bil_rowTerm (hb : b ≠ 0) (ha : 0 ≤ A)
    (hh : Q.natDegree + b.natDegree ≤ d →
      Bil (i-b.natDegree) j (A * (Fintype.card K:ℝ)^(d-b.natDegree))
        (aggregate G Q (H/b) (d-b.natDegree))) :
    Bil i j (A * (Fintype.card K:ℝ)^d) (rowTerm G Q H d b) := by
  by_cases hd : Q.natDegree+b.natDegree ≤ d
  · have he := ((hh hd).divide (by positivity) hb (i := i) (by omega)).scale (vol K b.natDegree)
    have hc : ‖vol K b.natDegree‖ * (A * (Fintype.card K:ℝ)^(d-b.natDegree)) =
        A * (Fintype.card K:ℝ)^d := by
      rw [vol,norm_pow,Complex.norm_natCast,mul_left_comm,← pow_add,Nat.add_sub_of_le (by omega)]
    rw [hc] at he
    exact he.congr fun m l => by simp [rowTerm,hd,mul_ite]
  exact (bil_zero i j (K := K) (A := A*(Fintype.card K:ℝ)^d) (by positivity)).congr
    fun m l => by simp [rowTerm,hd]

lemma bil_transform {M : MatrixFn K} (hn : H ≠ 0) (hw : ∀ b, ‖w b‖ ≤ 1)
    (he : ∀ m l : K[X], M m l = ∑ b ∈ divs H, w b * rowTerm G Q H d b m l)
    (ha : 0 ≤ A)
    (hh : ∀ b ∈ divs H, Q.natDegree+b.natDegree ≤ d →
      Bil (i-b.natDegree) j (A*(Fintype.card K:ℝ)^(d-b.natDegree))
        (aggregate G Q (H/b) (d-b.natDegree))) :
    Bil i j ((divs H).card * (A*(Fintype.card K:ℝ)^d)) M := by
  refine (bil_sum (divs H) (fun b m l => w b * rowTerm G Q H d b m l) ?_).congr
    (fun m l => (he m l).symm)
  intro b hb
  exact ((bil_rowTerm ((divs_mem hn).mp hb).1.ne_zero ha (hh b hb)).scale (w b)).mono
    (mul_le_of_le_one_left (by positivity) (hw b))

lemma bil_primitive (hψ : Good ψ) (hQ : Q ≠ 0) (hn : H ≠ 0) (hH : IsCoprime Q H)
    (ha : 0 ≤ A)
    (hh : ∀ b ∈ divs H, Q.natDegree+b.natDegree ≤ d →
      Bil (i-b.natDegree) j (A*(Fintype.card K:ℝ)^(d-b.natDegree))
        (aggregate (raw ψ) Q (H/b) (d-b.natDegree))) :
    Bil i j ((divs H).card * (A*(Fintype.card K:ℝ)^d)) (aggregate (primitiveSum ψ) Q H d) :=
  bil_transform (w := mu) hn moebius_norm (primitive_to_raw hψ hQ hn hH d) ha hh

lemma bil_raw (hψ : Good ψ) (hQ : Q ≠ 0) (hn : H ≠ 0) (hH : IsCoprime Q H)
    (ha : 0 ≤ A)
    (hh : ∀ b ∈ divs H, Q.natDegree+b.natDegree ≤ d →
      Bil (i-b.natDegree) j (A*(Fintype.card K:ℝ)^(d-b.natDegree))
        (aggregate (primitiveSum ψ) Q (H/b) (d-b.natDegree))) :
    Bil i j ((divs H).card * (A*(Fintype.card K:ℝ)^d)) (aggregate (raw ψ) Q H d) :=
  bil_transform (w := fun _ => 1) hn (by simp) (raw_to_primitive hψ hQ hn hH d) ha hh

end DSWBlock

end

end zBilTransform

section zWideLift

/-! Enlarging the two residue windows exactly by the available Fourier slack. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {Q H b m l : K[X]} {i j k s t : ℕ}

lemma wide_lift (hQ : Q ≠ 0) (hb : b ≠ 0) (hk : b.natDegree=k)
    (hs : s ≤ Q.natDegree) (f : K[X] → ℂ) :
    vol K s * (∑ x ∈ V K (Q*b).natDegree, f x) =
      ∑ z ∈ V K (k+s), ∑ a ∈ V K Q.natDegree, f (z+b*a) := by
  have hh := CuspFiber.lifts (X^s : K[X]) b (monic_X_pow _).ne_zero hb
    (fun z => ∑ a ∈ V K Q.natDegree, f (z+b*a))
  rw [natDegree_mul (monic_X_pow _).ne_zero hb,natDegree_X_pow,hk,Nat.add_comm s k] at hh
  rw [hh,CuspFiber.lifts Q b hQ hb,hk,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [vol,← Nat.cast_pow,← CuspWindow.count,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun a ha => ?_
  symm
  convert V_shift_sum (V_subset hs ha) (fun x => f (z+b*x)) using 1
  exact sum_congr rfl fun x _ => by rw [mul_add,add_assoc]

lemma wide_char (hψ : Good ψ) (hQ : Q ≠ 0) (hb : b.Monic) (hk : b.natDegree=k)
    (hi : i ≤ Q.natDegree) (hm : m ∈ V K i) {z : K[X]}
    (hz : z ∈ V K (k+(Q.natDegree-i))) (x : K[X]) :
    E ψ (Q*b) (m*(z+b*x)) = E ψ Q (m*x) := by
  rw [mul_add,hψ.E_add]
  have hdeg := natDegree_mul hQ hb.ne_zero
  have ht : z ∈ V K ((Q*b).natDegree-i) := by rwa [show (Q*b).natDegree-i =
      k+(Q.natDegree-i) by omega]
  rw [mul_comm m z,short_product hψ (mul_ne_zero hQ hb.ne_zero) (by omega) ht hm,
    one_mul,mul_left_comm m b x,mul_comm Q b,CuspFiber.mult_char ψ hb hQ]

def tracePair (ψ : K → ℂ) (Q H b z w m l : K[X]) :=
  ∑ a ∈ V K Q.natDegree, ∑ t ∈ V K Q.natDegree,
    if connects Q H b z w a t then E ψ Q (m*a) * E ψ Q (l*t) else 0

lemma wide_raw (hψ : Good ψ) (hQ : Q ≠ 0) (hb : b.Monic) (hk : b.natDegree=k)
    (hi : i ≤ Q.natDegree) (hj : j ≤ Q.natDegree) (hm : m ∈ V K i) (hl : l ∈ V K j)
    (H : K[X]) :
    vol K ((Q.natDegree-i)+(Q.natDegree-j)) * raw ψ (Q*b) H m l =
      ∑ z ∈ V K (k+(Q.natDegree-i)), ∑ w ∈ V K (k+(Q.natDegree-j)),
        if b ∣ z*w-H then tracePair ψ Q H b z w m l else 0 := by
  have h₁ := Nat.sub_le Q.natDegree i
  have h₂ := Nat.sub_le Q.natDegree j
  rw [show vol K ((Q.natDegree-i)+(Q.natDegree-j))=vol K (Q.natDegree-i)*vol K (Q.natDegree-j)
      by rw [vol,vol,vol,pow_add],mul_comm (vol _ _),mul_assoc,raw,restricted,
      wide_lift hQ hb.ne_zero hk h₁,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [mul_sum]
  simp_rw [wide_lift hQ hb.ne_zero hk h₂]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  by_cases hd : b ∣ z*w-H
  · simp only [tracePair,one_dvd,and_true,split_det hb.ne_zero,hd,true_and,ite_true]
    refine sum_congr rfl fun a _ => sum_congr rfl fun t _ => ?_
    rw [hψ.E_add,wide_char hψ hQ hb hk hi hm hz,wide_char hψ hQ hb hk hj hl hw]
  simp [split_det hb.ne_zero,hd]

end DSWBlock

end

end zWideLift

section zMainEdge

/-! The Kloosterman packet has one preferred degree-k monic pivot. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {u i k s t : ℕ} {p H b z w : K[X]}

lemma rim_zero_iff (hi : i ≤ u) : Slot u i p ∧ rim u i p=0 ↔ p ∈ V K (u-i) := by
  constructor
  · rintro ⟨h,hp⟩
    exact mem_iff.mpr ((h.low hp).imp_right (by omega))
  intro h
  exact slot_v h (by omega)

lemma rim_one_iff (hi : i ≤ u) : Slot u i p ∧ rim u i p=1 ↔ p ∈ M K (u-i) := by
  rw [mem_M]
  constructor
  · rintro ⟨h,he⟩
    have hd := (h.top (he ▸ one_ne_zero)).2
    rw [rim_eq hd] at he
    exact ⟨he,by omega⟩
  rintro ⟨hm,hd⟩
  exact ⟨.inr (by omega),by rw [rim_eq (by omega),hm]⟩

def mainEdge (D : Arr K) := D.a=0 ∧ D.c=1 ∧ D.d=0

def mainSet (k s t : ℕ) (H : K[X]) := packet (k+s+t) (k+s) s 0 (-H) mainEdge

lemma main_iff {N : Arr K[X]} (hh : H.natDegree ≤ 2*k+s+t) :
    N ∈ mainSet k s t H ↔
      N.det= -H ∧ N.c ∈ M K k ∧ N.a ∈ V K (k+t) ∧ N.d ∈ V K (k+s) := by
  rw [mainSet,mem_packet]
  constructor
  · rintro ⟨hn,hs,ha,hc,hd⟩
    refine ⟨hn,?_,?_,?_⟩
    · simpa using (rim_one_iff (p := N.c) (show s ≤ k+s by omega)).mp ⟨hs.c,hc⟩
    · have he := (rim_zero_iff (p := N.a) (show s ≤ k+s+t by omega)).mp ⟨hs.a,ha⟩
      rwa [show k+s+t-s=k+t by omega] at he
    · simpa using (rim_zero_iff (p := N.d) (show 0 ≤ k+s by omega)).mp ⟨hs.d,hd⟩
  rintro ⟨hn,hc,ha,hd⟩
  have h₁ := (rim_one_iff (p := N.c) (show s ≤ k+s by omega)).mpr (by simpa using hc)
  have h₂ := (rim_zero_iff (p := N.a) (show s ≤ k+s+t by omega)).mpr
    (by rwa [show k+s+t-s=k+t by omega])
  have h₃ := (rim_zero_iff (p := N.d) (show 0 ≤ k+s by omega)).mpr (by simpa using hd)
  refine ⟨hn,⟨h₂.1,?_,h₁.1,h₃.1⟩,h₂.2,h₁.2,h₃.2⟩
  by_cases hb : N.b=0
  · simp [hb]
  have hcn := (mem_M.mp hc).1.ne_zero
  have he : N.b*N.c=N.a*N.d+H := by rw [Arr.det] at hn; linear_combination -hn
  have hl := (h₂.1.times h₃.1).add (show Slot (k+s+t+(k+s)) (s+0) H from .inr (by omega))
  rw [← he] at hl
  have hdg := hl.resolve_left (mul_ne_zero hb hcn)
  rw [natDegree_mul hb hcn,(mem_M.mp hc).2] at hdg
  exact .inr (by omega)

def rep (H b z w : K[X]) : Arr K[X] := ⟨-w,-((z*w-H)/b),b,z⟩

omit [Fintype K] in
lemma rep_det (hb : b ≠ 0) (h : b ∣ z*w-H) : (rep H b z w).det= -H := by
  simp only [rep,Arr.det]
  linear_combination EuclideanDomain.mul_div_cancel' hb h

omit [Fintype K] in
lemma det_dvd {N : Arr K[X]} (h : N.det= -H) : N.c ∣ N.d*(-N.a)-H := by
  rw [Arr.det] at h
  exact ⟨-N.b,by linear_combination -h⟩

lemma sum_main {E : Type} [AddCommMonoid E] (f : Arr K[X] → E)
    (hh : H.natDegree ≤ 2*k+s+t) :
    (∑ N ∈ mainSet k s t H, f N) =
      ∑ b ∈ M K k, ∑ z ∈ V K (k+s), ∑ w ∈ V K (k+t),
        if b ∣ z*w-H then f (rep H b z w) else 0 := by
  let L := (M K k ×ˢ V K (k+s) ×ˢ V K (k+t)).filter (fun x => x.1 ∣ x.2.1*x.2.2-H)
  trans ∑ x ∈ L, f (rep H x.1 x.2.1 x.2.2)
  · symm
    refine sum_bij (fun x _ => rep H x.1 x.2.1 x.2.2) ?_ ?_ ?_ (by intros; rfl)
    · rintro ⟨b,z,w⟩ h
      simp only [L,mem_filter,mem_product] at h
      exact (main_iff hh).mpr ⟨rep_det (mem_M.mp h.1.1).1.ne_zero h.2,h.1.1,
        V_neg h.1.2.2,h.1.2.1⟩
    · rintro ⟨b,z,w⟩ _ ⟨b',z',w'⟩ _ h
      simp only [rep,Arr.mk.injEq,neg_inj] at h
      exact Prod.ext h.2.2.1 (Prod.ext h.2.2.2 h.1)
    · intro N h
      obtain ⟨hd,hb,hz,hw⟩ := (main_iff hh).mp h
      have hc := (mem_M.mp hb).1.ne_zero
      refine ⟨(N.c,N.d,-N.a),mem_filter.mpr ⟨mem_product.mpr
        ⟨hb,mem_product.mpr ⟨hw,V_neg hz⟩⟩,det_dvd hd⟩,?_⟩
      exact arr_eq_of_acd ((rep_det hc (det_dvd hd)).trans hd.symm) hc (neg_neg N.a) rfl rfl
  simp only [L,sum_filter,sum_product]

end DSWBlock

end

end zMainEdge
