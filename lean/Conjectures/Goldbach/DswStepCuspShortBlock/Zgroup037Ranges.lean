import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup036RawPlane
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup033DoubleMove

section zRanges

/-! Uniform constants for the unconditional parts of the estimate. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ}

def Covered (ε : ℝ) (r i j d : ℕ) : Prop :=
  (d:ℝ)-r ≤ ε*d ∨ j = 0 ∨ r = 1 ∨ (d:ℝ)+i+j ≤ 2*r+ε*d

theorem ranges (hψ : Good ψ) (ho : Odd (Fintype.card K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (r i j d : ℕ), Q.Monic → Q.natDegree = r →
      H ≠ 0 → IsCoprime Q H → 1 ≤ i → i ≤ r → j ≤ r → r ≤ d → i+j+H.natDegree ≤ 2*d →
      Covered ε r i j d → ∀ f : K[X] → ℂ, mass ((V K i).erase 0) (block ψ Q H j d f) ≤
        A * (Fintype.card K : ℝ)^(2*(1+ε)*d) * mass (V K j) f := by
  obtain ⟨L,hL,hl⟩ := linear_level hψ ho hε
  obtain ⟨W,hW,hw⟩ := weil_window hψ ho hε
  obtain ⟨Z,hZ,hz⟩ := zero_block hψ ho hε
  refine ⟨1 + L + W + Z, by positivity, ?_⟩
  intro Q H r i j d hQ hr hn hH hi₀ hi hj hd ht hcov f
  have up {B : ℝ} (hb : B ≤ 1 + L + W + Z) :
      B * (Fintype.card K : ℝ)^(2*(1+ε)*d) * mass (V K j) f ≤
      (1+L+W+Z) * (Fintype.card K : ℝ)^(2*(1+ε)*d) * mass (V K j) f :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) (mass_nonneg _ _)
  rcases hcov with h|h|h|h
  · apply le_trans _ (up (B := 1) (by linarith))
    rw [one_mul]
    exact near_level hψ hQ hr hH hi hj hd h f
  · subst j
    exact (hz Q H r i d hQ hr hn hH hi hd (by omega) f).trans (up (by linarith))
  · rw [h] at hr hi hj hd
    exact (hl Q H i j d hQ hr hn hH hi₀ hi hj hd ht f).trans (up (by linarith))
  · exact (hw Q H r i j d hQ hr hn hH hi hd (by omega) h f).trans (up (by linarith))

def Remaining (K : Type) [Field K] [Fintype K] : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ (Q H : K[X]) (i j k : ℕ),
    Q.Monic → H ≠ 0 → IsCoprime Q H →
    1 ≤ i → i ≤ Q.natDegree → 1 ≤ j → j ≤ Q.natDegree →
    i+j+H.natDegree ≤ 2*(Q.natDegree+k) → ¬ Covered ε Q.natDegree i j (Q.natDegree+k) →
    ∀ F : K[X] → ℂ, short Q j F → (∑ t ∈ V K Q.natDegree, F t) = 0 →
      mass (V K Q.natDegree) (centered Q i (walk Q H k F)) ≤
        A * (Fintype.card K : ℝ)^(2*((k:ℝ)+ε*(Q.natDegree+(k:ℝ)))) * mass (V K Q.natDegree) F

theorem final_reduction (hψ : Good ψ) (ho : Odd (Fintype.card K)) : Target ψ ↔ Remaining K := by
  rw [criterion hψ ho]
  constructor
  · intro h ε hε
    obtain ⟨A,hA,ha⟩ := h ε hε
    refine ⟨A,hA,?_⟩
    intro Q H i j k hQ hn hH hi₀ hi hj₀ hj ht hu
    apply ha Q H i j k hQ hn hH hi₀ hi hj₀ hj ht
    have hv := lt_of_not_ge (fun hc => hu (Or.inl hc))
    rw [Nat.cast_add] at hv
    linarith
  · intro h ε hε
    obtain ⟨A,hA,ha⟩ := h ε hε
    obtain ⟨B,hB,hb⟩ := ranges hψ ho hε
    refine ⟨max A B, by positivity, ?_⟩
    intro Q H i j k hQ hn hH hi₀ hi hj₀ hj ht _ F hF hz
    by_cases hc : Covered ε Q.natDegree i j (Q.natDegree+k)
    · obtain ⟨f,hf⟩ := short_inverse hψ hQ.ne_zero hj hF
      have he := (bound_iff hψ hQ hH hi hj (Nat.le_add_right _ k) hf B ε).mp
        (hb Q H _ i j _ hQ rfl hn hH hi₀ hi hj (Nat.le_add_right _ k) ht hc f)
      rw [Nat.add_sub_cancel_left, Nat.cast_add] at he
      exact he.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (mass_nonneg _ _))
    · exact (ha Q H i j k hQ hn hH hi₀ hi hj₀ hj ht hc F hF hz).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (mass_nonneg _ _))

end DSWBlock

end

end zRanges

section zFractions

/-! Separation of the reduced fractions on any fixed gcd class of moduli. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical ComplexConjugate
namespace DSWBlock
variable {K : Type} [Field K] {c b x y m t Q : K[X]}

lemma common_mul (h : c ∣ m*t) : c ∣ common m c*t := by
  rw [common,normalize_apply,mul_right_comm]
  apply dvd_mul_of_dvd_left
  rw [EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm m]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_left (dvd_mul_right c _) _)

lemma reduced_period (hc : c ≠ 0) (h : c ∣ m*t) : c/common m c ∣ t := by
  have hg := (common_monic m hc).ne_zero
  have hd := common_mul h
  conv_lhs at hd => rw [← EuclideanDomain.mul_div_cancel' hg (common_dvd_right m c)]
  exact (mul_dvd_mul_iff_left hg).mp hd

lemma reduced_dvd (hc : c ≠ 0) (hg : common m c = common m b) (hx : IsCoprime x c)
    (he : c*b ∣ m*(x*b-y*c)) : c ∣ b := by
  let g := common m c
  have h₁ : g ∣ b := by unfold g; rw [hg]; exact common_dvd_right m b
  have h₂ : g ∣ m := common_dvd_left _ _
  have h₃ := (common_monic m hc).ne_zero
  have ht : c*g ∣ m*x*b := by
    have hz : c*g ∣ m*y*c := by
      rw [mul_comm _ c]
      exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_left h₂ _)
    have hw := dvd_trans (mul_dvd_mul (dvd_refl c) h₁) he
    rw [mul_sub,← mul_assoc m x,← mul_assoc m y] at hw
    exact (dvd_sub_left hz).mp hw
  have he' : c ∣ m*x*(b/g) := by
    apply (mul_dvd_mul_iff_left h₃).mp
    change g*c ∣ g*(m*x*(b/g))
    rw [mul_comm g c,mul_left_comm,EuclideanDomain.mul_div_cancel' h₃ h₁]
    exact ht
  rw [mul_comm m x,mul_assoc] at he'
  have hh := common_mul (hx.symm.dvd_of_dvd_mul_left he')
  rwa [EuclideanDomain.mul_div_cancel' h₃ h₁] at hh

lemma cross_distinct {a : K[X]} (hc : (Q*c).Monic) (hb : (Q*b).Monic)
    (hd : (Q*c).natDegree = (Q*b).natDegree)
    (hg : common m (Q*c) = common m (Q*b)) (hx : IsCoprime x (Q*c))
    (hne : Q*c ≠ Q*b) : ¬ Q*c*b ∣ (b*(m*x)-c*(m*a)) := by
  intro h
  apply hne
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le hc hb _ hd.ge
  apply reduced_dvd hc.ne_zero hg hx (y := a)
  convert mul_dvd_mul (dvd_refl Q) h using 1 <;> ring

variable [Fintype K] {ψ : K → ℂ} {d n : ℕ}

lemma cross_sum (hψ : Good ψ) (hQ : Q.Monic) {a : K[X]}
    (hc : c ∈ mods Q d) (hb : b ∈ mods Q d) (hn : n = d+(d-Q.natDegree))
    (hg : common m c = common m b) (hx : IsCoprime x c) (hne : c ≠ b) :
    (∑ H ∈ V K n, E ψ c (H*m*x)*conj (E ψ b (H*m*a))) = 0 := by
  obtain ⟨⟨hc,hd⟩,c,rfl⟩ := mem_mods.mp hc
  obtain ⟨⟨hb,he⟩,b,rfl⟩ := mem_mods.mp hb
  have hc' := Monic.of_mul_monic_left hQ hc
  have hb' := Monic.of_mul_monic_left hQ hb
  have hh := cross_distinct (a := a) hc hb (hd.trans he.symm) hg hx hne
  have hm : (Q*c*b).natDegree = n := by
    rw [natDegree_mul hc.ne_zero hb'.ne_zero,hd,hn]
    rw [natDegree_mul hQ.ne_zero hb'.ne_zero] at he
    omega
  suffices hz : ∀ H : K[X], E ψ (Q*c) (H*m*x)*conj (E ψ (Q*b) (H*m*a)) =
      E ψ (Q*c*b) (H*(b*(m*x)-c*(m*a))) by
    rw [sum_congr rfl (fun H _ => hz H),← hm,CuspFiber.full ψ hψ.add hψ.norm hψ.nontrivial
      _ _ (mul_ne_zero hc.ne_zero hb'.ne_zero),ite_eq_right hh]
  intro H
  rw [mul_sub,hψ.E_sub,← CuspFiber.mult_char ψ hb' hc.ne_zero,
    ← CuspFiber.mult_char ψ hc' hb.ne_zero]
  rw [mul_comm b (Q*c),show c*(Q*b)=Q*c*b by ring, show b*(H*m*x)=H*(b*(m*x)) by ring, show c*(H*m*a)=H*(c*(m*a)) by ring]

end DSWBlock

end

end zFractions

section zTones

/-! Orthogonality between moduli on translating the determinant. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical ComplexConjugate
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {c b Q m : K[X]} {d n j : ℕ}

def tone (ψ : K → ℂ) (c H m : K[X]) (j : ℕ) (f : K[X] → ℂ) (Z : K[X]) : ℂ :=
  ∑ l ∈ V K j, f l * Kl ψ c ((H+Z)*m) l

def amp (ψ : K → ℂ) (c H m : K[X]) (j : ℕ) (f : K[X] → ℂ) (x : K[X]) : ℂ :=
  invSum c (ft ψ c (cut (V K j) f)) x * E ψ c (H*m*x)

lemma tone_eq (hψ : Good ψ) (hj : j ≤ c.natDegree) (H m : K[X])
    (f : K[X] → ℂ) (Z : K[X]) :
    tone ψ c H m j f Z =
      ∑ x ∈ V K c.natDegree, amp ψ c H m j f x * E ψ c (Z*m*x) := by
  rw [tone,kl_ft hψ hj,ft]
  refine sum_congr rfl fun x _ => ?_
  rw [add_mul,add_mul,hψ.E_add,amp,← mul_assoc (invSum _ _ _)]

lemma amp_zero {x : K[X]} (hx : ¬ IsCoprime x c) (H m : K[X]) (f : K[X] → ℂ) :
    amp ψ c H m j f x = 0 := by
  unfold amp invSum
  rw [sum_eq_zero (fun _ _ => ite_eq_right (fun h => hx (coprime_of_inv h))),zero_mul]

lemma tone_orth (hψ : Good ψ) (hQ : Q.Monic) (hj : j ≤ d)
    (hc : c ∈ mods Q d) (hb : b ∈ mods Q d) (hn : n = d+(d-Q.natDegree))
    (hg : common m c = common m b) (hne : c ≠ b) (H : K[X]) (f : K[X] → ℂ) :
    (∑ Z ∈ V K n, tone ψ c H m j f Z * conj (tone ψ b H m j f Z)) = 0 := by
  have hjc := hj.trans_eq (mem_mods.mp hc).1.2.symm
  have hjb := hj.trans_eq (mem_mods.mp hb).1.2.symm
  simp_rw [tone_eq hψ hjc,tone_eq hψ hjb,map_sum,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : IsCoprime x c
  · rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    calc
      _ = (∑ Z ∈ V K n, E ψ c (Z*m*x)*conj (E ψ b (Z*m*a))) *
          (amp ψ c H m j f x * conj (amp ψ b H m j f a)) := by
            rw [sum_mul]
            refine sum_congr rfl fun Z _ => ?_
            rw [map_mul]
            ring
      _ = 0 := by rw [cross_sum hψ hQ hc hb hn hg hx hne,zero_mul]
  · simp [amp_zero hx]

lemma orth_mass {α β : Type} (T : Finset α) (S : Finset β) (g : β → α → ℂ)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (∑ z ∈ T, g a z * conj (g b z)) = 0) :
    (∑ z ∈ T, ‖∑ a ∈ S, g a z‖^2) = ∑ a ∈ S, ∑ z ∈ T, ‖g a z‖^2 := by
  apply Complex.ofReal_injective
  rw [mass_cast,Complex.ofReal_sum]
  simp_rw [norm_expand,mass_cast]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm,sum_eq_single_of_mem a ha (fun b hb hn => h a ha b hb hn.symm)]

lemma group_mass (hψ : Good ψ) (hQ : Q.Monic) (hj : j ≤ d)
    (hn : n = d+(d-Q.natDegree)) (hm : m ≠ 0) (H : K[X]) (f : K[X] → ℂ) :
    (∑ Z ∈ V K n, ‖block ψ Q (H+Z) j d f m‖^2) ≤
      ((divs m).card : ℝ) * ∑ c ∈ mods Q d, mass (V K n) (tone ψ c H m j f) := by
  have hh : ∀ c ∈ mods Q d, common m c ∈ divs m :=
    fun _ hc => (divs_mem hm).mpr ⟨common_monic _ (mem_mods.mp hc).1.1.ne_zero,
      common_dvd_left _ _⟩
  let S := fun g => (mods Q d).filter (fun c => common m c = g)
  calc
    _ ≤ ∑ Z ∈ V K n, ((divs m).card : ℝ) * ∑ g ∈ divs m,
        ‖∑ c ∈ S g, tone ψ c H m j f Z‖^2 := by
      refine sum_le_sum fun Z _ => ?_
      rw [block_eq,← sum_fiberwise_of_maps_to hh]
      exact cs_sum_sq _ (fun g => ∑ c ∈ S g, tone ψ c H m j f Z)
    _ = _ := by
      rw [← mul_sum,sum_comm,← sum_fiberwise_of_maps_to hh]
      congr 1
      refine sum_congr rfl fun g _ => orth_mass _ _ (fun c => tone ψ c H m j f) ?_
      intro c hc b hb hne
      obtain ⟨hc,hg⟩ := mem_filter.mp hc
      obtain ⟨hb,hg'⟩ := mem_filter.mp hb
      exact tone_orth hψ hQ hj hc hb hn (hg.trans hg'.symm) hne H f

end DSWBlock

end

end zTones

section zAverageOne

/-! Period of an individual translated sum and its exact multiplicity cost. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {ψ : K → ℂ} {c m v : K[X]} {d n j : ℕ}

lemma lift_real (hv : v ≠ 0) (hn : v.natDegree ≤ n) (g : K[X] → ℝ) :
    (∑ z ∈ V K n, g z) =
      ∑ t ∈ V K (n-v.natDegree), ∑ z ∈ V K v.natDegree, g (z+v*t) := by
  have he := CuspFiber.lifts (X^(n-v.natDegree) : K[X]) v
    (monic_X_pow _).ne_zero hv (fun z => (g z : ℂ))
  rw [natDegree_mul (monic_X_pow _).ne_zero hv,natDegree_X_pow,Nat.sub_add_cancel hn,
    sum_comm (s := V K v.natDegree)] at he
  apply Complex.ofReal_injective
  push_cast
  exact he

omit [Fintype K] in
lemma degree_period (hc : c ≠ 0) (m : K[X]) :
    c/common m c ≠ 0 ∧ (common m c).natDegree+(c/common m c).natDegree=c.natDegree := by
  have hg := (common_monic m hc).ne_zero
  have he := EuclideanDomain.mul_div_cancel' hg (common_dvd_right m c)
  have hz := right_ne_zero_of_mul (he.symm ▸ hc : common m c * (c/common m c) ≠ 0)
  exact ⟨hz, by rw [← natDegree_mul hg hz,he]⟩

lemma inj_period (hc : c ≠ 0) (m H w : K[X]) :
    Set.InjOn (fun z => (H+(z+w))*m % c) ↑(V K (c/common m c).natDegree) := by
  intro x hx y hy he
  apply (dvd_sub_iff (degree_period hc m).1 hx hy).mp
  apply reduced_period hc
  rw [show m*(x-y)=(H+(x+w))*m-(H+(y+w))*m by ring,
    ← EuclideanDomain.mod_eq_zero, Polynomial.sub_mod, sub_eq_zero]
  exact he

lemma weight_common (hc : c ≠ 0) (m : K[X]) :
    (Fintype.card K : ℝ)^(common m c).natDegree ≤ weight c m := by
  have hb := (divs_mem hc).mpr ⟨common_monic m hc,common_dvd_right m c⟩
  have he := single_le_sum (s := divs c) (f := fun b =>
    if b ∣ m then (Fintype.card K : ℝ)^b.natDegree else 0)
    (fun _ _ => by split <;> positivity) hb
  rwa [ite_eq_left (common_dvd_left _ _)] at he

lemma tone_bound (hψ : Good ψ) (hc : c ≠ 0) (hj : j ≤ c.natDegree)
    (hn : c.natDegree ≤ n) (H m : K[X]) (f : K[X] → ℂ) :
    mass (V K n) (tone ψ c H m j f) ≤
      (Fintype.card K : ℝ)^(n+c.natDegree)*mass (V K j) f * weight c m := by
  let v := c/common m c
  obtain ⟨hv,hd⟩ := degree_period hc m
  change (common m c).natDegree+v.natDegree=c.natDegree at hd
  have hle : v.natDegree ≤ n := by omega
  have hf := mass_nonneg (V K j) f
  calc
    _ ≤ (V K (n-v.natDegree)).card •
        ((Fintype.card K : ℝ)^(2*c.natDegree)*mass (V K j) f) := by
      rw [mass,lift_real hv hle]
      refine sum_le_card_nsmul _ _ _ fun t _ => ?_
      exact single_bound hψ hc (V K v.natDegree)
        (fun z => (H+(z+v*t))*m) (inj_period hc m H (v*t)) hj f
    _ = (Fintype.card K : ℝ)^(n+c.natDegree)*mass (V K j) f *
        (Fintype.card K : ℝ)^(common m c).natDegree := by
      rw [CuspWindow.count,nsmul_eq_mul,Nat.cast_pow,← mul_assoc,← pow_add,
        mul_right_comm _ (mass _ _),← pow_add,show n-v.natDegree+2*c.natDegree =
          n+c.natDegree+(common m c).natDegree by omega]
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_common hc _) (by positivity)

end DSWBlock

end

end zAverageOne

section zContent

/-! The monic gcd in the first column. A full column has a bounded number
of possible second columns at a specified determinant. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] {s u v : ℕ} {H a b c d : K[X]} {M N : Arr K[X]}

def content (M : Arr K[X]) := common M.a M.c

lemma content_dvd (M : Arr K[X]) : content M ∣ M.det :=
  dvd_sub (dvd_mul_of_dvd_left (common_dvd_left _ _) _)
    (dvd_mul_of_dvd_right (common_dvd_right _ _) _)

lemma content_monic (h : M.det ≠ 0) : (content M).Monic := by
  apply monic_normalize
  intro hh
  have hz : content M = 0 := by rw [content,common,hh,normalize_zero]
  exact h (zero_dvd_iff.mp (hz ▸ content_dvd M))

lemma content_rev (h : M.det ≠ 0) (ha : M.a ≠ 0) : common M.c M.a=content M := by
  have hd : content M ∣ common M.c M.a :=
    dvd_common (common_dvd_right _ _) (common_dvd_left _ _)
  have he : common M.c M.a ∣ content M :=
    dvd_common (common_dvd_right _ _) (common_dvd_left _ _)
  exact eq_of_monic_of_dvd_of_natDegree_le (content_monic h)
    (common_monic M.c ha) hd (natDegree_le_of_dvd he (content_monic h).ne_zero)

lemma Tight.first (h : Tight u v s 0 M) :
    (M.a ≠ 0 ∧ M.a.natDegree+s=u) ∨ (M.c ≠ 0 ∧ M.c.natDegree+s=v) := by
  by_cases hh : rim u s M.a = 0
  · right
    apply h.c.top
    intro hc
    exact h.full (by simp [Arr.det,edge,hh,hc])
  exact .inl (h.a.top hh)

lemma Tight.content_le (h : Tight u v s 0 M) (hv : v ≤ u) :
    (content M).natDegree+s ≤ u := by
  rcases h.first with ⟨ha,he⟩|⟨hc,he⟩
  · have hh := natDegree_le_of_dvd (common_dvd_left M.a M.c) ha
    unfold content
    omega
  have hh := natDegree_le_of_dvd (common_dvd_right M.a M.c) hc
  unfold content
  omega

lemma same_col (hd : M.det=N.det) (ha : M.a=N.a) (hc : M.c=N.c) :
    M.a*(M.d-N.d) = M.c*(M.b-N.b) := by
  rw [Arr.det,Arr.det,← ha,← hc] at hd
  linear_combination hd

lemma dvd_same_b (hd : M.det=N.det) (ha : M.a=N.a) (hc : M.c=N.c) (hn : M.a ≠ 0) :
    M.a/common M.c M.a ∣ M.b-N.b := by
  apply reduced_period hn
  rw [← same_col hd ha hc]
  exact dvd_mul_right _ _

lemma dvd_same_d (hd : M.det=N.det) (ha : M.a=N.a) (hc : M.c=N.c) (hn : M.c ≠ 0) :
    M.c/content M ∣ M.d-N.d := by
  apply reduced_period hn
  rw [same_col hd ha hc]
  exact dvd_mul_right _ _

variable [Fintype K]

lemma line_card {X : Type} (S : Finset X) (f : X → K[X]) (hf : Set.InjOn f ↑S)
    {p : K[X]} (hp : p ≠ 0) {a : K[X]}
    (hh : ∀ x ∈ S, p ∣ f x-a ∧ Slot u 0 (f x-a)) :
    S.card ≤ Fintype.card K ^ (u+1-p.natDegree) := by
  rw [← CuspWindow.count]
  apply card_le_card_of_injOn (fun x => (f x-a)/p)
  · intro x hx
    obtain ⟨hd,he⟩ := hh x hx
    by_cases hz : f x-a=0
    · simp only [hz,EuclideanDomain.zero_div]
      exact zero_mem _ _
    have hm := EuclideanDomain.mul_div_cancel' hp hd
    have hne : (f x-a)/p ≠ 0 := right_ne_zero_of_mul (show p*((f x-a)/p) ≠ 0 by rw [hm]; exact hz)
    have hdeg := natDegree_mul hp hne
    rw [hm] at hdeg
    have := he.resolve_left hz
    exact mem_iff.mpr (.inr (by dsimp; omega))
  intro x hx y hy h
  have he := congrArg (p*·) h
  rw [EuclideanDomain.mul_div_cancel' hp (hh x hx).1,
    EuclideanDomain.mul_div_cancel' hp (hh y hy).1] at he
  exact hf hx hy (sub_left_injective he)

end DSWBlock

end

end zContent

section zColCount

/-! Cardinality bound for a fiber of the first-column map. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {s u v : ℕ} {H g : K[X]}
variable {M : Arr K[X]} {S : Finset (Arr K[X])}

lemma first_card (h : Tight u v s 0 M)
    (hs : ∀ N ∈ S, N.det=M.det ∧ Shape u v s 0 N ∧ N.a=M.a ∧ N.c=M.c) :
    S.card ≤ Fintype.card K ^ (s+(content M).natDegree+1) := by
  rcases h.first with ⟨ha,he⟩|⟨hc,he⟩
  · obtain ⟨hp,hd⟩ := degree_period ha M.c
    rw [← content_rev h.deg.1 ha]
    rw [show s+(common M.c M.a).natDegree+1=u+1-(M.a/common M.c M.a).natDegree by omega]
    apply line_card S Arr.b _ hp (a := M.b)
    · intro N hN
      obtain ⟨h₁,h₂,h₃,h₄⟩ := hs _ hN
      exact ⟨dvd_neg.mp (by rw [neg_sub]; exact dvd_same_b h₁.symm h₃.symm h₄.symm ha),
        h₂.b.sub h.b⟩
    intro N hn P hp hh
    obtain ⟨hd,_,ha',hc'⟩ := hs _ hn
    obtain ⟨hd',_,ha'',hc''⟩ := hs _ hp
    have hx := same_col (hd.trans hd'.symm) (ha'.trans ha''.symm) (hc'.trans hc''.symm)
    change N.b=P.b at hh
    rw [hh,sub_self,mul_zero,ha',mul_eq_zero] at hx
    exact Arr.ext (ha'.trans ha''.symm) hh (hc'.trans hc''.symm)
      (sub_eq_zero.mp (hx.resolve_left ha))
  obtain ⟨hp,hd⟩ := degree_period hc M.a
  change (content M).natDegree+(M.c/content M).natDegree=M.c.natDegree at hd
  rw [show s+(content M).natDegree+1=v+1-(M.c/content M).natDegree by omega]
  apply line_card S Arr.d _ hp (a := M.d)
  · intro N hN
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs _ hN
    exact ⟨dvd_neg.mp (by rw [neg_sub]; exact dvd_same_d h₁.symm h₃.symm h₄.symm hc),
      h₂.d.sub h.d⟩
  intro N hn P hp hh
  obtain ⟨hd,_,ha',hc'⟩ := hs _ hn
  obtain ⟨hd',_,ha'',hc''⟩ := hs _ hp
  exact arr_eq_of_acd (hd.trans hd'.symm) (by rw [hc'']; exact hc)
    (ha'.trans ha''.symm) (hc'.trans hc''.symm) hh

lemma slot_multiple {x : K[X]} (hx : Slot u s x) (hg : g ≠ 0) (hd : g ∣ x) :
    x ∈ (V K (u+1-(s+g.natDegree))).image (g*·) := by
  obtain ⟨a,rfl⟩ := hd
  refine mem_image.mpr ⟨a,mem_iff.mpr ?_,rfl⟩
  by_cases ha : a=0
  · exact .inl ha
  have hd := hx.resolve_left (mul_ne_zero hg ha)
  rw [natDegree_mul hg ha] at hd
  exact .inr (by omega)

def firstSet (u v s : ℕ) (g : K[X]) :=
  (V K (u+1-(s+g.natDegree))).image (g*·) ×ˢ
    (V K (v+1-(s+g.natDegree))).image (g*·)

lemma firstSet_mem (h : Tight u v s 0 M) :
    (M.a,M.c) ∈ firstSet u v s (content M) := by
  have hg := (content_monic h.deg.1).ne_zero
  exact mem_product.mpr ⟨slot_multiple h.a hg (common_dvd_left _ _),
    slot_multiple h.c hg (common_dvd_right _ _)⟩

lemma firstSet_card (u v s : ℕ) (g : K[X]) :
    (firstSet u v s g).card ≤
      Fintype.card K ^ ((u+1-(s+g.natDegree))+(v+1-(s+g.natDegree))) := by
  rw [firstSet,card_product,pow_add,← CuspWindow.count,← CuspWindow.count]
  exact Nat.mul_le_mul card_image_le card_image_le

end DSWBlock

end

end zColCount

section zBasisCount

/-! A determinant-sensitive count of all reduced polynomial bases. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {s u v : ℕ} {H g : K[X]}
variable {S : Finset (Arr K[X])}

lemma bases_content_card (hv : v ≤ u)
    (h : ∀ N ∈ S, N.det=H ∧ Tight u v s 0 N ∧ content N=g) :
    S.card ≤ Fintype.card K^(u+3+(v-s)) := by
  by_cases he : S.Nonempty
  · obtain ⟨N,hN⟩ := he
    obtain ⟨_,h₁,h₂⟩ := h _ hN
    have hs := h₁.content_le hv
    rw [h₂] at hs
    let f : Arr K[X] → K[X] × K[X] := fun N => (N.a,N.c)
    have hm : ∀ N ∈ S, f N ∈ firstSet u v s g := by
      intro M hM
      rw [← (h M hM).2.2]
      exact firstSet_mem (h M hM).2.1
    have hx (x) (_ : x ∈ firstSet u v s g) :
        (S.filter (fun N => f N=x)).card ≤ Fintype.card K^(s+g.natDegree+1) := by
      by_cases he : (S.filter (fun N => f N=x)).Nonempty
      · obtain ⟨M,hM⟩ := he
        obtain ⟨hM,he⟩ := mem_filter.mp hM
        obtain ⟨hd,ht,hg⟩ := h _ hM
        rw [← hg]
        apply first_card ht
        intro L hL
        obtain ⟨hL,he'⟩ := mem_filter.mp hL
        obtain ⟨hd',ht',_⟩ := h _ hL
        exact ⟨hd'.trans hd.symm,ht'.toShape,congrArg Prod.fst (he'.trans he.symm),
          congrArg Prod.snd (he'.trans he.symm)⟩
      simp [not_nonempty_iff_eq_empty.mp he]
    apply (card_le_mul_card_image_of_maps_to hm _ hx).trans
    apply (Nat.mul_le_mul_left _ (firstSet_card u v s g)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  simp [not_nonempty_iff_eq_empty.mp he]

lemma bases_card (hv : v ≤ u) (s : ℕ) (hn : H ≠ 0) :
    (bases u v s 0 H).card ≤ Fintype.card K^(u+3+(v-s)) * (divs H).card := by
  have hm : ∀ N ∈ bases u v s 0 H, content N ∈ divs H := by
    intro N hN
    obtain ⟨hd,ht⟩ := mem_bases.mp hN
    exact (divs_mem hn).mpr ⟨content_monic ht.deg.1,hd ▸ content_dvd N⟩
  apply card_le_mul_card_image_of_maps_to hm
  intro b _
  apply bases_content_card (H := H) (g := b) hv
  intro N hN
  obtain ⟨hN,hb⟩ := mem_filter.mp hN
  obtain ⟨hd,ht⟩ := mem_bases.mp hN
  exact ⟨hd,ht,hb⟩

lemma framed_card (hv : v ≤ u) (s : ℕ) (hn : H ≠ 0) (D : Arr K) :
    (framed u v s 0 H D).card ≤ Fintype.card K^(u+3+(v-s)) * (divs H).card :=
  (card_filter_le _ _).trans (bases_card hv s hn)

end DSWBlock

end

end zBasisCount

section zLocalCount

/-! Counting gives the finite bound unless the determinant exceeds the
available height by a large amount. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K]
variable {Q H : K[X]} {s u v m : ℕ}

lemma divs_neg (hn : H ≠ 0) : divs (-H)=divs H := by
  ext
  simp only [divs_mem (neg_ne_zero.mpr hn),divs_mem hn,dvd_neg]

namespace Plane
variable {R : Type} [CommRing R] [Fintype R] (π : K[X] →+* R)

lemma hecke_count (hn : H ≠ 0) (hH : IsUnit (π H)) (s : ℕ)
    (hv : v ≤ u) (D : Arr K) (F : Vec R) :
    ‖hecke π u v s 0 H D F‖ ≤
      (Fintype.card K:ℝ)^(u+3+(v-s))*((divs H).card:ℝ)*‖F‖ := by
  have h := Nat.cast_le (α := ℝ) |>.mpr (framed_card hv s hn D)
  rw [Nat.cast_mul,Nat.cast_pow] at h
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h (norm_nonneg F))
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun B hB => le_of_eq ?_
  have hd := (mem_bases.mp (mem_filter.mp hB).1).1
  exact op_norm π (by rwa [hd]) F

lemma local_count (hn : H ≠ 0) (hH : IsCoprime Q H) (hm : H.natDegree ≤ s+2*m) :
    FiniteBound Q s H ((Fintype.card K:ℝ)^(3+m)*((divs H).card:ℝ)) := by
  intro _ u v hv D F _ _
  by_cases he : (framed u v s 0 (-H) D).Nonempty
  · obtain ⟨B,hB⟩ := he
    obtain ⟨hd,hg⟩ := mem_bases.mp (mem_filter.mp hB).1
    have ht := hg.deg.2
    rw [hd,natDegree_neg] at ht
    apply (hecke_count (mk Q) (neg_ne_zero.mpr hn) (unit_mk hH.neg_right) s hv D F).trans
    rw [divs_neg hn,mul_right_comm _ ((divs H).card:ℝ) ((Fintype.card K:ℝ)^u),← pow_add]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (q_ge_one K) (by omega)) (by positivity)
  rw [hecke,not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero]
  positivity

end Plane

lemma ready_count {i j : ℕ} (hn : H ≠ 0) (hH : IsCoprime Q H)
    (hm : H.natDegree ≤ max (Q.natDegree-i) (Q.natDegree-j)+2*m) :
    LocalReady Q H i j ((Fintype.card K:ℝ)^(3+m)*((divs H).card:ℝ)) := by
  intro b hb _
  obtain ⟨hm',hd⟩ := (divs_mem hn).mp hb
  obtain ⟨hb',hle,hs⟩ := quotient_short hn hb
  have hc := coprime_quotient hH hm'.ne_zero hd
  rcases le_total (Q.natDegree-j) (Q.natDegree-i) with h|h
  · left
    refine Plane.FiniteBound.mono (Plane.local_count (m := m) hb' hc (by omega)) ?_
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) (by positivity)
  right
  refine Plane.FiniteBound.mono (Plane.local_count (m := m) hb' hc (by omega)) ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) (by positivity)

end DSWBlock

end

end zLocalCount

section zUnweight

/-! The factors from the input and output stabilizers give the exact degree
normalization, up to a constant depending on the ground field. -/

noncomputable section
open Polynomial Finset CuspWindow
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {H : K[X]} {s t u v : ℕ}

lemma volume_lower (K : Type) [Field K] [Fintype K] (s : ℕ) :
    1 ≤ volume K s * (Fintype.card K:ℝ)^(s+3) := by
  have hc : (autos K s 0).card ≤ Fintype.card K^(s+3+(0-s)) := by
    apply bases_content_card (H := 1) (g := 1) (by omega)
    intro B hB
    have ht := tight_auto hB
    have hl := ht.content_le (by omega)
    exact ⟨(mem_autos.mp hB).1,ht,eq_one_of_monic_natDegree_zero
      (content_monic ht.deg.1) (by omega)⟩
  rw [Nat.zero_sub,add_zero] at hc
  rw [volume,invAut,le_inv_mul_iff₀ (card_autos_pos K s 0),mul_one]
  exact_mod_cast hc

namespace Plane

lemma pin_scale (hh : H.natDegree+s+t=2*u) :
    rootSize H ^ 2 ≤ volume K s * volume K t *
      (((Fintype.card K:ℝ)^3 * (Fintype.card K:ℝ)^u)^2) := by
  let q := (Fintype.card K:ℝ)
  have he : (q^3*q^u)^2 = q^(s+3)*q^(t+3)*q^H.natDegree := by
    rw [← pow_add,← pow_mul,← pow_add,← pow_add]
    congr 1
    omega
  have hl := one_le_mul_of_one_le_of_one_le (volume_lower K s) (volume_lower K t)
  rw [mul_mul_mul_comm] at hl
  rw [rootSize_sq,he,← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hl

lemma unweight {x y T : ℝ} (ht : 0 ≤ T) (hy : 0 ≤ y) (hh : H.natDegree+s+t=2*u)
    (h : volume K s * (volume K t*x)^2 ≤ (T*rootSize H)^2 * (volume K t*y^2)) :
    x ≤ (Fintype.card K:ℝ)^3 * T * (Fintype.card K:ℝ)^u * y := by
  have hs := volume_pos K s
  have hv := volume_pos K t
  apply le_of_sq_le_sq _ (by positivity)
  apply (mul_le_mul_iff_right₀ (show 0 < volume K s * volume K t^2 by positivity)).mp
  calc
    _ = volume K s * (volume K t*x)^2 := by ring
    _ ≤ _ := h
    _ = rootSize H^2 * (T^2 * volume K t * y^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pin_scale hh) (by positivity)
    _ = _ := by ring

end Plane
end DSWBlock

end

end zUnweight

section zPrimeCap

/-! Restricting the product bound to one height and frame yields LocalCap.
Only the prime bounds at divisors of the determinant are used. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
variable {π : K[X] →+* R} {H : K[X]} {F : Vec R}

lemma cap_pin (ht : Tame π H) (hh : H ≠ 0) (hu : IsUnit (π H))
    (hf : Regular F) (hf₀ : total F=0) (s t : ℕ) (D : Arr K) :
    volume K s * (volume K t *
      ‖hecke π (t+drift s t H) (drift s t H) s 0 H D F‖)^2 ≤
    (((divs H).card:ℝ)*rootSize H)^2 * (volume K t*‖F‖^2) := by
  let n := s+t+1+H.natDegree
  have hb := move_norm ht hh hu (pin_clean hf hf₀ t D) (pin_stops t D F)
    (show t+1+H.natDegree ≤ n by unfold n; omega)
  have hl := (normN_eval (move π H (pin t D F)) (show s<n by unfold n; omega) 1).trans
    (pow_le_pow_left₀ (normN_pos _ _) hb 2)
  rw [pin_at,norm_smul,Real.norm_eq_abs,abs_of_pos (volume_pos K t),mul_pow _ (normN n _),
    pin_norm (show t<n by unfold n; omega)] at hl
  exact hl

theorem prime_cap (ht : Tame π H) (hh : H ≠ 0) (hu : IsUnit (π H)) (s : ℕ) :
    LocalCap π s 0 H ((Fintype.card K:ℝ)^3 * ((divs H).card:ℝ)) := by
  intro u v hv D F hf hf₀
  by_cases he : (framed u v s 0 H D).Nonempty
  · obtain ⟨B,hB⟩ := he
    obtain ⟨hd,hg⟩ := mem_bases.mp (mem_filter.mp hB).1
    have he := hg.deg.2
    rw [hd,add_zero] at he
    have he' : drift s (u-v) H = v := by unfold drift; omega
    have g := cap_pin ht hh hu hf hf₀ s (u-v) D
    rw [he',Nat.sub_add_cancel hv] at g
    exact unweight (by positivity) (norm_nonneg F) (by omega) g
  rw [hecke,not_nonempty_iff_eq_empty.mp he,sum_empty,norm_zero]
  positivity

end DSWBlock.Plane

end

end zPrimeCap

section zAtPrimes

/-! Two independent sufficient spectral tests, at infinity and at the
prime divisors of the determinant. -/

noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical
namespace DSWBlock
variable {K : Type} [Field K] [Fintype K] {Q H : K[X]} {ψ : K → ℂ} {ε : ℝ}

def TameAt (Q H : K[X]) : Prop :=
  ∀ [Fintype (AdjoinRoot Q)], Plane.Tame (mk Q) H

def AllPrimes (Q : K[X]) : Prop :=
  ∀ [Fintype (AdjoinRoot Q)], ∀ P : K[X], Irreducible P → P.Monic → IsCoprime Q P →
    Plane.PrimeBound (mk Q) P

lemma AllPrimes.at_determinant (ha : AllPrimes Q) (hc : IsCoprime Q H) : TameAt Q H := by
  intro _ P hp hi hm
  obtain ⟨A,rfl⟩ := hp
  exact ha P hi hm hc.of_mul_right_left

lemma TameAt.cap (ht : TameAt Q H) (hh : H ≠ 0) (hc : IsCoprime Q H) (s : ℕ) :
    Plane.FiniteBound Q s H ((Fintype.card K:ℝ)^3*((divs H).card:ℝ)) := by
  intro _
  rw [← divs_neg hh]
  exact Plane.prime_cap (fun P hp => ht P (dvd_neg.mp hp)) (neg_ne_zero.mpr hh)
    (Plane.unit_mk hc.neg_right) s

lemma TameAt.ready (ht : TameAt Q H) (hh : H ≠ 0) (hc : IsCoprime Q H) (i j d : ℕ) :
    LocalReady Q H i j (localRate ((Fintype.card K:ℝ)^3) 0 H d) := by
  intro b hb _
  obtain ⟨hm,hd⟩ := (divs_mem hh).mp hb
  obtain ⟨hn,_,hs⟩ := quotient_short hh hb
  have ht' : TameAt Q (H/b) := by
    intro _
    exact Plane.Tame.dvd ht (show H/b ∣ H from
      ⟨b,by rw [mul_comm,EuclideanDomain.mul_div_cancel' hm.ne_zero hd]⟩)
  left
  refine Plane.FiniteBound.mono (ht'.cap hn (coprime_quotient hc hm.ne_zero hd) _) ?_
  rw [localRate,zero_mul,Real.rpow_zero,mul_one]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hs)) (by positivity)

lemma AllPrimes.hecke (ha : AllPrimes Q) : HeckeAt Q ((Fintype.card K:ℝ)^3) :=
  fun s _ _ hh hc => TameAt.cap (AllPrimes.at_determinant ha hc) hh hc s

theorem block_prime (hψ : Good ψ) (ho : Odd (Fintype.card K)) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q H : K[X]) (i j d : ℕ), Q.Monic → LevelGap Q →
    H ≠ 0 → IsCoprime Q H → i ≤ Q.natDegree → j ≤ Q.natDegree → Q.natDegree ≤ d →
    i+j+H.natDegree ≤ 2*d → TameAt Q H →
    ∀ f : K[X] → ℂ, mass ((V K i).erase 0) (block ψ Q H j d f) ≤
      C*(Fintype.card K:ℝ)^(2*(1+ε)*d)*mass (V K j) f := by
  obtain ⟨C,hC,hc⟩ := block_local hψ ho (show 0 < (Fintype.card K:ℝ)^3 by positivity) hε hε
  exact ⟨C,hC,fun Q H i j d hQ hg hn hH hi hj hd hh ht =>
    hc Q H i j d hQ hg hn hH hi hj hd hh (TameAt.ready ht hn hH i j d)⟩

theorem target_of_primes (hψ : Good ψ) (ho : Odd (Fintype.card K))
    (hg : ∀ Q : K[X], Q.Monic → 1 ≤ Q.natDegree → LevelGap Q)
    (hf : ∀ Q : K[X], Q.Monic → 1 ≤ Q.natDegree → AllPrimes Q) : Target ψ :=
  target_of_places hψ ho (show 0 < (Fintype.card K:ℝ)^3 by positivity) hg
    (fun Q hQ h => AllPrimes.hecke (hf Q hQ h))

end DSWBlock

end

end zAtPrimes

section zHighLinks

/-! On an extreme upward jump from positive height the links have a simple
triangular parametrization, valid for every nonzero determinant. -/

noncomputable section
open Polynomial Finset CuspWindow
open scoped Classical
namespace DSWBlock
open Arr
variable {K : Type} [Field K] [Fintype K] {P : K[X]} {s t : ℕ}

def rising (P : K[X]) (x : Kˣ × K[X]) : Arr K[X] :=
  ⟨kc x.1⁻¹ * P,x.2,0,kc x.1⟩

omit [Fintype K] in
lemma rising_inj (P : K[X]) : Function.Injective (rising P) := by
  intro v w h
  apply Prod.ext
  · exact Units.ext (C_injective (congrArg Arr.d h))
  exact congrArg Arr.b h

omit [Fintype K] in
lemma rising_det (P : K[X]) (x : Kˣ × K[X]) : (rising P x).det=P := by
  simp only [rising,det,mul_zero,sub_zero]
  rw [mul_right_comm,inv_kc,one_mul]

lemma rising_set (hp : P ≠ 0) (hs : 0 < s) (ht : t=s+P.natDegree) :
    links s t P = (univ ×ˢ V K (t+1)).image (rising P) := by
  have he : drift s t P = 0 := by unfold drift; omega
  ext B
  rw [mem_links,he,add_zero,mem_image]
  constructor
  · rintro ⟨hd,hb⟩
    have hc := hb.c.resolve_right (by omega)
    have hd₀ : B.d.natDegree=0 := by
      rcases hb.d with h|h
      · rw [h,natDegree_zero]
      omega
    obtain ⟨a,ha⟩ := natDegree_eq_zero.mp hd₀
    rw [det,hc,mul_zero,sub_zero] at hd
    have hn : B.d ≠ 0 := right_ne_zero_of_mul (by rwa [hd] : B.a*B.d ≠ 0)
    have ha' : a ≠ 0 := fun h => hn (by rw [← ha,h,map_zero])
    let u := Units.mk0 a ha'
    have hu : kc u = B.d := ha
    refine ⟨(u,B.b),mem_product.mpr ⟨mem_univ _,hb.b.mem⟩,Arr.ext ?_ rfl hc.symm hu⟩
    change kc u⁻¹*P=B.a
    apply mul_right_cancel₀ hn
    rw [← hu,mul_right_comm,inv_kc,one_mul,hu,hd]
  rintro ⟨⟨u,b⟩,hu,rfl⟩
  have hb := mem_iff.mp (mem_product.mp hu).2
  refine ⟨rising_det _ _,Tight.of_deg ?_ (by rwa [rising_det]) (by rw [rising_det]; omega)⟩
  exact ⟨.inr (by simp only [rising,deg_kc]; omega),(show Slot t 0 (u,b).2 from hb.imp_right (fun _ => by omega)),
    slot_zero _ _,.inr (by simp [rising,kc])⟩

lemma rising_card (hp : P ≠ 0) (hs : 0 < s) (ht : t=s+P.natDegree) :
    (links s t P).card = Fintype.card Kˣ * Fintype.card K^(t+1) := by
  rw [rising_set hp hs ht,card_image_of_injective _ (rising_inj _),card_product,card_univ,
    CuspWindow.count]

lemma positive_autos (K : Type) [Field K] [Fintype K] (hs : 0 < s) :
    (autos K s 0).card = Fintype.card Kˣ * Fintype.card K^(s+1) := by
  have h : autos K s 0 = links s s 1 :=
    Finset.ext fun _ => ⟨link_auto,fun hb => (link_one hb).2⟩
  rw [h,rising_card one_ne_zero hs (by simp)]

lemma link_cost (hp : P ≠ 0) (hs : 0 < s) (ht : t=s+P.natDegree) :
    volume K t * ((links s t P).card:ℝ) = 1 ∧
    volume K s = (Fintype.card K:ℝ)^P.natDegree * volume K t := by
  have ht' : 0<t := by omega
  have he : (autos K t 0).card = (Fintype.card K)^P.natDegree * (autos K s 0).card := by
    rw [positive_autos K ht',positive_autos K hs,mul_left_comm,← pow_add]
    congr 2
    omega
  constructor
  · rw [rising_card hp hs ht,← positive_autos K ht']
    exact inv_mul_cancel₀ (card_autos_pos K _ _).ne'
  rw [volume,volume,invAut,invAut]
  dsimp only
  rw [he,Nat.cast_mul,Nat.cast_pow,mul_inv,mul_inv_cancel_left₀ (by positivity)]

end DSWBlock

end

end zHighLinks
