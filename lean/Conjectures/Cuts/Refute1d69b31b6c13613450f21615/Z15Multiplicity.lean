import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z14Noise
import Conjectures.Cuts.Refute1d69b31b6c13613450f21615.Z13RosterRead

section PartMultiplicity
noncomputable section
namespace Twist
open Osc Complex Metric Set
variable {f g : ℂ → ℂ} {c x y z : ℂ} {r M D q : ℝ}

open scoped ENat
abbrev Occ := ℂ × ℕ
def HasOcc (f : ℂ → ℂ) (p : Occ) : Prop := p.2 < analyticOrderNatAt f p.1

lemma order_finite (h : 0 < analyticOrderNatAt f x) :
    analyticOrderAt f x ≠ ⊤ := by
  intro he
  simp [analyticOrderNatAt,he] at h

lemma order_pos (ha : AnalyticAt ℂ f x) (hz : f x = 0) (hf : analyticOrderAt f x ≠ ⊤) :
    0 < analyticOrderNatAt f x := by
  have he := ha.analyticOrderAt_ne_zero.mpr hz
  rw [← Nat.cast_analyticOrderNatAt hf] at he
  exact pos_of_ne_zero fun ht => he (by rw [ht,Nat.cast_zero])

lemma drop_order (hx : f x = 0) (h : AnalyticAt ℂ f y) (hn : analyticOrderAt f y ≠ ⊤) :
    analyticOrderNatAt f y = (if x=y then 1 else 0) + analyticOrderNatAt (dslope f x) y := by
  let g (z : ℂ) := z-x
  have he : g*dslope f x = f := funext (drop_zero hx)
  have hg : AnalyticAt ℂ g y := by unfold g;fun_prop
  have ho : analyticOrderAt g y = ((if x=y then 1 else 0 : ℕ):ℕ∞) := by
    by_cases hxy : x=y
    · subst y
      rw [ite_eq_left rfl]
      exact hg.analyticOrderAt_eq_natCast.mpr ⟨fun _ => 1,analyticAt_const,one_ne_zero,
        Filter.Eventually.of_forall fun z => by simp [g]⟩
    rw [ite_eq_right hxy,Nat.cast_zero]
    exact hg.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr (Ne.symm hxy))
  have hh := analyticOrderAt_mul hg (h.dslope x)
  rw [he,ho] at hh
  have hz : analyticOrderAt (dslope f x) y ≠ ⊤ := fun he => hn (by rw [hh,he];simp)
  rw [← Nat.cast_analyticOrderNatAt hn,← Nat.cast_analyticOrderNatAt hz,← Nat.cast_add] at hh
  exact_mod_cast hh

variable {p q' : Occ}
lemma HasOcc.pos (h : HasOcc f p) : 0 < analyticOrderNatAt f p.1 := Nat.zero_lt_of_lt h
lemma HasOcc.zero (h : HasOcc f p) : f p.1 = 0 :=
  apply_eq_zero_of_analyticOrderNatAt_ne_zero h.pos.ne'
lemma HasOcc.finite (h : HasOcc f p) : analyticOrderAt f p.1 ≠ ⊤ := order_finite h.pos
end Twist
end
end PartMultiplicity

section PartTickets
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

open scoped Classical
def tickets (S : Many.Spec K) (j : ℤ) (x : X K) : Finset Occ :=
  (roster S j 4 x).biUnion fun z => (range (mult S x z)).image (fun i => (z,i))
lemma mem_tickets (h : Many.Bench S b j) (x : X K) (i : Occ) :
    i ∈ tickets S j x ↔ i.1 ∈ tile (j:ℝ) 4 ∧ HasOcc (S.bright x) i := by
  obtain ⟨z,r⟩ := i
  simp only [tickets,mem_biUnion,mem_image,mem_range,Prod.mk.injEq,
    roster_mem h x le_rfl,HasOcc,mult]
  constructor
  · rintro ⟨t,ht,s,hs,rfl,rfl⟩;exact ⟨ht.1,hs⟩
  rintro ⟨hz,hr⟩
  exact ⟨z,⟨hz,apply_eq_zero_of_analyticOrderNatAt_ne_zero
    (Nat.zero_lt_of_lt hr).ne'⟩,r,hr,rfl,rfl⟩

lemma sum_tickets {E : Type} [Semiring E] (S : Many.Spec K) (j : ℤ) (x : X K) (f : ℂ → E) :
    (∑ i ∈ tickets S j x, f i.1) = ∑ z ∈ roster S j 4 x, (mult S x z:E)*f z := by
  rw [tickets,sum_biUnion]
  · refine sum_congr rfl fun z hz => ?_
    rw [sum_image (by intro a _ c _ h;exact (Prod.mk.inj h).2)]
    simp [nsmul_eq_mul]
  intro z _ y _ hn
  refine disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨a,ha,ha'⟩ := mem_image.mp hp
  obtain ⟨d,hd,hd'⟩ := mem_image.mp hq
  exact hn (Prod.mk.inj (ha'.trans hd'.symm)).1
end Twist
end
end PartTickets

section PartTransit
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)
variable {K : ℕ} {S U : Many.Spec K} {b : Base} {L T l : ℝ} {j k a : ℤ}

variable {x : X K} {z : ℂ}

lemma way (hk : k ∈ neighbors T j) : k ∈ indices T ∧ distAt j k < 4 :=
  mem_filter.mp hk
lemma home (hj : j ∈ indices T) : j ∈ neighbors T j :=
  mem_filter.mpr ⟨hj,by norm_num [distAt]⟩

lemma nearTile (hk : k ∈ neighbors T j) (hz : z ∈ tile k 1) : z ∈ tile j 4 := by
  have h : |(k:ℝ)-j| < 4 := (way hk).2
  have h' : |k-j| < 4 := by exact_mod_cast h
  have hu : |(k:ℝ)-j| ≤ 3 := by exact_mod_cast (show |k-j| ≤ 3 by omega)
  exact ⟨by linarith [hz.1,abs_sub_le z.re k j],by linarith [hz.2]⟩

lemma roster_sub (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ neighbors T j)
    (x : X K) : roster S k 1 x ⊆ roster S j 4 x := by
  intro z hz
  have he := (roster_mem (h.bench (way hk).1) x (by norm_num)).mp hz
  exact (roster_mem (h.bench hj) x le_rfl).mpr ⟨nearTile hk he.1,he.2⟩

lemma via (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ neighbors T j)
    (x : X K) {E : Type} [Semiring E] (f : ℂ → E) (hf : ∀ z, z ∉ tile k 1 → f z = 0) :
    ∑ z ∈ roster S k 1 x, (mult S x z:E)*f z = ∑ i ∈ tickets S j x, f i.1 := by
  rw [sum_tickets]
  refine sum_subset (roster_sub h hj hk x) fun z hz hn => ?_
  have he := ((roster_mem (h.bench hj) x le_rfl).mp hz).2
  rw [hf z (fun hh => hn ((roster_mem (h.bench (way hk).1) x (by norm_num)).mpr ⟨hh,he⟩)),mul_zero]

lemma transit (h : Many.Hall S b T l) (hj : j ∈ indices T) (hk : k ∈ neighbors T j)
    (x : X K) {f : ℂ → ℂ} (hf : tsupport f ⊆ tile k 1) :
    S.reader k f x = ∑ i ∈ tickets S j x, f i.1 :=
  (roster_read (h.bench (way hk).1) x _ (by norm_num) hf).trans
    (via h hj hk x f fun _ hh => image_eq_zero_of_notMem_tsupport fun h => hh (hf h))
end Twist
end
end PartTransit

section PartPdf
noncomputable section
namespace Twist
open Osc MeasureTheory ProbabilityTheory
open PrimeRows (X coord)

lemma pdf_scaled {s : ℝ} (h : 0 < s) (x : ℝ) :
    pdf s (s*x) = s⁻¹ * gaussianPDFReal 0 2 x := by
  unfold pdf kG gaussianPDFReal
  push_cast
  rw [show s*x/(2*s)=x/2 by field_simp,show 2*Real.pi*2=4*Real.pi by ring,
    show -((x/2)^2) = -(x-0)^2/(2*2) by ring]
  ring

lemma change1 {s : ℝ} (hs : 0 < s) (c : ℝ) (f : ℝ → ℝ) :
    (∫ g, f (c+s*g) ∂gau) = ∫ z, pdf s (z-c)*f z := by
  rw [← integral_add_left_eq_self (fun z => pdf s (z-c)*f z) c]
  have he := Measure.integral_comp_mul_left (fun z => pdf s (c+z-c)*f (c+z)) s
  simp only [add_sub_cancel_left,pdf_scaled hs,mul_assoc,integral_const_mul,
    abs_of_pos (inv_pos.mpr hs),smul_eq_mul] at he
  rw [gau,integral_gaussianReal_eq_integral_smul (by norm_num)]
  simp only [smul_eq_mul,add_sub_cancel_left]
  exact mul_left_cancel₀ (inv_ne_zero hs.ne') he

lemma heat_lip (x y : ℝ) :
    |Real.exp (-(x^2))-Real.exp (-(y^2))| ≤ 2*|x-y| := by
  have hd (t : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (-(u^2)))
      (Real.exp (-(t^2))*(-(2*t))) t := by
    simpa using! ((hasDerivAt_id' t).pow 2).neg.exp
  have he := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt)
    (C := 2) (fun t _ => by
      rw [(hd t).deriv,Real.norm_eq_abs,abs_mul,abs_neg,abs_mul,abs_of_pos (Real.exp_pos _),
        abs_of_pos (by norm_num : (0:ℝ)<2),Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
      nlinarith [Real.add_one_le_exp (t^2),sq_abs t,sq_nonneg (|t|-1)])
    (Set.mem_univ y) (Set.mem_univ x)
  simpa using he

lemma pdf_lip {s : ℝ} (hs : 0 < s) (x y : ℝ) :
    |pdf s x - pdf s y| ≤ (s⁻¹)^2*|x-y| := by
  rw [pdf,pdf,← mul_sub,abs_mul,abs_of_nonneg (div_nonneg kG_pos.le hs.le)]
  apply (mul_le_mul (div_le_div_of_nonneg_right kG_le hs.le) (heat_lip _ _) (abs_nonneg _)
    (by positivity)).trans
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*s)]
  apply le_of_eq;ring
end Twist
end
end PartPdf

section PartChangeThree
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

def byRows (f : Trio → ℝ) := ∫ a : ℝ, ∫ b : ℝ, ∫ c : ℝ, f (a,b,c)

lemma gauss_rows {f : Trio → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ g, ‖f g‖ ≤ B) :
    (∫ g, f g ∂noise) = ∫ x, ∫ y, ∫ z, f (x,y,z) ∂gau ∂gau ∂gau := by
  have hi := Integrable.of_bound (μ := noise) hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall hb)
  rw [noise,integral_prod _ hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact integral_prod _ (Integrable.of_bound
    ((hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) B
    (Filter.Eventually.of_forall fun g => hb (x,g)))

def triMap (s t u a b : ℝ) (d : ℝ → ℝ) (g : Trio) : Trio :=
  (a+s*g.1,b+t*g.2.1,d (a+s*g.1)+u*g.2.2)
def triD (s t u a b : ℝ) (d : ℝ → ℝ) (z : Trio) :=
  pdf s (z.1-a)*(pdf t (z.2.1-b)*pdf u (z.2.2-d z.1))

lemma change3 {s t u B : ℝ} (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (a b : ℝ) {d : ℝ → ℝ} (hd : Continuous d) {f : Trio → ℝ} (hf : Measurable f)
    (hb : ∀ g, ‖f g‖ ≤ B) :
    (∫ g, f (triMap s t u a b d g) ∂noise) =
      byRows fun z => triD s t u a b d z * f z := by
  rw [gauss_rows (f := fun g => f (triMap s t u a b d g)) (B := B) (hf.comp (show Continuous (triMap s t u a b d) by
    unfold triMap;fun_prop).measurable) (fun g => hb _)]
  change (∫ x, ∫ y, ∫ z, f (a+s*x,b+t*y,d (a+s*x)+u*z) ∂gau ∂gau ∂gau) = _
  rw [change1 hs a (fun A => ∫ y, ∫ z, f (A,b+t*y,d A+u*z) ∂gau ∂gau)]
  unfold byRows
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  dsimp only
  rw [change1 ht b (fun V => ∫ z, f (A,V,d A+u*z) ∂gau),← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  dsimp only
  rw [change1 hu (d A) (fun C => f (A,V,C)),← integral_const_mul,← integral_const_mul]
  simp only [triD,mul_assoc]
end Twist
end
end PartChangeThree

section PartTest
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

def revRows (f : Trio → ℝ) := ∫ c : ℝ, ∫ b : ℝ, ∫ a : ℝ, f (a,b,c)

lemma rows_eq {f : Trio → ℝ} (hi : Integrable f) :
    byRows f = ∫ z, f z := by
  change Integrable f (volume.prod (volume.prod volume)) at hi
  change _ = ∫ z, f z ∂(volume.prod (volume.prod volume))
  rw [integral_prod _ hi]
  refine integral_congr_ae ?_
  filter_upwards [hi.prod_right_ae] with a ha
  exact (integral_prod _ ha).symm

lemma rev_eq {f : Trio → ℝ} (hi : Integrable f) :
    revRows f = ∫ z, f z := by
  change Integrable f (volume.prod (volume.prod volume)) at hi
  change _ = ∫ z, f z ∂(volume.prod (volume.prod volume))
  rw [integral_prod_symm _ hi, integral_prod_symm _ hi.integral_prod_right]
  rfl

structure Test (f : Trio → ℝ) : Prop where
  meas : Measurable f
  int : Integrable f
  bdd : ∃ B : ℝ, ∀ z, ‖f z‖ ≤ B

variable {f : Trio → ℝ}
lemma Test.weight (hf : Test f) {g : Trio → ℝ} {B : ℝ} (hg : Measurable g)
    (hb : ∀ z, ‖g z‖ ≤ B) : Integrable (fun z => g z * f z) :=
  hf.int.bdd_mul hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
end Twist
end
end PartTest

section PartWeighted
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {f : Trio → ℝ} {D : Ω → Trio → ℝ} {B : ℝ}
def pooled (μ : Measure Ω) (D : Ω → Trio → ℝ) (z : Trio) := ∫ x, D x z ∂μ

lemma Test.all (hf : Test f) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : Measurable (Function.uncurry D)) (hb : ∀ x z, ‖D x z‖ ≤ B) :
    Integrable (fun p : Ω × Trio => D p.1 p.2 * f p.2) (μ.prod volume) :=
  (hf.int.comp_snd (μ := μ)).bdd_mul hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hb _ _)
lemma Test.pool_int (hf : Test f) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : Measurable (Function.uncurry D)) (hb : ∀ x z, ‖D x z‖ ≤ B) :
    Integrable (fun z => pooled μ D z * f z) := by
  have he := (hf.all μ hm hb).integral_prod_right
  simp only [integral_mul_const] at he
  exact he
lemma Test.swap (hf : Test f) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : Measurable (Function.uncurry D)) (hb : ∀ x z, ‖D x z‖ ≤ B) :
    (∫ x, ∫ z, D x z * f z ∂volume ∂μ) = ∫ z, pooled μ D z * f z := by
  have h := hf.all μ hm hb
  rw [← integral_prod _ h,integral_prod_symm _ h]
  simp only [pooled,integral_mul_const]
lemma Test.out (hf : Test f) (μ : Measure Ω) [IsFiniteMeasure μ]
    (hm : Measurable (Function.uncurry D)) (hb : ∀ x z, ‖D x z‖ ≤ B) :
    Integrable (fun x => ∫ z, D x z * f z) μ :=
  (hf.all μ hm hb).integral_prod_left
end Twist
end
end PartWeighted

section PartDensityTest
noncomputable section
namespace Twist
open Osc Many Finset MeasureTheory
open PrimeRows (X coord)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {f : Trio → ℝ} {D H : Ω → Trio → ℝ} {B C e : ℝ}

lemma Test.error (hf : Test f) (m : Measurable (Function.uncurry D))
    (h : ∀ x z, ‖D x z‖ ≤ B) (n : Measurable (Function.uncurry H))
    (k : ∀ x z, ‖H x z‖ ≤ C)
    (hp : ∀ z, |pooled μ D z-pooled μ H z| ≤ e) :
    |(∫ x, ∫ z, D x z * f z ∂volume ∂μ) -
        (∫ x, ∫ z, H x z * f z ∂volume ∂μ)| ≤ e*∫ z, |f z| := by
  rw [hf.swap μ m h,hf.swap μ n k,← integral_sub (hf.pool_int μ m h) (hf.pool_int μ n k),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hf.int.abs.const_mul e)
    (Filter.Eventually.of_forall fun z => ?_)).trans_eq (integral_const_mul _ _)
  rw [← sub_mul,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (hp _) (abs_nonneg _)
end Twist
end
end PartDensityTest
