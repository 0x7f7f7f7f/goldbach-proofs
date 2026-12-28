import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.BatchOrbitOrthogonal

section FileOrbitRule

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


structure Rule where
  S : Finset SampleKey
  loc : SampleKey → ℝ
  weight : SampleKey → ℝ → ℂ

def Rule.evaluate (r : Rule) (f : ℝ → ℂ) (x : ℝ) :=
  ∑ i ∈ r.S, r.weight i x * f (r.loc i)

structure Accurate (r : Rule) (R A ε : ℝ) (k : ℕ) (B : ℝ) : Prop where
  large : 1 ≤ A
  wide : 1 ≤ R
  pos : 0 ≤ ε
  card : (r.S.card:ℝ) ≤ A
  loc : ∀ i ∈ r.S, |r.loc i| ≤ R+1
  measure : ∀ i ∈ r.S, Measurable (r.weight i)
  bound : ∀ i ∈ r.S, ∀ x, ‖r.weight i x‖ ≤ A
  error : ∀ (f : ℝ → ℂ), (∀ z, |z| ≤ R+1 → Jet k f z B) →
    ∀ x, |x| ≤ R → ‖r.evaluate f x - f x‖ ≤ ε

variable {R A ε T B C : ℝ} {k j : ℕ}

theorem accurate_of_grid (hr : 1 ≤ R) (ht : 1 ≤ T) (ha : 1 ≤ A) (he : 0 ≤ ε)
    (hj : j+1 ≤ k) (hsize : (2*R*T+2)*(j+1) ≤ A) (hb : C ≤ A)
    (hc : ∀ t ∈ Set.Icc (0:ℝ) 1, ∑ i ∈ range (j+1), |localBasis j i t| ≤ C)
    (hm : (C+1)*B*(T⁻¹)^(j+1) ≤ ε) :
    ∃ r : Rule, Accurate r R A ε k B := by
  refine ⟨⟨samples R T j,nodeAt T j,shapeAt T j⟩,ha,hr,he,
    (card_samples hr ht j).trans hsize,fun _ hi => sample_range ht hi,
    fun i _ => shape_meas T j i,fun _ hi x => (shape_bound hc hi x).trans hb,?_⟩
  intro f hf x hx
  exact (sample_error ht hx hc (fun z hz => (hf z hz).lower hj)).trans hm

lemma power_tail {X A d : ℝ} (hX : 1 ≤ X) (hA : A ≤ X)
    (hd : 1 + ε ≤ d * (k+1:ℝ)) :
    A*((X^d)⁻¹)^(k+1) ≤ X^(-ε) := by
  have hp := zero_lt_one.trans_le hX
  rw [inv_pow,← Real.rpow_mul_natCast hp.le,← Real.rpow_neg hp.le]
  apply le_trans (mul_le_mul_of_nonneg_right hA (by positivity))
  calc
    _ = X ^ (1 + -(d * ((k+1:ℕ):ℝ))) := by rw [Real.rpow_add hp,Real.rpow_one]
    _ ≤ _ := by apply Real.rpow_le_rpow_of_exponent_le hX;push_cast;linarith


variable {X : Gauge} {rho b : ℕ → ℝ} {N : ℕ → ℕ}

theorem slow_rule (hr : Slow X rho) (hb : Slow X b) (hn : Tendsto N atTop atTop)
    (D : ℝ) :
    ∃ a : ℕ → ℝ, Slow X a ∧ ∀ᶠ i in atTop,
      ∃ r : Rule, Accurate r (rho i) (a i) ((X i)^(-D)) (N i) (b i) := by
  apply slow_choice X (P := fun i a => ∃ r : Rule,
    Accurate r (rho i) a ((X i)^(-D)) (N i) (b i))
  intro δ hδ
  let d := δ/2
  have hd := half_pos hδ
  obtain ⟨j,hj⟩ := exists_nat_gt ((1+D)/d)
  have hj' : 1 + D ≤ d * (j+1:ℝ) := by
    rw [div_lt_iff₀ hd] at hj
    unfold d at *
    linarith
  obtain ⟨C,hC,hc⟩ := basis_cost j
  have h₁ := (slow_const X (show 1 ≤ C+1 by linarith)).mul hb
  have h₂ := (((slow_const X (show (1:ℝ) ≤ 2 by norm_num)).mul hr).add
    (slow_const X (show (1:ℝ) ≤ 2 by norm_num))).mul
      (slow_const X (show (1:ℝ) ≤ (j:ℝ)+1 by simp))
  filter_upwards [X.large,hr.large,h₁.small 1 zero_lt_one,h₂.small d hd,
      X.power hδ C,hn.eventually (eventually_ge_atTop (j+1))] with i hx hi hu hv hw hk
  have hx₀ := zero_lt_one.trans_le hx
  have ht : 1 ≤ (X i)^d := Real.one_le_rpow hx hd.le
  rw [Real.rpow_one] at hu
  refine accurate_of_grid hi ht (Real.one_le_rpow hx hδ.le) (by positivity) hk ?_ hw hc
    (power_tail hx hu hj')
  calc
    _ ≤ ((2*rho i+2)*(j+1))*(X i)^d := by
      linarith [mul_le_mul_of_nonneg_right ht (show 0 ≤ (j:ℝ)+1 by positivity)]
    _ ≤ ((X i)^d)*((X i)^d) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ = _ := by rw [← Real.rpow_add hx₀];simp only [d,add_halves]

variable {r : Rule}

lemma Accurate.step (h : Accurate r R A ε k B)
    (f : ℝ → ℂ) (hf : ∀ z, |z| ≤ R+1 → Jet k f z B) {x : ℝ} (hx : |x| ≤ R)
    {t : SampleKey → ℂ} {E : ℝ} (he : 0 ≤ E)
    (ht : ∀ i ∈ r.S, ‖t i - f (r.loc i)‖ ≤ E) :
    ‖(∑ i ∈ r.S, r.weight i x * t i) - f x‖ ≤ A^2*E+ε := by
  have ha := h.large
  apply (norm_sub_le_norm_sub_add_norm_sub _ (r.evaluate f x) _).trans
  refine add_le_add ?_ (h.error f hf _ hx)
  rw [Rule.evaluate,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have h' (i) (hi : i ∈ r.S) :
      ‖r.weight i x*t i-r.weight i x*f (r.loc i)‖ ≤ A*E := by
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (h.bound i hi x) (ht i hi) (norm_nonneg _) (by linarith)
  apply (sum_le_sum h').trans
  rw [sum_const,nsmul_eq_mul,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_right h.card (by positivity)


abbrev TripleKey := SampleKey × SampleKey × SampleKey

def Rule.triples (r : Rule) := r.S ×ˢ r.S ×ˢ r.S

def Rule.weight3 (r : Rule) (i : TripleKey) (x y z : ℝ) :=
  r.weight i.1 x * r.weight i.2.1 y * r.weight i.2.2 z

lemma Accurate.card3 (h : Accurate r R A ε k B) : (r.triples.card:ℝ) ≤ A^3 := by
  rw [Rule.triples,card_product,card_product,Nat.cast_mul,Nat.cast_mul,
    ← mul_assoc,← sq,← pow_succ]
  gcongr
  exact h.card

lemma Accurate.bound3 (h : Accurate r R A ε k B) {i : TripleKey}
    (hi : i ∈ r.triples) (x y z : ℝ) : ‖r.weight3 i x y z‖ ≤ A^3 := by
  simp only [Rule.triples,mem_product] at hi
  have ha := h.large
  rw [Rule.weight3,norm_mul,norm_mul,pow_succ,sq]
  gcongr
  · exact h.bound _ hi.1 _
  · exact h.bound _ hi.2.1 _
  · exact h.bound _ hi.2.2 _

def TripleJet (k : ℕ) (R B : ℝ) (f : ℝ → ℝ → ℝ → ℂ) :=
  ∀ x y z, |x| ≤ R → |y| ≤ R → |z| ≤ R →
    Jet k (fun t => f t y z) x B ∧ Jet k (fun t => f x t z) y B ∧
    Jet k (fun t => f x y t) z B

def Rule.at3 (r : Rule) (f : ℝ → ℝ → ℝ → ℂ) (i : TripleKey) :=
  f (r.loc i.1) (r.loc i.2.1) (r.loc i.2.2)

lemma Accurate.approx3 (h : Accurate r R A ε k B) {f : ℝ → ℝ → ℝ → ℂ}
    (hf : TripleJet k (R+1) B f)
    {x y z : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R) (hz : |z| ≤ R) :
    ‖(∑ i ∈ r.triples, r.weight3 i x y z * r.at3 f i) - f x y z‖ ≤
      A^2*(A^2*ε+ε)+ε := by
  have he := h.pos
  have ha := h.large
  simp only [Rule.triples, sum_product, Rule.weight3, Rule.at3, mul_assoc,← mul_sum]
  apply h.step (fun t => f t y z)
    (fun t ht => (hf t y z ht (by linarith) (by linarith)).1) hx (by positivity)
  intro i hi
  apply h.step (fun t => f (r.loc i) t z)
    (fun t ht => (hf _ t z (h.loc _ hi) ht (by linarith)).2.1) hy he
  intro j hj
  exact h.error (f (r.loc i) (r.loc j))
    (fun t ht => (hf _ _ t (h.loc _ hi) (h.loc _ hj) ht).2.2) z hz


end
end AdjacentPair.Projective

end FileOrbitRule

section FileOrbitPhase

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {r s H u t v w k : ℝ} {η ζ ψ : ℝ → ℂ} {M : ℝ} {c : ℤ}

def ratio (H u t v w : ℝ) := (u*w-t*v)/H

def counter (k u v a b : ℝ) := a*v/(u*k)+b*u/(v*k)

def kernel (ψ : ℝ → ℂ) (H u t v w a b : ℝ) :=
  ψ (ratio H u t v w) * wave (counter (ratio H u t v w) u v a b)

lemma ratio_flip (hr : 0 < r) (hs : 0 < s) (hc : c ≠ 0)
    {x : Space} (hx : aperture r x) :
    ratio (area x) (x.1 1/r) (x.2 1/r)
      ((act (flipAt c hc) x).1 1/s) ((act (flipAt c hc) x).2 1/s) = c/(r*s) := by
  have ha := zero_lt_one.trans_le hx.2.2.1
  rw [ratio,(flip_bottom _ _).1,(flip_bottom _ _).2]
  field_simp
  unfold area
  ring

lemma horiz_flip (hc : c ≠ 0) (x : Space) :
    horiz (act (flipAt c hc) x) = ((c:ℝ)⁻¹*x.1 1)/(-c*x.1 0) := by
  rw [horiz,(flip_bottom _ _).1]
  simp [Matrix.mulVec, dotProduct,Fin.sum_univ_two,flipAt]

lemma counter_cancel (hr : 0 < r) (hs : 0 < s) (hc : c ≠ 0)
    {x : Space} (hx : aperture r x) (hy : 0 < (act (flipAt c hc) x).1 1/s)
    (m n : ℤ) :
    counter (c/(r*s)) (x.1 1/r) ((act (flipAt c hc) x).1 1/s)
       (m/r^2) (n/s^2) + (m*horiz x + -(n*horiz (act (flipAt c hc) x))) = 0 := by
  have h₀ := hr.trans_le hx.1.1
  have h₁ : x.1 0 ≠ 0 := by
    intro ht
    rw [(flip_bottom _ _).1,ht,mul_zero,zero_div] at hy
    exact (lt_irrefl _ hy)
  have hh : (c:ℝ) ≠ 0 := by exact_mod_cast hc
  rw [counter,(flip_bottom _ _).1,horiz_flip,horiz]
  field_simp
  ring


lemma patch_pos (hH : 1 ≤ H) (hu : 1 ≤ u) (ht : t ≤ 1/100)
    (hv : v ∈ Set.Icc 1 2) (hw : 1/16 ≤ w) :
    0 < ratio H u t v w := by
  apply div_pos _ (by linarith)
  have h₁ : (1:ℝ) * (1/16) ≤ u*w :=
    mul_le_mul hu hw (by norm_num) (by linarith)
  have h₂ : t*v ≤ 1/100*2 :=
    mul_le_mul ht hv.2 (by linarith [hv.1]) (by norm_num)
  linarith

lemma patch_cover (hH : H ∈ Set.Icc 1 3) (hu : u ∈ Set.Icc 1 2)
    (ht : t ∈ Set.Icc 0 (1/100)) (hv : v ∈ Set.Icc 1 2)
    (hk : ratio H u t v w ∈ Set.Icc (1/4) 64) : w ∈ Set.Icc (1/8) 194 := by
  have h₀ : 0 < H := zero_lt_one.trans_le hH.1
  have h₁ := (le_div_iff₀ h₀).mp hk.1
  have h₂ := (div_le_iff₀ h₀).mp hk.2
  have h₃ := mul_le_mul ht.2 hv.2 (by linarith [hv.1]) (by norm_num)
  have h₄ := mul_nonneg ht.1 (zero_le_one.trans hv.1)
  constructor
  · by_contra! h
    linarith [hH.1,hu.2,mul_lt_mul_of_pos_left h (zero_lt_one.trans_le hu.1)]
  · by_contra! h
    linarith [hH.2,hu.1,mul_lt_mul_of_pos_left h (zero_lt_one.trans_le hu.1)]

abbrev Profile := ℝ → ℝ → ℝ → ℂ

def winL (r : ℝ) (F : Profile) : Signal :=
  fun x => if aperture r x then (100/(r:ℂ)) * F (area x) (x.1 1/r) (x.2 1/r) else 0

def winR (s : ℝ) (η ζ : ℝ → ℂ) (G : Profile) : Signal :=
  fun x => if area x ∈ Set.Icc 1 3 then
    star (η (x.1 1/s) * ζ (x.2 1/s) / s * G (area x) (x.1 1/s) (x.2 1/s)) else 0

lemma winL_vertical (r : ℝ) (F : Profile) : Vertical (winL r F) := by
  intro t x
  have hh : aperture r (act (move t) x) ↔ aperture r x := by
    simp only [aperture,area_act,(move_bottom _ _).1,(move_bottom _ _).2]
  simp only [winL,hh,area_act,(move_bottom _ _).1,(move_bottom _ _).2]

lemma winR_vertical (s : ℝ) (η ζ : ℝ → ℂ) (G : Profile) :
    Vertical (winR s η ζ G) := by
  intro t x
  simp only [winR,area_act,(move_bottom _ _).1,(move_bottom _ _).2]

def Front (H u t : ℝ) := H ∈ Set.Icc 1 3 ∧ u ∈ Set.Icc 1 2 ∧ t ∈ Set.Icc 0 (1/100)
def Back (H v w : ℝ) := H ∈ Set.Icc 1 3 ∧ v ∈ Set.Icc 1 2 ∧ w ∈ Set.Icc (1/16) 200
def Shape (D : ℝ → ℝ → ℝ → Prop) (F : Profile) (B : ℝ) :=
  0 ≤ B ∧ Measurable (fun z : ℝ × ℝ × ℝ => F z.1 z.2.1 z.2.2) ∧
  ∀ H u t, D H u t → ‖F H u t‖ ≤ B

lemma aperture.front (hr : 0 < r) {x : Space} (h : aperture r x) :
    Front (area x) (x.1 1/r) (x.2 1/r) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.bounds hr
  exact ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩,⟨h₄,h₅⟩⟩


variable {F G : Profile} {B : ℝ}

lemma winL_on {x : Space} (hx : winL r F x ≠ 0) : aperture r x := by
  by_contra hn
  simp [winL,hn] at hx

lemma BumpPair.back (h : BumpPair η ζ M) {x : Space} (hx : winR s η ζ G x ≠ 0) :
    Back (area x) (x.1 1/s) (x.2 1/s) := by
  have hv : η (x.1 1/s) ≠ 0 := by intro ht; simp [winR,ht] at hx
  have hw : ζ (x.2 1/s) ≠ 0 := by intro ht; simp [winR,ht] at hx
  refine ⟨?_,(h.size _ hv).1,(h.edge _ hw).1⟩
  by_contra hn
  simp only [winR,hn,ite_false,ne_eq,not_true_eq_false] at hx

lemma Shape.left (hr : 0 < r) (h : Shape Front F B) :
    SupportAt (winL r F) r 200 (100/r * B) := by
  have hB := h.1
  refine ⟨hr,by norm_num,by positivity,?_,?_⟩
  · apply Measurable.ite (aperture_meas r) _ measurable_const
    exact measurable_const.mul
      (h.2.1.comp (f := fun x : Space => (area x, x.1 1/r,x.2 1/r)) (by unfold area; fun_prop))
  intro x hx
  have hp := winL_on hx
  have hh := hp.front hr
  refine ⟨hp.2.2.1,by linarith [hh.1.2],by linarith [hp.1.1],
    by linarith [hp.1.2],by rw [abs_of_nonneg hp.2.1.1];linarith [hp.2.1.2],?_⟩
  rw [winL,ite_eq_left hp,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
  norm_num
  exact mul_le_mul_of_nonneg_left (h.2.2 _ _ _ hh) (by positivity)

lemma Shape.right (hs : 0 < s) (h : Shape Back G B) (hη : BumpPair η ζ M) :
    SupportAt (winR s η ζ G) s 200 (M/s * B) := by
  have hB := h.1
  have hM := hη.pos
  refine ⟨hs,by norm_num,by positivity,?_,?_⟩
  · apply Measurable.ite _ _ measurable_const
    · exact measurableSet_Icc.preimage (by unfold area; fun_prop)
    exact (continuous_star.measurable.comp) (Measurable.mul
      (((hη.meas.comp (f := fun x : Space => x.1 1/s) (by fun_prop)).mul
        (hη.mask.comp (f := fun x : Space => x.2 1/s) (by fun_prop))).div_const _)
      (h.2.1.comp (f := fun x : Space => (area x,x.1 1/s,x.2 1/s)) (by unfold area; fun_prop)))
  intro x hx
  have hh := hη.back hx
  have hv : η (x.1 1/s) ≠ 0 := by intro ht; simp [winR,ht] at hx
  have hw : ζ (x.2 1/s) ≠ 0 := by intro ht; simp [winR,ht] at hx
  have h₀ := (one_le_div hs).mp hh.2.1.1
  have h₁ := (div_le_iff₀ hs).mp hh.2.1.2
  have h₂ := (le_div_iff₀ hs).mp hh.2.2.1
  have h₃ := (div_le_iff₀ hs).mp hh.2.2.2
  refine ⟨hh.1.1,by linarith [hh.1.2],by linarith,by linarith,
    abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩
  rw [winR,ite_eq_left hh.1,norm_star,norm_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hs]
  have he := mul_le_mul (hη.size _ hv).2 (hη.edge _ hw).2 (norm_nonneg _) (by linarith)
  rw [mul_one] at he
  exact mul_le_mul (div_le_div_of_nonneg_right he hs.le) (h.2.2 _ _ _ hh)
    (norm_nonneg _) (by positivity)


lemma note_ne {x : Space} {m : ℤ} {f : Signal} (hx : note m f x ≠ 0) :
    f x ≠ 0 := by
  change trim (tune m f) x ≠ 0 at hx
  rw [trim_on (trim_narrow _ _ hx),tune] at hx
  exact right_ne_zero_of_mul hx

lemma BumpPair.unit_off (h : BumpPair η ζ M) (hr : 0 < r) (F G : Profile) (m n : ℤ) :
    groupSum 0 (note m (winL r F)) (note n (winR s η ζ G)) = 0 := by
  rw [group_zero (f := note m (winL r F)) (g := note n (winR s η ζ G))
    (trim_narrow _) (trim_narrow _)]
  have he (x : Space) : note m (winL r F) x * star (note n (winR s η ζ G) x) = 0 := by
    by_contra hx
    obtain ⟨hf,hg⟩ := (show note m (winL r F) x ≠ 0 ∧ note n (winR s η ζ G) x ≠ 0 by
      simpa using hx)
    obtain ⟨h₁,h₂,h₃⟩ := (winL_on (note_ne hf)).front hr
    obtain ⟨_,h₄,h₅⟩ := h.back (note_ne hg)
    have ht := patch_pos h₁.1 h₂.1 h₃.2 h₄ h₅.1
    rw [ratio,show x.1 1/r*(x.2 1/s)-x.2 1/r*(x.1 1/s)=0 by ring,zero_div] at ht
    exact lt_irrefl 0 ht
  simp_rw [he,integral_zero]

lemma BumpPair.arch_on (h : BumpPair η ζ M) (hr : 0 < r) (hs : 0 < s)
    (hf : Shape Front F B) (hg : Shape Back G B)
    {m n : ℤ} {hc : c ≠ 0} {x : Space}
    (hx : arch hc (note m (winL r F)) (note n (winR s η ζ G)) x ≠ 0) :
    aperture r x ∧ Back (area x) ((act (flipAt c hc) x).1 1/s)
      ((act (flipAt c hc) x).2 1/s) ∧ 0 < c := by
  obtain ⟨h₁,h₂⟩ := arch_ne hx
  rw [(winL_vertical _ _).note_period (hf.left hr),tune] at h₁
  rw [(winR_vertical _ _ _ _).note_period (hg.right hs h),tune] at h₂
  have hx' := winL_on (right_ne_zero_of_mul h₁)
  have hy := h.back (right_ne_zero_of_mul h₂)
  rw [area_act] at hy
  refine ⟨hx',hy,?_⟩
  obtain ⟨ha,hb,hd⟩ := hx'.front hr
  have ht := patch_pos ha.1 hb.1 hd.2 hy.2.1 hy.2.2.1
  rw [ratio_flip hr hs hc hx'] at ht
  exact_mod_cast (div_pos_iff_of_pos_right (mul_pos hr hs)).mp ht


end
end AdjacentPair.Projective

end FileOrbitPhase

section FileOrbitBridge

namespace AdjacentPair.Projective

open Finset Filter Matrix
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


open MeasureTheory

variable {r s B M ε : ℝ} {η ζ ψ : ℝ → ℂ} {m n c : ℤ} {F G : Profile}

def phase (r s : ℝ) (hc : c ≠ 0) (m n : ℤ) (η ζ : ℝ → ℂ) (x : Space) :=
  let y := act (flipAt c hc) x
  100/((r:ℂ)*s) * (η (y.1 1/s) * ζ (y.2 1/s)) * wave (m*horiz x + -(n*horiz y))

lemma phase_identity (h : BumpPair η ζ M) (hr : 0 < r) (hs : 0 < s)
    (hf : Shape Front F B) (hg : Shape Back G B) (hc : c ≠ 0)
    {x : Space} (hx : aperture r x) (m n : ℤ) :
    arch hc (note m (winL r F)) (note n (winR s η ζ G)) x =
      phase r s hc m n η ζ x *
        (F (area x) (x.1 1/r) (x.2 1/r) *
          G (area x) ((act (flipAt c hc) x).1 1/s) ((act (flipAt c hc) x).2 1/s)) := by
  rw [arch,(winL_vertical _ _).note_period (hf.left hr),
    (winR_vertical _ _ _ _).note_period (hg.right hs h),tune,tune,winL,
    ite_eq_left hx,winR,area_act,ite_eq_left (hx.front hr).1,star_mul,star_star,wave_star]
  simp only [phase,wave_add,div_eq_mul_inv,mul_inv]
  ring

def mainPart (r s : ℝ) (c : ℤ) (η ψ : ℝ → ℂ) : Signal :=
  fun x => 100/((r:ℂ)*s) * ψ (c/(r*s)) * window r s c η x

def Restricted (ψ : ℝ → ℂ) :=
  ∀ y, y ∉ Set.Icc (1/4) 64 → ψ y = 0


lemma main_identity (h : BumpPair η ζ M) (hr : 0 < r) (hs : 0 < s)
    (hψ : Restricted ψ) (hc : c ≠ 0) {x : Space} (hx : aperture r x) (m n : ℤ) :
    mainPart r s c η ψ x =
      phase r s hc m n η ζ x * kernel ψ (area x) (x.1 1/r) (x.2 1/r)
        ((act (flipAt c hc) x).1 1/s) ((act (flipAt c hc) x).2 1/s) (m/r^2) (n/s^2) := by
  rw [mainPart,window,ite_eq_left hx,← (flip_bottom hc _).1,kernel,ratio_flip hr hs hc hx]
  by_cases hv : η ((act (flipAt c hc) x).1 1/s) = 0
  · simp only [phase,hv,mul_zero,zero_mul]
  by_cases hk : (c:ℝ)/(r*s) ∈ Set.Icc (1/4) 64
  · have h' := hx.front hr
    have hv' := (h.size _ hv).1
    have hw := patch_cover h'.1 h'.2.1 h'.2.2 hv'
      (w := (act (flipAt c hc) x).2 1/s) (by rwa [ratio_flip hr hs hc hx])
    have he := wave_add
      (counter (c/(r*s)) (x.1 1/r) ((act (flipAt c hc) x).1 1/s) (m/r^2) (n/s^2))
      (m*horiz x + -(n*horiz (act (flipAt c hc) x)))
    rw [counter_cancel hr hs hc hx (zero_lt_one.trans_le hv'.1) m n,wave_zero] at he
    simp only [phase,h.cover _ hw]
    linear_combination 100/((r:ℂ)*s) * ψ (c/(r*s)) * η ((act (flipAt c hc) x).1 1/s) * he
  simp [hψ _ hk]

lemma main_seed (h : BumpPair η ζ M) (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (ψ : ℝ → ℂ) : Seed (mainPart r s c η ψ) :=
  (window_seed hr hs (show 0 < (c:ℝ) by exact_mod_cast hc) h.meas h.size).smul
    (100/((r:ℂ)*s) * ψ (c/(r*s)))

lemma main_mass (h : BumpPair η ζ M) (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (ψ : ℝ → ℂ) : (∫ x, mainPart r s c η ψ x) = ψ (c/(r*s)) / (c:ℂ) := by
  have h₀ : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h₁ : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h₂ : (c:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold mainPart
  rw [h.integral hr hs (by exact_mod_cast hc),Complex.ofReal_intCast]
  field_simp


variable {α : Type*} {U : Finset α} {f g : α → Profile}

structure Expansion (U : Finset α) (f g : α → Profile) (ψ : ℝ → ℂ)
    (a b B ε : ℝ) : Prop where
  left : ∀ i ∈ U, Shape Front (f i) B
  right : ∀ i ∈ U, Shape Back (g i) B
  error : ∀ H u t v w, Front H u t → Back H v w →
    ‖(∑ i ∈ U, f i H u t * g i H v w) - kernel ψ H u t v w a b‖ ≤ ε

def packetError (U : Finset α) (f g : α → Profile) (r s : ℝ)
    (m n : ℤ) (hc : c ≠ 0) (η ζ ψ : ℝ → ℂ) : Signal :=
  (∑ i ∈ U, arch hc (note m (winL r (f i))) (note n (winR s η ζ (g i)))) -
    mainPart r s c η ψ

lemma Expansion.difference (h : BumpPair η ζ M) (hr : 0 < r) (hs : 0 < s)
    (e : Expansion U f g ψ (m/r^2) (n/s^2) B ε)
    (hψ : Restricted ψ) (hc : c ≠ 0) {x : Space} (hx : aperture r x) :
    packetError U f g r s m n hc η ζ ψ x = phase r s hc m n η ζ x *
      ((∑ i ∈ U, f i (area x) (x.1 1/r) (x.2 1/r) *
        g i (area x) ((act (flipAt c hc) x).1 1/s) ((act (flipAt c hc) x).2 1/s)) -
      kernel ψ (area x) (x.1 1/r) (x.2 1/r)
        ((act (flipAt c hc) x).1 1/s) ((act (flipAt c hc) x).2 1/s) (m/r^2) (n/s^2)) := by
  rw [packetError,Pi.sub_apply,Finset.sum_apply,main_identity h hr hs hψ hc hx m n,
    mul_sub,mul_sum]
  congr 1
  exact sum_congr rfl fun i hi => phase_identity h hr hs (e.left i hi) (e.right i hi) hc hx m n

lemma Expansion.err_on (h : BumpPair η ζ M) (hr : 0 < r) (hs : 0 < s)
    (e : Expansion U f g ψ (m/r^2) (n/s^2) B ε)
    (hψ : Restricted ψ) {hc : c ≠ 0} {x : Space}
    (hx : packetError U f g r s m n hc η ζ ψ x ≠ 0) :
    aperture r x ∧ Back (area x) ((act (flipAt c hc) x).1 1/s)
      ((act (flipAt c hc) x).2 1/s) ∧
    ‖packetError U f g r s m n hc η ζ ψ x‖ ≤ 100/(r*s)*M*ε := by
  have hx' : aperture r x := by
    by_contra hn
    have he (i) (hi : i ∈ U) :
        arch hc (note m (winL r (f i))) (note n (winR s η ζ (g i))) x = 0 :=
      not_ne_iff.mp fun hz => hn (h.arch_on hr hs (e.left i hi) (e.right i hi) hz).1
    rw [packetError,Pi.sub_apply,Finset.sum_apply,sum_eq_zero he] at hx
    simp only [mainPart,window,hn,ite_false,mul_zero,sub_self,ne_eq,not_true_eq_false] at hx
  rw [e.difference h hr hs hψ hc hx'] at hx ⊢
  have hz := left_ne_zero_of_mul hx
  simp only [phase,ne_eq,mul_eq_zero,not_or] at hz
  obtain ⟨hv,hu⟩ := h.size _ hz.1.2.1
  obtain ⟨hw,ht⟩ := h.edge _ hz.1.2.2
  have hh : Back (area x) ((act (flipAt c hc) x).1 1/s)
      ((act (flipAt c hc) x).2 1/s) := ⟨(hx'.front hr).1,hv,hw⟩
  refine ⟨hx',hh,?_⟩
  rw [norm_mul]
  have hM := h.pos
  apply mul_le_mul _ (e.error _ _ _ _ _ (hx'.front hr) hh) (norm_nonneg _) (by positivity)
  simp only [phase,norm_mul,norm_div,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,abs_of_pos hs]
  norm_num
  exact mul_le_mul_of_nonneg_left ((mul_le_mul hu ht (norm_nonneg _) (by linarith)).trans_eq
    (mul_one M)) (by positivity)


lemma Shape.arch_seed (h : BumpPair η ζ M) (hr : 0 < r) (hs : 0 < s)
    (hf : Shape Front F B) (hg : Shape Back G B) (hc : c ≠ 0) (m n : ℤ) :
    Seed (arch hc (note m (winL r F)) (note n (winR s η ζ G))) :=
  Projective.arch_seed hc ((hf.left hr).note _) ((hg.right hs h).note _)
    ((winL_vertical _ _).tone (hf.left hr) _) ((winR_vertical _ _ _ _).tone (hg.right hs h) _)

lemma Expansion.bound (h : BumpPair η ζ M) (hr : 0 < r) (hs : 0 < s)
    (e : Expansion U f g ψ (m/r^2) (n/s^2) B ε) (hε : 0 ≤ ε)
    (hψ : Restricted ψ) (hc : 0 < c) :
    ‖∫ x, packetError U f g r s m n hc.ne' η ζ ψ x‖ ≤ 19200*M*ε/c := by
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  have hE : Seed (packetError U f g r s m n hc.ne' η ζ ψ) :=
    (seed_sum _ fun i hi => (e.left i hi).arch_seed h hr hs (e.right i hi) _ _ _).sub
      (main_seed h hr hs hc ψ)
  have hM := h.pos
  apply le_trans (b := 100/(r*s)*M*ε * (2*(3/r)) * (2*r) * (2*(2*r)) * (2*(2*s/c)))
  · apply hE.envelope (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity)
    intro x hx
    obtain ⟨ha,hb,hd⟩ := e.err_on h hr hs hψ hx
    have h₀ := hr.trans_le ha.1.1
    have h₁ := (one_le_div hs).mp hb.2.1.1
    have h₂ := (div_le_iff₀ hs).mp hb.2.1.2
    rw [(flip_bottom _ _).1] at h₁ h₂
    refine ⟨abs_le.mpr ⟨?_,?_⟩,by rw [abs_of_pos h₀]; exact ha.1.2,?_,
      abs_le.mpr ⟨by linarith [ha.2.1.1],by linarith [ha.2.1.2]⟩,hd⟩
    · rw [neg_le,le_div_iff₀ hc'];linarith
    · rw [le_div_iff₀ hc'];linarith
    rw [abs_sub_comm,div_sub' h₀.ne']
    change |area x / x.1 1| ≤ _
    rw [abs_div,abs_of_pos h₀,abs_of_pos (zero_lt_one.trans_le ha.2.2.1)]
    exact by have := (ha.front hr).1.2; have := ha.1.1; gcongr
  exact le_of_eq (by field_simp;ring)


lemma kl_basic (q : ℕ) (m n : ℤ) : ‖kl q m n‖ ≤ q := by
  by_cases hq : q = 0
  · simp [kl,hq]
  have : NeZero q := ⟨hq⟩
  have h (a : ZMod q) : ‖ZMod.stdAddChar a‖ = 1 := by simp
  have he : Fintype.card (ZMod q)ˣ ≤ q :=
    (Fintype.card_le_of_injective _ (Units.val_injective (α := ZMod q))).trans_eq
      (ZMod.card q)
  rw [kl_units]
  apply (norm_sum_le _ _).trans
  simpa only [h,sum_const,card_univ,nsmul_eq_mul,mul_one] using (show
    (Fintype.card (ZMod q)ˣ:ℝ) ≤ q from by exact_mod_cast he)


def modValue (r s : ℝ) (ψ : ℝ → ℂ) (m n c : ℤ) :=
  if 0 < c then kl c.natAbs m n / (c:ℂ) * ψ (c/(r*s)) else 0

lemma Expansion.cell (h : BumpPair η ζ M) (hr : 0 < r) (hs : 0 < s)
    (e : Expansion U f g ψ (m/r^2) (n/s^2) B ε) (hε : 0 ≤ ε)
    (hψ : Restricted ψ) (c : ℤ) :
    ‖(∑ i ∈ U, groupSum c (note m (winL r (f i))) (note n (winR s η ζ (g i)))) -
       modValue r s ψ m n c‖ ≤ 19200*M*ε := by
  have hM := h.pos
  by_cases hz : c = 0
  · subst c
    simp only [h.unit_off hr,modValue,lt_self_iff_false,ite_false,
      sum_const_zero,sub_zero,norm_zero]
    positivity
  let T (i : α) := arch hz (note m (winL r (f i))) (note n (winR s η ζ (g i)))
  have ht (i : α) (hi : i ∈ U) : Seed (T i) :=
    (e.left i hi).arch_seed h hr hs (e.right i hi) _ _ _
  have he (i : α) (hi : i ∈ U) :
      groupSum c (note m (winL r (f i))) (note n (winR s η ζ (g i))) =
        kl c.natAbs (c.sign*m) (c.sign*n) * ∫ x, T i x :=
    group_tone hz (((e.left i hi).left hr).note _)
      (((e.right i hi).right hs h).note _)
      ((winL_vertical _ _).tone ((e.left i hi).left hr) _)
      ((winR_vertical _ _ _ _).tone ((e.right i hi).right hs h) _)
  rw [sum_congr rfl he,← mul_sum,modValue]
  by_cases hc : 0 < c
  · rw [ite_eq_left hc,Int.sign_eq_one_of_pos hc,one_mul,one_mul]
    have h₀ : 0 < (c:ℝ) := by exact_mod_cast hc
    have h₁ : ‖kl c.natAbs m n‖ ≤ (c:ℝ) :=
      (kl_basic _ _ _).trans_eq (by rw [abs_cast_natAbs,abs_of_pos h₀])
    have h₂ : (∫ x, packetError U f g r s m n hz η ζ ψ x) =
        (∑ i ∈ U, ∫ x, T i x) - ψ (c/(r*s)) / (c:ℂ) := by
      change (∫ x, ((∑ i ∈ U, T i) - mainPart r s c η ψ) x) = _
      simp only [Pi.sub_apply]
      rw [integral_sub (seed_sum U ht).integrable (main_seed h hr hs hc ψ).integrable,
        main_mass h hr hs hc]
      simp only [Finset.sum_apply]
      rw [integral_finsetSum U (fun i hi => (ht i hi).integrable)]
    rw [div_mul_eq_mul_div, mul_div_assoc,← mul_sub,← h₂,norm_mul]
    exact (mul_le_mul h₁ (e.bound h hr hs hε hψ hc) (norm_nonneg _) h₀.le).trans_eq
      (by field_simp)
  have hzero (i : α) (hi : i ∈ U) (x) : T i x = 0 :=
    not_ne_iff.mp fun hne => hc (h.arch_on hr hs (e.left i hi) (e.right i hi) hne).2.2
  rw [ite_eq_right hc,sum_eq_zero (fun i hi => by simp only [hzero i hi,integral_zero]),
    mul_zero,sub_self,norm_zero]
  positivity


def completed (q : ℕ) (r s : ℝ) (ψ : ℝ → ℂ) (m n : ℤ) :=
  ∑ j ∈ Icc 1 ⌊64*r*s/q⌋₊,
    kl (j*q) m n / ((j*q:ℕ):ℂ) * ψ (((j*q:ℕ):ℝ)/(r*s))

lemma sum_modValue (hr : 0 < r) (hs : 0 < s) {q : ℕ} (hq : 0 < q)
    (hψ : Restricted ψ) (m n : ℤ) {R : ℝ} (hR : 64*r*s ≤ R) :
    (∑ c ∈ moduli q R, modValue r s ψ m n c) = completed q r s ψ m n := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  let A := (moduli q R).filter (fun c : ℤ => 0 < c ∧ (c:ℝ) ≤ 64*r*s)
  have ha : (∑ c ∈ A, modValue r s ψ m n c) =
      ∑ c ∈ moduli q R, modValue r s ψ m n c := by
    apply sum_subset (filter_subset _ _)
    intro c hc hn
    by_cases hv : 0 < c
    · have h₀ : ¬(c:ℝ) ≤ 64*r*s := fun ht => hn (mem_filter.mpr ⟨hc,hv,ht⟩)
      have h₁ : (c:ℝ)/(r*s) ∉ Set.Icc (1/4) 64 :=
        fun ht => h₀ (by rw [mul_assoc];exact (div_le_iff₀ (by positivity)).mp ht.2)
      rw [modValue,ite_eq_left hv,hψ _ h₁,mul_zero]
    exact ite_eq_right hv
  rw [← ha,completed]
  symm
  apply sum_bij (fun j _ => ((j*q:ℕ):ℤ))
  · intro j hj
    obtain ⟨hj,hk⟩ := mem_Icc.mp hj
    have hu : ((j*q:ℕ):ℝ) ≤ 64*r*s := by
      rw [Nat.cast_mul,← le_div_iff₀ hq']
      exact (Nat.le_floor_iff (by positivity)).mp hk
    have hp := Nat.mul_pos hj hq
    exact mem_filter.mpr ⟨mem_moduli.mpr ⟨by simpa using hu.trans hR,
      by rw [Int.natAbs_natCast];exact dvd_mul_left _ _⟩,by exact_mod_cast hp,by simpa using hu⟩
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_right hq (by exact_mod_cast h)
  · intro c hc
    obtain ⟨hy,hp,hle⟩ := mem_filter.mp hc
    obtain ⟨j,hj⟩ := (mem_moduli.mp hy).2
    have he : ((j*q:ℕ):ℤ) = c := by rw [Nat.mul_comm,← hj,Int.natCast_natAbs,abs_of_pos hp]
    refine ⟨j,mem_Icc.mpr ⟨?_,?_⟩,he⟩
    · by_contra! hh
      have h₀ : j = 0 := by omega
      simp [h₀] at he
      omega
    rw [Nat.le_floor_iff (by positivity),le_div_iff₀ hq',← Nat.cast_mul]
    exact_mod_cast (show (((j*q:ℕ):ℤ):ℝ) ≤ 64*r*s by rwa [he])
  · intro j hj
    have hp := Nat.mul_pos (mem_Icc.mp hj).1 hq
    rw [modValue,ite_eq_left (by exact_mod_cast hp),Int.natAbs_natCast]
    simp


def modSpan (r s : ℝ) := 2*(200:ℝ)^2*r*s

theorem Expansion.pair (h : BumpPair η ζ M) (hr : 0 < r) (hs : 0 < s)
    (e : Expansion U f g ψ (m/r^2) (n/s^2) B ε) (hε : 0 ≤ ε)
    (hψ : Restricted ψ) {q : ℕ} (hq : 0 < q) :
    ‖(∑ i ∈ U, pairing q (note m (winL r (f i))) (note n (winR s η ζ (g i)))) -
       completed q r s ψ m n‖ ≤ (moduli q (modSpan r s)).card * (19200*M*ε) := by
  have hR : 64*r*s ≤ modSpan r s := by
    unfold modSpan
    gcongr
    norm_num
  have he (i) (hi : i ∈ U) :
      pairing q (note m (winL r (f i))) (note n (winR s η ζ (g i))) =
      ∑ c ∈ moduli q (modSpan r s),
        groupSum c (note m (winL r (f i))) (note n (winR s η ζ (g i))) := by
    have ha := (e.left i hi).left hr
    have hb := (e.right i hi).right hs h
    exact shell_equation ((winL_vertical _ _).shell ha _) ((winR_vertical _ _ _ _).shell hb _)
      (ha.note _) (hb.note _) ((winL_vertical _ _).tone ha _) ((winR_vertical _ _ _ _).tone hb _)
      le_rfl q
  rw [sum_congr rfl he, sum_comm,← sum_modValue hr hs hq hψ m n hR,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun c _ => e.cell h hr hs hε hψ c)).trans
  simp [nsmul_eq_mul]


end
end AdjacentPair.Projective

end FileOrbitBridge

section FileOrbitSmooth

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


structure Fee (F : ℝ → ℝ) : Prop where
  one : ∀ {a}, 1 ≤ a → 1 ≤ F a
  slow : ∀ {X : Gauge} {b}, Slow X b → Slow X (fun i => F (b i))

lemma fee_id : Fee (fun a => a) := ⟨fun h => h,fun h => h⟩

lemma fee_const {C : ℝ} (h : 1 ≤ C) : Fee (fun _ => C) :=
  ⟨fun _ => h,fun _ => slow_const _ h⟩

variable {F G : ℝ → ℝ} {k : ℕ} {r s A B x : ℝ}

lemma Fee.add (h : Fee F) (g : Fee G) : Fee (fun x => F x + G x) :=
  ⟨fun hx => by linarith [h.one hx,g.one hx],fun t => (h.slow t).add (g.slow t)⟩

lemma Fee.mul (h : Fee F) (g : Fee G) : Fee (fun x => F x * G x) :=
  ⟨fun hx => one_le_mul_of_one_le_of_one_le (h.one hx) (g.one hx),
    fun t => (h.slow t).mul (g.slow t)⟩

lemma Fee.pow (h : Fee F) (k : ℕ) : Fee (fun x => F x ^ k) :=
  ⟨fun hx => one_le_pow₀ (h.one hx),fun t => (h.slow t).pow _⟩

lemma Fee.compose (h : Fee F) (g : Fee G) : Fee (fun x => F (G x)) :=
  ⟨fun hx => h.one (g.one hx),fun t => h.slow (g.slow t)⟩

lemma fee_factorial (k : ℕ) : Fee (fun _ => (k.factorial:ℝ)) :=
  fee_const (by exact_mod_cast Nat.factorial_pos k)

def safeRatio (H u t v w : ℝ) := (u*w - t*v)*safeInv H

def safePhase (κ u v a b : ℝ) :=
  (a*v*safeInv u + b*u*safeInv v)*safeInv κ

def smoothKernel (ψ : ℝ → ℂ) (H u t v w a b : ℝ) :=
  ψ (safeRatio H u t v w) * wave (safePhase (safeRatio H u t v w) u v a b)


variable {ψ : ℝ → ℂ}

lemma smoothKernel_eq (hψ : Restricted ψ) {H u t v w : ℝ} (hf : Front H u t)
    (hg : Back H v w) (a b : ℝ) : smoothKernel ψ H u t v w a b =
      kernel ψ H u t v w a b := by
  have hH : 1/4 ≤ |H| := by linarith [hf.1.1,le_abs_self H]
  have hu : 1/4 ≤ |u| := by linarith [hf.2.1.1,le_abs_self u]
  have hv : 1/4 ≤ |v| := by linarith [hg.2.1.1,le_abs_self v]
  have he : safeRatio H u t v w = ratio H u t v w := by
    rw [safeRatio, safeInv_eq hH, ratio,div_eq_mul_inv]
  rw [smoothKernel,he,kernel]
  by_cases hk : ratio H u t v w ∈ Set.Icc (1/4) 64
  · have hx := hk.1.trans (le_abs_self _)
    rw [safePhase,safeInv_eq hu,safeInv_eq hv,safeInv_eq hx,counter]
    simp only [div_eq_mul_inv,mul_inv]
    congr 2
    ring
  rw [hψ _ hk,zero_mul,zero_mul]

lemma fee_safeRatio (k : ℕ) :
    ∃ C, Fee C ∧ ∀ {A x : ℝ}, 1 ≤ A → ∀ {H u t v w : ℝ → ℝ},
      Jet k H x A → Jet k u x A → Jet k t x A → Jet k v x A → Jet k w x A →
      Jet k (fun z => safeRatio (H z) (u z) (t z) (v z) (w z)) x (C A) := by
  obtain ⟨D,hD,ht⟩ := jet_safeInv k
  have h₂ := (fee_const (show (1:ℝ) ≤ 2 by norm_num)).pow k
  have h₃ := (h₂.mul fee_id).mul fee_id
  have h₄ := ((fee_factorial k).mul (fee_const hD)).mul (fee_id.pow k)
  refine ⟨_,(h₂.mul (h₃.add h₃)).mul h₄,?_⟩
  intro A x ha H u t v w hH hu ht' hv hw
  exact ((hu.mul hw).sub (ht'.mul hv)).mul ((ht _).comp hH ha)

lemma fee_product (k : ℕ) : Fee (fun x : ℝ => 2^k*x*x) :=
  (((fee_const (show (1:ℝ) ≤ 2 by norm_num)).pow k).mul fee_id).mul fee_id

lemma fee_safePhase (k : ℕ) :
    ∃ C, Fee C ∧ ∀ {A x : ℝ}, 1 ≤ A → ∀ {κ u v a b : ℝ → ℝ},
      Jet k κ x A → Jet k u x A → Jet k v x A → Jet k a x A → Jet k b x A →
      Jet k (fun z => safePhase (κ z) (u z) (v z) (a z) (b z)) x (C A) := by
  obtain ⟨D,hD,ht⟩ := jet_safeInv k
  have h₂ := (fee_const (show (1:ℝ) ≤ 2 by norm_num)).pow k
  have h₃ := ((fee_factorial k).mul (fee_const hD)).mul (fee_id.pow k)
  have h₄ := (h₂.mul (fee_product k)).mul h₃
  refine ⟨_,(h₂.mul (h₄.add h₄)).mul h₃,?_⟩
  intro A x ha κ u v a b hk hu hv h₁ h₅
  exact (((h₁.mul hv).mul ((ht _).comp hu ha)).add
    ((h₅.mul hu).mul ((ht _).comp hv ha))).mul ((ht _).comp hk ha)

def SmoothFee (k : ℕ) (C : ℝ → ℝ) :=
  ∀ {A x : ℝ}, 1 ≤ A → ∀ {ψ : ℝ → ℂ}, (∀ t, Jet k ψ t A) →
    ∀ {H u t v w a b : ℝ → ℝ},
    Jet k H x A → Jet k u x A → Jet k t x A → Jet k v x A → Jet k w x A →
    Jet k a x A → Jet k b x A →
    Jet k (fun z => smoothKernel ψ (H z) (u z) (t z) (v z) (w z) (a z) (b z)) x (C A)

theorem fee_kernel (k : ℕ) : ∃ C, Fee C ∧ SmoothFee k C := by
  obtain ⟨R,hR,h₁⟩ := fee_safeRatio k
  obtain ⟨P,hP,h₂⟩ := fee_safePhase k
  obtain ⟨D,hD,hw⟩ := jet_wave k
  have h₃ := ((fee_factorial k).mul fee_id).mul (hR.pow k)
  have h₄ := hP.compose (hR.add fee_id)
  have h₅ := ((fee_factorial k).mul (fee_const hD)).mul (h₄.pow k)
  refine ⟨_,((((fee_const (show (1:ℝ) ≤ 2 by norm_num)).pow k).mul h₃).mul h₅),?_⟩
  intro A x ha ψ hψ H u t v w a b hH hu ht hv hw' h₆ h₇
  have hr := h₁ ha hH hu ht hv hw'
  have hc := hR.one ha
  have hp := h₂ (show 1 ≤ R A + A by linarith)
    (hr.raise (by linarith)) (hu.raise (by linarith)) (hv.raise (by linarith))
    (h₆.raise (by linarith)) (h₇.raise (by linarith))
  exact ((hψ _).comp hr hc).mul ((hw _).comp hp (h₄.one ha))


lemma safeInv_continuous : Continuous safeInv := (safeInv_smooth 0).continuous

lemma smoothKernel_continuous (hψ : Continuous ψ) :
    Continuous (fun x : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      smoothKernel ψ x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
        x.2.2.2.2.2.2) := by
  unfold smoothKernel safePhase safeRatio
  have hi := safeInv_continuous
  have he := wave_continuous
  fun_prop

def sampledLeft (r : Rule) (a : ℝ) (i : TripleKey) : Profile :=
  fun _ u t => r.weight3 i u t a

def sampledRight (r : Rule) (ψ : ℝ → ℂ) (b : ℝ) (i : TripleKey) : Profile :=
  fun H v w => r.at3 (fun u t a => smoothKernel ψ H u t v w a b) i

variable {R L ε : ℝ} {g : Rule}

lemma Accurate.shapes (h : Accurate g R A ε k L) {i : TripleKey} (hi : i ∈ g.triples)
    (hψ : Continuous ψ) (hB : 0 ≤ B) (hp : ∀ y, ‖ψ y‖ ≤ B) (a b : ℝ) :
    Shape Front (sampledLeft g a i) (A^3+B) ∧
    Shape Back (sampledRight g ψ b i) (A^3+B) := by
  have ha := h.large
  have hi' := hi
  simp only [Rule.triples,mem_product] at hi'
  refine ⟨⟨by positivity,?_,fun H u t _ => (h.bound3 hi u t a).trans
    (le_add_of_nonneg_right hB)⟩, ⟨by positivity,?_,?_⟩⟩
  · exact (((h.measure _ hi'.1).comp measurable_snd.fst).mul
      ((h.measure _ hi'.2.1).comp measurable_snd.snd)).mul measurable_const
  · exact (smoothKernel_continuous hψ).measurable.comp
      (f := fun z : ℝ × ℝ × ℝ => (z.1,g.loc i.1,g.loc i.2.1,z.2.1,z.2.2,g.loc i.2.2,b))
      (by fun_prop)
  intro H v w _
  rw [sampledRight,Rule.at3,smoothKernel,norm_mul,wave_norm,mul_one]
  exact (hp _).trans (le_add_of_nonneg_left (by positivity))


lemma SmoothFee.triple {C : ℝ → ℝ} (h : SmoothFee k C) (hR : 200 ≤ R)
    (hψ : ∀ y, Jet k ψ y (R+1))
    {H v w b : ℝ} (hvw : Back H v w) (hb : |b| ≤ R) :
    TripleJet k (R+1) (C (R+1)) (fun u t a => smoothKernel ψ H u t v w a b) := by
  intro u t a hu ht ha
  have h₀ : 1 ≤ R+1 := by linarith
  have h₁ : |H| ≤ R+1 := abs_le.mpr ⟨by linarith [hvw.1.1],by linarith [hvw.1.2]⟩
  have h₂ : |v| ≤ R+1 := abs_le.mpr ⟨by linarith [hvw.2.1.1],by linarith [hvw.2.1.2]⟩
  have h₃ : |w| ≤ R+1 := abs_le.mpr ⟨by linarith [hvw.2.2.1],by linarith [hvw.2.2.2]⟩
  have h₄ : |b| ≤ R+1 := by linarith
  have c (y x : ℝ) (hy : |y| ≤ R+1) : Jet k (fun _ => y) x (R+1) := jet_const k x hy
  exact ⟨h h₀ hψ (c H _ h₁) (jet_id k hu h₀) (c t _ ht) (c v _ h₂) (c w _ h₃)
    (c a _ ha) (c b _ h₄),
    h h₀ hψ (c H _ h₁) (c u _ hu) (jet_id k ht h₀) (c v _ h₂) (c w _ h₃)
    (c a _ ha) (c b _ h₄),
    h h₀ hψ (c H _ h₁) (c u _ hu) (c t _ ht) (c v _ h₂) (c w _ h₃)
    (jet_id k ha h₀) (c b _ h₄)⟩

lemma SmoothFee.expand {C : ℝ → ℝ} (h : SmoothFee k C) (hR : 200 ≤ R)
    (hψ : ∀ y, Jet k ψ y (R+1)) (hp : Restricted ψ)
    (hs : Accurate g R A ε k (C (R+1))) {a b : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    Expansion g.triples (sampledLeft g a) (sampledRight g ψ b) ψ a b
      (A^3+(R+1)) (A^2*(A^2*ε+ε)+ε) := by
  have hh {i} (hi : i ∈ g.triples) :=
    hs.shapes hi (hψ 0).smooth.continuous (by linarith : 0 ≤ R+1)
      (fun y => (hψ y).value) a b
  refine ⟨fun _ hi => (hh hi).1,fun _ hi => (hh hi).2,?_⟩
  intro H u t v w h₁ h₂
  have hu : |u| ≤ R := abs_le.mpr ⟨by linarith [h₁.2.1.1],by linarith [h₁.2.1.2]⟩
  have ht : |t| ≤ R := abs_le.mpr ⟨by linarith [h₁.2.2.1],by linarith [h₁.2.2.2]⟩
  rw [← smoothKernel_eq hp h₁ h₂]
  exact hs.approx3 (h.triple hR hψ h₂ hb) hu ht ha


end
end AdjacentPair.Projective

end FileOrbitSmooth

section FileOrbitScheme

namespace AdjacentPair.Projective

open Finset Filter
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]


variable {X : Gauge} {ρ : ℕ → ℝ} {N : ℕ → ℕ}

lemma choose_order {P : ℕ → (ℝ → ℝ) → Prop}
    (hp : ∀ k, ∃ C, Fee C ∧ P k C)
    (hρ : Slow X ρ) (hN : Tendsto N atTop atTop) :
    ∃ K : ℕ → ℕ, Tendsto K atTop atTop ∧ ∃ F : ℕ → ℝ → ℝ,
      Slow X (fun i => F i (ρ i)) ∧ ∀ᶠ i in atTop, K i ≤ N i ∧ P (K i) (F i) := by
  choose f hf ht using hp
  have hd (k) : ∀ᶠ i in atTop,
      k ≤ N i ∧ 1 ≤ f k (ρ i) ∧ f k (ρ i) ≤ (X i)^(vanishing k) := by
    have h := (hf k).slow hρ
    filter_upwards [hN.eventually (eventually_ge_atTop k),h.large,
      h.small _ (vanishing_pos k)] with i hi hh he using ⟨hi,hh,he⟩
  obtain ⟨K,hK,hk⟩ := higher_order hd
  exact ⟨K,hK,fun i => f (K i),(slow_diagonal X hK).between (hk.mono fun _ h => h.2),
    hk.mono (fun _ h => ⟨h.1,ht _⟩)⟩

def firstWave (g : Rule) (r : ℝ) (m : ℤ) (i : TripleKey) :=
  winL r (sampledLeft g (m/r^2) i)

def lastWave (g : Rule) (s : ℝ) (ψ : ℝ → ℂ) (n : ℤ) (i : TripleKey) :=
  winR s apodize margin (sampledRight g ψ (n/s^2) i)

structure KernelRule (g : Rule) (R A ε : ℝ) (k : ℕ) : Prop where
  cost : 1 ≤ A
  card : (g.triples.card:ℝ) ≤ A
  loc : ∀ i ∈ g.S, |g.loc i| ≤ A
  front : ∀ i ∈ g.triples, ∀ r : ℝ, 0 < r → ∀ m : ℤ, SupportAt (firstWave g r m i) r 200 (A/r)
  back : ∀ i ∈ g.triples, ∀ ψ : ℝ → ℂ, (∀ y, Jet k ψ y R) →
    ∀ s : ℝ, 0 < s → ∀ n : ℤ, SupportAt (lastWave g s ψ n i) s 200 (A/s)
  bound : ∀ ψ : ℝ → ℂ, (∀ y, Jet k ψ y R) → Restricted ψ →
    ∀ r s : ℝ, 0 < r → 0 < s → ∀ m n : ℤ, |(m:ℝ)/r^2| ≤ R → |(n:ℝ)/s^2| ≤ R →
    ∀ q : ℕ, 0 < q →
    ‖(∑ i ∈ g.triples, pairing q (note m (firstWave g r m i)) (note n (lastWave g s ψ n i))) -
      completed q r s ψ m n‖ ≤ (moduli q (modSpan r s)).card * ε


variable {g : Rule} {R A B M ε E : ℝ} {k K : ℕ}

lemma SupportAt.raise {f : Signal} {r : ℝ} (h : SupportAt f r R B)
    (ha : B ≤ A) : SupportAt f r R A := by
  refine ⟨h.scale,h.width,h.amp.trans ha,h.meas,?_⟩
  intro x hx
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := h.bound x hx
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆.trans ha⟩

theorem kernel_rule (hM : BumpPair apodize margin M) {F : ℝ → ℝ}
    (hK : K ≤ k) (hR : 1 ≤ R) (hF : SmoothFee K F)
    (h : Accurate g (R+200) A ε K (F (R+200+1)))
    (he : 19200*M*(A^2*(A^2*ε+ε)+ε) ≤ E) :
    KernelRule g R ((100+M)*(A^3+(R+200+1))) E k := by
  have hm := hM.pos
  have ha := h.large
  have he₀ := h.pos
  have hv : A^3+(R+200+1) ≤ (100+M)*(A^3+(R+200+1)) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  refine ⟨by linarith [show 0 ≤ A^3 by positivity],h.card3.trans
    ((le_add_of_nonneg_right (by positivity)).trans hv),fun i hi =>
    (h.loc _ hi).trans ((le_add_of_nonneg_left (by positivity)).trans hv),?_,?_,?_⟩
  · intro i hi r hr m
    have hs := (h.shapes hi (ψ := fun _ => 0) continuous_const
      (by linarith : 0 ≤ R+200+1) (fun y => by simp;linarith) (m/r^2) 0).1.left hr
    apply hs.raise
    rw [div_mul_eq_mul_div]
    gcongr
    linarith
  · intro i hi ψ hψ s hs n
    have h' := (h.shapes hi (hψ 0).smooth.continuous
      (by linarith : 0 ≤ R+200+1) (fun y => (hψ y).value.trans (by linarith)) 0 (n/s^2)).2.right hs hM
    apply h'.raise
    rw [div_mul_eq_mul_div]
    gcongr
    linarith
  intro ψ hψ hp r s hr hs m n hm' hn q hq
  have hψ' (y) := ((hψ y).lower hK).raise (show R ≤ R+200+1 by linarith)
  have hf := hF.expand (show 200 ≤ R+200 by linarith) hψ' hp h
    (hm'.trans (by linarith)) (hn.trans (by linarith))
  exact (hf.pair hM hr hs (by positivity) hp hq).trans
    (mul_le_mul_of_nonneg_left he (by positivity))


lemma Gauge.pay {a : ℕ → ℝ} (ha : Slow X a) (D : ℝ) :
    ∀ᶠ i in atTop, a i * (X i)^(-(D+1)) ≤ (X i)^(-D) := by
  filter_upwards [X.large,ha.small 1 zero_lt_one] with i hi ht
  have hp := zero_lt_one.trans_le hi
  apply (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq
  rw [← Real.rpow_add hp]
  congr 1
  ring

theorem kernel_separation (hρ : Slow X ρ) (hn : Tendsto N atTop atTop) (D : ℝ) :
    ∃ b, Slow X b ∧ ∀ᶠ i in atTop,
      ∃ g, KernelRule g (ρ i) (b i) ((X i)^(-D)) (N i) := by
  obtain ⟨M,hM⟩ := bump_pair
  have hm := hM.pos
  have h₁ := hρ.add (slow_const X (show (1:ℝ) ≤ 200 by norm_num))
  have h₂ := h₁.add (slow_const X le_rfl)
  obtain ⟨K,hK,F,hF,hF'⟩ := choose_order (P := SmoothFee) fee_kernel h₂ hn
  obtain ⟨a,ha,hg⟩ := slow_rule h₁ hF hK (D+1)
  have hs := (slow_const X (show (1:ℝ) ≤ 19200*M by linarith)).mul
    (((ha.pow 2).mul ((ha.pow 2).add (slow_const X le_rfl))).add (slow_const X le_rfl))
  refine ⟨_,(slow_const X (show (1:ℝ) ≤ 100+M by linarith)).mul
    ((ha.pow 3).add h₂),?_⟩
  filter_upwards [hρ.large,hF',hg,Gauge.pay hs D] with i hi hf he hh
  obtain ⟨g,hg'⟩ := he
  refine ⟨g,kernel_rule hM hf.1 hi hf.2 hg' ?_⟩
  exact le_trans (le_of_eq (by ring)) hh

lemma firstWave_vertical (g : Rule) (r : ℝ) (m : ℤ) (i : TripleKey) :
    Vertical (firstWave g r m i) := winL_vertical _ _

lemma lastWave_vertical (g : Rule) (s : ℝ) (ψ : ℝ → ℂ) (n : ℤ) (i : TripleKey) :
    Vertical (lastWave g s ψ n i) := winR_vertical _ _ _ _


end
end AdjacentPair.Projective

end FileOrbitScheme
