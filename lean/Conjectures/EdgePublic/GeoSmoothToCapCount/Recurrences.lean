import Conjectures.EdgePublic.GeoSmoothToCapCount.Reproduction

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


def theta (t r : ℝ) := t^2 / (t^2+r^2)
def zeta (t : ℝ) := theta t 2
lemma theta_pos (ht : 0 < t) (r : ℝ) : 0 < theta t r := by unfold theta; positivity
lemma theta_le (ht : 0 < t) (r : ℝ) : theta t r ≤ 1 :=
  (div_le_one (by positivity : 0 < t^2+r^2)).mpr (le_add_of_nonneg_right (sq_nonneg _))

def Euler (F : ℝ → ℝ) (v t : ℝ) := HasDerivAt F (v / t) t
lemma Euler.plus {F G : ℝ → ℝ} {u v : ℝ} (hf : Euler F u t) (hg : Euler G v t) :
    Euler (fun a => F a + G a) (u+v) t := by
  unfold Euler at *
  rw [add_div]
  exact hf.add hg
lemma Euler.prod {F G : ℝ → ℝ} {u v : ℝ} (hf : Euler F u t) (hg : Euler G v t) :
    Euler (fun a => F a * G a) (u*G t + F t*v) t := by
  unfold Euler at *
  apply (hf.mul hg).congr_deriv
  ring
lemma Euler.times {F : ℝ → ℝ} {u : ℝ} (hf : Euler F u t) (a : ℝ) :
    Euler (fun b => a * F b) (a*u) t := by
  unfold Euler at *
  apply (hf.const_mul a).congr_deriv
  ring
lemma Euler.rescale {F : ℝ → ℝ} {u v : ℝ} (hf : Euler F u t) (h : u=v) : Euler F v t := h ▸ hf

lemma theta_deriv (ht : 0 < t) (r : ℝ) (n : ℕ) :
    Euler (fun a => theta a r ^ n) (theta t r ^ n * (2*n*(1-theta t r))) t := by
  induction n with
  | zero =>
    unfold Euler
    simp
    exact hasDerivAt_const t 1
  | succ n ih =>
    have he : Euler (fun a => theta a r) (theta t r * (2*(1-theta t r))) t := by
      have hd := (hasDerivAt_id' t).pow 2
      unfold Euler theta
      apply (hd.div (hd.add_const (r^2)) (by change t^2+r^2 ≠ 0; positivity)).congr_deriv
      simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp
    simp only [pow_succ, Nat.cast_add, Nat.cast_one]
    apply (ih.prod he).rescale
    ring
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


lemma Euler.rpow {F : ℝ → ℝ} {u : ℝ} (hf : Euler F (F t*u) t) (hp : 0 < F t) (q : ℝ) :
    Euler (fun a => F a ^ q) (F t ^ q * (q * u)) t := by
  unfold Euler at *
  apply (hf.rpow_const (Or.inl hp.ne')).congr_deriv
  rw [Real.rpow_sub_one hp.ne']
  field_simp
lemma jacEuler (ht : 0 < t) : Euler jac (jac t * (1 + zeta t)) t := by
  have hs := (hasDerivAt_id' t).pow 2
  have ha : Euler (fun a => a^2*(4+a^2)) (t^2*(4+t^2)*(2+2*zeta t)) t := by
    unfold Euler zeta theta
    apply (hs.mul (hs.const_add 4)).congr_deriv
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [show (2:ℝ)^2=4 by norm_num, add_comm (t^2) 4]
    field_simp
  unfold jac
  simp only [Real.sqrt_eq_rpow]
  apply (ha.rpow (by positivity) (1 / 2)).rescale
  ring

lemma powEuler (ht : 0 < t) (s : ℝ) (x y : S d) :
    Euler (fun a => powK a s x y) (powK t s x y * (-s*(2*theta t (dist x y)))) t := by
  have h : Euler (fun a => a^2 + dist x y^2) ((t^2 + dist x y^2)*(2*theta t (dist x y))) t := by
    unfold Euler theta
    apply (((hasDerivAt_id' t).pow 2).add_const _).congr_deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
  exact h.rpow (by positivity) (-s)

lemma PEuler (ht : 0 < t) (p : ℝ) (x y : S d) :
    Euler (fun a => P p a x y) (P p t x y *
      (((d:ℝ)-2*p)*(1+zeta t) - (d-p)*(2*theta t (dist y x)))) t := by
  unfold P
  simp only [div_eq_mul_inv, mul_comm _ (scaleI d p)⁻¹]
  apply ((((jacEuler ht).rpow (jac_pos ht) ((d:ℝ)-2*p)).times (scaleI d p)⁻¹).prod
    (powEuler ht (d-p) y x)).rescale
  ring
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}


abbrev Family (d : ℕ) := ℝ → S d → S d → ℝ
def atomK (p : ℝ) (i j : ℕ) : Family d :=
  fun t x y => (zeta t)^i * (theta t (dist y x))^j * P p t x y

inductive Profile (p : ℝ) : Family d → Prop where
  | atom (i j : ℕ) : Profile p (atomK p i j)
  | smul {H : Family d} (a : ℝ) : Profile p H → Profile p (fun t x y => a * H t x y)
  | add {H G : Family d} : Profile p H → Profile p G → Profile p (fun t x y => H t x y + G t x y)

def atomE (p : ℝ) (i j : ℕ) : Family d :=
  fun t x y => (2*i + 2*j + (d:ℝ)-2*p) * atomK p i j t x y +
    ((d:ℝ)-2*p-2*i) * atomK p (i+1) j t x y +
    (-2*((d:ℝ)-p)-2*j) * atomK p i (j+1) t x y

lemma atomEuler (ht : 0 < t) (p : ℝ) (i j : ℕ) (x y : S d) :
    Euler (fun a => atomK p i j a x y) (atomE p i j t x y) t := by
  have hz : Euler (fun a => zeta a ^ i) (zeta t ^ i * (2*i*(1-zeta t))) t := theta_deriv ht 2 i
  apply ((hz.prod (theta_deriv ht (dist y x) j)).prod (PEuler ht p x y)).rescale
  unfold atomE atomK
  simp only [pow_succ]
  ring

lemma Profile.deriv {H : Family d} (h : Profile p H) :
    ∃ G : Family d, Profile p G ∧ ∀ t, 0 < t → ∀ x y, Euler (fun a => H a x y) (G t x y) t := by
  induction h with
  | atom i j =>
    refine ⟨atomE p i j,?_,fun _ ht => atomEuler ht p i j⟩
    unfold atomE
    exact Profile.add (Profile.add (Profile.smul _ (.atom _ _)) (Profile.smul _ (.atom _ _)))
      (Profile.smul _ (.atom _ _))
  | smul a _ ih =>
    obtain ⟨G,hg,he⟩ := ih
    exact ⟨_,hg.smul a,fun t ht x y => (he t ht x y).times a⟩
  | add _ _ ih ig =>
    obtain ⟨G,hg,he⟩ := ih
    obtain ⟨J,hj,hd⟩ := ig
    exact ⟨_,hg.add hj,fun t ht x y => (he t ht x y).plus (hd t ht x y)⟩
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


lemma Profile.bound (h : Profile p F) (hd : 2 ≤ d) (hp : 2*p < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → ∀ x y, |F t x y| ≤ C * P p t x y := by
  induction h with
  | atom i j =>
    refine ⟨1,one_pos,?_⟩
    intro t ht x y
    have hp' := Ppos hd hp ht x y
    have hz : 0 < zeta t := theta_pos ht 2
    have hu := theta_pos ht (dist y x)
    unfold atomK
    rw [abs_of_pos (by positivity)]
    apply mul_le_mul_of_nonneg_right _ hp'.le
    exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hz.le (theta_le ht 2))).trans
      (pow_le_one₀ hu.le (theta_le ht _))
  | smul a _ ih =>
    obtain ⟨C,hc,h⟩ := ih
    refine ⟨(|a|+1)*C,by positivity,?_⟩
    intro t ht x y
    rw [abs_mul,mul_assoc]
    exact mul_le_mul (by linarith) (h t ht x y) (abs_nonneg _) (by positivity)
  | add _ _ ih ig =>
    obtain ⟨C,hc,h⟩ := ih
    obtain ⟨D,hd',g⟩ := ig
    refine ⟨C+D,by positivity,?_⟩
    intro t ht x y
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h t ht x y) (g t ht x y))

lemma Profile.contAt (h : Profile p F) (x : S d) (ht : 0 < t) (y : S d) :
    ContinuousAt (fun a : ℝ × S d => F a.1 x a.2) (t,y) := by
  induction h with
  | atom i j =>
    have h1 : t^2 + (2:ℝ)^2 ≠ 0 := by positivity
    have h2 : t^2 + dist y x ^ 2 ≠ 0 := by positivity
    have h3 := (jac_pos ht).ne'
    unfold atomK zeta theta P powK
    have hj : Continuous jac := by unfold jac; fun_prop
    fun_prop (disch := first | exact h1 | exact h2 | exact h3 | left; exact h2 | left; exact h3)
  | smul _ _ ih => exact continuousAt_const.mul ih
  | add _ _ ih ig => exact ih.add ig

lemma Profile.cont (h : Profile p F) (ht : 0 < t) (x : S d) : Continuous (F t x) := by
  rw [continuous_iff_continuousAt]
  intro y
  exact (h.contAt x ht y).comp (f:=fun a => (t,a)) (continuousAt_const.prodMk_nhds continuousAt_id)
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


def smoothF (F : Family d) (f : S d → ℝ) (z : S d) (t : ℝ) :=
  ∫ y, F t z y * f y ∂sigma d

lemma profileTransfer (hF : Profile p F) (hG : Profile p G)
    (hd : ∀ u, 0 < u → ∀ x y, Euler (fun a => F a x y) (G u x y) u)
    {f : S d → ℝ} (hf : Integrable f (sigma d)) (z : S d) (ht : 0 < t) :
    Euler (smoothF F f z) (smoothF G f z t) t := by
  let A := fun u y => F u z y * f y
  let D := fun u y => (G u z y / u) * f y
  let U := Set.Icc (t / 2) (t+1)
  have hs : U ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hp {u} (hu : u ∈ U) : 0 < u := lt_of_lt_of_le (half_pos ht) hu.1
  have hc : ContinuousOn (fun a : ℝ × S d => G a.1 z a.2 / a.1) (U ×ˢ Set.univ) :=
    fun a ha => ((hG.contAt z (hp ha.1) a.2).div continuousAt_fst (hp ha.1).ne').continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  have hi (u : ℝ) (hu : 0 < u) : Integrable (A u) (sigma d) := continuousTimes (hF.cont hu z) hf
  have hj : Integrable (D t) (sigma d) := continuousTimes ((hG.cont ht z).div_const t) hf
  have hh : HasDerivAt (smoothF F f z) (∫ y, D t y ∂sigma d) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := A) (F' := D)
      (bound := fun y => C * ‖f y‖) hs ?_ (hi t ht) hj.aestronglyMeasurable ?_
        (hf.norm.const_mul C) ?_).2
    · exact (eventually_mem_set.mpr hs).mono fun u h => (hi u (hp h)).aestronglyMeasurable
    · refine Eventually.of_forall fun y u hu => ?_
      unfold D
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC (u,y) ⟨hu,Set.mem_univ _⟩) (norm_nonneg _)
    exact Eventually.of_forall fun y u h => (show HasDerivAt _ _ _ from hd u (hp h) z y).mul_const (f y)
  apply hh.congr_deriv
  unfold D smoothF
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div]
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


def Shadow (p : ℝ) (f : S d → ℝ) (z : S d) (r : ℝ → ℝ) : Prop :=
  ∃ H : Family d, Profile p H ∧ ∀ t, 0 < t → r t = smoothF H f z t

lemma profileP (d : ℕ) (p : ℝ) : Profile (d:=d) p (P p) := by
  have he : P p = atomK (d:=d) p 0 0 := by funext t x y; simp [atomK]
  rw [he]
  exact Profile.atom 0 0

lemma profileStep (hF : Profile p F) (a : ℝ) :
    ∃ H : Family d, Profile p H ∧ ∀ (f : S d → ℝ), Integrable f (sigma d) →
      ∀ z t v, 0 < t → Euler (smoothF F f z) v t →
      smoothF H f z t = smoothF F f z t + a * v := by
  obtain ⟨G,hG,hd⟩ := hF.deriv
  refine ⟨_,hF.add (hG.smul a),?_⟩
  intro f hf z t v ht hv
  have hu := profileTransfer hF hG hd hf z ht
  unfold Euler at hu hv
  have he := (div_left_inj₀ ht.ne').mp (hu.unique hv)
  rw [← he]
  unfold smoothF
  simp only [add_mul, mul_assoc]
  rw [integral_add (continuousTimes (hF.cont ht z) hf)
    ((continuousTimes (hG.cont ht z) hf).const_mul a), integral_const_mul]

lemma Euler.ofEq {F G : ℝ → ℝ} {v : ℝ} (h : Euler F v t) (ht : 0 < t)
    (he : ∀ u, 0 < u → F u = G u) : Euler G v t := by
  unfold Euler at *
  exact h.congr_of_eventuallyEq ((lt_mem_nhds ht).mono fun u hu => (he u hu).symm)
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


def gain (n : ℕ) : ℝ := -(1 / (2*(n+1:ℝ)))
def Recursion (r : ℕ → ℝ → ℝ) (v : ℕ → ℝ → ℝ) : Prop :=
  ∀ n t, 0 < t → Euler (r n) (v n t) t ∧ r (n+1) t = r n t + gain n * v n t

theorem expandR (p : ℝ) (n : ℕ) :
    ∃ H : Family d, Profile p H ∧ ∀ f : S d → ℝ, Integrable f (sigma d) →
      ∀ z r v, Recursion r v → (∀ t, 0 < t → r 0 t = smoothF (P p) f z t) →
      ∀ t, 0 < t → r n t = smoothF H f z t := by
  induction n with
  | zero => exact ⟨P p, profileP d p, fun _ _ _ _ _ _ h => h⟩
  | succ n ih =>
    obtain ⟨H,hH,h⟩ := ih
    obtain ⟨G,hG,g⟩ := profileStep hH (gain n)
    refine ⟨G,hG,?_⟩
    intro f hf z r v hr h₀ t ht
    have he := h f hf z r v hr h₀
    rw [(hr n t ht).2, he t ht, g f hf z t (v n t) ht ((hr n t ht).1.ofEq ht he)]

theorem expandD (p : ℝ) (n : ℕ) :
    ∃ H : Family d, Profile p H ∧ ∀ f : S d → ℝ, Integrable f (sigma d) →
      ∀ z r v, Recursion r v → (∀ t, 0 < t → r 0 t = smoothF (P p) f z t) →
      ∀ t, 0 < t → v n t = smoothF H f z t := by
  obtain ⟨H,hH,h⟩ := expandR (d:=d) p n
  obtain ⟨G,hG,g⟩ := hH.deriv
  refine ⟨G,hG,?_⟩
  intro f hf z r v hr h₀ t ht
  have h₁ := (hr n t ht).1.ofEq ht (h f hf z r v hr h₀)
  have h₂ := profileTransfer hH hG g hf z ht
  unfold Euler at h₁ h₂
  exact (div_left_inj₀ ht.ne').mp (h₁.unique h₂)

def regD (p : ℝ) (n : ℕ) (t : ℝ) (x y : S d) := t * derivativeK p n t * powK t (indexP p n) x y
lemma regularRec (p : ℝ) (x y : S d) :
    Recursion (fun n t => regularK p n t x y) (fun n t => regD p n t x y) := by
  intro n t ht
  constructor
  · apply (regularK_deriv p n ht x y).congr_deriv
    unfold regD
    field_simp
  unfold regD regularK gain derivativeK powK
  dsimp only
  rw [regular, pow_succ (t^2)]
  field_simp
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


variable (μ : Measure (S d)) [IsFiniteMeasure μ]

lemma frozeRight {Y : Type} [TopologicalSpace Y] {f : Y → Y → ℝ}
    (hc : Continuous (Function.uncurry f)) (z : Y) : Continuous (fun x => f x z) :=
  hc.comp (show Continuous (fun x : Y => (x,z)) by fun_prop)

lemma regDcont (p : ℝ) (z : S d) (n : ℕ) (ht : 0 < t) :
    Continuous (fun x => regD p n t x z) :=
  (continuous_const (y:=t * derivativeK p n t)).mul (frozeRight (continuousPowK ht (indexP p n)) z)

lemma regRcont (p : ℝ) (z : S d) (n : ℕ) (ht : 0 < t) :
    Continuous (fun x => regularK p n t x z) :=
  frozeRight (regContinuous p n ht) z

lemma derivCont (p : ℝ) (z : S d) (n : ℕ) :
    ContinuousOn (fun a : ℝ × S d => derivativeK p n a.1 * powK a.1 (indexP p n) a.2 z)
      (Set.Ioi 0 ×ˢ Set.univ) := by
  have h : Continuous (fun a : ℝ × S d => derivativeK p n a.1) := by unfold derivativeK; fun_prop
  have hc : Continuous (fun a : ℝ × S d => a.1^2 + dist a.2 z ^ 2) := by fun_prop
  exact h.continuousOn.mul (hc.continuousOn.rpow_const (fun a ha => Or.inl
    (show a.1^2 + dist a.2 z ^ 2 ≠ 0 by
      have : 0 < a.1 := ha.1
      positivity)))

lemma meanRec (p : ℝ) (z : S d) :
    Recursion (fun n t => ∫ x, regularK p n t x z ∂μ)
      (fun n t => ∫ x, regD p n t x z ∂μ) := by
  intro n t ht
  constructor
  · apply (compactDeriv μ (fun u x => regularK p n u x z)
      (fun u x => derivativeK p n u * powK u (indexP p n) x z)
      ht (fun _ hu => regRcont p z n hu) (fun u hu =>
        (continuous_const (y:=derivativeK p n u)).mul (frozeRight (continuousPowK hu (indexP p n)) z))
      (derivCont p z n) (fun _ hu x => regularK_deriv p n hu x z)).congr_deriv
    unfold regD
    dsimp only
    rw [integral_const_mul,integral_const_mul]
    field_simp
  dsimp only
  have hi := (regRcont p z n ht).integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
  have hj := (regDcont p z n ht).integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul, ← integral_add hi (hj.const_mul (gain n))]
  exact integral_congr_ae (Eventually.of_forall fun x => (regularRec p x z n t ht).2)
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


variable (μ : Measure (S d)) [IsFiniteMeasure μ]

def pot (μ : Measure (S d)) (s : ℝ) (x : S d) := ∫ y, K s (dist x y) ∂μ

lemma Kprod (hd : 2 ≤ d) (hs : s < d) :
    Integrable (fun q : S d × S d => K s (dist q.1 q.2)) ((sigma d).prod μ) := by
  have hm : Measurable (fun q : S d × S d => K s (dist q.1 q.2)) := by exact (Kmeas s).comp (show Measurable (fun q : S d × S d => dist q.1 q.2) by fun_prop)
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun x => Kint hd x hs,?_⟩
  have he (y : S d) : (∫ x, ‖K s (dist x y)‖ ∂sigma d) = radialMean d (fun r => ‖K s r‖) :=
    radialEq (fun r => ‖K s r‖) y
  dsimp only
  simp_rw [he]
  exact integrable_const _

lemma potInt (hd : 2 ≤ d) (hs : s < d) : Integrable (pot μ s) (sigma d) :=
  (Kprod μ hd hs).integral_prod_left

lemma potSwap (hd : 2 ≤ d) (hs : s < d) {w : S d → ℝ} (hw : Continuous w) :
    (∫ x, w x * pot μ s x ∂sigma d) = ∫ y, ∫ x, w x * K s (dist x y) ∂sigma d ∂μ := by
  unfold pot
  simp_rw [← integral_const_mul]
  apply integral_integral_swap
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  exact (Kprod μ hd hs).bdd_mul (f := fun q => w q.1) (hw.comp continuous_fst).aestronglyMeasurable
    (Eventually.of_forall fun q => hC q.1 (Set.mem_univ _))

lemma smooth_pot (hd : 2 ≤ d) (hp : 2*p < d) (ht : 0 < t) (z : S d) {a : ℝ}
    (h : ∀ x, (∫ y, P p t z y * K (2*p) (dist y x) ∂sigma d) = regularK p 0 t x z + a) :
    smoothF (P p) (pot μ (2*p)) z t =
      (∫ x, regularK p 0 t x z ∂μ) + μ.real Set.univ * a := by
  unfold smoothF
  rw [potSwap μ hd hp (Pcont p ht z)]
  simp_rw [h]
  rw [integral_add ((regRcont p z 0 ht).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const _),integral_const,smul_eq_mul]
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


variable (μ ν : Measure (S d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def pressure (μ ν : Measure (S d)) (p c : ℝ) (x : S d) := pot μ (2*p) x - pot ν (2*p) x + c
def smR (μ ν : Measure (S d)) (p c : ℝ) (z : S d) (n : ℕ) (t : ℝ) :=
  (∫ x, regularK p n t x z ∂μ) - (∫ x, regularK p n t x z ∂ν) + c
def smD (μ ν : Measure (S d)) (p : ℝ) (z : S d) (n : ℕ) (t : ℝ) :=
  (∫ x, regD p n t x z ∂μ) - (∫ x, regD p n t x z ∂ν)

lemma pressureInt (hd : 2 ≤ d) (hp : 2*p < d) (c : ℝ) :
    Integrable (pressure μ ν p c) (sigma d) :=
  ((potInt μ hd hp).sub (potInt ν hd hp)).add (integrable_const c)

lemma smRec (p c : ℝ) (z : S d) : Recursion (smR μ ν p c z) (smD μ ν p z) := by
  intro n t ht
  obtain ⟨h₁,h₂⟩ := meanRec μ p z n t ht
  obtain ⟨h₃,h₄⟩ := meanRec ν p z n t ht
  unfold Euler at h₁ h₃
  dsimp only at h₁ h₂ h₃ h₄
  constructor
  · apply ((h₁.sub h₃).add_const c).congr_deriv
    unfold smD
    ring
  unfold smR smD
  rw [h₂,h₄]
  ring

lemma altConvolution (hd : 2 ≤ d) (hp : 2*p < d) (ht : 0 < t) (z : S d) :
    ∃ a : ℝ, (p ≠ 0 → a = 0) ∧ ∀ x : S d,
      (∫ y, P p t z y * K (2*p) (dist y x) ∂sigma d) = regularK p 0 t x z + a := by
  by_cases he : p = 0
  · obtain ⟨a,ha⟩ := convolve hd hp ht z
    exact ⟨a,fun hn => (hn he).elim,ha⟩
  refine ⟨0,fun _ => rfl,?_⟩
  intro x
  by_cases h : 0 < p
  · simp only [K,regularK,regular,basic,h,show 0 < 2*p by positivity,ite_true,add_zero]
    exact convolvePower hd hp ht z x
  have hn : 2*p < 0 := by linarith [lt_of_le_of_ne (le_of_not_gt h) he]
  simp only [K,regularK,regular,basic,h,not_lt.mpr hn.le,hn.ne,he,ite_false,add_zero,mul_neg,
    integral_neg,convolvePower hd hp ht z x]
  rfl

lemma massPzero (hd : 2 ≤ d) (ht : 0 < t) (z : S d) : (∫ y, P 0 t z y ∂sigma d) = 1 := by
  have hi : 2*(0:ℝ) < d := by rw [mul_zero]; exact_mod_cast (show 0 < d by omega)
  simpa [powK] using convolvePower hd hi ht z z
end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}


def Adjusted (μ ν : Measure (S d)) (p c : ℝ) :=
  (p = 0 → μ.real Set.univ = ν.real Set.univ) ∧ (p ≠ 0 → c = 0)

variable {μ ν : Measure (S d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ}
lemma Adjusted.initial (ha : Adjusted μ ν p c) (hd : 2 ≤ d) (hp : 2*p < d) (z : S d) :
    ∀ t : ℝ, 0 < t → smR μ ν p c z 0 t = smoothF (P p) (pressure μ ν p c) z t := by
  intro t ht
  obtain ⟨a,ha',h⟩ := altConvolution hd hp ht z
  have hi := continuousTimes (Pcont p ht z) (potInt μ hd hp)
  have hj := continuousTimes (Pcont p ht z) (potInt ν hd hp)
  have hk := continuousTimes (Pcont p ht z) (integrable_const (μ:=sigma d) c)
  have he : smoothF (P p) (pressure μ ν p c) z t =
      smoothF (P p) (pot μ (2*p)) z t - smoothF (P p) (pot ν (2*p)) z t +
      (∫ y, P p t z y ∂sigma d) * c := by
    unfold smoothF pressure
    simp only [mul_add,mul_sub]
    rw [integral_add (f := fun y => P p t z y * pot μ (2*p) y - P p t z y * pot ν (2*p) y)
      (hi.sub hj) hk, integral_sub hi hj, integral_mul_const]
  rw [he,smooth_pot μ hd hp ht z h,smooth_pot ν hd hp ht z h]
  unfold smR
  by_cases hh : p = 0
  · rw [ha.1 hh,hh,massPzero hd ht z]
    ring
  rw [ha.2 hh,ha' hh]
  ring

theorem reconstructR (d n : ℕ) (hd : 2 ≤ d) (hp : 2*p < d) :
    ∃ H : Family d, Profile p H ∧ ∀ (μ ν : Measure (S d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (c : ℝ), Adjusted μ ν p c → ∀ z t, 0 < t →
        smR μ ν p c z n t = smoothF H (pressure μ ν p c) z t := by
  obtain ⟨H,hH,h⟩ := expandR (d:=d) p n
  refine ⟨H,hH,?_⟩
  intro μ ν _ _ c ha z
  exact h _ (pressureInt μ ν hd hp c) z _ _ (smRec μ ν p c z) (ha.initial hd hp z)

theorem reconstructD (d n : ℕ) (hd : 2 ≤ d) (hp : 2*p < d) :
    ∃ H : Family d, Profile p H ∧ ∀ (μ ν : Measure (S d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (c : ℝ), Adjusted μ ν p c → ∀ z t, 0 < t →
        smD μ ν p z n t = smoothF H (pressure μ ν p c) z t := by
  obtain ⟨H,hH,h⟩ := expandD (d:=d) p n
  refine ⟨H,hH,?_⟩
  intro μ ν _ _ c ha z
  exact h _ (pressureInt μ ν hd hp c) z _ _ (smRec μ ν p c z) (ha.initial hd hp z)
end CapScale
end
