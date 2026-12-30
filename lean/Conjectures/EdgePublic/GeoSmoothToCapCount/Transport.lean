import Conjectures.EdgePublic.GeoSmoothToCapCount.Smoothing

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


lemma bracket_triangle (ht : 0 < t) (x y z : S d) :
    bracket (dist x z / t) ≤ 2 * bracket (dist x y / t) * bracket (dist y z / t) := by
  have hh := div_le_div_of_nonneg_right (dist_triangle x y z) ht.le
  rw [add_div] at hh
  have hn := pow_le_pow_left₀ (by positivity) hh 2
  unfold bracket
  nlinarith [sq_nonneg (dist x y / t - dist y z / t),
    mul_nonneg (sq_nonneg (dist x y / t)) (sq_nonneg (dist y z / t))]

lemma Wtriangle {a : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (x y z : S d) :
    W a t x y * W a t y z ≤ (2:ℝ)^a * W a t x z := by
  unfold W weightR
  have he := Real.rpow_le_rpow_of_nonpos (bracket_pos _) (bracket_triangle ht x y z)
    (neg_nonpos.mpr ha)
  rw [Real.mul_rpow (mul_nonneg (by norm_num) (bracket_pos _).le) (bracket_pos _).le,
    Real.mul_rpow (by norm_num) (bracket_pos _).le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    mul_assoc] at he
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2:ℝ)^a)).mp he

lemma Wgrow {a : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (x y z : S d) :
    W (-a) t x z ≤ (2:ℝ)^a * W (-a) t x y * W (-a) t y z := by
  unfold W weightR
  simp only [neg_neg]
  rw [← Real.mul_rpow (by norm_num) (bracket_pos _).le,
    ← Real.mul_rpow (mul_nonneg (by norm_num) (bracket_pos _).le) (bracket_pos _).le]
  exact Real.rpow_le_rpow (bracket_pos _).le (bracket_triangle ht x y z) ha

lemma Wge {a : ℝ} (ha : 0 ≤ a) (x y : S d) : 1 ≤ W (-a) t x y := by
  unfold W weightR
  rw [neg_neg]
  exact Real.one_le_rpow (bracket_ge _) ha

lemma Wjoint (a m t : ℝ) (x y : S d) :
    Continuous (fun v => W a t v x * W m t y v) := by
  simp_rw [Wcomm m t y]
  exact (frozeRight (Wcont a t) x).mul (frozeRight (Wcont m t) y)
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


def overlap (d : ℕ) (a m : ℝ) := lowMoment d (a+m) / (2:ℝ)^a
lemma overlap_pos (hd : 2 ≤ d) (a m : ℝ) : 0 < overlap d a m :=
  div_pos (lowMoment_pos hd _) (by positivity)

lemma Wbridge (hd : 2 ≤ d) {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (ht : 0 < t) (hu : t ≤ 2) (x y : S d) :
    overlap d a m * t^d * W a t y x ≤ ∫ v, W a t v x * W m t y v ∂sigma d := by
  have hp : 0 < (2:ℝ)^a := by positivity
  have hh := mul_le_mul_of_nonneg_right (Wlow hd (add_nonneg ha hm) ht hu y) (Wpos a t y x).le
  apply le_of_mul_le_mul_left _ hp
  unfold overlap
  rw [show (2:ℝ)^a * (lowMoment d (a+m) / (2:ℝ)^a * t^d * W a t y x) =
      lowMoment d (a+m) * t^d * W a t y x by field_simp]
  apply hh.trans
  rw [← integral_mul_const, ← integral_const_mul]
  apply integral_mono ((Wint _ _ _ _).mul_const _)
    (((Wjoint a m t x y).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
  intro v
  dsimp only
  rw [← Wmul,Wcomm m t v y]
  have he := mul_le_mul_of_nonneg_right (Wtriangle ha ht v y x) (Wpos m t y v).le
  linarith only [he]

lemma Wfubini (a m t : ℝ) (x : S d) {f : S d → ℝ} (hf : Integrable f (sigma d)) :
    (∫ y, (∫ v, W a t v x * W m t y v ∂sigma d) * f y ∂sigma d) =
      ∫ v, W a t v x * (∫ y, W m t y v * f y ∂sigma d) ∂sigma d := by
  simp_rw [← integral_mul_const, ← integral_const_mul, mul_assoc]
  apply integral_integral_swap
  have hc : Continuous (fun q : S d × S d => W a t q.2 x * W m t q.1 q.2) :=
    ((frozeRight (Wcont a t) x).comp continuous_snd).mul (Wcont m t)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hi := hf.comp_fst (ν:=sigma d)
  simp_rw [← mul_assoc]
  exact hi.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall fun q => hC q (Set.mem_univ _))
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


lemma WI (a m t : ℝ) (x : S d) {f : S d → ℝ} (hf : Integrable f (sigma d)) :
    Integrable (fun y => (∫ v, W a t v x * W m t y v ∂sigma d) * f y) (sigma d) := by
  have hc : Continuous (fun q : S d × S d => W a t q.2 x * W m t q.1 q.2) :=
    ((frozeRight (Wcont a t) x).comp continuous_snd).mul (Wcont m t)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hi := hf.comp_fst (ν:=sigma d)
  simp_rw [← integral_mul_const]
  exact (hi.bdd_mul hc.aestronglyMeasurable
    (Eventually.of_forall fun q => hC q (Set.mem_univ _))).integral_prod_left

def weightedMass (m t : ℝ) (f : S d → ℝ) (x : S d) :=
  ∫ y, W m t y x * |f y| ∂sigma d

lemma weightedNN (m t : ℝ) (f : S d → ℝ) (x : S d) : 0 ≤ weightedMass m t f x :=
  integral_nonneg fun y => mul_nonneg (Wpos m t y x).le (abs_nonneg _)

lemma mass_ineq (hd : 2 ≤ d) {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m)
    (ht : 0 < t) (hu : t ≤ 2) {f : S d → ℝ} (hf : Integrable f (sigma d)) (x : S d) :
    overlap d a m * t^d * weightedMass a t f x ≤
      ∫ v, W a t v x * weightedMass m t f v ∂sigma d := by
  unfold weightedMass
  rw [← Wfubini a m t x hf.abs, ← integral_const_mul]
  apply integral_mono ((continuousTimes (frozeRight (Wcont a t) x) hf.abs).const_mul _) (WI _ _ _ _ hf.abs)
  intro y
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Wbridge hd ha hm ht hu x y) (abs_nonneg _)

lemma mass_mono {f g : S d → ℝ} (hf : Integrable f (sigma d)) (hg : Integrable g (sigma d))
    {b : ℝ} (he : ∀ y, |f y| ≤ |g y| + b) (m t : ℝ) (x : S d) :
    weightedMass m t f x ≤ weightedMass m t g x + disk (sigma d) m t x * b := by
  unfold weightedMass disk
  rw [← integral_mul_const, ← integral_add (continuousTimes (frozeRight (Wcont m t) x) hg.abs)
    ((Wint _ _ _ _).mul_const b)]
  apply integral_mono (continuousTimes (frozeRight (Wcont m t) x) hf.abs)
    ((continuousTimes (frozeRight (Wcont m t) x) hg.abs).add ((Wint _ _ _ _).mul_const b))
  intro y
  simp only [Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (he y) (Wpos _ _ _ _).le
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


structure Localized (m q t V : ℝ) (f : S d → S d → ℝ) : Prop where
  pos : 0 < t
  small : t ≤ 2
  dim : 2 ≤ d
  grow : 0 ≤ q
  decay : (d:ℝ) < 2*m
  nn : 0 ≤ V
  int : ∀ x, Integrable (f x) (sigma d)
  bound : ∀ x, weightedMass m t (f x) x ≤ V * t^d
  shift : ∀ x v y, |f x y| ≤ |f v y| + V * W (-q) t v x

variable {m q V : ℝ} {f : S d → S d → ℝ}
lemma Localized.far (h : Localized m q t V f) (x v : S d) :
    weightedMass m t (f x) v ≤ (1+moment d m) * t^d * V * W (-q) t v x := by
  apply (mass_mono (h.int x) (h.int v) (h.shift x v) m t v).trans
  apply (add_le_add (h.bound v) (mul_le_mul_of_nonneg_right
    (Wupper h.dim h.decay h.pos v) (mul_nonneg h.nn (Wpos (-q) t v x).le))).trans
  linarith only [mul_le_mul_of_nonneg_left (Wge (t:=t) h.grow v x) (mul_nonneg h.nn (pow_pos h.pos d).le)]

def extendC (d : ℕ) (a m q : ℝ) :=
  (1 + moment d m) * moment d (a-q) / overlap d a m

lemma extendC_pos (hd : 2 ≤ d) (a m q : ℝ) : 0 < extendC d a m q :=
  div_pos (mul_pos (add_pos one_pos (moment_pos hd _)) (moment_pos hd _)) (overlap_pos hd _ _)

lemma Localized.center (h : Localized m q t V f) {a : ℝ} (ha : (d:ℝ) < 2*(a-q)) (x : S d) :
    weightedMass a t (f x) x ≤ extendC d a m q * V * t^d := by
  have hd : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have hm : 0 ≤ m := by linarith [h.decay]
  have ha' : 0 ≤ a := by linarith [h.grow]
  let K := (1+moment d m) * t^d * V
  have hK : 0 ≤ K :=
    mul_nonneg (mul_nonneg (add_pos one_pos (moment_pos h.dim _)).le (pow_pos h.pos _).le) h.nn
  have ho := overlap_pos h.dim a m
  have ht := h.pos
  apply le_of_mul_le_mul_left _ (mul_pos ho (pow_pos ht d))
  apply (mass_ineq h.dim ha' hm ht h.small (h.int x) x).trans
  calc
    _ ≤ ∫ v, K * W (a-q) t v x ∂sigma d := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun v =>
        mul_nonneg (Wpos _ _ _ _).le (weightedNN _ _ _ _)) ((Wint _ _ _ _).const_mul K)
      refine Eventually.of_forall fun v => ?_
      apply (mul_le_mul_of_nonneg_left (h.far x v) (Wpos _ _ _ _).le).trans
      change W a t v x * (K * W (-q) t v x) ≤ _
      rw [mul_left_comm, Wmul, sub_eq_add_neg]
    _ ≤ K * (moment d (a-q) * t^d) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (Wupper h.dim ha ht x) hK
    _ = _ := by unfold extendC K; field_simp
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
variable {m q V B u : ℝ} {f : S d → S d → ℝ}


lemma Localized.extend (h : Localized m q B V f) {a : ℝ} (ha : (d:ℝ) < 2*(a-q)) (x z : S d) :
    weightedMass a B (f z) x ≤ (extendC d a m q + moment d a) * V * B^d * W (-q) B x z := by
  apply (mass_mono (h.int z) (h.int x) (h.shift z x) a B x).trans
  have ha' : (d:ℝ) < 2*a := by linarith [h.grow]
  apply (add_le_add (h.center ha x) (mul_le_mul_of_nonneg_right (Wupper h.dim ha' h.pos x)
    (mul_nonneg h.nn (Wpos _ _ _ _).le))).trans
  linarith only [mul_le_mul_of_nonneg_left (Wge (t:=B) h.grow x z)
    (mul_nonneg (mul_nonneg (extendC_pos h.dim a m q).le h.nn) (pow_pos h.pos d).le)]

def spreadC (d : ℕ) (p m q u : ℝ) :=
  maxP d p * (extendC d (d-p) m q + moment d (d-p)) / u^d

lemma spreadC_pos (hd : 2 ≤ d) (hp : 2*p < d) (m q : ℝ) (hu : 0 < u) :
    0 < spreadC d p m q u :=
  div_pos (mul_pos (maxP_pos hd hp) (add_pos (extendC_pos hd _ _ _) (moment_pos hd _))) (pow_pos hu d)

lemma weightedScale {g : S d → ℝ} (hg : Integrable g (sigma d)) {a : ℝ} (ha : 0 ≤ a)
    (ht : 0 < B) (hu : 0 < u) (hu' : u ≤ 1) (x : S d) :
    weightedMass a (u*B) g x ≤ weightedMass a B g x := by
  apply integral_mono (continuousTimes (frozeRight (Wcont a (u*B)) x) hg.abs)
    (continuousTimes (frozeRight (Wcont a B) x) hg.abs)
  exact fun y => mul_le_mul_of_nonneg_right (Wscale ht ha hu hu' y x) (abs_nonneg _)

lemma asWeighted (p : ℝ) (ht : 0 < t) (g : S d → ℝ) (x : S d) :
    A p t g x = normalP d p t / t^d * weightedMass (d-p) t g x := by
  unfold A smoothF weightedMass
  simp_rw [PtoW ht,Wcomm _ _ x,mul_assoc,integral_const_mul]

lemma Localized.spread (h : Localized m q B V f) (hp : 2*p < d) (ha : (d:ℝ) < 2*(d-p-q))
    (hu : 0 < u) (hu' : u ≤ 1) (x z : S d) :
    A p (u*B) (f z) x ≤ spreadC d p m q u * V * W (-q) B x z := by
  have hb := h.pos
  have ht := mul_pos hu hb
  have h₁ := normalP_le h.dim hp ht ((mul_le_of_le_one_left hb.le hu').trans h.small)
  have h₂ := weightedScale (h.int z) (show 0 ≤ (d:ℝ)-p by linarith [Nat.cast_nonneg (α:=ℝ) d])
    hb hu hu' x
  rw [asWeighted p ht]
  apply (mul_le_mul (div_le_div_of_nonneg_right h₁ (pow_pos ht d).le)
    (h₂.trans (h.extend ha x z)) (weightedNN _ _ _ _)
    (div_pos (maxP_pos h.dim hp) (pow_pos ht d)).le).trans
  unfold spreadC
  apply le_of_eq
  rw [mul_pow]
  field_simp
end CapScale
end
