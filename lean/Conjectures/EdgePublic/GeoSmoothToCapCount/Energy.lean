import Conjectures.EdgePublic.GeoSmoothToCapCount.Truncation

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
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]



lemma globalMono (μ ν : Measure (S d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hp : -1 < p) :
    AntitoneOn (fun u => formQ μ ν (regularK p 0 u)) (Set.Ioi 0) := by
  have h (u : ℝ) (hu : 0 < u) :
      HasDerivAt (fun t => formQ μ ν (regularK p 0 t))
        (derivativeK p 0 u * formQ μ ν (powK u (indexP p 0))) u := by
    have ha : locR (d:=d) p 0 0 1 (e0 d) = regularK p 0 := by funext t x y; simp [locR,weight]
    have hb : locP (d:=d) p 0 0 1 (e0 d) = (fun u => powK u (indexP p 0)) := by funext t x y; simp [locP,weight]
    simpa only [ha,hb] using
      regDeriv μ ν p 0 0 (show (0:ℝ) < 1 by norm_num) (e0 d) hu
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun _ hu => (h _ hu).continuousAt.continuousWithinAt
  · exact fun _ hu => (h _ (interior_subset hu)).differentiableAt.differentiableWithinAt
  intro u hu
  have hu' : 0 < u := interior_subset hu
  rw [(h u hu').deriv]
  apply mul_nonpos_of_nonpos_of_nonneg
  · have hs := slopeP_pos hp 0
    unfold derivativeK
    rw [neg_mul, neg_mul, neg_mul]
    exact neg_nonpos.mpr (by positivity)
  exact formQ_nonneg μ ν (e0 d) (continuousPowK hu' _) (powKPSD hu' (by unfold indexP;norm_num;linarith))

def particles (x : Fin N → S d) : Measure (S d) := ∑ i, Measure.dirac (x i)
instance (x : Fin N → S d) : IsFiniteMeasure (particles x) := by
  unfold particles
  infer_instance

lemma particlesInt (x : Fin N → S d) (g : S d → ℝ) :
    (∫ y, g y ∂particles x) = ∑ i, g (x i) := by
  rw [particles,integral_finsetSum_measure]
  · simp
  · intro i _
    apply integrable_dirac
    simp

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
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]



lemma basicBound (hl : -1 < p) (ht : 0 < t) (x y : S d) :
    basic p (t^2) - 4 * slopeP p 0 * (t^2)^(-indexP p 0) ≤ regularK p 0 t x y ∧
    regularK p 0 t x y ≤ basic p (t^2) := by
  have hs := slopeP_pos hl 0
  have ha : 0 < t^2 := by positivity
  change _ ≤ basic p (t^2 + dist x y ^ 2) ∧ basic p (t^2 + dist x y ^ 2) ≤ _
  by_cases h : x = y
  · rw [h,dist_self,zero_pow (by decide),add_zero]
    exact ⟨sub_le_self _ (by positivity),le_rfl⟩
  have hd := sq_pos_of_pos (dist_pos.mpr h)
  have he := lt_add_of_pos_right (t^2) hd
  obtain ⟨c,hc,hg⟩ := exists_deriv_eq_slope (basic p) he
    (fun _ hx => (basic_deriv p (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun _ hx => (basic_deriv p (ha.trans hx.1)).differentiableAt.differentiableWithinAt)
  rw [(basic_deriv p (ha.trans hc.1)).deriv,add_sub_cancel_left,eq_div_iff hd.ne'] at hg
  have hb : dist x y ^ 2 ≤ 4 := by
    have hf : dist x y ≤ 2 := sphere_dist_le_two x y
    nlinarith [dist_nonneg (x:=x) (y:=y)]
  have hu := Real.rpow_le_rpow_of_nonpos ha hc.1.le (show -indexP p 0 ≤ 0 by
    unfold indexP;norm_num;linarith)
  have hc' := ha.trans hc.1
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul hu hb hd.le (by positivity)) hs.le
  constructor
  · linarith
  · have hx : 0 ≤ slopeP p 0 * c^(-indexP p 0) * dist x y ^ 2 := by positivity
    linarith

lemma traceTop (hl : -1 < p) (ht : 0 < t) :
    traceR d p 0 t ≤ basic p (t^2) := by
  have h := integral_mono (cont_int (μ:=sigma d) (regRcont p (e0 d) 0 ht))
    (integrable_const (basic p (t^2))) (fun y => (basicBound hl ht y (e0 d)).2)
  simpa [traceR] using h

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
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]



lemma regComm (p : ℝ) (n : ℕ) (t : ℝ) (x y : S d) :
    regularK p n t x y = regularK p n t y x := by
  unfold regularK
  rw [dist_comm]

lemma flatReg (hr : 0 ≤ R) (p : ℝ) (n : ℕ) (t : ℝ) (z : S d) :
    (∫ y, regularK p n t z y ∂flat d R) = R * traceR d p n t := by
  rw [flatInt hr,← traceEq _ _ _ z]
  exact congrArg _ (integral_congr_ae (Eventually.of_forall fun y => regComm p n t z y))

lemma particlesReal (x : Fin N → S d) : (particles x).real Set.univ = N := by
  simpa using particlesInt x (fun _ => (1:ℝ))

lemma regularEnergy (x : Fin N → S d) (p : ℝ) (n : ℕ) (ht : 0 < t) :
 
    formQ (particles x) (flat d N) (regularK p n t) =
      (∑ i, ∑ j, regularK p n t (x i) (x j)) - N^2*traceR d p n t := by
  have h : quadrature (flat d N) (particles x) (regularK p n t) =
      quadrature (particles x) (flat d N) (regularK p n t) := by
    rw [← quad_symm _ _ (regContinuous p n ht)]
    exact congrArg _ (show (fun a b : S d => regularK p n t b a) = regularK p n t from
      funext fun a => funext fun b => regComm p n t b a)
  unfold formQ
  rw [h]
  simp only [quadrature,particlesInt,flatReg (Nat.cast_nonneg N),flatInt (Nat.cast_nonneg N),
    integral_const,probReal_univ,one_smul,particlesReal]
  ring

lemma globalTop (x : Fin N → S d) (hl : -1 < p) (ht : 0 < t) :
    -(N:ℝ)^2 * (4 * slopeP p 0 * (t^2)^(-indexP p 0)) ≤
      formQ (particles x) (flat d N) (regularK p 0 t) := by
  rw [regularEnergy _ _ _ ht]
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => (basicBound hl ht (x i) (x j)).1
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  linarith [mul_le_mul_of_nonneg_left (traceTop (d:=d) hl ht) (sq_nonneg (N:ℝ))]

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
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]



lemma globalPos (x : Fin N → S d) (hl : -1 < p) (ht : 0 < t) :
    0 ≤ formQ (particles x) (flat d N) (regularK p 0 t) := by
  have h := ((tendsto_rpow_neg_atTop (show 0 < indexP p 0 by unfold indexP;norm_num;linarith)).comp
    (tendsto_pow_atTop (α:=ℝ) (show (2:ℕ) ≠ 0 by decide)))
  have hh := (h.const_mul (4 * slopeP p 0)).const_mul (-(N:ℝ)^2)
  rw [mul_zero,mul_zero] at hh
  apply le_of_tendsto hh
  filter_upwards [eventually_ge_atTop t] with u hu
  exact (globalTop x hl (ht.trans_le hu)).trans
    (globalMono _ _ hl ht (ht.trans_le hu) hu)

lemma rowRegBound (hl : -1 < p) (hx : Function.Injective x) (i : Fin N) (n : ℕ) (t : ℝ) :
    (∑ j, regularK p n t (x i) (x j)) ≤ row (2*p) x i (x i) + regular p (t^2) 0 n := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  apply add_le_add
  · exact Finset.sum_le_sum fun j hj =>
      regularK_le p hl n t _ _ (hx.ne (Finset.mem_erase.mp hj).1.symm)
  simp [regularK]

lemma energyLower (hl : -1 < p) (hx : Function.Injective x) (ht : 0 < t) :
    (N:ℝ)^2 * traceR d p 0 t ≤
      (∑ i, row (2*p) x i (x i)) + N * basic p (t^2) := by
  have h := globalPos x hl ht
  rw [regularEnergy x p 0 ht,sub_nonneg] at h
  apply h.trans
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,regular,add_zero] using
    Finset.sum_le_sum (s:=Finset.univ) fun i _ => rowRegBound hl hx i 0 t

end CapScale
end
