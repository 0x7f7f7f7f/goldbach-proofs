import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M11
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section

-- === StanleyM3.HFT.FirstCorrection ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

theorem correction (hw : Place.Base K w) (ht : 1 < w t) (hu : w u ≤ 1) (hn : u ≠ 0)
    {F : K[X]} {A : K} (hA : A ≠ 0)
    (hs : w (z-algebraMap K E A*t^q) < w t^q) (he : aeval t F = u*z) :
    ∃ (l : ℕ) (b : K), l ≤ q ∧ b ≠ 0 ∧ w (u*t^l-algebraMap K E b) < 1 := by
  have hα : w (algebraMap K E A*t^q) = w t^q := by rw [map_mul,hw.eq hA,map_pow,one_mul]
  have hz := (near_value (hs.trans_eq hα.symm)).trans hα
  have hp := zero_lt_one.trans ht
  have hf : F ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    exact mul_ne_zero hn (w.pos_iff.mp (hz.symm ▸ pow_pos hp q)) he.symm
  have hv : w u*w t^q = w t^F.natDegree := by rw [← hz,← map_mul,← he,hw.large ht hf]
  have hd := (pow_right_strictMono₀ ht).le_iff_le.mp
    (hv.symm.trans_le (mul_le_of_le_one_left zero_le hu))
  have hb := leadingCoeff_ne_zero.mpr hf
  refine ⟨q-F.natDegree,F.leadingCoeff/A,Nat.sub_le ..,div_ne_zero hb hA,?_⟩
  have h₁ := single_lead hw ht (le_refl F.natDegree)
  rw [← leadingCoeff,he] at h₁
  have h₂ : w (u*(algebraMap K E A*t^q)-u*z) < w t^F.natDegree := by
    rw [w.map_sub_swap,← mul_sub,map_mul,← hv]
    exact mul_lt_mul_of_pos_left hs (w.pos_iff.mpr hn)
  have h := near_chain h₂ h₁
  have ha' := (map_ne_zero_iff (algebraMap K E) (algebraMap K E).injective).mpr hA
  have eq : u*(algebraMap K E A*t^q) - algebraMap K E F.leadingCoeff*t^F.natDegree =
      (u*t^(q-F.natDegree)-algebraMap K E (F.leadingCoeff/A))*algebraMap K E A*t^F.natDegree := by
    rw [map_div₀,sub_mul,div_mul_cancel₀ _ ha',sub_mul,mul_right_comm _ (algebraMap K E A),
      mul_assoc u,← pow_add,Nat.sub_add_cancel hd]
    ring
  rw [eq,map_mul,map_mul,hw.eq hA,mul_one,map_pow] at h
  exact (mul_lt_mul_iff_left₀ (pow_pos hp F.natDegree)).mp (by rwa [one_mul])

theorem cubic_line (h : Reverse K t u P) (hw : Place.Base K w) (ht : 1 < w t)
    (hu : w u ≤ 1) (hp : 0 < p) (hd : P.natDegree = 3) (h₁ : (P.coeff 1).natDegree = 2*p)
    (h₂ : (P.coeff 2).natDegree ≤ p) (c : K) :
    ∃ z, w (z-algebraMap K E (P.coeff 1).leadingCoeff*t^(2*p)) < w t^(2*p) ∧
      aeval t (-(P.eval (C c))) = (u-algebraMap K E c)*z := by
  let b := algebraMap K E c
  have hb : w b ≤ 1 := hw c
  let A := aeval t (P.coeff 1)
  let B := aeval t (P.coeff 2)
  have hb' : w B ≤ w t^p := by
    unfold B
    by_cases he : P.coeff 2 = 0
    · rw [he,map_zero,map_zero]; exact zero_le
    rw [hw.large ht he]
    exact pow_le_pow_right₀ ht.le h₂
  have hsmall := pow_lt_pow_right₀ ht (show p < 2*p by omega)
  have hone := one_lt_pow₀ ht (show 2*p ≠ 0 by omega)
  have hl := single_lead hw ht (le_refl (P.coeff 1).natDegree)
  rw [← leadingCoeff,h₁] at hl
  refine ⟨A + (u+b)*B + (u^2+u*b+b^2),?_,?_⟩
  · rw [add_sub_right_comm,add_sub_right_comm A]
    apply (w.map_add _ _).trans_lt
    apply max_lt
    · apply (w.map_add _ _).trans_lt
      rw [map_mul]
      exact max_lt hl ((mul_le_of_le_one_left zero_le ((w.map_add _ _).trans
        (max_le hu hb))).trans_lt (hb'.trans_lt hsmall))
    apply lt_of_le_of_lt _ hone
    apply (w.map_add _ _).trans
    rw [map_pow]
    refine max_le ((w.map_add _ _).trans ?_) (pow_le_one₀ zero_le hb)
    rw [map_pow,map_mul]
    exact max_le (pow_le_one₀ zero_le hu) ((mul_le_of_le_one_right zero_le hb).trans hu)
  have e (v : E) : val₂ P t v = aeval t (P.coeff 0) + A*v + B*v^2 + v^3 := by
    have h₃ : P.coeff 3 = 1 := by rw [← hd]; exact h.monic.leadingCoeff
    rw [val₂,eval_eq_sum_range,h.monic.natDegree_map,hd]
    simp [Finset.sum_range_succ,coeff_map,h₃,A,B,along]
  have hc : aeval t (P.eval (C c)) = val₂ P t b := by
    rw [val₂,show b = along K t (C c) from (aeval_C t c).symm,eval_map_apply]; rfl
  rw [map_neg,hc,← zero_sub,← h.vanish,e,e]
  unfold b
  ring


theorem first_term (h : Reverse K t u P) (hw : Place.Base K w) (ht : 1 < w t)
    (hu : w u ≤ 1) (htr : Transcendental K u) (hp : 0 < p) (hd : P.natDegree = 3)
    (h₁ : (P.coeff 1).natDegree = 2*p) (h₂ : (P.coeff 2).natDegree ≤ p) :
    ∃ (c b : K) (l : ℕ), b ≠ 0 ∧ 0 < l ∧ l ≤ 2*p ∧
      w ((u-algebraMap K E c)*t^l-algebraMap K E b) < 1 := by
  have aux (c : K) :
      ∃ (l : ℕ) (b : K), l ≤ 2*p ∧ b ≠ 0 ∧
        w ((u-algebraMap K E c)*t^l-algebraMap K E b) < 1 := by
    obtain ⟨z,hz,he⟩ := cubic_line h hw ht hu hp hd h₁ h₂ c
    have hn : u ≠ algebraMap K E c := fun e => htr (e.symm ▸ isAlgebraic_algebraMap c)
    exact correction hw ht (by
      rw [sub_eq_add_neg]
      apply (w.map_add _ _).trans
      rw [w.map_neg]; exact max_le hu (hw _)) (sub_ne_zero.mpr hn)
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (by omega : 0 < (P.coeff 1).natDegree))) hz he
  obtain ⟨l,c,hl,hc,he⟩ := aux 0
  by_cases h0 : l = 0
  · rw [map_zero,sub_zero,h0,pow_zero,mul_one] at he
    obtain ⟨n,b,hn,hb,hb'⟩ := aux c
    refine ⟨c,b,n,hb,Nat.pos_of_ne_zero fun e => ?_,hn,hb'⟩
    rw [e,pow_zero,mul_one] at hb'
    rw [w.map_sub_swap,w.map_sub_eq_of_lt_left (he.trans_eq (hw.eq hb).symm),hw.eq hb] at hb'
    exact lt_irrefl _ hb'
  exact ⟨0,c,l,hc,Nat.pos_of_ne_zero h0,hl,he⟩

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.Rotation ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}

def Correction (K : Type) [Field K] [Algebra K E] (w : Valuation E Γ) (t u : E) (r : ℕ) :=
  ∃ (c b : K) (l : ℕ), b ≠ 0 ∧ 0 < l ∧ 2*l < r ∧
    w ((u-algebraMap K E c)*t^l-algebraMap K E b) < 1

theorem correction_size (hw : Place.Base K w) (ht : 1 < w t) {c b : K}
    (hb : b ≠ 0) (hp : 0 < p) (he : w ((u-algebraMap K E c)*t^p-algebraMap K E b) < 1) :
    w (u-algebraMap K E c) * w t^p = 1 ∧ w (u-algebraMap K E c) < 1 := by
  have hv := (near_value (he.trans_eq (hw.eq hb).symm)).trans (hw.eq hb)
  rw [map_mul,map_pow] at hv
  refine ⟨hv,lt_of_not_ge fun h => ?_⟩
  exact (one_lt_pow₀ ht hp.ne').not_ge ((le_mul_of_one_le_left zero_le h).trans_eq hv)

theorem rotation [CharZero K] (hw : Place.Base K w) (hc : Cyclotomic K) (ht : 1 < w t)
    (hζ : IsPrimitiveRoot z r) (hy : w (y-z*t) < w t)
    (h : Correction K w t u r) (h' : Correction K w y u r) : False := by
  obtain ⟨c,b,i,hb,hi,hir,he⟩ := h
  obtain ⟨c',b',i',hb',hi',_,he'⟩ := h'
  have hr : 0 < r := by omega
  have hz := power_unit hr hζ.pow_eq_one w
  have hzt : w (z*t) = w t := by rw [map_mul,hz,one_mul]
  have hv := (near_value (hy.trans_eq hzt.symm)).trans hzt
  obtain ⟨h₁,h₂⟩ := correction_size hw ht hb hi he
  obtain ⟨h₃,h₄⟩ := correction_size hw (ht.trans_eq hv.symm) hb' hi' he'
  have hcc : c = c' := by
    by_contra hne
    rw [w.map_sub_swap] at h₂
    have e := near_chain h₂ h₄
    rw [← map_sub,hw.eq (sub_ne_zero.mpr hne)] at e
    exact lt_irrefl _ e
  subst c'
  rw [hv] at h₃
  have hn : 0 < w (u-algebraMap K E c) := pos_of_mul_pos_left (h₁.symm ▸ zero_lt_one) zero_le
  have hii := (pow_right_strictMono₀ ht).injective (mul_left_cancel₀ hn.ne' (h₁.trans h₃.symm))
  subst i'
  have e₁ := near_pow (hy.trans_eq hzt.symm) i
  rw [hzt,mul_pow] at e₁
  have e₂ : w ((u-algebraMap K E c)*y^i-z^i*((u-algebraMap K E c)*t^i)) < 1 := by
    rw [mul_left_comm (z^i),← mul_sub,map_mul,← h₁]
    exact mul_lt_mul_of_pos_left e₁ hn
  have e₃ := near_scale (show w (z^i) = 1 by rw [map_pow,hz,one_pow]) he
  rw [w.map_sub_swap] at he'
  have e := near_chain he' (near_chain e₂ e₃)
  have hza : IsAlgebraic K z := IsAlgebraic.of_pow hr (by rw [hζ.pow_eq_one]; exact isAlgebraic_one)
  have heq : algebraMap K E b' = z^i * algebraMap K E b := by
    by_contra hne
    rw [unit_alg hw ((isAlgebraic_algebraMap _).sub ((hza.pow _).mul (isAlgebraic_algebraMap _)))
      (sub_ne_zero.mpr hne)] at e
    exact lt_irrefl _ e
  have eq : z^i = algebraMap K E (b'/b) := by
    rw [map_div₀,heq,mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hb)]
  exact hir.not_ge (Nat.le_of_dvd (by omega) (pure_power hc hr hζ eq))

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.Reverse ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch
variable [IsAlgClosed E] {P : (lower π (j-1))[X][X]}

theorem Frame.expansion (f : Frame π r j 3 l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hw : Place.Base (lower π (j-1)) w) (htt : 1 < w t) (hu : w (π (p j)) ≤ 1) :
    Correction (lower π (j-1)) w t (π (p j)) r := by
  obtain ⟨P,hP⟩ := f.poly hx ht
  obtain ⟨hp,hr,A,hm,ha,hn,he⟩ := f.quadratic hx ht hP
  obtain ⟨hd,h₁,h₂⟩ := bounded_cubic hP (hP.box (f.cap hx ht)) hp hw htt hu
    (f.degree hx ht hP) hm ha hn he
  obtain ⟨c,b,i,hb,hi,hi',hh⟩ := first_term hP hw htt hu f.utr hp hd h₁ h₂
  exact ⟨c,b,i,hb,hi,by omega,hh⟩

theorem Frame.no_bounded (f : Frame π r j 3 l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hw : Place.Base (lower π (j-1)) w) (htt : 1 < w t) (hu : w (π (p j)) ≤ 1) : False := by
  have hr : 0 < r := by have := f.hj; omega
  let : NeZero r := ⟨hr.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot E r
  have hv : w (ζ*t) = w t := by rw [map_mul,power_unit hr hζ.pow_eq_one w,one_mul]
  have ho := only_max f.d f.sep f.hn hx
  have hsh := short_of_max f.d.toSizes hx ho le_rfl
  have hlt := hu.trans_lt (one_lt_pow₀ htt f.d.pos.ne')
  have ha := close_core hw htt hlt hsh ho
  have hb := close_core hw (htt.trans_eq hv.symm) (by rwa [hv]) hsh ho
  rw [hv,mul_pow,hζ.pow_eq_one,one_mul] at hb
  rw [w.map_sub_swap] at ha
  have he : w ((x.D.map π).eval (ζ*t)) < w t^(x.D.map π).natDegree := by
    rw [x.D_monic.natDegree_map,D_degree,ho,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C]
    rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C] at ht
    rw [eq_neg_of_add_eq_zero_right ht,← sub_eq_add_neg]
    exact near_chain hb ha
  obtain ⟨y,hy,he'⟩ := near_root (x.D_monic.map π) he
  rw [w.map_sub_swap] at he'
  have hly := (near_value (he'.trans_eq hv.symm)).trans hv
  exact rotation hw (lower_cyclotomic f.d.ind (by have := f.d.lt; omega)) htt hζ he'
    (f.expansion hx ht hw htt hu) (f.expansion hx hy hw (htt.trans_eq hly.symm) hu)

theorem Frame.sharp (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hP : Reverse (lower π (j-1)) t (π (p j)) P) : P.natDegree ≤ k ∧ (k = 3 → P.natDegree ≤ 2) := by
  have h := f.degree hx ht hP
  refine ⟨h,fun hk => ?_⟩
  subst k
  by_contra! hd
  obtain ⟨_,_,A,hm,ha,_,he⟩ := f.quadratic hx ht hP
  obtain ⟨hm',hd'⟩ := roof_monic (limit r 3) hP.monic
  obtain ⟨c,hc⟩ := linear_leftover hm hm' he (by omega)
  obtain ⟨W,hw,htt,hu⟩ := f.lift_bounded hx ht hP hc
  exact f.no_bounded hx ht hw htt hu

end StanleyM3.HFT.Low
namespace StanleyM3.HFT
open Low RTree Unused Polynomial
variable {r j k : ℕ} {x : RTree} {l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] [IsAlgClosed E] {π : R →+* E} {t : E}

/-- Reverse branch, expressed by its generic point (t,u) and the kernel of
evaluation. The monic polynomial divides every relation at this point. -/
theorem reverse (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t) :
    ∃ P, Reverse (lower π (j-1)) t (π (p j)) P ∧
      P.natDegree ≤ k ∧ (k = 3 → P.natDegree ≤ 2) ∧
      (∀ F, val₂ F t (π (p j)) = 0 → P ∣ F) ∧
      (∀ W : ValuationSubring E, Place.Base (lower π (j-1)) W.valuation → 1 < W.valuation t →
        ∃ z, (P.map (along (lower π (j-1)) t)).IsRoot z ∧ 1 < W.valuation z) := by
  obtain ⟨P,hP⟩ := f.poly hx ht
  obtain ⟨hd,hs⟩ := f.sharp hx ht hP
  refine ⟨P,hP,hd,hs,fun _ e => rev_dvd hP.tr hP.monic hP.eqn e,fun W hw htt => ?_⟩
  rw [hP.eqn]
  exact some_unbounded hw htt f.utr hP.alg (f.cap hx ht)

end StanleyM3.HFT
end

-- === StanleyM3.HFT.Secant ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

/-- t times the divided difference at the two parameters. -/
def sec (t y a b : E) := (b-a)*t/(y-t)

theorem sec_mul (t y a b u z : E) :
    sec t y (a*u) (b*z) = sec t y a b * u + b * sec t y u z := by
  unfold sec
  ring

theorem sec_pow (hw : Place.Base K w) (ht : 1 < w t) (hy : w (y-t) < w t) (hn : y ≠ t) (i : ℕ) :
    w (sec t y (t^i) (y^i) - (i:E)*t^i) < w t^i := by
  have hp := zero_lt_one.trans ht
  induction i with
  | zero => simp [sec]
  | succ i ih =>
    have hv : w ((i:E)*t^i) ≤ w t^i := by
      rw [map_mul,map_pow]
      exact mul_le_of_le_one_left zero_le (by simpa using hw (i : K))
    have h₁ := approx_mul (pow_pos hp i) hp hv le_rfl ih (by rw [sub_self,map_zero]; exact hp : w (t-t) < w t)
    have h₃ := approx_mul (pow_pos hp i) hp (map_pow w t i).le le_rfl (near_pow hy i)
      (by rw [sub_self,map_zero]; exact hp : w (t-t) < w t)
    have hs : sec t y t y = t := by unfold sec; rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn)]
    rw [pow_succ,pow_succ,pow_succ,sec_mul,hs,Nat.cast_succ,add_mul,one_mul,← mul_assoc, add_sub_add_comm]
    exact (w.map_add _ _).trans_lt (max_lt h₁ h₃)

theorem sec_lead (hw : Place.Base K w) (ht : 1 < w t) (hy : w (y-t) < w t) (hn : y ≠ t)
    {F : K[X]} (hd : F.natDegree ≤ n) :
    w (sec t y (aeval t F) (aeval y F) -
      (n:E)*algebraMap K E (F.coeff n)*t^n) < w t^n := by
  let g := fun i => algebraMap K E (F.coeff i)
  have hp := zero_lt_one.trans ht
  have hv (i : ℕ) : w ((i:E)*t^i) ≤ w t^i := by
    rw [map_mul,map_pow]
    exact mul_le_of_le_one_left zero_le (by simpa using hw (i : K))
  have he (i : ℕ) (hi : i ∈ Finset.range (n+1)) :
      w (g i * sec t y (t^i) (y^i) - if i = n then (n:E)*g n*t^n else 0) < w t^n := by
    have hh := sec_pow hw ht hy hn i
    split
    · next h =>
      subst i
      rw [mul_comm (n:E),mul_assoc,← mul_sub,map_mul]
      exact (mul_le_of_le_one_left zero_le (hw _)).trans_lt hh
    next h =>
      rw [sub_zero,map_mul]
      apply lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hw _))
      apply lt_of_le_of_lt _ (pow_lt_pow_right₀ ht (by simp at hi; omega : i < n))
      rw [← sub_add_cancel (sec t y (t^i) (y^i)) ((i:E)*t^i)]
      exact (w.map_add _ _).trans (max_le hh.le (hv _))
  have h := w.map_sum_lt (pow_pos hp n).ne' he
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq'] at h
  simp only [Finset.mem_range,Nat.lt_succ_self,↓reduceIte] at h
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hd),aeval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  simp only [sec,Algebra.smul_def,← Finset.sum_sub_distrib,Finset.sum_mul,Finset.sum_div,g,
    ← mul_sub, mul_assoc,mul_div_assoc] at h ⊢
  exact h


theorem sec_value (hw : Place.Base K w) (_ht : 1 < w t) (hn : y ≠ t)
    (ha : IsAlgebraic K a) (hne : a ≠ 0)
    (h : w (sec t y b z - a*t^n) < w t^n) : w (z-b)*w t = w t^n*w (y-t) := by
  have hv : w (a*t^n) = w t^n := by rw [map_mul,map_pow,unit_alg hw ha hne,one_mul]
  have h₁ := (near_value (h.trans_eq hv.symm)).trans hv
  rw [sec,map_div₀,map_mul] at h₁
  exact (div_eq_iff (w.pos_iff.mpr (sub_ne_zero.mpr hn)).ne').mp h₁

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.ReverseSlope ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

theorem sec_sum (P : K[X][X]) (t y u : E) : sec t y (val₂ P t u) (val₂ P y u) =
    ∑ i ∈ Finset.range (P.natDegree+1), sec t y (aeval t (P.coeff i)) (aeval y (P.coeff i))*u^i := by
  unfold val₂ sec
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le),
    eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le),← Finset.sum_sub_distrib,
    Finset.sum_mul,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_map,coeff_map]
  change (aeval y (P.coeff i)*u^i-aeval t (P.coeff i)*u^i)*t/(y-t) = _
  ring

theorem slope_sum (h : Box p n P) (a : E) :
    ∑ i ∈ Finset.range (P.natDegree+1),
      ((n-p*i : ℕ):E)*algebraMap K E ((P.coeff i).coeff (n-p*i))*a^i =
    (n:E)*aeval a (roof p n P) - (p:E)*a*aeval a (derivative (roof p n P)) := by
  rw [roof,derivative_sum,map_sum,map_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_C_mul_X_pow,map_mul,map_pow,aeval_C,aeval_X,map_mul,aeval_C,map_mul,map_natCast,map_pow,aeval_X]
  by_cases hi : P.coeff i = 0
  · simp [hi]
  have := h i hi
  rw [Nat.cast_sub (by omega : p*i ≤ n),Nat.cast_mul]
  cases i with
  | zero => simp
  | succ i => rw [Nat.succ_sub_one,pow_succ]; ring

theorem sec_approx (h : Box p n P) (hw : Place.Base K w) (ht : 1 < w t)
    (hy : w (y-t) < w t) (hn : y ≠ t)
    (ha : w a ≤ 1) (hu : w (u-a*t^p) < w t^p) :
    w (sec t y (val₂ P t u) (val₂ P y u) -
      ((n:E)*aeval a (roof p n P) - (p:E)*a*aeval a (derivative (roof p n P)))*t^n) < w t^n := by
  rw [sec_sum,← slope_sum h,Finset.sum_mul,← Finset.sum_sub_distrib]
  have hp := zero_lt_one.trans ht
  refine w.map_sum_lt (pow_pos hp n).ne' ?_
  intro i _
  by_cases hi : P.coeff i = 0
  · simpa [hi,sec] using pow_pos hp n
  have hi' := h i hi
  have hb : w (a*t^p) ≤ w t^p := by
    rw [map_mul,map_pow]; exact mul_le_of_le_one_left zero_le ha
  have h₁ := sec_lead hw ht hy hn (show (P.coeff i).natDegree ≤ n-p*i by omega)
  have h₂ := approx_pow (pow_pos hp p) hb hu i
  have h₃ := approx_mul (pow_pos hp _) (pow_pos (pow_pos hp p) i)
    (by rw [map_mul,map_mul,map_pow]; apply mul_le_of_le_one_left zero_le
        exact (mul_le_of_le_one_right zero_le (hw _)).trans (by simpa using hw ((n-p*i : ℕ):K)))
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hb _) h₁ h₂
  rw [mul_pow,← pow_mul,← pow_mul,← pow_add,Nat.sub_add_cancel (show p*i ≤ n by omega)] at h₃
  rw [show ((n-p*i : ℕ):E)*algebraMap K E ((P.coeff i).coeff (n-p*i))*t^(n-p*i)*(a^i*t^(p*i)) =
       ((n-p*i : ℕ):E)*algebraMap K E ((P.coeff i).coeff (n-p*i))*a^i*t^n by
         conv_rhs => arg 2; rw [← Nat.sub_add_cancel (show p*i ≤ n by omega),pow_add]
         ring] at h₃
  exact h₃


theorem simple_lead [CharZero K] (ha : IsAlgebraic K a) {F : K[X]} (hf : F ≠ 0)
    (he : aeval a F = 0) (hd : F.natDegree < 2*(minpoly K a).natDegree) :
    aeval a (derivative F) ≠ 0 := by
  obtain ⟨G,rfl⟩ := minpoly.dvd K a he
  have hne : G ≠ 0 := right_ne_zero_of_mul hf
  rw [natDegree_mul (minpoly.ne_zero ha.isIntegral) hne] at hd
  rw [derivative_mul,map_add,map_mul,map_mul,minpoly.aeval,zero_mul,add_zero]
  refine mul_ne_zero ((minpoly.irreducible ha.isIntegral).separable.aeval_derivative_ne_zero
    (minpoly.aeval K a)) (fun hz => ?_)
  have := natDegree_le_of_dvd (minpoly.dvd K a hz) hne
  omega

theorem reverse_distance [CharZero K] [CharZero E] (h : Reverse K t u P)
    (hb : Box p (p*P.natDegree) P) (hp : 0 < p) (hw : Place.Base K w) (ht : 1 < w t)
    (hy : w (y-t) < w t) (hn : y ≠ t)
    (ha : IsAlgebraic K a) (ha' : a ≠ 0) (hu : w (u-a*t^p) < w t^p)
    (hd : P.natDegree < 2*(minpoly K a).natDegree) :
    w (val₂ P y u)*w t = w t^(p*P.natDegree)*w (y-t) := by
  have he := hb.zero_top hw ht ha hu (by rw [h.vanish,map_zero]; exact pow_pos (zero_lt_one.trans ht) _)
  have hf := roof_monic p h.monic
  have hs := simple_lead ha hf.1.ne_zero he (hf.2.trans_lt hd)
  have e := sec_approx hb hw ht hy hn (trivial_alg hw ha) hu
  rw [he,mul_zero,zero_sub] at e
  have hc : IsAlgebraic K (p:E) := by simpa using (isAlgebraic_algebraMap (R := K) (A := E) (p:K))
  have eq := sec_value hw ht hn ((hc.mul ha |>.mul (Unused.algebraic_eval ha _)).neg)
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') ha') hs)) e
  rwa [h.vanish,sub_zero] at eq

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.ForwardSlope ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch
variable {a b c d y' : E} {n : ℕ}

def Steep (w : Valuation E Γ) (t y : E) (n : ℕ) (P : E[X]) : Prop :=
  w (P.eval t-t^n) < w t^n ∧
    w (sec t y (P.eval t) (P.eval y) - (n:E)*t^n) < w t^n

theorem Steep.mul {P Q : E[X]} (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (hy : w (y'-t) < w t)
    (hP : Steep w t y' n P) (hQ : Steep w t y' k Q)
    (hPy : w (P.eval y'-y'^n) < w y'^n) : Steep w t y' (n+k) (P*Q) := by
  unfold Steep
  rw [eval_mul,eval_mul,sec_mul]
  refine ⟨close_mul ht hP.1 hQ.1,?_⟩
  have hp := zero_lt_one.trans ht
  have hv (i : ℕ) : w ((i:E)*t^i) ≤ w t^i := by
    rw [map_mul,map_pow]
    exact mul_le_of_le_one_left zero_le (by simpa using hw (i : lower π (j-1)))
  rw [near_value hy] at hPy
  have ha := approx_mul (pow_pos hp _) (pow_pos hp _) (hv _) (map_pow w t k).le hP.2 hQ.1
  have hb := approx_mul (pow_pos hp _) (pow_pos hp _) (map_pow w t n).le (hv _)
    (near_chain hPy (near_pow hy n)) hQ.2
  rw [show ((n+k:ℕ):E)*t^(n+k) = (n:E)*t^n*t^k+t^n*((k:E)*t^k) by
       rw [Nat.cast_add,pow_add]; ring,add_sub_add_comm,pow_add]
  exact (w.map_add _ _).trans_lt (max_lt ha hb)

theorem steep_poly (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (hy : w (y'-t) < w t) (hn : y' ≠ t)
    {F : (lower π (j-1))[X]} (hm : F.Monic) (hd : F.natDegree = n) :
    w (sec t y' ((F.map (algebraMap (lower π (j-1)) E)).eval t)
      ((F.map (algebraMap (lower π (j-1)) E)).eval y') - (n:E)*t^n) < w t^n := by
  have h := sec_lead hw ht hy hn hd.le
  rw [show F.coeff n = 1 from hd ▸ hm.coeff_natDegree,map_one,mul_one] at h
  rwa [eval_map_algebraMap,eval_map_algebraMap]

theorem steep_child (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (hy : w (y'-t) < w t) (hn : y' ≠ t)
    (hu : w (π (p j)) < w t^j) (hz : z.order ≤ j) :
    Steep w t y' z.order (z.D.map π) := by
  refine ⟨close_child hw ht hu hz,?_⟩
  rcases hz.eq_or_lt with ho|ho
  · rw [remove_top ho,Polynomial.map_add,Polynomial.map_C,eval_add,eval_add,eval_C,eval_C,
      ← coord_back π (low_A j z),sec,add_sub_add_right_eq_sub]
    exact steep_poly hw ht hy hn ((monic_A j z).map _)
      (((monic_A j z).natDegree_map _).trans (deg_A j z))
  have hl : LowPoly j z.D := cut_tree (by omega : z.order ≤ j-1)
  rw [← coord_back π hl]
  exact steep_poly hw ht hy hn (z.D_monic.map _) ((z.D_monic.natDegree_map _).trans z.D_degree)

theorem steep_forest (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (hy : w (y'-t) < w t) (hn : y' ≠ t)
    (hu : w (π (p j)) < w t^j) (hl : ∀ z ∈ l, z.order ≤ j) :
    Steep w t y' (total l) ((l.map D).prod.map π) := by
  induction l using Multiset.induction_on with
  | empty => simp [Steep,sec]
  | cons z l ih =>
    rw [total_cons,Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul]
    have hz := hl _ (Multiset.mem_cons_self ..)
    exact Steep.mul hw ht hy (steep_child hw ht hy hn hu hz)
      (ih (fun _ h => hl _ (Multiset.mem_cons_of_mem h)))
      (close_child hw (ht.trans_eq (near_value hy).symm) (by rwa [near_value hy]) hz)

theorem forward_distance (hw : Place.Base (lower π (j-1)) w)
    (ht : 1 < w t) (hy : w (y'-t) < w t) (hn : y' ≠ t)
    (hu : w (π (p j)) < w t^j) (hs : Short j x) (ho : x.order = r)
    (he : (x.D.map π).IsRoot y') :
    w ((x.D.map π).eval t)*w t = w t^r*w (y'-t) := by
  have hp := x.order_pos.trans_eq ho
  have hx : Steep w t y' 1 X := by
    simp [Steep,sec,mul_div_cancel_left₀ _ (sub_ne_zero.mpr hn),zero_lt_one.trans ht]
  have h := Steep.mul hw ht hy hx (steep_forest hw ht hy hn hu hs)
    (by simp [zero_lt_one.trans (ht.trans_eq (near_value hy).symm)])
  have hr := order_node x.children
  rw [node_children,ho,add_comm] at hr
  have h₁ := h.2
  rw [← hr,← Polynomial.map_X π,← Polynomial.map_mul,← L_eq] at h₁
  have hv : IsAlgebraic (lower π (j-1)) (r:E) := by
    simpa using (isAlgebraic_algebraMap (A := E) (r:lower π (j-1)))
  have e := sec_value hw ht hn hv (Nat.cast_ne_zero.mpr hp.ne') h₁
  rw [IsRoot.def,D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C] at he
  rw [eq_neg_of_add_eq_zero_left he,← neg_add',w.map_neg,add_comm] at e
  rw [D_eq,Polynomial.map_add,Polynomial.map_C,eval_add,eval_C]
  exact e

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.SixDirections ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

theorem filter_size (j : ℕ) (s : Multiset RTree) :
    (s.filter (fun x => x.order = j)).card = count j s := by
  induction s using Multiset.induction_on with
  | empty => simp [count]
  | cons x s ih =>
    by_cases h : x.order = j <;>
      simp [h,count,add_comm] at ih ⊢ <;> exact ih

theorem two_children (hs : Short j x) (hk : count j x.children = 2) :
    ∃ v y z : RTree, Short (j-1) v ∧ y.order = j ∧ z.order = j ∧
      x.order = v.order+2*j ∧ x.L = v.L * (y.D*z.D) := by
  let l := x.children.filter (fun z => z.order ≠ j)
  let s := x.children.filter (fun z => z.order = j)
  have h : s+l = x.children := Multiset.filter_add_not _ _
  obtain ⟨y,z,e⟩ := Multiset.card_eq_two.mp ((filter_size j x.children).trans hk)
  change s = _ at e
  have hy : y.order = j := (Multiset.mem_filter.mp (show y ∈ s by simp [e])).2
  have hz : z.order = j := (Multiset.mem_filter.mp (show z ∈ s by simp [e])).2
  rw [e] at h
  refine ⟨node l,y,z,?_,hy,hz,?_,?_⟩
  · intro a ha
    rw [children_node] at ha
    obtain ⟨hm,hn⟩ := Multiset.mem_filter.mp ha
    exact Nat.le_sub_one_of_lt ((hs _ hm).lt_of_ne hn)
  · have ho := order_node x.children
    rw [node_children,← h] at ho
    rw [Multiset.insert_eq_cons,Multiset.cons_add,Multiset.singleton_add] at ho
    rw [total_cons,total_cons,hy,hz] at ho
    rw [order_node]; omega
  rw [L_eq,L_eq,children_node,← h,Multiset.map_add,Multiset.prod_add]
  simp
  ring

omit [CharZero E] in
theorem affine_width {K : Type} [Field K] [Algebra K E] (a b : K[X]) (u : E) :
    Width K u 1 (a.map (algebraMap K E)+b.map (algebraMap K E)*C u) := by
  intro i
  refine ⟨C (a.coeff i) + C (b.coeff i)*X,(natDegree_add_le _ _).trans ?_,?_⟩
  · exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  rw [map_add,map_mul,aeval_X,aeval_C,aeval_C,coeff_add,coeff_mul_C,coeff_map,coeff_map]

theorem core_pair (π : R →+* E) (hs : Short j x) (hk : count j x.children = 2) :
    ∃ A B : E[X], x.L.map π = A + B*C (π (p j)^2) ∧
      Width (lower π (j-1)) (π (p j)) 1 A ∧ B.Monic ∧ B.natDegree = x.order-2*j := by
  obtain ⟨v,y,z,hv,hy,hz,ho,he⟩ := two_children hs hk
  have hv' : Width (lower π (j-1)) (π (p j)) 0 (v.L.map π) := by
    rw [← core_coord π hv]
    exact width_map _ _
  have ha := hv'.mul (affine_width (partA π j y*partA π j z)
    (partA π j y+partA π j z) (π (p j)))
  rw [zero_add] at ha
  refine ⟨_,v.L.map π,?_,ha,v.L_monic.map π,by rw [v.L_monic.natDegree_map,v.L_degree]; omega⟩
  rw [he,Polynomial.map_mul,Polynomial.map_mul,remove_top hy,remove_top hz,Polynomial.map_add,
    Polynomial.map_add,Polynomial.map_C,← coord_back π (low_A j y),← coord_back π (low_A j z),
    Polynomial.map_mul,Polynomial.map_add,map_pow]
  unfold partA
  ring


theorem drop_six (hs : Short j x) (hk : count j x.children = 2)
    (hs' : Short j y) (hk' : count j y.children = 2) (ho : x.order = y.order)
    (hw : Place.Base (lower π (j-1)) w) (hu : 1 < w (π (p j))) (hi : x.order-2*j ≤ i) :
    w ((x.L.map π-y.L.map π).coeff i) ≤ w (π (p j)) := by
  obtain ⟨A,B,he,ha,hb,hd⟩ := core_pair π hs hk
  obtain ⟨A',B',he',ha',hb',hd'⟩ := core_pair π hs' hk'
  have e : B.coeff i = B'.coeff i := by
    rw [ho] at hd hi
    rcases hi.eq_or_lt with h|h
    · rw [← h,← hd,hb.coeff_natDegree,hd,← hd',hb'.coeff_natDegree]
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt h),coeff_eq_zero_of_natDegree_lt (hd'.trans_lt h)]
  have hv := width_value (ha.sub ha') hw hu i
  rw [pow_one,coeff_sub] at hv
  rwa [he,he',coeff_sub,coeff_add,coeff_add,coeff_mul_C,coeff_mul_C,e,add_sub_add_right_eq_sub]

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.DeltaEstimate ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch
variable {M D b B : ℕ}

theorem row_gap (hd : Direction M D k b j) (hp : 0 < b) (hr : r = M*b) :
    b < j ∧ D ≤ reverseCap k ∧ reverseCap k ≤ D+1 ∧
    Bstar M k b j + b*D < r ∧
    (D < reverseCap k → Bstar M k b j + b*(D+3) < r ∧ limit r k = b) := by
  have h₁ : D ≤ reverseCap k := by
    rcases hd with ⟨rfl,rfl,rfl,_⟩|⟨rfl,rfl,rfl|rfl,_⟩|⟨rfl,rfl,rfl|rfl,_⟩ <;> decide
  have he := resultant_exponent_neg hd hp hr h₁ h₁ le_rfl
  rcases hd with ⟨rfl,rfl,rfl,_,_⟩|⟨rfl,rfl,rfl|rfl,_,_⟩|⟨rfl,rfl,rfl|rfl,_,_⟩ <;>
    norm_num [reverseCap,limit] at he ⊢ <;> try omega
  simp [Bstar]; omega

variable [IsAlgClosed E]
theorem Frame.diff_bound (f : Frame π r j k l m) (hx : x ∈ l+m) (hy : y ∈ l+m)
    (hw : Place.Base (lower π (j-1)) w) (htt : 1 < w t)
    (hu : 1 < w (π (p j))) (he : w (π (p j)) = w t^b)
    (hd : Direction M D k b j) (hr : r = M*b) (hp : 0 < b) :
    w ((x.D.map π-y.D.map π).eval t) ≤ w t^Bstar M k b j := by
  obtain ⟨ho,hk⟩ := (scale f.d f.sep f.hn).1 _ hx
  obtain ⟨ho',hk'⟩ := (scale f.d f.sep f.hn).1 _ hy
  have hs := short_of_max f.d.toSizes hx ho le_rfl
  have hs' := short_of_max f.d.toSizes hy ho' le_rfl
  let P := x.D.map π-y.D.map π
  have hdeg : P.natDegree ≤ j := diff_degree π (common f.d y hy ho' x hx ho)
  have hl : Eliminate.L j (π ∘ p) P = 0 := by
    rw [Eliminate.L_cut hdeg,← Eliminate.L_cut (hdeg.trans f.d.lt.le)]
    unfold P
    rw [Eliminate.L_sub,Eliminate.L_tree π ho.le,Eliminate.L_tree π ho'.le,sub_self]
  have e0 := sub_eq_zero.mp hl
  change w (P.eval t) ≤ _
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),
    pow_zero,mul_one,← e0]
  apply (w.map_add _ _).trans
  have hwidth := (width_core π hs hk).sub (width_core π hs' hk')
  have h₁ (i : ℕ) (hi : i ∈ Finset.Ico 1 (j+1)) :
      P.coeff i = (x.L.map π-y.L.map π).coeff i := by
    have hh := (Finset.mem_Ico.mp hi).1
    simp [P,D_eq,coeff_C,show i ≠ 0 by omega]
  have h₂ (i : ℕ) (hi : i ∈ Finset.Ico 1 (j+1)) :
      w (P.coeff i) ≤ w t^(b*k) := by
    rw [h₁ i hi,pow_mul,← he]
    exact width_value hwidth hw hu i
  have hbj := (row_gap hd hp hr).1
  apply max_le
  · apply w.map_sum_le
    intro i hi
    have hh := Finset.mem_Ico.mp hi
    have hv : w (π (p i)) ≤ w t^b := by
      by_cases h : i = j
      · exact h ▸ he.le
      exact (show w (π (p i)) ≤ 1 from hw ⟨_,Eliminate.lower_p π hh.1
        (show i ≤ j-1 by omega)⟩).trans (one_le_pow₀ htt.le)
    rw [map_mul]
    apply (mul_le_mul hv (h₂ i hi) zero_le zero_le).trans
    rw [← pow_add]
    apply pow_le_pow_right₀ htt.le
    rw [Bstar,mul_comm b k]
    split
    · rename_i hh
      have : k = 2 := by unfold Direction at hd; omega
      rw [this]; omega
    omega
  apply w.map_sum_le
  intro i hi
  have hh := Finset.mem_Ico.mp hi
  rw [map_mul,map_pow]
  unfold Bstar
  split
  · rename_i hM
    have hK : k = 2 := by unfold Direction at hd; omega
    rw [hK] at hk hk' h₂
    by_cases hh' : x.order-2*j ≤ i
    · rw [h₁ i hi]
      apply (mul_le_mul_of_nonneg_right ((drop_six hs hk hs' hk' (ho.trans ho'.symm)
        hw hu hh').trans_eq he) zero_le).trans
      rw [← pow_add]
      exact pow_le_pow_right₀ htt.le (by omega)
    apply (mul_le_mul_of_nonneg_right (h₂ i hi) zero_le).trans
    rw [← pow_add]
    subst M
    exact pow_le_pow_right₀ htt.le (by omega)
  apply (mul_le_mul_of_nonneg_right (h₂ i hi) zero_le).trans
  rw [← pow_add,mul_comm b k]
  exact pow_le_pow_right₀ htt.le (by omega)

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.DegreeTest ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

theorem highest (p : ℕ) (hn : P ≠ 0) : ∃ n, Box p n P ∧ roof p n P ≠ 0 := by
  let g := fun i => (P.coeff i).natDegree + p*i
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image _ g (support_nonempty.mpr hn)
  have hb : Box p (g i) P := fun b h => hm b (mem_support_iff.mpr h)
  have hne : roof p (g i) P ≠ 0 := by
    intro e
    have h := roof_coeff p (g i) P i
    rw [e,coeff_zero,show g i - p*i = (P.coeff i).natDegree from Nat.add_sub_cancel ..,
      ← leadingCoeff] at h
    exact leadingCoeff_ne_zero.mpr (mem_support_iff.mp hi) h.symm
  exact ⟨_,hb,hne⟩

theorem exact_box (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K a)
    (hu : w (u-a*t^p) < w t^p) (he : val₂ P t u = 0) (hm : P.Monic)
    (hd : P.natDegree ≤ (minpoly K a).natDegree) :
    P.natDegree = (minpoly K a).natDegree ∧ Box p (p*P.natDegree) P := by
  obtain ⟨n,hb,hne⟩ := highest p hm.ne_zero
  have hz := hb.zero_top hw ht ha hu (by rw [he,map_zero]; exact pow_pos (zero_lt_one.trans ht) n)
  have hd' := natDegree_le_of_dvd (minpoly.dvd K a hz) hne
  have heq := le_antisymm (roof_bound p n P) (hd.trans hd')
  have hl := leadingCoeff_ne_zero.mpr hne
  rw [leadingCoeff,heq,roof_coeff,hm.coeff_natDegree,coeff_one] at hl
  have hw' := hb P.natDegree (by rw [hm.coeff_natDegree]; exact one_ne_zero)
  have hnk : n = p*P.natDegree := by split at hl <;> simp_all only [ne_eq,not_true_eq_false]; omega
  exact ⟨hd.antisymm (hd'.trans (roof_bound ..)),hnk ▸ hb⟩

theorem val_sub (P Q : K[X][X]) (t u : E) :
    val₂ (P-Q) t u = val₂ P t u - val₂ Q t u := by rw [val₂,val₂,val₂,Polynomial.map_sub,eval_sub]

theorem val_C_mul (A : K[X]) (P : K[X][X]) (t u : E) :
    val₂ (C A*P) t u = aeval t A * val₂ P t u := by
  rw [val₂,val₂,Polynomial.map_mul,Polynomial.map_C,eval_mul,eval_C]; rfl

theorem val_X_mul (P : K[X][X]) (t u : E) :
    val₂ (X*P) t u = u*val₂ P t u := by
  rw [val₂,val₂,Polynomial.map_mul,Polynomial.map_X,eval_mul,eval_X]

theorem cancel_top {A B : K[X][X]} (ha : A.natDegree ≤ d+1)
    (hb : B.natDegree ≤ d+1) (he : A.coeff (d+1) = B.coeff (d+1)) :
    (A-B).natDegree ≤ d := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [coeff_sub]
  rcases (show d+1 ≤ i from hi).eq_or_lt with h|h
  · rw [← h,he,sub_self]
  rw [coeff_eq_zero_of_natDegree_lt (ha.trans_lt h),coeff_eq_zero_of_natDegree_lt (hb.trans_lt h),
    sub_self]

theorem cancel_monic (hP : P.Monic) (hQ : Q.Monic)
    (hd : P.natDegree = d) (he : Q.natDegree = d) (hp : 0 < d) :
    (Q-P).natDegree < d := by
  cases d with
  | zero => omega
  | succ d =>
    exact Nat.lt_succ_of_le (cancel_top he.le hd.le (by
      rw [← he,hQ.coeff_natDegree,he,← hd,hP.coeff_natDegree]))

theorem box_coeff (h : Box p (p*(d+1)) P) (i : ℕ) (hi : i ≤ d+1) :
    (P.coeff i).natDegree + p*i ≤ p*(d+1) := by
  by_cases hz : P.coeff i = 0
  · rw [hz,natDegree_zero,zero_add]; exact Nat.mul_le_mul_left _ hi
  exact h i hz

theorem eval_bound (hw : Place.Base K w) (ht : 1 < w t) {F : K[X]} (hd : F.natDegree ≤ d) :
    w (aeval t F) ≤ w t^d := by
  by_cases hz : F = 0
  · rw [hz,map_zero,map_zero]; exact zero_le
  rw [hw.large ht hz]
  exact pow_le_pow_right₀ ht.le hd


theorem Box.sub (h : Box p n P) (h' : Box p n Q) : Box p n (P-Q) := by
  intro i hi
  rw [coeff_sub] at *
  by_cases hP : P.coeff i = 0
  · rw [hP,zero_sub,natDegree_neg]
    exact h' i (fun e => hi (by rw [hP,e,sub_zero]))
  by_cases hQ : Q.coeff i = 0
  · rw [hQ,sub_zero]; exact h i hP
  exact (Nat.add_le_add_right (natDegree_sub_le ..) _).trans
    (by have := h i hP; have := h' i hQ; omega)

theorem pad (hP : P.Monic) (hd : P.natDegree ≤ n) (hb : Box p (p*P.natDegree) P) :
    ∃ Q : K[X][X], Q.Monic ∧ Q.natDegree = n ∧ Box p (p*n) Q ∧
      ∀ t u : E, val₂ Q t u = u^(n-P.natDegree) * val₂ P t u := by
  let i := n-P.natDegree
  refine ⟨X^i*P,(monic_X_pow _).mul hP,?_,?_,?_⟩
  · rw [natDegree_mul (monic_X_pow i).ne_zero hP.ne_zero,natDegree_X_pow]
    exact Nat.sub_add_cancel hd
  · intro b he
    rw [coeff_X_pow_mul'] at he ⊢
    split at he
    · next hl =>
      rw [ite_eq_left hl]
      have h := Nat.add_le_add_right (hb _ he) (p*i)
      rw [add_assoc,← Nat.left_distrib,← Nat.left_distrib,Nat.sub_add_cancel hl,
        show P.natDegree+i = n by unfold i; omega] at h
      exact h
    exact (he rfl).elim
  intro t u
  rw [val₂,val₂,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,eval_mul,eval_pow,eval_X]

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.Eliminant ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

/-- A fraction-free elimination in u. With a single excess degree, two
successive leading coefficients suffice to drop below the direction degree. -/
theorem eliminate_one (hP : P.Monic) (hd : P.natDegree = d+1)
    (hR : Q.natDegree ≤ d) (hd' : 1 < d) (hb : Box p (p*(d+1)) P) (hr : Box p (p*(d+1)) Q)
    (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K a)
    (hu : w (u-a*t^p) < w t^p) (hv : w u = w t^p) (he : val₂ P t u = 0)
    (he' : w (val₂ Q t u) * w t^(p*2) < 1) (heq : (minpoly K a).natDegree = d) :
    val₂ Q t u = 0 := by
  have hl := lt_of_le_of_lt (le_mul_of_one_le_right zero_le (one_le_pow₀ ht.le)) he'
  by_cases hz : Q = 0
  · simp [hz,val₂]
  have hq : Q.natDegree = d := hR.eq_or_lt.resolve_right
    (fun h => hz (detect hw ht ha hu hl (h.trans_eq heq.symm)))
  let A := Q.coeff d
  have hA : A ≠ 0 := by unfold A; rw [← hq,← leadingCoeff]; exact leadingCoeff_ne_zero.mpr hz
  let S := C A * P - X * Q
  let B := S.coeff d
  have hs : S.natDegree ≤ d := by
    apply cancel_top ((natDegree_C_mul_le _ _).trans hd.le)
      (by rw [natDegree_X_mul hz,hq])
    rw [coeff_C_mul,coeff_X_mul,show P.coeff (d+1) = 1 by rw [← hd,hP.coeff_natDegree],mul_one]
  have h₁ : A.natDegree ≤ p := by
    have h := box_coeff hr d (by omega)
    rw [Nat.mul_add,mul_one] at h
    unfold A
    omega
  have h₂ : B.natDegree ≤ p*2 := by
    unfold B S
    rw [coeff_sub,coeff_C_mul]
    apply (natDegree_sub_le _ _).trans
    have h := box_coeff hb d (by omega)
    rw [Nat.mul_add,mul_one] at h
    apply max_le (natDegree_mul_le.trans (by omega))
    have e := box_coeff hr (d-1) (by omega)
    rw [Nat.mul_add,mul_one,Nat.mul_sub,mul_one] at e
    rw [show d = (d-1)+1 by omega,coeff_X_mul]
    omega
  let R := C A*S - C B*Q
  have hdR : R.natDegree < (minpoly K a).natDegree := by
    have h : R.natDegree ≤ d-1 := by
      apply cancel_top ((natDegree_C_mul_le _ _).trans (hs.trans (by omega)))
        ((natDegree_C_mul_le _ _).trans (hR.trans (by omega)))
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d),coeff_C_mul,coeff_C_mul]
      exact mul_comm _ _
    omega
  have hval : val₂ R t u = -(aeval t A*u+aeval t B)*val₂ Q t u := by
    unfold R S
    rw [val_sub,val_C_mul,val_C_mul,val_sub,val_C_mul,val_X_mul,he]
    ring
  have hr' : w (val₂ R t u) < 1 := by
    rw [hval,map_mul,w.map_neg,mul_comm]
    apply lt_of_le_of_lt _ he'
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply (w.map_add _ _).trans
    rw [map_mul,hv]
    refine max_le ?_ (eval_bound hw ht h₂)
    rw [mul_two,pow_add]
    exact mul_le_mul_of_nonneg_right (eval_bound hw ht h₁) zero_le
  have e := detect hw ht ha hu hr' hdR
  rw [e,show val₂ (0:K[X][X]) t u = 0 by simp [val₂]] at hval
  apply (mul_eq_zero.mp hval.symm).resolve_left
  rw [neg_eq_zero]
  intro bad
  let L := C A*X+C B
  have hL : val₂ L t u = 0 := by
    unfold L val₂
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X,
      Polynomial.map_C,eval_add,eval_mul,eval_C,eval_C,eval_X]
    exact bad
  have hL' : L.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hh := detect hw ht ha hu (by rw [hL,map_zero]; exact zero_lt_one)
    ((hL'.trans_lt hd').trans_eq heq.symm)
  have hi : L.coeff 1 = A := by simp [L,coeff_C]
  exact hA (by rw [← hi,hh,coeff_zero])


def slack (p d n : ℕ) := if d = n then 0 else p*2

theorem eliminate_near (hP : P.Monic) (hQ : Q.Monic) (hd : P.natDegree ≤ n)
    (hd' : Q.natDegree ≤ n) (hn : d ≤ n) (hn' : n ≤ d+1) (hdd : 1 < d)
    (hb : Box p (p*P.natDegree) P) (hr : Box p (p*Q.natDegree) Q)
    (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K a)
    (hu : w (u-a*t^p) < w t^p) (hv : w u = w t^p) (he : val₂ P t u = 0)
    (he' : w (val₂ Q t u) * w t^(p*(n-Q.natDegree)+slack p d n) < 1)
    (heq : (minpoly K a).natDegree = d) : val₂ Q t u = 0 := by
  obtain ⟨F,hF,hf,bf,ef⟩ := pad (E := E) hP hd hb
  obtain ⟨G,hG,hg,bg,eg⟩ := pad (E := E) hQ hd' hr
  have h₀ : val₂ F t u = 0 := by rw [ef,he,mul_zero]
  have hh : val₂ (G-F) t u = u^(n-Q.natDegree)*val₂ Q t u := by rw [val_sub,h₀,sub_zero,eg]
  have hs : w (val₂ (G-F) t u)*w t^slack p d n < 1 := by
    rw [hh,map_mul,map_pow,hv,mul_comm _ (w (val₂ Q t u)),mul_assoc,← pow_mul,← pow_add]
    exact he'
  have hR := cancel_monic hF hG hf hg (by omega)
  suffices h : val₂ (G-F) t u = 0 by
    rw [hh] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (w.pos_iff.mp (hv.symm ▸
      pow_pos (zero_lt_one.trans ht) p)))
  rcases hn.eq_or_lt with e|e
  · rw [slack,ite_eq_left e,pow_zero,mul_one] at hs
    rw [detect hw ht ha hu hs (by omega)]
    simp [val₂]
  have h : n = d+1 := by omega
  rw [h] at hs hf hR bf bg
  rw [slack,ite_eq_right (by omega : d ≠ d+1)] at hs
  exact eliminate_one hF hf (by omega) hdd bf (bg.sub bf) hw ht ha hu hv h₀ hs heq

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.ForceEquality ===
section
namespace StanleyM3.HFT.Low
open Polynomial IntermediateField Place Branch
variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
variable {a b u t z y : E} {p q d j r : ℕ}
variable {P Q : K[X][X]} {i n : ℕ}

theorem gain {V S L T : Γ} {B r m n : ℕ} (ht : 1 < T)
    (h₁ : V*T = T^m*S) (h₂ : L*T = T^r*S) (hb : L ≤ T^B) (hg : B+m+n < r) :
    V*T^n < 1 := by
  have hp := zero_lt_one.trans ht
  have e : V*T^r = L*T^m := by
    apply mul_right_cancel₀ hp.ne'
    rw [mul_right_comm,h₁,mul_right_comm L,h₂]
    ac_rfl
  apply (mul_lt_mul_iff_left₀ (pow_pos hp r)).mp
  rw [one_mul,mul_right_comm,e]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb zero_le) zero_le).trans_lt
    (by rw [← pow_add,← pow_add]; exact pow_lt_pow_right₀ ht hg)

theorem near_parameter (hw : Place.Base K w) (_ht : 1 < w t) (hy : w (y-t) < w t)
    (ha : IsAlgebraic K a) (ha' : a ≠ 0) (hu : w (u-a*t^p) < w t^p) :
    w u = w t^p ∧ w (u-a*y^p) < w y^p := by
  have hv : w (a*t^p) = w t^p := by rw [map_mul,unit_alg hw ha ha',one_mul,map_pow]
  refine ⟨(near_value (hu.trans_eq hv.symm)).trans hv,?_⟩
  rw [near_value hy]
  apply near_chain hu
  rw [w.map_sub_swap]
  exact near_scale (unit_alg hw ha ha') (near_pow hy p)

theorem force_equal [CharZero K] [CharZero E] (hP : Reverse K t u P) (hQ : Reverse K y u Q)
    (hd : P.natDegree ≤ n) (hd' : Q.natDegree ≤ n) (hn : d ≤ n) (hn' : n ≤ d+1) (hdd : 1 < d)
    (hb : Box p (p*P.natDegree) P) (hr : Box p (p*Q.natDegree) Q)
    (hw : Place.Base K w) (ht : 1 < w t) (ha : IsAlgebraic K a) (ha' : a ≠ 0)
    (hu : w (u-a*t^p) < w t^p) (heq : (minpoly K a).natDegree = d)
    (hp : 0 < p) (hy : w (y-t) < w t)
    {L : Γ} {B : ℕ} (hL : L*w t = w t^r*w (y-t))
    (hB : L ≤ w t^B) (hg : B+p*n+slack p d n < r) : y = t := by
  by_contra hne
  have hy' := near_value hy
  obtain ⟨hv,hu'⟩ := near_parameter hw ht hy ha ha' hu
  have hs' : w (t-y) < w y := by rwa [w.map_sub_swap,hy']
  have hh := reverse_distance hQ hr hp hw (ht.trans_eq hy'.symm) hs' (Ne.symm hne) ha ha' hu' (by omega)
  rw [hy',w.map_sub_swap t y] at hh
  have he' : w (val₂ Q t u) * w t^(p*(n-Q.natDegree)+slack p d n) < 1 := by
    apply gain ht hh hL hB
    rw [← add_assoc,add_assoc B,← Nat.left_distrib,Nat.add_sub_of_le hd']
    exact hg
  have he := eliminate_near hP.monic hQ.monic hd hd' hn hn' hdd hb hr hw ht ha hu hv
    hP.vanish he' heq
  rw [he,map_zero,zero_mul] at hh
  exact (mul_pos (pow_pos (zero_lt_one.trans ht) _) (w.pos_iff.mpr (sub_ne_zero.mpr hne))).ne hh


theorem class_bound (hP : P ≠ 0) (hw : Place.Base K w) (ht : 1 < w t) (hy : 1 < w y)
    (ha : IsAlgebraic K a) (hb : IsAlgebraic K b)
    (hu : w (u-a*t^p) < w t^p) (hu' : w (u-b*y^p) < w y^p)
    (hd : (minpoly K a).natDegree = d) (hd' : (minpoly K b).natDegree = d)
    (hne : minpoly K a ≠ minpoly K b)
    (he : val₂ P t u = 0) (he' : val₂ P y u = 0) : 2*d ≤ P.natDegree := by
  obtain ⟨n,h,hne'⟩ := highest p hP
  have h₁ := minpoly.dvd K a (h.zero_top hw ht ha hu (by
    rw [he,map_zero]; exact pow_pos (zero_lt_one.trans ht) n))
  have h₂ := minpoly.dvd K b (h.zero_top hw hy hb hu' (by
    rw [he',map_zero]; exact pow_pos (zero_lt_one.trans hy) n))
  have hp : minpoly K a * minpoly K b ∣ roof p n P := by
    obtain ⟨F,hF⟩ := h₁
    rw [hF] at h₂ ⊢
    have h₃ := (minpoly.irreducible hb.isIntegral).prime.dvd_or_dvd h₂
    refine mul_dvd_mul_left _ (h₃.resolve_left fun h₀ => hne ?_)
    exact eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hb.isIntegral)
      (minpoly.monic ha.isIntegral) h₀ (hd.trans hd'.symm).le
  have heq := (natDegree_le_of_dvd hp hne').trans (roof_bound ..)
  rw [natDegree_mul (minpoly.ne_zero ha.isIntegral) (minpoly.ne_zero hb.isIntegral),hd,hd',
    ← two_mul] at heq
  exact heq

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.MatchedRoots ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch
variable {M D b B : ℕ}
variable [IsAlgClosed E] {P : (lower π (j-1))[X][X]}
variable {a : E}

theorem Frame.sized (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hd : Direction M D k b j) (hp : 0 < b) (hr : r = M*b)
    (hw : Place.Base (lower π (j-1)) w) (htt : 1 < w t)
    (ha : IsAlgebraic (lower π (j-1)) a) (_ha' : a ≠ 0)
    (hu : w (π (p j)-a*t^b) < w t^b) (heq : (minpoly (lower π (j-1)) a).natDegree = D) :
    ∃ P, Reverse (lower π (j-1)) t (π (p j)) P ∧ P.natDegree ≤ reverseCap k ∧
      Box b (b*P.natDegree) P := by
  obtain ⟨P,hP⟩ := f.poly hx ht
  obtain ⟨h₁,h₂⟩ := f.sharp hx ht hP
  have hd' : P.natDegree ≤ reverseCap k := by unfold reverseCap; split <;> solve | exact h₁ | exact h₂ (by assumption)
  refine ⟨P,hP,hd',?_⟩
  obtain ⟨_,hD,_,_,hl⟩ := row_gap hd hp hr
  rcases hD.eq_or_lt with e|e
  · exact (exact_box hw htt ha hu hP.vanish hP.monic (by omega)).2
  have h := hP.box (f.cap hx ht)
  rwa [(hl e).2] at h

theorem Frame.transfer (f : Frame π r j k l m) (hx : x ∈ l+m) (ht : (x.D.map π).IsRoot t)
    (hy : y ∈ l+m)
    (hd : Direction M D k b j) (hp : 0 < b) (hr : r = M*b)
    (hw : Place.Base (lower π (j-1)) w) (htt : 1 < w t)
    (ha : IsAlgebraic (lower π (j-1)) a) (ha' : a ≠ 0)
    (hu : w (π (p j)-a*t^b) < w t^b) (heq : (minpoly (lower π (j-1)) a).natDegree = D) : (y.D.map π).IsRoot t := by
  obtain ⟨hbj,hD,hl,hB,hB'⟩ := row_gap hd hp hr
  have hgg : Bstar M k b j + b*reverseCap k + slack b D (reverseCap k) < r := by
    rcases hD.eq_or_lt with e|e
    · rwa [slack,ite_eq_left e,add_zero,← e]
    have hh := (hB' e).1
    rw [Nat.mul_add] at hh
    rw [slack,ite_eq_right e.ne,show reverseCap k = D+1 by omega,Nat.mul_add]
    omega
  have hdD : 1 < D := by unfold Direction at hd; omega
  have hv : w (π (p j)) = w t^b := (near_parameter hw htt (y := t)
    (by rw [sub_self,map_zero]; exact zero_lt_one.trans htt) ha ha' hu).1
  have hv' := (one_lt_pow₀ htt hp.ne').trans_eq hv.symm
  have hyy := f.diff_bound hx hy hw htt hv' hv hd hr hp
  rw [eval_sub,IsRoot.def.mp ht,zero_sub,w.map_neg] at hyy
  have ho := only_max f.d f.sep f.hn hy
  obtain ⟨z,hz,hh⟩ := near_root (y.D_monic.map π) (hyy.trans_lt (show w t^Bstar M k b j <
      w t^(y.D.map π).natDegree by
    rw [y.D_monic.natDegree_map,y.D_degree,ho]
    exact pow_lt_pow_right₀ htt (by omega)))
  rw [w.map_sub_swap] at hh
  by_cases hn : z = t
  · exact hn ▸ hz
  have hL := forward_distance hw htt hh hn (hv.trans_lt (pow_lt_pow_right₀ htt hbj))
    (short_of_max f.d.toSizes hy ho le_rfl) ho hz
  obtain ⟨P,hP,hp',hb⟩ := f.sized hx ht hd hp hr hw htt ha ha' hu heq
  have hu' := (near_parameter hw htt hh ha ha' hu).2
  obtain ⟨Q,hQ,hq',hq⟩ := f.sized hy hz hd hp hr hw (htt.trans_eq (near_value hh).symm)
    ha ha' hu' heq
  exact (hn (force_equal hP hQ hp' hq' hD hl hdD hb hq hw htt ha ha' hu heq hp hh
    hL hyy hgg)).elim


theorem Frame.realise (f : Frame π r j k l m) (hx : x ∈ l+m) (hy : y ∈ l+m)
    (hd : Direction M D k b j) (hp : 0 < b) (hr : r = M*b)
    (hw : Place.Base (lower π (j-1)) w) {Y : E} (hY : 1 < w Y) (eu : π (p j) = Y^b)
    {c a : constants π j} (hc : c ≠ 0)
    (hl : w (π x.U - (c:E)*Y^r) < w Y^r)
    (ha : 1+c*a^M = 0) (heq : (minpoly (lower π (j-1)) a).natDegree = D) :
    ∃ t : E, 1 < w t ∧ w (π (p j)-(a:E)*t^b) < w t^b ∧
      (x.D.map π).IsRoot t ∧ (y.D.map π).IsRoot t := by
  have ho := only_max f.d f.sep f.hn hx
  let _ : IsAlgClosed (constants π j) := IsAlgClosure.isAlgClosed (lower π (j-1))
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq a⁻¹ hp
  have he : z^r = -c := by
    rw [hr,mul_comm,pow_mul,hz,inv_pow]
    have h : -c * a^M = 1 := by rw [neg_mul,eq_neg_of_add_eq_zero_right ha,neg_neg]
    exact (eq_inv_of_mul_eq_one_left h).symm
  let ι := (constants π j).val
  have hz' : ι z ≠ 0 := by
    apply (map_ne_zero_iff ι ι.injective).mpr
    intro h
    rw [h,zero_pow (by have := f.hj; omega : r ≠ 0)] at he
    exact (neg_ne_zero.mpr hc) he.symm
  have ha' : ι a ≠ 0 := by
    apply (map_ne_zero_iff ι ι.injective).mpr
    intro h
    rw [h,zero_pow (by unfold Direction at hd; omega : M ≠ 0),mul_zero,add_zero] at ha
    exact one_ne_zero ha
  have hza : IsAlgebraic (lower π (j-1)) (ι z) := mem_algebraicClosure_iff.mp z.property
  have haa : IsAlgebraic (lower π (j-1)) (ι a) := mem_algebraicClosure_iff.mp a.property
  obtain ⟨t,ht,hh⟩ := root_from_lead (short_of_max f.d.toSizes hx ho le_rfl) ho
    (by decide : 0 < 1) (by rw [one_mul]; exact (row_gap hd hp hr).1) hw hY eu hza hz'
    (show (ι z)^r = -(c:E) by rw [← map_pow,he,map_neg]; rfl) (by rwa [one_mul])
  rw [pow_one,pow_one] at hh
  have hv : w (ι z * Y) = w Y := by rw [map_mul,unit_alg hw hza hz',one_mul]
  have htt := (near_value (hh.trans_eq hv.symm)).trans hv
  have ht' := hY.trans_eq htt.symm
  have hs := near_scale (unit_alg hw haa ha') (near_pow (hh.trans_eq hv.symm) b)
  rw [hv,mul_pow,← map_pow,hz,map_inv₀,← mul_assoc,mul_inv_cancel₀ ha',one_mul,
    ← eu,w.map_sub_swap,← htt] at hs
  rw [← minpoly.algHom_eq ι ι.injective] at heq
  exact ⟨t,ht',hs,ht,f.transfer hx ht hy hd hp hr hw ht' haa ha' hs heq⟩

end StanleyM3.HFT.Low
end

-- === StanleyM3.HFT.TwoClasses ===
section
namespace StanleyM3.HFT.Low
open RTree Polynomial Unused High WeightFace
variable {r j k i : ℕ} {x y z v : RTree} {s l m : Multiset RTree}
variable {E : Type} [Field E] [CharZero E] {π : R →+* E} {t : E}
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {w : Valuation E Γ}
open IntermediateField Place Branch

variable [IsAlgClosed E]

theorem Frame.impossible (f : Frame π r j k l m) (hx : x ∈ l+m) : False := by
  obtain ⟨W,hw,hu⟩ := infinity f.utr
  obtain ⟨t,ht⟩ := root_exists π x
  obtain ⟨y,hy,hne,ht'⟩ := root_partner f.d hx ht
  obtain ⟨F,eF,hF⟩ := width_lift (cross_width f.d f.sep f.hn hx hy ht ht')
  have hn : Bivariate.swap F ≠ 0 := by
    intro hz
    have h : F = 0 := by
      ext i b
      rw [← swap_coeff F,hz]; simp
    rw [h,Polynomial.map_zero] at eF
    exact f.different hx hy hne eF.symm
  have rel (z : E) (h : (x.D.map π).IsRoot z) (h' : (y.D.map π).IsRoot z) :
      val₂ (Bivariate.swap F) z (π (p j)) = 0 := by
    rw [val₂,swap_eval,eF,eval_sub,IsRoot.def.mp h,IsRoot.def.mp h',sub_self]
  obtain ⟨M,D,b,Y,c,hp,hr,hd,he,hY,_,hc,hl,_,a,a',ha,ha',h₁,h₂,hnm⟩ :=
    choose_branch f.d f.sep f.hj f.hn hx ht hw hu
  obtain ⟨z,hz,ez,rx,ry⟩ := f.realise hx hy hd hp hr hw hY he hc hl ha h₁
  obtain ⟨z',hz',ez',rx',ry'⟩ := f.realise hx hy hd hp hr hw hY he hc hl ha' h₂
  let ι := (constants π j).val
  rw [← minpoly.algHom_eq ι ι.injective a] at h₁ hnm
  rw [← minpoly.algHom_eq ι ι.injective a'] at h₂ hnm
  have hb := class_bound hn hw hz hz' (mem_algebraicClosure_iff.mp a.property)
    (mem_algebraicClosure_iff.mp a'.property) ez ez' h₁ h₂ hnm (rel z rx ry) (rel z' rx' ry')
  have hkk : k < 2*D := by
    rcases hd with ⟨_,rfl,rfl,_⟩|⟨_,rfl,rfl|rfl,_⟩|⟨_,rfl,rfl|rfl,_⟩ <;> decide
  exact hkk.not_ge (hb.trans hF)

end StanleyM3.HFT.Low
namespace StanleyM3.HFT
open Low High Unused

/-- Two different full-degree direction classes cannot both divide the
same highest form of a matching difference. -/
theorem resultant {f : R} {r j : ℕ} {l m : Multiset RTree}
    (hf : Factor f r) (b : Bags f r l m) (hs : Sizes r j l m)
    (h : 2*j < r) (ha : Attained r j l m) : False := by
  let _ := hf.base_domain
  let _ := Unused.char_zero hf
  let φ := algebraMap (Kf f r) (AlgebraicClosure (Kf f r))
  obtain ⟨k,hk⟩ := separateHFT hf b hs h ha
  have fr : Frame (φ.comp (toK f r)) r j k l m :=
    ⟨from_bags hf b hs φ φ.injective,hk,h,
      fun x ho => (map_ne_zero_iff φ φ.injective).mpr (b.nonzero x ho)⟩
  obtain ⟨x,hx,_⟩ := b.occurs
  exact fr.impossible hx

end StanleyM3.HFT
end

-- === StanleyM3.HFT.AllIndices ===
section
namespace StanleyM3.HFT

open RTree Polynomial High Unused
variable {x y z : RTree} {f : R} {r : ℕ}

theorem dvd_indices (hne : x ≠ y) (he : x.order = y.order) (hd : f ∣ x.P-y.P)
    (i : ℕ) (hi : i ∈ f.vars) : 1 ≤ i ∧ i ≤ x.order := by
  have hn : x.P - y.P ≠ 0 := sub_ne_zero.mpr (fun h => hne (P_injective h))
  have hm : i ∈ (x.P-y.P).vars := by
    obtain ⟨a,ea⟩ := hd
    rw [ea] at hn ⊢
    rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero,MvPolynomial.degreeOf_mul_eq
      (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
    have := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
    omega
  have h : cut x.order (x.P-y.P) = x.P-y.P := by
    rw [map_sub,cut_P x le_rfl,cut_P y he.ge]
  rw [← h,cut,MvPolynomial.aeval_eq_bind₁] at hm
  obtain ⟨k,_,hk⟩ := MvPolynomial.mem_vars_bind₁ _ _ hm
  split at hk
  · rename_i h
    simp [p] at hk
    exact hk.symm ▸ h
  simp at hk

theorem index_of_dvd (hne : x ≠ y) (he : x.order = y.order) (hi : Irreducible f)
    (hh : ∃ d, 0 < d ∧ Pure d f) (hd : f ∣ x.P - y.P) : ∃ r, Factor f r := by
  have hs : f.vars.Nonempty := by
    by_contra! h
    have e := MvPolynomial.vars_eq_empty_iff_eq_C.mp h
    have hn : f.coeff 0 ≠ 0 := fun hz => hi.ne_zero (by rw [e,hz,map_zero])
    exact hi.not_isUnit (e.symm ▸ (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C)
  exact ⟨_,hi,hh,Finset.max'_mem _ hs,fun i h =>
    ⟨(dvd_indices hne he hd i h).1, Finset.le_max' _ _ h⟩⟩

theorem all_indices (hf : Factor f r) (hne : x ≠ y) (he : x.order = y.order)
    (hd : f ∣ x.P-y.P) : ∃ z : RTree, z.order = r ∧ Associated f z.U := by
  by_contra! fail
  obtain ⟨_,j,l,m,b,hs,ha,hj⟩ := remaining hf hne he hd fail
  exact HFT.resultant hf b hs hj ha

theorem cut_coeff_one (f : R) (n : ℕ) :
    (cut 1 f).coeff (Finsupp.single 1 n) = f.coeff (Finsupp.single 1 n) := by
  induction f using MvPolynomial.induction_on generalizing n with
  | C a => simp [cut,MvPolynomial.algebraMap_eq]
  | add a b ha hb => simp [ha,hb]
  | mul_X f i h =>
    rw [map_mul,MvPolynomial.coeff_mul_X']
    by_cases hi : i = 1
    · subst i
      rw [cut_p (by decide) le_rfl,MvPolynomial.coeff_mul_X']
      cases n with
      | zero => simp
      | succ n =>
        rw [show Finsupp.single (1:ℕ) (n+1) = Finsupp.single 1 n + Finsupp.single 1 1 by
              rw [← Finsupp.single_add],add_tsub_cancel_right,h]
    have hz : cut 1 (p i) = 0 := by simp [cut,p,show ¬ (1 ≤ i ∧ i ≤ 1) by omega]
    rw [hz,mul_zero]
    simp [Finsupp.mem_support_iff,Ne.symm hi]

theorem cut_U_one (x : RTree) : cut 1 x.U = p 1 ^ x.order := by
  induction x using RTree.induction with
  | h s ih =>
    rw [completion_sum _ le_rfl,map_sum,Finset.sum_eq_single_of_mem 1
      (Finset.mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_of_le (node s).order_pos⟩)]
    · rw [map_mul,cut_p (by decide) le_rfl,L_eq,children_node,coeff_X_mul,
        coeff_zero_multiset_prod,map_multiset_prod,Multiset.map_map,Multiset.map_map,
        order_node,pow_succ',total]
      congr 1
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x s h =>
        rw [Multiset.map_cons,Multiset.prod_cons,Multiset.map_cons,Multiset.sum_cons,pow_add]
        simp only [Function.comp_apply,D_eq,coeff_add,core_zero,coeff_C_zero,zero_add,
          ih x (Multiset.mem_cons_self ..)]
        simpa only [Function.comp_apply,D_eq,coeff_add,core_zero,coeff_C_zero,zero_add] using congrArg (p 1^x.order * ·) (h (fun z hz => ih _ (Multiset.mem_cons_of_mem hz)))
    intro i hi hn
    have hi' := (Finset.mem_Ico.mp hi).1
    simp [cut,p,show ¬ (1 ≤ i ∧ i ≤ 1) by omega]

theorem pure_coeff_U (x : RTree) : x.U.coeff (Finsupp.single 1 x.order) = 1 := by
  rw [← cut_coeff_one,cut_U_one,MvPolynomial.coeff_X_pow,ite_eq_left rfl]

end StanleyM3.HFT
end

-- === StanleyM3.HFT.IntegralTree ===
section
namespace StanleyM3.HFT.IntegralTree
open RTree Polynomial
variable {x y z : RTree} {f : R} {r i : ℕ}

abbrev Z := MvPolynomial ℕ ℤ
def embed : Z →+* R := MvPolynomial.map (Int.castRingHom ℚ)
theorem injective : Function.Injective embed :=
  MvPolynomial.map_injective _ Int.cast_injective

def assemble (s : Multiset Z[X]) : Z[X] :=
  let L := X*s.prod
  L + C (∑ i ∈ Finset.Ico 1 (L.natDegree+1), MvPolynomial.X i * L.coeff i)

def Dz (x : RTree) : Z[X] := fold assemble x
def Lz (x : RTree) : Z[X] := X*(x.children.map Dz).prod
def Uz (x : RTree) : Z :=
  ∑ i ∈ Finset.Ico 1 ((Lz x).natDegree+1), MvPolynomial.X i * (Lz x).coeff i

theorem Dz_eq (x : RTree) : Dz x = Lz x + C (Uz x) := by
  rw [← node_children x]
  unfold Dz Uz Lz
  rw [fold_node,children_node]; rfl

theorem realize (x : RTree) :
    (Dz x).map embed = x.D ∧ (Lz x).map embed = x.L ∧ embed (Uz x) = x.U := by
  induction x using RTree.induction with
  | h s ih =>
    have hl : (Lz (node s)).map embed = (node s).L := by
      rw [Lz,L_eq,children_node,Polynomial.map_mul,Polynomial.map_X,
        Polynomial.map_multiset_prod,Multiset.map_map]
      exact congrArg (fun l : Multiset R[X] => X*l.prod)
        (Multiset.map_congr rfl fun y hy => (ih y hy).1)
    have hd := natDegree_map_eq_of_injective injective (Lz (node s))
    rw [hl,L_degree] at hd
    have hu : embed (Uz (node s)) = (node s).U := by
      rw [Uz,← hd,map_sum,High.completion_sum _ le_rfl]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,← hl,coeff_map]
      exact congrArg (· * _) (MvPolynomial.map_X _ i)
    exact ⟨by rw [Dz_eq,Polynomial.map_add,Polynomial.map_C,hl,hu,D_eq],hl,hu⟩

theorem embed_D (x : RTree) : (Dz x).map embed = x.D := (realize x).1
theorem embed_L (x : RTree) : (Lz x).map embed = x.L := (realize x).2.1
theorem embed_U (x : RTree) : embed (Uz x) = x.U := (realize x).2.2

theorem Lz_degree (x : RTree) : (Lz x).natDegree = x.order := by
  rw [← natDegree_map_eq_of_injective injective,embed_L,L_degree]

theorem Dz_monic (x : RTree) : (Dz x).Monic :=
  monic_of_injective injective (by rw [embed_D]; exact x.D_monic)

theorem Dz_degree (x : RTree) : (Dz x).natDegree = x.order := by
  rw [← natDegree_map_eq_of_injective injective,embed_D,D_degree]

def piece (x : RTree) (i : ℕ) : Z := (Lz x).coeff (x.order-i)
def Pz (x : RTree) : Z := (Lz x).eval 1

theorem embed_piece (x : RTree) (hi : i ≤ x.order) : embed (piece x i) = layer x.P i := by
  rw [piece,← coeff_map,embed_L,L,coeff_reflect,revAt_le (Nat.sub_le ..),Nat.sub_sub_self hi]
  rfl

theorem embed_P (x : RTree) : embed (Pz x) = x.P := by
  rw [Pz,← eval_map_apply,map_one,embed_L,L]
  let _ : Invertible (1:R) := ⟨1,one_mul _,one_mul _⟩
  simpa [eval₂_id,wt_one] using eval₂_reflect_mul_pow (RingHom.id R) 1 _ _ x.P_degree.le

theorem coeff_embed (F : Z) (i : ℕ →₀ ℕ) :
    (embed F).coeff i = (F.coeff i : ℚ) :=
  MvPolynomial.coeff_map _ _ _

theorem pure_Uz (x : RTree) : (Uz x).coeff (Finsupp.single 1 x.order) = 1 := by
  apply Int.cast_injective (α := ℚ)
  rw [← coeff_embed,embed_U,pure_coeff_U,Int.cast_one]

end StanleyM3.HFT.IntegralTree
end

-- === StanleyM3.HFT.Main ===
section
namespace StanleyM3.HFT
open RTree Polynomial
variable {x y z : RTree} {f : R} {r i : ℕ}
open IntegralTree

/-- No nonunit integer divides all coefficients, including any integer
content. The rational polynomial and its representative are associates. -/
def PrimitiveRep (f : R) (F : Z) : Prop :=
  Associated f (embed F) ∧ ∀ n : ℤ, MvPolynomial.C n ∣ F → IsUnit n

theorem proportional {a b : R} (h : Associated b a) :
    ∃ c : ℚ, c ≠ 0 ∧ a = MvPolynomial.C c*b := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨c,hc,e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨c,hc.ne_zero,by rw [← hu,e,mul_comm]⟩

theorem primitive_U (h : Associated f x.U) : PrimitiveRep f (Uz x) := by
  refine ⟨by rw [embed_U]; exact h,fun n hn => ?_⟩
  obtain ⟨A,e⟩ := hn
  have h₁ := pure_Uz x
  rw [e,MvPolynomial.coeff_C_mul] at h₁
  exact isUnit_of_dvd_one ⟨_,h₁.symm⟩

theorem primitive_sign (h : Associated f x.U) {F : Z} (hF : PrimitiveRep f F) :
    (F = Uz x ∨ F = -Uz x) ∧ (F.coeff (Finsupp.single 1 x.order) = 1 ∨
      F.coeff (Finsupp.single 1 x.order) = -1) := by
  obtain ⟨c,_,e⟩ := proportional (h.symm.trans hF.1)
  let n := F.coeff (Finsupp.single 1 x.order)
  have hn : (n:ℚ) = c := by
    unfold n
    rw [← coeff_embed,e,MvPolynomial.coeff_C_mul,pure_coeff_U,mul_one]
  have he : F = MvPolynomial.C n * Uz x := by
    apply injective
    rw [map_mul,embed_U,e,show embed (MvPolynomial.C n) = MvPolynomial.C c from
      (MvPolynomial.map_C _ _).trans (congrArg MvPolynomial.C hn)]
  have hs := Int.isUnit_iff.mp (hF.2 n ⟨_,he⟩)
  refine ⟨?_,hs⟩
  rcases hs with hs|hs
  · left; rw [he,hs,map_one,one_mul]
  right; rw [he,hs,map_neg,map_one,neg_one_mul]

/-- The Homogeneous Factor Theorem. In particular, the order of the
witness is the greatest index occurring in f. No bag, index or bound on
the order is assumed. -/
theorem theorem_HFT (hne : x ≠ y) (he : x.order = y.order) (hi : Irreducible f)
    (hh : ∃ d, 0 < d ∧ Pure d f) (hd : f ∣ x.P-y.P) :
    ∃ z : RTree, Factor f z.order ∧ Associated f z.U ∧
      (∃ c : ℚ, c ≠ 0 ∧ f = MvPolynomial.C c*z.U) ∧
      PrimitiveRep f (Uz z) ∧
      ∀ F : Z, PrimitiveRep f F →
        (F = Uz z ∨ F = -Uz z) ∧
        (F.coeff (Finsupp.single 1 z.order) = 1 ∨ F.coeff (Finsupp.single 1 z.order) = -1) := by
  obtain ⟨r,hf⟩ := index_of_dvd hne he hi hh hd
  obtain ⟨z,ho,hz⟩ := all_indices hf hne he hd
  exact ⟨z,ho.symm ▸ hf,hz,proportional hz.symm,primitive_U hz,fun _ h => primitive_sign hz h⟩

end StanleyM3.HFT
end

-- === StanleyM3.HFT.BarSpecialization ===
section
namespace StanleyM3.HFT.IntegralTree
open RTree Polynomial
variable {x y z : RTree} {f : R} {r i : ℕ}
variable (K : Type) [Field K]
open Unused

def rho : Z →+* K[X] := MvPolynomial.eval₂Hom (Int.castRingHom _) fun _ => X
def imageD (x : RTree) := (Dz x).map (rho K)
def imageL (x : RTree) := (Lz x).map (rho K)

theorem imageD_monic (x : RTree) : (imageD K x).Monic := (Dz_monic x).map _
theorem imageD_degree (x : RTree) : (imageD K x).natDegree = x.order :=
  ((Dz_monic x).natDegree_map _).trans (Dz_degree x)

theorem imageD_eq (x : RTree) :
    imageD K x = imageL K x + C (rho K (Uz x)) := by
  rw [imageD,Dz_eq,Polynomial.map_add,Polynomial.map_C]; rfl

theorem imageL_eq (x : RTree) :
    imageL K x = X*(x.children.map (imageD K)).prod := by
  rw [imageL,Lz,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_multiset_prod,Multiset.map_map]
  rfl

theorem Lz_zero (x : RTree) : (Lz x).coeff 0 = 0 := by simp [Lz]

theorem imageU_eq (x : RTree) : rho K (Uz x) = X * (imageL K x).eval 1 := by
  rw [Uz,map_sum,imageL,eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le),
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),coeff_map,Lz_zero,map_zero,zero_mul,zero_add,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,coeff_map,one_pow,mul_one]
  simp [rho]

theorem image_lead (x : RTree) :
    (imageL K x).map (evalRingHom 0) = X ^ x.order ∧
    (imageD K x).map (evalRingHom 0) = X ^ x.order := by
  induction x using RTree.induction with
  | h s ih =>
    have h : (imageL K (node s)).map (evalRingHom 0) = X^(node s).order := by
      rw [imageL_eq,children_node,Polynomial.map_mul,Polynomial.map_X,order_node,pow_succ']
      congr 1
      induction s using Multiset.induction_on with
      | empty => simp
      | cons x s h =>
        rw [Multiset.map_cons,Multiset.prod_cons,Polynomial.map_mul,total_cons,pow_add,
          (ih x (Multiset.mem_cons_self ..)).2,h (fun z hz => ih z (Multiset.mem_cons_of_mem hz))]
    exact ⟨h,by rw [imageD_eq,imageU_eq,Polynomial.map_add,Polynomial.map_C,h]; simp⟩

theorem imageU_linear (x : RTree) : (rho K (Uz x)).coeff 1 = 1 := by
  rw [imageU_eq,coeff_X_mul,coeff_zero_eq_eval_zero]
  have he := congrArg (eval (1:K)) (image_lead K x).1
  rw [← map_one (evalRingHom (0:K)),eval_map_apply] at he
  simpa using he


theorem imageD_irreducible (x : RTree) : Irreducible (imageD K x) := by
  have hd : (imageD K x).degree = (x.order : WithBot ℕ) := by
    rw [degree_eq_natDegree (imageD_monic K x).ne_zero,imageD_degree]
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime (X_ne_zero : (X : K[X]) ≠ 0)).mpr prime_X)
  · rw [(imageD_monic K x).leadingCoeff,Ideal.mem_span_singleton]
    exact fun h => prime_X.not_isUnit (isUnit_of_dvd_one h)
  · intro n hn
    rw [hd] at hn
    have hlt : n < x.order := by exact_mod_cast hn
    rw [Ideal.mem_span_singleton,X_dvd_iff,coeff_zero_eq_eval_zero]
    change evalRingHom 0 _ = _
    rw [← coeff_map,(image_lead K x).2,coeff_X_pow,ite_eq_right hlt.ne]
  · rw [hd]; exact_mod_cast x.order_pos
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,X_pow_dvd_iff]
    intro h
    have he := h 1 (by decide)
    rw [imageD_eq,coeff_add,imageL,coeff_map,Lz_zero,map_zero,zero_add,coeff_C_zero,
      imageU_linear] at he
    exact one_ne_zero he
  · exact (imageD_monic K x).isPrimitive

theorem imageD_injective : Function.Injective (imageD K) := by
  intro x
  induction x using RTree.induction with
  | h s ih =>
    intro y h
    have hU := congrArg (fun a : K[X][X] => a.coeff 0) h
    simp only [imageD_eq,coeff_add,imageL,coeff_map,Lz_zero,map_zero,zero_add,coeff_C_zero] at hU
    rw [imageD_eq,imageD_eq,hU,imageL_eq,imageL_eq,children_node] at h
    have hp (t : Multiset RTree) : ∀ a ∈ t.map (imageD K), Prime a := by
      intro a ha
      obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp ha
      exact (imageD_irreducible K z).prime
    have hs := mul_left_cancel₀ X_ne_zero (add_right_cancel h)
    have ht := Multiset.rel_map.mp (prime_factors_unique (hp s) (hp y.children)
      (by rw [hs]; exact Associated.refl _))
    have he : s = y.children := Multiset.rel_eq.mp (ht.mono fun a ha b _ e =>
      ih a ha (eq_of_monic_of_associated (imageD_monic K a) (imageD_monic K b) e))
    rw [he,node_children]

theorem separated_pieces (ho : x.order = y.order)
    (h : ∀ i < x.order, rho K (piece x i) = rho K (piece y i)) : x = y := by
  have he : imageL K x = imageL K y := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [imageL,imageL,coeff_map,coeff_map]
    by_cases h0 : i = 0
    · rw [h0,Lz_zero,Lz_zero]
    by_cases hi : i ≤ x.order
    · have hh := h (x.order-i) (by omega)
      rwa [piece,piece,← ho,Nat.sub_sub_self hi] at hh
    rw [coeff_eq_zero_of_natDegree_lt (by rw [Lz_degree]; omega : (Lz x).natDegree < i),
      coeff_eq_zero_of_natDegree_lt (by rw [Lz_degree]; omega : (Lz y).natDegree < i)]
  apply imageD_injective K
  rw [imageD_eq,imageD_eq,imageU_eq,imageU_eq,he]

end StanleyM3.HFT.IntegralTree
end

-- === StanleyM3.HFT.PureDivisors ===
section
namespace StanleyM3.HFT.IntegralTree
open RTree Polynomial
variable {x y z : RTree} {f : R} {r i : ℕ}

theorem pure_dvd {g : R} (hg : Pure i g) (hne : g ≠ 0) (hd : f ∣ g) :
    Pure (wt f).natDegree f := by
  obtain ⟨b,rfl⟩ := hd
  have hw : ∀ a : R, a ≠ 0 → wt a ≠ 0 := by
    intro a ha h
    exact ha (by rw [← wt_one a,h,eval_zero])
  have hf := hw _ (left_ne_zero_of_mul hne)
  have hb := hw _ (right_ne_zero_of_mul hne)
  have ht : (wt f).natDegree = (wt f).natTrailingDegree := by
    have hl := natTrailingDegree_le_natDegree (wt f)
    have hl' := natTrailingDegree_le_natDegree (wt b)
    have hh : (wt (f*b)).natDegree = (wt (f*b)).natTrailingDegree := by
      rw [hg,natDegree_C_mul_X_pow i _ hne,C_mul_X_pow_eq_monomial]
      exact (natTrailingDegree_monomial hne).symm
    rw [map_mul,natDegree_mul hf hb,natTrailingDegree_mul hf hb] at hh
    omega
  have e : wt f = C (wt f).leadingCoeff * X^(wt f).natDegree := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    rw [coeff_C_mul_X_pow]
    split
    · next h => rw [h,leadingCoeff]
    next h =>
      rcases lt_or_gt_of_ne h with h|h
      · exact coeff_eq_zero_of_lt_natTrailingDegree (h.trans_eq ht)
      exact coeff_eq_zero_of_natDegree_lt h
  have eq : f = (wt f).leadingCoeff := by
    simpa only [wt_one,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one] using congrArg (eval 1) e
  exact e.trans (by rw [← eq])

theorem weight_pos (hne : x ≠ y) (he : x.order = y.order) (hi : Irreducible f)
    (hd : f ∣ x.P-y.P) : 0 < (wt f).natDegree := by
  by_contra! hz
  have hb := below_of_degree (show (wt f).natDegree < 1 by omega)
  have hm : f.vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hh := (dvd_indices hne he hd _ hj).1
    rw [← hb (subst j 0) (fun i h => subst_ne _ (by omega)),subst,
      MvPolynomial.aeval_eq_bind₁] at hj
    obtain ⟨k,_,hk⟩ := MvPolynomial.mem_vars_bind₁ _ _ hj
    by_cases h : k = j <;> simp [h,p,Ne.symm] at hk
  have e := MvPolynomial.vars_eq_empty_iff_eq_C.mp hm
  have hn : f.coeff 0 ≠ 0 := fun hz => hi.ne_zero (by rw [e,hz,map_zero])
  exact hi.not_isUnit (e.symm ▸ (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C)


def key : Z →+* ℤ := MvPolynomial.eval (fun i => if i = 1 then 1 else 0)
def point : R →+* ℚ := (MvPolynomial.eval (fun _ => 1)).comp (cut 1).toRingHom

theorem key_embed (F : Z) : point (embed F) = (key F : ℚ) := by
  have h : point.comp embed = (Int.castRingHom ℚ).comp key := by
    apply MvPolynomial.ringHom_ext
    · intro n
      simp [point,embed,key,cut ]
    intro i
    by_cases hi : i = 1
    · simp [point,embed,key,cut,hi,p]
    simp [point,embed,key,cut,p,hi,show ¬(1 ≤ i ∧ i ≤ 1) by omega]
  exact DFunLike.congr_fun h F

theorem key_U (x : RTree) : key (Uz x) = 1 := by
  apply Int.cast_injective (α := ℚ)
  rw [← key_embed,embed_U,point,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,cut_U_one,map_pow,MvPolynomial.eval_X,one_pow,Int.cast_one]

theorem factor_normal (hne : x ≠ y) (he : x.order = y.order) {g : R} (hg : Pure i g)
    (hn : g ≠ 0) (hd : f ∣ g) (hf : f ∣ x.P-y.P) :
    ∃ (a : ℚ) (F : Z), f = MvPolynomial.C a * embed F ∧ key F = 1 := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn (zero_dvd_iff.mp hd)).elim
  | h₂ f h =>
    obtain ⟨a,_,e⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp h
    exact ⟨a,1,by rw [map_one,mul_one,e],map_one _⟩
  | h₃ b q _ hq ih =>
    obtain ⟨a,F,eb,ek⟩ := ih ((dvd_mul_left b q).trans hd) ((dvd_mul_left b q).trans hf)
    have hq' := (dvd_mul_right q b).trans hf
    obtain ⟨z,_,_,⟨c,_,eq⟩,_⟩ := theorem_HFT hne he hq.irreducible
      ⟨_,weight_pos hne he hq.irreducible hq',pure_dvd hg hn ((dvd_mul_right q b).trans hd)⟩ hq'
    exact ⟨c*a,Uz z*F,by rw [eb,eq,map_mul,map_mul,embed_U]; ring,
      by rw [map_mul,key_U,ek,one_mul]⟩


def shade : Z →+* ZMod 2 := (Int.castRingHom _).comp key

theorem parity_factor (hne : x ≠ y) (he : x.order = y.order) {g : R} (hg : Pure i g)
    (hn : g ≠ 0) {F : Z} (hd : embed F ∣ g) (hf : embed F ∣ x.P-y.P)
    (hs : shade F = 0) : rho (ZMod 2) F = 0 := by
  obtain ⟨a,G,he',hk⟩ := factor_normal hne he hg hn hd hf
  have ha : (key F:ℚ) = a := by
    rw [← key_embed,he',map_mul,key_embed,hk,Int.cast_one,mul_one]
    simp [point,cut]
  have e : F = MvPolynomial.C (key F) * G := by
    apply injective
    rw [he',map_mul,show embed (MvPolynomial.C (key F)) = MvPolynomial.C a by
      rw [embed,MvPolynomial.map_C]; exact congrArg MvPolynomial.C ha]
  change (key F : ZMod 2) = 0 at hs
  have hz : rho (ZMod 2) (MvPolynomial.C (key F)) = 0 := by
    rw [rho,MvPolynomial.eval₂Hom_C]
    simpa using congrArg (C : ZMod 2 →+* (ZMod 2)[X]) hs
  rw [e,map_mul,hz,zero_mul]

end StanleyM3.HFT.IntegralTree
end

-- === StanleyM3.HFT.SeriesInverse ===
section
namespace StanleyM3.HFT.Profiles
open PowerSeries RTree IntegralTree
variable {A B : Type} [CommRing A] [CommRing B]
variable {x y z : RTree} {r i n : ℕ}

def invSeq (f : ℕ → A) (i : ℕ) := coeff i ((mk f).invOfUnit 1)

theorem inv_rec (f : ℕ → A) (n : ℕ) : invSeq f n =
    if n = 0 then 1 else
      -∑ p ∈ Finset.antidiagonal n, if p.2 < n then f p.1*invSeq f p.2 else 0 := by
  unfold invSeq
  rw [coeff_invOfUnit]
  simp only [inv_one,Units.val_one,coeff_mk,neg_mul,one_mul]

theorem twice (f : ℕ → A) (h : f 0 = 1) : invSeq (invSeq f) = f := by
  have h₁ : (mk (invSeq f)) = (mk f).invOfUnit 1 := by ext i; rw [coeff_mk]; rfl
  have h₂ : mk f * mk (invSeq f) = 1 := by
    rw [h₁]; exact mul_invOfUnit _ _ (by rw [constantCoeff_mk,h]; rfl)
  have h₃ : mk (invSeq f) * (mk (invSeq f)).invOfUnit 1 = 1 :=
    mul_invOfUnit _ _ (by rw [constantCoeff_mk,inv_rec,ite_eq_left rfl]; rfl)
  have he : (mk (invSeq f)).invOfUnit 1 = mk f := by
    calc
      _ = mk f * mk (invSeq f) * (mk (invSeq f)).invOfUnit 1 := by rw [h₂,one_mul]
      _ = _ := by rw [mul_assoc,h₃,mul_one]
  funext i
  rw [invSeq,he,coeff_mk]

theorem inv_natural (π : A →+* B) (f : ℕ → A) (n : ℕ) :
    π (invSeq f n) = invSeq (π ∘ f) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [inv_rec,inv_rec (π ∘ f)]
    split
    · exact map_one _
    rw [map_neg,map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · next h => rw [map_mul,ih _ h]; rfl
    exact map_zero _

theorem inv_congr {f g : ℕ → A} (h : ∀ i < n, f i = g i) :
    ∀ i < n, invSeq f i = invSeq g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    rw [inv_rec,inv_rec g]
    split
    · rfl
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hh := Finset.mem_antidiagonal.mp hb
    split
    · next h' => rw [h _ (by omega),ih b.2 h' (by omega)]
    rfl

theorem inv_cancel (π : A →+* B) {f g : ℕ → A} (hf : f 0 = 1) (hg : g 0 = 1)
    (he : ∀ i < n, π (invSeq f i) = π (invSeq g i)) :
    ∀ i < n, π (f i) = π (g i) := by
  have h : ∀ i < n, invSeq (π ∘ f) i = invSeq (π ∘ g) i :=
    fun i hi => by rw [← inv_natural,← inv_natural]; exact he i hi
  have h' := inv_congr h
  rw [twice _ (by simp [hf]),twice _ (by simp [hg])] at h'
  exact h'

theorem inv_pure (f : ℕ → R) (hf : ∀ i, Pure i (f i)) (n : ℕ) : Pure n (invSeq f n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [inv_rec]
    split
    · next e => simp [Pure,e]
    unfold Pure
    rw [← Finset.sum_neg_distrib,map_sum,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [← neg_one_mul]
    split
    · next h =>
      rw [map_mul,map_mul,map_mul,map_mul,hf,ih _ h,mul_mul_mul_comm,← pow_add,Finset.mem_antidiagonal.mp hb,map_neg,map_neg,map_one,map_one]; ring
    simp

end StanleyM3.HFT.Profiles
end

-- === StanleyM3.HFT.ProfileEntries ===
section
namespace StanleyM3.HFT.Profiles
open PowerSeries RTree IntegralTree
variable {A B : Type} [CommRing A] [CommRing B]
variable {x y z : RTree} {r i n : ℕ}

def parts (x : RTree) (i : ℕ) := if i < x.order then piece x i else 0
def entries (inverse : Bool) (x : RTree) :=
  if inverse then invSeq (parts x) else parts x

theorem embed_parts (x : RTree) (i : ℕ) : embed (parts x i) = layer x.P i := by
  unfold parts
  split
  · next h => exact embed_piece _ h.le
  next h =>
    rw [map_zero,layer,Polynomial.coeff_eq_zero_of_natDegree_lt (x.P_degree.trans_le (le_of_not_gt h))]

theorem parts_zero (x : RTree) : parts x 0 = 1 := by
  apply injective
  rw [embed_parts,P_zero,map_one]

theorem entries_zero (v : Bool) (x : RTree) : entries v x 0 = 1 := by
  cases v
  · exact parts_zero _
  change invSeq _ 0 = _
  rw [inv_rec,ite_eq_left rfl]

theorem embed_entries (v : Bool) (x : RTree) (i : ℕ) :
    embed (entries v x i) =
    if v then coeff i ((wt x.P : R⟦X⟧).invOfUnit 1) else layer x.P i := by
  have e : mk (embed ∘ parts x) = (wt x.P : R⟦X⟧) := by
    ext n
    rw [coeff_mk,Function.comp_apply,embed_parts,Polynomial.coeff_coe]; rfl
  cases v
  · exact embed_parts _ _
  change embed (invSeq _ i) = coeff i _
  rw [inv_natural,invSeq,e]

theorem series_unit (x : RTree) :
    (wt x.P : R⟦X⟧) * (wt x.P : R⟦X⟧).invOfUnit 1 = 1 := by
  apply mul_invOfUnit
  rw [← coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe]
  exact P_zero _

theorem entries_pure (v : Bool) (x : RTree) (i : ℕ) : Pure i (embed (entries v x i)) := by
  cases v
  · rw [embed_entries]; exact layer_pure _ _
  change Pure _ (embed (invSeq _ _))
  rw [inv_natural]
  apply inv_pure
  intro j
  rw [Function.comp_apply,embed_parts]
  exact layer_pure _ _

theorem recover (π : Z →+* A) (v : Bool) (ho : x.order = y.order)
    (h : ∀ i, 1 ≤ i → i < x.order → π (entries v x i) = π (entries v y i)) :
    ∀ i < x.order, π (piece x i) = π (piece y i) := by
  have hh (i : ℕ) (hi : i < x.order) : π (entries v x i) = π (entries v y i) := by
    by_cases h₀ : i = 0
    · rw [h₀,entries_zero,entries_zero]
    exact h _ (Nat.pos_of_ne_zero h₀) hi
  have he : ∀ i < x.order, π (parts x i) = π (parts y i) := by
    cases v
    · exact hh
    exact inv_cancel π (parts_zero x) (parts_zero y) hh
  intro i hi
  simpa only [parts,ite_eq_left hi,ite_eq_left (hi.trans_eq ho)] using he i hi

theorem distinguish (v : Bool) (hne : x ≠ y) (ho : x.order = y.order) :
    ∃ i, 1 ≤ i ∧ i < x.order ∧ entries v x i ≠ entries v y i := by
  by_contra! h
  exact hne (separated_pieces (ZMod 2) ho (recover _ v ho (fun i hi hi' => by rw [h i hi hi'])))

theorem divisor (v : Bool) (ho : x.order = y.order) {F : Z}
    (h : ∀ i, 1 ≤ i → i < x.order → F ∣ entries v x i - entries v y i) :
    embed F ∣ x.P-y.P := by
  have he := recover (residue (embed F) |>.comp embed) v ho (by
    intro i hi hi'
    rw [RingHom.comp_apply,RingHom.comp_apply,residue_eq,← map_sub]
    exact map_dvd embed (h i hi hi'))
  rw [← residue_eq,expand x.P_degree,expand y.P_degree,← ho,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_range.mp hi
  rw [← embed_piece x hh.le,← embed_piece y (hh.trans_eq ho).le]
  exact he _ hh


theorem odd_label (v : Bool) (hne : x ≠ y) (ho : x.order = y.order) {F : Z}
    (h : ∀ i, 1 ≤ i → i < x.order → F ∣ entries v x i - entries v y i) :
    shade F ≠ 0 := by
  obtain ⟨i,hi,hi',hd⟩ := distinguish v hne ho
  have hg : Pure i (embed (entries v x i - entries v y i)) := by
    rw [map_sub,Pure,map_sub,entries_pure,entries_pure,map_sub,sub_mul]
  have hn := (map_ne_zero_iff embed injective).mpr (sub_ne_zero.mpr hd)
  intro hz
  let φ := rho (ZMod 2)
  have hf : φ F = 0 := parity_factor hne ho hg hn (map_dvd embed (h i hi hi')) (divisor v ho h) hz
  apply hne
  apply separated_pieces (ZMod 2) ho
  apply recover φ v ho
  intro j hj hj'
  rw [← sub_eq_zero,← map_sub]
  obtain ⟨A,hA⟩ := h j hj hj'
  rw [hA,map_mul,hf,zero_mul]

end StanleyM3.HFT.Profiles
end

-- === StanleyM3.HFT.ProfileMinors ===
section
namespace StanleyM3.HFT.Profiles
open PowerSeries RTree IntegralTree
variable {A B : Type} [CommRing A] [CommRing B]
variable {x y z : RTree} {r i n : ℕ}

theorem parity_clash (a b : Z) (ha : shade a ≠ 0) (hb : shade b ≠ 0) (hab : shade (a-b) ≠ 0) :
    False := by
  rw [map_sub] at hab
  have aux (x : ZMod 2) : x ≠ 0 → x = 1 := by revert x; decide
  exact hab (sub_eq_zero.mpr ((aux _ ha).trans (aux _ hb).symm))

theorem labels {a b s t : Z} (h : IsRelPrime a b) (he : a*t = b*s) :
    a ∣ s ∧ b ∣ t ∧ a-b ∣ s-t := by
  have ha := h.dvd_of_dvd_mul_left (show a ∣ b*s by rw [← he]; exact dvd_mul_right ..)
  obtain ⟨c,hc⟩ := ha
  by_cases hna : a = 0
  · have hu := h (show b ∣ a by rw [hna]; exact dvd_zero _) (dvd_refl _)
    rw [hna,zero_sub]
    exact ⟨⟨c,hna ▸ hc⟩,hu.dvd,hu.neg.dvd⟩
  have ht : t = b*c := mul_left_cancel₀ hna (by rw [he,hc,mul_left_comm])
  exact ⟨⟨c,hc⟩,⟨c,ht⟩,⟨c,by rw [hc,ht,sub_mul]⟩⟩

theorem nonzero_minor (v : Bool) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ho : x.order = y.order) (ho' : x.order = z.order) :
    ∃ i j : Set.Ico 1 x.order,
      (entries v y i - entries v x i) * (entries v z j - entries v x j) ≠
      (entries v z i - entries v x i) * (entries v y j - entries v x j) := by
  by_contra! h
  obtain ⟨i,h₁,h₂,hn⟩ := distinguish v hxy ho
  obtain ⟨a,b,c,hab,ha,hb⟩ := UniqueFactorizationMonoid.exists_reduced_factors _
    (sub_ne_zero.mpr (Ne.symm hn)) (entries v z i - entries v x i)
  have hc : c ≠ 0 := left_ne_zero_of_mul (ha.trans_ne (sub_ne_zero.mpr (Ne.symm hn)))
  have hl (j : ℕ) (hj : 1 ≤ j) (hj' : j < x.order) :
      a ∣ entries v y j-entries v x j ∧ b ∣ entries v z j-entries v x j ∧
        a-b ∣ entries v y j-entries v z j := by
    have e := h ⟨i,h₁,h₂⟩ ⟨j,hj,hj'⟩
    have hh : a*(entries v z j-entries v x j) = b*(entries v y j-entries v x j) := by
      apply mul_left_cancel₀ hc
      rw [← mul_assoc,← mul_assoc,ha,hb]; exact e
    have := labels hab hh
    rwa [sub_sub_sub_cancel_right] at this
  exact parity_clash a b (odd_label v (Ne.symm hxy) ho.symm (fun j h h' => (hl _ h (by omega)).1))
    (odd_label v (Ne.symm hxz) ho'.symm (fun j h h' => (hl _ h (by omega)).2.1))
    (odd_label v hyz (ho.symm.trans ho') (fun j h h' => (hl _ h (by omega)).2.2))

end StanleyM3.HFT.Profiles
end

end
