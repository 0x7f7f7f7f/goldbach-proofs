import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.MetricFacts
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.WordLengths
import Conjectures.Goldbach.AntoQuarticPureSevenAllspaceOddprimeIffConjecture.ProjectionRows
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part015

-- SPDX-License-Identifier: Apache-2.0
-- Adapted for the pure quartic field of radicand seven from the Goldbach mini-fleet
-- AgocHighdegZfourthTwoAllspaceEvenConstConjecture development.
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! Four coordinate steps on the quartic grid. The lower bound uses
balanced representatives as in Seven.Part006 (@zhengjieji, Apache-2.0). -/
namespace Quartic7.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge
variable {N : ℕ} [NeZero N]

def coord4 (i : Fin 4) (x : Quad) : ℤ :=
  if i = 0 then x.1 else if i = 1 then x.2.1 else if i = 2 then x.2.2.1 else x.2.2.2

lemma coord4_le {x : Quad} {R : ℝ} :
    ‖x‖ ≤ R ↔ ∀ i : Fin 4, |(coord4 i x : ℝ)| ≤ R := by
  simp only [Prod.norm_def,max_le_iff,Int.norm_eq_abs]
  constructor
  · intro h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    exact h.2.2.2
  exact fun h => ⟨h 0,h 1,h 2,h 3⟩

omit [NeZero N] in
lemma axis_apply (i : Fin 4) (x : Quad) :
    axis N i (reduce N x) = (coord4 i x : ZMod N) := by
  fin_cases i <;> rfl

lemma step_eq (i : Fin 4) (x : Quad) :
    step N i (reduce N x) = Complex.exp (Complex.I *
      ((2 * Real.pi * coord4 i x / N : ℝ) : ℂ)) := by
  change ZMod.stdAddChar (axis N i (reduce N x)) = _
  rw [axis_apply,ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

lemma step_small (i : Fin 4) (x : Quad) :
    ‖step N i (reduce N x) - 1‖ ≤ 2 * Real.pi * ‖x‖ / N := by
  rw [step_eq]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
    show |(N:ℝ)| = N from abs_of_nonneg (Nat.cast_nonneg N)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (coord4_le.mp le_rfl i) (by positivity)) (Nat.cast_nonneg _)

lemma grid_balanced (x : Grid N) :
    ∃ y : Quad, reduce N y = x ∧ ‖y‖ ≤ (N:ℝ)/2 := by
  have hb (a : ZMod N) : ‖a.valMinAbs‖ ≤ (N:ℝ)/2 := by
    rw [Int.norm_eq_abs,le_div_iff₀ (by norm_num : (0:ℝ) < 2),← Int.cast_abs,Int.abs_eq_natAbs]
    exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp
      (ZMod.natAbs_valMinAbs_le a)
  exact ⟨(x.1.valMinAbs,x.2.1.valMinAbs,x.2.2.1.valMinAbs,x.2.2.2.valMinAbs),
    Prod.ext (ZMod.coe_valMinAbs _) (Prod.ext (ZMod.coe_valMinAbs _) (Prod.ext (ZMod.coe_valMinAbs _) (ZMod.coe_valMinAbs _))),
    by simp only [Prod.norm_def,max_le_iff]; exact ⟨hb _,hb _,hb _,hb _⟩⟩

lemma step_large (i : Fin 4) (x : Quad) (hx : ‖x‖ ≤ (N:ℝ)/2) :
    4 * |(coord4 i x:ℝ)| / N ≤ ‖step N i (reduce N x) - 1‖ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hp := Real.pi_pos
  rw [step_eq,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : |2 * Real.pi * coord4 i x / N / 2| = Real.pi * |(coord4 i x:ℝ)| / N := by
    rw [abs_div,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
      abs_of_pos hn,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  have h : |2 * Real.pi * coord4 i x / N / 2| ≤ Real.pi / 2 := by
    rw [he,div_le_iff₀ hn]
    exact (mul_le_mul_of_nonneg_left (coord4_le.mp hx i) hp.le).trans_eq (by ring)
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin h)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [he]
  exact le_of_eq (by field_simp; ring)

theorem step_gap {R : ℝ} (hr : 0 < R) (x : Grid N) :
    (∃ y : Quad, reduce N y = x ∧ ‖y‖ ≤ R) ∨
    1 ≤ ((N:ℝ)/R)^2 * diffSize (step N) x := by
  obtain ⟨y,hy,hcoord⟩ := grid_balanced (-x)
  by_cases h : ‖y‖ ≤ R
  · left
    exact ⟨-y,by rw [map_neg,hy,neg_neg],by rwa [Quartic7.metric_neg]⟩
  right
  rw [coord4_le] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have he := step_large i y hcoord
  rw [hy] at he
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hh : 1 ≤ (N:ℝ)/R * ‖step N i (-x) - 1‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
    field_simp
    linarith
  have hk := pow_le_pow_left₀ zero_le_one hh 2
  rw [one_pow,mul_pow] at hk
  exact hk.trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun j => ‖step N j (-x) - 1‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)) (sq_nonneg _))

variable {P : Type*} [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  (q : ∀ p, Grid N →+ F p)

theorem Residues.gap {B : ℕ} {L : ℝ} (h : Residues F q B L)
    (hB : 0 < (B:ℝ)) (x : Grid N) (hx : x ≠ 0) :
    (sieveBad F q x).card ≤ ⌊L^2⌋₊ ∨ 1 ≤ ((N:ℝ)/B)^2 * diffSize (step N) x := by
  rcases step_gap hB x with ⟨y,rfl,hy⟩ | h'
  · exact Or.inl (Nat.le_floor (h.divisors y (fun e => hx (by rw [e,map_zero])) hy))
  exact Or.inr h'

end
end Quartic7.Fock

end

section

/-!
The padded inverse on the charged rows. The scalar construction is from
Seven.Part005 (@zhengjieji, Apache-2.0). Here the vacuum has one column
for each internal input coordinate.
-/
namespace Quartic7.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

variable {P H Γ : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)]
  [Fintype P] [∀ p, Fintype (F p)] [Fintype H] [DecidableEq H]

def padded (a : ℝ) (d : SieveRow F → Matrix H H ℂ) (c : ℝ)
    (b : P → SieveRow F → Matrix H H ℂ) :
    (SieveRow F → H → ℂ) →ₗ[ℂ] (SieveRow F → H → ℂ) where
  toFun u y := if bill F (rowActive F y) ≤ a then row F d c b u y else u y
  map_add' u v := by funext y; simp only [row_add,Pi.add_apply]; split <;> rfl
  map_smul' t u := by
    funext y
    simp only [row_smul,Pi.smul_apply,RingHom.id_apply]
    split <;> rfl

lemma padded_onto {a c : ℝ} {d : SieveRow F → Matrix H H ℂ}
    {b : P → SieveRow F → Matrix H H ℂ} (h : rowBound F a d c b) :
    Function.Surjective (padded F a d c b) := by
  apply LinearMap.injective_iff_surjective.mp
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro u hu
  have he (y) : (if bill F (rowActive F y) ≤ a then row F d c b u y else u y) = 0 :=
    congrFun hu y
  have hs (y) (hy : u y ≠ 0) : bill F (rowActive F y) ≤ a := by
    by_contra hn
    exact hy ((ite_eq_right hn).symm.trans (he y))
  have hv := rSq_bound_of_lower (w := 0) (h u hs)
    (fun y hy => (ite_eq_left (hs y hy)).symm.trans (he y))
  simp only [rSq,Pi.zero_apply,vecSq_zero,sum_const_zero,mul_zero] at hv
  exact rSq_eq_zero (le_antisymm hv (rSq_nn _))

lemma row_variation (c : ℝ)
    (d d' : SieveRow F → Matrix H H ℂ) (b b' : P → SieveRow F → Matrix H H ℂ)
    {L M : ℝ} (hd : ∀ y, ‖d' y - d y‖ ≤ L)
    (hb : ∀ p y, ‖b' p y ^ 2 - b p y ^ 2‖ ≤ M) (u : SieveRow F → H → ℂ) :
    rSq (row F d' c b' u - row F d c b u) ≤
      2 * (L^2 + c^2 * (Fintype.card P:ℝ)^2 * M^2) * rSq u := by
  let x := fun y => (d' y - d y) *ᵥ u y
  let z := fun p y => (b' p y ^ 2 - b p y ^ 2) *ᵥ mean F p u y
  have hx : rSq x ≤ L^2 * rSq u := by
    rw [rSq,rSq,mul_sum]
    refine sum_le_sum fun y _ => (vecSq_mul _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hd y) _) (vecSq_nn _)
  have hz (p) : rSq (z p) ≤ M^2 * rSq u := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (mean_contract F p u) (sq_nonneg M))
    rw [rSq,rSq,mul_sum]
    refine sum_le_sum fun y _ => (vecSq_mul _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb p y) _) (vecSq_nn _)
  have hq := (rSq_sum univ z).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun p _ => hz p) (Nat.cast_nonneg _))
  rw [sum_const,card_univ,nsmul_eq_mul] at hq
  have he : row F d' c b' u - row F d c b u = x + c • ∑ p, z p := by
    funext y
    simp only [x,z,row,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,
      Matrix.sub_mulVec,sum_sub_distrib,smul_sub]
    rw [add_sub_add_comm]
  rw [he]
  apply (rSq_add _ _).trans
  rw [rSq_smul]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add hx (mul_le_mul_of_nonneg_left hq (sq_nonneg _))) zero_le_two).trans_eq (by ring)

variable [AddCommGroup Γ] (π : ∀ p, Γ →+ F p)

def prof (d : Small.Symbol Γ H) (β : AddChar Γ ℂ) (y : SieveRow F) :=
  d (β + rowShift F π y)

def masks (Φ : P → Small.Symbol Γ H) (β : AddChar Γ ℂ) (p : P) :=
  prof F π (Φ p) β

def system (d : Small.Symbol Γ H) (c : ℝ) (Φ : P → Small.Symbol Γ H) (β : AddChar Γ ℂ) :=
  row F (prof F π d β) c (masks F π Φ β)

omit [Fintype H] [DecidableEq H] [∀ p, Fintype (F p)] in
lemma masks_fixed {Φ : P → Small.Symbol Γ H} (hf : Fixed F π Φ)
    (β : AddChar Γ ℂ) : rowFixed F (masks F π Φ β) := by
  intro p y v
  have hh := rowShift_change F π y p (y p)
  rw [Function.update_eq_self] at hh
  rw [masks,prof,prof,rowWrite,rowShift_change,hh,← add_assoc,← add_assoc,hf p,hf p]

lemma translate_system (d : Small.Symbol Γ H) (c : ℝ) (Φ : P → Small.Symbol Γ H)
    (β : AddChar Γ ℂ) (x : SieveRow F) (u : SieveRow F → H → ℂ) (y : SieveRow F) :
    system F π d c Φ β (fun t => u (t-x)) y =
      system F π d c Φ (β + rowShift F π x) u (y-x) := by
  simp only [system,row,prof,masks,mean_shift,row_shift_cancel]

variable {d : Small.Symbol Γ H} {Φ : P → Small.Symbol Γ H} {a c : ℝ}
  {U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ}

def source (j : H) (y : SieveRow F) : H → ℂ :=
  if y = 0 then Pi.single j 1 else 0

lemma source_sq (j : H) : rSq (source F j) = 1 := by
  have he : vecSq (Pi.single j (1:ℂ)) = 1 := by
    rw [vecSq,sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  rw [rSq,sum_eq_single 0]
  · simpa only [source,ite_true] using he
  · intro y _ hy
    rw [source,ite_eq_right hy,vecSq_zero]
  · simp

structure Vacuum (a : ℝ) (d : Small.Symbol Γ H) (c : ℝ)
    (Φ : P → Small.Symbol Γ H)
    (U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ) : Prop where
  support : ∀ β y, U β y ≠ 0 → bill F (rowActive F y) ≤ a
  equation : ∀ β y, bill F (rowActive F y) ≤ a → ∀ j,
    system F π d c Φ β (fun w => (U β w).col j) y = source F j y

theorem vacuum_exists (ha : 0 ≤ a)
    (hl : ∀ β, rowBound F a (prof F π d β) c (masks F π Φ β)) :
    ∃ U, Vacuum F π a d c Φ U := by
  have hv (β : AddChar Γ ℂ) (j : H) := padded_onto F (hl β) (source F j)
  choose u hu using hv
  let V (β : AddChar Γ ℂ) (y : SieveRow F) := Matrix.of fun i j => u β j y i
  have he (β : AddChar Γ ℂ) (j : H) (y : SieveRow F) :
      (if bill F (rowActive F y) ≤ a then system F π d c Φ β (u β j) y else u β j y) =
        source F j y := congrFun (hu β j) y
  refine ⟨V,?_,?_⟩
  · intro β y hy
    by_contra hn
    have h0 : y ≠ 0 := fun h => hn (by rw [h,row_zero_active]; simpa [bill] using ha)
    apply hy
    ext i j
    have h := he β j y
    rw [ite_eq_right hn,source,ite_eq_right h0] at h
    exact congrFun h i
  intro β y hy j
  exact (ite_eq_left hy).symm.trans (he β j y)

lemma Vacuum.energy (h : Vacuum F π a d c Φ U) (β : AddChar Γ ℂ)
    (hl : rowBound F a (prof F π d β) c (masks F π Φ β)) :
    ∑ y, hs (U β y) ≤ 4 * Fintype.card H := by
  have hb (j : H) : rSq (fun y => (U β y).col j) ≤ 4 := by
    have hp (y) (hy : (U β y).col j ≠ 0) : bill F (rowActive F y) ≤ a :=
      h.support β y (fun e => hy (by simp [e]))
    simpa only [source_sq,mul_one] using rSq_bound_of_lower (w := source F j)
      (hl _ hp) (fun y hy => h.equation β y (hp y hy) j)
  rw [show (∑ y, hs (U β y)) = ∑ j, rSq (fun y => (U β y).col j) from sum_comm]
  exact (sum_le_sum (s := univ) fun j _ => hb j).trans_eq (by simp [mul_comm])

lemma Vacuum.difference (h : Vacuum F π a d c Φ U) (β β' : AddChar Γ ℂ)
    (hl : ∀ ξ, rowBound F a (prof F π d ξ) c (masks F π Φ ξ))
    {L M : ℝ} (hd : ∀ y, ‖prof F π d β' y - prof F π d β y‖ ≤ L)
    (hb : ∀ p y, ‖masks F π Φ β' p y ^ 2 - masks F π Φ β p y ^ 2‖ ≤ M) :
    (∑ y, hs (U β' y - U β y)) ≤
      32 * (L^2 + c^2 * (Fintype.card P:ℝ)^2 * M^2) * Fintype.card H := by
  let K := L^2 + c^2 * (Fintype.card P:ℝ)^2 * M^2
  have hn : 0 ≤ K := by unfold K; positivity
  have hv (j : H) : rSq (fun y => (U β' y - U β y).col j) ≤
      8*K * rSq (fun y => (U β' y).col j) := by
    let u (ξ : AddChar Γ ℂ) := fun y => (U ξ y).col j
    have hu (ξ : AddChar Γ ℂ) (y) (hy : u ξ y ≠ 0) : bill F (rowActive F y) ≤ a :=
      h.support ξ y (fun e => hy (by simp [u,e]))
    have hs (y) (hy : (u β' - u β) y ≠ 0) : bill F (rowActive F y) ≤ a := by
      by_contra he
      exact hy (by rw [Pi.sub_apply,not_not.mp (mt (hu β' y) he),not_not.mp (mt (hu β y) he),
        sub_zero])
    have he : ∀ y, (u β' - u β) y ≠ 0 → system F π d c Φ β (u β' - u β) y =
        (system F π d c Φ β (u β') - system F π d c Φ β' (u β')) y := by
      intro y hy
      rw [system,row_sub,Pi.sub_apply,Pi.sub_apply]
      exact congrArg (_ - ·) ((h.equation _ _ (hs y hy) j).trans (h.equation _ _ (hs y hy) j).symm)
    apply le_trans (rSq_bound_of_lower (hl β _ hs) he)
    have ht := row_variation F c (prof F π d β') (prof F π d β) (masks F π Φ β')
      (masks F π Φ β) (fun y => by rw [norm_sub_rev]; exact hd y)
      (fun p y => by rw [norm_sub_rev]; exact hb p y) (u β')
    exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 4)).trans_eq
      (by unfold K u; ring)
  have he := sum_le_sum (s := univ) fun j _ => hv j
  simp only [rSq,← mul_sum] at he
  rw [sum_comm, sum_comm (s := (univ : Finset H))] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (h.energy F π β' (hl β')) (by positivity)).trans_eq
    (by unfold K; ring))

end
end Quartic7.Fock

end

section

/-!
Taking a difference in the charged coordinates. This is the block
version of the anchor calculation in Seven.Part005 (@zhengjieji,
Apache-2.0). All permanent columns use counting measure.
-/
namespace Quartic7.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

variable {P H Γ X : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)]
  [Fintype P] [∀ p, Fintype (F p)]

def clip (J : Finset P) (x : SieveRow F) (g : SieveRow F → H → ℂ) (y : SieveRow F) :=
  if apart F J y x then g y else 0

omit [Fintype P] in
lemma mean_clip_free (p : P) {J : Finset P} (hp : p ∉ J) (x y : SieveRow F)
    (g : SieveRow F → H → ℂ) : mean F p (clip F J x g) y =
    if apart F J y x then mean F p g y else 0 := by
  simp only [mean_eq,clip,apart_change F hp]
  by_cases h : apart F J y x <;> simp [h]

omit [Fintype P] in
lemma mean_clip_hit (p : P) {J : Finset P} (hp : p ∈ J) (x y : SieveRow F)
    (h : x p ≠ y p) (g : SieveRow F → H → ℂ) :
    mean F p (clip F J x g) y =
      (if apart F J y x then mean F p g y else 0) -
      (Fintype.card (F p):ℝ)⁻¹ • clip F (J.erase p) x g (rowWrite F p y (x p)) := by
  have he (v : AddChar (F p) ℂ) :
      clip F J x g (rowWrite F p y v) =
      clip F (J.erase p) x g (rowWrite F p y v) -
        if v = x p then clip F (J.erase p) x g (rowWrite F p y (x p)) else 0 := by
    by_cases hv : v = x p
    · subst v
      simp [clip,apart_erase F hp,rowWrite]
    simp [clip,apart_erase F hp,rowWrite,hv,Ne.symm hv]
    split_ifs <;> simp_all
  rw [apart_erase F hp,and_iff_right h,
    ← mean_clip_free F p (notMem_erase p J) x y g]
  simp only [mean_eq,he,sum_sub_distrib]
  simp [smul_sub]

variable [Fintype H] [DecidableEq H]

def missing (c : ℝ) (b : P → SieveRow F → Matrix H H ℂ) (J : Finset P)
    (g : SieveRow F → H → ℂ) (p : P) (y x : SieveRow F) : H → ℂ :=
  if x p = y p then 0 else
    -(c / Fintype.card (F p)) •
      (b p y ^ 2 *ᵥ clip F (J.erase p) x g (rowWrite F p y (x p)))

lemma clip_equation (d : SieveRow F → Matrix H H ℂ) (c : ℝ)
    (b : P → SieveRow F → Matrix H H ℂ) (J : Finset P) (x y : SieveRow F)
    (g : SieveRow F → H → ℂ) :
    row F d c b (clip F J x g) y =
      clip F J x (row F d c b g) y +
      (∑ p ∈ J, missing F c b J g p y x) +
      ∑ p ∈ J, if x p = y p then c • (b p y ^ 2 *ᵥ mean F p (clip F J x g) y) else 0 := by
  let R (p : P) := c • (b p y ^ 2 *ᵥ mean F p (clip F J x g) y) -
    if apart F J y x then c • (b p y ^ 2 *ᵥ mean F p g y) else 0
  have hz (p : P) (hp : p ∉ J) : R p = 0 := by
    unfold R
    rw [mean_clip_free F p hp]
    split <;> simp
  have ht : (∑ p, R p) = ∑ p ∈ J, R p :=
    (sum_subset (subset_univ _) (fun p _ hp => hz p hp)).symm
  have h0 : row F d c b (clip F J x g) y = clip F J x (row F d c b g) y + ∑ p, R p := by
    rw [row]
    conv_rhs =>
      lhs
      rw [clip,row]
    unfold R
    rw [sum_sub_distrib]
    by_cases h : apart F J y x
    · simp only [clip,ite_eq_left h,← smul_sum]
      abel
    · simp only [clip,ite_eq_right h,sum_const_zero,← smul_sum,mulVec_zero,
        zero_add,sub_zero]
  rw [h0,ht,add_assoc,← sum_add_distrib]
  apply congrArg (clip F J x (row F d c b g) y + ·)
  refine sum_congr rfl fun p hp => ?_
  unfold R missing
  by_cases he : x p = y p
  · have hd : ¬apart F J y x := fun h => h p hp he
    rw [ite_eq_right hd,ite_eq_left he,ite_eq_left he,sub_zero,zero_add]
  rw [ite_eq_right he,ite_eq_right he,mean_clip_hit F p hp _ _ he]
  rw [mulVec_sub,mulVec_smul,smul_sub,smul_smul,div_eq_mul_inv,
    neg_smul,add_zero]
  split <;> simp [sub_eq_add_neg,add_left_comm,add_comm]

omit [Fintype P] in
lemma matched_col (c : ℝ) (b : P → SieveRow F → Matrix H H ℂ)
    (col : X → SieveRow F) (U : SieveRow F → Matrix H X ℂ)
    (p : P) (y : SieveRow F) (x : X) :
    (matched F c b col U p y).col x = if col x p = y p then
      c • (b p y ^ 2 *ᵥ mean F p (fun w => (U w).col x) y) else 0 := by
  have he : (matchMean F p (fun t => col t p) U y).col x =
      if col x p = y p then mean F p (fun w => (U w).col x) y else 0 := by
    funext i
    simp only [col_apply,matchMean,of_apply]
    split <;> rfl
  rw [matched,Pi.smul_apply,col_smul,Pi.smul_apply,col_mul_eq,he]
  split <;> simp

variable [AddCommGroup Γ] (π : ∀ p, Γ →+ F p)

def shiftCol (U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ)
    (J : Finset P) (β : AddChar Γ ℂ) (x : SieveRow F) (j : H) (y : SieveRow F) : H → ℂ :=
  (U (β + rowShift F π (anchor F J x)) (y - anchor F J x)).col j

def piece (U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ) (J : Finset P)
    (β : AddChar Γ ℂ) (y : SieveRow F) : Matrix H (SieveRow F × H) ℂ :=
  Matrix.of fun i t => clip F J t.1 (shiftCol F π U J β t.1 t.2) y i

def previous (U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ) (J : Finset P)
    (β : AddChar Γ ℂ) (p : P) (y : SieveRow F) : Matrix H (SieveRow F × H) ℂ :=
  Matrix.of fun i t => piece F π U (J.erase p) (β + (t.1 p).compAddMonoidHom (π p))
    (rowWrite F p y 0) i t

def remnant (U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ)
    (c : ℝ) (Φ : P → Small.Symbol Γ H) (J : Finset P) (β : AddChar Γ ℂ) (p : P) :=
  restrictMismatch (fun y : SieveRow F => y p) (fun t : SieveRow F × H => t.1 p)
    (-(c / (Fintype.card (F p):ℝ)) • fun y =>
      masks F π Φ β p y ^ 2 * previous F π U J β p y)

omit [Fintype H] [DecidableEq H] [∀ p, Fintype (F p)] in
lemma piece_apply (U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ) (J : Finset P)
    (β : AddChar Γ ℂ) (y x : SieveRow F) (i j : H) :
    piece F π U J β y i (x,j) = if apart F J y x then
      U (β + rowShift F π (anchor F J x)) (y - anchor F J x) i j else 0 := by
  simp only [piece,clip,shiftCol,of_apply]
  split <;> rfl

omit [Fintype H] [DecidableEq H] [∀ p, Fintype (F p)] in
lemma piece_free (U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ) {J : Finset P}
    (β : AddChar Γ ℂ) {p : P} (hp : p ∉ J) (y x : SieveRow F) (i j : H)
    (v : AddChar (F p) ℂ) :
    piece F π U J β y i (rowWrite F p x v,j) = piece F π U J β y i (x,j) := by
  rw [piece_apply,piece_apply,row_not_used F hp,anchor_free F hp]

lemma remnant_col (U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ)
    (c : ℝ) (Φ : P → Small.Symbol Γ H) {J : Finset P} (β : AddChar Γ ℂ)
    {p : P} (hp : p ∈ J) (x y : SieveRow F) (j : H) :
    (remnant F π U c Φ J β p y).col (x,j) =
      missing F c (masks F π Φ β) J (shiftCol F π U J β x j) p y x := by
  have h0 : (previous F π U J β p y).col (x,j) =
      clip F (J.erase p) x (shiftCol F π U J β x j) (rowWrite F p y (x p)) := by
    change clip F (J.erase p) x
      (shiftCol F π U (J.erase p) (β + (x p).compAddMonoidHom (π p)) x j)
      (rowWrite F p y 0) = _
    unfold clip shiftCol
    rw [apart_change F (notMem_erase _ _),apart_change F (notMem_erase _ _),anchor_sub F hp,
      anchor_shift F π hp,add_comm (rowShift F π (anchor F (J.erase p) x)),← add_assoc]
  rw [missing,← h0,← col_mul_eq]
  funext i
  simp only [col_apply,remnant,restrictMismatch,of_apply,Pi.smul_apply,Matrix.smul_apply]
  split <;> rfl

variable {d : Small.Symbol Γ H} {Φ : P → Small.Symbol Γ H} {a c : ℝ}
  {U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ} {J : Finset P}

lemma piece_support (h : Vacuum F π a d c Φ U) (β : AddChar Γ ℂ)
    (y : SieveRow F) (hy : piece F π U J β y ≠ 0) :
    bill F (J ∪ rowActive F y) ≤ a := by
  by_contra hn
  apply hy
  ext i ⟨x,j⟩
  rw [piece_apply]
  split
  · rename_i hp
    have h0 : U (β + rowShift F π (anchor F J x)) (y-anchor F J x) = 0 := by
      by_contra he
      exact hn (by rw [← anchor_active F hp]; exact h.support _ _ he)
    rw [h0]
    rfl
  · rfl

lemma clipped_zero (h : Vacuum F π a d c Φ U) (hj : J.Nonempty)
    (β : AddChar Γ ℂ) (x y : SieveRow F) (j : H)
    (hy : bill F (J ∪ rowActive F y) ≤ a) :
    clip F J x (system F π d c Φ β (shiftCol F π U J β x j)) y = 0 := by
  rw [clip]
  split
  · rename_i hp
    have hz : y - anchor F J x ≠ 0 := by
      obtain ⟨p,hm⟩ := hj
      intro he
      have hh := congrFun (sub_eq_zero.mp he) p
      rw [anchor_mem F hm] at hh
      exact hp p hm hh.symm
    unfold shiftCol
    rw [translate_system F π d c Φ β (anchor F J x)
        (fun w => (U (β + rowShift F π (anchor F J x)) w).col j),h.equation _ _ (by rwa [anchor_active F hp]),source,ite_eq_right hz]
  · rfl

lemma piece_equation (h : Vacuum F π a d c Φ U) (hj : J.Nonempty)
    (β : AddChar Γ ℂ) (y : SieveRow F) (hy : piece F π U J β y ≠ 0)
    (t : SieveRow F × H) :
    system F π d c Φ β (fun w => (piece F π U J β w).col t) y =
      (∑ p ∈ J, (remnant F π U c Φ J β p y).col t) +
      ∑ p ∈ J, (matched F c (masks F π Φ β) Prod.fst (piece F π U J β) p y).col t := by
  rcases t with ⟨x,j⟩
  have he := clip_equation F (prof F π d β) c (masks F π Φ β) J x y (shiftCol F π U J β x j)
  have hz := clipped_zero F π h hj β x y j (piece_support F π h β y hy)
  unfold system at hz
  rw [hz,zero_add] at he
  refine he.trans (congrArg₂ (· + ·) ?_ ?_)
  · exact sum_congr rfl fun p hp => (remnant_col F π U c Φ β hp x y j).symm
  exact sum_congr rfl fun p _ => (matched_col F c (masks F π Φ β)
    Prod.fst (piece F π U J β) p y (x,j)).symm

structure Estimate (a c : ℝ) (r : P → ℝ) (ε t D : ℝ) : Prop where
  penalty : 0 ≤ c
  bias : ∀ p, 0 ≤ r p
  cap : ∀ p, r p ≤ 1
  nonneg : 0 ≤ ε
  skew : ∀ p, 1 ≤ ε^2 * Fintype.card (F p) * r p ^ 2
  size : ∀ p, 1 ≤ (Fintype.card (F p):ℝ) * r p ^ 2
  small : ∀ J ∈ chargeSet F a, c * J.card * ε ≤ 1/4
  pos : 0 < t
  young : ∀ J ∈ chargeSet F a, 12 * J.card * t ≤ 1
  rate : ∀ J ∈ chargeSet F a, J.card * D ≤ t^3/4
  loss : ∀ p, c^4 ≤ D * Fintype.card (F p)

structure Admissible (a : ℝ) (d : Small.Symbol Γ H) (c : ℝ)
    (Φ : P → Small.Symbol Γ H) : Prop where
  fixed : Fixed F π Φ
  mask : ∀ p ξ, 0 ≤ Φ p ξ ∧ Φ p ξ ≤ 1
  lower : ∀ β, rowBound F a (prof F π d β) c (masks F π Φ β)

open scoped ComplexOrder in
theorem piece_estimate (h : Vacuum F π a d c Φ U) (hj : J.Nonempty)
    (hJ : J ∈ chargeSet F a) (β : AddChar Γ ℂ)
    {r : P → ℝ} {ε t D : ℝ} (s : Estimate F a c r ε t D) (m : Admissible F π a d c Φ) :
    t^3/4 * energy (rowWeight F r J) (piece F π U J β) ≤
      ∑ p ∈ J, energy (rowWeight F r J) (remnant F π U c Φ J β p) := by
  refine matrix_estimate F s.penalty (masks_fixed F π m.fixed β)
    (fun p y => (Matrix.nonneg_iff_posSemidef.mp (m.mask p _).1).isHermitian)
    (fun p y => norm_contract (m.mask p _))
    s.bias s.cap s.nonneg s.skew s.size (s.small J hJ) s.pos.le (s.young J hJ)
    (s.rate J hJ) (fun p _ => s.loss p) (m.lower β) _ Prod.fst _ ?_
    (piece_equation F π h hj β)
  exact fun y hy => (bill_mono F subset_union_right).trans (piece_support F π h β y hy)


end
end Quartic7.Fock

end

section

/-!
A matrix-valued dispersion bound. A constant Fourier coefficient is
controlled by the mean of the fourth power of the left multiplier. The
nonconstant coefficients use the scalar Parseval identities of
Seven.Part006 (@zhengjieji, Apache-2.0).
-/
namespace Quartic7.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

variable {I P X H Γ : Type*} [AddCommGroup Γ] [Fintype Γ]

lemma mat_average [Fintype I] [Nonempty I] (f : I → Matrix H X ℂ) :
    (𝔼 i, f i) = (Fintype.card I:ℝ)⁻¹ • ∑ i, f i := by
  rw [← Fintype.card_smul_expect f,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity)]

variable [Fintype H] [Fintype X]

def mass (g : Small.Symbol Γ H) := ∑ β, hs (g β)

def centered (g : Small.Symbol Γ H) : Small.Symbol Γ H := fun β => g β - 𝔼 ξ, g ξ

def oscillation [Fintype I] (δ : I → AddChar Γ ℂ) (g : Small.Symbol Γ H) :=
  ∑ i, ∑ β, hs (g (β + δ i) - g β)

lemma mass_nn (g : Small.Symbol Γ H) : 0 ≤ mass g :=
  sum_nonneg fun _ _ => hs_nn _

lemma mass_mean (g : Small.Symbol Γ H) :
    (Fintype.card (AddChar Γ ℂ):ℝ) * hs (𝔼 β, g β) ≤ mass g := by
  rw [mat_average,hs_smul]
  have ht := hs_sum univ g
  rw [card_univ] at ht
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) (Nat.cast_nonneg _))
  unfold mass
  exact le_of_eq (by field_simp)

lemma mass_centered (g : Small.Symbol Γ H) : mass (centered g) ≤ 4 * mass g := by
  apply le_trans (sum_le_sum (s := univ) fun β _ => hs_sub (g β) (𝔼 ξ, g ξ))
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  have hv := mass_mean g
  unfold mass at hv ⊢
  linarith only [hv]

omit [Fintype H] in
lemma centered_sum (g : Small.Symbol Γ H) : ∑ β, centered g β = 0 := by
  unfold centered
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_smul_expect,sub_self]

lemma centered_oscillation [Fintype I] (δ : I → AddChar Γ ℂ) (g : Small.Symbol Γ H) :
    oscillation δ (centered g) = oscillation δ g := by
  simp only [oscillation,centered,sub_sub_sub_cancel_right]

section Constant
variable [DecidableEq H] {A : Small.Symbol Γ H} {μ : ℝ}

lemma fourth_mass_vec (h : ∀ β, (A β).IsHermitian)
    (hm : ‖𝔼 β, A β ^ 4‖ ≤ μ) (x : H → ℂ) :
    (∑ β, vecSq (A β ^ 2 *ᵥ x)) ≤ (Fintype.card (AddChar Γ ℂ):ℝ) * (μ * vecSq x) := by
  have ht := (mul_quad_le (𝔼 β, A β ^ 4) x).trans (mul_le_mul_of_nonneg_right hm (vecSq_nn x))
  rw [mat_average,smul_mulVec,sum_mulVec,dotProduct_smul,dotProduct_sum,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.re_sum,inv_mul_le_iff₀ (by positivity)] at ht
  simpa only [mul_four_norm (h _)] using ht

lemma fourth_mass (h : ∀ β, (A β).IsHermitian) (hm : ‖𝔼 β, A β ^ 4‖ ≤ μ)
    (C : Matrix H X ℂ) (χ : AddChar Γ ℂ) :
    (∑ β, hs (A (β + χ)^2 * C)) ≤
      μ * ((Fintype.card (AddChar Γ ℂ):ℝ) * hs C) := by
  rw [show (∑ β, hs (A (β+χ)^2 * C)) = ∑ β, hs (A β^2 * C) from
    Equiv.sum_comp (Equiv.addRight χ) (fun β => hs (A β^2 * C))]
  unfold hs
  rw [sum_comm]
  refine (sum_le_sum fun j _ => fourth_mass_vec h hm (C.col j)).trans_eq ?_
  rw [← mul_sum,← mul_sum,mul_left_comm]

end Constant

variable (F : P → Type*) [∀ p, AddCommGroup (F p)] (π : ∀ p, Γ →+ F p)
  [∀ p, Fintype (F p)]

def line (p : P) (g : Small.Symbol Γ H) (β : AddChar Γ ℂ) : Matrix H H ℂ :=
  (Fintype.card (F p):ℝ)⁻¹ •
    ∑ χ : AddChar (F p) ℂ, g (β + χ.compAddMonoidHom (π p))

omit [Fintype H] in
lemma line_centered (p : P) (g : Small.Symbol Γ H) (β : AddChar Γ ℂ) :
    line F π p g β = (𝔼 ξ, g ξ) + line F π p (centered g) β := by
  unfold line centered
  rw [sum_sub_distrib,sum_const,card_univ,AddChar.card_eq,
    smul_sub,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ (by positivity),add_sub_cancel]

omit [Fintype H] [Fintype Γ] in
lemma line_re (p : P) (g : Small.Symbol Γ H) (β : AddChar Γ ℂ) (i j : H) :
    (line F π p g β i j).re = shiftSum F π p (fun ξ => (g ξ i j).re) β := by
  simp only [line,shiftSum,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.re_sum]

omit [Fintype H] [Fintype Γ] in
lemma line_im (p : P) (g : Small.Symbol Γ H) (β : AddChar Γ ℂ) (i j : H) :
    (line F π p g β i j).im = shiftSum F π p (fun ξ => (g ξ i j).im) β := by
  simp only [line,shiftSum,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,
    Complex.im_ofReal_mul,Complex.im_sum]

def budget (μ : ℝ) (p : P) (g : Small.Symbol Γ H) :=
  2 * (μ * mass g + mass (line F π p (centered g)))

lemma budget_nn {μ : ℝ} (hμ : 0 ≤ μ) (p : P) (g : Small.Symbol Γ H) :
    0 ≤ budget F π μ p g :=
  mul_nonneg zero_le_two (add_nonneg (mul_nonneg hμ (mass_nn _)) (mass_nn _))

open scoped ComplexOrder in
lemma line_price [DecidableEq H] {A : Small.Symbol Γ H} {μ : ℝ}
    (h : ∀ β, 0 ≤ A β ∧ A β ≤ 1) (hm : ‖𝔼 β, A β ^ 4‖ ≤ μ)
    (hμ : 0 ≤ μ) (p : P) (g : Small.Symbol Γ H) (χ ψ : AddChar Γ ℂ) :
    (∑ β, hs (A (β + χ)^2 * line F π p g β * (A (β + ψ)^2)ᴴ)) ≤ budget F π μ p g := by
  have ht (β : AddChar Γ ℂ) :
      hs (A (β + χ)^2 * line F π p g β * (A (β + ψ)^2)ᴴ) ≤
      2 * (hs (A (β+χ)^2 * (𝔼 ξ, g ξ)) + hs (line F π p (centered g) β)) := by
    apply (hs_contract_right _ (by rw [l2_opNorm_conjTranspose]; exact norm_contract_sq (h _))).trans
    rw [line_centered,Matrix.mul_add]
    exact (hs_add _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hs_contract_left (norm_contract_sq (h _)) _)) zero_le_two)
  apply (sum_le_sum fun β _ => ht β).trans
  rw [← mul_sum,sum_add_distrib]
  have hc := fourth_mass (fun β => (Matrix.nonneg_iff_posSemidef.mp (h β).1).isHermitian)
    hm (𝔼 ξ, g ξ) χ
  exact mul_le_mul_of_nonneg_left
    (add_le_add (hc.trans (mul_le_mul_of_nonneg_left (mass_mean g) hμ)) le_rfl) zero_le_two

variable [Fintype P] [Fintype I] {q : P → ℝ} {δ : I → AddChar Γ ℂ} {A B : ℝ}

lemma scalar_zero_mode
    (hd : ∀ x ≠ 0, dispersionWeight F π q x ≤ A + B * diffSize δ x)
    (g : AddChar Γ ℂ → ℝ) (hg : ∑ β, g β = 0) :
    (∑ p, q p * ∑ β, shiftSum F π p g β ^ 2) ≤
      A * (∑ β, g β ^ 2) + B * diffEnergy δ g := by
  have hp (x : Γ) : dispersionWeight F π q x * ‖dualSum g x‖^2 ≤
      A * ‖dualSum g x‖^2 + B * (diffSize δ x * ‖dualSum g x‖^2) := by
    by_cases h : x = 0
    · subst x
      have hv : dualSum g 0 = 0 := by
        simp [dualSum,← Complex.ofReal_sum,hg]
      simp [hv]
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (hd _ h) (sq_nonneg _)
  have ht := sum_le_sum (s := univ) fun x _ => hp x
  rw [sum_add_distrib,← mul_sum,← mul_sum,dual_parseval,← diff_parseval] at ht
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card Γ)
  rw [averaged_parseval]
  exact ht.trans_eq (by ring)

omit [Fintype H] in
lemma complex_zero_mode
    (hd : ∀ x ≠ 0, dispersionWeight F π q x ≤ A + B * diffSize δ x)
    (g : Small.Symbol Γ H) (hg : ∑ β, g β = 0) (i j : H) :
    (∑ p, q p * ∑ β, ‖line F π p g β i j‖^2) ≤
      A * (∑ β, ‖g β i j‖^2) + B * ∑ k, ∑ β, ‖(g (β + δ k) - g β) i j‖^2 := by
  have he : ∑ β, g β i j = 0 := by rw [← Matrix.sum_apply,hg]; rfl
  have hu := scalar_zero_mode F π hd (fun β => (g β i j).re)
    (by rw [← Complex.re_sum,he]; rfl)
  have hv := scalar_zero_mode F π hd (fun β => (g β i j).im)
    (by rw [← Complex.im_sum,he]; rfl)
  have hh (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by rw [Complex.sq_norm,Complex.normSq_apply,sq,sq]
  simp only [hh, line_re, line_im, Matrix.sub_apply,Complex.sub_re,Complex.sub_im,
    sum_add_distrib,mul_add]
  unfold diffEnergy at hu hv
  linarith only [hu,hv]

lemma mass_entries (g : Small.Symbol Γ H) : mass g = ∑ i, ∑ j, ∑ β, ‖g β i j‖^2 := by
  simp only [mass,hs_eq]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma oscillation_entries (δ : I → AddChar Γ ℂ) (g : Small.Symbol Γ H) :
    oscillation δ g = ∑ i, ∑ j, ∑ k, ∑ β, ‖(g (β + δ k) - g β) i j‖^2 := by
  simp only [oscillation,hs_eq]
  simp only [← Fintype.sum_prod_type' (α₁ := I) (α₂ := AddChar Γ ℂ),
    ← Fintype.sum_prod_type' (α₁ := H) (α₂ := H)]
  exact sum_comm

lemma matrix_zero_mode
    (hd : ∀ x ≠ 0, dispersionWeight F π q x ≤ A + B * diffSize δ x)
    (g : Small.Symbol Γ H) (hg : ∑ β, g β = 0) :
    (∑ p, q p * mass (line F π p g)) ≤ A * mass g + B * oscillation δ g := by
  simp only [mass_entries,oscillation_entries]
  simp only [mul_sum, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simpa only [mul_sum,← sum_add_distrib] using complex_zero_mode F π hd g hg i j

theorem budget_sum {μ C : ℝ} (hμ : 0 ≤ μ) (ha : 0 ≤ A) (hC : ∑ p, q p ≤ C)
    (hd : ∀ x ≠ 0, dispersionWeight F π q x ≤ A + B * diffSize δ x)
    (g : Small.Symbol Γ H) :
    (∑ p, q p * budget F π μ p g) ≤
      2 * (C * μ + 4*A) * mass g + 2*B * oscillation δ g := by
  have hc := matrix_zero_mode F π hd (centered g) (centered_sum g)
  rw [centered_oscillation] at hc
  have hh := hc.trans (add_le_add (mul_le_mul_of_nonneg_left (mass_centered g) ha) le_rfl)
  have hm := mul_le_mul_of_nonneg_right hC (mul_nonneg hμ (mass_nn g))
  simp only [budget,mul_left_comm (q _) 2,← mul_sum,mul_add,sum_add_distrib]
  simp only [← sum_mul]
  linarith only [hh,hm]


end
end Quartic7.Fock

end

section

/-!
Re-indexing the cost of the omitted columns. The joint weights are
those of Seven.Part005 (@zhengjieji, Apache-2.0). The budget keeps a
matrix-valued constant term and a zero-mean difference separately.
-/
namespace Quartic7.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

variable {P H Γ X I : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  (π : ∀ p, Γ →+ F p) [Fintype P] [∀ p, Fintype (F p)]

lemma column_pass (p : P) (g : SieveRow F → ℂ) :
    ∑ x, g x = (Fintype.card (F p):ℝ)⁻¹ • ∑ v, ∑ x, g (rowWrite F p x v) := by
  apply Complex.ext
  · simp only [Complex.real_smul,Complex.re_ofReal_mul,Complex.re_sum]
    exact column_average F p (fun x => (g x).re)
  simp only [Complex.real_smul,Complex.im_ofReal_mul,Complex.im_sum]
  exact column_average F p (fun x => (g x).im)

variable [Fintype H] (U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ)

def pair (J : Finset P) (y z : SieveRow F) (β : AddChar Γ ℂ) :=
  piece F π U J β y * (piece F π U J β z)ᴴ

lemma previous_gram (J : Finset P) (p : P) (y z : SieveRow F) (β : AddChar Γ ℂ) :
    previous F π U J β p y * (previous F π U J β p z)ᴴ =
      line F π p (pair F π U (J.erase p) (rowWrite F p y 0) (rowWrite F p z 0)) β := by
  apply Matrix.ext
  intro i j
  simp only [line,Matrix.smul_apply,Matrix.sum_apply,pair,Matrix.mul_apply,
    Fintype.sum_prod_type,conjTranspose_apply]
  rw [column_pass F p]
  simp only [previous,of_apply,(row_coordinate F p).read,
    piece_free F π U _ (notMem_erase p J)]

variable [Fintype Γ]

def total (r : P → ℝ) (J : Finset P) :=
  ∑ β, energy (rowWeight F r J) (piece F π U J β)

def expense (r : P → ℝ) (J : Finset P) (μ : ℝ) (p : P) :=
  16 * ∑ y, ∑ z, rowWeight F r J y z * budget F π μ p (pair F π U J y z)

def motion [Fintype I] (r : P → ℝ) (J : Finset P) (δ : I → AddChar Γ ℂ) :=
  ∑ y, ∑ z, rowWeight F r J y z * oscillation δ (pair F π U J y z)

lemma total_nn (r : P → ℝ) (J : Finset P) : 0 ≤ total F π U r J :=
  sum_nonneg fun _ _ => energy_nn (fun _ _ => sq_nonneg _) _

lemma expense_nn (r : P → ℝ) (J : Finset P) {μ : ℝ} (hμ : 0 ≤ μ) (p : P) :
    0 ≤ expense F π U r J μ p :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (sq_nonneg _) (budget_nn F π hμ _ _))

lemma expand_energy [Fintype X] (w : SieveRow F → SieveRow F → ℝ)
    (G : AddChar Γ ℂ → SieveRow F → Matrix H X ℂ) :
    (∑ β, energy w (G β)) =
      ∑ y, ∑ z, w y z * ∑ β, hs (G β y * (G β z)ᴴ) := by
  unfold energy
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm

lemma expand_total (r : P → ℝ) (J : Finset P) : total F π U r J =
    ∑ y, ∑ z, rowWeight F r J y z * mass (pair F π U J y z) :=
  expand_energy F _ (piece F π U J)

variable [DecidableEq H]

lemma previous_cost (r : P → ℝ) {Φ : P → Small.Symbol Γ H}
    (hm : ∀ p ξ, 0 ≤ Φ p ξ ∧ Φ p ξ ≤ 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (ht : ∀ p, ‖𝔼 ξ, Φ p ξ ^ 4‖ ≤ μ)
    {J : Finset P} {p : P} (hp : p ∈ J) :
    (∑ β, energy (rowWeight F r J)
      (fun y => masks F π Φ β p y ^ 2 * previous F π U J β p y)) ≤
      linkMass (Fintype.card (F p)) (r p ^ 2) *
        ∑ y, ∑ z, rowWeight F r (J.erase p) y z *
          budget F π μ p (pair F π U (J.erase p) y z) := by
  let I := J.erase p
  have hi : p ∉ I := notMem_erase p J
  let g (y z) := budget F π μ p (pair F π U I y z)
  have hg (y z) : 0 ≤ rowWeight F r I y z * g y z :=
    mul_nonneg (sq_nonneg _) (budget_nn F π hμ _ _)
  have hh := (row_coordinate F p).link_relax 0 (sq_nonneg (r p)) _
    (row_weight_free F hi r) g hg
  have he : rowWeight F r J =
      Coordinate.link (fun x => x p) (r p ^ 2) (rowWeight F r I) := by
    rw [← row_weight_insert F hi,show insert p I = J from insert_erase hp]
  rw [AddChar.card_eq,← he] at hh
  apply le_trans _ hh
  rw [expand_energy]
  refine sum_le_sum fun y _ => sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  simp only [conjTranspose_mul,← Matrix.mul_assoc,
    Matrix.mul_assoc (masks F π Φ _ _ _ ^ 2) (previous F π U _ _ _ _)
      (previous F π U _ _ _ _)ᴴ, previous_gram]
  exact line_price F π (hm p) (ht p) hμ p
    (pair F π U I (rowWrite F p y 0) (rowWrite F p z 0)) (rowShift F π y) (rowShift F π z)

lemma remnant_cost (c : ℝ) {r : P → ℝ} (hr : ∀ p, 0 ≤ r p) (hr' : ∀ p, r p ≤ 1)
    {Φ : P → Small.Symbol Γ H} (hm : ∀ p ξ, 0 ≤ Φ p ξ ∧ Φ p ξ ≤ 1)
    {μ : ℝ} (hμ : 0 ≤ μ) (ht : ∀ p, ‖𝔼 ξ, Φ p ξ ^ 4‖ ≤ μ)
    {J : Finset P} {p : P} (hp : p ∈ J) :
    (∑ β, energy (rowWeight F r J) (remnant F π U c Φ J β p)) ≤
      sourceFactor F r c p * expense F π U r (J.erase p) μ p := by
  have hw := row_weight_psd F hr hr' J
  have hh (β : AddChar Γ ℂ) := energy_mismatch hw (fun y : SieveRow F => y p)
    (fun t : SieveRow F × H => t.1 p)
    (-(c / (Fintype.card (F p):ℝ)) • fun y =>
      masks F π Φ β p y ^ 2 * previous F π U J β p y)
  apply (sum_le_sum fun β _ => hh β).trans
  simp only [energy_factor,← mul_sum]
  rw [sourceFactor,expense]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (previous_cost F π U r hm hμ ht hp) (by positivity))
    (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)

section Sum
variable [Fintype I] {q : P → ℝ} {δ : I → AddChar Γ ℂ} {A B C μ : ℝ}

omit [DecidableEq H] in
lemma expense_sum (r : P → ℝ) (J : Finset P) (hμ : 0 ≤ μ)
    (ha : 0 ≤ A) (hC : ∑ p, q p ≤ C)
    (hd : ∀ x ≠ 0, dispersionWeight F π q x ≤ A + B * diffSize δ x) :
    (∑ p, q p * expense F π U r J μ p) ≤
      32 * (C * μ + 4*A) * total F π U r J + 32 * B * motion F π U r J δ := by
  rw [expand_total,motion]
  unfold expense
  have hh (y z) := mul_le_mul_of_nonneg_left
    (budget_sum F π hμ ha hC hd (pair F π U J y z))
    (show 0 ≤ 16 * rowWeight F r J y z from mul_nonneg (by norm_num) (sq_nonneg _))
  simp only [mul_sum,← sum_add_distrib]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  have he (p) : q p * (16 * (rowWeight F r J y z * budget F π μ p (pair F π U J y z))) =
      (16 * rowWeight F r J y z) * (q p * budget F π μ p (pair F π U J y z)) := by ring
  simp only [he,← mul_sum]
  exact (hh y z).trans_eq (by ring)

end Sum

variable {d : Small.Symbol Γ H} {Φ : P → Small.Symbol Γ H} {a c : ℝ}
  {r : P → ℝ} {ε t D μ : ℝ} {U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ}

theorem total_step (h : Vacuum F π a d c Φ U) (s : Estimate F a c r ε t D)
    (m : Admissible F π a d c Φ) (hμ : 0 ≤ μ) (ht : ∀ p, ‖𝔼 ξ, Φ p ξ ^ 4‖ ≤ μ)
    {J : Finset P} (hJ : J ∈ chargeSet F a) (hj : J.Nonempty) :
    t^3/4 * total F π U r J ≤
      ∑ p ∈ J, sourceFactor F r c p * expense F π U r (J.erase p) μ p := by
  unfold total
  rw [mul_sum]
  apply (sum_le_sum fun β _ => piece_estimate F π h hj hJ β s m).trans
  rw [sum_comm]
  exact sum_le_sum fun p hp => remnant_cost F π U c s.bias s.cap m.mask hμ ht hp

theorem total_sum (ha : 0 ≤ a) (h : Vacuum F π a d c Φ U) (s : Estimate F a c r ε t D)
    (m : Admissible F π a d c Φ) (hμ : 0 ≤ μ) (ht : ∀ p, ‖𝔼 ξ, Φ p ξ ^ 4‖ ≤ μ)
    {w : P → ℝ} (hw : ∀ p, 0 ≤ w p) (B : ℝ)
    (hs : ∀ J ∈ chargeSet F a, (∑ p, sourcePrice F r w c p * expense F π U r J μ p) ≤
      t^3/4/2 * total F π U r J + t^3/4/2 * B) :
    (∑ J ∈ chargeSet F a, (∏ p ∈ J, w p) * total F π U r J) ≤
      2 * total F π U r ∅ + (∑ J ∈ chargeSet F a, ∏ p ∈ J, w p) * B := by
  let g (J : Finset P) (p : P) :=
    (∏ j ∈ J, w j) * (sourcePrice F r w c p * expense F π U r J μ p)
  have hn (J : Finset P) : 0 ≤ ∏ j ∈ J, w j := prod_nonneg (fun j _ => hw j)
  have hg (J p) : 0 ≤ g J p := mul_nonneg (hn _) (mul_nonneg
    (mul_nonneg (hw _) (sourceFactor_nonneg F _ _ _)) (expense_nn F π _ _ _ hμ _))
  have h0 : ∅ ∈ chargeSet F a := by simpa [mem_chargeSet,bill] using ha
  have head (J) (hJ : J ∈ chargeSet F a) (p) (_ : p ∈ J) : J.erase p ∈ chargeSet F a :=
    (mem_chargeSet F _ _).mpr ((bill_mono F (erase_subset _ _)).trans
      ((mem_chargeSet F _ _).mp hJ))
  have hh := s.pos
  rw [sum_mul]
  refine le_trans (sum_recur (chargeSet F a) h0 head
    (fun J => (∏ p ∈ J, w p) * total F π U r J)
    g hg (by positivity : 0 < t^3/4) (fun I => (∏ p ∈ I, w p) * B) ?_ ?_) (by simp)
  · intro J hJ hj
    rw [mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (total_step F π h s m hμ ht hJ hj) (hn J)).trans_eq
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    unfold g sourcePrice
    rw [← mul_prod_erase J w hp]
    ring
  · intro J hJ
    unfold g
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (hs J hJ) (hn J)).trans_eq (by ring)


end
end Quartic7.Fock

end

section

/-!
The translated sections inherit the energy and first-difference
estimates of the vacuum. The only counting factors in these estimates
are the numbers of columns before normalization.
-/
namespace Quartic7.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

variable {Y X H Γ P I : Type*} [Fintype H]

section Flat
variable [Fintype X] [Fintype Y]

lemma gram_product (G V : Y → Matrix H X ℂ) :
    (∑ y, ∑ z, hs (G y * (V z)ᴴ)) ≤
      (∑ y, hs (G y)) * (∑ z, hs (V z)) := by
  rw [sum_mul]
  refine sum_le_sum fun _ _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun _ _ => hs_mul_adj _ _

lemma gram_sub (G V : Y → Matrix H X ℂ) {B K : ℝ}
    (hg : ∑ y, hs (G y) ≤ B) (hv : ∑ y, hs (V y) ≤ B)
    (hd : ∑ y, hs ((G-V) y) ≤ K) :
    (∑ y, ∑ z, hs (G y*(G z)ᴴ - V y*(V z)ᴴ)) ≤ 4 * B * K := by
  have hn (U : Y → Matrix H X ℂ) : 0 ≤ ∑ y, hs (U y) :=
    sum_nonneg fun _ _ => hs_nn _
  have hg' := (gram_product (G-V) G).trans (mul_le_mul hd hg (hn G) ((hn _).trans hd))
  have hv' := (gram_product V (G-V)).trans (mul_le_mul hv hd (hn _) ((hn _).trans hv))
  have he (y z) : G y*(G z)ᴴ - V y*(V z)ᴴ =
      (G-V) y*(G z)ᴴ + V y*((G-V) z)ᴴ := by
    rw [Pi.sub_apply,Pi.sub_apply,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub]
    abel
  simp_rw [he]
  apply (sum_le_sum fun y _ => sum_le_sum fun z _ =>
    hs_add ((G-V) y*(G z)ᴴ) (V y*((G-V) z)ᴴ)).trans
  simp only [← mul_sum,sum_add_distrib]
  linarith only [hg',hv']

end Flat

variable [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  (π : ∀ p, Γ →+ F p) [Fintype P] [∀ p, Fintype (F p)]

omit [Fintype H] [∀ p, Fintype (F p)] in
lemma piece_sub (U V : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ)
    (J : Finset P) (β : AddChar Γ ℂ) :
    piece F π (U - V) J β = piece F π U J β - piece F π V J β := by
  funext y
  apply Matrix.ext
  rintro i ⟨x,j⟩
  simp only [Pi.sub_apply, Matrix.sub_apply,piece_apply]
  split <;> simp

variable (U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ)

omit [Fintype H] [∀ p, Fintype (F p)] in
lemma piece_add_shift (J : Finset P) (β χ : AddChar Γ ℂ) :
    piece F π (fun ξ => U (ξ+χ)) J β = piece F π U J (β + χ) := by
  funext y
  apply Matrix.ext
  rintro i ⟨x,j⟩
  simp only [piece_apply,add_right_comm β χ]

lemma piece_hs (J : Finset P) (β : AddChar Γ ℂ) (y : SieveRow F) :
    hs (piece F π U J β y) = ∑ x, if apart F J y x then
      hs (U (β + rowShift F π (anchor F J x)) (y - anchor F J x)) else 0 := by
  rw [hs,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : apart F J y x
  · simp only [vecSq,col_apply,piece_apply,ite_eq_left h,hs]
  simp only [vecSq,col_apply,piece_apply,ite_eq_right h,norm_zero,
    zero_pow (by decide : 2 ≠ 0),sum_const_zero]

lemma piece_mass {B : ℝ} (h : ∀ β, ∑ y, hs (U β y) ≤ B)
    (J : Finset P) (β : AddChar Γ ℂ) :
    (∑ y, hs (piece F π U J β y)) ≤ Fintype.card (SieveRow F) * B := by
  simp_rw [piece_hs]
  rw [sum_comm]
  apply le_trans _ (show (∑ _ : SieveRow F, B) ≤ Fintype.card (SieveRow F) * B by simp)
  refine sum_le_sum fun x _ => ?_
  let ξ := β + rowShift F π (anchor F J x)
  have he : (∑ y, hs (U ξ (y - anchor F J x))) = ∑ y, hs (U ξ y) :=
    Equiv.sum_comp (Equiv.subRight (anchor F J x)) (fun y => hs (U ξ y))
  refine le_trans ?_ (he.trans_le (h _))
  exact sum_le_sum fun y _ => by split <;> first | exact le_rfl | exact hs_nn _

variable [Fintype Γ] [DecidableEq H]
  {d : Small.Symbol Γ H} {Φ : P → Small.Symbol Γ H} {a c : ℝ}
  {r : P → ℝ} {ε t D μ : ℝ} {U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ}

def scaleHS (H Γ : Type*) [AddCommGroup Γ] [Fintype Γ] [Fintype H] : ℝ :=
  (Fintype.card H:ℝ)^2 * gramScale (Γ := Γ) F

omit [DecidableEq H] in
lemma scaleHS_nn : 0 ≤ scaleHS F H Γ := by unfold scaleHS gramScale; positivity

lemma total_norm (h : Vacuum F π a d c Φ U) (m : Admissible F π a d c Φ)
    (hr : ∀ p, 0 ≤ r p) (hr' : ∀ p, r p ≤ 1) (J : Finset P) :
    total F π U r J ≤ 16 * scaleHS F H Γ := by
  have he (β : AddChar Γ ℂ) : energy (rowWeight F r J) (piece F π U J β) ≤
      (Fintype.card (SieveRow F) * (4 * (Fintype.card H:ℝ)))^2 := by
    have hu := piece_mass F π U (fun ξ => h.energy F π ξ (m.lower ξ)) J β
    rw [sq]
    apply le_trans _ ((gram_product _ _).trans
      (mul_le_mul hu hu (sum_nonneg fun _ _ => hs_nn _) (by positivity)))
    exact sum_le_sum fun y _ => sum_le_sum fun z _ =>
      mul_le_of_le_one_left (hs_nn _) (rowWeight_le F hr hr' _ _ _)
  unfold total
  apply (sum_le_sum fun β _ => he β).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul,AddChar.card_eq,scaleHS,gramScale]
  ring

variable [Fintype I] {δ : I → AddChar Γ ℂ} {L M : ℝ}

structure Regular (d : Small.Symbol Γ H) (Φ : P → Small.Symbol Γ H)
    (δ : I → AddChar Γ ℂ) (L M : ℝ) : Prop where
  target : ∀ β i, ‖d (β + δ i) - d β‖ ≤ L
  penalty : ∀ p β i, ‖Φ p (β + δ i) ^ 2 - Φ p β ^ 2‖ ≤ M

def motionCost (P I : Type*) [Fintype P] [Fintype I] (c L M : ℝ) :=
  512 * (Fintype.card I:ℝ) *
    (L^2 + c^2 * (Fintype.card P:ℝ)^2 * M^2)

omit [Fintype Γ] [Fintype I] in
lemma pair_shift (h : Vacuum F π a d c Φ U) (m : Admissible F π a d c Φ)
    (k : Regular d Φ δ L M) (J : Finset P) (i : I) (β : AddChar Γ ℂ) :
    (∑ y, ∑ z, hs (pair F π U J y z (β + δ i) - pair F π U J y z β)) ≤
      512 * (Fintype.card (SieveRow F):ℝ)^2 * (Fintype.card H:ℝ)^2 *
        (L^2 + c^2 * (Fintype.card P:ℝ)^2 * M^2) := by
  have hx (ξ) := piece_mass F π U (fun β => h.energy F π β (m.lower β)) J ξ
  have hd (ξ) : (∑ y, hs (U (ξ + δ i) y - U ξ y)) ≤
      32 * (L^2 + c^2 * (Fintype.card P:ℝ)^2 * M^2) * Fintype.card H := by
    apply h.difference F π ξ (ξ+δ i) m.lower
    · intro y
      rw [prof,prof,add_right_comm]
      exact k.target _ _
    intro p y
    simp only [masks,prof,add_right_comm ξ (δ i)]
    exact k.penalty _ _ _
  have hz := piece_mass F π ((fun ξ => U (ξ + δ i)) - U) hd J β
  rw [piece_sub,piece_add_shift] at hz
  exact (gram_sub _ _ (hx (β+δ i)) (hx β) hz).trans_eq (by ring)

lemma motion_norm (h : Vacuum F π a d c Φ U) (m : Admissible F π a d c Φ)
    (hr : ∀ p, 0 ≤ r p) (hr' : ∀ p, r p ≤ 1)
    (k : Regular d Φ δ L M) (J : Finset P) :
    motion F π U r J δ ≤ motionCost P I c L M * scaleHS F H Γ := by
  unfold motion
  have hn y z : 0 ≤ oscillation δ (pair F π U J y z) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => hs_nn _
  apply (sum_le_sum fun y _ => sum_le_sum fun z _ =>
    mul_le_of_le_one_left (hn y z) (rowWeight_le F hr hr' J y z)).trans
  unfold oscillation
  rw [← Fintype.sum_prod_type']
  simp only [← Fintype.sum_prod_type' (α₁ := I) (α₂ := AddChar Γ ℂ)]
  rw [sum_comm]
  simp only [Fintype.sum_prod_type]
  apply (sum_le_sum fun i _ => sum_le_sum fun β _ => pair_shift F π h m k J i β).trans_eq
  simp only [sum_const,card_univ,nsmul_eq_mul,AddChar.card_eq,motionCost,scaleHS,gramScale]
  ring

structure Fees (q : P → ℝ) (δ : I → AddChar Γ ℂ)
    (A B C μ t : ℝ) : Prop where
  rare : 0 ≤ μ
  low : 0 ≤ A
  high : 0 ≤ B
  total : ∑ p, q p ≤ C
  spread : ∀ x ≠ 0, dispersionWeight F π q x ≤ A + B * diffSize δ x
  absorb : 32 * (C * μ + 4*A) ≤ t^3/4/2

theorem total_control (ha : 0 ≤ a) (h : Vacuum F π a d c Φ U) (s : Estimate F a c r ε t D)
    (m : Admissible F π a d c Φ) (k : Regular d Φ δ L M)
    {A B C V : ℝ} {w : P → ℝ} (hw : ∀ p, 0 ≤ w p)
    (f : Fees F π (sourcePrice F r w c) δ A B C μ t)
    (ht : ∀ p, ‖𝔼 ξ, Φ p ξ ^ 4‖ ≤ μ)
    (hv : 32 * B * motionCost P I c L M ≤ t^3/4/2 * V)
    (hp : (∑ J ∈ chargeSet F a, ∏ p ∈ J, w p) * V ≤ 1) :
    (∑ J ∈ chargeSet F a, (∏ p ∈ J, w p) * total F π U r J) ≤
      33 * scaleHS F H Γ := by
  have hn := scaleHS_nn (F := F) (H := H) (Γ := Γ)
  apply le_trans (total_sum F π ha h s m f.rare ht hw (V * scaleHS F H Γ) ?_)
  · rw [← mul_assoc _ V]
    have hz := mul_le_mul_of_nonneg_right hp hn
    have he := total_norm F π h m s.bias s.cap ∅
    linarith only [hz,he]
  intro J _
  apply (expense_sum F π U r J f.rare f.low f.total f.spread).trans
  apply add_le_add (mul_le_mul_of_nonneg_right f.absorb (total_nn F π U r J))
  apply (mul_le_mul_of_nonneg_left (motion_norm F π h m s.bias s.cap k J)
    (mul_nonneg (by norm_num) f.high)).trans
  rw [← mul_assoc,← mul_assoc _ V]
  exact mul_le_mul_of_nonneg_right hv hn


end
end Quartic7.Fock

end

section

/-! The diagonal trace recovers a layer of the vacuum solutions. The
charged outer shell bounds the residual in mean square, following
Seven.Part006 (@zhengjieji, Apache-2.0) with block coordinates. -/
namespace Quartic7.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

variable {P H Γ I : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  (π : ∀ p, Γ →+ F p) [Fintype P] [∀ p, Fintype (F p)] [Fintype H] [Fintype Γ]
  (U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ)

def layer (J : Finset P) : ℝ :=
  ∑ β, ∑ y, if rowActive F y = J then hs (U β y) else 0

theorem trace_identity (J : Finset P) :
    (∑ β, ∑ y ∈ rowBox F J, hs (piece F π U J β y)) =
      Fintype.card (SieveRow F) * layer F U J := by
  have ht (β) : (∑ y ∈ rowBox F J, hs (piece F π U J β y)) =
      ∑ x, ∑ y, if rowActive F y = J then
        hs (U (β + rowShift F π (anchor F J x)) y) else 0 := by
    simp_rw [piece_hs]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    conv_lhs =>
      rw [show rowBox F J = univ.filter (fun y => y ∈ rowBox F J) by ext; simp, sum_filter]
    refine Fintype.sum_equiv (Equiv.subRight (anchor F J x)) _ _ fun y => ?_
    simp only [show (Equiv.subRight (anchor F J x)) y = y - anchor F J x from rfl,exact_active]
    by_cases hy : y ∈ rowBox F J <;> by_cases ha : apart F J y x <;> simp [hy,ha]
  simp_rw [ht]
  rw [sum_comm]
  have he (x : SieveRow F) :
      (∑ β, ∑ y, if rowActive F y = J then
        hs (U (β + rowShift F π (anchor F J x)) y) else 0) = layer F U J :=
    Equiv.sum_comp (Equiv.addRight (rowShift F π (anchor F J x)))
      (fun β => ∑ y, if rowActive F y = J then hs (U β y) else 0)
  simp only [he,sum_const,card_univ,nsmul_eq_mul]

omit [Fintype Γ] in
lemma trace_bound (r : P → ℝ) (J : Finset P) (β : AddChar Γ ℂ) :
    (∑ y ∈ rowBox F J, hs (piece F π U J β y))^2 ≤
      rowVolume F J * (Fintype.card H * energy (rowWeight F r J) (piece F π U J β)) := by
  let G := piece F π U J β
  have hx := sum_mul_sq_le_sq_mul_sq (rowBox F J) (fun _ => (1:ℝ)) (fun y => hs (G y))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,rowBox_card] at hx
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ (by unfold rowVolume; positivity)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ (rowBox F J))
    (fun _ _ _ => sq_nonneg _))
  rw [energy,mul_sum]
  refine sum_le_sum fun y _ => (hs_trace (G y)).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have he : rowWeight F r J y y = 1 := by simp [rowWeight,rowRoot,bias]
  apply le_trans _ (single_le_sum (f := fun z => rowWeight F r J y z * hs (G y * (G z)ᴴ))
    (fun _ _ => mul_nonneg (sq_nonneg _) (hs_nn _)) (mem_univ y))
  rw [he,one_mul]

lemma layer_bounded (r : P → ℝ) (J : Finset P) :
    ((Fintype.card (SieveRow F):ℝ) * layer F U J)^2 ≤
      total F π U r J * ((Fintype.card Γ:ℝ) * Fintype.card H * rowVolume F J) := by
  rw [← trace_identity F π]
  have he := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ))
    (fun β => ∑ y ∈ rowBox F J, hs (piece F π U J β y))
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,AddChar.card_eq] at he
  apply he.trans
  have hh := sum_le_sum (s := univ) fun β _ => trace_bound F π U r J β
  rw [← mul_sum,← mul_sum] at hh
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Fintype.card Γ))).trans_eq
  unfold total
  ring

theorem boundary_mass {r w : P → ℝ} {𝒟 𝒦 : Finset (Finset P)} (hK : 𝒦 ⊆ 𝒟)
    (hw : ∀ p, 0 < w p)
    (hb : (∑ J ∈ 𝒟, (∏ p ∈ J, w p) * total F π U r J) ≤ 33 * scaleHS F H Γ) :
    (∑ J ∈ 𝒦, layer F U J)^2 ≤ 33 * (Fintype.card Γ:ℝ)^2 * (Fintype.card H:ℝ)^3 *
      ∑ J ∈ 𝒦, rowVolume F J / (∏ p ∈ J, w p) := by
  let N : ℝ := Fintype.card (SieveRow F)
  let Q : ℝ := Fintype.card Γ * (Fintype.card H:ℝ)
  let W (J : Finset P) := ∏ p ∈ J, w p
  have hn : 0 < N := by unfold N; positivity
  have hq : 0 ≤ Q := by unfold Q; positivity
  have hp (J) : 0 < W J := prod_pos fun p _ => hw p
  have h1 (J) : 0 ≤ W J * total F π U r J :=
    mul_nonneg (hp J).le (total_nn F π _ _ _)
  have h2 (J) : 0 ≤ Q * (rowVolume F J / W J) := by
    have := hp J
    unfold rowVolume
    positivity
  have h3 (J) : (N * layer F U J)^2 ≤
      (W J * total F π U r J) * (Q * (rowVolume F J / W J)) := by
    apply (layer_bounded F π U r J).trans_eq
    have := hp J
    unfold Q
    field_simp
  have h4 := sum_sq_le_sum_mul_sum_of_sq_le_mul 𝒦
    (fun J _ => h1 J) (fun J _ => h2 J) (fun J _ => h3 J)
  have h5 := (sum_le_sum_of_subset_of_nonneg hK (fun J _ _ => h1 J)).trans hb
  rw [← mul_sum,mul_pow] at h4
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  apply h4.trans
  apply (mul_le_mul_of_nonneg_right h5 (sum_nonneg fun J _ => h2 J)).trans_eq
  rw [← mul_sum]
  unfold scaleHS gramScale N Q W
  ring

def barrier (𝒦 : Finset (Finset P)) (β : AddChar Γ ℂ) (y : SieveRow F) :=
  if rowActive F y ∈ 𝒦 then U β y else 0

lemma barrier_sum (𝒦 : Finset (Finset P)) :
    (∑ β, ∑ y, hs (barrier F U 𝒦 β y)) = ∑ J ∈ 𝒦, layer F U J := by
  unfold layer
  rw [sum_comm (s := 𝒦)]
  refine sum_congr rfl fun β _ => ?_
  rw [sum_comm (s := 𝒦)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_ite_eq,barrier]
  split <;> simp [hs_zero]

variable [DecidableEq H]

def residue (d : Small.Symbol Γ H) (c : ℝ) (Φ : P → Small.Symbol Γ H) (β : AddChar Γ ℂ)
    (y : SieveRow F) : Matrix H H ℂ :=
  Matrix.of fun i j => (system F π d c Φ β (fun w => (U β w).col j) y - source F j y) i

variable {a c : ℝ} {d : Small.Symbol Γ H} {Φ : P → Small.Symbol Γ H}
  {𝒦 𝒲 : Finset (Finset P)} {U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ}

section Residue
omit [Fintype Γ]

lemma residue_col (U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ) (d : Small.Symbol Γ H)
    (c : ℝ) (Φ : P → Small.Symbol Γ H) (β : AddChar Γ ℂ) (y : SieveRow F) (j : H) :
    (residue F π U d c Φ β y).col j =
      system F π d c Φ β (fun w => (U β w).col j) y - source F j y := rfl

lemma residue_out (w : Walls (chargeSet F a) 𝒦 𝒲) (u : Vacuum F π a d c Φ U)
    (β : AddChar Γ ℂ) (y : SieveRow F) (hy : rowActive F y ∉ chargeSet F a) (j : H) :
    (residue F π U d c Φ β y).col j =
      c • ∑ p, masks F π Φ β p y ^ 2 *ᵥ mean F p (fun v => (U β v).col j) y := by
  have he : y ≠ 0 := fun h => hy (by rw [h,row_zero_active]; exact w.base)
  have hz : U β y = 0 := by_contra fun hn => hy ((mem_chargeSet F _ _).mpr (u.support _ _ hn))
  rw [residue_col,source,ite_eq_right he,sub_zero,system,row,hz,col_zero,Pi.zero_apply,
    mulVec_zero,zero_add]

lemma residue_support (w : Walls (chargeSet F a) 𝒦 𝒲) (u : Vacuum F π a d c Φ U)
    (β : AddChar Γ ℂ) (y : SieveRow F) (hy : residue F π U d c Φ β y ≠ 0) :
    rowActive F y ∈ 𝒲 := by
  by_contra hm
  have hd : rowActive F y ∉ chargeSet F a := fun he => hm (w.outer he)
  have hz (p : P) (v : AddChar (F p) ℂ) : U β (rowWrite F p y v) = 0 := by
    by_contra hn
    exact hm (w.step _ ((mem_chargeSet F _ _).mpr (u.support _ _ hn)) p _
      (active_write F p y v) hd).2
  apply hy
  apply Matrix.ext
  intro i j
  change (residue F π U d c Φ β y).col j i = 0
  rw [residue_out F π w u β y hd]
  simp [mean_eq,hz]

lemma residue_barrier (w : Walls (chargeSet F a) 𝒦 𝒲) (u : Vacuum F π a d c Φ U)
    (β : AddChar Γ ℂ) (y : SieveRow F) (hy : rowActive F y ∉ chargeSet F a) (j : H) :
    (residue F π U d c Φ β y).col j =
      c • ∑ p, masks F π Φ β p y ^ 2 *ᵥ
        mean F p (fun v => (barrier F U 𝒦 β v).col j) y := by
  rw [residue_out F π w u β y hy]
  have he (p : P) (v : AddChar (F p) ℂ) :
      barrier F U 𝒦 β (rowWrite F p y v) = U β (rowWrite F p y v) := by
    by_cases hz : U β (rowWrite F p y v) = 0
    · simp [barrier,hz]
    exact ite_eq_left (w.step _ ((mem_chargeSet F _ _).mpr (u.support _ _ hz)) p _
      (active_write F p y v) hy).1
  simp only [mean_eq,he]

lemma residue_column_bound (w : Walls (chargeSet F a) 𝒦 𝒲) (u : Vacuum F π a d c Φ U)
    (hφ : ∀ p ξ, 0 ≤ Φ p ξ ∧ Φ p ξ ≤ 1) (β : AddChar Γ ℂ) (j : H) :
    (∑ y, vecSq ((residue F π U d c Φ β y).col j)) ≤
      (c * (Fintype.card P:ℝ))^2 * ∑ y, vecSq ((barrier F U 𝒦 β y).col j) := by
  let g := fun y => (barrier F U 𝒦 β y).col j
  let N : ℝ := Fintype.card P
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hh (y : SieveRow F) :
      vecSq ((residue F π U d c Φ β y).col j) ≤
        c^2 * (N * ∑ p, vecSq (mean F p g y)) := by
    by_cases hy : rowActive F y ∈ chargeSet F a
    · rw [residue_col,u.equation _ _ ((mem_chargeSet F _ _).mp hy),sub_self,vecSq_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg hn (sum_nonneg fun _ _ => vecSq_nn _))
    rw [residue_barrier F π w u β y hy,vecSq_smul]
    have hv := vecSq_sum univ (fun p => masks F π Φ β p y ^ 2 *ᵥ mean F p g y)
    rw [card_univ] at hv
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply hv.trans
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun p _ =>
      vecSq_contract (norm_contract_sq (hφ p _)) _) hn
  apply (sum_le_sum fun y _ => hh y).trans
  rw [← mul_sum,← mul_sum,sum_comm]
  have h2 := sum_le_sum (s := univ) fun p _ => mean_contract F p g
  rw [sum_const,card_univ,nsmul_eq_mul] at h2
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hn) (sq_nonneg c)).trans_eq
  unfold g N rSq
  ring

end Residue

theorem residue_bound (w : Walls (chargeSet F a) 𝒦 𝒲) (u : Vacuum F π a d c Φ U)
    (hφ : ∀ p ξ, 0 ≤ Φ p ξ ∧ Φ p ξ ≤ 1) :
    (∑ β, ∑ y, hs (residue F π U d c Φ β y)) ≤
      (c * (Fintype.card P:ℝ))^2 * ∑ J ∈ 𝒦, layer F U J := by
  rw [← barrier_sum,mul_sum]
  refine sum_le_sum fun β _ => ?_
  unfold hs
  rw [sum_comm,sum_comm (f := fun y j => vecSq ((barrier F U 𝒦 β y).col j)),mul_sum]
  exact sum_le_sum fun j _ => residue_column_bound F π w u hφ β j

end
end Quartic7.Fock

end

section

/-! A column parametrix with exponential accuracy. The power of the
internal dimension is absorbed before the spectral discretisation. -/
namespace Quartic7.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Real (exp exp_le_exp exp_add exp_pos)
variable {P H Γ I : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  (π : ∀ p, Γ →+ F p) [Fintype P] [∀ p, Fintype (F p)] [Fintype H] [Fintype Γ]
  [DecidableEq H]

structure Cert (𝒲 : Finset (Finset P)) (d : Small.Symbol Γ H) (c : ℝ)
    (Φ : P → Small.Symbol Γ H) (Δ : ℝ)
    (U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ) : Prop where
  support : ∀ β y, U β y ≠ 0 → rowActive F y ∈ 𝒲
  bounded : ∀ β, ∑ y, hs (U β y) ≤ 4 * Fintype.card H
  residual : ∀ β y, residue F π U d c Φ β y ≠ 0 → rowActive F y ∈ 𝒲
  energy : ∑ β, ∑ y, hs (residue F π U d c Φ β y) ≤ Δ^2 * Fintype.card Γ

variable [∀ p, Nontrivial (F p)] [Fintype I]

set_option maxHeartbeats 500000 in
theorem charged_inverse {a S c : ℝ} (ha : 800 ≤ a) (hr : S ≤ 0.01*a) (hr' : 0 ≤ S)
    (hb : sieveB F ≤ 0.005*a) (hp : ∀ p, charge F p ≤ S)
    (hc : c ≤ exp (0.005*a))
    {d : Small.Symbol Γ H} {Φ : P → Small.Symbol Γ H} {ε t D : ℝ}
    (hd : (Fintype.card H : ℝ) ≤ exp (a/1000))
    (s : Estimate F a c (gramBias F) ε t D) (m : Admissible F π a d c Φ)
    {δ : I → AddChar Γ ℂ} {L M A B C μ : ℝ} (k : Regular d Φ δ L M)
    (f : Fees F π (priceAt F c) δ A B C μ t)
    (ht : ∀ p, ‖𝔼 ξ, Φ p ξ ^ 4‖ ≤ μ)
    (hv : 32 * B * motionCost P I c L M ≤ t^3/4/2 * exp (-(3.6*a+sieveB F))) :
    ∃ U, Cert F π (chargeSet F (a+S)) d c Φ (exp (-0.05*a)) U := by
  have hA : 0 ≤ a := by linarith only [ha]
  obtain ⟨U,hu⟩ := vacuum_exists F π hA m.lower
  have w := charge_walls F hA hr' hp
  have hw (p : P) : 0 < gramPrice F p := exp_pos _
  have htot := total_control F π hA hu s m k (fun p => (hw p).le) f ht hv (price_budget F a)
  have hwall := boundary_mass F π U w.inner hw htot
  have hS := shell_decay F ha hr hb
  have hR := residual_decay F hA hr hb hp s.penalty hc
  have hdim : (Fintype.card H:ℝ)^3 ≤ exp (a/500)^2 := by
    apply (pow_le_pow_left₀ (by positivity) hd 3).trans
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,exp_le_exp]
    norm_num
    linarith only [ha]
  have hx : (∑ J ∈ chargeShell F a S, layer F U J) ≤
      exp (-0.25*a) * exp (a/500) * Fintype.card Γ := by
    apply le_of_sq_le_sq _ (by positivity)
    apply hwall.trans
    rw [mul_pow,mul_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul hS hdim (by positivity) (sq_nonneg _)) (sq_nonneg _))
    exact le_of_eq (by ring)
  refine ⟨U,fun β y h => w.outer ((mem_chargeSet F _ _).mpr (hu.support β y h)),
    fun β => hu.energy F π β (m.lower β), residue_support F π w hu, ?_⟩
  apply (residue_bound F π w hu m.mask).trans
  apply (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans
  rw [← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_right hR (exp_pos _).le).trans
  rw [← exp_add,← Real.exp_nat_mul,exp_le_exp]
  norm_num
  linarith only [ha]

end
end Quartic7.Fock

end

section

/-! Numerical choices for the charged inverse. Prices and bias use
Seven's exponents 2.6 and −0.45. The step cost here also covers masks
acting on arbitrary internal coordinates. -/
namespace Quartic7.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge
open Real (exp exp_add exp_log exp_pos exp_le_exp log)
variable {P : Type*} {F : P → Type*} [Fintype P] [∀ p, Fintype (F p)]
  {L a S r c : ℝ} {B N : ℕ}

namespace Scale

lemma positive (h : Scale F L a S r c) : 0 < L := by linarith only [h.large]

lemma log_lower (h : Scale F L a S r c) : 1 ≤ log L := by
  rw [← exp_le_exp,exp_log h.positive]
  linarith only [Real.exp_one_lt_three,h.large]

lemma base (h : Scale F L a S r c) : 1000 ≤ a := by linarith only [h.large,h.first]

lemma base_nonneg (h : Scale F L a S r c) : 0 ≤ a := by linarith only [h.base]

lemma cap_nonneg (h : Scale F L a S r c) : 0 ≤ S := by linarith only [h.small,h.log_lower]

lemma cap_le (h : Scale F L a S r c) : S ≤ 0.01*a := by linarith only [h.cut,h.base]

lemma mass_le (h : Scale F L a S r c) : sieveB F ≤ 0.005*a := by linarith only [h.mass]

lemma exp_le (h : Scale F L a S r c) : L ≤ exp S := by
  conv_lhs => rw [← exp_log h.positive]
  exact exp_le_exp.mpr (by linarith only [h.log_lower,h.small])

lemma penalty_exp (h : Scale F L a S r c) : c ≤ exp (32 * log L) := by
  apply h.penalty_le.trans
  rw [← exp_log h.positive]
  rw [Real.log_exp,← Real.exp_nat_mul]
  norm_num

lemma penalty_exp_cap (h : Scale F L a S r c) : c ≤ exp S :=
  h.penalty_exp.trans (exp_le_exp.mpr (by linarith only [h.log_lower,h.small]))

lemma cap_penalty (h : Scale F L a S r c) : c ≤ exp (0.005*a) :=
  h.penalty_exp_cap.trans (exp_le_exp.mpr (by linarith only [h.cut,h.base]))

lemma box_pos (h : Scale F L a S r c) (hL : L = 4*log B) : 0 < (B : ℝ) := by
  by_contra! he
  have h0 := le_antisymm he (Nat.cast_nonneg _)
  rw [h0,Real.log_zero,mul_zero] at hL
  exact (ne_of_gt h.positive) hL

lemma card_le (h : Scale F L a S r c) {J : Finset P} (hJ : J ∈ chargeSet F a) :
    (J.card:ℝ) ≤ L := by
  have hm (p) : 1 ≤ charge F p := by linarith only [(h.charges p).1,h.log_lower]
  have hh := sum_le_sum (s := J) fun p _ => hm p
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  exact hh.trans (((mem_chargeSet F _ _).mp hJ).trans (by linarith only [h.last,h.large]))

variable [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)]

lemma size (h : Scale F L a S r c) : (Fintype.card P:ℝ) ≤ exp (2*S) := by
  apply (moduli_count F fun p => (h.charges p).2).trans
  rw [two_mul,exp_add]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact le_trans (by linarith only [h.mass,h.last,h.large] : sieveB F ≤ L) h.exp_le

omit [∀ p, Nontrivial (F p)] in
lemma estimate (h : Scale F L a S r c) :
    Estimate F a c (gramBias F) (exp (-40*log L)) (exp (-2*log L)) (exp (-10*log L)) := by
  have hl := h.positive
  have hnum : (12:ℝ) ≤ L := by linarith only [h.large]
  have hnum' : (4:ℝ) ≤ L := by linarith only [h.large]
  refine ⟨h.penalty,fun _ => (exp_pos _).le,?_,(exp_pos _).le,?_,?_,?_,exp_pos _,?_,?_,?_⟩
  · intro p
    rw [gramBias,Real.exp_le_one_iff]
    linarith only [charge_nonneg F p]
  · intro p
    rw [mul_assoc,bias_mass,sq,← exp_add,← exp_add,Real.one_le_exp_iff]
    linarith only [(h.charges p).1,h.log_lower]
  · intro p
    rw [bias_mass,Real.one_le_exp_iff]
    linarith only [charge_nonneg F p]
  · intro J hJ
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul h.penalty_exp (h.card_le hJ) (Nat.cast_nonneg _) (exp_pos _).le)
      (exp_pos (-40*log L)).le) hnum' (by norm_num) (by positivity)).trans
    have he := h.log_lower
    rw [← exp_log hl,Real.log_exp,← exp_add,← exp_add,← exp_add,Real.exp_le_one_iff]
    linarith only [he]
  · intro J hJ
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul hnum (h.card_le hJ) (Nat.cast_nonneg _) hl.le)
      (exp_pos (-2*log L)).le).trans
    rw [← exp_log hl,Real.log_exp,← exp_add,← exp_add,Real.exp_le_one_iff]
    linarith
  · intro J hJ
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<4)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right (h.card_le hJ) (exp_pos (-10*log L)).le)
      hnum' (by norm_num) (by positivity)).trans
    rw [← exp_log hl,Real.log_exp,← exp_add,← exp_add,← Real.exp_nat_mul,exp_le_exp]
    norm_num
    linarith only [h.log_lower]
  intro p
  apply (pow_le_pow_left₀ h.penalty h.penalty_exp 4).trans
  rw [← charge_eq F p,← Real.exp_nat_mul,← exp_add,exp_le_exp]
  norm_num
  linarith only [(h.charges p).1,h.log_lower]


omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
lemma price_small (h : Scale F L a S r c) :
    lowPrice c (1000*log L) ⌊L^2⌋₊ ≤ exp (-169*log L) := by
  have hl := h.positive
  have h2 : (2:ℝ) ≤ L := by linarith only [h.large]
  unfold lowPrice
  apply (mul_le_mul (Nat.floor_le (sq_nonneg _)) (mul_le_mul_of_nonneg_right
    (mul_le_mul h2 (pow_le_pow_left₀ h.penalty h.penalty_exp 4) (by positivity) hl.le)
    (exp_pos _).le) (by positivity) (sq_nonneg L)).trans
  rw [← exp_log hl,Real.log_exp,← Real.exp_nat_mul,← Real.exp_nat_mul,← exp_add,
    ← exp_add,← exp_add,exp_le_exp]
  norm_num
  linarith

omit [∀ p, AddCommGroup (F p)] in
lemma price_big (h : Scale F L a S r c) : grossPrice F c S ≤ exp S := by
  have hl := h.positive
  have h2 : (2:ℝ) ≤ L := by linarith only [h.large]
  have hh : sieveB F ≤ L := by linarith only [h.mass,h.last,h.large]
  have hn : 0 ≤ sieveB F := sum_nonneg fun p _ => (sieve_w_pos F p).le
  unfold grossPrice
  apply (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul h2 (pow_le_pow_left₀ h.penalty h.penalty_exp 4) (by positivity) hl.le)
    (exp_pos _).le) hh hn (by positivity)).trans
  rw [← exp_log hl,Real.log_exp,← Real.exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  norm_num
  linarith only [h.log_lower,h.small]

omit [∀ p, AddCommGroup (F p)] [∀ p, Nontrivial (F p)] in
lemma price_absorb (h : Scale F L a S r c) :
    32 * (exp S * exp (-50*S) + 4*exp (-169*log L)) ≤ exp (-2*log L)^3/4/2 := by
  have hsmall : exp S * exp (-50*S) ≤ exp (-169*log L) := by
    rw [← exp_add,exp_le_exp]
    linarith only [h.log_lower,h.small]
  have hle : (1280:ℝ) * exp (-169*log L) ≤ exp (-2*log L)^3 := by
    have hn : (1280:ℝ) ≤ L := by linarith only [h.large]
    apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
    rw [← exp_log h.positive,Real.log_exp,← exp_add,← Real.exp_nat_mul,exp_le_exp]
    norm_num
    linarith only [h.log_lower]
  linarith only [hle,hsmall]

variable [NeZero N]

lemma fees (h : Scale F L a S r c) (hL : L = 4 * log B)
    {q : ∀ p, Grid N →+ F p} (hq : Residues F q B L) :
    Fees F q (priceAt F c) (step N) (exp (-169*log L)) (exp S*((N:ℝ)/B)^2)
      (exp S) (exp (-50*S)) (exp (-2*log L)) := by
  refine ⟨(exp_pos _).le,(exp_pos _).le,by positivity,
    (priceAt_total F c fun p => (h.charges p).2).trans h.price_big,?_,h.price_absorb⟩
  intro x hx
  rcases hq.gap F q (h.box_pos hL) x hx with hm | hm
  · apply ((price_low F q c (fun p => (h.charges p).1) hm).trans h.price_small).trans
    exact le_add_of_nonneg_right (mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => sq_nonneg _))
  apply ((price_high F q c (fun p => (h.charges p).2) x).trans h.price_big).trans
  rw [mul_assoc (exp S)]
  exact le_add_of_nonneg_of_le (exp_pos _).le (le_mul_of_one_le_right (exp_pos _).le hm)

omit [NeZero N] in
lemma variation_budget (h : Scale F L a S r c) (hL : L = 4*log B) :
    524288 * exp S * (1 + c^2 * (Fintype.card P:ℝ)^2) * exp (2*a/1000)^2 ≤
      exp (-2*log L)^3 * exp (-(3.6*a + sieveB F)) * B^2 := by
  have h1 : c^2 * (Fintype.card P:ℝ)^2 ≤ exp (6*S) := by
    apply (mul_le_mul (pow_le_pow_left₀ h.penalty h.penalty_exp_cap 2)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) h.size 2) (sq_nonneg _) (sq_nonneg _)).trans
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← exp_add,exp_le_exp]
    norm_num
    linarith
  have h2 : (524288:ℝ) * exp S * (1 + c^2 * (Fintype.card P:ℝ)^2) ≤ 2*L * exp S * exp (6*S) := by
    have hx : 1 + c^2 * (Fintype.card P:ℝ)^2 ≤ 2 * exp (6*S) := by
      have he : 1 ≤ exp (6*S) := Real.one_le_exp_iff.mpr (by linarith only [h.cap_nonneg])
      linarith only [h1,he]
    apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 524288 * exp S)).trans
    rw [← mul_assoc,mul_assoc (2:ℝ) L]
    have hh := mul_le_mul_of_nonneg_right h.large (exp_pos S).le
    exact mul_le_mul_of_nonneg_right (by linarith only [hh,(exp_pos S).le]) (exp_pos _).le
  have h2' : 524288 * exp S * (1 + c^2 * (Fintype.card P:ℝ)^2) ≤ L^2 * exp S * exp (6*S) :=
    h2.trans (by gcongr; nlinarith [h.large])
  apply (mul_le_mul_of_nonneg_right h2' (sq_nonneg _)).trans
  have he : exp (2*log B) = (B:ℝ)^2 := by rw [two_mul,exp_add,exp_log (h.box_pos hL),sq]
  rw [← he,← exp_log h.positive,Real.log_exp,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← exp_add,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp]
  norm_num
  linarith only [h.log_lower,h.small,h.last,h.mass,h.cut,hL]

lemma cost (h : Scale F L a S r c) (hL : L = 4*log B) :
    32 * (exp S * ((N:ℝ)/B)^2) *
      motionCost P (Fin 4) c (exp (2*a/1000)/N) (exp (2*a/1000)/N) ≤
      exp (-2*log L)^3/4/2 * exp (-(3.6*a+sieveB F)) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hb := h.box_pos hL
  have he : 32 * (exp S * ((N:ℝ)/B)^2) *
      motionCost P (Fin 4) c (exp (2*a/1000)/N) (exp (2*a/1000)/N) =
      (524288 * exp S * (1 + c^2 * (Fintype.card P:ℝ)^2) * exp (2*a/1000)^2) /
      (8 * B^2) := by
    rw [motionCost,Fintype.card_fin]
    push_cast
    field_simp
    ring
  rw [he,div_le_iff₀ (by positivity)]
  exact (h.variation_budget hL).trans_eq (by ring)

end Scale

end
end Quartic7.Fock

end

section

/-! The same family of inverses works for every nonpositive spectral
shift. The unshifted operator is symmetric and bounded below by −r. -/
namespace Quartic7.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open Edge
open Real (exp exp_pos exp_add)
variable {P H Γ : Type*} [Fintype H] [DecidableEq H] [AddCommGroup Γ]

def mainBlock (T : Small.Symbol Γ H) (r ℓ : ℝ) (ξ : AddChar Γ ℂ) : Matrix H H ℂ :=
  (1-ℓ) • (1 : Matrix H H ℂ) - r • T ξ

lemma main_quad (T : Small.Symbol Γ H) (r ℓ : ℝ) (ξ : AddChar Γ ℂ) (u : H → ℂ) :
    (star u ⬝ᵥ (mainBlock T r ℓ ξ *ᵥ u)).re =
      (1-ℓ) * vecSq u - r * (star u ⬝ᵥ (T ξ *ᵥ u)).re := by
  rw [mainBlock,sub_mulVec,smul_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,Complex.sub_re,Complex.real_smul,Complex.real_smul,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,vecSq_dot_re]

omit [Fintype H] in
open scoped ComplexOrder in
lemma main_symm {T : Small.Symbol Γ H} (r ℓ : ℝ) (ξ : AddChar Γ ℂ) (h : 0 ≤ T ξ) :
    (mainBlock T r ℓ ξ).IsHermitian :=
  (Matrix.isHermitian_one.smul (show IsSelfAdjoint (1-ℓ) from star_trivial _)).sub
    ((Matrix.nonneg_iff_posSemidef.mp h).isHermitian.smul (show IsSelfAdjoint r from star_trivial _))

lemma block_sq_step {A B : Matrix H H ℂ} (ha : 0 ≤ A ∧ A ≤ 1) (hb : 0 ≤ B ∧ B ≤ 1) :
    ‖A^2 - B^2‖ ≤ 2 * ‖A-B‖ := by
  rw [show A^2 - B^2 = A*(A-B)+(A-B)*B by rw [sq,sq,mul_sub,sub_mul]; abel, two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_contract ha)))
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_contract hb))))

variable {F : P → Type*} [Fintype P] [∀ p, AddCommGroup (F p)] [∀ p, Fintype (F p)]

lemma system_shift (π : ∀ p, Γ →+ F p) (T : Small.Symbol Γ H)
    (Φ : P → Small.Symbol Γ H) (r c ℓ : ℝ) (β : AddChar Γ ℂ)
    (u : SieveRow F → H → ℂ) :
    system F π (mainBlock T r ℓ) c Φ β u =
      system F π (mainBlock T r 0) c Φ β u - ℓ • u := by
  funext y
  simp only [system,row,prof,mainBlock,sub_mulVec,smul_mulVec,one_mulVec,sub_smul,
    one_smul,sub_zero,Pi.sub_apply,Pi.smul_apply]
  abel

variable {N B : ℕ} [NeZero N] {q : ∀ p, Grid N →+ F p}
  {L a S r c : ℝ} {T : Small.Symbol (Grid N) H} {Φ : P → Small.Symbol (Grid N) H}

namespace Symbols

open scoped ComplexOrder in
lemma mask_symm (h : Symbols F q a S r c T Φ) (β : Freq N) (p : P) (y : SieveRow F) :
    (masks F q Φ β p y).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (h.mask p _).1).isHermitian

lemma quad (h : Symbols F q a S r c T Φ) (ℓ : ℝ) (β : Freq N)
    (u : SieveRow F → H → ℂ) :
    (rDot u (system F q (mainBlock T r ℓ) c Φ β u)).re =
      ((1-ℓ) * rSq u - r * ∑ y, (star (u y) ⬝ᵥ (T (β+rowShift F q y) *ᵥ u y)).re) +
        c * ∑ p, ∑ y, vecSq (Φ p (β+rowShift F q y) *ᵥ mean F p u y) := by
  rw [system,row_form F _ _ _ (masks_fixed F q h.fixed β) (h.mask_symm β)]
  simp only [prof,masks,main_quad,sum_sub_distrib,← mul_sum,rSq]

lemma admissible (h : Symbols F q a S r c T Φ) {ℓ : ℝ} (hℓ : ℓ ≤ 0) :
    Admissible F q a (mainBlock T r ℓ) c Φ := by
  refine ⟨h.fixed,h.mask,?_⟩
  intro β u hu
  change rSq u / 2 ≤ (rDot u (system F q (mainBlock T r ℓ) c Φ β u)).re
  rw [h.quad]
  apply le_trans (h.lower β u hu)
  exact add_le_add (sub_le_sub (le_mul_of_one_le_left (rSq_nn u)
    (by linarith only [hℓ] : 1 ≤ 1-ℓ)) le_rfl) le_rfl

lemma symmetric (h : Symbols F q a S r c T Φ) (β : Freq N)
    (u v : SieveRow F → H → ℂ) :
    rDot u (system F q (mainBlock T r 0) c Φ β v) =
      rDot (system F q (mainBlock T r 0) c Φ β u) v :=
  row_symmetric F _ _ _ (fun _ => main_symm _ _ _ (h.target _).1)
    (masks_fixed F q h.fixed β) (h.mask_symm β) u v

lemma bounded (h : Symbols F q a S r c T Φ) (s : Scale F L a S r c) (β : Freq N)
    (u : SieveRow F → H → ℂ) :
    -r * rSq u ≤ (rDot u (system F q (mainBlock T r 0) c Φ β u)).re := by
  rw [h.quad]
  have he : (∑ y, (star (u y) ⬝ᵥ (T (β+rowShift F q y) *ᵥ u y)).re) ≤ rSq u :=
    sum_le_sum fun _ _ => (mul_quad_le _ _).trans
      (mul_le_of_le_one_left (vecSq_nn _) (norm_contract (h.target _)))
  apply le_add_of_le_of_nonneg _ (mul_nonneg s.penalty
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => vecSq_nn _))
  have hr := mul_le_mul_of_nonneg_left he (zero_le_one.trans s.gain)
  linarith only [hr,rSq_nn u]

lemma regular (h : Symbols F q a S r c T Φ) (s : Scale F L a S r c) (ℓ : ℝ) :
    Regular (mainBlock T r ℓ) Φ (step N) (exp (2*a/1000)/N) (exp (2*a/1000)/N) := by
  have he : exp (2*a/1000) = exp (a/1000)*exp (a/1000) := by
    rw [← exp_add]; congr 1; ring
  have h2 : 2 ≤ exp (a/1000) := by linarith only [s.base,Real.add_one_le_exp (a/1000)]
  constructor
  · intro β i
    rw [mainBlock,mainBlock,sub_sub_sub_cancel_left,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans s.gain),norm_sub_rev,he,mul_div_assoc]
    exact mul_le_mul s.gain_le (h.target_step _ _) (norm_nonneg _) (exp_pos _).le
  intro p β i
  rw [he,mul_div_assoc]
  exact (block_sq_step (h.mask _ _) (h.mask _ _)).trans
    (mul_le_mul h2 (h.mask_step _ _ _) (norm_nonneg _) (exp_pos _).le)

theorem inverse [∀ p, Nontrivial (F p)] (h : Symbols F q a S r c T Φ)
    (s : Scale F L a S r c) (hL : L = 4 * Real.log B) (hq : Residues F q B L)
    {ℓ : ℝ} (hℓ : ℓ ≤ 0) :
    ∃ U, Cert F q (chargeSet F (a+S)) (mainBlock T r ℓ) c Φ (exp (-0.05*a)) U :=
  charged_inverse F q (by linarith only [s.base]) s.cap_le s.cap_nonneg s.mass_le
    (fun p => (s.charges p).2) s.cap_penalty h.dimension s.estimate (h.admissible hℓ)
    (h.regular s ℓ) (s.fees hL hq) h.rare (s.cost hL)

end Symbols

end
end Quartic7.Fock

end

section

/-! Spectral transfer with varying dictionary vectors. We apply the
mesh estimate of Seven.Part015 (@zhengjieji, Apache-2.0) in a product
Euclidean space, then sum the column bounds. -/
namespace Quartic7.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

open scoped InnerProductSpace
variable {Y H I X : Type*} [Fintype Y] [Fintype H]

def pack : (Y → H → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ (Y × H) where
  toFun u := WithLp.toLp 2 fun p => u p.1 p.2
  invFun u y i := u (y,i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pack_inner (u v : Y → H → ℂ) : ⟪pack u,pack v⟫_ℂ = rDot u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm,dotProduct,Fintype.sum_prod_type]
  rfl

lemma pack_sq (u : Y → H → ℂ) : ‖pack u‖^2 = rSq u := by
  rw [EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rfl

lemma pack_transfer (A : (Y → H → ℂ) →ₗ[ℂ] (Y → H → ℂ))
    (hA : ∀ u v, rDot u (A v) = rDot (A u) v)
    {r Δ B : ℝ} (hr : 0 ≤ r) (hΔ : 0 < Δ)
    (hlo : ∀ y, -r * rSq y ≤ (rDot y (A y)).re)
    (D : Finset I) (v : I → Y → H → ℂ) (a : I → ℂ) {f : Y → H → ℂ}
    (hf : f = ∑ i ∈ D, a i • v i) (ha : (∑ i ∈ D, ‖a i‖^2) ≤ B)
    (u e : ℝ → I → Y → H → ℂ)
    (he : ∀ l ∈ Set.Icc (-r) 0, ∀ i ∈ D, A (u l i) - l • u l i = v i + e l i) :
    -(rDot f (A f)).re ≤ (2*r*B) * ∑ j ∈ realMesh r Δ, ∑ i ∈ D,
      (Δ^2 * rSq (u (realNode Δ j) i) + rSq (e (realNode Δ j) i)) := by
  let g : EuclideanSpace ℂ (Y × H) →ₗ[ℂ] EuclideanSpace ℂ (Y × H) :=
    pack.toLinearMap.comp (A.comp pack.symm.toLinearMap)
  have hg (x) : g (pack x) = pack (A x) := by simp [g]
  have hs : g.IsSymmetric := by
    intro x y
    obtain ⟨x,rfl⟩ := pack.surjective x
    obtain ⟨y,rfl⟩ := pack.surjective y
    rw [hg,hg,pack_inner,pack_inner,hA]
  have hb (x) : -r * ‖x‖^2 ≤ (⟪x,g x⟫_ℂ).re := by
    obtain ⟨x,rfl⟩ := pack.surjective x
    rw [hg,pack_inner,pack_sq]
    exact hlo x
  have hf' : pack f = ∑ i ∈ D, a i • pack (v i) := by simp [hf]
  have he' (l) (hl : l ∈ Set.Icc (-r) 0) (i) (hi : i ∈ D) :
      g (pack (u l i)) - (l:ℂ) • pack (u l i) = pack (v i) + pack (e l i) := by
    rw [hg,← map_smul,← map_sub,Complex.coe_smul,he l hl i hi,map_add]
  simpa only [hg,pack_inner,pack_sq] using realTransfer_pointwise hs hr hΔ hb D
    (fun i => pack (v i)) a hf' ha (fun l i => pack (u l i)) (fun l i => pack (e l i)) he'

theorem varying_transfer (S : Finset X) (A : X → (Y → H → ℂ) →ₗ[ℂ] (Y → H → ℂ))
    (hA : ∀ x ∈ S, ∀ u v, rDot u (A x v) = rDot (A x u) v)
    {r Δ B U V : ℝ} (hr : 0 ≤ r) (hΔ : 0 < Δ) (hB : 0 ≤ B)
    (hlo : ∀ x ∈ S, ∀ y, -r * rSq y ≤ (rDot y (A x y)).re)
    (D : Finset I) (v : X → I → Y → H → ℂ) (a : X → I → ℂ) (f : X → Y → H → ℂ)
    (hf : ∀ x ∈ S, f x = ∑ i ∈ D, a x i • v x i)
    (ha : ∀ x ∈ S, (∑ i ∈ D, ‖a x i‖^2) ≤ B)
    (u e : X → ℝ → I → Y → H → ℂ)
    (he : ∀ x ∈ S, ∀ l ∈ Set.Icc (-r) 0, ∀ i ∈ D,
      A x (u x l i) - l • u x l i = v x i + e x l i)
    (hU : ∀ l ∈ Set.Icc (-r) 0, ∀ i ∈ D, ∑ x ∈ S, rSq (u x l i) ≤ U)
    (hV : ∀ l ∈ Set.Icc (-r) 0, ∀ i ∈ D, ∑ x ∈ S, rSq (e x l i) ≤ V) :
    -(∑ x ∈ S, (rDot (f x) (A x (f x))).re) ≤
      2*r*B * D.card * (⌊r/Δ⌋₊ + 1 : ℝ) * (Δ^2 * U + V) := by
  let c (x : X) (j : ℕ) (i : I) :=
    Δ^2 * rSq (u x (realNode Δ j) i) + rSq (e x (realNode Δ j) i)
  have haux (j) (hj : j ∈ realMesh r Δ) (i) (hi : i ∈ D) :
      (∑ x ∈ S, c x j i) ≤ Δ^2 * U + V := by
    have hl := realNode_mem hr hΔ hj
    rw [show (∑ x ∈ S, c x j i) =
        Δ^2 * (∑ x ∈ S, rSq (u x (realNode Δ j) i)) +
          ∑ x ∈ S, rSq (e x (realNode Δ j) i) by simp only [c,sum_add_distrib,mul_sum]]
    exact add_le_add (mul_le_mul_of_nonneg_left (hU _ hl i hi) (sq_nonneg _)) (hV _ hl i hi)
  rw [← sum_neg_distrib]
  apply (sum_le_sum fun x hx => pack_transfer (A x) (hA x hx) hr hΔ (hlo x hx)
    D (v x) (a x) (hf x hx) (ha x hx) (u x) (e x) (he x hx)).trans
  rw [← mul_sum,sum_comm]
  have hZ (j) (hj : j ∈ realMesh r Δ) :
      (∑ x ∈ S, ∑ i ∈ D, c x j i) ≤ ∑ _i ∈ D, (Δ^2 * U + V) := by
    rw [sum_comm]
    exact sum_le_sum (haux j hj)
  apply (mul_le_mul_of_nonneg_left (sum_le_sum hZ) (by positivity : 0 ≤ 2*r*B)).trans_eq
  simp only [sum_const,nsmul_eq_mul,realMesh,card_range,Nat.cast_add,Nat.cast_one]
  ring

end
end Quartic7.Fock

end

section

/-! The phase at the window centre conjugates the local row variable.
Translate a vacuum column to each row, and take their phased sum.
After changing variables, only a charged set of CRT labels remains. -/
namespace Quartic7.Fock
open Finset Seven Matrix
open scoped Classical MatrixOrder Matrix.Norms.L2Operator BigOperators Matrix ComplexConjugate
noncomputable section

variable {P H Γ X : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
  (π : ∀ p, Γ →+ F p) [Fintype P]

def shiftPhase (β : AddChar Γ ℂ) (x w : Γ) (y : SieveRow F) :=
  rowShift F π y x * (β + rowShift F π y) w

def atom [DecidableEq H] (β : AddChar Γ ℂ) (x w : Γ) (j : H) (y : SieveRow F) :
    H → ℂ := shiftPhase F π β x w y • Pi.single j 1

def centres (v : X → Γ) (x : X) (p : P) : F p := π p (-v x)

lemma phase_eval (y : SieveRow F) (x : Γ) :
    realPhase F (fun p => π p x) y = rowShift F π y x := by
  simp only [realPhase,rowShift,AddChar.sum_apply,AddChar.compAddMonoidHom_apply]

variable [∀ p, Fintype (F p)] (U : AddChar Γ ℂ → SieveRow F → Matrix H H ℂ)

def phased (β : AddChar Γ ℂ) (x w : Γ) (j : H) : SieveRow F → H → ℂ :=
  ∑ z, shiftPhase F π β x w z • (fun y => (U (β+rowShift F π z) (y-z)).col j)

lemma phased_eval (β : AddChar Γ ℂ) (x w : Γ) (j : H) (y : SieveRow F) (i : H) :
    phased F π U β x w j y i =
      ∑ z, shiftPhase F π β x w z * U (β+rowShift F π z) (y-z) i j := by
  simp only [phased,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

lemma phased_system [Fintype H] [DecidableEq H]
    (d : Small.Symbol Γ H) (c : ℝ) (Φ : P → Small.Symbol Γ H)
    (β : AddChar Γ ℂ) (x w : Γ) (j : H) :
    system F π d c Φ β (phased F π U β x w j) =
      atom F π β x w j + phased F π (residue F π U d c Φ) β x w j := by
  rw [phased,system,row_sum]
  funext y
  simp only [Finset.sum_apply,Pi.add_apply,row_smul,Pi.smul_apply,phased]
  have ht (z : SieveRow F) :
      row F (prof F π d β) c (masks F π Φ β)
        (fun t => (U (β+rowShift F π z) (t-z)).col j) y =
        source F j (y-z) + (residue F π U d c Φ (β+rowShift F π z) (y-z)).col j := by
    rw [residue_col,add_sub_cancel]
    exact translate_system F π d c Φ β z (fun t => (U (β+rowShift F π z) t).col j) y
  simp only [ht,smul_add,sum_add_distrib]
  rw [add_left_inj]
  simp only [source,sub_eq_zero,smul_ite,smul_zero,sum_ite_eq,mem_univ,ite_true,atom]

lemma phased_inverse [Fintype H] [DecidableEq H]
    (T : Small.Symbol Γ H) (r c ℓ : ℝ) (Φ : P → Small.Symbol Γ H)
    (β : AddChar Γ ℂ) (x w : Γ) (j : H) :
    system F π (mainBlock T r 0) c Φ β (phased F π U β x w j) - ℓ • phased F π U β x w j =
      atom F π β x w j + phased F π (residue F π U (mainBlock T r ℓ) c Φ) β x w j := by
  rw [← system_shift,phased_system]

def encoded (w : Γ) (i j : H) (ξ : AddChar Γ ℂ) (z : SieveRow F) :=
  (ξ - rowShift F π z) w * U (ξ - rowShift F π z) z i j

lemma phased_reindex (β : AddChar Γ ℂ) (v : X → Γ) (x : X) (w : Γ) (j : H)
    (y : SieveRow F) (i : H) :
    phased F π U β (v x) w j y i =
      rowShift F π y (v x) * ∑ z, realPhase F (centres F π v x) z *
        encoded F π U w i j (β + rowShift F π y) z := by
  symm
  rw [phased_eval,mul_sum]
  refine Fintype.sum_equiv (Equiv.subLeft y) _ _ fun z => ?_
  have he : β + rowShift F π (y-z) = β + rowShift F π y - rowShift F π z := by
    rw [rowShift_sub,add_sub_assoc]
  have hφ : realPhase F (centres F π v x) z = rowShift F π z (-v x) :=
    phase_eval F π z (-v x)
  simp only [show (Equiv.subLeft y) z = y-z from rfl,hφ,shiftPhase,encoded,sub_sub_cancel,he]
  rw [rowShift_sub,AddChar.sub_apply _ _ (v x)]
  ring

variable [Fintype Γ]

lemma phased_norm (β : AddChar Γ ℂ) (v : X → Γ) (x : X) (w : Γ) (j : H)
    (y : SieveRow F) (i : H) :
    ‖phased F π U β (v x) w j y i‖^2 =
      ‖∑ z, realPhase F (centres F π v x) z * encoded F π U w i j (β+rowShift F π y) z‖^2 := by
  rw [phased_reindex,norm_mul,AddChar.norm_apply,one_mul]

lemma encoded_sum [Fintype H] (w : Γ) (j : H) :
    (∑ ξ, ∑ i, ∑ z, ‖encoded F π U w i j ξ z‖^2) ≤ ∑ β, ∑ y, hs (U β y) := by
  have h1 (ξ) : (∑ i, ∑ z, ‖encoded F π U w i j ξ z‖^2) =
      ∑ z, vecSq ((U (ξ-rowShift F π z) z).col j) := by
    rw [sum_comm]
    simp only [encoded,norm_mul,AddChar.norm_apply,one_mul,vecSq]
    rfl
  simp_rw [h1]
  rw [sum_comm,sum_comm (f := fun β y => hs (U β y))]
  refine sum_le_sum fun y _ => ?_
  rw [show (∑ ξ, vecSq ((U (ξ-rowShift F π y) y).col j)) =
      ∑ β, vecSq ((U β y).col j) from Equiv.sum_comp (Equiv.subRight (rowShift F π y))
        (fun β => vecSq ((U β y).col j))]
  exact sum_le_sum fun β _ => single_le_sum (f := fun k => vecSq ((U β y).col k))
    (fun _ _ => vecSq_nn _) (mem_univ j)

structure Correlated (S : Finset X) (v : X → Γ)
    (𝒲 : Finset (Finset P)) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  orth : rowCorrelation F S (fun _ => 1) (centres F π v) 𝒲 η
  small : (realLabels F 𝒲).card * η ≤ (S.card : ℝ)

variable [Fintype H] {S : Finset X} {v : X → Γ} {𝒲 : Finset (Finset P)} {η : ℝ}

omit [Fintype H] in
lemma phased_crt (h : Correlated F π S v 𝒲 η)
    (hs : ∀ β y, U β y ≠ 0 → rowActive F y ∈ 𝒲)
    (w : Γ) (i j : H) (β : AddChar Γ ℂ) (y : SieveRow F) :
    (∑ x ∈ S, ‖phased F π U β (v x) w j y i‖^2) ≤
      2 * (S.card:ℝ) * ∑ z, ‖encoded F π U w i j (β+rowShift F π y) z‖^2 := by
  have hz (z) (hn : encoded F π U w i j (β + rowShift F π y) z ≠ 0) :=
    hs (β+rowShift F π y-rowShift F π z) z (fun e => hn (by simp [encoded,e]))
  have hh := realCRT_scalar F S (fun _ => 1) (centres F π v) h.nonneg h.orth
    (encoded F π U w i j (β+rowShift F π y)) hz
  simp only [one_mul,sum_const,nsmul_eq_mul,mul_one] at hh
  simp_rw [phased_norm]
  apply hh.trans
  exact mul_le_mul_of_nonneg_right (by linarith only [h.small]) (sum_nonneg fun _ _ => sq_nonneg _)

def sizeFactor (F : P → Type*) [∀ p, AddCommGroup (F p)] [∀ p, Fintype (F p)]
    (Γ : Type*) [Fintype Γ] (S : Finset X) : ℝ :=
  S.card * (Fintype.card Γ:ℝ) * Fintype.card (SieveRow F)

lemma phased_global (h : Correlated F π S v 𝒲 η)
    (hU : ∀ β y, U β y ≠ 0 → rowActive F y ∈ 𝒲)
    {Z : ℝ} (hZ : (∑ β, ∑ y, hs (U β y)) ≤ Z * Fintype.card Γ)
    (w : Γ) (j : H) :
    (∑ a ∈ S ×ˢ (univ : Finset (AddChar Γ ℂ)), rSq (phased F π U a.2 (v a.1) w j)) ≤
      2 * sizeFactor F Γ S * Z := by
  have he (y) :
      (∑ β, ∑ x ∈ S, vecSq (phased F π U β (v x) w j y)) ≤
        2 * (S.card:ℝ) * (Z * Fintype.card Γ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ((encoded_sum F π U w j).trans hZ)
      (by positivity : 0 ≤ 2 * (S.card:ℝ)))
    rw [← Equiv.sum_comp (Equiv.addRight (rowShift F π y))
        (fun ξ => ∑ i, ∑ z, ‖encoded F π U w i j ξ z‖^2),mul_sum]
    refine sum_le_sum fun β _ => ?_
    unfold vecSq
    rw [sum_comm,mul_sum]
    exact sum_le_sum fun i _ => phased_crt F π U h hU w i j β y
  rw [sum_product_right]
  simp only [rSq]
  conv_lhs =>
    arg 2
    ext β
    rw [sum_comm]
  rw [sum_comm]
  apply (sum_le_sum (s := univ) fun y _ => he y).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul,sizeFactor]
  ring


end
end Quartic7.Fock

end
