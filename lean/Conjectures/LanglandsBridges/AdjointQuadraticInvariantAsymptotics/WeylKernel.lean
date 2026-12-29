import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylCasimir

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

/-!
No semisimplicity hypothesis is needed. A nonzero weight of largest norm in
the kernel of the square would give a positive integral Casimir eigenvalue.
-/

open Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {a d : L} {μ : ι → L} {X : L → Matrix ι ι K} {v : ι → K}

def piece (μ : ι → L) (d : L) (v : ι → K) : ι → K :=
  fun i => if μ i = d then v i else 0

def OnWt (μ : ι → L) (d : L) (v : ι → K) : Prop := ∀ i, v i ≠ 0 → μ i = d

def InSq (μ : ι → L) (X : L → Matrix ι ι K) (v : ι → K) : Prop :=
  cas μ X *ᵥ cas μ X *ᵥ v = 0

omit [DecidableEq ι] [Fintype ι] in
theorem piece_on (d : L) (v : ι → K) : OnWt μ d (piece μ d v) := by
  intro i hi
  by_contra he
  exact hi (ite_eq_right he)

omit [DecidableEq ι] [Fintype ι] in
theorem OnWt.piece_eq (hv : OnWt μ d v) : piece μ d v = v := by
  funext i
  by_cases h : v i = 0
  · simp [piece,h]
  · rw [piece,ite_eq_left (hv i h)]

theorem RootRep.root_piece (hr : RootRep μ X) (ha : Rt a) (d : L) (v : ι → K) :
    X a *ᵥ piece μ d v = piece μ (d+a) (X a *ᵥ v) := by
  funext i
  change (∑ j, X a i j * piece μ d v j) = if μ i = d + a then ∑ j, X a i j * v j else 0
  by_cases hi : μ i = d+a
  · rw [ite_eq_left hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases he : X a i j = 0
    · rw [he,zero_mul,zero_mul]
    have hj := add_right_cancel ((hr.shift a ha i j he).symm.trans hi)
    rw [piece,ite_eq_left hj]
  · rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases he : X a i j = 0
    · rw [he,zero_mul]
    have hj : μ j ≠ d := fun h => hi ((hr.shift a ha i j he).trans (by rw [h]))
    rw [piece,ite_eq_right hj,mul_zero]

theorem RootRep.cas_piece (hr : RootRep μ X) (d : L) (v : ι → K) :
    cas μ X *ᵥ piece μ d v = piece μ d (cas μ X *ᵥ v) := by
  have hz (r : Root) :
      (X r.val * X (-r.val)) *ᵥ piece μ d v =
        piece μ d ((X r.val * X (-r.val)) *ᵥ v) := by
    rw [← mulVec_mulVec, hr.root_piece (rt_neg r.property), hr.root_piece r.property,
      neg_add_cancel_right, mulVec_mulVec]
  rw [cas, sub_mulVec, sum_mulVec, sub_mulVec, sum_mulVec]
  simp_rw [hz]
  funext i
  by_cases he : μ i = d <;>
    simp only [Pi.sub_apply, diagSq, mulVec_diagonal, Finset.sum_apply,
      piece, he, ite_true, ite_false, Finset.sum_const_zero, mul_zero, sub_zero]

theorem RootRep.root_weight (hr : RootRep μ X) (ha : Rt a) (hv : OnWt μ d v) :
    OnWt μ (d+a) (X a *ᵥ v) := by
  have h := hr.root_piece ha d v
  rw [hv.piece_eq] at h
  rw [h]
  exact piece_on _ _

theorem RootRep.square_piece (hr : RootRep μ X) (hv : InSq μ X v) (d : L) :
    InSq μ X (piece μ d v) := by
  rw [InSq] at hv ⊢
  rw [hr.cas_piece, hr.cas_piece, hv]
  funext i
  simp [piece]

theorem RootRep.square_root (hr : RootRep μ X) (ha : Rt a) (hv : InSq μ X v) :
    InSq μ X (X a *ᵥ v) := by
  have h (w : ι → K) : cas μ X *ᵥ X a *ᵥ w = X a *ᵥ cas μ X *ᵥ w := by
    rw [mulVec_mulVec, hr.cas_comm ha, ← mulVec_mulVec]
  rw [InSq] at hv ⊢
  rw [h,h,hv,mulVec_zero]

theorem OnWt.diag_apply (hv : OnWt μ d v) (f : L → K) :
    diagonal (fun i => f (μ i)) *ᵥ v = f d • v := by
  funext i
  rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases h : v i = 0
  · rw [h,mul_zero,mul_zero]
  rw [hv i h]

def TopWt (X : L → Matrix ι ι K) (d : L) (v : ι → K) : Prop :=
  ∀ a, Rt a → 0 ≤ ip a d → X a *ᵥ v = 0

theorem RootRep.pair_top (hr : RootRep μ X) (hv : OnWt μ d v)
    (ht : TopWt X d v) (ha : Rt a) :
    (X a * X (-a)) *ᵥ v = -((max (ip a d) 0 : ℤ) : K) • v := by
  rcases le_total 0 (ip a d) with he | he
  · have h := congrArg (fun M : Matrix ι ι K => M *ᵥ v) (hr.cor a ha)
    change (X (-a) * X a - X a * X (-a)) *ᵥ v = cartMat K μ a *ᵥ v at h
    rw [sub_mulVec, ← mulVec_mulVec, ht _ ha he, mulVec_zero, zero_sub, cartMat,
      hv.diag_apply (fun x => (ip a x : K))] at h
    rw [max_eq_left he, neg_smul, ← h, neg_neg]
  · have hn : 0 ≤ ip (-a) d := by rw [ip_neg_left]; omega
    rw [← mulVec_mulVec, ht _ (rt_neg ha) hn, mulVec_zero, max_eq_right he, Int.cast_zero,
      neg_zero, zero_smul]

def level (d : L) : ℤ := ip d d + ∑ r : Root, max (ip r.val d) 0

theorem level_pos (h : d ≠ 0) : 0 < level d :=
  (ip_pos h).trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => le_max_right _ _))

theorem RootRep.cas_top (hr : RootRep μ X) (hv : OnWt μ d v) (ht : TopWt X d v) :
    cas μ X *ᵥ v = (level d : K) • v := by
  rw [cas, sub_mulVec, sum_mulVec, diagSq, hv.diag_apply (fun u => (ip u u : K))]
  simp_rw [fun r : Root => hr.pair_top hv ht r.property]
  rw [← Finset.sum_smul, Finset.sum_neg_distrib, neg_smul, sub_neg_eq_add, level,
    Int.cast_add, Int.cast_sum, add_smul]

variable [CharZero K]

theorem RootRep.sq_zero_weight (hr : RootRep μ X) (hv : InSq μ X v) : OnWt μ 0 v := by
  intro j hj
  by_contra hn
  let s := Finset.univ.filter fun i => ∃ w : ι → K, InSq μ X w ∧ w i ≠ 0
  have hj' : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ j,v,hv,hj⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image s (fun i => ip (μ i) (μ i)) ⟨j,hj'⟩
  have hpos := (ip_pos hn).trans_le (hmax j hj')
  have hd : μ i ≠ 0 := by
    intro e
    rw [e, ip_zero_left] at hpos
    omega
  obtain ⟨w,hw,hwi⟩ := (Finset.mem_filter.mp hi).2
  let z := piece μ (μ i) w
  have hz : InSq μ X z := hr.square_piece hw _
  have hz' : z ≠ 0 := by
    intro e
    have h := congrFun e i
    simp [z,piece,hwi] at h
  have hp : OnWt μ (μ i) z := piece_on _ _
  have ht : TopWt X (μ i) z := by
    intro a ha he
    funext k
    by_contra h
    have hks : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hr.square_root ha hz,h⟩
    have hm := hmax k hks
    change ip (μ k) (μ k) ≤ ip (μ i) (μ i) at hm
    rw [(hr.root_weight ha hp) k h, ip_sq_add, ip_self ha, ip_comm (μ i) a] at hm
    omega
  have he : (level (μ i) : K) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt (level_pos hd))
  rw [InSq, hr.cas_top hp ht, mulVec_smul, hr.cas_top hp ht] at hz
  exact smul_ne_zero he (smul_ne_zero he hz') hz

theorem RootRep.sq_killed (hr : RootRep μ X) (hv : InSq μ X v) : v ∈ killed X := by
  intro a ha
  funext i
  by_contra h
  have h₀ := hr.sq_zero_weight (hr.square_root ha hv) i h
  have h₁ := (hr.root_weight ha (hr.sq_zero_weight hv)) i h
  rw [zero_add, h₀] at h₁
  exact rt_ne_zero ha h₁.symm

theorem RootRep.killed_cas (hr : RootRep μ X) (hv : v ∈ killed X) : cas μ X *ᵥ v = 0 := by
  have hp : OnWt μ 0 v := hr.zero_weight hv
  have ht : TopWt X 0 v := fun a ha _ => hv a ha
  rw [hr.cas_top hp ht]
  simp [level, ip_zero_right]

end AQ.Weyl
