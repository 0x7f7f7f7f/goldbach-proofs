import Mathlib
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.BaseAvg
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.SimplexPoisson
import Conjectures.EdgePublic.TothVolumeScaleDustMoments.DiscreteNetwork
import Conjectures.EdgePublic.TothKilledReturnKernelAndDissipation

open scoped BigOperators Classical
open MeasureTheory Filter Topology Set Matrix

namespace TothDust

/-! ### Section 1: Killed return kernel and dissipation transported to `X d l` -/

/-- Inner product on `X d l → ℝ`. -/
def ipX {d l : ℕ} (u v : X d l → ℝ) : ℝ :=
  ∑ x : X d l, u x * v x

/-- Indicator vector of a vertex subset `T : Finset (X d l)`. -/
def etaX {d l : ℕ} (T : Finset (X d l)) : X d l → ℝ :=
  fun x => if x ∈ T then 1 else 0

/-- Dirichlet / dissipation quadratic form on `X d l` for `(K, q)`. -/
noncomputable def dirFormX {d l : ℕ} (K : Matrix (X d l) (X d l) ℝ) (q : ℝ) (v : X d l → ℝ) : ℝ :=
  let U := (1 - q) • K
  ipX v (v - (1 / 2 : ℝ) • (U.mulVec v + U.transpose.mulVec v))

/-- Predicate that a matrix on `X d l` is doubly stochastic. -/
def isDoublyStoch {d l : ℕ} (K : Matrix (X d l) (X d l) ℝ) : Prop :=
  (∀ i j, 0 ≤ K i j) ∧ (∀ i, ∑ j, K i j = 1) ∧ (∀ j, ∑ i, K i j = 1)

lemma ipX_mulVec_eq_transpose {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) :
    (∑ i : α, u i * M.mulVec v i) = ∑ j : β, M.transpose.mulVec u j * v j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

lemma ipX_comm {d l : ℕ} (u v : X d l → ℝ) : ipX u v = ipX v u := by
  unfold ipX
  refine Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma ipX_nonneg {d l : ℕ} (u : X d l → ℝ) : 0 ≤ ipX u u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma ipX_add_left {d l : ℕ} (u v w : X d l → ℝ) :
    ipX (u + v) w = ipX u w + ipX v w := by
  unfold ipX
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => by simp [add_mul]

lemma ipX_add_right {d l : ℕ} (u v w : X d l → ℝ) :
    ipX u (v + w) = ipX u v + ipX u w := by
  unfold ipX
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => by simp [mul_add]

lemma ipX_sub_right {d l : ℕ} (u v w : X d l → ℝ) :
    ipX u (v - w) = ipX u v - ipX u w := by
  unfold ipX
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => by simp [mul_sub]

lemma ipX_smul_left {d l : ℕ} (c : ℝ) (u v : X d l → ℝ) :
    ipX (c • u) v = c * ipX u v := by
  unfold ipX
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by simp [mul_assoc]

lemma ipX_smul_right {d l : ℕ} (c : ℝ) (u v : X d l → ℝ) :
    ipX u (c • v) = c * ipX u v := by
  unfold ipX
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by simp; ring

/-- Transported unique killed return vector `f : X d l → ℝ` from `TothKilledReturnKernelAndDissipation`. -/
noncomputable def retVecX {d l : ℕ} (K : Matrix (X d l) (X d l) ℝ) (q : ℝ)
    (T : Finset (X d l)) : X d l → ℝ :=
  if h : isDoublyStoch K ∧ 0 < q ∧ q < 1 ∧ T.Nonempty then
    let e := xEquiv d l
    let K' : Matrix (Fin (V d l)) (Fin (V d l)) ℝ := fun i j => K (e.symm i) (e.symm j)
    let T' : Finset (Fin (V d l)) := T.image e
    have hK'0 : ∀ i j, 0 ≤ K' i j := fun i j => h.1.1 _ _
    have hK'r : ∀ i, ∑ j, K' i j = 1 := fun i => by
      dsimp only [K']; rw [e.symm.sum_comp (fun y => K (e.symm i) y)]; exact h.1.2.1 _
    have hK'c : ∀ j, ∑ i, K' i j = 1 := fun j => by
      dsimp only [K']; rw [e.symm.sum_comp (fun x => K x (e.symm j))]; exact h.1.2.2 _
    have hT' : T'.Nonempty := h.2.2.2.image e
    let hex := (Conjectures.EdgePublic.TothKilledReturnKernelAndDissipation
      (V d l) K' q T' hK'0 hK'r hK'c h.2.1 h.2.2.1 hT').2
    fun x => Classical.choose hex (e x)
  else 0

theorem killedReturnKernel_X {d l : ℕ} {K : Matrix (X d l) (X d l) ℝ} {q : ℝ}
    {T : Finset (X d l)} (hK : isDoublyStoch K) (hq0 : 0 < q) (hq1 : q < 1)
    (hT : T.Nonempty) :
    let U := (1 - q) • K
    let η := etaX T
    let f := retVecX K q T
    let g := f - η
    (∀ v : X d l → ℝ, q * ipX v v ≤ dirFormX K q v) ∧
    (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
    (∀ x ∈ T, f x = 1) ∧
    (∀ x, x ∉ T → f x = U.transpose.mulVec f x) ∧
    (∀ h : X d l → ℝ, (∀ x ∈ T, h x = 1) →
      (∀ x, x ∉ T → h x = U.transpose.mulVec h x) → h = f) ∧
    (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
    (∀ x ∈ T, g x = 0) ∧
    ipX (U.mulVec η) f = (T.card : ℝ) - dirFormX K q f ∧
    ipX (U.mulVec η) f = ipX (U.mulVec η) η +
      ipX ((U + U.transpose).mulVec η) g - dirFormX K q g ∧
    (∀ (back : Bool),
      let W := if back then U.transpose else U
      ipX g g - ipX (W.mulVec g) (W.mulVec g) =
        2 * dirFormX K q g - ipX (g - W.mulVec g) (g - W.mulVec g)) ∧
    (∀ (back : Bool) (n : ℕ)
      (τ : Fin (n + 1) → ℝ) (edge : Fin (n + 1) → X d l → X d l → Bool)
      (perm : Fin n → Equiv.Perm (X d l))
      (Y : Fin (n + 1) → ℝ → X d l → ℝ),
      let W := if back then U.transpose else U
      let heat := fun (j : Fin (n + 1)) (v : X d l → ℝ) =>
        (1 / 2 : ℝ) * ∑ x : X d l, ∑ y : X d l, if edge j x y then (v x - v y) ^ 2 else 0
      (∀ j, 0 ≤ τ j) →
      (∀ j x y, edge j x y = edge j y x) →
      (∀ j, ContinuousOn (Y j) (Set.Icc 0 (τ j))) →
      (∀ j t, t ∈ Set.Ioo 0 (τ j) → ∀ x,
        HasDerivAt (fun s => Y j s x)
          (∑ y : X d l, if edge j x y then Y j t y - Y j t x else 0) t) →
      Y 0 0 = g →
      (∀ j : Fin n, ∀ x,
        Y j.succ 0 x = Y (Fin.castSucc j) (τ (Fin.castSucc j)) (perm j x)) →
      (1 - q) • Y (Fin.last n) (τ (Fin.last n)) = W.mulVec g →
      (∀ j t, t ∈ Set.Ioo 0 (τ j) →
        HasDerivAt (fun s => ipX (Y j s) (Y j s)) (-2 * heat j (Y j t)) t) ∧
      (∑ j, ∫ t in (0 : ℝ)..τ j, heat j (Y j t)) ≤ dirFormX K q g) := by
  intro U η f g
  let e := xEquiv d l
  let K' : Matrix (Fin (V d l)) (Fin (V d l)) ℝ := fun i j => K (e.symm i) (e.symm j)
  let T' : Finset (Fin (V d l)) := T.image e
  let η' : Fin (V d l) → ℝ := fun i => if i ∈ T' then 1 else 0
  have hK'0 : ∀ i j, 0 ≤ K' i j := fun i j => hK.1 _ _
  have hK'r : ∀ i, ∑ j, K' i j = 1 := fun i => by
    dsimp only [K']; rw [e.symm.sum_comp (fun y => K (e.symm i) y)]; exact hK.2.1 _
  have hK'c : ∀ j, ∑ i, K' i j = 1 := fun j => by
    dsimp only [K']; rw [e.symm.sum_comp (fun x => K x (e.symm j))]; exact hK.2.2 _
  have hT' : T'.Nonempty := hT.image e
  have hcond : isDoublyStoch K ∧ 0 < q ∧ q < 1 ∧ T.Nonempty := ⟨hK, hq0, hq1, hT⟩
  have hmain := Conjectures.EdgePublic.TothKilledReturnKernelAndDissipation
    (V d l) K' q T' hK'0 hK'r hK'c hq0 hq1 hT'
  set f' : Fin (V d l) → ℝ := Classical.choose hmain.2
  have hf'_spec := Classical.choose_spec hmain.2
  have hf_eq : f = fun x => f' (e x) := by
    dsimp only [f, retVecX]
    rw [dite_eq_left hcond]
  have hmemT' (x : X d l) : e x ∈ T' ↔ x ∈ T := by
    simp only [T', Finset.mem_image, e.injective.eq_iff, exists_eq_right]
  have hcardT' : T'.card = T.card := Finset.card_image_of_injective T e.injective
  have hip_eq (u v : X d l → ℝ) :
      ipX u v = ∑ i : Fin (V d l), u (e.symm i) * v (e.symm i) := by
    unfold ipX; exact (e.symm.sum_comp (fun x => u x * v x)).symm
  have hmulVec_eq (v : X d l → ℝ) (i : Fin (V d l)) :
      (((1 - q) • K').mulVec (fun j => v (e.symm j))) i = U.mulVec v (e.symm i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, K', U]
    exact e.symm.sum_comp (fun y => (1 - q) * K (e.symm i) y * v y)
  have hmulVecT_eq (v : X d l → ℝ) (i : Fin (V d l)) :
      ((((1 - q) • K').transpose).mulVec (fun j => v (e.symm j))) i =
        U.transpose.mulVec v (e.symm i) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply,
      smul_eq_mul, K', U]
    exact e.symm.sum_comp (fun y => (1 - q) * K y (e.symm i) * v y)
  have hD_eq (v : X d l → ℝ) :
      dirFormX K q v =
        ∑ i : Fin (V d l), v (e.symm i) *
          (v (e.symm i) - (1 / 2 : ℝ) *
            ((((1 - q) • K').mulVec (fun j => v (e.symm j))) i +
             ((((1 - q) • K').transpose).mulVec (fun j => v (e.symm j))) i)) := by
    unfold dirFormX
    rw [hip_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hmulVec_eq, hmulVecT_eq, U]
  have heta_eq (i : Fin (V d l)) : η (e.symm i) = η' i := by
    dsimp only [η, etaX, η']
    have : e.symm i ∈ T ↔ i ∈ T' := by rw [← hmemT', e.apply_symm_apply]
    simp only [this]
  have heta_fun : (fun j => η (e.symm j)) = η' := funext heta_eq
  have hf_symm (i : Fin (V d l)) : f (e.symm i) = f' i := by
    simp only [hf_eq, e.apply_symm_apply]
  have hf_fun : (fun j => f (e.symm j)) = f' := funext hf_symm
  have hg_symm (i : Fin (V d l)) : g (e.symm i) = (f' - η') i := by
    dsimp only [g]; rw [Pi.sub_apply, hf_symm, heta_eq]; rfl
  have hg_fun : (fun j => g (e.symm j)) = f' - η' := funext hg_symm
  rcases hf'_spec with ⟨_, hf'_bnd, hf'_T, hf'_notT, hf'_uniq, hg'_bnd, hg'_T,
    hquad1, hquad2, hdiss, hheat⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hip_eq, hD_eq]
    exact hmain.1 (fun i => v (e.symm i))
  · intro x; simp only [hf_eq]; exact hf'_bnd (e x)
  · intro x hx; simp only [hf_eq]; exact hf'_T (e x) ((hmemT' x).mpr hx)
  · intro x hx
    have hx' : e x ∉ T' := mt (hmemT' x).mp hx
    have h1 := hf'_notT (e x) hx'
    have h2 := hmulVecT_eq f (e x)
    rw [e.symm_apply_apply, hf_fun] at h2
    rw [← h2, hf_eq]
    exact h1
  · intro h hhT hhnotT
    let h' : Fin (V d l) → ℝ := fun i => h (e.symm i)
    have hh'eq : h' = f' := hf'_uniq h'
      (fun i hi => hhT (e.symm i) (by rw [← hmemT', e.apply_symm_apply]; exact hi))
      (fun i hi => by
        have hxi : e.symm i ∉ T := by rw [← hmemT', e.apply_symm_apply]; exact hi
        dsimp only [h']
        rw [hhnotT _ hxi, ← hmulVecT_eq h i])
    funext x
    rw [hf_eq, ← hh'eq]
    simp [h']
  · intro x
    have h1 := hg'_bnd (e x)
    have : g x = (f' - η') (e x) := by simpa [e.symm_apply_apply] using hg_symm (e x)
    rw [this]; exact h1
  · intro x hx
    have h1 := hg'_T (e x) ((hmemT' x).mpr hx)
    have : g x = (f' - η') (e x) := by simpa [e.symm_apply_apply] using hg_symm (e x)
    rw [this]; exact h1
  · rw [hip_eq, hD_eq, ← hcardT']
    have hL : (∑ i : Fin (V d l), U.mulVec η (e.symm i) * f (e.symm i)) =
        ∑ i : Fin (V d l), (((1 - q) • K').mulVec η') i * f' i :=
      Finset.sum_congr rfl fun i _ => by rw [hf_symm, ← hmulVec_eq η i, heta_fun]
    have hD : (∑ i : Fin (V d l), f (e.symm i) *
          (f (e.symm i) - (1 / 2 : ℝ) *
            ((((1 - q) • K').mulVec (fun j => f (e.symm j))) i +
             ((((1 - q) • K').transpose).mulVec (fun j => f (e.symm j))) i))) =
        ∑ i : Fin (V d l), f' i *
          (f' i - (1 / 2 : ℝ) *
            ((((1 - q) • K').mulVec f') i + ((((1 - q) • K').transpose).mulVec f') i)) := by
      rw [hf_fun]
      exact Finset.sum_congr rfl fun i _ => by rw [hf_symm]
    rw [hL, hD]
    exact hquad1
  · rw [hip_eq, hip_eq, hip_eq, hD_eq]
    have h1 : (∑ i : Fin (V d l), U.mulVec η (e.symm i) * f (e.symm i)) =
        ∑ i : Fin (V d l), (((1 - q) • K').mulVec η') i * f' i :=
      Finset.sum_congr rfl fun i _ => by rw [hf_symm, ← hmulVec_eq η i, heta_fun]
    have h2 : (∑ i : Fin (V d l), U.mulVec η (e.symm i) * η (e.symm i)) =
        ∑ i : Fin (V d l), (((1 - q) • K').mulVec η') i * η' i :=
      Finset.sum_congr rfl fun i _ => by rw [heta_eq, ← hmulVec_eq η i, heta_fun]
    have h3 : (∑ i : Fin (V d l), (U + U.transpose).mulVec η (e.symm i) * g (e.symm i)) =
        ∑ i : Fin (V d l),
          ((((1 - q) • K') + ((1 - q) • K').transpose).mulVec η') i * (f' - η') i :=
      Finset.sum_congr rfl fun i _ => by
        rw [hg_symm, Matrix.add_mulVec, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply,
          ← hmulVec_eq η i, ← hmulVecT_eq η i, heta_fun]
    have h4 : (∑ i : Fin (V d l), g (e.symm i) *
          (g (e.symm i) - (1 / 2 : ℝ) *
            ((((1 - q) • K').mulVec (fun j => g (e.symm j))) i +
             ((((1 - q) • K').transpose).mulVec (fun j => g (e.symm j))) i))) =
        ∑ i : Fin (V d l), (f' - η') i *
          ((f' - η') i - (1 / 2 : ℝ) *
            ((((1 - q) • K').mulVec (f' - η')) i +
             ((((1 - q) • K').transpose).mulVec (f' - η')) i)) := by
      rw [hg_fun]
      exact Finset.sum_congr rfl fun i _ => by rw [hg_symm]
    rw [h1, h2, h3, h4]
    exact hquad2
  · intro back
    dsimp only
    rw [hip_eq, hip_eq, hip_eq, hD_eq]
    have hW (i : Fin (V d l)) :
        (if back then U.transpose else U).mulVec g (e.symm i) =
        (if back then ((1 - q) • K').transpose else (1 - q) • K').mulVec (f' - η') i := by
      cases back
      · simp only [Bool.false_eq_true, ↓reduceIte, ← hmulVec_eq g i, hg_fun]
      · simp only [↓reduceIte, ← hmulVecT_eq g i, hg_fun]
    have hgg : (∑ i : Fin (V d l), g (e.symm i) * g (e.symm i)) =
        ∑ i : Fin (V d l), (f' - η') i * (f' - η') i :=
      Finset.sum_congr rfl fun i _ => by rw [hg_symm]
    have hWW : (∑ i : Fin (V d l),
          (if back then U.transpose else U).mulVec g (e.symm i) *
          (if back then U.transpose else U).mulVec g (e.symm i)) =
        ∑ i : Fin (V d l),
          (if back then ((1 - q) • K').transpose else (1 - q) • K').mulVec (f' - η') i *
          (if back then ((1 - q) • K').transpose else (1 - q) • K').mulVec (f' - η') i :=
      Finset.sum_congr rfl fun i _ => by rw [hW]
    have hD_g : (∑ i : Fin (V d l), g (e.symm i) *
          (g (e.symm i) - (1 / 2 : ℝ) *
            ((((1 - q) • K').mulVec (fun j => g (e.symm j))) i +
             ((((1 - q) • K').transpose).mulVec (fun j => g (e.symm j))) i))) =
        ∑ i : Fin (V d l), (f' - η') i *
          ((f' - η') i - (1 / 2 : ℝ) *
            ((((1 - q) • K').mulVec (f' - η')) i +
             ((((1 - q) • K').transpose).mulVec (f' - η')) i)) := by
      rw [hg_fun]; exact Finset.sum_congr rfl fun i _ => by rw [hg_symm]
    have hsub : (∑ i : Fin (V d l),
          (g - (if back then U.transpose else U).mulVec g) (e.symm i) *
          (g - (if back then U.transpose else U).mulVec g) (e.symm i)) =
        ∑ i : Fin (V d l),
          ((f' - η') - (if back then ((1 - q) • K').transpose else (1 - q) • K').mulVec (f' - η')) i *
          ((f' - η') - (if back then ((1 - q) • K').transpose else (1 - q) • K').mulVec (f' - η')) i :=
      Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply, hg_symm, hW]
    rw [hgg, hWW, hD_g, hsub]
    exact hdiss back
  · intro back n τ edge perm Y W heat hτ hsym hcont hderiv hY0 hYjump hYlast
    let edge' : Fin (n + 1) → Fin (V d l) → Fin (V d l) → Bool :=
      fun j i k => edge j (e.symm i) (e.symm k)
    let perm' : Fin n → Equiv.Perm (Fin (V d l)) :=
      fun j => e.symm.trans ((perm j).trans e)
    let Y' : Fin (n + 1) → ℝ → Fin (V d l) → ℝ :=
      fun j t i => Y j t (e.symm i)
    have hcont' : ∀ j, ContinuousOn (Y' j) (Set.Icc 0 (τ j)) := fun j =>
      (continuous_pi fun i => continuous_apply (e.symm i)).comp_continuousOn (hcont j)
    have hderiv' : ∀ j t, t ∈ Set.Ioo 0 (τ j) → ∀ i,
        HasDerivAt (fun s => Y' j s i)
          (∑ k : Fin (V d l), if edge' j i k then Y' j t k - Y' j t i else 0) t := by
      intro j t ht i
      have hd1 := hderiv j t ht (e.symm i)
      have hsum_eq : (∑ k : Fin (V d l), if edge' j i k then Y' j t k - Y' j t i else 0) =
          ∑ y : X d l, if edge j (e.symm i) y then Y j t y - Y j t (e.symm i) else 0 :=
        e.symm.sum_comp (fun y => if edge j (e.symm i) y then Y j t y - Y j t (e.symm i) else 0)
      rw [hsum_eq]; exact hd1
    have hY0' : Y' 0 0 = f' - η' := by
      funext i; dsimp only [Y']; rw [hY0, hg_symm]
    have hYjump' : ∀ j : Fin n, ∀ i,
        Y' j.succ 0 i = Y' (Fin.castSucc j) (τ (Fin.castSucc j)) (perm' j i) := by
      intro j i
      dsimp only [Y', perm']
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hYjump j (e.symm i)
    have hYlast' : (1 - q) • Y' (Fin.last n) (τ (Fin.last n)) =
        (if back then ((1 - q) • K').transpose else (1 - q) • K').mulVec (f' - η') := by
      funext i
      have h1 := congrFun hYlast (e.symm i)
      simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
      dsimp only [Y', W] at h1 ⊢
      rw [h1]
      cases back
      · simp only [Bool.false_eq_true, ↓reduceIte, ← hmulVec_eq g i, hg_fun]
      · simp only [↓reduceIte, ← hmulVecT_eq g i, hg_fun]
    have hres := hheat back n τ edge' perm' Y' hτ (fun j i k => hsym j _ _)
      hcont' hderiv' hY0' hYjump' hYlast'
    have hheat_eq (j : Fin (n + 1)) (t : ℝ) :
        heat j (Y j t) =
        ((1 / 2 : ℝ) * ∑ i : Fin (V d l), ∑ k : Fin (V d l),
          if edge' j i k then (Y' j t i - Y' j t k) ^ 2 else 0) := by
      dsimp only [heat]
      congr 1
      rw [← e.symm.sum_comp (fun x => ∑ y : X d l, if edge j x y then (Y j t x - Y j t y) ^ 2 else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (e.symm.sum_comp (fun y => if edge j (e.symm i) y then (Y j t (e.symm i) - Y j t y) ^ 2 else 0)).symm
    constructor
    · intro j t ht
      have h1 := hres.1 j t ht
      rw [hheat_eq j t]
      convert h1 using 1
      funext s; exact hip_eq (Y j s) (Y j s)
    · have h2 := hres.2
      have hD_g : dirFormX K q g =
          ∑ i : Fin (V d l), (f' - η') i *
            ((f' - η') i - (1 / 2 : ℝ) *
              ((((1 - q) • K').mulVec (f' - η')) i +
               ((((1 - q) • K').transpose).mulVec (f' - η')) i)) := by
        rw [hD_eq, hg_fun]
        exact Finset.sum_congr rfl fun i _ => by rw [hg_symm]
      rw [hD_g]
      calc (∑ j, ∫ t in (0 : ℝ)..τ j, heat j (Y j t))
          = ∑ j, ∫ t in (0 : ℝ)..τ j,
              (1 / 2 : ℝ) * ∑ i : Fin (V d l), ∑ k : Fin (V d l),
                if edge' j i k then (Y' j t i - Y' j t k) ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            exact intervalIntegral.integral_congr fun t _ => hheat_eq j t
        _ ≤ _ := h2

/-- Lipschitz / stability estimate for `retVecX` in the kernel `K`. -/
lemma norm_retVecX_sub_le {d l : ℕ} {K₁ K₂ : Matrix (X d l) (X d l) ℝ} {q : ℝ}
    {T : Finset (X d l)} (hK₁ : isDoublyStoch K₁) (hK₂ : isDoublyStoch K₂)
    (hq0 : 0 < q) (hq1 : q < 1) (hT : T.Nonempty) :
    q * ‖retVecX K₁ q T - retVecX K₂ q T‖ ≤
      (1 - q) * ‖(K₁.transpose - K₂.transpose).mulVec (retVecX K₂ q T)‖ := by
  have h1 := killedReturnKernel_X hK₁ hq0 hq1 hT
  have h2 := killedReturnKernel_X hK₂ hq0 hq1 hT
  set f₁ := retVecX K₁ q T
  set f₂ := retVecX K₂ q T
  have hdiff_le : ‖f₁ - f₂‖ ≤
      (1 - q) * ‖f₁ - f₂‖ + (1 - q) * ‖(K₁.transpose - K₂.transpose).mulVec f₂‖ := by
    refine (pi_norm_le_iff_of_nonneg (by
      have h1q : 0 ≤ 1 - q := by linarith
      positivity)).mpr fun x => ?_
    by_cases hx : x ∈ T
    · have hf1 : f₁ x = 1 := h1.2.2.1 x hx
      have hf2 : f₂ x = 1 := h2.2.2.1 x hx
      simp only [Pi.sub_apply, hf1, hf2, sub_self, norm_zero]
      have h1q : 0 ≤ 1 - q := by linarith
      positivity
    · have hf1 : f₁ x = (((1 - q) • K₁).transpose).mulVec f₁ x := h1.2.2.2.1 x hx
      have hf2 : f₂ x = (((1 - q) • K₂).transpose).mulVec f₂ x := h2.2.2.2.1 x hx
      have hsplit : f₁ x - f₂ x =
          (1 - q) * K₁.transpose.mulVec (f₁ - f₂) x +
          (1 - q) * (K₁.transpose - K₂.transpose).mulVec f₂ x := by
        rw [hf1, hf2]
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.smul_apply,
          Matrix.sub_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ => by ring
      have h1q : 0 ≤ 1 - q := by linarith
      have hterm1 : ‖(1 - q) * K₁.transpose.mulVec (f₁ - f₂) x‖ ≤ (1 - q) * ‖f₁ - f₂‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1q]
        refine mul_le_mul_of_nonneg_left ?_ h1q
        calc |K₁.transpose.mulVec (f₁ - f₂) x|
            ≤ ∑ y : X d l, |K₁ y x * (f₁ - f₂) y| := by
              simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using
                Finset.abs_sum_le_sum_abs (fun y => K₁ y x * (f₁ - f₂) y) Finset.univ
          _ ≤ ∑ y : X d l, K₁ y x * ‖f₁ - f₂‖ := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [abs_mul, abs_of_nonneg (hK₁.1 y x)]
              exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (f₁ - f₂) y) (hK₁.1 y x)
          _ = (∑ y : X d l, K₁ y x) * ‖f₁ - f₂‖ := (Finset.sum_mul _ _ _).symm
          _ = ‖f₁ - f₂‖ := by rw [hK₁.2.2 x, one_mul]
      have hterm2 : ‖(1 - q) * (K₁.transpose - K₂.transpose).mulVec f₂ x‖ ≤
          (1 - q) * ‖(K₁.transpose - K₂.transpose).mulVec f₂‖ := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1q]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ x) h1q
      change ‖f₁ x - f₂ x‖ ≤ _
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  linarith

/-- Continuity of `retVecX` along doubly stochastic kernels `K_n → K`. -/
lemma tendsto_retVecX {d l : ℕ} {Kn : ℕ → Matrix (X d l) (X d l) ℝ}
    {K : Matrix (X d l) (X d l) ℝ} {q : ℝ} {T : Finset (X d l)}
    (hKn : ∀ n, isDoublyStoch (Kn n)) (hK : isDoublyStoch K)
    (hq0 : 0 < q) (hq1 : q < 1) (hT : T.Nonempty)
    (hlim : ∀ i j, Tendsto (fun n => Kn n i j) atTop (nhds (K i j))) :
    Tendsto (fun n => retVecX (Kn n) q T) atTop (nhds (retVecX K q T)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ n, ‖retVecX (Kn n) q T - retVecX K q T‖ ≤
      ((1 - q) / q) * ‖((Kn n).transpose - K.transpose).mulVec (retVecX K q T)‖ := fun n => by
    have h1 := norm_retVecX_sub_le (hKn n) hK hq0 hq1 hT
    rw [div_mul_eq_mul_div, le_div_iff₀ hq0, mul_comm]
    exact h1
  have hmv_zero : Tendsto (fun n => ((Kn n).transpose - K.transpose).mulVec (retVecX K q T))
      atTop (nhds 0) := by
    rw [tendsto_pi_nhds]
    intro x
    have hsum : Tendsto (fun n => ∑ y : X d l, (Kn n y x - K y x) * retVecX K q T y)
        atTop (nhds (∑ y : X d l, (K y x - K y x) * retVecX K q T y)) := by
      have hfin : ∀ (A : Finset (X d l)),
          Tendsto (fun n => ∑ y ∈ A, (Kn n y x - K y x) * retVecX K q T y)
            atTop (nhds (∑ y ∈ A, (K y x - K y x) * retVecX K q T y)) := by
        intro A
        induction A using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (((hlim a x).sub tendsto_const_nhds).mul tendsto_const_nhds).add ih
      exact hfin Finset.univ
    simpa [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply] using hsum
  have hnorm_zero : Tendsto (fun n => ((1 - q) / q) *
      ‖((Kn n).transpose - K.transpose).mulVec (retVecX K q T)‖) atTop (nhds 0) := by
    have h1 := (hmv_zero.norm).const_mul ((1 - q) / q)
    simpa using h1
  exact squeeze_zero (fun _ => norm_nonneg _) hbound hnorm_zero

lemma ipX_U_eta_retVecX_bounds {d l : ℕ} {K : Matrix (X d l) (X d l) ℝ} {q : ℝ}
    {T : Finset (X d l)} (hK : isDoublyStoch K) (hq0 : 0 < q) (hq1 : q < 1)
    (hT : T.Nonempty) :
    0 ≤ ipX (((1 - q) • K).mulVec (etaX T)) (retVecX K q T) ∧
      ipX (((1 - q) • K).mulVec (etaX T)) (retVecX K q T) ≤ (T.card : ℝ) := by
  have hk := killedReturnKernel_X hK hq0 hq1 hT
  have h1q : 0 ≤ 1 - q := by linarith
  constructor
  · unfold ipX
    refine Finset.sum_nonneg fun x _ => mul_nonneg ?_ (hk.2.1 x).1
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg h1q (hK.1 x y)) ?_
    unfold etaX; split_ifs <;> norm_num
  · rw [hk.2.2.2.2.2.2.2.1]
    have hD : 0 ≤ dirFormX K q (retVecX K q T) :=
      le_trans (mul_nonneg hq0.le (ipX_nonneg _)) (hk.1 (retVecX K q T))
    linarith

/-! ### Section 2: Discrete exposure geometry on the `S`-slice layered network -/

/-- Permutation matrix on `X d l` with `(y, x)` entry `1` iff `σ x = y`. -/
def permMatX {d l : ℕ} (σ : Equiv.Perm (X d l)) : Matrix (X d l) (X d l) ℝ :=
  fun y x => if σ x = y then 1 else 0

lemma isDoublyStoch_permMatX {d l : ℕ} (σ : Equiv.Perm (X d l)) :
    isDoublyStoch (permMatX σ) := by
  refine ⟨fun i j => by unfold permMatX; split_ifs <;> norm_num, fun i => ?_, fun j => ?_⟩
  · unfold permMatX
    rw [Finset.sum_eq_single (σ⁻¹ i)]
    · simp
    · intro b _ hne
      have : σ b ≠ i := fun h => hne (by simp [← h])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · unfold permMatX
    rw [Finset.sum_eq_single (σ j)]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h

lemma isDoublyStoch_one {d l : ℕ} :
    isDoublyStoch (1 : Matrix (X d l) (X d l) ℝ) := by
  have : (1 : Matrix (X d l) (X d l) ℝ) = permMatX 1 := by
    ext i j; simp [Matrix.one_apply, permMatX, eq_comm]
  rw [this]; exact isDoublyStoch_permMatX 1

lemma isDoublyStoch_mul {d l : ℕ} {A B : Matrix (X d l) (X d l) ℝ}
    (hA : isDoublyStoch A) (hB : isDoublyStoch B) :
    isDoublyStoch (A * B) := by
  refine ⟨fun i j => Finset.sum_nonneg fun k _ => mul_nonneg (hA.1 i k) (hB.1 k j),
    fun i => ?_, fun j => ?_⟩
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ k, ∑ j, A i k * B k j
        = ∑ k, A i k * ∑ j, B k j := Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k, A i k * 1 := Finset.sum_congr rfl fun k _ => by rw [hB.2.1 k]
      _ = 1 := by simp [hA.2.1 i]
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    calc ∑ k, ∑ i, A i k * B k j
        = ∑ k, (∑ i, A i k) * B k j := Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ k, 1 * B k j := Finset.sum_congr rfl fun k _ => by rw [hA.2.2 k]
      _ = 1 := by simp [hB.2.2 j]

lemma isDoublyStoch_list_prod {d l : ℕ} (L : List (Matrix (X d l) (X d l) ℝ))
    (hL : ∀ M ∈ L, isDoublyStoch M) :
    isDoublyStoch L.prod := by
  induction L with
  | nil => simpa using isDoublyStoch_one
  | cons M tl ih =>
    rw [List.prod_cons]
    exact isDoublyStoch_mul (hL M List.mem_cons_self)
      (ih fun N hN => hL N (List.mem_cons_of_mem _ hN))

lemma isDoublyStoch_convex {d l : ℕ} {A B : Matrix (X d l) (X d l) ℝ} {p : ℝ}
    (hA : isDoublyStoch A) (hB : isDoublyStoch B) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    isDoublyStoch ((1 - p) • A + p • B) := by
  have h1p : 0 ≤ 1 - p := by linarith
  refine ⟨fun i j => add_nonneg (mul_nonneg h1p (hA.1 i j)) (mul_nonneg hp0 (hB.1 i j)),
    fun i => ?_, fun j => ?_⟩
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hA.2.1 i, hB.2.1 i]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hA.2.2 j, hB.2.2 j]
    ring

/-- Orbit periodicity bound on `Fin n` for any function. -/
lemma orbitBound_fin {n : ℕ} (f : Fin n → Fin n) (x : Fin n) (k : ℕ) :
    ∃ i ∈ Finset.range (n + 1), (f^[i]) x = (f^[k]) x := by
  obtain ⟨a, b, hab, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n + 1) => (f^[i.val]) x) (by simp)
  have hpair : ∃ i j : ℕ, i < j ∧ j ≤ n ∧ (f^[i]) x = (f^[j]) x := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a.val, b.val, h, Nat.le_of_lt_succ b.isLt, e⟩
    · exact ⟨b.val, a.val, h, Nat.le_of_lt_succ a.isLt, e.symm⟩
  obtain ⟨i, j, hij, hj, he⟩ := hpair
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ n
    · exact ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
    · obtain ⟨t, ht, et⟩ := ih (k - j + i) (by omega)
      refine ⟨t, ht, et.trans ?_⟩
      rw [Function.iterate_add_apply, he, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (by omega : j ≤ k)]

/-- Positive return time of a permutation on a finite type. -/
lemma exists_pos_iterate_eq_of_perm {α : Type*} [Fintype α] (π : Equiv.Perm α) (x : α) :
    ∃ r : ℕ, 0 < r ∧ r ≤ Fintype.card α ∧ ((fun z => π z)^[r]) x = x := by
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) => ((fun z => π z)^[i.val]) x) (by simp)
  have hlt : ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card α ∧
      ((fun z => π z)^[i]) x = ((fun z => π z)^[j]) x := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a.val, b.val, h, Nat.le_of_lt_succ b.isLt, heq⟩
    · exact ⟨b.val, a.val, h, Nat.le_of_lt_succ a.isLt, heq.symm⟩
  obtain ⟨i, j, hij, hj, hfeq⟩ := hlt
  refine ⟨j - i, by omega, by omega, ?_⟩
  have hdecomp : ((fun z => π z)^[j]) x = ((fun z => π z)^[i]) (((fun z => π z)^[j - i]) x) := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]
  rw [hdecomp] at hfeq
  exact (π.injective.iterate i) hfeq.symm

/-- Product mass of a switch assignment `ω : Fin (netSwitches d l S) → Bool`. -/
noncomputable def swMass (d l S : ℕ) (β q : ℝ) (ω : Fin (netSwitches d l S) → Bool) : ℝ :=
  ∏ j : Fin (netSwitches d l S),
    if ω j then swProb d l S β q j else 1 - swProb d l S β q j

lemma swMass_pos {d l S : ℕ} {β q : ℝ} (hS : 1 ≤ S) (hβ : 0 < β) (hq0 : 0 < q) (hq1 : q < 1)
    (ω : Fin (netSwitches d l S) → Bool) :
    0 < swMass d l S β q ω := by
  unfold swMass
  refine Finset.prod_pos fun j _ => ?_
  unfold swProb
  cases (mEnc d l S).symm j
  · have hpos : 0 < β / (S : ℝ) := div_pos hβ (by exact_mod_cast hS)
    have hexp_pos : 0 < Real.exp (-(β / (S : ℝ))) := Real.exp_pos _
    have hexp_lt : Real.exp (-(β / (S : ℝ))) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hpos)
    cases ω j <;> simp <;> linarith
  · cases ω j <;> simp <;> linarith

/-- Blocked vertices `B` in the `S`-slice layered network. -/
noncomputable def discBlocked (d l S : ℕ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) : Finset (Fin (netVerts d l S)) :=
  Finset.univ.filter fun v =>
    decide (∀ k ∈ Finset.range (netVerts d l S + 1),
      ((fun z => layeredNet d l S ω z)^[k]) v ∉ layeredPinSet d l S T)

/-- Exposed switches `J = used(B)` touching `B`. -/
noncomputable def discUsed (d l S : ℕ) (B : Finset (Fin (netVerts d l S))) :
    Finset (Fin (netSwitches d l S)) :=
  Finset.univ.filter fun j => decide (swA d l S j ∈ B ∨ swB d l S j ∈ B)

/-- Complete exposure `(B, {(j, ω j) | j ∈ used(B)})`. -/
noncomputable def discExposure (d l S : ℕ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) :=
  (discBlocked d l S T ω, (discUsed d l S (discBlocked d l S T ω)).image fun j => (j, ω j))

/-- Blocked sites at layer `k` of the `S`-slice layered network. -/
noncomputable def discBlockedLayer (d l S : ℕ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (k : Fin (S * (d * V d l) + 1)) : Finset (X d l) :=
  Finset.univ.filter fun x => vReal d l S k x ∈ discBlocked d l S T ω

/-- Blocked sites at layer `0` (`B_0`). -/
noncomputable def discBlocked0 (d l S : ℕ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) : Finset (X d l) :=
  discBlockedLayer d l S T ω 0

lemma mem_discBlocked_iff_forall {d l S : ℕ} {T : Finset (X d l)}
    {ω : Fin (netSwitches d l S) → Bool} {v : Fin (netVerts d l S)} :
    v ∈ discBlocked d l S T ω ↔
      ∀ k : ℕ, ((fun z => layeredNet d l S ω z)^[k]) v ∉ layeredPinSet d l S T := by
  simp only [discBlocked, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · intro h k
    obtain ⟨i, hi, heq⟩ := orbitBound_fin (fun z => layeredNet d l S ω z) v k
    rw [← heq]; exact h i hi
  · intro h k _; exact h k

lemma mem_discBlocked_apply_iff {d l S : ℕ} {T : Finset (X d l)}
    {ω : Fin (netSwitches d l S) → Bool} {v : Fin (netVerts d l S)} :
    layeredNet d l S ω v ∈ discBlocked d l S T ω ↔ v ∈ discBlocked d l S T ω := by
  rw [mem_discBlocked_iff_forall, mem_discBlocked_iff_forall]
  constructor
  · intro h k
    cases k with
    | zero =>
      obtain ⟨r, hrpos, _, hreq⟩ := exists_pos_iterate_eq_of_perm (layeredNet d l S ω) v
      have : ((fun z => layeredNet d l S ω z)^[r - 1]) (layeredNet d l S ω v) = v := by
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hrpos]
        exact hreq
      rw [← this]
      exact h (r - 1)
    | succ k =>
      simpa only [Function.iterate_succ_apply] using h k
  · intro h k
    simpa only [Function.iterate_succ_apply] using h (k + 1)

lemma vAux_notMem_discBlocked {d l S : ℕ} {T : Finset (X d l)}
    {ω : Fin (netSwitches d l S) → Bool} (x : X d l) :
    vAux d l S x ∉ discBlocked d l S T ω := by
  rw [mem_discBlocked_iff_forall]
  push Not
  exact ⟨0, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))⟩

lemma vReal_zero_notMem_discBlocked_of_mem {d l S : ℕ} {T : Finset (X d l)}
    {ω : Fin (netSwitches d l S) → Bool} {x : X d l} (hx : x ∈ T) :
    vReal d l S 0 x ∉ discBlocked d l S T ω := by
  rw [mem_discBlocked_iff_forall]
  push Not
  exact ⟨0, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)⟩

lemma layeredNet_vAux (d l S : ℕ) (ω : Fin (netSwitches d l S) → Bool) (x : X d l) :
    layeredNet d l S ω (vAux d l S x) =
      if ω (swSeam d l S x) then vReal d l S 0 x else vAux d l S x := by
  unfold layeredNet
  rw [Equiv.Perm.mul_apply, disjoint_swaps_apply (swEndpoints_injective d l S)]
  by_cases hw : ω (swSeam d l S x) = true
  · have hex : ∃ j : Fin (netSwitches d l S), ω j = true ∧
        (vAux d l S x = swA d l S j ∨ vAux d l S x = swB d l S j) :=
      ⟨swSeam d l S x, hw, Or.inr (by simp [swB, swSeam])⟩
    rw [dite_eq_left hex]; simp only [hw, ↓reduceIte]
    set j0 := Classical.choose hex
    have hspec := Classical.choose_spec hex
    have hjeq : j0 = swSeam d l S x := by
      cases hj : (mEnc d l S).symm j0 with
      | inl k' =>
        have hA : swA d l S j0 = vReal d l S k'.castSucc (layerEdge d l S k').1 := by simp [swA, hj]
        have hB : swB d l S j0 = vReal d l S k'.castSucc (tip (layerEdge d l S k')) := by simp [swB, hj]
        rw [hA, hB] at hspec
        rcases hspec.2 with h | h <;> cases (vEnc d l S).injective h
      | inr y =>
        have hA : swA d l S j0 = vReal d l S (Fin.last _) y := by simp [swA, hj]
        have hB : swB d l S j0 = vAux d l S y := by simp [swB, hj]
        rw [hA, hB] at hspec
        rcases hspec.2 with h | h
        · cases (vEnc d l S).injective h
        · have hy : x = y := Sum.inr.inj ((vEnc d l S).injective h)
          subst hy; exact (mEnc d l S).symm.injective (by simp [hj, swSeam])
    rw [hjeq]
    simp only [swA, swB, swSeam, Equiv.symm_apply_apply, Equiv.swap_apply_right, netBase_vReal_last]
  · have hnex : ¬ ∃ j : Fin (netSwitches d l S), ω j = true ∧
        (vAux d l S x = swA d l S j ∨ vAux d l S x = swB d l S j) := by
      rintro ⟨j, hjw, hjeq⟩
      cases hj : (mEnc d l S).symm j with
      | inl k' =>
        have hA : swA d l S j = vReal d l S k'.castSucc (layerEdge d l S k').1 := by simp [swA, hj]
        have hB : swB d l S j = vReal d l S k'.castSucc (tip (layerEdge d l S k')) := by simp [swB, hj]
        rw [hA, hB] at hjeq
        rcases hjeq with h | h <;> cases (vEnc d l S).injective h
      | inr y =>
        have hA : swA d l S j = vReal d l S (Fin.last _) y := by simp [swA, hj]
        have hB : swB d l S j = vAux d l S y := by simp [swB, hj]
        rw [hA, hB] at hjeq
        rcases hjeq with h | h
        · cases (vEnc d l S).injective h
        · have hy : x = y := Sum.inr.inj ((vEnc d l S).injective h)
          subst hy
          have hje : j = swSeam d l S x := (mEnc d l S).symm.injective (by simp [hj, swSeam])
          exact hw (hje ▸ hjw)
    rw [dite_eq_right hnex]; simp [hw, netBase_vAux]

lemma discBlockedLayer_last {d l S : ℕ} {T : Finset (X d l)}
    {ω : Fin (netSwitches d l S) → Bool} :
    discBlockedLayer d l S T ω (Fin.last _) = discBlocked0 d l S T ω ∧
      ∀ x ∈ discBlocked0 d l S T ω, ω (swSeam d l S x) = false := by
  have hseam : ∀ x ∈ discBlocked0 d l S T ω, ω (swSeam d l S x) = false := by
    intro x hx
    have hxb : vReal d l S 0 x ∈ discBlocked d l S T ω := (Finset.mem_filter.mp hx).2
    cases hw : ω (swSeam d l S x) with
    | false => rfl
    | true =>
      have haux := layeredNet_vAux d l S ω x
      rw [hw] at haux; simp only [↓reduceIte] at haux
      have : vAux d l S x ∈ discBlocked d l S T ω :=
        mem_discBlocked_apply_iff.mp (haux.symm ▸ hxb)
      exact absurd this (vAux_notMem_discBlocked x)
  refine ⟨?_, hseam⟩
  ext x
  simp only [discBlockedLayer, discBlocked0, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    have hnext : layeredNet d l S ω (vReal d l S (Fin.last _) x) ∈ discBlocked d l S T ω :=
      mem_discBlocked_apply_iff.mpr hx
    rw [layeredNet_vReal_last] at hnext
    cases hw : ω (swSeam d l S x) with
    | false => simpa [hw] using hnext
    | true => rw [hw] at hnext; exact absurd (by simpa using hnext) (vAux_notMem_discBlocked x)
  · intro hx
    have hfalse : ω (swSeam d l S x) = false := hseam x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
    rw [← mem_discBlocked_apply_iff, layeredNet_vReal_last, hfalse]
    simpa using hx

lemma mem_discBlockedLayer_succ_iff {d l S : ℕ} {T : Finset (X d l)}
    {ω : Fin (netSwitches d l S) → Bool} (k : Fin (S * (d * V d l))) (x : X d l) :
    (if ω (swEdge d l S k) then step d l (layerEdge d l S k) x else x) ∈
        discBlockedLayer d l S T ω k.succ ↔
      x ∈ discBlockedLayer d l S T ω k.castSucc := by
  simp only [discBlockedLayer, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← layeredNet_vReal_castSucc, mem_discBlocked_apply_iff]

lemma swSeam_mem_discUsed_iff {d l S : ℕ} {T : Finset (X d l)}
    {ω : Fin (netSwitches d l S) → Bool} (x : X d l) :
    swSeam d l S x ∈ discUsed d l S (discBlocked d l S T ω) ↔ x ∈ discBlocked0 d l S T ω := by
  simp only [discUsed, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
    swA, swB, swSeam, Equiv.symm_apply_apply]
  have h1 : vAux d l S x ∉ discBlocked d l S T ω := vAux_notMem_discBlocked x
  have h2 : vReal d l S (Fin.last _) x ∈ discBlocked d l S T ω ↔ x ∈ discBlocked0 d l S T ω := by
    rw [← discBlockedLayer_last.1]
    simp [discBlockedLayer]
  tauto

lemma swEdge_mem_discUsed_iff {d l S : ℕ} {T : Finset (X d l)}
    {ω : Fin (netSwitches d l S) → Bool} (k : Fin (S * (d * V d l))) :
    swEdge d l S k ∈ discUsed d l S (discBlocked d l S T ω) ↔
      (layerEdge d l S k).1 ∈ discBlockedLayer d l S T ω k.castSucc ∨
        tip (layerEdge d l S k) ∈ discBlockedLayer d l S T ω k.castSucc := by
  simp only [discUsed, discBlockedLayer, Finset.mem_filter, Finset.mem_univ, true_and,
    decide_eq_true_eq, swA, swB, swEdge, Equiv.symm_apply_apply]

lemma mem_discBlocked0_iff {d l S : ℕ} {T : Finset (X d l)}
    {ω : Fin (netSwitches d l S) → Bool} (x : X d l) :
    x ∈ discBlocked0 d l S T ω ↔
      x ∈ avoidSet d l (layeredEdgePerm d l S ω) (fun y => ω (swSeam d l S y)) ∧
        ∀ y ∈ cycleSet d l (layeredEdgePerm d l S ω) x, y ∉ T := by
  set M := S * (d * V d l)
  set σ := layeredEdgePerm d l S ω
  set ωp : X d l → Bool := fun y => ω (swSeam d l S y)
  set f := fun v => layeredNet d l S ω v
  simp only [discBlocked0, discBlockedLayer, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_discBlocked_iff_forall]
  have hmemP_vReal (k : Fin (M + 1)) (y : X d l) :
      vReal d l S k y ∈ layeredPinSet d l S T ↔ k = 0 ∧ y ∈ T := by
    simp only [layeredPinSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨z, hz⟩ | ⟨z, hzT, hzeq⟩)
      · cases (vEnc d l S).injective hz
      · have hp := Sum.inl.inj ((vEnc d l S).injective hzeq)
        have hz_eq : z = y := congrArg Prod.snd hp
        exact ⟨(congrArg Prod.fst hp).symm, hz_eq ▸ hzT⟩
    · rintro ⟨rfl, hyT⟩
      exact Or.inr ⟨y, hyT, rfl⟩
  constructor
  · intro hall
    have hwalk : ∀ j : ℕ,
        (f^[j * (M + 1)]) (vReal d l S 0 x) = vReal d l S 0 (σ^[j] x) ∧
          σ^[j] x ∉ T ∧ ωp (σ^[j + 1] x) = false := by
      intro j
      induction j with
      | zero =>
        have h0 : vReal d l S 0 x ∉ layeredPinSet d l S T := hall 0
        have hxT : x ∉ T := fun h => h0 ((hmemP_vReal 0 x).mpr ⟨rfl, h⟩)
        have h1 : (f^[M + 1]) (vReal d l S 0 x) ∉ layeredPinSet d l S T := hall (M + 1)
        rw [layeredNet_nextCycle] at h1
        have hwf : ωp (σ x) = false := by
          cases hw : ωp (σ x) with
          | false => rfl
          | true =>
            have htr : ω (swSeam d l S (layeredEdgePerm d l S ω x)) = true := hw
            rw [htr] at h1; simp only [↓reduceIte] at h1
            exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) h1
        exact ⟨by simp, by simpa using hxT, by simpa using hwf⟩
      | succ j ih =>
        have hpos : (f^[(j + 1) * (M + 1)]) (vReal d l S 0 x) = vReal d l S 0 (σ^[j + 1] x) := by
          rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih.1, layeredNet_nextCycle]
          have hwf : ω (swSeam d l S (σ (σ^[j] x))) = false := by
            simpa only [ωp, Function.iterate_succ_apply'] using ih.2.2
          simp only [σ] at hwf ⊢
          simp only [hwf, Bool.false_eq_true, ↓reduceIte, Function.iterate_succ_apply']
        have hnotT : σ^[j + 1] x ∉ T := fun h =>
          hall ((j + 1) * (M + 1)) (hpos ▸ (hmemP_vReal 0 _).mpr ⟨rfl, h⟩)
        have hnext : (f^[(j + 2) * (M + 1)]) (vReal d l S 0 x) ∉ layeredPinSet d l S T :=
          hall ((j + 2) * (M + 1))
        have hstep2 : (f^[(j + 2) * (M + 1)]) (vReal d l S 0 x) =
            if ω (swSeam d l S (σ (σ^[j + 1] x))) then vAux d l S (σ (σ^[j + 1] x))
            else vReal d l S 0 (σ (σ^[j + 1] x)) := by
          have : (j + 2) * (M + 1) = (M + 1) + (j + 1) * (M + 1) := by ring
          rw [this, Function.iterate_add_apply, hpos, layeredNet_nextCycle]
        rw [hstep2] at hnext
        have hwf2 : ωp (σ^[j + 2] x) = false := by
          cases hw : ωp (σ^[j + 2] x) with
          | false => rfl
          | true =>
            have htr : ω (swSeam d l S (σ (σ^[j + 1] x))) = true := by
              simpa only [ωp, Function.iterate_succ_apply'] using hw
            rw [htr] at hnext; simp only [↓reduceIte] at hnext
            exact absurd (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))) hnext
        exact ⟨hpos, hnotT, hwf2⟩
    have hwf_all : ∀ j : ℕ, ωp (σ^[j] x) = false := by
      intro j
      cases j with
      | zero =>
        have hlen := len_spec d l σ x
        have h1 := (hwalk (len d l σ x - 1)).2.2
        rw [Nat.sub_add_cancel hlen.1, hlen.2.2.1] at h1
        exact h1
      | succ j => exact (hwalk j).2.2
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y hy => ?_⟩, fun y hy => ?_⟩
    · obtain ⟨j, rfl⟩ := (mem_cycleSet_iff_iterate d l σ x y).mp hy
      exact hwf_all j
    · obtain ⟨j, rfl⟩ := (mem_cycleSet_iff_iterate d l σ x y).mp hy
      exact (hwalk j).2.1
  · rintro ⟨hav, hdisj⟩ k
    have hwf : ∀ y ∈ cycleSet d l σ x, ωp y = false := (Finset.mem_filter.mp hav).2
    have hwalk : ∀ j : ℕ, (f^[j * (M + 1)]) (vReal d l S 0 x) = vReal d l S 0 (σ^[j] x) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, layeredNet_nextCycle]
        have hmem : σ (σ^[j] x) ∈ cycleSet d l σ x :=
          (mem_cycleSet_iff_iterate d l σ x _).mpr ⟨j + 1, Function.iterate_succ_apply' σ j x⟩
        have hfalse : ω (swSeam d l S (σ (σ^[j] x))) = false := hwf _ hmem
        simp only [σ] at hfalse ⊢
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Function.iterate_succ_apply']
    let qk := k / (M + 1)
    have hkr : qk * (M + 1) + k % (M + 1) = k := by
      have := Nat.div_add_mod k (M + 1); rw [mul_comm] at this; exact this
    have hrle : k % (M + 1) ≤ M := Nat.le_of_lt_succ (Nat.mod_lt k (Nat.succ_pos M))
    generalize hrk_def : k % (M + 1) = rk at hkr hrle
    rw [← hkr, add_comm, Function.iterate_add_apply, hwalk qk,
      layeredNet_iterate_layer d l S ω _ rk hrle, hmemP_vReal]
    rintro ⟨hr0, hyT⟩
    have hr0' : rk = 0 := congrArg Fin.val hr0
    subst hr0'
    simp only [List.finRange_zero, List.reverse_nil, List.map_nil, List.prod_nil,
      Equiv.Perm.one_apply] at hyT
    exact hdisj (σ^[qk] x) ((mem_cycleSet_iff_iterate d l σ x _).mpr ⟨qk, rfl⟩) hyT

/-- Prefix permutation of the first `k` edge layers in the `S`-slice layered network. -/
noncomputable def discPrefixPerm (d l S : ℕ) (ω : Fin (netSwitches d l S) → Bool)
    (k : Fin (S * (d * V d l) + 1)) : Equiv.Perm (X d l) :=
  ((List.finRange k.val).reverse.map fun r : Fin k.val =>
    let r' : Fin (S * (d * V d l)) := ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_lt_succ k.isLt)⟩
    if ω (swEdge d l S r') then step d l (layerEdge d l S r') else 1).prod

lemma mem_discBlockedLayer_iff {d l S : ℕ} {T : Finset (X d l)}
    {ω : Fin (netSwitches d l S) → Bool} (k : Fin (S * (d * V d l) + 1)) (x : X d l) :
    x ∈ discBlockedLayer d l S T ω k ↔
      (discPrefixPerm d l S ω k)⁻¹ x ∈ discBlocked0 d l S T ω := by
  have hiter := layeredNet_iterate_layer d l S ω ((discPrefixPerm d l S ω k)⁻¹ x) k.val
    (Nat.le_of_lt_succ k.isLt)
  have hfin : (⟨k.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ k.isLt)⟩ : Fin (S * (d * V d l) + 1)) = k :=
    Fin.eta k k.isLt
  have hperm : ((fun v => layeredNet d l S ω v)^[k.val])
      (vReal d l S 0 ((discPrefixPerm d l S ω k)⁻¹ x)) = vReal d l S k x := by
    rw [hiter, hfin]
    change vReal d l S k (discPrefixPerm d l S ω k ((discPrefixPerm d l S ω k)⁻¹ x)) = _
    simp
  have hiter_iff : ∀ (r : ℕ) (v : Fin (netVerts d l S)),
      ((fun z => layeredNet d l S ω z)^[r]) v ∈ discBlocked d l S T ω ↔
        v ∈ discBlocked d l S T ω := by
    intro r
    induction r with
    | zero => intro v; rfl
    | succ r ih =>
      intro v
      rw [Function.iterate_succ_apply', mem_discBlocked_apply_iff, ih]
  simp only [discBlockedLayer, discBlocked0, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hperm, hiter_iff]

/-! ### Section 3: Discrete step matrices and one-cycle kernel `discKernel` -/

/-- One-layer transition matrix `stepMat_S ω k` on `X d l`. -/
noncomputable def discStepMat (d l S : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (k : Fin (S * (d * V d l))) :
    Matrix (X d l) (X d l) ℝ :=
  if swEdge d l S k ∈ discUsed d l S (discBlocked d l S T ω) then
    if ω (swEdge d l S k) then permMatX (step d l (layerEdge d l S k)) else 1
  else
    let pS := 1 - Real.exp (-(β / (S : ℝ)))
    (1 - pS) • (1 : Matrix (X d l) (X d l) ℝ) + pS • permMatX (step d l (layerEdge d l S k))

/-- Tail product `stepMat_S (M - 1) * ... * stepMat_S k`. -/
noncomputable def discTailKernel (d l S : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (k : ℕ) : Matrix (X d l) (X d l) ℝ :=
  (((List.finRange (S * (d * V d l))).drop k).reverse.map (discStepMat d l S β T ω)).prod

/-- Full one-cycle kernel `K_S ω = stepMat_S (M - 1) * ... * stepMat_S 0`. -/
noncomputable def discKernel (d l S : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) : Matrix (X d l) (X d l) ℝ :=
  discTailKernel d l S β T ω 0

lemma isDoublyStoch_discStepMat {d l S : ℕ} {β : ℝ} (hS : 1 ≤ S) (hβ : 0 < β)
    (T : Finset (X d l)) (ω : Fin (netSwitches d l S) → Bool) (k : Fin (S * (d * V d l))) :
    isDoublyStoch (discStepMat d l S β T ω k) := by
  unfold discStepMat
  split_ifs
  · exact isDoublyStoch_permMatX _
  · exact isDoublyStoch_one
  · have hpos : 0 ≤ β / (S : ℝ) := div_nonneg hβ.le (by positivity)
    have hp0 : 0 ≤ 1 - Real.exp (-(β / (S : ℝ))) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpos)]
    have hp1 : 1 - Real.exp (-(β / (S : ℝ))) ≤ 1 := by
      linarith [Real.exp_pos (-(β / (S : ℝ)))]
    exact isDoublyStoch_convex isDoublyStoch_one (isDoublyStoch_permMatX _) hp0 hp1

lemma isDoublyStoch_discTailKernel {d l S : ℕ} {β : ℝ} (hS : 1 ≤ S) (hβ : 0 < β)
    (T : Finset (X d l)) (ω : Fin (netSwitches d l S) → Bool) (k : ℕ) :
    isDoublyStoch (discTailKernel d l S β T ω k) := by
  unfold discTailKernel
  refine isDoublyStoch_list_prod _ fun M hM => ?_
  rcases List.mem_map.mp hM with ⟨r, _, rfl⟩
  exact isDoublyStoch_discStepMat hS hβ T ω r

lemma isDoublyStoch_discKernel {d l S : ℕ} {β : ℝ} (hS : 1 ≤ S) (hβ : 0 < β)
    (T : Finset (X d l)) (ω : Fin (netSwitches d l S) → Bool) :
    isDoublyStoch (discKernel d l S β T ω) :=
  isDoublyStoch_discTailKernel hS hβ T ω 0

lemma discTailKernel_last (d l S : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) :
    discTailKernel d l S β T ω (S * (d * V d l)) = 1 := by
  unfold discTailKernel
  rw [List.drop_eq_nil_of_le (by simp)]
  simp

lemma list_drop_finRange {M : ℕ} (k : Fin M) :
    (List.finRange M).drop k.val = k :: (List.finRange M).drop (k.val + 1) := by
  have hlt : k.val < (List.finRange M).length := by simp [k.isLt]
  rw [← List.cons_getElem_drop_succ (h := hlt)]
  simp

lemma discTailKernel_castSucc (d l S : ℕ) (β : ℝ) (T : Finset (X d l))
    (ω : Fin (netSwitches d l S) → Bool) (k : Fin (S * (d * V d l))) :
    discTailKernel d l S β T ω k.val =
      discTailKernel d l S β T ω (k.val + 1) * discStepMat d l S β T ω k := by
  unfold discTailKernel
  rw [list_drop_finRange k, List.reverse_cons, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton]

lemma discStepMat_zero_of_notMem_mem {d l S : ℕ} {β : ℝ} {T : Finset (X d l)}
    {ω : Fin (netSwitches d l S) → Bool} (k : Fin (S * (d * V d l))) {x y : X d l}
    (hx : x ∉ discBlockedLayer d l S T ω k.castSucc)
    (hy : y ∈ discBlockedLayer d l S T ω k.succ) :
    discStepMat d l S β T ω k y x = 0 := by
  unfold discStepMat
  by_cases hJ : swEdge d l S k ∈ discUsed d l S (discBlocked d l S T ω)
  · rw [ite_eq_left hJ]
    cases hw : ω (swEdge d l S k) with
    | true =>
      simp only [↓reduceIte, permMatX]
      refine ite_eq_right fun heq => hx ?_
      rw [← mem_discBlockedLayer_succ_iff k x, hw]
      simpa [heq] using hy
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Matrix.one_apply]
      refine ite_eq_right fun heq => hx ?_
      rw [← mem_discBlockedLayer_succ_iff k x, hw]
      simpa [heq] using hy
  · rw [ite_eq_right hJ]
    have hnot : (layerEdge d l S k).1 ∉ discBlockedLayer d l S T ω k.castSucc ∧
        tip (layerEdge d l S k) ∉ discBlockedLayer d l S T ω k.castSucc := by
      rw [swEdge_mem_discUsed_iff] at hJ; push Not at hJ; exact hJ
    have hne1 : y ≠ (layerEdge d l S k).1 := by
      rintro rfl
      have hz_in : (if ω (swEdge d l S k) then step d l (layerEdge d l S k) (layerEdge d l S k).1
          else (layerEdge d l S k).1) ∈ discBlockedLayer d l S T ω k.castSucc := by
        rw [← mem_discBlockedLayer_succ_iff]
        cases ω (swEdge d l S k) <;> simp [step, hy]
      cases hw : ω (swEdge d l S k) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte, step,
        Equiv.swap_apply_left] at hz_in
      · exact hnot.1 hz_in
      · exact hnot.2 hz_in
    have hne2 : y ≠ tip (layerEdge d l S k) := by
      rintro rfl
      have hz_in : (if ω (swEdge d l S k) then step d l (layerEdge d l S k) (tip (layerEdge d l S k))
          else tip (layerEdge d l S k)) ∈ discBlockedLayer d l S T ω k.castSucc := by
        rw [← mem_discBlockedLayer_succ_iff]
        cases ω (swEdge d l S k) <;> simp [step, hy]
      cases hw : ω (swEdge d l S k) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte, step,
        Equiv.swap_apply_right] at hz_in
      · exact hnot.2 hz_in
      · exact hnot.1 hz_in
    have hfix : step d l (layerEdge d l S k) y = y :=
      Equiv.swap_apply_of_ne_of_ne hne1 hne2
    have hy_cast : y ∈ discBlockedLayer d l S T ω k.castSucc := by
      rw [← mem_discBlockedLayer_succ_iff]
      cases ω (swEdge d l S k) <;> simp [hfix, hy]
    have hyx : y ≠ x := fun h => hx (h ▸ hy_cast)
    have hstep_ne : step d l (layerEdge d l S k) x ≠ y := by
      intro h
      have h1 := congrArg (step d l (layerEdge d l S k)) h
      rw [hfix] at h1
      have h2 : step d l (layerEdge d l S k) (step d l (layerEdge d l S k) x) = x := by
        simp [step]
      rw [h2] at h1
      exact hyx h1.symm
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, permMatX, smul_eq_mul,
      hyx, hstep_ne, ↓reduceIte, mul_zero, add_zero]

lemma discStepMat_eq_of_exposure_eq {d l S : ℕ} {β : ℝ} {T : Finset (X d l)}
    {ω₁ ω₂ : Fin (netSwitches d l S) → Bool}
    (hexp : discExposure d l S T ω₁ = discExposure d l S T ω₂) :
    discStepMat d l S β T ω₁ = discStepMat d l S β T ω₂ := by
  have hB : discBlocked d l S T ω₁ = discBlocked d l S T ω₂ := congrArg Prod.fst hexp
  have himg : (discUsed d l S (discBlocked d l S T ω₁)).image (fun j => (j, ω₁ j)) =
      (discUsed d l S (discBlocked d l S T ω₂)).image (fun j => (j, ω₂ j)) :=
    congrArg Prod.snd hexp
  funext k
  unfold discStepMat
  rw [hB]
  by_cases hJ : swEdge d l S k ∈ discUsed d l S (discBlocked d l S T ω₂)
  · rw [ite_eq_left hJ, ite_eq_left hJ]
    have hmem1 : (swEdge d l S k, ω₁ (swEdge d l S k)) ∈
        (discUsed d l S (discBlocked d l S T ω₁)).image (fun j => (j, ω₁ j)) :=
      Finset.mem_image_of_mem _ (hB.symm ▸ hJ)
    rw [himg] at hmem1
    rcases Finset.mem_image.mp hmem1 with ⟨j', _, hj'eq⟩
    have hj : j' = swEdge d l S k := congrArg Prod.fst hj'eq
    have hval : ω₁ (swEdge d l S k) = ω₂ (swEdge d l S k) := (hj ▸ congrArg Prod.snd hj'eq).symm
    rw [hval]
  · rw [ite_eq_right hJ, ite_eq_right hJ]

lemma discKernel_eq_of_exposure_eq {d l S : ℕ} {β : ℝ} {T : Finset (X d l)}
    {ω₁ ω₂ : Fin (netSwitches d l S) → Bool}
    (hexp : discExposure d l S T ω₁ = discExposure d l S T ω₂) :
    discKernel d l S β T ω₁ = discKernel d l S β T ω₂ := by
  unfold discKernel discTailKernel
  rw [discStepMat_eq_of_exposure_eq hexp]

/-! ### Bernoulli summation and fixed-left switch product helpers -/

/-- Sum of Bernoulli product weights over `Fin m → Bool` equals `1`. -/
lemma sum_bernoulli_eq_one {m : ℕ} (p : Fin m → ℝ) :
    (∑ ω : Fin m → Bool, ∏ j : Fin m, if ω j then p j else 1 - p j) = 1 := by
  let g : Fin m → Bool → ℝ := fun j b => if b then p j else 1 - p j
  change (∑ ω : Fin m → Bool, ∏ j : Fin m, g j (ω j)) = 1
  rw [← Fintype.prod_sum g]
  refine Finset.prod_eq_one fun j _ => ?_
  simp [g]

/-- Marginalizing a Bernoulli product weight over all coordinates except `j₀`. -/
lemma sum_bernoulli_single {m : ℕ} (p : Fin m → ℝ) (j₀ : Fin m) (f : Bool → ℝ) :
    (∑ ω : Fin m → Bool, (∏ j : Fin m, if ω j then p j else 1 - p j) * f (ω j₀)) =
      p j₀ * f true + (1 - p j₀) * f false := by
  let g : Fin m → Bool → ℝ := fun j b =>
    if j = j₀ then (if b then p j else 1 - p j) * f b
    else (if b then p j else 1 - p j)
  have hprod (ω : Fin m → Bool) :
      (∏ j : Fin m, if ω j then p j else 1 - p j) * f (ω j₀) = ∏ j : Fin m, g j (ω j) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if ω j then p j else 1 - p j) (Finset.mem_univ j₀),
      ← Finset.mul_prod_erase Finset.univ (fun j => g j (ω j)) (Finset.mem_univ j₀)]
    have hrest : (∏ j ∈ Finset.univ.erase j₀, if ω j then p j else 1 - p j) =
        ∏ j ∈ Finset.univ.erase j₀, g j (ω j) :=
      Finset.prod_congr rfl fun j hj => by simp [g, Finset.ne_of_mem_erase hj]
    rw [hrest]
    simp only [g, ↓reduceIte]
    ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
  have hrest : (∏ j ∈ Finset.univ.erase j₀, ∑ b : Bool, g j b) = 1 :=
    Finset.prod_eq_one fun j hj => by simp [g, Finset.ne_of_mem_erase hj]
  rw [hrest, mul_one]
  simp [g]

/-- Product of `fixed j * sw j` when `fixed 0 = g0` and `fixed (j + 1) = 1`. -/
lemma list_prod_fixed0_swaps {α : Type*} [Group α] {m : ℕ} (hm : 0 < m)
    (g0 : α) (sw : Fin m → α) :
    ((List.finRange m).map fun j => (if j.val = 0 then g0 else 1) * sw j).prod =
      g0 * ((List.finRange m).map sw).prod := by
  cases m with
  | zero => omega
  | succ k =>
    rw [List.finRange_succ, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      Fin.val_zero, ite_eq_left rfl, mul_assoc]
    congr 2
    rw [List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp [Function.comp_def]

end TothDust
