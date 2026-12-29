import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PBWRank
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Leading

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

/-!
Original Goldbach source by @blhqqqqq, commit 30cb9dbf11cc8538702d3a4ceb47b34fe27e4885.
Adapted from the verified Goldbach Proofs module
Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.PBWRank, Apache 2.0.
The selected-row construction now interpolates arbitrary prescribed values
on normal words. This gives the dual vectors needed in the quadratic quotient.
-/

noncomputable section
open scoped Classical
open ACG
namespace ABEG.Rows

variable {A X K : Type} [Field K] {N : A → A → Prop} {b : A → ℕ}
  {q : A → X → K} {d : List A → Module.Dual K (X → K)} {rank : List A → ℕ} {n : ℕ}

private theorem lowerRank_wf (b rank : A → ℕ) :
    WellFounded (fun v w => b v < b w ∨ (b v = b w ∧ rank v < rank w)) := by
  have hw := InvImage.wf (fun w => (b w, rank w))
    (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf)
  apply hw.mono
  intro v w h
  change Prod.Lex (· < ·) (· < ·) (b v, rank v) (b w, rank w)
  rcases h with h | ⟨he,h⟩
  · exact Prod.Lex.left _ _ h
  · rw [he]
    exact Prod.Lex.right _ h

private abbrev BadWord (N : A → A → Prop) (n : ℕ) :=
  {w : List.Vector A n // ¬ normal N w.val}

private structure Cut (N : A → A → Prop) (w : List A) where
  l : List A
  i : A
  j : A
  t : List A
  rel : N i j
  eq : w = l ++ i :: j :: t

-- Each nonnormal word gives one row, at an arbitrary offending adjacency.
private def pickCut (w : BadWord N n) : Cut N w.val.val := by
  apply Classical.choice
  have hw := w.property
  rw [normal, List.isChain_iff_forall_rel_of_append_cons_cons] at hw
  push Not at hw
  obtain ⟨i,j,l,t,he,h⟩ := hw
  exact ⟨⟨l,i,j,t,h,he⟩⟩

private def extendWord (n : ℕ) : (List.Vector A n → K) →ₗ[K] (List A → K) where
  toFun f w := if hw : w.length = n then f ⟨w,hw⟩ else 0
  map_add' f g := by
    funext w
    by_cases h : w.length = n <;> simp [h]
    rfl
  map_smul' c f := by
    funext w
    by_cases h : w.length = n <;> simp [h]
    rfl

private theorem extendWord_deg (f : List.Vector A n → K) : deg n (extendWord n f) := by
  intro w hw
  by_contra hn
  exact hw (by simp [extendWord, hn])

private theorem extendWord_at (f : List.Vector A n → K) (w : List.Vector A n) :
    extendWord n f w.val = f w := by
  simp [extendWord, w.property]
  rfl

variable [Fintype A]

private def selectedRows (N : A → A → Prop) (q : A → X → K)
    (d : List A → Module.Dual K (X → K)) (n : ℕ) :
    (List.Vector A n → K) →ₗ[K] (BadWord N n → K) where
  toFun f w := row q d (extendWord n f) (pickCut w).l (pickCut w).i (pickCut w).j (pickCut w).t
  map_add' f g := by
    funext w
    simp only [row, formAt, map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext w
    simp only [row, formAt, map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
      mul_smul, ← Finset.smul_sum]

private theorem off_degree_row {f : List A → K} (hf : deg n f)
    (l : List A) (i j : A) (t : List A) (hw : (l ++ i :: j :: t).length ≠ n) :
    row q d f l i j t = 0 := by
  have hz (a b : A) : f (l ++ a :: b :: t) = 0 := by
    by_contra h
    apply hw
    simpa using hf _ h
  simp [row, formAt, hz]

variable [DecidableEq A]

-- On the selected kernel all rows vanish. At any given word the diamond
-- identity compares a requested row with the one selected there.
private theorem kernel_good (hp : Poset N) (hb : BasisOK N b q)
    (hd : Projections N b q d) (hr : Ranking N rank) {f : List.Vector A n → K}
    (hf : selectedRows N q d n f = 0) : good q (extendWord n f) := by
  apply rows_good hb hd
  suffices hall : ∀ w : List A, ∀ l i j t, w = l ++ i :: j :: t → N i j →
      row q d (extendWord n f) l i j t = 0 from fun l i j t => hall _ l i j t rfl
  intro w
  induction w using (lowerRank_wf (costW b) rank).induction with
  | h w ih =>
    rintro l i j t rfl hij
    by_cases hw : (l ++ i :: j :: t).length = n
    · have hdone : Done N b q d rank (extendWord n f) (l ++ i :: j :: t) :=
        fun m a c u hac hl => ih _ hl m a c u rfl hac
      have hn : ¬ normal N (l ++ i :: j :: t) := by
        intro h
        exact (List.isChain_iff_forall_rel_of_append_cons_cons.mp h rfl) hij
      let v : BadWord N n := ⟨⟨_,hw⟩,hn⟩
      exact (row_unique hp hb hd hr hij (pickCut v).rel (pickCut v).eq hdone).trans (congrFun hf v)
    · exact off_degree_row (extendWord_deg f) l i j t hw

variable [CharZero K]

theorem vanish_on_normal (hp : Poset N) (hb : BasisOK N b q)
    {f : List A → K} (hf : good q f)
    (hz : ∀ w : List A, w.length = n → normal N w → f w = 0)
    (w : List A) (hw : w.length = n) : f w = 0 := by
  let g := fun u : List A => if u.length = n then f u else 0
  have hg : good q g := by
    intro l r
    by_cases hl : l.length + (r.length + 1 + 1) = n
    · simpa only [formAt, g, List.length_append, List.length_cons, ite_eq_left hl] using hf l r
    · simp only [formAt, g, List.length_append, List.length_cons, ite_eq_right hl, zero_smul,
        Finset.sum_const_zero]
  suffices ∀ m : ℕ, ∀ u, costW b u = m → g u = 0 by
    simpa only [g, ite_eq_left hw] using this _ w rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hl := leading_graph hb hg m (fun u hu => ih _ hu u rfl)
    intro u hu
    by_cases hlen : u.length = n
    · have hx := graph_zero hp hl (n := n) (fun v hv hn => by
        simp only [g, ite_eq_left hv, hz v hv hn, ite_self]) u hlen
      simpa only [ite_eq_left hu] using hx
    · simp [g, hlen]

theorem interpolate (hp : Poset N) (hb : BasisOK N b q) (n : ℕ)
    (target : List A → K) :
    ∃ f : List A → K, good q f ∧ deg n f ∧
      ∀ w, w.length = n → normal N w → f w = target w := by
  obtain ⟨d,hd⟩ := get_projections hb
  obtain ⟨r,hr⟩ := linear_rank hp
  let Rows := selectedRows N q d n
  let Norm := {w : List.Vector A n // normal N w.val}
  let T : Rows.ker →ₗ[K] (Norm → K) :=
    { toFun u v := u.val v.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    have hu' : good q (extendWord n u.val) := kernel_good hp hb hd hr u.property
    have hz (w : List A) (hw : w.length = n) (hn : normal N w) : extendWord n u.val w = 0 :=
      (extendWord_at u.val ⟨w,hw⟩).trans (congrFun hu ⟨⟨w,hw⟩,hn⟩)
    apply Subtype.ext
    funext v
    exact (extendWord_at u.val v).symm.trans (vanish_on_normal hp hb hu' hz _ v.property)
  have hrk : Module.finrank K (Norm → K) ≤ Module.finrank K Rows.ker := by
    have hsum := Rows.finrank_range_add_finrank_ker
    have hrange := Rows.range.finrank_le
    have hcard := Fintype.card_subtype_le (fun w : List.Vector A n => normal N w.val)
    rw [Module.finrank_pi] at hsum hrange ⊢
    rw [Fintype.card_subtype_compl (fun w : List.Vector A n => normal N w.val)] at hrange
    unfold Norm
    omega
  have hs : Function.Surjective T := by
    have he := le_antisymm (LinearMap.finrank_le_finrank_of_injective hinj) hrk
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hinj
  obtain ⟨u,hu⟩ := hs fun w => target w.val.val
  refine ⟨extendWord n u.val, kernel_good hp hb hd hr u.property, extendWord_deg u.val, ?_⟩
  intro w hw hn
  exact (extendWord_at u.val ⟨w,hw⟩).trans (congrFun hu ⟨⟨w,hw⟩,hn⟩)

end ABEG.Rows
