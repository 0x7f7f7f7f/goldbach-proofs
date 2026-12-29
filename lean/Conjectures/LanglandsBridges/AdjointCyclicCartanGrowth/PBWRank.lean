import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.DefMembership
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.LinearRank
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Projectors
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RowDiamond

noncomputable section
open scoped Classical
namespace ACG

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

private theorem kernel_rank (hp : Poset N) (hb : BasisOK N b q)
    (hd : Projections N b q d) (hr : Ranking N rank) (n : ℕ) :
    Module.finrank K (selectedRows N q d n).ker ≤ Module.finrank K (DefFns q n) := by
  let T := selectedRows N q d n
  let e : T.ker →ₗ[K] DefFns q n := LinearMap.codRestrict (DefFns q n)
    ((extendWord n).comp T.ker.subtype)
    (fun u => mem_defFns.mpr ⟨extendWord_deg u.val, kernel_good hp hb hd hr u.property⟩)
  have he : Function.Injective e := by
    intro u v h
    apply Subtype.ext
    funext w
    have hw : extendWord n u.val w.val = extendWord n v.val w.val :=
      congrArg (fun g : DefFns q n => g.val w.val) h
    rwa [extendWord_at, extendWord_at] at hw
  exact LinearMap.finrank_le_finrank_of_injective he

private theorem graph_rank [CharZero K] (hp : Poset N) (n : ℕ) :
    Module.finrank K (GraphFns K N n) ≤ Fintype.card {w : List.Vector A n // normal N w.val} := by
  let e : GraphFns K N n →ₗ[K] ({w : List.Vector A n // normal N w.val} → K) :=
    { toFun := fun f w => f.val w.val.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    obtain ⟨hd,hg⟩ := mem_graphFns.mp f.property
    apply Subtype.ext
    funext w
    by_cases hw : w.length = n
    · exact graph_zero hp hg (fun u hu hn => congrFun hf ⟨⟨u,hu⟩,hn⟩) w hw
    · exact show f.val w = 0 by
        by_contra h
        exact hw (hd w h)
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective he

/-- Each nonnormal word costs at most one independent equation in the deformed system. -/
theorem pbw_rank {A X K : Type} [Fintype A] [DecidableEq A] [Field K] [CharZero K]
    {N : A → A → Prop} {b : A → ℕ} {q : A → X → K}
    (hp : Poset N) (hb : BasisOK N b q) (n : ℕ) :
    Module.finrank K (GraphFns K N n) ≤ Module.finrank K (DefFns q n) := by
  obtain ⟨d, hd⟩ := get_projections hb
  obtain ⟨r, hr⟩ := linear_rank hp
  refine (graph_rank (K := K) hp n).trans (le_trans ?_ (kernel_rank hp hb hd hr n))
  have hsum := (selectedRows N q d n).finrank_range_add_finrank_ker
  have hrange := (selectedRows N q d n).range.finrank_le
  have hcard := Fintype.card_subtype_le (fun w : List.Vector A n => normal N w.val)
  rw [Module.finrank_pi] at hsum hrange
  rw [Fintype.card_subtype_compl (fun w : List.Vector A n => normal N w.val)] at hrange
  omega

end ACG
