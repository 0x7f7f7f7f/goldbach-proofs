import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.CoreWords
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Diamond
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Primitive
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Termination

noncomputable section
open scoped Classical
namespace ACG
open CoreWords

namespace CoreWords

variable {A K : Type} [Field K]
  {N : A → A → Prop} {f g b : List A → K} {w : List A} {n : ℕ}
  {rank : List A → ℕ}

-- Solve by natural rank. The equations at each rank see only values at smaller ranks.
private theorem ranked_solution (rank : List A → ℕ)
    (H : List A → (List A → K) → K) :
    ∃ F : List A → K, ∀ u, F u = H u (fun v => if rank v < rank u then F v else 0) := by
  let H' := fun (u : List A) (rec : ∀ v, rank v < rank u → K) =>
    H u (fun v => if h : rank v < rank u then rec v h else 0)
  have hwf : WellFounded (fun v u => rank v < rank u) := (measure rank).wf
  let F := hwf.fix (C := fun _ => K) H'
  refine ⟨F, fun u => ?_⟩
  conv_lhs => rw [show F u = _ from hwf.fix_eq (C := fun _ => K) H' u]
  simp only [H', dite_eq_ite, F]

variable [DecidableEq A] {S : Finset A}

private structure RankLaws (N : A → A → Prop) (S : Finset A) (rank : List A → ℕ) : Prop where
  rot : ∀ w : List A, w.toFinset = S → rank (w.rotate 1) = rank w
  dec : ∀ (l : List A) (x y : A) (r : List A), N x y → x ≠ y →
    (l ++ x :: y :: r).toFinset = S → rank (l ++ y :: x :: r) < rank (l ++ x :: y :: r)

private def reducedValue (N : A → A → Prop) (f : List A → K) (w : List A) : K :=
  if h : ∃ z : K, force N f w z then h.choose else 0

private lemma reducedValue_spec (f : List A → K) (hw : ¬ normal N w) :
    force N f w (reducedValue N f w) := by
  obtain ⟨l,x,y,r,hxy,he⟩ := reducible_of_not_normal hw
  have h : ∃ z : K, force N f w z :=
    ⟨_, l, x, y, r, hxy, he, rfl⟩
  rw [reducedValue, dite_eq_left h]
  exact h.choose_spec

-- A normal word with a non-normal seam becomes internally reducible after
-- one rotation. Its value can therefore be prescribed in this same rank.
private def assign (N : A → A → Prop) (S : Finset A) (n : ℕ) (g b : List A → K)
    (w : List A) (lower : List A → K) : K :=
  if inSlice n S w then
    if normal N w then
      if closed N w then b w
      else g w + sgn K n * reducedValue N lower (w.rotate 1)
    else reducedValue N lower w
  else 0

private lemma assign_rules (hr : RankLaws N S rank) (hb : exactSupport n S b)
    (hrot : ∀ w, closed N w → del K n b w = g w)
    (hf : ∀ u, f u = assign N S n g b u (fun v => if rank v < rank u then f v else 0)) :
    exactSupport n S f ∧
    (∀ w, inSlice n S w → ¬ normal N w → force N f w (f w)) ∧
    (∀ w, inSlice n S w → normal N w → del K n f w = g w) ∧
    (∀ w, closed N w → f w = b w) := by
  have hs : exactSupport n S f := by
    intro u hu
    by_contra h
    have hh : ¬ inSlice n S u := h
    exact hu ((hf u).trans (ite_eq_right hh))
  have hc (u : List A) (hu : closed N u) : f u = b u := by
    by_cases h : inSlice n S u
    · have hn : normal N u := by simpa only [List.rotate_zero] using hu 0
      rw [hf u, assign, ite_eq_left h, ite_eq_left hn, ite_eq_left hu]
    · rw [support_zero hs h, support_zero hb h]
  refine ⟨hs, ?_, ?_, hc⟩
  · intro u h hn
    rw [hf u, assign, ite_eq_left h, ite_eq_right hn]
    obtain ⟨l,x,y,r,hxy,he,hz⟩ :=
      reducedValue_spec (fun v => if rank v < rank u then f v else 0) hn
    refine ⟨l,x,y,r,hxy,he,?_⟩
    by_cases hne : x = y
    · simpa only [ite_eq_left hne] using hz
    · subst u
      simpa only [ite_eq_right hne, ite_eq_left (hr.dec l x y r hxy hne h.2)] using hz
  · intro u h hn
    by_cases hcl : closed N u
    · rw [del, hc _ hcl, hc _ (closed_rotate hcl 1)]
      exact hrot _ hcl
    have hbad : ¬ normal N (u.rotate 1) := fun h' => hcl (closed_of_normal_rotate hn h')
    rw [del, hf u, assign, ite_eq_left h, ite_eq_left hn, ite_eq_right hcl]
    rw [hf (u.rotate 1), assign, ite_eq_left (h.rotate 1), ite_eq_right hbad, hr.rot u h.2]
    exact add_sub_cancel_right _ _

variable [CharZero K]

-- At fixed rank, the equations with smaller ranks already satisfy all
-- graph relations. The ordinary linear diamond shows that a chosen
-- reduction then gives the value required by every internal pair.
private lemma force_graph (hpos : Poset N) (hr : RankLaws N S rank)
    (hs : exactSupport n S f)
    (hf : ∀ w, inSlice n S w → ¬ normal N w → force N f w (f w)) :
    graph N f := by
  have main (m : ℕ) : ∀ (l : List A) (x y : A) (r : List A), N x y →
      inSlice n S (l ++ x :: y :: r) → rank (l ++ x :: y :: r) = m →
      f (l ++ x :: y :: r) + f (l ++ y :: x :: r) = 0 := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro l x y r hxy h hsize
      let P := fun v => inSlice n S v ∧ rank v < m
      have hP : ∀ (s : List A) (a b : A) (t : List A), N a b → a ≠ b →
          P (s ++ a :: b :: t) → P (s ++ b :: a :: t) := by
        intro s a b t hab hne hv
        exact ⟨hv.1.swap, (hr.dec s a b t hab hne hv.1.2).trans hv.2⟩
      have hlow : ∀ (s : List A) (a b : A) (t : List A), N a b → P (s ++ a :: b :: t) →
          f (s ++ a :: b :: t) + f (s ++ b :: a :: t) = 0 := by
        intro s a b t hab hv
        exact ih _ hv.2 s a b t hab hv.1 rfl
      have hnext : ∀ (s : List A) (a b : A) (t : List A), N a b → a ≠ b →
          l ++ x :: y :: r = s ++ a :: b :: t → P (s ++ b :: a :: t) := by
        intro s a b t hab hne he
        rw [he] at h hsize
        exact ⟨h.swap, (hr.dec s a b t hab hne h.2).trans_eq hsize⟩
      have hnew : force N f (l ++ x :: y :: r) (if x = y then 0 else -f (l ++ y :: x :: r)) :=
        ⟨l, x, y, r, hxy, rfl, rfl⟩
      have he := force_unique hpos hP hlow hnext
        (hf _ h (not_normal_of_pair l x y r hxy)) hnew
      by_cases heq : x = y
      · subst y
        rw [ite_eq_left rfl] at he
        rw [he, zero_add]
      · rw [ite_eq_right heq] at he
        exact eq_neg_iff_add_eq_zero.mp he
  intro l x y r hxy
  by_cases h : inSlice n S (l ++ x :: y :: r)
  · exact main _ _ _ _ _ hxy h rfl
  have h' : ¬ inSlice n S (l ++ y :: x :: r) := fun hh => h hh.swap
  rw [support_zero hs h, support_zero hs h', zero_add]

omit [DecidableEq A] [CharZero K] in
private lemma tail_del (n : ℕ) (hf : graph N f) : tail N (del K n f) := by
  intro z l x y r hxy
  have h := hf (z :: l) x y r hxy
  have h' := hf l x y (r ++ [z]) hxy
  simp only [del, rotate_one, List.append_assoc, List.cons_append] at h h' ⊢
  rw [sub_add_sub_comm, h, ← mul_add, h', mul_zero, sub_zero]

private lemma agree_on_bad_tail (hr : RankLaws N S rank) (hf : tail N f) (hg : tail N g)
    (hw : inSlice n S w) (hbad : ¬ normal N w.tail)
    (ih : ∀ v, inSlice n S v → rank v < rank w → f v = g v) : f w = g w := by
  cases w with
  | nil => exact (hbad List.isChain_nil).elim
  | cons z u =>
    change ¬ normal N u at hbad
    obtain ⟨l,x,y,r,hxy,rfl⟩ := reducible_of_not_normal hbad
    have h := hf z l x y r hxy
    have h' := hg z l x y r hxy
    by_cases he : x = y
    · subst y
      exact (add_self_eq_zero.mp h).trans (add_self_eq_zero.mp h').symm
    · have hv := ih _ (inSlice.swap (l := z :: l) hw) (hr.dec (z :: l) x y r hxy he hw.2)
      exact (eq_neg_of_add_eq_zero_left h).trans
        ((congrArg Neg.neg hv).trans (eq_neg_of_add_eq_zero_left h').symm)

omit [CharZero K] in
private lemma rank_rotate (hr : RankLaws N S rank) (hw : inSlice n S w) (i : ℕ) :
    rank (w.rotate i) = rank w := by
  induction i with
  | zero => rw [List.rotate_zero]
  | succ i ih =>
    rw [← List.rotate_rotate, hr.rot _ (hw.rotate i).2, ih]

-- The difference equation is already known on normal words. On bad
-- tails it follows by descent, leaving at most one cut in each orbit.
private lemma del_match (hr : RankLaws N S rank) (hn : 3 ≤ n) (hs : exactSupport n S g)
    (ht : tail N g) (hc : cycsum K n g) (hsf : exactSupport n S f) (hf : graph N f)
    (heq : ∀ w, inSlice n S w → normal N w → del K n f w = g w) :
    del K n f = g := by
  have main (m : ℕ) : ∀ u, inSlice n S u → rank u = m → del K n f u = g u := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro u hu hm
      refine complete_cycle (N := N) hn (del_cycsum n f) hc hu.1 ?_
      intro i _ hi
      rcases hi with h | h
      · exact heq _ (hu.rotate i) h
      · refine agree_on_bad_tail hr (tail_del n hf) ht (hu.rotate i) h ?_
        intro v hv hlt
        exact ih _ ((hlt.trans_eq (rank_rotate hr hu i)).trans_eq hm) _ hv rfl
  funext u
  by_cases h : inSlice n S u
  · exact main _ u h rfl
  have h' : ¬ inSlice n S (u.rotate 1) := by
    simpa only [inSlice, List.length_rotate, rotate_finset] using h
  rw [del, support_zero hsf h, support_zero hsf h', support_zero hs h, mul_zero, sub_zero]

private lemma zero_on_slice (hr : RankLaws N S rank) (hf : graph N f)
    (hsing : sing n f) (hz : ∀ w, closed N w → f w = 0)
    (hw : inSlice n S w) : f w = 0 := by
  generalize he : rank w = m
  induction m using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    have hbad (v : List A) (hv : inSlice n S v) (hm : rank v = m) (h : ¬ normal N v) :
        f v = 0 := by
      obtain ⟨l,x,y,r,hxy,rfl⟩ := reducible_of_not_normal h
      have hrel := hf l x y r hxy
      by_cases hne : x = y
      · subst y
        exact add_self_eq_zero.mp hrel
      have hlow := (hr.dec l x y r hxy hne hv.2).trans_eq hm
      have hzero := ih _ hlow hv.swap rfl
      exact (eq_neg_of_add_eq_zero_left hrel).trans ((congrArg Neg.neg hzero).trans neg_zero)
    by_cases h : normal N w
    · by_cases h' : normal N (w.rotate 1)
      · exact hz w (closed_of_normal_rotate h h')
      have hzero := hbad _ (hw.rotate 1) ((hr.rot w hw.2).trans he) h'
      rw [hsing w, hzero, mul_zero]
    · exact hbad w hw he h

end CoreWords

variable {A K : Type} [Fintype A] [DecidableEq A] [Field K] [CharZero K]
  {N : A → A → Prop} {S : Finset A} {n : ℕ} {g : List A → K}

theorem core_extend (hpos : Poset N) (hconn : connected N S) (hn : 3 ≤ n)
    (hs : exactSupport n S g) (ht : tail N g) (hc : cycsum K n g)
    (b : List A → K) (hb : exactSupport n S b)
    (hrot : ∀ w, closed N w → del K n b w = g w) :
    ∃ f : List A → K, exactSupport n S f ∧ graph N f ∧ del K n f = g ∧
      ∀ w, closed N w → f w = b w := by
  obtain ⟨r, hrot', hdec⟩ := cyclic_rank hpos hconn
  have hr : RankLaws N S r := ⟨hrot', hdec⟩
  obtain ⟨f, hf⟩ := ranked_solution r (assign N S n g b)
  obtain ⟨hsf, hforce, heq, hclosed⟩ := assign_rules hr hb hrot hf
  have hgraph := force_graph hpos hr hsf hforce
  exact ⟨f, hsf, hgraph, del_match hr hn hs ht hc hsf hgraph heq, hclosed⟩

theorem core_exact (hpos : Poset N) (hconn : connected N S) (hn : 3 ≤ n)
    (hs : exactSupport n S g) (ht : tail N g) (hc : cycsum K n g) :
    ∃ f : List A → K, exactSupport n S f ∧ graph N f ∧ del K n f = g := by
  obtain ⟨b, hdel, hsup⟩ := primitive_exists (by omega) hc (fun w hw => (hs w hw).1)
  have hb : exactSupport n S b := by
    intro w hw
    obtain ⟨i,hi⟩ := hsup w hw
    simpa only [List.length_rotate, rotate_finset] using hs _ hi
  obtain ⟨f, hsf, hgraph, heq, _⟩ := core_extend hpos hconn hn hs ht hc b hb
    (fun w _ => congrFun hdel w)
  exact ⟨f, hsf, hgraph, heq⟩

theorem core_unique (hpos : Poset N) (hconn : connected N S) (_hn : 3 ≤ n)
    {f : List A → K} (hs : exactSupport n S f) (hf : graph N f) (hr : sing n f)
    (hz : ∀ w, closed N w → f w = 0) : f = 0 := by
  obtain ⟨r, hrot, hdec⟩ := cyclic_rank hpos hconn
  have hlaw : RankLaws N S r := ⟨hrot, hdec⟩
  funext w
  by_cases h : inSlice n S w
  · exact zero_on_slice hlaw hf hr hz h
  · exact support_zero hs h

theorem core_boundary (hpos : Poset N) (hconn : connected N S) (hn : 3 ≤ n)
    (b : List A → K) (hb : exactSupport n S b) (hr : sing n b) :
    ∃ f : List A → K, exactSupport n S f ∧ graph N f ∧ sing n f ∧
      ∀ w, closed N w → f w = b w := by
  have hs : exactSupport n S (0 : List A → K) := fun w h => (h rfl).elim
  have ht : tail N (0 : List A → K) := fun _ _ _ _ _ _ => zero_add _
  have hc : cycsum K n (0 : List A → K) := by
    intro w _
    simp
  obtain ⟨f, hsf, hgraph, heq, hclosed⟩ :=
    core_extend hpos hconn hn hs ht hc b hb (fun w _ => sub_eq_zero.mpr (hr w))
  exact ⟨f, hsf, hgraph, fun w => sub_eq_zero.mp (congrFun heq w), hclosed⟩

end ACG
