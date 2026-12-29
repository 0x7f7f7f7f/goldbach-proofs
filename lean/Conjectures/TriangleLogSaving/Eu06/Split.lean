import Conjectures.TriangleLogSaving.Eu06.Axes
open Finset Real
open scoped Classical
noncomputable section
namespace EU6.Cost
variable {α β : Type} {d k : ℕ}
variable {A S : Finset α} {f : Fin d → α → ℝ} {p : α → Color d} {v : Color d}

def light (A : Finset α) (p : α → Color d) (k : ℕ) := A.filter fun x => p x ∉ heavy A p k
def err (A : Finset α) (p : α → Color d) (k : ℕ) (v : Color d) (x : α) : ℝ :=
  4*k + (if p x ∉ heavy A p k then d else 0 : ℝ) +
    (if v ∈ rare (heavy A p k) k then d else 0 : ℝ)

lemma predict (hm : monot A f p) (hc : Chain v f S) (k : ℕ) :
    ∃ b : Color d, ∀ x ∈ A ∩ S, cnt (diff b (p x)) ≤ err A p k v x := by
  have basic (b : Color d) (x : α) : cnt (diff b (p x)) ≤ d := by
    have h := mono (filter_subset _ _ : diff b (p x) ⊆ univ)
    simpa only [cnt,diff,card_univ,Fintype.card_fin] using h
  by_cases ex : ∃ y ∈ A ∩ S, p y ∈ heavy A p k
  · obtain ⟨y,hy,ht⟩ := ex
    refine ⟨p y,fun x hx => ?_⟩
    unfold err
    by_cases hb : v ∈ rare (heavy A p k) k
    · rw [ite_eq_left hb]
      exact (basic _ _).trans (le_add_of_nonneg_left (by split <;> positivity))
    rw [ite_eq_right hb,add_zero]
    by_cases hl : p x ∈ heavy A p k
    · rw [ite_eq_right (not_not.mpr hl),add_zero]
      suffices h : (diff (p y) (p x)).card ≤ 4*k by unfold cnt; exact_mod_cast h
      by_contra! h
      have hne : y ≠ x := by
        intro he
        subst y
        simp [diff] at h
      obtain ⟨ay,sy⟩ := mem_inter.mp hy
      obtain ⟨ax,sx⟩ := mem_inter.mp hx
      apply hb
      rcases hc y sy x sx hne with h' | h'
      · exact mem_biUnion.mpr ⟨_,ht,mem_biUnion.mpr ⟨_,hl,by
          rw [ite_eq_left h]; exact mem_filter.mpr ⟨mem_univ _,comp hm ay ax h'⟩⟩⟩
      · have he : diff (p x) (p y) = diff (p y) (p x) := by
          ext j; simp [diff,ne_comm]
        rw [←he] at h
        exact mem_biUnion.mpr ⟨_,hl,mem_biUnion.mpr ⟨_,ht,by
          rw [ite_eq_left h]; exact mem_filter.mpr ⟨mem_univ _,comp hm ax ay h'⟩⟩⟩
    rw [ite_eq_left hl]
    exact (basic _ _).trans (le_add_of_nonneg_left (by positivity))
  refine ⟨fun _ => true,fun x hx => ?_⟩
  have hn : p x ∉ heavy A p k := fun h => ex ⟨x,hx,h⟩
  unfold err
  rw [ite_eq_left hn]
  refine (basic _ _).trans ?_
  split <;> linarith

lemma cost_one (hm : monot A f p) (hc : Chain v f S) (k : ℕ) :
    (∑ j, loss (A ∩ S) (fun x => p x j)) ≤
    ∑ x ∈ A ∩ S, ((d:ℝ)/100000000 + 30*err A p k v x) := by
  obtain ⟨b,hb⟩ := predict hm hc k
  refine (sum_le_sum (s:=univ) (fun j _ =>
    pred_loss (A ∩ S) (fun x => p x j) (b j))).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have ht : (∑ j, cnt ((A ∩ S).filter fun x => p x j ≠ b j)) ≤
      ∑ x ∈ A ∩ S, err A p k v x := by
    simp_rw [← sum_cnt, sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun x hx => le_trans (le_of_eq ?_) (hb x hx)
    rw [← sum_cnt]
    unfold diff
    simp only [sum_filter,ne_comm]
  unfold cnt at *
  linarith

lemma dis_sum {W : Finset (Finset α)} (hw : (W : Set (Finset α)).PairwiseDisjoint id)
    (A : Finset α) (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (∑ C ∈ W, ∑ x ∈ A ∩ C, g x) ≤ ∑ x ∈ A, g x := by
  have hh : (W : Set (Finset α)).PairwiseDisjoint (fun C => A ∩ C) := by
    intro i hi j hj hne
    exact (hw hi hj hne).mono inter_subset_right inter_subset_right
  rw [← sum_biUnion hh]
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr fun _ _ => inter_subset_left)
    (fun x _ _ => hg x)

variable {W : Color d → Finset (Finset α)}
def Grid (f : Fin d → α → ℝ) (W : Color d → Finset (Finset α)) : Prop :=
  ∀ v, (W v : Set (Finset α)).PairwiseDisjoint id ∧ ∀ C ∈ W v, Chain v f C

def charge [DecidableEq β] [Fintype β] (W : Color d → Finset (Finset α))
    (A : Finset α) (p : α → β) :=
  ∑ v, ∑ C ∈ W v, loss (A ∩ C) p

lemma whole_bound (hw : Grid f W) (hm : monot A f p) :
    charge W A p ≤ amount d * cnt A * log ((d:ℝ)+1) := by
  unfold charge
  have hpos : 0 ≤ log ((d:ℝ)+1) := log_nonneg (by simp)
  have h (v : Color d) : (∑ C ∈ W v, loss (A ∩ C) p) ≤ cnt A * log ((d:ℝ)+1) := by
    refine (sum_le_sum (s:=W v) (f:=fun C => loss (A ∩ C) p)
      (g:=fun C => cnt (A ∩ C)* log ((d:ℝ)+1)) ?_).trans ?_
    · intro C hc
      apply image_loss (by positivity)
      unfold cnt
      exact_mod_cast narrow hm ((hw v).2 _ hc)
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (by
      simp_rw [← sum_cnt]
      exact dis_sum (hw v).1 _ _ (fun _ => zero_le_one)) hpos
  have hl := sum_le_sum (s:=univ) (fun v _ => h v)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc] at hl
  exact hl

lemma avg_bound (hw : Grid f W) (hm : monot A f p) (k : ℕ) :
    (∑ j, charge W A (fun x => p x j)) ≤
    amount d * (cnt A * ((d:ℝ)/100000000) +
       30 * (cnt A * (4*k) + (d:ℝ)*cnt (light A p k))) +
       30 * (d:ℝ) * cnt A * cnt (rare (heavy A p k) k) := by
  unfold charge
  rw [sum_comm]
  have h (v : Color d) : (∑ j, ∑ C ∈ W v, loss (A ∩ C) (fun x => p x j)) ≤
      ∑ x ∈ A, ((d:ℝ)/100000000 + 30*err A p k v x) := by
    rw [sum_comm]
    exact (sum_le_sum (fun C hC => cost_one hm ((hw v).2 C hC) k)).trans
      (dis_sum (hw v).1 _ _ (fun x => by unfold err; split_ifs <;> positivity))
  refine (sum_le_sum (s:=univ) fun v _ => h v).trans_eq ?_
  simp only [err, sum_add_distrib, ← mul_sum, sum_const,nsmul_eq_mul,
    ← sum_filter,card_univ]
  rw [show (univ.filter fun a => a ∈ rare (heavy A p k) k) = rare (heavy A p k) k by ext; simp]
  unfold cnt light amount
  ring

end EU6.Cost
