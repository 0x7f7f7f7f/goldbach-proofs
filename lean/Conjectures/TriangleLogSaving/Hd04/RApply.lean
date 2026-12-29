import Conjectures.TriangleLogSaving.Hd04.RCount
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
noncomputable section
namespace HD04.Grid

variable {ι κ : Type}

def Pattern (r c : ι → ℕ) (g : ℝ) (q : Rect ι) : Prop :=
  r q.a = r q.b ∧ r q.c = r q.e ∧ c q.a = c q.c ∧ c q.b = c q.e ∧
  g ≤ (r q.c : ℝ) - r q.a ∧ g ≤ (c q.b : ℝ) - c q.a

def Same (f : ι → κ) (q : Rect ι) : Prop :=
  f q.b = f q.a ∧ f q.c = f q.a ∧ f q.e = f q.a

def part (s : Finset ι) (r c : ι → ℕ) (i j : ℕ) :=
  (s.filter fun x => r x = i).filter fun x => c x = j

theorem mem_part {s : Finset ι} {r c : ι → ℕ} {i j : ℕ} {x : ι} :
    x ∈ part s r c i j ↔ (x ∈ s ∧ r x = i) ∧ c x = j := by simp only [part,mem_filter]

private theorem get_rect (s : Finset ι) (r c : ι → ℕ) (g : ℝ)
    (hx : ∀ q, q.In s → ¬ Pattern r c g q)
    {i j k l : ℕ}
    (hf : Full (fun i j => ((part s r c i j).card:ℝ)) i j k l) :
    |(i:ℝ) - j| < g ∨ |(k:ℝ) - l| < g := by
  have pick (i j : ℕ) (h : 0 < ((part s r c i j).card:ℝ)) :
      ∃ y ∈ s, r y = i ∧ c y = j := by
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp h)
    exact ⟨y,(mem_part.mp hy).1.1,(mem_part.mp hy).1.2,(mem_part.mp hy).2⟩
  obtain ⟨x00,h00,h0,hk⟩ := pick _ _ hf.1
  obtain ⟨x01,h01,h1,hl⟩ := pick _ _ hf.2.1
  obtain ⟨x10,h10,h2,hk'⟩ := pick _ _ hf.2.2.1
  obtain ⟨x11,h11,h3,hl'⟩ := pick _ _ hf.2.2.2
  by_contra! h
  rcases le_abs.mp h.1 with hA | hA <;> rcases le_abs.mp h.2 with hB | hB
  · apply hx ⟨x11,x10,x01,x00⟩ ⟨h11,h10,h01,h00⟩
    simpa only [Pattern,h0,h1,h2,h3,hk,hl,hk',hl',true_and] using And.intro hA hB
  · apply hx ⟨x10,x11,x00,x01⟩ ⟨h10,h11,h00,h01⟩
    simpa only [Pattern,h0,h1,h2,h3,hk,hl,hk',hl',true_and,neg_sub] using And.intro hA hB
  · apply hx ⟨x01,x00,x11,x10⟩ ⟨h01,h00,h11,h10⟩
    simpa only [Pattern,h0,h1,h2,h3,hk,hl,hk',hl',true_and,neg_sub] using And.intro hA hB
  · apply hx ⟨x00,x01,x10,x11⟩ ⟨h00,h01,h10,h11⟩
    simpa only [Pattern,h0,h1,h2,h3,hk,hl,hk',hl',true_and,neg_sub] using And.intro hA hB

theorem card_fibres {S : Finset ι} {T : Finset κ} [DecidableEq κ]
    {r : ι → κ} (hs : ∀ x ∈ S, r x ∈ T) :
    (S.card:ℝ) = ∑ i ∈ T, ((S.filter fun x => r x = i).card:ℝ) := by
  exact_mod_cast card_eq_sum_card_fiberwise hs

theorem unfilled {T : Finset ℕ} {g N m a B : ℝ} {S : Finset ι} {r c : ι → ℕ}
    (ht : (T.card:ℝ) ≤ N) (hc : ∀ i ∈ T, ((close T g i).card:ℝ) ≤ m)
    (hn : 0 ≤ N) (hm : 0 ≤ m) (ha : 0 ≤ a) (hma : 2*m ≤ a^2*N)
    (hr : ∀ x ∈ S, r x ∈ T ∧ c x ∈ T) (hb : 0 ≤ B)
    (hw : ∀ i ∈ T, ∀ j ∈ T, ((part S r c i j).card:ℝ) ≤ B)
    (hx : ∀ q, q.In S → ¬ Pattern r c g q) :
    (S.card:ℝ) ≤ a * N^2 * B := by
  calc
    _ = ∑ i ∈ T, ∑ j ∈ T, ((part S r c i j).card:ℝ) := by
      rw [card_fibres (r := r) (T := T) (fun x h => (hr x h).1)]
      refine sum_congr rfl fun i _ => card_fibres (r := c) ?_
      exact fun x h => (hr x (mem_filter.mp h).1).2
    _ ≤ _ := bound ht hc hn hm hb (fun i hi j hj => ⟨Nat.cast_nonneg _, hw i hi j hj⟩)
      (fun _ _ _ _ _ _ _ _ => get_rect S r c g hx) ha hma

end HD04.Grid
