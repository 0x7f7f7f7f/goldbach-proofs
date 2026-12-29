import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Conjectures.TriangleLogSaving.Hd01.Realization
import Conjectures.TriangleLogSaving.Hd01.Admissible
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

-- EdgeSign
section
/-!
A table with entries in {-1,0,1} gives two disjoint sets as soon
as their underlying map into the edge set is injective.
-/
open Finset
open scoped Classical
noncomputable section
namespace HD01.Out

variable {α β γ : Type}

theorem split_sign (S : Finset α) (E : Finset β) (f : α → β) (x : α → ℤ)
    (hin : ∀ i ∈ S, f i ∈ E) (hi : Set.InjOn f S)
    (hb : ∀ i ∈ S, |x i| ≤ 1) :
    ∃ U V : Finset β, U ⊆ E ∧ V ⊆ E ∧ Disjoint U V ∧
      ∀ w : β → ℝ, (∑ e ∈ U, w e) - (∑ e ∈ V, w e) = ∑ i ∈ S, (x i:ℝ)*w (f i) := by
  let G := fun t => S.filter (fun i => x i = t)
  have sub (t : ℤ) : (G t).image f ⊆ E := by
    intro e he
    obtain ⟨i,hh,rfl⟩ := mem_image.mp he
    exact hin i (mem_filter.mp hh).1
  refine ⟨(G 1).image f,(G (-1)).image f,sub 1,sub (-1),?_,?_⟩
  · refine disjoint_left.mpr ?_
    intro e he he'
    obtain ⟨i,hi',rfl⟩ := mem_image.mp he
    obtain ⟨j,hj',hji⟩ := mem_image.mp he'
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi'
    obtain ⟨h₃,h₄⟩ := mem_filter.mp hj'
    have h : j = i := hi h₃ h₁ hji
    subst j
    omega
  · intro w
    have inj (t : ℤ) : Set.InjOn f ↑(G t) := hi.mono (filter_subset _ _)
    rw [sum_image (inj 1), sum_image (inj (-1))]
    simp only [G,sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl fun i h => ?_
    obtain ⟨_,_⟩ := abs_le.mp (hb i h)
    rcases (show x i = 1 ∨ x i = 0 ∨ x i = -1 by omega) with a|a|a <;> norm_num [a]

theorem count_eq {U V : Finset β} (f : β → ℕ)
    (h : ∀ w : ℕ → ℝ, (∑ e ∈ U, w (f e)) - (∑ e ∈ V, w (f e)) = 0)
    (t : ℕ) : (U.filter fun e => f e = t).card = (V.filter fun e => f e = t).card := by
  have he := sub_eq_zero.mp (h fun u => if u = t then 1 else 0)
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at he
  exact_mod_cast he

theorem labels_zero [DecidableEq γ] {S : Finset α} {l : α → γ} {x : α → ℤ}
    (h : ∀ c, (∑ e ∈ S, if l e = c then x e else 0) = 0)
    (w : γ → ℝ) : ∑ e ∈ S, (x e:ℝ)*w (l e) = 0 := by
  rw [← sum_fiberwise_of_maps_to (t := S.image l) (g := l) (s := S)
    (fun e he => mem_image_of_mem l he)]
  refine sum_eq_zero fun c _ => ?_
  have hv : ∑ e ∈ S.filter (fun e => l e = c), (x e:ℝ) = 0 := by
    rw [← Int.cast_sum,sum_filter,h,Int.cast_zero]
  calc
    _ = ∑ e ∈ S.filter (fun e => l e = c), (x e:ℝ)*w c :=
      sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]
    _ = 0 := by rw [← sum_mul, hv, zero_mul]

end HD01.Out
end
end

-- RFDef
section
namespace HD01.Rect

noncomputable def diff {ι : Type} (q : Rect ι) (f : ι → ℝ) : ℝ :=
  f q.a - f q.b - f q.c + f q.e

end HD01.Rect
end

-- EdgeTable
section
/-!
The sample table is integral. Expand each of its entries into the
four distinct edges at a fixed common multiplier.
-/
open Finset
open scoped Classical
noncomputable section
namespace HD01.Out

variable {Y Z z R d b N ℓ n : ℕ} {D : Finset ℕ} {S : Finset (Cell Y Z z D)}
    {μ : Fin 4 → ℕ × ℕ → ℝ} {η ε c C : ℝ}

def sign : Fin 4 → ℤ := ![1,-1,-1,1]

theorem sign_bound (i : Fin 4) : |sign i| = 1 := by
  fin_cases i <;> norm_num [sign]

def Margins (S : Finset (Cell Y Z z D)) (x : Cell Y Z z D → ℤ) : Prop :=
  ∀ i a, (∑ e ∈ S, if Ar.lab i e = a then x e else 0) = 0

def form (S : Finset (Cell Y Z z D)) (x : Cell Y Z z D → ℤ)
    (ℓ : ℕ) (w : Edge → ℝ) : ℝ :=
  ∑ e ∈ S, (x e:ℝ) * (e.sites ℓ).diff w

theorem tables (h : Ar.Good Y Z z R d b N D S μ η ε c C)
    (hl : 0 < ℓ) (hm : ∀ e ∈ S, (e.sites ℓ).In (edges n))
    {x : Cell Y Z z D → ℤ} (hx : ∀ e ∈ S, |x e| ≤ 1) :
    ∃ U V : Finset Edge, U ⊆ edges n ∧ V ⊆ edges n ∧ Disjoint U V ∧
      ∀ w : Edge → ℝ, (∑ e ∈ U, w e) - (∑ e ∈ V, w e) = form S x ℓ w := by
  let P := S ×ˢ (univ : Finset (Fin 4))
  let f := fun p : Cell Y Z z D × Fin 4 => Ar.edge ℓ p.1 p.2
  let v := fun p : Cell Y Z z D × Fin 4 => x p.1 * sign p.2
  have hf : ∀ i ∈ P, f i ∈ edges n := by
    rintro ⟨e,i⟩ hi
    obtain ⟨ha,hb,hc,he⟩ := hm e (mem_product.mp hi).1
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact he
  have hi : Set.InjOn f P := by
    rintro ⟨e,i⟩ he ⟨t,j⟩ ht hj
    obtain ⟨a,b'⟩ := h.sep ℓ hl e (mem_product.mp he).1 t (mem_product.mp ht).1 i j hj
    exact Prod.ext a b'
  have hv (i : Cell Y Z z D × Fin 4) (hi : i ∈ P) : |v i| ≤ 1 := by
    unfold v
    rw [abs_mul,sign_bound,mul_one]
    exact hx i.1 (mem_product.mp hi).1
  obtain ⟨U,V,hu,hv',hd,hw⟩ := split_sign P (edges n) f v hf hi hv
  refine ⟨U,V,hu,hv',hd,fun w => (hw w).trans ?_⟩
  rw [show P = S ×ˢ (univ : Finset (Fin 4)) from rfl, sum_product]
  unfold form
  refine sum_congr rfl fun e _ => ?_
  rw [Fin.sum_univ_four]
  change (↑(x e * 1) : ℝ)*w (e.sites ℓ).a + (↑(x e * (-1)) : ℝ)*w (e.sites ℓ).b +
    (↑(x e * (-1)) : ℝ)*w (e.sites ℓ).c + (↑(x e * 1) : ℝ)*w (e.sites ℓ).e =
    (x e:ℝ) * (e.sites ℓ).diff w
  simp only [Rect.diff,Int.cast_mul,Int.cast_neg,Int.cast_one]
  ring

theorem p_zero (S : Finset (Cell Y Z z D)) (x : Cell Y Z z D → ℤ)
    (ℓ : ℕ) (w : ℕ → ℝ) : form S x ℓ (fun e => w e.2.1) = 0 := by
  refine sum_eq_zero fun e _ => ?_
  simp only [Rect.diff, Cell.sites, Part.link]
  ring

theorem q_zero (S : Finset (Cell Y Z z D)) (x : Cell Y Z z D → ℤ)
    (ℓ : ℕ) (w : ℕ → ℝ) : form S x ℓ (fun e => w e.2.2) = 0 := by
  refine sum_eq_zero fun e _ => ?_
  simp only [Rect.diff, Cell.sites, Part.link]
  ring

end HD01.Out
end
end

-- EdgeMargins
section
open Finset
open scoped Classical
noncomputable section
namespace HD01.Out

variable {Y Z z R d b N ℓ n : ℕ} {D : Finset ℕ} {S : Finset (Cell Y Z z D)}
    {x : Cell Y Z z D → ℤ} {μ : Fin 4 → ℕ × ℕ → ℝ} {η ε c C : ℝ}

private def mult (a : ℕ) (u : ℕ × ℕ) := a * (u.1 * u.2)

theorem a_zero (h : Margins S x) (ℓ : ℕ) (w : ℕ → ℝ) :
    form S x ℓ (fun e => w e.1.1) = 0 := by
  have hh (i : Fin 4) (a : ℕ) :
      ∑ e ∈ S, (x e:ℝ) * w (mult a (Ar.lab i e)) = 0 :=
    labels_zero (h i) (fun u => w (mult a u))
  have h0 := hh 0 (ℓ*(9*(z+2)))
  have h1 := hh 0 (ℓ*(3*(z+2)))
  have h2 := hh 2 (ℓ*(3*(z+2)))
  have h3 := hh 2 (ℓ*(3*z))
  simp only [form,Rect.diff,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
  simp only [Cell.sites,Part.link,Part.tag,Part.seed,Nat.mul_assoc]
  simp only [Ar.lab, mult, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Nat.mul_assoc] at h0 h1 h2 h3
  rw [h0,h1,h2,h3]
  ring

theorem b_zero (h : Margins S x) (ℓ : ℕ) (w : ℕ → ℝ) :
    form S x ℓ (fun e => w e.1.2) = 0 := by
  have hh (i : Fin 4) (a : ℕ) :
      ∑ e ∈ S, (x e:ℝ) * w (mult a (Ar.lab i e)) = 0 :=
    labels_zero (h i) (fun u => w (mult a u))
  have h0 := hh 1 (ℓ*(3*z*(z+2)))
  have h1 := hh 3 (ℓ*(3*(z+2)))
  have h2 := hh 1 (ℓ*(3*(z+2)))
  have h3 := hh 3 (ℓ*9)
  simp only [form,Rect.diff,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib]
  simp only [Cell.sites,Part.link,Part.tag,Part.seed,Nat.mul_assoc]
  simp only [Ar.lab, mult, Matrix.cons_val_one, Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.tail_cons, Matrix.head_cons, Nat.mul_assoc] at h0 h1 h2 h3
  rw [h0,h1,h2,h3]
  ring


end HD01.Out
end
end
