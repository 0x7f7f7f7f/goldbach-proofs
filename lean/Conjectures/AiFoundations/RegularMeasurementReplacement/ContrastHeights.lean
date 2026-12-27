import Conjectures.AiFoundations.RegularMeasurementReplacement.ContrastPeaks

/-!
把整数残差的几何质量写成绝对值损失的幂，证明连通图上最优点差有极值。
-/
noncomputable section
namespace ContrastHeights

open ContrastExchange ContrastOrbitMass ContrastFrames ContrastPeaks ContrastTensor
  ContrastAtoms Finset Filter
open scoped Classical

variable {V : Type} {m : ℕ} {p : ℝ}

theorem atom_eq (hp : 0 < p) (hg : 0 < 1-p-p) (t : ℤ) :
    atom p p t = ContrastOrbitMass.norm (p/(1-p)) * (p/(1-p))^t.natAbs := by
  obtain ⟨h,_,hn⟩ := symmetric hp (by linarith)
  have habs : (t.natAbs : ℝ) = |(t : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have e : -cost (price p p) (price p p) t =
      t.natAbs * Real.log (p/(1-p)) := by
    unfold cost price
    rw [habs]
    split
    · rename_i hi
      rw [abs_of_nonneg hi]
      ring
    · rename_i hi
      rw [abs_of_neg (lt_of_not_ge hi)]
      ring
  unfold atom
  rw [e,Real.exp_nat_mul,Real.exp_log h,hn,show 1-p-p=1-2*p by ring]

theorem mass_eq (hp : 0 < p) (hg : 0 < 1-p-p) (a b : Fin m → V) (z : Row m) (g : V → ℤ) :
    weight p (res a b z g) =
      (1-p-p)^m * (p/(1-p))^(loss a b z g).toNat := by
  have he : loss a b z g = ↑(∑ i, ((res a b z g) i).natAbs) := by
    rw [Nat.cast_sum]
    unfold loss
    refine sum_congr rfl fun i _ => ?_
    rw [Int.natCast_natAbs]
    unfold res
    rw [abs_sub_comm]
  unfold weight mass rate
  simp_rw [atom_eq hp hg]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      prod_pow_eq_pow_sum,he,Int.toNat_natCast,(symmetric hp (by linarith)).2.2]
  rw [show 1-p-p=1-2*p by ring]

theorem extended (a b : Fin m → V) (z : Row m) (g : V → ℤ) (u v : V) (s : ℤ) :
    loss (put u a) (put v b) (put s z) g = loss a b z g + |g v-g u-s| := by
  unfold loss
  rw [Fin.sum_univ_succ,add_comm]
  simp only [put,Fin.cons_succ,Fin.cons_zero]

theorem nonneg (a b : Fin m → V) (z : Row m) (g : V → ℤ) :
    0 ≤ loss a b z g := sum_nonneg fun _ _ => abs_nonneg _

theorem bounded_residuals (a b : Fin m → V) (z : Row m) (M : ℤ) :
    (res a b z '' {g | loss a b z g = M}).Finite := by
  let I := ↥(Finset.Icc (-M) M)
  let f (x : Fin m → I) : Row m := fun i => (x i).val
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  change loss a b z g = M at hg
  have small (i : Fin m) : res a b z g i ∈ Finset.Icc (-M) M := by
    rw [mem_Icc, ← abs_le, ← hg]
    unfold res
    rw [abs_sub_comm]
    exact single_le_sum (f := fun j => |g (b j)-g (a j)-z j|) (fun _ _ => abs_nonneg _)
      (mem_univ i)
  exact ⟨fun i => ⟨_,small i⟩,rfl⟩

private theorem finite_map {A B : Type} {s : Set A} (f : A → B) (g : A → ℤ)
    (fin : (f '' s).Finite) (h : ∀ x y, f x = f y → g x = g y) :
    (g '' s).Finite := by
  let T := ↥(f '' s)
  let : Fintype T := fin.fintype
  choose pick hp using fun i : T => i.property
  refine (Set.finite_range (fun i : T => g (pick i))).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  let i : T := ⟨f x,x,hx,rfl⟩
  exact ⟨i,h _ _ (hp i).2⟩

private theorem get_ends (s : Set ℤ) (fin : s.Finite) (hn : s.Nonempty) :
    ∃ l r, l ∈ s ∧ r ∈ s ∧ ∀ i ∈ s, l ≤ i ∧ i ≤ r := by
  let t := fin.toFinset
  have ht : t.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x, fin.mem_toFinset.mpr hx⟩
  refine ⟨t.min' ht,t.max' ht,fin.mem_toFinset.mp (min'_mem t ht),
    fin.mem_toFinset.mp (max'_mem t ht),?_⟩
  intro i hi
  exact ⟨min'_le t i (fin.mem_toFinset.mpr hi), le_max' t i (fin.mem_toFinset.mpr hi)⟩

theorem endpoints {a b : Fin m → V} (con : Connected a b) (z : Row m) (u v : V) :
    ∃ M l r : ℤ, 0 ≤ M ∧ (∀ g, M ≤ loss a b z g) ∧
      (∃ g, loss a b z g = M ∧ g v-g u = l) ∧
      (∃ g, loss a b z g = M ∧ g v-g u = r) ∧
      ∀ g, loss a b z g = M → l ≤ g v-g u ∧ g v-g u ≤ r := by
  have low : ∀ t, (∃ g, loss a b z g = t) → 0 ≤ t := by
    rintro _ ⟨g,rfl⟩
    exact nonneg _ _ _ _
  obtain ⟨M,hM,h⟩ := Int.exists_least_of_bdd (P := fun t => ∃ g, loss a b z g = t)
    ⟨0,low⟩ ⟨_,0,rfl⟩
  have fin := finite_map (res a b z) (fun g => g v-g u) (bounded_residuals a b z M)
    (fun _ _ he => fixed con he u v)
  obtain ⟨x,hx⟩ := hM
  obtain ⟨l,r,hl,hr,hb⟩ := get_ends _ fin ⟨_,x,hx,rfl⟩
  exact ⟨M,l,r,low M ⟨x,hx⟩,fun g => h _ ⟨g,rfl⟩,hl,hr,fun g hg => hb _ ⟨g,hg,rfl⟩⟩

end ContrastHeights
