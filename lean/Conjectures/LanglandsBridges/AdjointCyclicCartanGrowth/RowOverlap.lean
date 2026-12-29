import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.RowRank
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Projectors

noncomputable section
open scoped Classical
namespace ACG

variable {A K X : Type} [Field K] {N : A → A → Prop} {b : A → ℕ}
    {q : A → X → K} {d : List A → Module.Dual K (X → K)} {rank : List A → ℕ}

private theorem mon_last {x y z : A} :
    mon q [x,y] * q z = mon q [x,y,z] := by
  funext v
  simp [mon, mul_assoc]

private theorem mon_first {x y z : A} :
    mon q [y,z] * q x = mon q [x,y,z] := by
  funext v
  simp [mon]
  ring

variable [Fintype A]

private theorem two_cuts (q : A → X → K) (f : List A → K) (l t : List A) :
    ∑ z, formAt q f l (z :: t) * q z = ∑ x, formAt q f (l ++ [x]) t * q x := by
  simp only [formAt, Finset.sum_mul, smul_mul_assoc, List.append_assoc, List.singleton_append]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [mon_last, mon_first]

private theorem single_triple (F : A → A → A → K) (a i j : A)
    (ho : ∀ z u v, (z,u,v) ≠ (a,i,j) → F z u v = 0) :
    ∑ z, ∑ u, ∑ v, F z u v = F a i j := by
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
        (fun v _ hv => ho a i v (by simp [hv]))
    · exact fun u _ hu => Finset.sum_eq_zero fun v _ => ho a u v (by simp [hu])
  · exact fun z _ hz => Finset.sum_eq_zero fun u _ =>
      Finset.sum_eq_zero fun v _ => ho z u v (by simp [hz])

private theorem overlap_eval (hb : BasisOK N b q) (hd : Projections N b q d)
    (D : Module.Dual K (X → K)) (f : List A → K) (L R : A → List A) (a i j : A) (h : N i j)
    (hc : D (mon q [i,j] * q a) = 1)
    (ho : ∀ z u v, N u v → D (mon q [u,v] * q z) ≠ 0 → (z,u,v) ≠ (a,i,j) →
      row q d f (L z) u v (R z) = 0) :
    D (∑ z, formAt q f (L z) (R z) * q z) = row q d f (L a) i j (R a) := by
  let F (z u v : A) :=
    if N u v then row q d f (L z) u v (R z) * D (mon q [u,v] * q z) else 0
  have he : D (∑ z, formAt q f (L z) (R z) * q z) = ∑ z, ∑ u, ∑ v, F z u v := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [form_expand hb hd]
    simp only [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hu : N u v
    · simp only [F, ite_eq_left hu, smul_mul_assoc, map_smul, smul_eq_mul]
    · simp only [F, ite_eq_right hu, zero_mul, map_zero]
  have hf : ∀ z u v, (z,u,v) ≠ (a,i,j) → F z u v = 0 := by
    intro z u v hne
    unfold F
    split
    next huv =>
      by_cases hm : D (mon q [u,v] * q z) = 0
      · rw [hm, mul_zero]
      · rw [ho z u v huv hm hne, zero_mul]
    next => rfl
  rw [he, single_triple F a i j hf]
  simp only [F, ite_eq_left h, hc, mul_one]

theorem row_overlap (hp : Poset N) (hb : BasisOK N b q) (hd : Projections N b q d)
    (hr : Ranking N rank) {f : List A → K} (l t : List A) {i j k : A}
    (h : N i j) (h' : N j k) (hf : Done N b q d rank f (l ++ i :: j :: k :: t)) :
    row q d f l i j (k :: t) = row q d f (l ++ [i]) j k t := by
  have hs : standard N [i,j,k] := List.IsChain.cons_cons h (.cons_cons h' (.singleton k))
  have hh := hd.1 [i,j,k] hs
  trans d [i,j,k] (∑ z, formAt q f l (z :: t) * q z)
  · symm
    refine overlap_eval hb hd (d [i,j,k]) f (fun _ => l) (fun z => z :: t) k i j h ?_ ?_
    · rw [mon_last, hh]
    intro z u v huv hc hne
    rw [mon_last] at hc
    have ht : (u,v,z) ≠ (i,j,k) :=
      fun he => hne (congrArg (fun x : A × A × A => (x.2.2,x.1,x.2.1)) he)
    exact hf l u v (z :: t) huv (triple_lower hp hd hr l t h h' hc ht)
  rw [two_cuts]
  refine overlap_eval hb hd (d [i,j,k]) f (fun x => l ++ [x]) (fun _ => t) i j k h' ?_ ?_
  · rw [mon_first, hh]
  intro x u v huv hc hne
  rw [mon_first] at hc
  apply hf (l ++ [x]) u v t huv
  rw [List.append_assoc, List.singleton_append]
  exact triple_lower hp hd hr l t h h' hc hne

end ACG
