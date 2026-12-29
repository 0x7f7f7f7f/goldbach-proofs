import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Coords

noncomputable section
open scoped Classical
namespace ACG

variable {A K V : Type} [Fintype A] [Field K] [AddCommGroup V] [Module K V]
    {B : Module.Basis A K V} {n : ℕ} {f : W K V (n+2)} {g : List A → K}

private theorem expand_cons (B : Module.Basis A K V) (F : W K V (n+1))
    (x : V) (v : Fin n → V) :
    F (Fin.cons x v) = ∑ i : A, B.repr x i * F (Fin.cons (B i) v) := by
  change F.curryLeft x v = _
  conv_lhs => rw [← B.sum_repr x]
  simp only [map_sum, map_smul, sum_apply, smul_apply,
    smul_eq_mul, MultilinearMap.curryLeft_apply]

-- The quadratic form evaluates the first two slots on the same vector.
private theorem eval_head (X : Set V) (h : Rep B f g) (x : ↥X) (u : Fin n → A) :
    formAt (ax B X) g [] (List.ofFn u) x =
      f (Fin.cons x.val (Fin.cons x.val (B ∘ u))) := by
  rw [expand_cons B f]
  simp only [formAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.nil_append, ax]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = B.repr x.val i * f.curryLeft (B i) (Fin.cons x.val (B ∘ u))
  rw [expand_cons B (f.curryLeft (B i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg := h.2 (Fin.cons i (Fin.cons j u))
  simp only [List.ofFn_cons, Fin.comp_cons] at hg
  rw [hg, MultilinearMap.curryLeft_apply]
  ac_rfl

theorem rep_head (X : Set V) (h : Rep B f g) : adj0 X f ↔ head0 (ax B X) g := by
  constructor
  · intro hf r
    by_cases hr : r.length = n
    · subst n
      funext x
      simpa only [List.ofFn_get, Pi.zero_apply, hf x] using eval_head X h x r.get
    · unfold formAt
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hz : g ([] ++ i :: j :: r) = 0 := by
        by_contra hne
        exact hr (by simpa using h.1 _ hne)
      rw [hz, zero_smul]
  · intro hg x v
    have hz : (f.curryLeft x.val).curryLeft x.val = 0 := by
      apply Module.Basis.ext_multilinear (fun _ => B)
      intro u
      change f (Fin.cons x.val (Fin.cons x.val (B ∘ u))) = 0
      rw [← eval_head X h x u, hg]
      rfl
    change (f.curryLeft x.val).curryLeft x.val v = 0
    rw [hz]
    rfl

end ACG
