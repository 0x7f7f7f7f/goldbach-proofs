import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Membership
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Quadrics

noncomputable section
open scoped Classical
namespace ACG

variable {A K X : Type} [Field K] [Fintype A] {q : A → X → K} {n : ℕ}
  {f g : List A → K}

theorem good.add (hf : good q f) (hg : good q g) : good q (f + g) := by
  intro l r
  have he : formAt q (f + g) l r = formAt q f l r + formAt q g l r := by
    simp only [formAt, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [he, hf, hg, add_zero]

theorem good.sub (hf : good q f) (hg : good q g) : good q (f - g) := by
  intro l r
  have he : formAt q (f - g) l r = formAt q f l r - formAt q g l r := by
    simp only [formAt, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  rw [he, hf, hg, sub_self]

theorem good.smul (hf : good q f) (t : K) : good q (t • f) := by
  intro l r
  have he : formAt q (t • f) l r = t • formAt q f l r := by
    simp only [formAt, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  rw [he, hf, smul_zero]

theorem good.cons (hf : good q f) (x : A) : good q (fun w => f (x :: w)) :=
  fun l r => hf (x :: l) r

theorem good.snoc (hf : good q f) (x : A) : good q (fun w => f (w ++ [x])) := by
  intro l r
  simpa only [formAt, List.append_assoc, List.cons_append] using hf l (r ++ [x])

theorem good.del_cons (hf : good q f) (n : ℕ) (x : A) :
    good q (fun w => del K n f (x :: w)) := by
  have h := (hf.cons x).sub ((hf.snoc x).smul (sgn K n))
  simpa [del, Pi.sub_def, Pi.smul_def] using h

private theorem good_cond (q : A → X → K) : linearCond (good q) :=
  ⟨by simp [good, formAt], fun _ _ hf hg => hf.add hg, fun t _ hf => hf.smul t⟩

private theorem tail_good_cond (q : A → X → K) :
    linearCond (fun u => ∀ x, good q (fun w => u (x :: w))) := by
  have h := good_cond q
  exact ⟨fun _ => h.1, fun _ _ hu hv x => (hu x).add (hv x),
    fun t _ hu x => (hu x).smul t⟩

theorem mem_defFns : f ∈ DefFns q n ↔ deg n f ∧ good q f :=
  ((deg_cond n).both (good_cond q)).mem_span

theorem mem_defTrace : f ∈ DefTrace q n ↔ deg n f ∧ good q f ∧ sing n f :=
  ((deg_cond n).both ((good_cond q).both (sing_cond n))).mem_span

theorem mem_defCocycle :
    f ∈ DefCocycle q n ↔ deg n f ∧ (∀ x, good q (fun w => f (x :: w))) ∧ cycsum K n f :=
  ((deg_cond n).both ((tail_good_cond q).both (cyc_cond n))).mem_span

instance finite_defFns : FiniteDimensional K (DefFns q n) :=
  finite_deg (n := n) fun _ h => (mem_defFns.mp h).1

instance finite_defTrace : FiniteDimensional K (DefTrace q n) :=
  finite_deg (n := n) fun _ h => (mem_defTrace.mp h).1

instance finite_defCocycle : FiniteDimensional K (DefCocycle q n) :=
  finite_deg (n := n) fun _ h => (mem_defCocycle.mp h).1

end ACG
