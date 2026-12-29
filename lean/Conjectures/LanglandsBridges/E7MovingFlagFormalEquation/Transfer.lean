import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Adapted
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.Permute
import Conjectures.LanglandsBridges.E7MovingFlagFormalEquation.OutTable

noncomputable section
open scoped Classical
open MvPowerSeries
namespace EMF

variable {K : Type} [Field K]

theorem order_perm (S : Finset L) (b : J → L)
    (hS : ∀ r, r ∈ S ↔ out r)
    (hb : ∀ r, r ∈ Set.range b ↔ r ∈ S ∧ r 5 = 1) :
    ∃ p : Equiv.Perm J, ∀ i, b i = tangent (p i) := by
  have he (i : J) : ∃ k, b k = tangent i := by
    have hl := tangent_lin i
    exact (hb _).mpr ⟨(hS _).mpr hl.1, hl.2⟩
  choose g hg using he
  have hinj : Function.Injective g := by
    intro i j hij
    exact tangent_injective ((hg i).symm.trans ((congrArg b hij).trans (hg j)))
  let q := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)
  refine ⟨q.symm, fun i => ?_⟩
  have h : b (q (q.symm i)) = tangent (q.symm i) := hg (q.symm i)
  rwa [q.apply_symm_apply] at h

private def push (φ : O K ≃ₐ[K] O K) (v : V (O K)) : V (O K) :=
  (φ ∘ v.1, φ ∘ v.2)

private theorem push_start (φ : O K ≃ₐ[K] O K) :
    push φ (E (O K) (e 6)) = E (O K) (e 6) := by
  refine Prod.ext (funext fun i => ?_) (funext fun r => ?_)
  · simp [push, E]
  · simp [push, E, apply_ite φ]

private theorem push_step (φ : O K ≃ₐ[K] O K) (v : V (O K)) (p : L × O K) :
    push φ (step v p) = step (push φ v) (p.1, φ p.2) := by
  refine Prod.ext (funext fun i => ?_) (funext fun r => ?_) <;>
    simp [push, step, E, ad, apply_ite φ, map_sum]

private theorem push_word (φ : O K ≃ₐ[K] O K) (v : V (O K)) (w : List (L × O K)) :
    push φ (w.foldl step v) =
      (w.map (fun p => (p.1, φ p.2))).foldl step (push φ v) := by
  induction w generalizing v with
  | nil => rfl
  | cons p w ih => rw [List.foldl_cons, ih, List.map_cons, List.foldl_cons, push_step]

private theorem push_eval (φ : O K ≃ₐ[K] O K) (l : L → PowerSeries K)
    (v : V (O K)) (S : Finset L) :
    φ (evalH S (via l leg) leg v) =
      evalH S (via l (φ leg)) (φ leg) (push φ v) := by
  simp only [evalH, via, map_add, map_sum, map_mul, push, Function.comp_apply,
    equiv_powerSeries_subst φ (constantCoeff_X 33)]

def original (K : Type) [Field K] (b : J → L) : List (L × O K) :=
    ((List.finRange 16).map (fun i => (b i - e 6, X (j i)))) ++
      (List.finRange 16).map (fun i => (-b i, X (j i + 16))) ++ [(-(e 6), chi)]

theorem raw_to_chart (S : Finset L) (b : J → L) (l : L → PowerSeries K)
    (hS : ∀ r, r ∈ S ↔ out r)
    (hb : ∀ r, r ∈ Set.range b ↔ r ∈ S ∧ r 5 = 1)
    (a c : T → O K) :
    ∃ φ : O K ≃ₐ[K] O K,
      φ (evalH S (via l leg) leg ((original K b).foldl step (E (O K) (e 6)))) =
        evalH S (via l (xpart a 16)) (xpart a 16)
          ((chartWord (xpart a) (ypart c)).foldl step (E (O K) (e 6))) := by
  obtain ⟨p, hp⟩ := order_perm S b hS hb
  obtain ⟨φ, hx, hy, hz, ht⟩ := adapted p a c
  refine ⟨φ, ?_⟩
  rw [push_eval, ht, push_word, push_start]
  simp only [original, List.map_append, List.map_map, Function.comp_def, List.map_cons,
    List.map_nil, hp, hx, hy, hz]
  rw [word_perm p (xpart a) (ypart c)]

end EMF
