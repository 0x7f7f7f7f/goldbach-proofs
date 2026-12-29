import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Lift
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Coordinates
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.NormalRows

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

noncomputable section
open scoped Classical
open ACG EIC
namespace ATQ

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}

namespace Rows

variable (hf : Model K f)

/-- All functions satisfying the quadratic relations, with no condition on degrees. -/
def solutions : Submodule K (List Letter → K) :=
  { carrier := {φ | good (ax (rootBasis hf) (X8 K)) φ}, add_mem' := fun ha hb => good.add ha hb
    zero_mem' := by simp [good, formAt]
    smul_mem' := fun _ _ ha => good.smul ha _ }

def shift (a : Letter) : Module.End K (solutions hf) where
  toFun φ := ⟨fun w => φ.val (w ++ [a]), good.snoc φ.property a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def letters : V8 K →ₗ[K] Module.End K (solutions hf) :=
  (rootBasis hf).constr K (shift hf)

theorem letters_apply (v : V8 K) (φ : solutions hf) (w : List Letter) :
    (letters hf v φ).val w = ∑ a, (rootBasis hf).repr v a * φ.val (w ++ [a]) := by
  rw [letters, Module.Basis.constr_apply_fintype, LinearMap.sum_apply, Submodule.coe_sum,
    Finset.sum_apply]
  rfl

theorem letters_sq (v : V8 K) (hv : v ∈ X8 K) : letters hf v * letters hf v = 0 := by
  apply LinearMap.ext
  intro φ
  apply Subtype.ext
  funext w
  change (letters hf v (letters hf v φ)).val w = 0
  have hφ : good (ax (rootBasis hf) (X8 K)) φ.val := φ.property
  have h := congrFun (hφ w []) ⟨v,hv⟩
  simp only [formAt, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    mon, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ax] at h
  simp_rw [letters_apply, Finset.mul_sum, List.append_assoc, List.singleton_append]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def rep : Alg K →ₐ[K] Module.End K (solutions hf) :=
  lift (letters hf) (letters_sq hf)

theorem rep_apply (w : List Letter) (φ : solutions hf) (l : List Letter) :
    (rep hf (valWord hf w) φ).val l = φ.val (l ++ w) := by
  induction w generalizing l with
  | nil => simp [valWord_nil]
  | cons a w ih =>
    have h : rep hf (letter K (rootVec hf a)) = shift hf a := by
      rw [rep, lift_letter, ← rootBasis_apply, letters, Module.Basis.constr_basis]
    rw [valWord_cons, map_mul, h]
    change (rep hf (valWord hf w) φ).val (l ++ [a]) = _
    rw [ih, List.append_assoc, List.singleton_append]

theorem through_quotient {φ : List Letter → K} (hφ : good (ax (rootBasis hf) (X8 K)) φ) :
    ∃ p : Module.Dual K (Alg K), ∀ w, p (valWord hf w) = φ w := by
  let y : solutions hf := ⟨φ,hφ⟩
  let p : Module.Dual K (Alg K) :=
    { toFun z := (rep hf z y).val []
      map_add' z z' := by rw [map_add]; rfl
      map_smul' z z' := by rw [map_smul]; rfl }
  exact ⟨p, fun w => rep_apply hf w y []⟩

theorem good_dual (p : Module.Dual K (Alg K)) :
    good (ax (rootBasis hf) (X8 K)) (fun w => p (valWord hf w)) := by
  intro l r
  funext x
  have h := congrArg (fun y => p (valWord hf l * y * valWord hf r)) (letter_sq_zero x.property)
  rw [letter_expand hf x.val] at h
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum,
    map_smul, smul_eq_mul, mul_zero, zero_mul, map_zero] at h
  rw [Finset.sum_comm] at h
  simp only [formAt, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mon, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one, ax, Pi.zero_apply]
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [valWord_append, valWord_cons, valWord_cons]
  simp only [mul_assoc]
  ring

end Rows

abbrev NormWord (n : ℕ) := {w : List Letter // w.length = n ∧ normal Std w}

theorem normWord_finite (n : ℕ) : Finite (NormWord n) :=
  have hf : {w : List Letter | w.length = n ∧ normal Std w}.Finite :=
    (List.finite_length_eq Letter n).subset (fun _ h => h.1)
  hf.to_subtype

def graded (hf : Model K f) (n : ℕ) : Submodule K (Alg K) :=
  Submodule.span K {z | ∃ w : List Letter, w.length = n ∧ z = valWord hf w}

theorem normal_li (hf : Model K f) (n : ℕ) :
    LinearIndependent K (fun w : NormWord n => valWord hf w.val) := by
  rw [linearIndependent_iff']
  intro s c h i hi
  obtain ⟨φ,hφ,_,hh⟩ := Rows.interpolate std_poset (rootBasis_ok hf) n
    (fun w => if w = i.val then 1 else 0)
  obtain ⟨p,hp⟩ := Rows.through_quotient hf hφ
  have hz := congrArg p h
  simp only [map_sum, map_smul, hp, smul_eq_mul, map_zero] at hz
  rw [Finset.sum_eq_single_of_mem i hi] at hz
  · simpa only [hh _ i.property.1 i.property.2, ite_true, mul_one] using hz
  · intro j _ hj
    rw [hh _ j.property.1 j.property.2, ite_eq_right (fun he => hj (Subtype.ext he)), mul_zero]

theorem normal_span (hf : Model K f) (n : ℕ) :
    Submodule.span K (Set.range fun w : NormWord n => valWord hf w.val) = graded hf n := by
  apply le_antisymm
  · apply Submodule.span_mono
    rintro _ ⟨w,rfl⟩
    exact ⟨w.val,w.property.1,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hw,rfl⟩
  by_contra h
  obtain ⟨p,hp,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  refine hp (Rows.vanish_on_normal std_poset (rootBasis_ok hf) (Rows.good_dual hf p) ?_ w hw)
  intro v hv hn
  have hh := Submodule.mem_map_of_mem (f := p)
    (Submodule.subset_span (s := Set.range fun w : NormWord n => valWord hf w.val)
      ⟨⟨v,hv,hn⟩,rfl⟩)
  rw [hz] at hh
  exact hh

theorem graded_finite (hf : Model K f) (n : ℕ) : FiniteDimensional K (graded hf n) := by
  rw [← normal_span]
  let _ := normWord_finite n
  exact FiniteDimensional.span_of_finite K (Set.finite_range _)

end ATQ
