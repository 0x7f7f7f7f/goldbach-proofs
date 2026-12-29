import Conjectures.LanglandsBridges.AdjointQuadraticInvariantAsymptotics.WeylRootRep

noncomputable section
open scoped Classical
open ACG EIC
namespace AQ.Weyl

/-!
The invariant quadratic operator in a weight basis. Its commutator is computed
directly, pairing the terms for roots a and -(a+b).
-/

open Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
    {a b : L} {μ : ι → L} {X : L → Matrix ι ι K}

def diagSq (K : Type) [Field K] (μ : ι → L) : Matrix ι ι K :=
  diagonal fun i => (ip (μ i) (μ i) : K)

def cas (μ : ι → L) (X : L → Matrix ι ι K) : Matrix ι ι K :=
  diagSq K μ - ∑ r : Root, X r.val * X (-r.val)

theorem ip_sq_add (a b : L) :
    ip (a+b) (a+b) = ip a a + 2 * ip a b + ip b b := by
  rw [ip_add_left, ip_add_right, ip_add_right, ip_comm b a]
  ring

theorem RootRep.diag_comm (hr : RootRep μ X) (hb : Rt b) :
    diagSq K μ * X b - X b * diagSq K μ =
      cartMat K μ b * X b + X b * cartMat K μ b := by
  ext i j
  rw [Matrix.sub_apply, Matrix.add_apply, diagSq, cartMat, diagonal_mul, mul_diagonal,
    diagonal_mul, mul_diagonal]
  by_cases h : X b i j = 0
  · simp [h]
  rw [hr.shift b hb i j h, ip_sq_add, ip_add_right, ip_comm b (μ j)]
  push_cast
  ring

def negRoot : Equiv.Perm Root :=
  Function.Involutive.toPerm (fun a => ⟨-a.val,rt_neg a.property⟩)
    (fun a => Subtype.ext (neg_neg a.val))

def mate (b : L) (r : Root) : Root :=
  if h : Rt (r.val + b) then ⟨-(r.val + b), rt_neg h⟩ else r

theorem mate_inv (b : L) : Function.Involutive (mate b) := by
  intro r
  by_cases hr : Rt (r.val + b)
  · have he : -(r.val+b) + b = -r.val := by abel
    apply Subtype.ext
    simp only [mate, dite_eq_left hr, dite_eq_left (rt_neg r.property), he, neg_neg]
  · simp only [mate, dite_eq_right hr]

theorem RootRep.pair_cancel (hr : RootRep μ X) (hb : Rt b) (r : Root) (hn : r.val ≠ -b) :
    (X r.val * X b - X b * X r.val) * X (-r.val) +
      X (-(mate b r).val) * (X (mate b r).val * X b - X b * X (mate b r).val) = 0 := by
  have hn' : b ≠ -r.val := fun he => hn (by rw [he, neg_neg])
  by_cases h : Rt (r.val + b)
  · have hv : (mate b r).val = -(r.val + b) := by rw [mate, dite_eq_left h]
    have he : -(r.val + b) + b = -r.val := by abel
    have hn'' : b ≠ - -(r.val + b) := by
      rw [neg_neg]
      intro e
      exact rt_ne_zero r.property (add_right_cancel (e.symm.trans (zero_add b).symm))
    rw [hv, hr.comm _ _ r.property hb hn', hr.comm _ _ (rt_neg h) hb hn'', he, neg_neg,
      sign_neg_left, sign_add_left, sign_self K hb, mul_neg, mul_one, neg_smul,
      smul_mul_assoc, mul_neg, mul_smul_comm, add_neg_cancel]
  · rw [mate, dite_eq_right h, hr.comm _ _ r.property hb hn', hr.null _ h]
    simp

theorem RootRep.sum_comm (hr : RootRep μ X) (hb : Rt b) :
    (∑ r : Root, X r.val * X (-r.val)) * X b -
      X b * (∑ r : Root, X r.val * X (-r.val)) =
      cartMat K μ b * X b + X b * cartMat K μ b := by
  let F : Root → Matrix ι ι K := fun r =>
    (X r.val * X b - X b * X r.val) * X (-r.val)
  let G : Root → Matrix ι ι K := fun r =>
    X (-r.val) * (X r.val * X b - X b * X r.val)
  have he : (∑ r : Root, X r.val * X (-r.val)) * X b -
      X b * (∑ r : Root, X r.val * X (-r.val)) = ∑ r : Root, (F r + G (negRoot r)) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    change X r.val * X (-r.val) * X b - X b * (X r.val * X (-r.val)) =
      (X r.val * X b - X b * X r.val) * X (-r.val) +
        X (- -r.val) * (X (-r.val) * X b - X b * X (-r.val))
    rw [neg_neg]
    noncomm_ring
  have hG : ∑ r : Root, G (mate b r) = ∑ r : Root, G r :=
    Equiv.sum_comp (Function.Involutive.toPerm _ (mate_inv b)) G
  rw [he, Finset.sum_add_distrib, Equiv.sum_comp negRoot G, ← hG, ← Finset.sum_add_distrib,
    Finset.sum_eq_single (⟨-b,rt_neg hb⟩ : Root)]
  · have em : mate b ⟨-b,rt_neg hb⟩ = ⟨-b,rt_neg hb⟩ := by
      simp [mate, rt_not_zero]
    rw [em]
    change (X (-b) * X b - X b * X (-b)) * X (- -b) +
      X (- -b) * (X (-b) * X b - X b * X (-b)) = _
    rw [hr.cor b hb, neg_neg]
  · intro r _ hn
    exact hr.pair_cancel hb r (fun h => hn (Subtype.ext h))
  · simp

theorem RootRep.cas_comm (hr : RootRep μ X) (hb : Rt b) :
    cas μ X * X b = X b * cas μ X := by
  rw [cas, sub_mul, mul_sub]
  have h := (hr.diag_comm hb).trans (hr.sum_comm hb).symm
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  abel

theorem sum_roots {M : Type} [AddCommMonoid M] (F : L → M) :
    ∑ r : Root, F r.val = ∑ a ∈ ACG.posList.toFinset, (F a + F (-a)) := by
  have hs (G : L → M) :
      (∑ r : Root with Positive r.val, G r.val) = ∑ a ∈ ACG.posList.toFinset, G a := by
    apply Finset.sum_bij (fun r _ => r.val)
    · intro r hr
      exact List.mem_toFinset.mpr (mem_posList.mpr ⟨r.property,(Finset.mem_filter.mp hr).2⟩)
    · intro r _ s _ he
      exact Subtype.ext he
    · intro a ha
      obtain ⟨hr,hp⟩ := mem_posList.mp (List.mem_toFinset.mp ha)
      exact ⟨⟨a,hr⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩
    · exact fun _ _ => rfl
  rw [← hs, Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not
    Finset.univ (fun r : Root => Positive r.val) (fun r => F r.val)]
  congr 1
  apply Finset.sum_bij' (fun r _ => negRoot r) (fun r _ => negRoot r)
  · intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (root_sign r.property).resolve_left (Finset.mem_filter.mp hr).2⟩
  · intro r hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hr).2.not_neg⟩
  · exact fun r _ => Subtype.ext (neg_neg r.val)
  · exact fun r _ => Subtype.ext (neg_neg r.val)
  · intro r _
    exact congrArg F (neg_neg r.val).symm

end AQ.Weyl
