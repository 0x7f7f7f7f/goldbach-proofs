import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Defs

/- Adapted from the parallel private proof of AdjointQuadraticInvariantAsymptotics,
   by the sibling agent for Theorem 37.4. Rechecked independently for Theorem 36.14. -/

/-!
Original Goldbach source by @blhqqqqq, commit 30cb9dbf11cc8538702d3a4ceb47b34fe27e4885.
The extraction of the coordinate basis is adapted from the verified Goldbach Proofs
module AdjointCyclicCartanGrowth.ConeBasis, Apache 2.0. We keep the explicit model
so that subsequent character computations record the weights of each basis vector.
-/

noncomputable section
open scoped Classical
open ACG EIC
namespace ATQ

variable {K : Type} [Field K]

private def toAxes (K : Type) [Field K] : Space K ≃ₗ[K] (Letter → K) where
  toFun v i := axis K i v
  invFun t := (fun i => t (.inr i), fun a => t (.inl a))
  left_inv _ := rfl
  right_inv t := by funext i; cases i <;> rfl
  map_add' _ _ := by funext i; apply map_add
  map_smul' _ _ := by funext i; apply map_smul

theorem model_cone {f : V8 K →ₗ[K] Space K} (hf : Model K f)
    (hb : Function.Bijective f) (x : V8 K) : x ∈ X8 K ↔ f x ∈ Cone K := by
  constructor
  · rintro ⟨hx,h⟩
    refine ⟨fun he => hx (hb.1 (he.trans (map_zero f).symm)), ?_⟩
    intro z
    obtain ⟨y,rfl⟩ := hb.2 z
    obtain ⟨a,ha⟩ := h y
    exact ⟨a, by rw [← hf.2.2.2, ← hf.2.2.2, ha, map_smul]⟩
  · rintro ⟨hx,h⟩
    refine ⟨fun he => hx (by rw [he,map_zero]), fun y => ?_⟩
    obtain ⟨a,ha⟩ := h (f y)
    exact ⟨a, hb.1 (by rw [hf.2.2.2, hf.2.2.2, map_smul, ha])⟩

private theorem pull_basis {A X Y : Type} {N : A → A → Prop} {b : A → ℕ}
    {q : A → X → K} (h : BasisOK N b q) (p : Y → X) (hs : Function.Surjective p) :
    BasisOK N b (fun i => q i ∘ p) := by
  let L := LinearMap.funLeft K K p
  have hm (w : List A) : L (mon q w) = mon (fun i => q i ∘ p) w := rfl
  constructor
  · intro n
    have H := (h.1 n).map' L
      (LinearMap.ker_eq_bot.mpr (LinearMap.funLeft_injective_of_surjective K K p hs))
    exact H
  · intro w
    rw [← hm]
    have hw : L (mon q w) ∈ Submodule.map L
        (Submodule.span K {f | ∃ u : List A, u.length = w.length ∧ standard N u ∧
          (costW b w < costW b u ∨ w.Perm u) ∧ f = mon q u}) :=
      Submodule.mem_map_of_mem (h.2 w)
    rw [Submodule.map_span] at hw
    refine (Submodule.span_le.mpr ?_) hw
    rintro f ⟨_,⟨u,hu,hsu,hc,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨u,hu,hsu,hc,hm u⟩

variable [CharZero K] {f : V8 K →ₗ[K] Space K}

def rootBasis (hf : Model K f) : Module.Basis Letter K (V8 K) :=
  Module.Basis.ofEquivFun ((LinearEquiv.ofBijective f (model_bijective hf)).trans (toAxes K))

theorem rootBasis_ok (hf : Model K f) : BasisOK Std cost (ax (rootBasis hf) (X8 K)) := by
  have hb := model_bijective hf
  let p : ↥(X8 K) → ↥(Cone K) := fun x => ⟨f x.val,(model_cone hf hb _).mp x.property⟩
  have hs : Function.Surjective p := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hb.2 y
    exact ⟨⟨x,(model_cone hf hb x).mpr hy⟩, rfl⟩
  let E := (LinearEquiv.ofBijective f hb).trans (toAxes K)
  let B := Module.Basis.ofEquivFun E
  let q : Letter → ↥(Cone K) → K := fun i v => axis K i v.val
  have hax : ax B (X8 K) = fun i => q i ∘ p := by
    funext i x
    exact Module.Basis.ofEquivFun_repr_apply E x.val i
  change BasisOK Std cost (ax B (X8 K))
  rw [hax]
  apply pull_basis _ p hs
  apply basis_ok std_poset (standard_indep K)
  intro i j hi hj
  have hm (a b : Letter) : mon q [a,b] = pairV K a b := by
    funext v
    simp [mon,q,pairV]
  change mon q [i,j] ∈ Submodule.span K {f | ∃ u v, cost i + cost j < cost u + cost v ∧ f = mon q [u,v]}
  simp only [hm]
  exact get_straight K i j hi hj

theorem rootBasis_repr (hf : Model K f) (v : V8 K) (a : Letter) :
    (rootBasis hf).repr v a = axis K a (f v) :=
  Module.Basis.ofEquivFun_repr_apply _ v a

theorem model_rootVec (hf : Model K f) (a : Letter) : f (rootVec hf a) = basisV K a :=
  (LinearEquiv.ofBijective f (model_bijective hf)).apply_symm_apply _

theorem rootBasis_apply (hf : Model K f) (a : Letter) : rootBasis hf a = rootVec hf a := by
  apply (rootBasis hf).repr.injective
  rw [Module.Basis.repr_self]
  ext b
  rw [rootBasis_repr, model_rootVec, Finsupp.single_apply]
  rcases a with a | i <;> rcases b with b | j
  · change _ = if b.val = a.val then 1 else 0
    simp only [Sum.inl.injEq, Subtype.val_inj, eq_comm]
  · simp [axis,basisV,rv]
  · simp [axis,basisV,cor,cart]
  · change _ = ((EIC.e i j : ℤ) : K)
    simp [EIC.e,apply_ite]

theorem letter_expand (hf : Model K f) (v : V8 K) :
    letter K v = ∑ a, (rootBasis hf).repr v a • letter K (rootVec hf a) := by
  have h := congrArg (letter K) ((rootBasis hf).sum_repr v)
  simpa only [map_sum, map_smul, rootBasis_apply] using h.symm

theorem valWord_nil (hf : Model K f) : valWord hf [] = 1 := rfl

theorem valWord_cons (hf : Model K f) (a : Letter) (w : List Letter) :
    valWord hf (a :: w) = letter K (rootVec hf a) * valWord hf w := rfl

theorem valWord_append (hf : Model K f) (w u : List Letter) :
    valWord hf (w ++ u) = valWord hf w * valWord hf u := by
  simp only [valWord, List.map_append, List.prod_append]

theorem weight_nil : weight [] = 0 := rfl

theorem weight_cons (a : Letter) (w : List Letter) :
    weight (a :: w) = wtL a + weight w := rfl

theorem weight_append (w u : List Letter) :
    weight (w ++ u) = weight w + weight u := by
  simp only [weight, List.map_append, List.sum_append]

theorem R_eq (K : Type) [Field K] [CharZero K] : rate (h K (X8 K)) = R := by
  obtain ⟨g,hg⟩ := exists_model K
  rw [h_eq_numH (rootBasis_ok hg)]
  rfl

theorem R_ge : 40 ≤ R := (rate_positive_eigen growth_data).1

theorem R_pos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 40) R_ge

theorem scale_part (hf : Model K f) (F : Alg K →ₐ[K] Alg K) (χ : EIC.L → K)
    (h₀ : χ 0 = 1) (hχ : ∀ a b, χ (a + b) = χ a * χ b)
    (hF : ∀ i, F (letter K (rootVec hf i)) = χ (wtL i) • letter K (rootVec hf i))
    {n : ℕ} {a : EIC.L} {z : Alg K} (hz : z ∈ part hf n a) : F z = χ a • z := by
  have hw (w : List Letter) : F (valWord hf w) = χ (weight w) • valWord hf w := by
    induction w with
    | nil => rw [weight_nil, valWord_nil, map_one, h₀, one_smul]
    | cons i w ih =>
      rw [valWord_cons, weight_cons, map_mul, hF, ih, hχ, smul_mul_assoc, mul_smul_comm,
        smul_smul]
  induction hz using Submodule.span_induction with
  | mem z h => obtain ⟨w,_,rfl,rfl⟩ := h; exact hw w
  | zero => rw [map_zero, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

end ATQ
