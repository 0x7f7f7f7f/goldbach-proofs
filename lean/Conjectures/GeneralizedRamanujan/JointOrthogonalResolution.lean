import Mathlib
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection.Resolution
open Module
open scoped InnerProductSpace Classical
noncomputable section
variable {I J : Type} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]
def Orthogonal (s : Finset I) (x : I → E) :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ⟪x a,x b⟫_ℂ = 0


def part (B : End ℂ E) (b : Bool) : End ℂ E :=
  if b then imaginaryPart B else realPart B

theorem symmetric (B : End ℂ E) (b : Bool) : (part B b).IsSymmetric := by
  rw [LinearMap.isSymmetric_iff_isSelfAdjoint]
  cases b
  · exact (realPart B).property
  · exact (imaginaryPart B).property

theorem commute_part {B C : End ℂ E} (h : Commute B C) (hs : Commute (star B) C)
    (b : Bool) : Commute (part B b) C := by
  cases b
  · change Commute (realPart B : End ℂ E) C
    rw [realPart_apply_coe]
    exact (h.add_left hs).smul_left _
  · change Commute (imaginaryPart B : End ℂ E) C
    rw [imaginaryPart_apply_coe]
    exact ((h.sub_left hs).smul_left _).smul_left _

def splitOp (T : I → End ℂ E) (a : I × Bool) := part (T a.1) a.2

theorem commute_both {T : I → End ℂ E} (h : ∀ i j, Commute (T i) (T j))
    (hs : ∀ i j, Commute (star (T i)) (T j)) (a b : I × Bool) :
    Commute (splitOp T a) (splitOp T b) := by
  apply commute_part
  · exact (commute_part (h _ _) (hs _ _) _).symm
  · exact (commute_part (hs _ _).symm (h _ _).star_star _).symm





def block (T : I → End ℂ E) (χ : I → ℂ) : Submodule ℂ E :=
  ⨅ i, Module.End.eigenspace (T i) (χ i)

theorem resolve_selfadjoint (T : I → End ℂ E) (ht : ∀ i, (T i).IsSymmetric)
    (hc : ∀ i j, Commute (T i) (T j)) (v : E) :
    ∃ (n : ℕ) (x : Fin n → E) (χ : Fin n → I → ℂ),
      (∑ a, x a) = v ∧ (∀ a, x a ≠ 0) ∧ Orthogonal Finset.univ x ∧
      ∀ a i, T i (x a) = χ a i • x a := by
  have he : (⨆ χ, block T χ) = ⊤ :=
    LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ht (fun i j _ => hc i j)
  have hv : v ∈ ⨆ χ, block T χ := by rw [he]; exact Submodule.mem_top
  obtain ⟨f,hf,hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp (block T) v).mp hv
  let e := (Fintype.equivFin ↥f.support).symm
  refine ⟨_,fun a => f (e a),fun a => (e a).val,?_,?_,?_,?_⟩
  · rw [Equiv.sum_comp e (fun a => f a.val)]
    exact (Finset.sum_attach f.support f).trans hs
  · exact fun a => Finsupp.mem_support_iff.mp (e a).property
  · intro a _ b _ hab
    have hne : (e a).val ≠ (e b).val := fun h => hab (e.injective (Subtype.ext h))
    exact LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ht hne
      ⟨_,hf (e a)⟩ ⟨_,hf (e b)⟩
  · intro a i
    exact Module.End.mem_eigenspace_iff.mp
      ((Submodule.mem_iInf _).mp (hf (e a)) i)



theorem resolve (T : I → End ℂ E) (h : ∀ i j, Commute (T i) (T j))
    (hs : ∀ i j, Commute (star (T i)) (T j)) (v : E) :
    ∃ (n : ℕ) (x : Fin n → E) (χ : Fin n → I → ℂ),
      (∑ a, x a) = v ∧ (∀ a, x a ≠ 0) ∧ Orthogonal Finset.univ x ∧
      ∀ a i, T i (x a) = χ a i • x a := by
  obtain ⟨n,x,χ,hv,hn,ho,he⟩ := resolve_selfadjoint (splitOp T)
    (fun i => symmetric _ _) (commute_both h hs) v
  refine ⟨n,x,fun a i => χ a (i,false) + Complex.I * χ a (i,true),hv,hn,ho,?_⟩
  intro a i
  have hr : (realPart (T i) : End ℂ E) (x a) = χ a (i,false) • x a := he a (i,false)
  have hi : (imaginaryPart (T i) : End ℂ E) (x a) = χ a (i,true) • x a := he a (i,true)
  rw [← realPart_add_I_smul_imaginaryPart (T i),LinearMap.add_apply,LinearMap.smul_apply,
    hr,hi,add_smul,mul_smul]




theorem two_families (T : I → End ℂ E) (R : J → End ℂ E)
    (ht : ∀ i j, Commute (T i) (T j)) (hs : ∀ i j, Commute (star (T i)) (T j))
    (hr : ∀ i j, Commute (R i) (R j)) (hc : ∀ i j, Commute (T i) (R j))
    (ha : ∀ j, ∃ k, star (R j) = R k) (v : E) :
    ∃ (n : ℕ) (x : Fin n → E) (u : Fin n → I → ℂ) (w : Fin n → J → ℂ),
      (∑ a, x a) = v ∧ (∀ a, x a ≠ 0) ∧ Orthogonal Finset.univ x ∧
      (∀ a i, T i (x a) = u a i • x a) ∧ ∀ a j, R j (x a) = w a j • x a := by
  let D : I ⊕ J → End ℂ E := Sum.elim T R
  have h : ∀ i j, Commute (D i) (D j) := by
    rintro (i|i) (j|j)
    · exact ht i j
    · exact hc i j
    · exact (hc j i).symm
    · exact hr i j
  have hstar : ∀ i j, Commute (star (D i)) (D j) := by
    rintro (i|i) j
    · rcases j with j|j
      · exact hs i j
      · obtain ⟨k,hk⟩ := ha j
        have e := (hc i k).star_star
        rw [← hk,star_star] at e
        exact e
    · obtain ⟨k,hk⟩ := ha i
      change Commute (star (R i)) (D j)
      rw [hk]
      exact h (.inr k) j
  obtain ⟨n,x,χ,hv,hn,ho,he⟩ := resolve D h hstar v
  exact ⟨n,x,fun a i => χ a (.inl i),fun a j => χ a (.inr j),hv,hn,ho,
    fun a i => he a (.inl i),fun a j => he a (.inr j)⟩


end
end ResearchSupport.Defs.Ramanujan.C3.JointSelection.Resolution
open ResearchSupport.Defs.Ramanujan.C3.JointSelection.Resolution
theorem Conjectures.GeneralizedRamanujan.JointOrthogonalResolution : (by
  classical
  exact ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
 (I J : Type) (T : I → Module.End ℂ E) (R : J → Module.End ℂ E),
 (∀ i j, Commute (T i) (T j)) → (∀ i j, Commute (star (T i)) (T j)) →
 (∀ i j, Commute (R i) (R j)) → (∀ i j, Commute (T i) (R j)) →
 (∀ j, ∃ k, star (R j) = R k) → ∀ v : E,
 ∃ (n : ℕ) (x : Fin n → E) (u : Fin n → I → ℂ) (w : Fin n → J → ℂ),
   (∑ a, x a) = v ∧ (∀ a, x a ≠ 0) ∧
   (∀ a b, a ≠ b → inner ℂ (x a) (x b) = 0) ∧
   (∀ a i, T i (x a) = u a i • x a) ∧ ∀ a j, R j (x a) = w a j • x a) := by
  intro E _ _ _ I J T R ht hs hr hc ha v
  obtain ⟨n,x,u,w,hv,hn,ho,hT,hR⟩ := two_families T R ht hs hr hc ha v
  exact ⟨n,x,u,w,hv,hn,fun a b => ho a (Finset.mem_univ _) b (Finset.mem_univ _),hT,hR⟩
