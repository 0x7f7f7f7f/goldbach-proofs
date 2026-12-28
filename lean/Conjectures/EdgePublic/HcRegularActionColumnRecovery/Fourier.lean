import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Reg

theorem fourier {A C I : Type} [Fintype A] [Fintype C] [Fintype I] [DecidableEq A] [DecidableEq I]
    (e : A) (dual : A → A) (N : ℕ) (w : C → ℕ) (χ : A → C → ℂ)
    (T : A → A → A → ℕ) (R : A → Matrix I I ℂ)
    (hc : Fintype.card A = Fintype.card C) (hn : 0 < N)
    (he : ∀ c, χ e c = 1)
    (hd : ∀ a c, χ (dual a) c = star (χ a c))
    (ho : ∀ a b, (∑ c, (w c : ℂ) * χ a c * star (χ b c)) =
        if a = b then (N : ℂ) else 0)
    (ht : ∀ a b c, χ a c * χ b c = ∑ u, (T a b u : ℂ) * χ u c)
    (hr : R e = 1) (hstar : ∀ a, R (dual a) = (R a).conjTranspose)
    (hm : ∀ a b, R a * R b = ∑ u, (T a b u : ℂ) • R u) :
    let L := fun f : C → ℂ => ∑ a,
        ((∑ c, (w c : ℂ) * f c * star (χ a c)) / N) • R a
    (∀ a, L (χ a) = R a) ∧ L 1 = 1 ∧
      (∀ f g, L (f+g) = L f + L g ∧ L (f*g) = L f * L g) ∧
      (∀ z : ℂ, ∀ f, L (z • f) = z • L f) ∧
      (∀ f, L (star f) = (L f).conjTranspose) := by
  let coeff (a : A) : (C → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => (∑ c, (w c : ℂ) * f c * star (χ a c)) / N
      map_add' := by
        intro f g
        simp only [Pi.add_apply, mul_add, add_mul, sum_add_distrib, add_div]
      map_smul' := by
        intro z f
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_div_assoc, mul_sum]
        congr 1
        exact sum_congr rfl fun _ _ => by ring }
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hco (a b : A) : coeff b (χ a) = if a = b then 1 else 0 := by
    change (∑ c, (w c : ℂ) * χ a c * star (χ b c)) / N = _
    rw [ho]
    split <;> simp [hN]
  have hli : LinearIndependent ℂ χ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have H := congrArg (coeff i) hg
    simpa only [map_sum, map_smul, hco, smul_eq_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ite_true, map_zero] using H
  let : Nonempty A := ⟨e⟩
  have hs := hli.span_eq_top_of_card_eq_finrank (hc.trans (Module.finrank_pi ℂ).symm)
  have ind (p : (C → ℂ) → Prop) (base : ∀ a, p (χ a)) (zero : p 0)
      (add : ∀ f g, p f → p g → p (f+g))
      (scale : ∀ (z : ℂ) f, p f → p (z • f)) (f : C → ℂ) : p f := by
    have hf : f ∈ Submodule.span ℂ (Set.range χ) := by rw [hs]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun x _ => p x) ?_ zero
      (fun x y _ _ => add x y) (fun z x _ => scale z x) hf
    rintro _ ⟨a, rfl⟩
    exact base a
  let F : (C → ℂ) →ₗ[ℂ] Matrix I I ℂ :=
    { toFun := fun f => ∑ a, coeff a f • R a
      map_add' := by intro f g; simp only [map_add, add_smul, sum_add_distrib]
      map_smul' := by
        intro z f
        simp only [map_smul, RingHom.id_apply, smul_sum, smul_assoc] }
  have hF (a : A) : F (χ a) = R a := by
    change ∑ b, coeff b (χ a) • R b = _
    simp [hco, ite_smul]
  have mulBasis (a b : A) : F (χ a * χ b) = F (χ a) * F (χ b) := by
    have h : χ a * χ b = ∑ u, (T a b u : ℂ) • χ u := by
      funext c
      simpa only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using ht a b c
    rw [h, hF, hF, hm, map_sum]
    exact sum_congr rfl fun u _ => by rw [map_smul, hF]
  have mulLeft (a : A) : ∀ g, F (χ a * g) = F (χ a) * F g := by
    refine ind (fun g => F (χ a * g) = F (χ a) * F g) (mulBasis a) ?_ ?_ ?_
    · simp
    · intro f g hf hg
      rw [mul_add, map_add, hf, hg, map_add, mul_add]
    · intro z f hf
      rw [mul_smul_comm, map_smul, hf, map_smul, mul_smul_comm]
  have mulAll (f g : C → ℂ) : F (f * g) = F f * F g := by
    refine ind (fun x => F (x * g) = F x * F g) (fun a => mulLeft a g) ?_ ?_ ?_ f
    · simp
    · intro x y hx hy
      rw [add_mul, map_add, hx, hy, map_add, add_mul]
    · intro z x hx
      rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]
  have starAll : ∀ f, F (star f) = (F f).conjTranspose := by
    refine ind (fun f => F (star f) = (F f).conjTranspose) ?_ ?_ ?_ ?_
    · intro a
      have h : χ (dual a) = star (χ a) := funext (hd a)
      rw [← h, hF, hF, hstar]
    · simp
    · intro x y hx hy
      rw [star_add, map_add, hx, hy, map_add, Matrix.conjTranspose_add]
    · intro z x hx
      rw [star_smul, map_smul, hx, map_smul, Matrix.conjTranspose_smul]
  intro L
  refine ⟨hF, ?_, fun f g => ⟨map_add F f g, mulAll f g⟩,
    fun z f => map_smul F z f, starAll⟩
  rw [← show χ e = 1 from funext he]
  exact (hF e).trans hr

end Reg
