import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Common

noncomputable section
open scoped Classical
namespace ETS

variable {k I L H : Type} [Field k] {S : Set (I → k)} {T : Set (L → k)}
variable {f g : (I → k) → k} {F : (I → k) → L → k}

theorem reg.congr (hf : reg S f) (h : ∀ x ∈ S, f x = g x) : reg S g := by
  obtain ⟨p, q, hpq⟩ := hf
  refine ⟨p, q, fun x hx => ?_⟩
  rw [← h x hx]
  exact hpq x hx

theorem reg.mono (hf : reg S f) {S' : Set (I → k)} (h : S' ⊆ S) : reg S' f := by
  obtain ⟨p, q, hpq⟩ := hf
  exact ⟨p, q, fun x hx => hpq x (h hx)⟩

theorem reg.eval (S : Set (I → k)) (p : MvPolynomial I k) :
    reg S (fun x => MvPolynomial.eval x p) := by
  refine ⟨p, 1, fun x _ => ?_⟩
  rw [map_one, div_one]
  exact ⟨one_ne_zero, rfl⟩

theorem reg.const (S : Set (I → k)) (c : k) : reg S (fun _ => c) := by
  simpa only [MvPolynomial.eval_C] using reg.eval S (MvPolynomial.C c)

theorem reg.coord (S : Set (I → k)) (i : I) : reg S (fun x => x i) := by
  simpa only [MvPolynomial.eval_X] using reg.eval S (MvPolynomial.X i)

theorem reg.add (hf : reg S f) (hg : reg S g) : reg S (fun x => f x + g x) := by
  obtain ⟨p, q, hpq⟩ := hf
  obtain ⟨r, t, hrt⟩ := hg
  refine ⟨p * t + q * r, q * t, fun x hx => ?_⟩
  obtain ⟨hq, hfx⟩ := hpq x hx
  obtain ⟨ht, hgx⟩ := hrt x hx
  simp only [map_mul, map_add, hfx, hgx]
  exact ⟨mul_ne_zero hq ht, div_add_div _ _ hq ht⟩

theorem reg.neg (hf : reg S f) : reg S (fun x => -f x) := by
  obtain ⟨p, q, hpq⟩ := hf
  refine ⟨-p, q, fun x hx => ?_⟩
  obtain ⟨hq, hfx⟩ := hpq x hx
  exact ⟨hq, by simp only [map_neg, hfx, neg_div]⟩

theorem reg.sub (hf : reg S f) (hg : reg S g) : reg S (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem reg.mul (hf : reg S f) (hg : reg S g) : reg S (fun x => f x * g x) := by
  obtain ⟨p, q, hpq⟩ := hf
  obtain ⟨r, t, hrt⟩ := hg
  refine ⟨p * r, q * t, fun x hx => ?_⟩
  obtain ⟨hq, hfx⟩ := hpq x hx
  obtain ⟨ht, hgx⟩ := hrt x hx
  simp only [map_mul, hfx, hgx]
  exact ⟨mul_ne_zero hq ht, div_mul_div_comm _ _ _ _⟩

theorem reg.inv (hf : reg S f) (h : ∀ x ∈ S, f x ≠ 0) : reg S (fun x => (f x)⁻¹) := by
  obtain ⟨p, q, hpq⟩ := hf
  refine ⟨q, p, fun x hx => ?_⟩
  have hfx := (hpq x hx).2
  refine ⟨?_, by simp only [hfx, inv_div]⟩
  intro hp
  exact h x hx (by rw [hfx, hp, zero_div])

theorem reg.div (hf : reg S f) (hg : reg S g) (h : ∀ x ∈ S, g x ≠ 0) :
    reg S (fun x => f x / g x) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h)

theorem reg.pow (hf : reg S f) (n : ℕ) : reg S (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using reg.const S 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem reg.sum (s : Finset H) (u : H → (I → k) → k) (h : ∀ i ∈ s, reg S (u i)) :
    reg S (fun x => ∑ i ∈ s, u i x) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using reg.const S 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))

theorem polynomial.regular (hF : polynomial S F) : regular S F := by
  intro j
  obtain ⟨p, hp⟩ := hF j
  exact (reg.eval S p).congr fun x hx => (hp x hx).symm

theorem reg.eval_comp (hF : regular S F) (p : MvPolynomial L k) :
    reg S (fun x => MvPolynomial.eval (F x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using reg.const S c
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (hF i)

theorem reg.comp {v : (L → k) → k} (hv : reg T v) (hF : regular S F) (hm : Set.MapsTo F S T) :
    reg S (v ∘ F) := by
  obtain ⟨p, q, hpq⟩ := hv
  refine ((reg.eval_comp hF p).div (reg.eval_comp hF q) ?_).congr ?_
  · exact fun x hx => (hpq (F x) (hm hx)).1
  · exact fun x hx => (hpq (F x) (hm hx)).2.symm

theorem regular.comp {v : (L → k) → H → k} (hv : regular T v)
    (hF : regular S F) (hm : Set.MapsTo F S T) : regular S (v ∘ F) :=
  fun j => (hv j).comp hF hm

end ETS
