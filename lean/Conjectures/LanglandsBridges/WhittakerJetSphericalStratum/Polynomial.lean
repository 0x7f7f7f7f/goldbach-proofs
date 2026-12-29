import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Pi

noncomputable section
open scoped Classical
open MvPolynomial
namespace WJS

variable {k U V W : Type} [Field k]

def Poly (f : (U → k) → k) : Prop := ∃ p : MvPolynomial U k, ∀ x, eval x p = f x
def Regular (f : (U → k) → V → k) : Prop := ∀ v, Poly (fun x => f x v)

lemma poly_var (i : U) : Poly (fun x : U → k => x i) := ⟨X i,fun _ => eval_X _⟩
lemma poly_const (a : k) : Poly (fun _ : U → k => a) := ⟨C a,fun _ => eval_C _⟩
lemma poly_eval (p : MvPolynomial U k) : Poly fun x => eval x p := ⟨p,fun _ => rfl⟩
lemma Poly.congr {f g : (U → k) → k} (hf : Poly f) (h : ∀ x, f x = g x) :
    Poly g := (funext h : f = g) ▸ hf

lemma Poly.add {f g : (U → k) → k} (hf : Poly f) (hg : Poly g) : Poly fun x => f x + g x := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p+q,fun x => by rw [map_add,hp,hq]⟩
lemma Poly.mul {f g : (U → k) → k} (hf : Poly f) (hg : Poly g) : Poly fun x => f x * g x := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q,fun x => by rw [map_mul,hp,hq]⟩
lemma Poly.sub {f g : (U → k) → k} (hf : Poly f) (hg : Poly g) : Poly fun x => f x - g x := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p-q,fun x => by rw [map_sub,hp,hq]⟩
lemma Poly.neg {f : (U → k) → k} (hf : Poly f) : Poly fun x => -f x := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨-p,fun x => by rw [map_neg,hp]⟩
lemma poly_sum (s : Finset V) (f : V → (U → k) → k) (hf : ∀ i, Poly (f i)) :
    Poly (fun x => ∑ i ∈ s, f i x) := by
  choose p hp using hf
  exact ⟨∑ i ∈ s, p i, fun x => by simp only [map_sum,hp]⟩

lemma eval_subst (p : MvPolynomial V k) (P : V → MvPolynomial U k) (x : U → k) :
    eval x (aeval P p) = eval (fun i => eval x (P i)) p :=
  comp_aeval_apply P (aeval x) p

lemma Poly.comp {f : (U → k) → V → k} {g : (V → k) → k}
    (hg : Poly g) (hf : Regular f) : Poly fun x => g (f x) := by
  obtain ⟨p,hp⟩ := hg
  unfold Regular Poly at hf
  choose P hP using hf
  exact ⟨aeval P p,fun x => by rw [eval_subst];simp only [hP,hp]⟩

lemma Regular.comp {f : (U → k) → V → k} {g : (V → k) → W → k}
    (hg : Regular g) (hf : Regular f) : Regular fun x => g (f x) := fun i => (hg i).comp hf

lemma linear_poly [Fintype U] (L : (U → k) →ₗ[k] (V → k)) : Regular L := by
  intro i
  refine (poly_sum Finset.univ (fun u : U => fun x : U → k => x u * L (Pi.single u 1) i)
    (fun u => (poly_var u).mul (poly_const _))).congr ?_
  intro x
  have hx : (∑ u, x u • Pi.single u (1 : k)) = x := by
    ext v
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  conv_rhs => rw [← hx,map_sum]
  simp only [Finset.sum_apply,map_smul,Pi.smul_apply,smul_eq_mul]

end WJS
