import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Regular
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Trunc

noncomputable section
open scoped Classical
namespace ETS

variable {k I L H : Type} [Field k] {S : Set (I → k)} {T : Set (L → k)}
variable {f g y u : (I → k) → Pol k}

theorem Preg.const (S : Set (I → k)) (p : Pol k) : Preg S (fun _ => p) :=
  fun i => reg.const S (p.coeff i)

theorem Preg.of_reg {v : (I → k) → k} (hf : reg S v) :
    Preg S (fun x => Polynomial.C (v x)) := by
  intro i
  by_cases h : i = 0
  · simpa only [Polynomial.coeff_C, ite_eq_left h] using hf
  · simpa only [Polynomial.coeff_C, ite_eq_right h] using reg.const S 0

theorem Preg.coeff (hf : Preg S f) (n : ℕ) : reg S (fun x => (f x).coeff n) :=
  hf n

theorem Preg.add (hf : Preg S f) (hg : Preg S g) : Preg S (fun x => f x + g x) := by
  intro i
  simpa only [Polynomial.coeff_add] using (hf i).add (hg i)

theorem Preg.sub (hf : Preg S f) (hg : Preg S g) : Preg S (fun x => f x - g x) := by
  intro i
  simpa only [Polynomial.coeff_sub] using (hf i).sub (hg i)

theorem Preg.mul (hf : Preg S f) (hg : Preg S g) : Preg S (fun x => f x * g x) := by
  intro n
  simpa only [Polynomial.coeff_mul] using reg.sum (Finset.HasAntidiagonal.antidiagonal n)
    (fun i x => (f x).coeff i.1 * (g x).coeff i.2)
    (fun i _ => (hf i.1).mul (hg i.2))

theorem Preg.neg (hf : Preg S f) : Preg S (fun x => -f x) := by
  intro i
  simpa only [Polynomial.coeff_neg] using (hf i).neg

theorem Preg.pow (hf : Preg S f) (n : ℕ) : Preg S (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Preg.const S 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem Preg.sum (s : Finset H) (v : H → (I → k) → Pol k) (hv : ∀ i ∈ s, Preg S (v i)) :
    Preg S (fun x => ∑ i ∈ s, v i x) := by
  intro n
  change reg S (fun x => Polynomial.lcoeff k n (∑ i ∈ s, v i x))
  simpa only [map_sum, Polynomial.lcoeff_apply] using
    reg.sum s (fun i x => (v i x).coeff n) (fun i hi => hv i hi n)

theorem Preg.pack (n : ℕ) (v : (I → k) → ℕ → k)
    (hv : ∀ j < n, reg S (fun x => v x j)) : Preg S (fun x => ETS.pack n (v x)) := by
  intro j
  by_cases h : j < n
  · simpa only [coeff_pack, ite_eq_left h] using hv j h
  · simpa only [coeff_pack, ite_eq_right h] using reg.const S 0

theorem Preg.trunc (hf : Preg S f) (n : ℕ) : Preg S (fun x => ETS.trunc n (f x)) :=
  Preg.pack n (fun x => (f x).coeff) (fun j _ => hf j)

theorem Preg.shift (hf : Preg S f) (n : ℕ) : Preg S (fun x => ETS.shift n (f x)) := by
  intro j
  simpa only [coeff_shift] using hf (n + j)

theorem Preg.expand (hf : Preg S f) {n : ℕ} (hn : 0 < n) :
    Preg S (fun x => Polynomial.expand k n (f x)) := by
  intro j
  by_cases h : n ∣ j
  · simpa only [Polynomial.coeff_expand hn, ite_eq_left h] using hf (j / n)
  · simpa only [Polynomial.coeff_expand hn, ite_eq_right h] using reg.const S 0

theorem Preg.mix (hy : Preg S y) (hu : Preg S u) :
    Preg S (fun x => ETS.mix (y x) (u x)) :=
  (hy.expand (n := 2) (by decide)).add
    ((Preg.const S Polynomial.X).mul (hu.expand (n := 2) (by decide)))

theorem Preg.jet (S : Set (Coord k)) (len : D → ℕ) (r : D) :
    Preg S (fun x => ETS.jet len x r) :=
  Preg.pack (len r) (fun x j => x (r, j)) (fun j _ => reg.coord S (r, j))

theorem Preg.comp {g : (L → k) → I → k} (hf : Preg S f)
    (hg : regular T g) (hm : Set.MapsTo g T S) : Preg T (f ∘ g) :=
  fun i => (hf i).comp hg hm

theorem Preg.congr (hf : Preg S f) (he : ∀ x ∈ S, f x = g x) : Preg S g :=
  fun i => (hf i).congr (fun x hx => congrArg (fun p : Pol k => p.coeff i) (he x hx))

theorem Preg.mono (hf : Preg S f) {S' : Set (I → k)} (h : S' ⊆ S) : Preg S' f :=
  fun i => (hf i).mono h

end ETS
