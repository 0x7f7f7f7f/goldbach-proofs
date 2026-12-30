import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.RingTheory.Ideal.MonicSpan
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/- Jihao Liu, 2612.0205v2, Lemma 11.2(1), general linear case. -/

lemma Cyc.reverse {k V : Type} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (T : Module.End k V)
    (h : Set.Finite {W : Submodule k V | ∀ v ∈ W, T v ∈ W}) :
    ∃ v : V, Submodule.span k (Set.range fun n : ℕ => (T ^ n) v) = ⊤ := by
  let S : Set (Submodule k V) := {W | (∀ v ∈ W, T v ∈ W) ∧ W ≠ ⊤}
  have hS : S.Finite := h.subset (fun _ hw => hw.1)
  let := hS.fintype
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun W : S => W.val) (fun W => W.property.2)
  let U := Submodule.span k (Set.range fun n : ℕ => (T ^ n) v)
  have hu : ∀ w ∈ U, T w ∈ U := by
    intro w hw
    change w ∈ Submodule.span k (Set.range fun n : ℕ => (T ^ n) v) at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨n, rfl⟩ := hw
      exact Submodule.subset_span ⟨n+1, by simp only [pow_succ', mul_apply_eq_comp]⟩
    | zero => rw [map_zero]; exact U.zero_mem
    | add _ _ _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
    | smul a _ _ hx => rw [map_smul]; exact U.smul_mem a hx
  refine ⟨v, ?_⟩
  by_contra hne
  exact hv ⟨U, hu, hne⟩ (Submodule.subset_span ⟨0, by simp⟩)

namespace Cyc

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

lemma surj (T : Module.End k V) (v : V)
    (hv : Submodule.span k (Set.range fun n : ℕ => (T ^ n) v) = ⊤)
    (x : V) : ∃ p : Polynomial k, Polynomial.aeval T p v = x := by
  have hx : x ∈ Submodule.span k (Set.range fun n : ℕ => (T ^ n) v) := by
    rw [hv]; exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n,rfl⟩ := hy
    exact ⟨Polynomial.X ^ n, by rw [Polynomial.aeval_X_pow]⟩
  | zero => exact ⟨0, by rw [map_zero, LinearMap.zero_apply]⟩
  | add y z _ _ hy hz =>
    obtain ⟨p,rfl⟩ := hy
    obtain ⟨q,rfl⟩ := hz
    exact ⟨p+q, by rw [map_add, LinearMap.add_apply]⟩
  | smul a y _ hy =>
    obtain ⟨p,rfl⟩ := hy
    exact ⟨a • p, by rw [map_smul, LinearMap.smul_apply]⟩

lemma closed (T : Module.End k V) (W : Submodule k V) (hW : ∀ v ∈ W, T v ∈ W)
    (p : Polynomial k) (x : V) (hx : x ∈ W) : Polynomial.aeval T p x ∈ W := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C]
    exact W.smul_mem a hx
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact W.add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, mul_comm _ Polynomial.X, map_mul, Polynomial.aeval_X,
      mul_apply_eq_comp]
    exact hW _ ih

end Cyc

namespace Cyc

lemma finiteIdeals {k : Type} [Field k] (p : Polynomial k) (hp : p ≠ 0) :
    Set.Finite {I : Ideal (Polynomial k) | p ∈ I} := by
  let := Polynomial.fintypeSubtypeMonicDvd p hp
  refine (Set.finite_range (fun f : {g : Polynomial k // g.Monic ∧ g ∣ p} =>
    Ideal.span {f.val})).subset ?_
  intro I hI
  change p ∈ I at hI
  have hne : I ≠ ⊥ := by
    rintro rfl
    exact hp (Ideal.mem_bot.mp hI)
  obtain ⟨f, hf, rfl⟩ := Polynomial.exists_monic_span I hne
  exact ⟨⟨f, hf, Ideal.mem_span_singleton.mp hI⟩, rfl⟩

end Cyc

theorem Conjectures.LanglandsBridges.V211Part2CyclicStableFlags : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [IsAlgClosed k]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (T : Module.End k V),
      let stable := fun W : Submodule k V => ∀ v ∈ W, T v ∈ W
      ((∃ v : V, Submodule.span k (Set.range fun n : ℕ => (T ^ n) v) = ⊤) ↔
        Set.Finite {W : Submodule k V | stable W}) ∧
      ((∃ v : V, Submodule.span k (Set.range fun n : ℕ => (T ^ n) v) = ⊤) →
        Set.Finite {F : Fin (Module.finrank k V + 1) → Submodule k V |
          StrictMono F ∧ ∀ i, stable (F i)})) := by
  classical
  intro k V _ _ _ _ _ T stable
  have forward : (∃ v : V, Submodule.span k (Set.range fun n : ℕ => (T ^ n) v) = ⊤) →
      Set.Finite {W : Submodule k V | stable W} := by
    rintro ⟨v, hv⟩
    let S := {W : Submodule k V | stable W}
    let f : S → Ideal (Polynomial k) := fun W =>
      ⟨⟨⟨{p | Polynomial.aeval T p v ∈ W.val}, by
        intro a b ha hb
        change Polynomial.aeval T (a + b) v ∈ W.val
        rw [map_add, LinearMap.add_apply]
        exact W.val.add_mem ha hb⟩, by
        change Polynomial.aeval T 0 v ∈ W.val
        rw [map_zero, LinearMap.zero_apply]
        exact W.val.zero_mem⟩, by
        intro a b hb
        change Polynomial.aeval T (a * b) v ∈ W.val
        rw [map_mul, mul_apply_eq_comp]
        exact Cyc.closed T W.val W.property a _ hb⟩
    have hf : Function.Injective f := by
      intro W U he
      apply Subtype.ext
      ext x
      obtain ⟨p, rfl⟩ := Cyc.surj T v hv x
      change p ∈ f W ↔ p ∈ f U
      rw [he]
    have hm : Set.MapsTo f Set.univ {I : Ideal (Polynomial k) | T.charpoly ∈ I} := by
      intro W _
      change Polynomial.aeval T T.charpoly v ∈ W.val
      rw [LinearMap.aeval_self_charpoly, LinearMap.zero_apply]
      exact W.val.zero_mem
    have hs := Set.Finite.of_injOn hm hf.injOn (Cyc.finiteIdeals _ T.charpoly_monic.ne_zero)
    have : Finite S := Set.finite_univ_iff.mp hs
    exact Set.toFinite S
  refine ⟨⟨forward, Cyc.reverse T⟩, ?_⟩
  intro hv
  have h := forward hv
  exact (Set.Finite.pi' (ι := Fin (Module.finrank k V + 1))
    (t := fun _ => {W : Submodule k V | stable W}) fun _ => h).subset
      fun _ hF => hF.2
