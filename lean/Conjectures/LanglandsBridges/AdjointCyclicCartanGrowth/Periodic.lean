import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.Common

noncomputable section
open scoped Classical
namespace ACG

variable {A : Type} {n i : ℕ}

theorem finite_words_where [Fintype A] (n : ℕ) (P : List A → Prop) :
    Finite {w : List A // w.length = n ∧ P w} := by
  let f : {w : List A // w.length = n ∧ P w} → List.Vector A n :=
    fun w => ⟨w.val, w.property.1⟩
  exact Finite.of_injective f (fun _ _ h =>
    Subtype.ext (congrArg (fun w : List.Vector A n => w.val) h))

private theorem short_rotation {w : List A} (hw : w.length = n)
    (h : w.rotate i = w) (hil : i < n) : w.rotate (min i (n-i)) = w := by
  rcases le_total i (n-i) with hi | hi
  · rwa [min_eq_left hi]
  · rw [min_eq_right hi]
    calc
      w.rotate (n-i) = (w.rotate i).rotate (n-i) := by rw [h]
      _ = w := by rw [List.rotate_rotate, Nat.add_sub_of_le hil.le, ← hw, List.rotate_length]

private theorem periodic_prev {w : List A} {m k : ℕ} (h : w.rotate m = w)
    (hm : m ≤ k) (hk : k < w.length) :
    w[k] = w[k-m]'(by omega) := by
  have he := List.getElem_rotate w m (k-m) (by rw [List.length_rotate]; omega)
  simpa only [h, Nat.sub_add_cancel hm, Nat.mod_eq_of_lt hk] using he.symm

theorem periodic_card [Fintype A] (hi : 0 < i) (hil : i < n) :
    Nat.card {w : List A // w.length = n ∧ w.rotate i = w} ≤ (Fintype.card A)^(n/2) := by
  let f : {w : List A // w.length = n ∧ w.rotate i = w} → Fin (n/2) → A :=
    fun w j => w.val[j.val]'(by rw [w.property.1]; omega)
  have hf : Function.Injective f := by
    intro v w he
    have hv := short_rotation v.property.1 v.property.2 hil
    have hw := short_rotation w.property.1 w.property.2 hil
    apply Subtype.ext
    apply List.ext_getElem (v.property.1.trans w.property.1.symm)
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkv hkw
      by_cases hk : k < n/2
      · exact congrFun he ⟨k, hk⟩
      · have hm : min i (n-i) ≤ k := by omega
        rw [periodic_prev hv hm hkv, periodic_prev hw hm hkw]
        exact ih _ (by omega) (by omega) (by omega)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := A)] at h
  exact h

end ACG
