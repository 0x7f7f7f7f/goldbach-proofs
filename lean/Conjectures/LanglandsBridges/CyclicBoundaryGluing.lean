import Mathlib
namespace CyGlue
open Polynomial
variable {R : Type} [CommRing R] [Nontrivial R]
theorem first (d : ℕ) (s : R) (hd : 0 < d) (a : R) (g : Polynomial R) :
    s ∣ (g.eval 0 - a) ↔ ∃ f : Polynomial R, f.natDegree ≤ d ∧ f.eval 0 = a ∧ X ^ d - C s ∣ (f - g) := by
  let h := X ^ d - C s
  have h0 : h.eval 0 = -s := by simp [h,zero_pow hd.ne']
  have hdeg : h.natDegree = d := natDegree_X_pow_sub_C s
  constructor
  · rintro ⟨k,hk⟩
    let q := g /ₘ h
    let r := g %ₘ h
    have he : r + h*q = g := modByMonic_add_div g h
    let c := k + q.eval 0
    refine ⟨r + h*C c,?_,?_, C c - q, ?_⟩
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · exact (natDegree_modByMonic_le g (monic_X_pow_sub_C s hd.ne')).trans hdeg.le
      · exact (natDegree_mul_le.trans (by simp [hdeg]))
    · have he0 := congrArg (eval 0) he
      rw [eval_add,eval_mul,h0] at he0
      rw [eval_add,eval_mul,h0,eval_C]
      unfold c
      linear_combination he0 + hk
    · change r + h * C c - g = h * (C c - q)
      linear_combination he
  · rintro ⟨f,_,hf,q,hq⟩
    have he : f - g = h * q := hq
    have he0 := congrArg (eval 0) he
    rw [eval_sub,hf,eval_mul,h0] at he0
    exact ⟨q.eval 0, by linear_combination -he0⟩
end CyGlue
namespace CyGlue
open Polynomial
variable {R : Type} [CommRing R]
theorem second (d : ℕ) (s : R) (hd : 0 < d) :
    (∀ u : R, s * u = 0 → u = 0) ↔ ∀ f : Polynomial R,
      (X * (X ^ d - C s) ∣ f ↔ f.eval 0 = 0 ∧ X ^ d - C s ∣ f) := by
  let h := X ^ d - C s
  have eh : h.eval 0 = -s := by simp [h,zero_pow hd.ne']
  constructor
  · intro reg f
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨by simp, dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩
    · rintro ⟨hf,g,rfl⟩
      change (h * g).eval 0 = 0 at hf
      rw [eval_mul,eh,neg_mul,neg_eq_zero] at hf
      have hx : X ∣ g := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero];exact reg _ hf)
      obtain ⟨q,rfl⟩ := hx
      exact ⟨q, by ring⟩
  · intro H u hu
    have hh : X * h ∣ h * C u :=
      (H _).mpr ⟨by rw [eval_mul,eh,eval_C,neg_mul,hu,neg_zero],dvd_mul_right _ _⟩
    obtain ⟨q,hq⟩ := hh
    have hm : h.Monic := monic_X_pow_sub_C s hd.ne'
    have he : C u - X * q = 0 := hm.mul_right_eq_zero_iff.mp (by
      rw [mul_sub,hq,mul_comm X h,mul_assoc,sub_self])
    simpa using congrArg (eval (0 : R)) he
end CyGlue

namespace CyGlue
open Polynomial
variable {R : Type} [CommRing R]

theorem roots {d : ℕ} (b : Fin d → R)
    (h : ∀ i j, i ≠ j → ∀ u : R, (b i - b j) * u = 0 → u = 0)
    (f : Polynomial R) (hf : ∀ i, f.eval (b i) = 0) :
    (∏ i, (X - C (b i))) ∣ f := by
  suffices aux : ∀ (s : Finset (Fin d)) (g : Polynomial R), (∀ i ∈ s, g.eval (b i) = 0) →
      (∏ i ∈ s, (X - C (b i))) ∣ g from aux Finset.univ f (fun i _ => hf i)
  intro s
  induction s using Finset.induction_on with
  | empty => intro g _; simp
  | @insert j s hj ih =>
    intro g hg
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr (show IsRoot g (b j) from hg j (Finset.mem_insert_self _ _))
    rw [Finset.prod_insert hj]
    apply mul_dvd_mul_left
    apply ih
    intro i hi
    have hij : i ≠ j := fun e => hj (e ▸ hi)
    apply h i j hij
    simpa only [eval_mul, eval_sub, eval_X, eval_C] using hg i (Finset.mem_insert_of_mem hi)
end CyGlue

theorem Conjectures.LanglandsBridges.CyclicBoundaryGluing : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] [Nontrivial R] (d : ℕ) (s : R), 0 < d →
      let X : Polynomial R := Polynomial.X
      let h := X ^ d - Polynomial.C s
      let reg := fun a : R => ∀ u : R, a * u = 0 → u = 0
      (∀ (a : R) (g : Polynomial R),
        ((s ∣ (g.eval 0 - a)) ↔
          ∃ f : Polynomial R, f.natDegree ≤ d ∧ f.eval 0 = a ∧ h ∣ (f - g))) ∧
      (reg s ↔ ∀ f : Polynomial R,
        ((X * h ∣ f) ↔ f.eval 0 = 0 ∧ h ∣ f)) ∧
      (reg s → ∀ b : Fin d → R,
        (∀ i, b i ^ d = s) →
        (∀ i j, i ≠ j → reg (b i - b j)) →
        ∀ f : Polynomial R, ((X * h ∣ f) ↔ f.eval 0 = 0 ∧ ∀ i, f.eval (b i) = 0))) := by
  intro R _ _ d s hd X h reg
  have e := CyGlue.second d s hd
  refine ⟨CyGlue.first d s hd, e, ?_⟩
  intro hs b hb hr f
  rw [e.mp hs f]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨g, rfl⟩ i
    simp [hb]
  · intro hf
    have eq : h = ∏ i, (X - Polynomial.C (b i)) := by
      refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (Polynomial.monic_prod_X_sub_C b Finset.univ) (Polynomial.monic_X_pow_sub_C s hd.ne')
        (CyGlue.roots b hr h (fun i => by simp [h,X,hb])) ?_
      unfold h X
      rw [Polynomial.natDegree_X_pow_sub_C,
        Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (b i))]
      simp
    change h ∣ f
    rw [eq]
    exact CyGlue.roots b hr f hf
