import Mathlib

section
namespace ReturnTrace

variable {k U V W : Type} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

theorem stable (A : Module.End k U) (B : Module.End k V) (f : U →ₗ[k] V)
    (hf : f.comp A = B.comp f) : ∀ x ∈ LinearMap.range f, B x ∈ LinearMap.range f := by
  rintro _ ⟨u,rfl⟩
  exact ⟨A u, DFunLike.congr_fun hf u⟩

noncomputable def rt (A : Module.End k U) (B : Module.End k V) (f : U →ₗ[k] V)
    (hf : f.comp A = B.comp f) : k :=
  LinearMap.trace k (LinearMap.range f) (B.restrict (stable A B f hf))

theorem mid [FiniteDimensional k V] [FiniteDimensional k W]
    (A : Module.End k U) (B : Module.End k V) (C : Module.End k W)
    (f : U →ₗ[k] V) (g : V →ₗ[k] W) (he : LinearMap.range f = LinearMap.ker g)
    (hf : f.comp A = B.comp f) (hg : g.comp B = C.comp g) :
    LinearMap.trace k V B = rt A B f hf + rt B C g hg := by
  obtain ⟨s,hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  have sec (y : LinearMap.range g) : g (s y) = y.val :=
    congrArg Subtype.val (DFunLike.congr_fun hs y)
  let q := g.rangeRestrict.comp B
  have hp (v : V) : (B - s.comp q) v ∈ LinearMap.range f := by
    rw [he, LinearMap.mem_ker]
    change g (B v - s (q v)) = 0
    rw [map_sub, sec]
    exact sub_self _
  let p := LinearMap.codRestrict (LinearMap.range f) (B - s.comp q) hp
  have decomp : B = (LinearMap.range f).subtype.comp p + s.comp q := by
    ext v
    exact (sub_add_cancel (B v) (s (q v))).symm
  have left : p.comp (LinearMap.range f).subtype = B.restrict (stable A B f hf) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have hq : q x.val = 0 := by
      apply Subtype.ext
      exact LinearMap.mem_ker.mp (he ▸ stable A B f hf x.val x.property)
    change B x.val - s (q x.val) = B x.val
    rw [hq, map_zero, sub_zero]
  have right : q.comp s = C.restrict (stable B C g hg) := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change g (B (s y)) = C y.val
    exact (DFunLike.congr_fun hg (s y)).trans (congrArg C (sec y))
  calc
    LinearMap.trace k V B =
        LinearMap.trace k V ((LinearMap.range f).subtype.comp p + s.comp q) :=
      congrArg (LinearMap.trace k V) decomp
    _ = _ := by
      rw [map_add, LinearMap.trace_comp_comm' p, LinearMap.trace_comp_comm' q, left, right]
      rfl

end ReturnTrace
end

section
namespace ReturnTrace

theorem diagonal {k U ι : Type} [Field k] [AddCommGroup U] [Module k U]
    [FiniteDimensional k U] [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (A : Module.End k U) (B : ∀ i, Module.End k (V i)) (w : ι → k)
    (e : U ≃ₗ[k] ((i : ι) → V i)) (he : ∀ x i, e (A x) i = w i • B i (e x i)) :
    LinearMap.trace k U A = ∑ i, w i * LinearMap.trace k (V i) (B i) := by
  classical
  have hA : e.conj A =
      ∑ i, (LinearMap.single k V i).comp ((w i • B i).comp (LinearMap.proj i)) := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply,
      LinearMap.smul_apply, LinearMap.proj_apply]
    have hx (i : ι) : (e.conj A x) i = w i • B i (x i) := by
      change e (A (e.symm x)) i = _
      rw [he, e.apply_symm_apply]
    simp_rw [← hx]
    exact (LinearMap.sum_single_apply V (e.conj A x)).symm
  rw [← LinearMap.trace_conj' A e, hA, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.proj_comp_single_same,
    LinearMap.comp_id, map_smul, smul_eq_mul]

end ReturnTrace
end

section
namespace ReturnTrace

theorem weight {k : Type} [Field k] (q : k) (u : ℕ) (two : Bool) (t : Bool → k) :
    let S := if two then (Finset.univ : Finset (Fin 4)) else ∅
    let idx := fun (i : Bool) (s : Finset ↥S) => if Even s.card then i else !i
    (∑ s : Finset ↥S, q ^ ((if two then u else 0) + s.card) * t (idx false s)) -
    (∑ s : Finset ↥S, q ^ ((if two then u else 0) + s.card) * t (idx true s)) =
      (if two then q ^ u * (q - 1) ^ 4 else 1) * (t false - t true) := by
  intro S idx
  have hsum : (∑ s : Finset ↥S, (-q) ^ s.card) = (1 + -q) ^ S.card := by
    simpa only [Finset.powerset_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe] using
      (Finset.prod_one_add (f := fun _ : ↥S => -q) Finset.univ).symm
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ s : Finset ↥S, q ^ (if two then u else 0) * (-q) ^ s.card *
          (t false - t true) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : Even s.card
      · simp only [idx,hs,ite_true,pow_add,hs.neg_pow,mul_sub]
      · simp only [idx,hs,ite_false,Bool.not_false,Bool.not_true,pow_add,
          (Nat.not_even_iff_odd.mp hs).neg_pow]
        ring
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, hsum]
      cases two
      · simp [S]
      · simp only [S, ite_true, Finset.card_univ, Fintype.card_fin]
        ring

end ReturnTrace
end

theorem Conjectures.LanglandsBridges.OppositionAverageReturnAndRationalStalk : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (q u : ℕ) (two : Bool), 1 < q →
      let V := fun n : ℕ => Fin n → k
      let Op := Σ n : ℕ, Module.End k (V n)
      let Gr := Bool → Op
      let W := fun (A : Gr) i => V (A i).1
      let tr := fun A : Gr =>
        LinearMap.trace k (W A false) (A false).2 -
          LinearMap.trace k (W A true) (A true).2
      let J := Fin 4 → Bool
      let S := if two then (Finset.univ : Finset (Fin 4)) else ∅
      let slots := Finset ↥S
      let idx := fun (i : Bool) (s : slots) => if Even s.card then i else !i
      let cube := fun A B C : Gr =>
        ∃ (f : ∀ i, W A i →ₗ[k] W B i)
          (g : ∀ i, W B i →ₗ[k] W C i)
          (h : ∀ i, W C i →ₗ[k] W A (!i)),
          ∀ i, LinearMap.range (f i) = LinearMap.ker (g i) ∧
            LinearMap.range (g i) = LinearMap.ker (h i) ∧
            LinearMap.range (h i) = LinearMap.ker (f (!i)) ∧
            (f i).comp (A i).2 = (B i).2.comp (f i) ∧
            (g i).comp (B i).2 = (C i).2.comp (g i) ∧
            (h i).comp (C i).2 = (A (!i)).2.comp (h i)
      ∀ (A : Gr) (D : ℕ → J → Gr)
        (R : Type) (P : J → Type) [∀ x, Fintype (P x)]
        (bundle : ∀ x, P x → R) (stalk : R → Gr),
        (∀ i : Fin 4, ∀ x : J,
          cube (D i.val (Function.update x i false))
            (D i.val (Function.update x i true)) (D (i.val+1) x)) →
        (∀ x : J, tr (D 0 x) = ∑ p : P x, tr (stalk (bundle x p))) →
        (∀ i, ∃ e : W (D 4 (fun _ => false)) i ≃ₗ[k]
          ((s : slots) → W A (idx i s)),
          ∀ x s, e ((D 4 (fun _ => false) i).2 x) s =
            (q : k) ^ ((if two then u else 0) + s.card) •
              (A (idx i s)).2 (e x s)) →
        let factor := if two then (q : k) ^ u * ((q : k) - 1) ^ 4 else 1
        tr (D 4 (fun _ => false)) = factor * tr A ∧
        (tr A ≠ 0 → tr (D 4 (fun _ => false)) ≠ 0 ∧
          ∃ (x : J) (p : P x), tr (stalk (bundle x p)) ≠ 0)) := by
  classical
  intro k _ _ q u two hq V Op Gr W tr J S slots idx cube A D R P _ bundle stalk
    hc h0 hdiag factor
  have hadd (X Y Z : Gr) (h : cube X Y Z) : tr Z = tr Y - tr X := by
    obtain ⟨f, g, m, he⟩ := h
    have hXY i := (he i).2.2.2.1
    have hYZ i := (he i).2.2.2.2.1
    have hZX i := (he i).2.2.2.2.2
    have hX i := ReturnTrace.mid (Z i).2 (X (!i)).2 (Y (!i)).2 (m i) (f (!i))
      (he i).2.2.1 (hZX i) (hXY (!i))
    have hY i := ReturnTrace.mid (X i).2 (Y i).2 (Z i).2 (f i) (g i)
      (he i).1 (hXY i) (hYZ i)
    have hZ i := ReturnTrace.mid (Y i).2 (Z i).2 (X (!i)).2 (g i) (m i)
      (he i).2.1 (hYZ i) (hZX i)
    dsimp [tr]
    rw [hZ false, hZ true, hY false, hY true, show LinearMap.trace k _ (X false).2 =
      _ from hX true, show LinearMap.trace k _ (X true).2 = _ from hX false]
    let a (i : Bool) := ReturnTrace.rt (X i).2 (Y i).2 (f i) (hXY i)
    let b (i : Bool) := ReturnTrace.rt (Y i).2 (Z i).2 (g i) (hYZ i)
    let c (i : Bool) := ReturnTrace.rt (Z i).2 (X (!i)).2 (m i) (hZX i)
    change b false + c false - (b true + c true) =
      a false + b false - (a true + b true) - (c true + a false - (c false + a true))
    ring
  let t (i : Bool) := LinearMap.trace k (W A i) (A i).2
  let T := D 4 (fun _ => false)
  have hsum (i : Bool) :
      LinearMap.trace k (W T i) (T i).2 =
        ∑ s : slots, (q : k)^((if two then u else 0) + s.card) * t (idx i s) := by
    obtain ⟨e, he⟩ := hdiag i
    exact ReturnTrace.diagonal (V := fun s => W A (idx i s)) (T i).2
      (fun s => (A (idx i s)).2) (fun s => (q : k) ^ ((if two then u else 0) + s.card))
      e he
  have hm : tr T = factor * tr A := by
    unfold tr
    rw [hsum false, hsum true]
    exact ReturnTrace.weight (q : k) u two t
  refine ⟨hm, ?_⟩
  intro hn
  have hq' : (q : k) ≠ 1 := by exact_mod_cast hq.ne'
  have hqp : (q : k) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hfac : factor ≠ 0 := by
    unfold factor
    split
    · exact mul_ne_zero (pow_ne_zero _ hqp)
        (pow_ne_zero _ (sub_ne_zero.mpr hq'))
    · exact one_ne_zero
  have ht : tr T ≠ 0 := hm.symm ▸ mul_ne_zero hfac hn
  refine ⟨ht, ?_⟩
  by_contra h
  push Not at h
  have hz (n : ℕ) (hn' : n ≤ 4) (x : J) : tr (D n x) = 0 := by
    induction n generalizing x with
    | zero => rw [h0]; exact Finset.sum_eq_zero fun p _ => h x p
    | succ n ih =>
      have e := hadd _ _ _ (hc ⟨n, by omega⟩ x)
      exact e.trans (by rw [ih (by omega), ih (by omega), sub_zero])
  exact ht (hz 4 le_rfl _)
