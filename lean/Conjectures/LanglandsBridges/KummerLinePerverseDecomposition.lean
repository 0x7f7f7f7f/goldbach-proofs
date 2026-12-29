import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

theorem Conjectures.LanglandsBridges.KummerLinePerverseDecomposition : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E] (h m k : ℕ) (J : Type)
      [Fintype J] (o : J) (χ : J → E) (n : J → ℕ),
      1 < h → Fintype.card J = h →
      (∀ i, (χ i = 1 ↔ i = o)) →
      let V := fun a : ℕ => Fin a → E
      let W := V m
      let P := fun i => V (n i)
      ∀ (u : ∀ i, W →ₗ[E] P i) (v : ∀ i, P i →ₗ[E] W),
        (∀ i x, v i (u i x) = (χ i - 1) • x) →
        (∀ i, ((1 : Module.End E (P i)) + (u i).comp (v i)) ^ h = 1) →
        (∀ i (f : P i →ₗ[E] E), (∀ x, f (u i x) = 0) →
          ∀ y, v i y = 0 → f y = 0) →
        (∑ i, Module.finrank E ↥(LinearMap.ker (v i))) = k →
        (∑ i, Module.finrank E (W ⧸ LinearMap.range (v i))) = k →
        k ≤ m ∧
        (∃ (a : (V k × V (m-k)) ≃ₗ[E] W)
          (b : (V k × V (m-k)) ≃ₗ[E] P o),
          (∀ x y, u o (a (x,y)) = b (x,0)) ∧
          (∀ x y, v o (b (x,y)) = a (0,y))) ∧
        (∀ i, i ≠ o →
          ∃ e : W ≃ₗ[E] P i,
            (∀ x, u i x = e x) ∧ (∀ x, v i (e x) = (χ i - 1) • x)) ∧
        (m * h < 2 * h → 0 < k →
          m = 1 ∧ k = 1 ∧
          ∀ i, ∃ e : W ≃ₗ[E] P i,
            (∀ x, u i x = e x) ∧ (∀ x, v i (e x) = (χ i - 1) • x))) := by
  classical
  intro E _ _ h m k J _ o χ n hh card spec V W P u v vu per sep sk sq
  have inrange (i) : LinearMap.ker (v i) ≤ LinearMap.range (u i) := by
    intro y hy
    by_contra hn
    obtain ⟨f,hf,le⟩ := Submodule.exists_le_ker_of_notMem hn
    exact hf (sep i f (fun x => le (LinearMap.mem_range_self (u i) x)) y hy)
  have reg (i) (hi : i ≠ o) : Function.Bijective (u i) ∧ Function.Bijective (v i) := by
    have ne := sub_ne_zero.mpr (mt (spec i).mp hi)
    have ui : Function.Injective (u i) := by
      intro x y e
      apply smul_right_injective _ ne
      change (χ i - 1) • x = (χ i - 1) • y
      rw [← vu,← vu,e]
    have vi : Function.Injective (v i) := by
      rw [← LinearMap.ker_eq_bot]
      apply le_bot_iff.mp
      intro y hy
      obtain ⟨x,rfl⟩ := inrange i hy
      rw [LinearMap.mem_ker,vu] at hy
      rw [(smul_eq_zero.mp hy).resolve_left ne,map_zero]
      exact Submodule.zero_mem _
    have vs : Function.Surjective (v i) := fun y =>
      ⟨u i ((χ i - 1)⁻¹ • y), by rw [vu,smul_inv_smul₀ ne]⟩
    have us : Function.Surjective (u i) := fun y =>
      ⟨(χ i - 1)⁻¹ • v i y,vi (by rw [vu,smul_inv_smul₀ ne])⟩
    exact ⟨⟨ui,us⟩,vi,vs⟩
  have dk : Module.finrank E ↥(LinearMap.ker (v o)) = k := by
    rw [Finset.sum_eq_single o] at sk
    · exact sk
    · intro i _ hi
      rw [LinearMap.ker_eq_bot.mpr (reg i hi).2.1,finrank_bot]
    · simp
  have dq : Module.finrank E (W ⧸ LinearMap.range (v o)) = k := by
    rw [Finset.sum_eq_single o] at sq
    · exact sq
    · intro i _ hi
      have q := (LinearMap.range (v i)).finrank_quotient_add_finrank
      rw [LinearMap.range_eq_top.mpr (reg i hi).2.2] at q ⊢
      rw [finrank_top] at q
      omega
    · simp
  have vu0 (x) : v o (u o x) = 0 := by rw [vu,(spec o).mpr rfl,sub_self,zero_smul]
  have uv0 (y) : u o (v o y) = 0 := by
    let r : Module.End E (P o) := 1 + (u o).comp (v o)
    have pow (t : ℕ) : (r^t) y = y + t • u o (v o y) := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ',Module.End.mul_apply,ih]
        change y + t • u o (v o y) + u o (v o (y + t • u o (v o y))) = _
        rw [map_add,map_nsmul,vu0,smul_zero,add_zero,add_smul,one_smul,add_assoc]
    have rel := pow h
    rw [show r^h = 1 from per o,Module.End.one_apply] at rel
    have z : h • u o (v o y) = 0 := add_left_cancel (rel.symm.trans (add_zero y).symm)
    rw [← Nat.cast_smul_eq_nsmul E] at z
    exact (smul_eq_zero.mp z).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have same : LinearMap.range (u o) = LinearMap.ker (v o) := by
    refine le_antisymm ?_ (inrange o)
    rintro _ ⟨x,rfl⟩
    exact vu0 x
  have wm : Module.finrank E W = m := by simp [W,V]
  have dv := (LinearMap.range (v o)).finrank_quotient_add_finrank
  rw [dq,wm] at dv
  have pm := (v o).finrank_range_add_finrank_ker
  rw [dk] at pm
  have lift {A B : Type} [AddCommGroup A] [Module E A] [AddCommGroup B] [Module E B] [FiniteDimensional E B]
      (f : A →ₗ[E] B) (l : ℕ) (dim : Module.finrank E ↥(LinearMap.range f) = l) :
      ∃ g : V l →ₗ[E] A, Function.Injective (f.comp g) := by
    obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
    let e : V l ≃ₗ[E] ↥(LinearMap.range f) := LinearEquiv.ofFinrankEq _ _ (by simp [V,dim])
    refine ⟨s.comp e.toLinearMap,?_⟩
    intro a b hab
    apply e.injective
    have step (x : V l) : f.rangeRestrict (s (e x)) = e x := DFunLike.congr_fun hs (e x)
    rw [← step a,← step b]
    exact Subtype.ext hab
  obtain ⟨s,si⟩ := lift (u o) k (by rw [same,dk])
  obtain ⟨t,ti⟩ := lift (v o) (m-k) (by omega)
  let A := s.coprod ((v o).comp t)
  let B := ((u o).comp s).coprod t
  have ai : Function.Injective A := by
    rintro ⟨x,y⟩ ⟨z,w⟩ e
    change s x + v o (t y) = s z + v o (t w) at e
    have g := congrArg (u o) e
    rw [map_add,map_add,uv0,uv0,add_zero,add_zero] at g
    have xz : x = z := si g
    subst z
    exact Prod.ext rfl (ti (add_left_cancel e))
  have bi : Function.Injective B := by
    rintro ⟨x,y⟩ ⟨z,w⟩ e
    change u o (s x) + t y = u o (s z) + t w at e
    have g := congrArg (v o) e
    rw [map_add,map_add,vu0,vu0,zero_add,zero_add] at g
    have yw : y = w := ti g
    subst w
    exact Prod.ext (si (add_right_cancel e)) rfl
  have dim : Module.finrank E (V k × V (m-k)) = m := by
    simp only [V, Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    omega
  have ab := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dim.trans wm.symm)).mp ai
  have bb := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank E (V k × V (m-k)) = Module.finrank E (P o) by omega)).mp bi
  refine ⟨by omega,⟨LinearEquiv.ofBijective A ⟨ai,ab⟩,LinearEquiv.ofBijective B ⟨bi,bb⟩,?_,?_⟩,?_,?_⟩
  · intro x y
    change u o (s x + v o (t y)) = u o (s x) + t 0
    rw [map_add,uv0,map_zero]
  · intro x y
    change v o (u o (s x) + t y) = s 0 + v o (t y)
    rw [map_add,vu0,map_zero]
  · intro i hi
    exact ⟨LinearEquiv.ofBijective (u i) (reg i hi).1,fun _ => rfl,vu i⟩
  · intro small pos
    have m2 := lt_of_mul_lt_mul_right small (Nat.zero_le h)
    refine ⟨by omega,by omega,?_⟩
    intro i
    by_cases hi : i = o
    · subst i
      have surj : Function.Surjective (u o) := by
        rw [← LinearMap.range_eq_top,same]
        exact Submodule.eq_top_of_finrank_eq (by omega)
      have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (show Module.finrank E W = Module.finrank E (P o) by omega)).mpr surj
      exact ⟨LinearEquiv.ofBijective (u o) ⟨inj,surj⟩,fun _ => rfl,vu o⟩
    · exact ⟨LinearEquiv.ofBijective (u i) (reg i hi).1,fun _ => rfl,vu i⟩
