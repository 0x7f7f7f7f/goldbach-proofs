import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring

theorem Conjectures.LanglandsBridges.DanusCubicTraceSpecialization : (by
  classical
  exact
    ∀ (R A S B : Type) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
      [Algebra R A] [Algebra S B] [CharP S 2]
      (T : A →ₗ[R] R) (U : B →ₗ[S] S)
      (φ : R →+* S) (ψ : A →+* B) (c : R),
      3*c = 1 → T 1 = 3 → U 1 = 3 →
      (∀ x, U (ψ x) = φ (T x)) →
      (∀ r, ψ (algebraMap R A r) = algebraMap S B (φ r)) →
      ∃ e : A ≃ₗ[R] (R × ↥(LinearMap.ker T)),
        (∀ x, (e x).1 = c * T x ∧ (e x).2.val = x - algebraMap R A (c * T x)) ∧
        (∀ x, φ (e x).1 = U (ψ x) ∧
          ψ (e x).2.val = ψ x - algebraMap S B (U (ψ x))) ∧
        ∀ x, U ((ψ x)^2) = (U (ψ x))^2 → U ((ψ (e x).2.val)^2) = 0) := by
  intro R A S B _ _ _ _ _ _ _ T U φ ψ c hc ht hu hf hg
  have hs : (2:S) = 0 := by exact_mod_cast CharP.cast_eq_zero S 2
  have h3 : (3:S) = 1 := by rw [show (3:S)=2+1 by ring,hs,zero_add]
  rw [h3] at hu
  have hc' : φ c = 1 := by
    have h := congrArg φ hc
    rw [map_mul,map_ofNat,h3,one_mul,map_one] at h; exact h
  have hT (a : R) : T (algebraMap R A a) = a * 3 := by
    rw [Algebra.algebraMap_eq_smul_one,map_smul,ht,smul_eq_mul]
  let e : A ≃ₗ[R] (R × ↥(LinearMap.ker T)) :=
    { toFun := fun x => (c*T x,⟨x-algebraMap R A (c*T x), by
        rw [LinearMap.mem_ker,map_sub,hT,show c*T x*3=3*c*T x by ring,hc,one_mul,sub_self]⟩)
      invFun := fun y => y.2.val + algebraMap R A y.1
      left_inv := fun x => sub_add_cancel _ _
      right_inv := by
        rintro ⟨a,b⟩
        have h : c * T (b.val + algebraMap R A a) = a := by
          rw [map_add,LinearMap.mem_ker.mp b.prop,zero_add,hT,show c*(a*3)=3*c*a by ring,hc,one_mul]
        exact Prod.ext h (Subtype.ext (by change b.val + algebraMap R A a - algebraMap R A (c*T (b.val + algebraMap R A a)) = b.val;rw [h,add_sub_cancel_right]))
      map_add' := by
        intro x y
        apply Prod.ext
        · simp [mul_add]
        apply Subtype.ext
        simp [mul_add]
        ring
      map_smul' := by
        intro r x
        apply Prod.ext
        · simp [mul_left_comm]
        apply Subtype.ext
        change r • x - algebraMap R A (c * T (r • x)) = r • (x - algebraMap R A (c * T x))
        rw [map_smul]
        simp [Algebra.smul_def]
        ring }
  have hψ (x : A) : ψ (e x).2.val = ψ x - algebraMap S B (U (ψ x)) := by
    change ψ (x-algebraMap R A (c*T x)) = _
    rw [map_sub,hg,hf,map_mul,hc',one_mul]
  refine ⟨e,fun x => ⟨rfl,rfl⟩,fun x => ⟨?_,hψ x⟩,?_⟩
  · change φ (c*T x) = _
    rw [map_mul,hc',one_mul,hf]
  intro x h
  rw [hψ]
  have hl (s : S) (y : B) : U (algebraMap S B s * y) = s * U y := by
    rw [← Algebra.smul_def,map_smul,smul_eq_mul]
  rw [show (ψ x - algebraMap S B (U (ψ x)))^2 =
    (ψ x)^2 - algebraMap S B (U (ψ x))*ψ x - algebraMap S B (U (ψ x))*ψ x +
      algebraMap S B ((U (ψ x))^2) * 1 by rw [map_pow];ring,
    map_add,map_sub,map_sub,hl,hl,hu,h]
  ring
