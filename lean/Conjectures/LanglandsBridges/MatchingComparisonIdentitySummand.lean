import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

theorem Conjectures.LanglandsBridges.MatchingComparisonIdentitySummand : (by
  classical
  exact
    (∀ (R : Type*) [Ring R] (a b s : ℕ),
      s ≤ min a b →
      ∀ (e f g u v p q : R),
        e*e=e → f*f=f → g*g=g →
        f*u*e=u → e*v*f=v → g*p*f=p → f*q*g=q →
        (s ≤ b → u*v=f) → (s ≤ a → q*p=f) →
        let mapCO := p*u
        let back := v*q
        let left := e-v*u
        let right := g-p*q
        left*left = left ∧ right*right = right ∧
        left*v = 0 ∧ u*left = 0 ∧ right*p = 0 ∧ q*right = 0 ∧
        back*mapCO = e-left ∧ mapCO*back = g-right ∧
        mapCO*v = p ∧ q*mapCO = u ∧ q*mapCO*v = f ∧
        mapCO*left = 0 ∧ right*mapCO = 0 ∧
        ∀ (E : Type) [Field E] (V : Type) [AddCommGroup V] [Module E V]
          (H : R →+* Module.End E V) (t d : ℕ)
          (i : (Fin t → Fin d → E) →ₗ[E] V),
          Function.Injective i → LinearMap.range i = LinearMap.range (H f) →
          Function.Injective ((H p).comp i) ∧
          LinearMap.range (H mapCO) = LinearMap.range ((H p).comp i) ∧
          Module.finrank E ↥(LinearMap.range (H mapCO)) = t*d) ∧
    ∀ (k : Type) [Field k] [CharP k 3] (a : ℕ),
      let P := Fin (2*a+1)
      let Q := Fin (3*a)
      let A := fun (i : Fin a) => (⟨2*i.val, by omega⟩ : P)
      let B := fun (i : Fin a) => (⟨2*i.val+1, by omega⟩ : P)
      let C := fun (i : Fin a) => (⟨2*i.val+2, by omega⟩ : P)
      let path := fun x : P → k => ∀ i, x (A i) = x (B i)
      let fixed := fun x : Q → k => ∀ j : Q, (j.val < 2*a → x j = 0)
      (∀ y : Fin a → k, ∃ x : P → k, path x ∧
        ∀ i, x (C i) - x (B i) = y i) ∧
      (∀ x, (path x → ((∀ i, x (C i) = x (B i)) ↔ ∀ i j, x i = x j))) ∧
      (∀ h : Fin a ↪ Fin (2*a), ∀ y : Fin a → k, ∃ x : Q → k, fixed x ∧
        ∀ i, x ⟨2*a+i.val, by omega⟩ - x ⟨(h i).val, by omega⟩ = y i) ∧
      10*(2*a+1)-a = 19*a+10 ∧ 10*(3*a)-a = 29*a) := by
  classical
  constructor
  · intro R _ a b s hs e f g u v p q ee ff gg hu hv hp hq huv hqp mapCO back left right
    specialize huv (le_min_iff.mp hs).2
    specialize hqp (le_min_iff.mp hs).1
    have fix (A B z : R) (ha : A*A=A) (hb : B*B=B) (hz : A*z*B=z) :
        A*z=z ∧ z*B=z := by
      constructor
      · calc
          _ = A*(A*z*B) := congrArg (A*·) hz.symm
          _ = z := by rw [← mul_assoc, ← mul_assoc, ha, hz]
      · calc
          _ = A*z*B*B := congrArg (·*B) hz.symm
          _ = z := by rw [mul_assoc, hb, hz]
    obtain ⟨fu,ue⟩ := fix f e u ff ee hu
    obtain ⟨ev,vf⟩ := fix e f v ee ff hv
    obtain ⟨gp,pf⟩ := fix g f p gg ff hp
    obtain ⟨fq,qg⟩ := fix f g q ff gg hq
    have lv : left*v=0 := by unfold left;rw [sub_mul,ev,mul_assoc,huv,vf,sub_self]
    have ul : u*left=0 := by unfold left;rw [mul_sub,ue,← mul_assoc,huv,fu,sub_self]
    have rp : right*p=0 := by unfold right;rw [sub_mul,gp,mul_assoc,hqp,pf,sub_self]
    have qr : q*right=0 := by unfold right;rw [mul_sub,qg,← mul_assoc,hqp,fq,sub_self]
    have mv : mapCO * v = p := by unfold mapCO; rw [mul_assoc,huv,pf]
    have qm : q * mapCO = u := by unfold mapCO; rw [← mul_assoc,hqp,fu]
    refine ⟨?_,?_,lv,ul,rp,qr,?_,?_,mv,qm,by rw [qm,huv],?_,?_,?_⟩
    · have le : left * e = left := by unfold left;rw [sub_mul,ee,mul_assoc,ue]
      change left * (e - v*u) = left
      rw [mul_sub,le,← mul_assoc,lv,zero_mul,sub_zero]
    · have re : right * g = right := by unfold right;rw [sub_mul,gg,mul_assoc,qg]
      change right * (g - p*q) = right
      rw [mul_sub,re,← mul_assoc,rp,zero_mul,sub_zero]
    · unfold back left
      rw [mul_assoc,qm,sub_sub_cancel]
    · unfold back right
      rw [← mul_assoc,mv,sub_sub_cancel]
    · unfold mapCO
      rw [mul_assoc,ul,mul_zero]
    · unfold mapCO
      rw [← mul_assoc,rp,zero_mul]
    intro E _ V _ _ H t d i hi hr
    have fixed (x : Fin t → Fin d → E) : H f (i x) = i x := by
      obtain ⟨y,hy⟩ := (show i x ∈ LinearMap.range (H f) by rw [← hr];exact LinearMap.mem_range_self _ _)
      rw [← hy]
      change (H f * H f) y = _
      rw [← map_mul,ff]
    have inj : Function.Injective ((H p).comp i) := by
      intro x y he
      apply hi
      have hz := congrArg (H q) he
      change (H q * H p) (i x) = (H q * H p) (i y) at hz
      rwa [← map_mul,hqp,fixed,fixed] at hz
    have same : LinearMap.range (H mapCO) = LinearMap.range ((H p).comp i) := by
      apply le_antisymm
      · rintro _ ⟨x,rfl⟩
        have hx : H u x ∈ LinearMap.range i := by
          rw [hr]
          refine ⟨H u x,?_⟩
          change (H f * H u) x = _
          rw [← map_mul,fu]
        obtain ⟨y,hy⟩ := hx
        refine ⟨y,?_⟩
        rw [LinearMap.comp_apply,hy]
        change (H p * H u) x = _
        rw [← map_mul]
      · rintro _ ⟨y,rfl⟩
        refine ⟨H v (i y),?_⟩
        change (H mapCO * H v) (i y) = _
        rw [← map_mul,mv]
        rfl
    refine ⟨inj,same,?_⟩
    rw [same,LinearMap.finrank_range_of_inj inj]
    simp [Module.finrank_pi_fintype]
  · intro k _ _ a P Q A B C path fixed
    refine ⟨?_,?_,?_,by omega,by omega⟩
    · intro y
      let z := fun i : ℕ => if h : i < a then y ⟨i,h⟩ else 0
      let x := fun j : P => ∑ i ∈ Finset.range (j.val / 2), z i
      refine ⟨x,?_,?_⟩
      · intro i
        unfold x
        congr 2
        dsimp only [A,B]
        omega
      · intro i
        unfold x
        dsimp only [B,C]
        rw [show (2*i.val+2)/2=i.val+1 by omega,show (2*i.val+1)/2=i.val by omega,
          Finset.sum_range_succ,add_sub_cancel_left]
        simp [z]
    · intro x hx
      refine ⟨fun eq => ?_,fun he i => he _ _⟩
      have step (j : ℕ) (hj : j+1 < 2*a+1) :
          x ⟨j+1,hj⟩ = x ⟨j,by omega⟩ := by
        let i : Fin a := ⟨j/2,by omega⟩
        by_cases he : j = 2*(j/2)
        · have h₁ : (⟨j+1,hj⟩ : P) = B i := Fin.ext (by dsimp [B,i];omega)
          have h₂ : (⟨j,by omega⟩ : P) = A i := Fin.ext (by dsimp [A,i];omega)
          rw [h₁,h₂,hx]
        · have h₁ : (⟨j+1,hj⟩ : P) = C i := Fin.ext (by dsimp [C,i];omega)
          have h₂ : (⟨j,by omega⟩ : P) = B i := Fin.ext (by dsimp [B,i];omega)
          rw [h₁,h₂,eq]
      have all (j : ℕ) (hj : j < 2*a+1) : x ⟨j,hj⟩ = x ⟨0,by omega⟩ := by
        induction j with
        | zero => rfl
        | succ j ih => exact (step j hj).trans (ih (by omega))
      exact fun i j => (all i.val i.isLt).trans (all j.val j.isLt).symm
    · intro h y
      let x := fun j : Q => if h : 2*a ≤ j.val then y ⟨j.val-2*a,by omega⟩ else 0
      have hx : fixed x := fun j hj => by simp [x,not_le.mpr hj]
      refine ⟨x,hx,?_⟩
      intro i
      rw [hx ⟨(h i).val, by omega⟩ (h i).isLt,sub_zero]
      simp [x]
