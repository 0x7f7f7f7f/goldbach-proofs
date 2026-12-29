import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases

private theorem ph_res {E L S : Type} [Field E]
    [AddCommGroup L] [Module E L] [FiniteDimensional E L]
    [AddCommGroup S] [Module E S] [FiniteDimensional E S]
    (h : Module.End E L) (pull : L →ₗ[E] S) (back : S →ₗ[E] L) (M : Submodule E L)
    (hb : back.comp pull = h) (hc : IsCompl M (LinearMap.ker h))
    (hd : Module.finrank E L = Module.finrank E S + Module.finrank E ↥(LinearMap.ker h)) :
    Function.Bijective (pull.comp M.subtype) := by
  have hm : Module.finrank E ↥M + Module.finrank E ↥(LinearMap.ker h) =
      Module.finrank E L := by
    apply Submodule.finrank_add_eq_of_isCompl
    exact hc
  have he : Module.finrank E ↥M = Module.finrank E S := Nat.add_right_cancel (hm.trans hd)
  have hi : Function.Injective (pull.comp M.subtype) := by
    intro x y hxy
    change pull x.val = pull y.val at hxy
    have hz : x.val - y.val ∈ (⊥ : Submodule E L) := by
      rw [← hc.inf_eq_bot]
      refine ⟨M.sub_mem x.property y.property, LinearMap.mem_ker.mpr ?_⟩
      rw [← hb, LinearMap.comp_apply, map_sub, hxy, sub_self, map_zero]
    rw [Submodule.mem_bot] at hz
    exact Subtype.ext (sub_eq_zero.mp hz)
  have hiff : Function.Injective (pull.comp M.subtype) ↔
      Function.Surjective (pull.comp M.subtype) := by
    apply LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    exact he
  exact ⟨hi, hiff.mp hi⟩

private theorem ph_cycle {E D X U : Type} [Field E] [CharZero E]
    [AddCommGroup D] [Module E D] [AddCommGroup X] [Module E X]
    [AddCommGroup U] [Module E U]
    (s : Module.End E D) (i : U →ₗ[E] D) (j : D →ₗ[E] X) (δ : X →ₗ[E] U)
    (hp : ∀ x, s x = x) (hn : ∀ x, s x = -x)
    (hj : LinearMap.range j = LinearMap.ker δ)
    (hδ : LinearMap.range δ = LinearMap.ker i) : Function.Bijective δ := by
  have hz (x : D) : x = 0 := by
    have hx : x = -x := (hp x).symm.trans (hn x)
    have h2 : (2 : E) • x = 0 := by
      rw [two_smul]
      exact (congrArg (fun y => x + y) hx).trans (add_neg_cancel x)
    have he := congrArg (fun y : D => (2 : E)⁻¹ • y) h2
    simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : E) ≠ 0),
      one_smul, smul_zero] using he
  constructor
  · intro x y hxy
    have hm : x - y ∈ LinearMap.ker δ := LinearMap.mem_ker.mpr (by rw [map_sub, hxy, sub_self])
    rw [← hj] at hm
    obtain ⟨d, hd⟩ := hm
    apply sub_eq_zero.mp
    rw [← hd, hz d, map_zero]
  · intro y
    change y ∈ LinearMap.range δ
    rw [hδ]
    exact LinearMap.mem_ker.mpr (hz _)

private theorem ph_correct {E P Q U C : Type} [Field E]
    [AddCommGroup P] [Module E P] [AddCommGroup Q] [Module E Q]
    [AddCommGroup U] [Module E U] [AddCommGroup C] [Module E C]
    (arrow : P →ₗ[E] Q) (gysin : Q →ₗ[E] U × P) (correct : U × P →ₗ[E] C)
    (bd : C →ₗ[E] Q) (hs : Function.Surjective arrow)
    (hg : ∀ p, gysin (arrow p) = (0, p))
    (hgc : LinearMap.range gysin = LinearMap.ker correct)
    (hcb : LinearMap.range correct = LinearMap.ker bd)
    (hbg : LinearMap.range bd = LinearMap.ker gysin) :
    Function.Bijective (fun x : U => correct (x, 0)) := by
  have hinj : Function.Injective gysin := by
    intro x y hxy
    obtain ⟨p, rfl⟩ := hs x
    obtain ⟨q, rfl⟩ := hs y
    rw [hg p, hg q] at hxy
    exact congrArg arrow (congrArg Prod.snd hxy)
  constructor
  · intro x y hxy
    change correct (x, 0) = correct (y, 0) at hxy
    have hm : ((x, 0) : U × P) - (y, 0) ∈ LinearMap.ker correct :=
      LinearMap.mem_ker.mpr (by rw [map_sub, hxy, sub_self])
    rw [← hgc] at hm
    obtain ⟨q, hq⟩ := hm
    obtain ⟨p, rfl⟩ := hs q
    rw [hg p] at hq
    exact sub_eq_zero.mp (show x - y = 0 from (congrArg Prod.fst hq).symm)
  · intro c
    have hm : bd c ∈ LinearMap.ker gysin := by
      rw [← hbg]
      exact ⟨c, rfl⟩
    have hc : c ∈ LinearMap.range correct := by
      rw [hcb]
      exact LinearMap.mem_ker.mpr (hinj ((LinearMap.mem_ker.mp hm).trans (map_zero gysin).symm))
    obtain ⟨⟨x, p⟩, hxp⟩ := hc
    have hz : correct (0, p) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [← hgc]
      exact ⟨arrow p, hg p⟩
    have he : ((x, p) : U × P) - (0, p) = (x, 0) := Prod.ext (sub_zero _) (sub_self _)
    refine ⟨x, ?_⟩
    change correct (x, 0) = c
    rw [← he, map_sub, hxp, hz, sub_zero]

private theorem ph_weight (θ w : Fin 8 → ℤ) (hθ : ∀ i, 2 ≤ θ i)
    (hw : ∀ i, w i ≤ 0) (hs : -1 ≤ ∑ i, θ i * w i) : w = 0 := by
  have hterm (j : Fin 8) : 0 ≤ -(θ j * w j) :=
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by have := hθ j; omega) (hw j))
  funext i
  change w i = 0
  have hsum : -(θ i * w i) ≤ -(∑ j, θ j * w j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.single_le_sum (f := fun j => -(θ j * w j))
      (fun j _ => hterm j) (Finset.mem_univ i)
  have hprod : θ i * w i ≤ 2 * w i := mul_le_mul_of_nonpos_right (hθ i) (hw i)
  have hi := hw i
  omega
set_option maxHeartbeats 1200000 in

theorem Conjectures.LanglandsBridges.PureHistorySphericalComparisonOnTheEntireLine : (by
  classical
  exact
    ∀ (E : Type) [Field E] [CharZero E]
      (K X Y C U V D F : Type)
      [AddCommGroup K] [Module E K] [AddCommGroup X] [Module E X]
      [AddCommGroup Y] [Module E Y] [AddCommGroup C] [Module E C]
      [AddCommGroup U] [Module E U] [AddCommGroup V] [Module E V]
      [AddCommGroup D] [Module E D] [AddCommGroup F] [Module E F],
      let flag := Fin 240 → E
      let sec := Fin 232 → E
      ∀ (h : Module.End E flag)
        (pull : flag →ₗ[E] sec) (back : sec →ₗ[E] flag)
        (M : Submodule E flag),
        Module.finrank E ↥(LinearMap.ker h) = 8 →
        back.comp pull = h →
        IsCompl M (LinearMap.ker h) →
        let P := TensorProduct E (↥M) K
        let Q := TensorProduct E sec K
        let raw := U × P
        let res := pull.comp M.subtype
        let arrow := TensorProduct.map res (LinearMap.id : K →ₗ[E] K)
        ∀ (gysin : Q →ₗ[E] raw) (correct : raw →ₗ[E] C)
          (bd : C →ₗ[E] Q) (line : C →ₗ[E] V)
          (u : U →ₗ[E] V) (f : X →ₗ[E] Y)
          (δ : X →ₗ[E] U) (ε : Y →ₗ[E] V)
          (i : U →ₗ[E] D) (j : D →ₗ[E] X) (a : V →ₗ[E] F) (b : F →ₗ[E] Y)
          (sd : Module.End E D) (sf : Module.End E F),
          (∀ x, sd x = x) → (∀ x, sd x = -x) →
          (∀ x, sf x = x) → (∀ x, sf x = -x) →
          LinearMap.range i = LinearMap.ker j →
          LinearMap.range j = LinearMap.ker δ →
          LinearMap.range δ = LinearMap.ker i →
          LinearMap.range a = LinearMap.ker b →
          LinearMap.range b = LinearMap.ker ε →
          LinearMap.range ε = LinearMap.ker a →
          (∀ p, gysin (arrow p) = (0,p)) →
          LinearMap.range gysin = LinearMap.ker correct →
          LinearMap.range correct = LinearMap.ker bd →
          LinearMap.range bd = LinearMap.ker gysin →
          ∀ (Z : Type) (dim : Z → ℕ) (wt : Z → Fin 8 → ℤ),
            let theta : Fin 8 → ℤ := ![6,3,4,2,5,4,3,2]
            (∀ z, dim z ≠ 0 →
              wt z ≠ 0 ∧ (∀ i, wt z i ≤ 0) ∧ -1 ≤ ∑ i, theta i * wt z i) →
            ((∀ z, dim z = 0) → Function.Bijective line) →
            (∀ x, u x = line (correct (x,0))) →
            ε.comp f = u.comp δ →
            (∀ z, dim z = 0) ∧ Function.Bijective res ∧ Function.Bijective arrow ∧
            Function.Bijective (fun x : U => correct (x,0)) ∧
            Function.Bijective u ∧ Function.Bijective δ ∧ Function.Bijective ε ∧
            Function.Bijective f) := by
  intro E _ hchar K X Y C U V D F
    _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _
    flag sec h pull back M hker hback hcompl P Q raw res arrow
    gysin correct bd line u f δ ε i j a b sd sf hd₁ hd₂ hf₁ hf₂
    _ hj hδ _ hb hε hg hgc hcb hbg Z dim wt theta hwt hline hu hcomm
  have htheta (i : Fin 8) : 2 ≤ theta i := by
    unfold theta
    fin_cases i <;> decide
  have hdim (z : Z) : dim z = 0 := by
    by_contra hne
    obtain ⟨hn, hw, hs⟩ := hwt z hne
    exact hn (ph_weight theta (wt z) htheta hw hs)
  have hres : Function.Bijective res := by
    apply ph_res h pull back M hback hcompl
    rw [hker]
    simp [flag, sec, Module.finrank_pi]
  have harrow : Function.Bijective arrow := by
    let e : ↥M ≃ₗ[E] sec := LinearEquiv.ofBijective res hres
    exact (TensorProduct.congr e (LinearEquiv.refl E K)).bijective
  have hc : Function.Bijective (fun x : U => correct (x, 0)) :=
    ph_correct (E := E) (P := P) (Q := Q) (U := U) (C := C) arrow gysin correct bd harrow.2 hg hgc hcb hbg
  have hub : Function.Bijective u := by
    have he : (u : U → V) = line ∘ (fun x : U => correct (x, 0)) := funext hu
    rw [he]
    exact (hline hdim).comp hc
  have hδb := ph_cycle sd i j δ hd₁ hd₂ hj hδ
  have hεb := ph_cycle sf a b ε hf₁ hf₂ hb hε
  have hfb : Function.Bijective (ε.comp f) := by
    rw [hcomm]
    exact hub.comp hδb
  refine ⟨hdim, hres, harrow, hc, hub, hδb, hεb, ?_, ?_⟩
  · intro x y hxy
    exact hfb.1 (congrArg ε hxy)
  · intro y
    obtain ⟨x, hx⟩ := hfb.2 (ε y)
    exact ⟨x, hεb.1 hx⟩
