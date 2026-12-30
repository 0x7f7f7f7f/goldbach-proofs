import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SemidirectProduct

set_option maxHeartbeats 1400000 in

theorem Conjectures.LanglandsBridges.DanusFiniteReturnIsogeny : (by
  classical
  exact
    ∀ (T : Type) [CommGroup T] (α : MulAut T) (m : ℕ),
      0 < m → α ^ m = 1 →
      (∀ n : ℕ, 0 < n → ∀ t : T, ∃ x, x ^ n = t) →
      {x : T | α x = x}.Finite →
      let f : T →* T := (MonoidHom.id T) / α.toMonoidHom
      Function.Surjective f ∧ ∀ t : T,
        (∏ i ∈ Finset.range m, (α ^ i) t) = 1 ∧
        Nonempty ({x : T // α x = x} ≃ {x : T // f x = t})) := by
  classical
  intro T _ α m hm hp hd hfin f
  have ker (x : T) : f x = 1 ↔ α x = x := by
    change x / α x = 1 ↔ _
    rw [div_eq_one,eq_comm]
  have hk : (f.ker : Set T).Finite := hfin.subset fun x hx => (ker x).mp hx
  letI : Finite ↥f.ker := hk.to_subtype
  let P (x : T) (n : ℕ) := ∏ i ∈ Finset.range n, (α ^ i) x
  have shift (x : T) (n : ℕ) : α (P x n) * x = P x n * (α ^ n) x := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      have h : P x (n+1) = P x n * (α^n) x := Finset.prod_range_succ _ _
      rw [h,map_mul,mul_right_comm,ih]
      rw [pow_succ']
      rfl
  have norm (t : T) : P t m = 1 := by
    obtain ⟨x,rfl⟩ := hd (Nat.card ↥f.ker) Nat.card_pos t
    have hx : P x m ∈ f.ker := by
      apply (ker _).mpr
      exact mul_right_cancel (show α (P x m) * x = P x m * x by simpa [hp] using shift x m)
    have h := congrArg (fun z : ↥f.ker => z.val)
      (pow_card_eq_one' (x := (⟨P x m,hx⟩ : ↥f.ker)))
    change P x m ^ Nat.card ↥f.ker = 1 at h
    simpa only [P,map_pow,Finset.prod_pow] using h
  have sur : Function.Surjective f := by
    intro t
    obtain ⟨x,rfl⟩ := hd m hm t
    have single (i : ℕ) : x / (α ^ i) x ∈ f.range := by
      induction i with
      | zero => simp
      | succ i ih =>
        have hy : (α ^ i) x / α ((α ^ i) x) ∈ f.range := ⟨(α ^ i) x,rfl⟩
        rw [pow_succ']
        simpa using f.range.mul_mem ih hy
    have h : (∏ i ∈ Finset.range m, x / (α^i) x) ∈ f.range :=
      f.range.prod_mem fun i _ => single i
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range] at h
    change x ^ m / P x m ∈ f.range at h
    rwa [norm, div_one] at h
  refine ⟨sur, fun t => ⟨norm t,?_⟩⟩
  obtain ⟨y,hy⟩ := sur t
  exact ⟨{
    toFun := fun x => ⟨x.val*y,by rw [map_mul,(ker _).mpr x.property,one_mul,hy]⟩
    invFun := fun z => ⟨z.val/y,(ker _).mp (by simp only [map_div,z.property,hy,div_self'])⟩
    left_inv := fun x => Subtype.ext (mul_div_cancel_right _ _)
    right_inv := fun z => Subtype.ext (div_mul_cancel _ _) }⟩
