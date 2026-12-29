import Mathlib
namespace CBox
open scoped Classical
variable {r : ℕ} {G : Type*} [AddCommGroup G] [Fintype G]
theorem shift (f : (Fin r → ℤ) →+ G) (hf : Function.Surjective f) (n : ℕ) (hn : Fintype.card G ∣ n) (y z : G) :
    Fintype.card {x : Fin r → Fin n // f (fun i => ((x i).val : ℤ)) = y} ≤
      Fintype.card {x : Fin r → Fin n // f (fun i => ((x i).val : ℤ)) = z} := by
  obtain ⟨d,hd⟩ := hf (z-y)
  let T : (Fin r → Fin n) → Fin r → Fin n := fun x i =>
    ⟨(((x i).val + d i) % (n : ℤ)).toNat, by
      have h : (0:ℤ) < n := by have := (x i).isLt;omega
      exact (Int.toNat_lt (Int.emod_nonneg _ h.ne')).mpr (Int.emod_lt_of_pos _ h)⟩
  have te (x : Fin r → Fin n) (i : Fin r) :
      ((T x i).val : ℤ) = ((x i).val + d i) % (n : ℤ) := by
    have h : (0:ℤ) < n := by have := (x i).isLt;omega
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ h.ne')
  have inj : Function.Injective T := by
    intro x x' he
    funext i
    have h : ((x i).val : ℤ) ≡ ((x' i).val : ℤ) [ZMOD (n:ℤ)] := by
      apply Int.ModEq.add_right_cancel (Int.ModEq.refl (d i))
      change ((x i).val + d i) % (n : ℤ) = ((x' i).val + d i) % (n : ℤ)
      rw [← te, ← te, he]
    unfold Int.ModEq at h
    rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at h
    exact Fin.ext (by omega)
  refine Fintype.card_le_of_injective (fun x => ⟨T x.val,?_⟩) (fun x y he => Subtype.ext (inj (congrArg Subtype.val he)))
  let q : Fin r → ℤ := fun i => ((x.val i).val + d i) / (n : ℤ)
  have ht : (fun i => ((T x.val i).val : ℤ)) =
      (fun i => ((x.val i).val : ℤ)) + d - (n:ℤ) • q := by
    funext i
    simp only [te,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact eq_sub_of_add_eq (Int.emod_add_mul_ediv _ _)
  have hn' : (n:ℤ) • f q = 0 := by
    rw [natCast_zsmul]
    obtain ⟨k,hk⟩ := hn
    rw [hk,mul_smul,card_nsmul_eq_zero]
  rw [ht,map_sub,map_add,f.map_zsmul,hn',hd,x.property]
  abel
end CBox

theorem Conjectures.LanglandsBridges.LatticeCosetBoxCount : (by
  classical
  exact
    ∀ (r : ℕ) (G : Type*) [AddCommGroup G] [Fintype G]
      (f : (Fin r → ℤ) →+ G),
      Function.Surjective f →
      ∀ (n : ℕ) (y : G),
        let p := Fintype.card G
        let m := p * (n / p)
        let count := Fintype.card {x : Fin r → Fin n //
          f (fun i => ((x i).val : ℤ)) = y}
        m ^ r ≤ p * count ∧ p * count ≤ (m + p) ^ r ∧
          (p ∣ n → p * count = n ^ r)) := by
  classical
  intro r G _ _ f hf n y p m count
  let F := fun (a : ℕ) (x : Fin r → Fin a) => f (fun i => ((x i).val : ℤ))
  let N := fun (a : ℕ) (g : G) => Fintype.card {x // F a x = g}
  have grow (a b : ℕ) (hab : a ≤ b) : N a y ≤ N b y := by
    let lift : {x // F a x = y} → {x // F b x = y} :=
      fun x => ⟨fun i => Fin.castLE hab (x.val i), x.property⟩
    apply Fintype.card_le_of_injective lift
    intro x z he
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact congrArg (fun t : {x // F b x = y} => (t.val i).val) he
  have eq (a : ℕ) (ha : p ∣ a) : p * N a y = a ^ r := by
    have hc : ∀ z, N a z = N a y := fun z =>
      le_antisymm (CBox.shift f hf a ha z y) (CBox.shift f hf a ha y z)
    have hs := Fintype.card_congr (Equiv.sigmaFiberEquiv (F a))
    rw [Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hs
    change (∑ z, N a z) = _ at hs
    rw [Finset.sum_congr rfl (fun z _ => hc z)] at hs
    simpa [p] using hs
  change m ^ r ≤ p * N n y ∧ p * N n y ≤ (m+p)^r ∧ _
  have hdiv : p ∣ m := dvd_mul_right _ _
  have hle : n ≤ m+p := by
    have hp : 0 < p := Fintype.card_pos
    have hlt := Nat.mod_lt n hp
    have hh : n % p + m = n := Nat.mod_add_div n p
    omega
  refine ⟨?_,?_,fun hd => eq n hd⟩
  · rw [← eq m hdiv]
    exact Nat.mul_le_mul_left p (grow _ _ (Nat.mul_div_le n p))
  · rw [← eq _ (dvd_add hdiv (dvd_refl p))]
    exact Nat.mul_le_mul_left p (grow _ _ hle)
