import Mathlib

theorem Conjectures.LanglandsBridges.V2TorusLangKernel : (by
  classical
  exact
    ∀ (k Z P : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Z] [Group P]
      (q : Z →* P) (α : MulAut Z) (r : ℕ)
      (e : (Fin r → kˣ) ≃* q.ker) (M : Matrix (Fin r) (Fin r) ℤ),
      (∀ x, α (e x).val = (e (fun i => ∏ j, (x j) ^ M i j)).val) →
      {t : q.ker | α t.val = t.val}.Finite →
      (M - 1).det ≠ 0 ∧
      ∀ t ∈ q.ker, ∃ s ∈ q.ker, α s * s⁻¹ = t) := by
  classical
  intro k Z P _ _ _ _ _ q α r e M he hf
  have natRoot (n : ℕ) (hn : 0 < n) (y : kˣ) : ∃ x : kˣ, x^n = y := by
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq y.val hn
    have h0 : a ≠ 0 := by
      intro h
      rw [h,zero_pow hn.ne'] at ha
      exact y.ne_zero ha.symm
    exact ⟨Units.mk0 a h0,Units.ext (by simpa using ha)⟩
  have root (z : ℤ) (hz : z ≠ 0) (y : kˣ) : ∃ x : kˣ, x^z = y := by
    cases z with
    | ofNat n =>
      obtain ⟨a,ha⟩ := natRoot n (Nat.pos_of_ne_zero (by intro he; subst n; exact hz rfl)) y
      exact ⟨a,by simpa using ha⟩
    | negSucc n =>
      obtain ⟨a,ha⟩ := natRoot (n+1) (by omega) y⁻¹
      exact ⟨a,by simp [zpow_negSucc,ha]⟩
  have zp (a : kˣ) (u : Fin r → ℤ) (s : Finset (Fin r)) :
      (∏ j ∈ s, a ^ u j) = a ^ (∑ j ∈ s, u j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add]
  let L := M - 1
  let F := fun (A : Matrix (Fin r) (Fin r) ℤ) (x : Fin r → kˣ) i => ∏ j, x j ^ A i j
  have law (x : Fin r → kˣ) :
      α (e x).val * (e x).val⁻¹ = (e (F L x)).val := by
    have h : F L x = F M x * x⁻¹ := by
      funext i
      simp only [F,L,Matrix.sub_apply,zpow_sub,Finset.prod_mul_distrib,Pi.mul_apply,Pi.inv_apply]
      simp [Matrix.one_apply,apply_ite]
    rw [h,map_mul,map_inv,he]
    rfl
  have det : L.det ≠ 0 := by
    intro h
    obtain ⟨v,hv,h0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! hall
      exact hv (funext hall)
    have hall : (Set.univ : Set kˣ) ⊆ (fun t : q.ker => e.symm t i) '' {t | α t.val = t.val} := by
      intro y _
      obtain ⟨a,ha⟩ := root (v i) hi y
      let x := fun j => a ^ v j
      have h1 : F L x = 1 := by
        funext u
        have hu : ∑ j, L u j * v j = 0 := congrFun h0 u
        change (∏ j, (a ^ v j) ^ L u j) = 1
        simp_rw [← zpow_mul,mul_comm (v _)]
        rw [zp,hu,zpow_zero]
      refine ⟨e x,?_,by simpa [x] using ha⟩
      change α (e x).val = (e x).val
      apply mul_inv_eq_one.mp
      rw [law,h1,map_one]
      rfl
    let u := fun n : ℕ => Units.mk0 ((n+1 : ℕ) : k) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have inj : Function.Injective u := by
      intro n m h
      have he : ((n+1 : ℕ) : k) = ((m+1 : ℕ) : k) := congrArg Units.val h
      exact Nat.succ.inj (Nat.cast_injective (R := k) he)
    letI : Infinite kˣ := Infinite.of_injective u inj
    exact Set.infinite_univ ((hf.image (fun t => e.symm t i)).subset hall)
  refine ⟨det,?_⟩
  intro t ht
  let y := e.symm ⟨t,ht⟩
  choose z hz using fun i => root L.det det (y i)
  have hF : F L (F L.adjugate z) = y := by
    funext i
    change (∏ j, (∏ u, z u ^ L.adjugate j u) ^ L i j) = y i
    simp_rw [← Finset.prod_zpow,← zpow_mul]
    rw [Finset.prod_comm]
    have hz' (u : Fin r) :
        (∏ j, z u ^ (L.adjugate j u * L i j)) =
          z u ^ ((L * L.adjugate) i u) := by
      rw [zp,Matrix.mul_apply]
      congr 1
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp_rw [hz',Matrix.mul_adjugate,Matrix.smul_apply,Matrix.one_apply]
    simp [apply_ite,hz]
  refine ⟨(e (F L.adjugate z)).val,(e _).property,?_⟩
  rw [law,hF]
  simp [y]
