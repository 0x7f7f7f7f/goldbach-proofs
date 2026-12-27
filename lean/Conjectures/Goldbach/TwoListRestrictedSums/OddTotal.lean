import Conjectures.Goldbach.TwoListRestrictedSums.EvenTotal

/-!
奇次幂的总和系数。再乘一个倒列范德蒙德行列式，回到偶次幂。
只要有两个指数相同，交换这两个变量就让系数变号。
因此余数只能放到阶梯最高的若干级。
-/

open Finset Matrix MvPolynomial Equiv TwoListRestrictedSumsSeparatedRanks TwoListRestrictedSumsVandermondeStaircase TwoListRestrictedSumsGridPowers
noncomputable section
namespace TwoListRestrictedSumsOddTotal

variable {n m r q : ℕ} {F : Type} [Field F]

def width (m r q : ℕ) (i : Fin n) := m*(n-1)+i.val+r+bonus q i.rev

def target (n m r q : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (width m r q)

theorem at_row (i : Fin n) : target n m r q i = width m r q i := rfl

theorem weight (hq : q ≤ n) :
    mass (target n m r q) = (↑(pairs n*(2*m+1):ℕ) : ℤ) + ↑(n*r+q:ℕ) := by
  have hb : (∑ i : Fin n, bonus q i.rev) = q :=
    (Equiv.sum_comp Fin.revPerm (bonus q)).trans (TwoListRestrictedSumsEvenTotal.sum_bonus hq)
  rw [mass_eq,← Nat.cast_sum]
  simp only [at_row,width,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,hb]
  rw [← Nat.cast_add,← pairs]
  congr 1
  linear_combination m * (twice n).symm

def expr (F : Type) [Field F] (n m t : ℕ) : MvPolynomial (Fin n) F :=
  delta F n ^ (2*m+1) * total F n ^ t

theorem permute_coeff (σ : Equiv.Perm (Fin n)) (a : Fin n →₀ ℕ) (m t : ℕ) :
    (expr F n m t).coeff a =
    ((Equiv.Perm.sign σ : ℤ) : F) ^ (2*m+1) *
      (expr F n m t).coeff (Finsupp.mapDomain σ a) := by
  have ht : rename σ (total F n) = total F n := by
    simp only [total,map_sum,rename_X,Equiv.sum_comp σ]
  rw [← coeff_rename_mapDomain _ σ.injective]
  rw [expr,map_mul,map_pow,map_pow,permute,ht,mul_pow,← map_pow,mul_assoc,coeff_C_mul]

theorem distinct (hf : TwoListRestrictedSumsEvenTotal.Good F n (m+1) r q) (a : Fin n →₀ ℕ)
    (h : (expr F n m (n*r+q)).coeff a ≠ 0) : Function.Injective a := by
  intro i j he
  by_contra hne
  have ha : Finsupp.mapDomain (swap i j) a = a := by
    rw [← Finsupp.equivMapDomain_eq_mapDomain]
    ext k
    rw [Finsupp.equivMapDomain_apply,Equiv.symm_swap]
    by_cases hi : k = i
    · rw [hi,swap_apply_left,he]
    by_cases hj : k = j
    · rw [hj,swap_apply_right,he]
    rw [swap_apply_of_ne_of_ne hi hj]
  have ht := permute_coeff (F := F) (swap i j) a m (n*r+q)
  rw [ha,Equiv.Perm.sign_swap hne] at ht
  have hs : ((((-1:ℤˣ):ℤ):F)) ^ (2*m+1) = -1 := by
    rw [pow_add,pow_mul]
    simp
  rw [hs,neg_one_mul] at ht
  have hn : 2 ≤ n := by omega
  have h2 : (2:F) ≠ 0 := by
    have hh := hf 2 (by decide) (le_trans (show 2 ≤ (m+1)*n by
      rw [add_mul,one_mul]; omega) (le_max_left _ _))
    norm_num at hh
    exact hh
  exact mul_ne_zero h2 h (by rw [two_mul,← neg_eq_iff_add_eq_zero]; exact ht.symm)

theorem ascent (σ : Equiv.Perm (Fin n))
    (hin : Function.Injective (fun i : Fin n => i.val + bonus q (σ i))) :
    Monotone (fun i => bonus q (σ i)) := by
  cases n with
  | zero => exact fun i => Fin.elim0 i
  | succ n =>
    rw [Fin.monotone_iff_le_succ]
    intro i
    have h := hin.ne (show i.castSucc ≠ i.succ from fun he => (Nat.lt_succ_self i.val).ne (congrArg Fin.val he))
    change i.val + bonus q (σ i.castSucc) ≠ i.val+1 + bonus q (σ i.succ) at h
    change bonus q (σ i.castSucc) ≤ bonus q (σ i.succ)
    unfold bonus at *
    split_ifs at * <;> omega

theorem last_rows (σ : Equiv.Perm (Fin n)) (hq : q ≤ n)
    (hin : Function.Injective (fun i : Fin n => i.val + bonus q (σ i))) (i : Fin n) :
    bonus q (σ i) = bonus q i.rev := by
  have hm := ascent σ hin
  have hi : Function.Injective (fun j => (σ j).val) :=
    fun _ _ h => σ.injective (Fin.ext h)
  by_cases h : (σ i).val < q
  · have hs : (Ici i).card ≤ (range q).card := by
      refine card_le_card_of_injOn (fun j => (σ j).val) ?_ hi.injOn
      intro j hj
      have ht : bonus q (σ i) ≤ bonus q (σ j) := hm (mem_Ici.mp hj)
      apply mem_range.mpr
      unfold bonus at ht
      split_ifs at ht <;> omega
    rw [Fin.card_Ici,card_range] at hs
    simp only [bonus,Fin.val_rev]
    split_ifs <;> omega
  · have hs : (Iic i).card ≤ (Ico q n).card := by
      refine card_le_card_of_injOn (fun j => (σ j).val) ?_ hi.injOn
      intro j hj
      have ht : bonus q (σ j) ≤ bonus q (σ i) := hm (mem_Iic.mp hj)
      refine mem_Ico.mpr ⟨?_,(σ j).isLt⟩
      change q ≤ (σ j).val
      unfold bonus at ht
      split_ifs at ht <;> omega
    rw [Fin.card_Iic,Nat.card_Ico] at hs
    simp only [bonus,Fin.val_rev]
    split_ifs <;> omega

def residual (m r q : ℕ) (σ : Equiv.Perm (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => m*(n-1) + (σ.symm i).val + r + bonus q i

theorem extra_at (σ : Equiv.Perm (Fin n)) (j : Fin n) : extra σ (σ j) = j.rev.val := by
  simp only [extra,Finsupp.finsetSum_apply,Finsupp.single_apply,Fin.revPerm_apply,
    σ.injective.eq_iff]
  simp

theorem complement (m r q : ℕ) (σ : Equiv.Perm (Fin n)) :
    residual m r q σ + extra σ = TwoListRestrictedSumsEvenTotal.target n (m+1) r q := by
  ext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [Finsupp.add_apply,extra_at,residual,Finsupp.equivFunOnFinite_symm_apply_apply,
    Equiv.symm_apply_apply,TwoListRestrictedSumsEvenTotal.at_row,TwoListRestrictedSumsSeparatedRanks.width,Fin.val_rev,add_mul,one_mul]
  omega

theorem only_stair (hf : TwoListRestrictedSumsEvenTotal.Good F n (m+1) r q) (hq : q ≤ n)
    (σ : Equiv.Perm (Fin n)) (h : (expr F n m (n*r+q)).coeff (residual m r q σ) ≠ 0) :
    residual m r q σ = Finsupp.mapDomain σ (target n m r q) := by
  have hin : Function.Injective (fun i : Fin n => i.val + bonus q (σ i)) := by
    intro i j he
    change i.val + bonus q (σ i) = j.val + bonus q (σ j) at he
    apply σ.injective
    apply distinct hf _ h
    simp only [residual,Finsupp.equivFunOnFinite_symm_apply_apply,Equiv.symm_apply_apply]
    omega
  rw [← Finsupp.equivMapDomain_eq_mapDomain]
  ext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply,at_row,width,residual,
    Finsupp.equivFunOnFinite_symm_apply_apply,Equiv.symm_apply_apply,last_rows σ hq hin]

theorem leading (hf : TwoListRestrictedSumsEvenTotal.Good F n (m+1) r q) (hq : q ≤ n) :
    (expr F n m (n*r+q) * reverseDet F n).coeff (TwoListRestrictedSumsEvenTotal.target n (m+1) r q) ≠ 0 := by
  let c : F := ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : F)
  have hu : c ≠ 0 := by
    have he : c*c = 1 := by
      unfold c
      rw [← Int.cast_mul,show ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) *
        (Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ)) = 1 from congrArg Units.val
          (Int.units_mul_self _),Int.cast_one]
    exact left_ne_zero_of_mul (ne_zero_of_eq_one he)
  have he : reverseDet F n = C c * delta F n := by
    unfold reverseDet c delta
    rw [det_permute',map_intCast]
  have hh : expr F n m (n*r+q) * reverseDet F n =
      C c * (delta F n ^ (2*(m+1)) * total F n ^ (n*r+q)) := by
    rw [he,expr,show 2*(m+1) = (2*m+1)+1 by omega,pow_succ (delta F n) (2*m+1)]
    ring
  rw [hh,coeff_C_mul]
  exact mul_ne_zero hu (TwoListRestrictedSumsEvenTotal.coefficient hf hq)

/-- 阶梯最高的 q 张表各增加一项，其余行长不变。 -/
theorem coefficient (hf : TwoListRestrictedSumsEvenTotal.Good F n (m+1) r q) (hq : q ≤ n) :
    (delta F n ^ (2*m+1) * total F n ^ (n*r+q)).coeff (target n m r q) ≠ 0 := by
  intro hz
  apply leading hf hq
  unfold reverseDet
  rw [Matrix.det_apply',mul_sum,coeff_sum]
  apply sum_eq_zero
  intro σ _
  have hp : (∏ i : Fin n, (((vandermonde X).submatrix id Fin.revPerm)
        (σ i) i : MvPolynomial (Fin n) F)) = monomial (extra σ) 1 := by
    simp only [extra,monomial_sum_one,submatrix_apply,id_eq,vandermonde_apply,X_pow_eq_monomial]
  rw [hp,mul_left_comm,← complement m r q σ,
    show ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) F) =
      C ((Equiv.Perm.sign σ : ℤ) : F) by rw [map_intCast],
    coeff_C_mul,coeff_mul_monomial]
  suffices h : (expr F n m (n*r+q)).coeff (residual m r q σ) = 0 by rw [h,zero_mul,mul_zero]
  by_contra hn
  have he := only_stair hf hq σ hn
  have hp' := permute_coeff (F := F) σ.symm (residual m r q σ) m (n*r+q)
  have hmap : Finsupp.mapDomain σ.symm (residual m r q σ) = target n m r q := by
    rw [he,← Finsupp.equivMapDomain_eq_mapDomain,← Finsupp.equivMapDomain_eq_mapDomain]
    ext i
    simp only [Finsupp.equivMapDomain_apply,Equiv.symm_symm,Equiv.symm_apply_apply]
  rw [hp',hmap,expr,hz,mul_zero] at hn
  contradiction

end TwoListRestrictedSumsOddTotal
