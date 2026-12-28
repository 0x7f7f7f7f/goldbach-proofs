import Conjectures.Goldbach.Bsd386Dispersion.Base

section
/- BXScopeFront. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression Filter
open scoped Classical
noncomputable section
namespace BX.Fast.Scope

variable {X n₀ d H j n m u e:ℕ} {K:ℝ}

def agg (d H:ℕ) (S:Finset ℕ) (f:ℕ → ℝ):ℝ:=
  ∑ e ∈ S, ∑ u ∈ modelDivisors (Nat.nthRoot 4 H) d,coef d H e u * f (e*u)

def signal (X n₀ d H n m:ℕ):ℝ:=
  if Squarefree m ∧ n.Coprime m then
    ap (fun k => centered k * Real.log k) (midI X d H) (topI X n₀) m n
  else 0

theorem error_eq (c:Frame X n₀ d H) (f:ℕ → ℝ) (A:ℝ) (n:ℕ):
    conv (model d H) f n - A * (factor n d * progressionSingular (Nat.nthRoot 4 H) d n) =
      agg d H (front d X) (delta f A n) + agg d H (rest d X) (delta f A n):=by
  have hh:conv (model d H) f n - A * (factor n d * progressionSingular (Nat.nthRoot 4 H) d n) =
      agg d H d.divisors (delta f A n):=by
    rw [model,conv_divisors c.hd,main_exact, ← mul_sub, ← sum_sub_distrib,agg,mul_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    unfold coef delta
    ring
  rw [hh,agg, ← sum_filter_add_sum_filter_not d.divisors (fun e => (e:ℝ) ≤ cutoff X)]
  rfl

def trivialCost (X:ℕ) (K:ℝ):=(2*K + 4)*Real.sqrt X*level X^2

lemma remaining (c:Frame X n₀ d H) (hn:n₀ ≤ n) (hK:0 < K) (hr:regular K)
    (hm:m ∈ moduli X) (hs:Squarefree m):
    |delta (weight X n₀ d H) (budget X n₀ d H) n m - signal X n₀ d H n m / 11| ≤
      trivialCost X K:=by
  by_cases hn':n.Coprime m
  · have hx:=c.basic.1
    obtain ⟨_,h₁,h₂,h₃⟩:=c.edges
    obtain ⟨hp,hq⟩:=modulus_range (by omega:1 ≤ X) hm
    have ht:=h₃.le.trans c.hy
    have ha:=abs_le.mp (hr X _ _ _ n hx h₁ (h₂.trans ht) hp hq)
    have hb:=abs_le.mp (hr X _ _ _ n hx h₂ ht hp hq)
    have hd:=abs_le.mp (powers_ap (by omega:1 ≤ X) ht (midI X d H) m n)
    have hy:0 ≤ K*Real.sqrt X*level X^2:=by positivity
    have hz:0 ≤ Real.sqrt X*level X^2:=by positivity
    rw [signal,ite_eq_left ⟨hs,hn'⟩,trivialCost,abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hd.1,hd.2,
      split_delta c hn m,hy,hz]
  · rw [signal,ite_eq_right (fun h => hn' h.2),zero_div,sub_zero]
    simpa only [zero_add,trivialCost] using
      charge_one c hn hK hr hm (le_refl (0:ℝ)) (fun hh => (hn' hh).elim)

end BX.Fast.Scope
end
end

section
/- BXScopeTight. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression Filter
open scoped Classical
noncomputable section
namespace BX.Fast.Scope

variable {X n₀ d H n e u m:ℕ} {K B:ℝ}

lemma coef_three (c:Frame X n₀ d H) (e:ℕ)
    (hu:u ∈ modelDivisors (Nat.nthRoot 4 H) d):
    |coef d H e u| ≤ 3 * level X^2:=by
  have hL:=level_pos X
  exact (coef_bound c hu e (by positivity:0 ≤ 3 * level X)
    (fun _ hq hX => row_le hq hX)).trans_eq (by ring)

end BX.Fast.Scope
end
end

section
/- BXScopePhi. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast.Scope

variable {X n₀ d H n e u m q:ℕ}

theorem row_sum (hn:0 < n):
    rowScale n ≤ ∑ b ∈ n.divisors,(b.totient:ℝ)⁻¹:=by
  have hp:0 < (n.totient:ℝ):=Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)
  have hs:(∑ b ∈ n.divisors,((n/b).totient:ℝ)) = n:=by
    exact_mod_cast (Nat.sum_div_divisors n Nat.totient).trans (Nat.sum_totient n)
  rw [rowScale,← hs,sum_div]
  refine sum_le_sum fun b hb => ?_
  have hp':0 < (b.totient:ℝ):=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hb))
  rw [← one_div,div_le_div_iff₀ hp hp',one_mul]
  have ht:=Nat.totient_super_multiplicative (n/b) b
  rw [Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hb)] at ht
  exact_mod_cast ht

private theorem square_le_two (X:ℕ):
    (∑ j ∈ Icc 1 X,((j:ℝ)⁻¹)^2) ≤ 2:=by
  suffices h:(∑ j ∈ Icc 1 X,((j:ℝ)⁻¹)^2) ≤ 2 - (X:ℝ)⁻¹ by
    exact h.trans (sub_le_self _ (by positivity))
  induction X with
  | zero => norm_num
  | succ X ih =>
    rw [sum_Icc_succ_top (by omega:1 ≤ X+1)]
    rcases Nat.eq_zero_or_pos X with rfl|hX
    · norm_num
    · refine (add_le_add_left ih _).trans ?_
      have hX':(0:ℝ) < X:=Nat.cast_pos.mpr hX
      push_cast
      field_simp
      nlinarith

private theorem divisor_switch (X:ℕ) (f:ℕ → ℕ → ℝ) (hf : ∀ b n,0 ≤ f b n):
    (∑ n ∈ Icc 1 X, ∑ b ∈ n.divisors,f b n) ≤
    ∑ b ∈ Icc 1 X, ∑ n ∈ (Icc 1 X).filter (fun n => b ∣ n),f b n:=by
  simp_rw [sum_filter]
  rw [sum_comm (s:=Icc 1 X) (t:=Icc 1 X)]
  refine sum_le_sum fun n hn => ?_
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun b _ _ => hf b n
  intro b hb
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hb,
    (Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_divisors hb)).trans
      (mem_Icc.mp hn).2⟩,Nat.dvd_of_mem_divisors hb⟩

theorem kernel_sum (X:ℕ):
    (∑ n ∈ Icc 1 X,(n.totient:ℝ)⁻¹ * (n:ℝ)⁻¹) ≤ 4:=by
  let f:=fun (_:ℕ) (n:ℕ) => ((n:ℝ)⁻¹)^2
  have hp (n:ℕ) (hn:n ∈ Icc 1 X):
      (n.totient:ℝ)⁻¹ * (n:ℝ)⁻¹ ≤ ∑ b ∈ n.divisors,f b n:=by
    have hn':(0:ℝ) < n:=Nat.cast_pos.mpr (mem_Icc.mp hn).1
    rw [show (n.totient:ℝ)⁻¹ * (n:ℝ)⁻¹ = rowScale n * ((n:ℝ)⁻¹)^2 by
      rw [rowScale]; field_simp]
    refine (mul_le_mul_of_nonneg_right (row_sum (mem_Icc.mp hn).1)
      (sq_nonneg _)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun b hb => mul_le_of_le_one_left (sq_nonneg _) ?_
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr
      (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hb)))
  refine (sum_le_sum hp).trans ((divisor_switch X f (fun _ _ => sq_nonneg _)).trans ?_)
  have hbnd (b:ℕ) (hb:b ∈ Icc 1 X):
      (∑ n ∈ (Icc 1 X).filter (fun n => b ∣ n),f b n) ≤ ((b:ℝ)⁻¹)^2 * 2:=by
    have hb₀:0 < b:=(mem_Icc.mp hb).1
    have hsub:(Icc 1 X).filter (fun n => b ∣ n) ⊆ (Icc 1 X).image (fun j => b*j):=by
      intro n hn
      obtain ⟨hmem,j,rfl⟩:=mem_filter.mp hn
      obtain ⟨hl,hu⟩:=mem_Icc.mp hmem
      refine mem_image.mpr ⟨j,mem_Icc.mpr ⟨?_,(Nat.le_mul_of_pos_left j hb₀).trans hu⟩,rfl⟩
      exact Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hl; omega)
    refine (sum_le_sum_of_subset_of_nonneg (f:=f b) hsub (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [sum_image (by intro j _ k _ he; exact Nat.eq_of_mul_eq_mul_left hb₀ he)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (square_le_two X) (sq_nonneg _))
    rw [mul_sum]
    exact sum_le_sum fun j _ => by unfold f; rw [Nat.cast_mul,mul_inv,mul_pow]
  refine (sum_le_sum hbnd).trans ?_
  rw [← sum_mul]
  linarith only [square_le_two X]

theorem phi_sum (X:ℕ):
    (∑ n ∈ Icc 1 X,(n.totient:ℝ)⁻¹) ≤ 4 * level X:=by
  let f:=fun (b n:ℕ) => (b.totient:ℝ)⁻¹ * (n:ℝ)⁻¹
  have hp (n:ℕ) (hn:n ∈ Icc 1 X):(n.totient:ℝ)⁻¹ ≤ ∑ b ∈ n.divisors,f b n:=by
    have hn':(0:ℝ) < n:=Nat.cast_pos.mpr (mem_Icc.mp hn).1
    rw [show (n.totient:ℝ)⁻¹ = rowScale n * (n:ℝ)⁻¹ by rw [rowScale]; field_simp]
    unfold f
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (row_sum (mem_Icc.mp hn).1) (by positivity)
  refine (sum_le_sum hp).trans ((divisor_switch X f (fun _ _ => by unfold f; positivity)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (kernel_sum X) (level_pos X).le)
  rw [sum_mul]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨hl,hu⟩:=mem_Icc.mp hb
  unfold f
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ModelCount.sum_inv_multiples_le X b hl hu) (by positivity)

end BX.Fast.Scope
end
end

section
/- BXScopePrice. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section
namespace BX.Fast.Scope

variable {X n₀ d H u e q R b:ℕ}

def sqRows (R d u:ℕ):Finset ℕ:=
  ((modelDivisors R d).filter (fun q => u ∣ q)).filter Squarefree

lemma row_data (hq:q ∈ sqRows R d u):
    u ∣ q ∧ 0 < q ∧ q ≤ R ∧ u.Coprime (q / u) ∧ (d*u).Coprime (q/u):=by
  obtain ⟨hq',hs⟩:=mem_filter.mp hq
  obtain ⟨hm,hu⟩:=mem_filter.mp hq'
  obtain ⟨hp,hR,hc⟩:=mem_modelDivisors.mp hm
  have hs':Squarefree (u * (q/u)):=by rwa [Nat.mul_div_cancel' hu]
  have hco:=Nat.coprime_of_squarefree_mul hs'
  exact ⟨hu,hp,hR,hco,Nat.coprime_mul_iff_left.mpr
    ⟨hc.symm.coprime_dvd_right (Nat.div_dvd_of_dvd hu),hco⟩⟩

private lemma row_charge (hu:u ∈ modelDivisors R d) (hq:q ∈ sqRows R d u):
    rowScale d * ((u:ℝ) * |muR q / q.totient * muR (q/u)|) ≤
      rowScale (d*u) * ((q/u).totient:ℝ)⁻¹:=by
  have hd:0 ≤ rowScale d:=by unfold rowScale; positivity
  obtain ⟨hdiv,_,_,hco,_⟩:=row_data hq
  obtain ⟨_,_,hu'⟩:=mem_modelDivisors.mp hu
  have ht:q.totient = u.totient * (q/u).totient:=
    (congrArg Nat.totient (Nat.mul_div_cancel' hdiv).symm).trans (Nat.totient_mul hco)
  rw [abs_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient)]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul (div_le_div_of_nonneg_right (abs_muR_le_one q) (Nat.cast_nonneg q.totient))
      (abs_muR_le_one (q/u)) (abs_nonneg _) (by positivity)) (Nat.cast_nonneg _)) hd) ?_
  rw [ht,mul_one,rowScale,rowScale,Nat.totient_mul hu'.symm]
  simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv]
  exact le_of_eq (by ring)

private lemma row_inj (hd:0 < d) (hu:0 < u) (R:ℕ):
    Set.InjOn (fun z:ℕ × ℕ => z.1*(z.2/u))
      ((d*u).divisors ×ˢ sqRows R d u:Finset (ℕ × ℕ)):=by
  rintro ⟨b,q⟩ h ⟨b',q'⟩ h' (heq:b*(q/u)=b'*(q'/u))
  obtain ⟨hb,hq⟩:=mem_product.mp h
  obtain ⟨hb',hq'⟩:=mem_product.mp h'
  obtain ⟨huq,_,_,_,hc⟩:=row_data hq
  obtain ⟨huq',_,_,_,hc'⟩:=row_data hq'
  have hbb:b = b':=Nat.dvd_antisymm
    ((hc'.coprime_dvd_left (Nat.dvd_of_mem_divisors hb)).dvd_of_dvd_mul_right
      (heq ▸ dvd_mul_right b (q/u):b ∣ b'*(q'/u)))
    ((hc.coprime_dvd_left (Nat.dvd_of_mem_divisors hb')).dvd_of_dvd_mul_right
      (heq.symm ▸ dvd_mul_right b' (q'/u):b' ∣ b*(q/u)))
  subst b'
  have hk:=Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hb) (Nat.mul_pos hd hu)) heq
  have hqeq:=congrArg (fun t:ℕ => u*t) hk
  rw [Nat.mul_div_cancel' huq,Nat.mul_div_cancel' huq'] at hqeq
  exact Prod.ext rfl hqeq

private lemma row_subset (c:Frame X n₀ d H) (hu:0 < u):
    ((d*u).divisors ×ˢ sqRows (Nat.nthRoot 4 H) d u).image
      (fun z:ℕ × ℕ => z.1*(z.2/u)) ⊆ Icc 1 X:=by
  intro m hm
  obtain ⟨⟨b,q⟩,hz,rfl⟩:=mem_image.mp hm
  obtain ⟨hb,hq⟩:=mem_product.mp hz
  obtain ⟨huq,hq₀,hqR,_,_⟩:=row_data hq
  have hb':=Nat.dvd_of_mem_divisors hb
  have hb₀:=Nat.pos_of_mem_divisors hb
  have ht:0 < q / u:=Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd huq) hq₀
  refine mem_Icc.mpr ⟨Nat.mul_pos hb₀ ht,?_⟩
  calc
    b * (q/u) ≤ (d*u)*(q/u):=Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.mul_pos c.hd hu) hb')
    _ = d*q:=by rw [mul_assoc,Nat.mul_div_cancel' huq]
    _ ≤ X:=(Nat.mul_le_mul_left d (hqR.trans c.long_le.2.2.2)).trans c.long_le.1

theorem sharp_weight (c:Frame X n₀ d H)
    (hu:u ∈ modelDivisors (Nat.nthRoot 4 H) d):
    rowScale d * |progressionWeight (Nat.nthRoot 4 H) d u| ≤ 4 * level X:=by
  let R:=Nat.nthRoot 4 H
  let S:=sqRows R d u
  have hu₀:0 < u:=(mem_modelDivisors.mp hu).1
  have hd:0 ≤ rowScale d:=by unfold rowScale; positivity
  have hcut:progressionWeight R d u =
      (u:ℝ) * ∑ q ∈ S,muR q / q.totient * muR (q/u):=by
    unfold progressionWeight S sqRows
    rw [sum_filter_of_ne (p:=Squarefree) (fun q _ hz => by
      by_contra h
      exact hz (by simp [muR,ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]))]
  change rowScale d * |progressionWeight R d u| ≤ _
  rw [hcut,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (abs_sum_le_sum_abs _ S) (Nat.cast_nonneg _)) hd).trans ?_
  rw [mul_sum,mul_sum]
  refine (sum_le_sum fun q hq => row_charge hu hq).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_right (row_sum (Nat.mul_pos c.hd hu₀))
    (sum_nonneg fun _ _ => by positivity)).trans ?_
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg
    (f:=fun m:ℕ => (m.totient:ℝ)⁻¹) (row_subset c hu₀)
    (fun _ _ _ => by positivity)).trans (phi_sum X))
  rw [sum_image (row_inj c.hd hu₀ R),sum_product,sum_mul_sum]
  refine sum_le_sum fun b hb => sum_le_sum fun q hq => ?_
  have hc:=(row_data hq).2.2.2.2.coprime_dvd_left (Nat.dvd_of_mem_divisors hb)
  rw [Nat.totient_mul hc,Nat.cast_mul,mul_inv]

theorem sharp_coef (c:Frame X n₀ d H)
    (hu:u ∈ modelDivisors (Nat.nthRoot 4 H) d) (e:ℕ):
    |coef d H e u| ≤ 4 * level X:=by
  have hd:0 ≤ rowScale d:=by unfold rowScale; positivity
  rw [coef,abs_mul,abs_of_nonneg hd,abs_mul,mul_left_comm]
  exact (mul_le_of_le_one_left (mul_nonneg hd (abs_nonneg _)) (abs_muR_le_one e)).trans
    (sharp_weight c hu)

end BX.Fast.Scope
end
end

section
/- BXAbel. Only the results needed here are retained. -/
open Finset
open scoped Classical
noncomputable section
namespace BX.Fast

private lemma abel_ap_step (F:ℕ → ℝ) {i j:ℕ} (m n:ℕ) (hij:i ≤ j):
    ap F i (j + 1) m n =
      (if j + 1 ≡ n [MOD m] then F (j + 1) else 0) + ap F i j m n:=by
  have hs:Ioc i (j + 1) = insert (j + 1) (Ioc i j):=by
    ext k
    simp only [mem_Ioc,mem_insert]
    omega
  rw [ap,ap,sum_filter,sum_filter,hs,sum_insert (by simp)]

private lemma abel_log_mono:Monotone (fun k:ℕ => Real.log (k:ℝ)):=by
  intro i j hij
  obtain rfl | hi:=Nat.eq_zero_or_pos i
  · simpa using Real.log_natCast_nonneg j
  exact Real.log_le_log (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr hij)

private lemma abel_remainder {F:ℕ → ℝ} {X i j m n:ℕ} {K:ℝ}
    (hij:i ≤ j) (hj:j ≤ 2 * X)
    (h : ∀ y ≤ 2 * X, |ap F 0 y m n| ≤ K):
    |ap (fun k => F k * Real.log k) i j m n - ap F 0 j m n * Real.log j| ≤
      K * Real.log j:=by
  induction j,hij using Nat.le_induction with
  | base =>
    have h0:ap (fun k => F k * Real.log k) i i m n = 0:=by
      unfold ap
      apply sum_eq_zero
      intro k hk
      obtain ⟨hik,hki⟩:=mem_Ioc.mp (mem_filter.mp hk).1
      exact False.elim ((not_lt_of_ge hki) hik)
    rw [h0,zero_sub,abs_neg,abs_mul,abs_of_nonneg (Real.log_natCast_nonneg i)]
    exact mul_le_mul_of_nonneg_right (h i hj) (Real.log_natCast_nonneg i)
  | succ j hij ih =>
    have hj':j ≤ 2 * X:=by omega
    have hd:0 ≤ Real.log (↑(j + 1:ℕ)) - Real.log j:=
      sub_nonneg.mpr (abel_log_mono (Nat.le_succ j))
    have heq:
        ap (fun k => F k * Real.log k) i (j + 1) m n -
            ap F 0 (j + 1) m n * Real.log (↑(j + 1:ℕ)) =
          (ap (fun k => F k * Real.log k) i j m n - ap F 0 j m n * Real.log j) -
            ap F 0 j m n * (Real.log (↑(j + 1:ℕ)) - Real.log j):=by
      rw [abel_ap_step _ m n hij,abel_ap_step F m n (Nat.zero_le j)]
      split <;> ring
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hd]
    exact (add_le_add (ih hj') (mul_le_mul_of_nonneg_right (h j hj') hd)).trans
      (le_of_eq (by ring))

theorem ap_log_bound {F:ℕ → ℝ} {X i j m n:ℕ} {K:ℝ}
    (hX:3 ≤ X) (hij:i ≤ j) (hj:j ≤ 2 * X) (hK:0 ≤ K)
    (h : ∀ y ≤ 2 * X, |ap F 0 y m n| ≤ K):
    |ap (fun k => F k * Real.log k) i j m n| ≤ 4 * level X * K:=by
  have hl:Real.log j ≤ level X:=by
    refine (abel_log_mono hj).trans ?_
    change Real.log ((2 * X:ℕ):ℝ) ≤ level X
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num)
      (Nat.cast_ne_zero.mpr (by omega)),level]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hp : |ap F 0 j m n * Real.log j| ≤ K * Real.log j:=by
    rw [abs_mul,abs_of_nonneg (Real.log_natCast_nonneg j)]
    exact mul_le_mul_of_nonneg_right (h j hj) (Real.log_natCast_nonneg j)
  have hrem:=abel_remainder hij hj h
  have hadd:=(abs_add_le _ _).trans (add_le_add hrem hp)
  rw [sub_add_cancel] at hadd
  refine hadd.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left hl hK,mul_nonneg hK (level_pos X).le]

end BX.Fast
end
end

section
/- BXGramRank. Only the results needed here are retained. -/
/-
SPDX-License-Identifier: Apache-2.0
Uses the Ramanujan and harmonic estimates as in BXGramTail.
Goldbach.ProgressionAuxSingular, Copyright 2026 the Goldbach Frontier authors.
Goldbach.ModelCount.ram and sum_inv_multiples_le in
Conjectures.Cuts.Taskd7633dd858178f9bdbc49612, Andrew D. Droll and contributors.
Copyright 2026 the authors of goldbach-frontier.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

open Finset Goldbach Goldbach.Progression
open scoped Classical
noncomputable section

namespace BX.Fast.Gram
variable {X R Y d n q:ℕ}

private lemma rank_ram (hn:0 < n) (hs:Squarefree q):
    |ModelCount.ram q n| ≤
      ∑ u ∈ (n.divisors.filter Squarefree).filter (fun u => u ∣ q),(u:ℝ):=by
  have hset:q.divisors.filter (fun u => u ∣ n) =
      (n.divisors.filter Squarefree).filter (fun u => u ∣ q):=by
    ext u
    simp only [mem_filter,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨⟨h.2,hn.ne'⟩,hs.squarefree_of_dvd h.1.1⟩,h.1.1⟩,
      fun h => ⟨⟨h.2,hs.ne_zero⟩,h.1.1.1⟩⟩
  change |∑ x ∈ q.divisorsAntidiagonal,
    muR x.1 * (if x.2 ∣ n then (x.2:ℝ) else 0)| ≤ _
  rw [Nat.sum_divisorsAntidiagonal' (fun v u => muR v * (if u ∣ n then (u:ℝ) else 0)),
    ← hset,sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  by_cases h:u ∣ n
  · rw [ite_eq_left h,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) u)]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (abs_muR_le_one _)
  · simp [h]

private lemma rank_term (hR:R ≤ X) (hq:q ∈ modelDivisors R d \ modelDivisors Y d)
    (hn:0 < n):
    |(muR q / (q.totient:ℝ))^2 * ModelCount.ram q n| ≤
      9 * level X ^ 2 * ∑ u ∈ n.divisors.filter Squarefree,
        if u ∣ q then ((max Y u:ℕ):ℝ)⁻¹ * ((u:ℝ)*(q:ℝ)⁻¹) else 0:=by
  obtain ⟨hqr,hqy⟩:=mem_sdiff.mp hq
  obtain ⟨hp,hr,hc⟩:=mem_modelDivisors.mp hqr
  have hq0:0 < q:=hp
  have hy:Y < q:=lt_of_not_ge fun h => hqy (mem_modelDivisors.mpr ⟨hp,h,hc⟩)
  rw [← sum_filter]
  by_cases hs:Squarefree q
  · have ht : |muR q / (q.totient:ℝ)| ≤ 3 * level X * (q:ℝ)⁻¹:=by
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q.totient)]
      refine (div_le_div_of_nonneg_right (abs_muR_le_one q) (Nat.cast_nonneg _)).trans ?_
      rw [one_div]
      exact inv_le hq0 (hr.trans hR)
    rw [abs_mul,abs_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht 2) (rank_ram hn hs)
      (abs_nonneg _) (sq_nonneg _)).trans ?_
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun u hu => ?_
    obtain ⟨hu',hud⟩:=mem_filter.mp hu
    have hp':=Nat.pos_of_mem_divisors (mem_filter.mp hu').1
    have hmu:max Y u ≤ q:=max_le hy.le (Nat.le_of_dvd hq0 hud)
    have hv:(q:ℝ)⁻¹ ≤ ((max Y u:ℕ):ℝ)⁻¹:=
      inv_anti₀ (Nat.cast_pos.mpr (hp'.trans_le (le_max_right _ _))) (Nat.cast_le.mpr hmu)
    calc
      _ = 9 * level X ^ 2 * ((q:ℝ)⁻¹ * ((u:ℝ)*(q:ℝ)⁻¹)):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv
        (by positivity)) (by positivity)
  · have h0:muR q = 0:=by simp [muR,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]
    rw [h0,zero_div,zero_pow (by decide:(2:ℕ) ≠ 0),zero_mul,abs_zero]
    positivity

private lemma rank_multiples {S:Finset ℕ} (hS:S ⊆ Icc 1 X) {u:ℕ} (hu:0 < u):
    (∑ q ∈ S,if u ∣ q then ((max Y u:ℕ):ℝ)⁻¹ * ((u:ℝ)*(q:ℝ)⁻¹) else 0) ≤
      level X * ((max Y u:ℕ):ℝ)⁻¹:=by
  rw [← sum_filter,← mul_sum,← mul_sum,mul_comm (level X)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hx:u ≤ X
  · have hsub:S.filter (fun q => u ∣ q) ⊆ (Icc 1 X).filter (fun q => u ∣ q):=
      filter_subset_filter _ hS
    have hsum:(∑ q ∈ S.filter (fun q => u ∣ q),(q:ℝ)⁻¹) ≤ (u:ℝ)⁻¹ * level X:=
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
        (ModelCount.sum_inv_multiples_le X u hu hx)
    refine (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)).trans_eq ?_
    rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
  · have he:S.filter (fun q => u ∣ q) = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq => ?_
      obtain ⟨hs,hdiv⟩:=mem_filter.mp hq
      obtain ⟨hp,hxq⟩:=mem_Icc.mp (hS hs)
      exact hx ((Nat.le_of_dvd hp hdiv).trans hxq)
    rw [he,sum_empty,mul_zero]
    exact (level_pos X).le

/-- Retain the squarefree common divisors, including those larger than the cutoff. -/
theorem rank_sf_tail (hR:R ≤ X) (hY:Y ≤ R) (hn:0 < n):
    |progressionSingular R d n - progressionSingular Y d n| ≤
      9 * level X ^ 3 * ∑ a ∈ n.divisors.filter Squarefree,((max Y a:ℕ):ℝ)⁻¹:=by
  have hsub:modelDivisors Y d ⊆ modelDivisors R d:=by
    intro q hq
    obtain ⟨hp,hy,hc⟩:=mem_modelDivisors.mp hq
    exact mem_modelDivisors.mpr ⟨hp,hy.trans hY,hc⟩
  have hS:modelDivisors R d \ modelDivisors Y d ⊆ Icc 1 X:=by
    intro q hq
    obtain ⟨hp,hr,_⟩:=mem_modelDivisors.mp (mem_sdiff.mp hq).1
    exact mem_Icc.mpr ⟨hp,hr.trans hR⟩
  unfold progressionSingular
  rw [← sum_sdiff_eq_sub hsub]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun q hq => rank_term (d:=d) (Y:=Y) hR hq hn).trans ?_)
  rw [← mul_sum,sum_comm (s:=modelDivisors R d \ modelDivisors Y d)]
  have h:=sum_le_sum (s:=n.divisors.filter Squarefree)
    (fun u hu => rank_multiples (Y:=Y) hS (Nat.pos_of_mem_divisors (mem_filter.mp hu).1))
  rw [← mul_sum] at h
  exact (mul_le_mul_of_nonneg_left h (by positivity:0 ≤ 9 * level X ^ 2)).trans_eq (by ring)

end BX.Fast.Gram
end
end

section
/- BXGramRankPower. Only the results needed here are retained. -/
open Finset Filter Goldbach Goldbach.Progression
open scoped Classical
noncomputable section

namespace BX.Fast.Gram
variable {X n Y:ℕ} {L η:ℝ}

private lemma rank_prod (hn:0 < n) (s:ℝ):
    (∑ u ∈ n.divisors.filter Squarefree,(u:ℝ) ^ s) =
      ∏ p ∈ n.primeFactors,(1 + (p:ℝ)^s):=by
  rw [Nat.sum_divisors_filter_squarefree hn.ne',Nat.factors_eq,prod_one_add]
  refine sum_congr rfl fun t _ => ?_
  rw [Finset.prod_val,Nat.cast_prod,
    Real.finsetProd_rpow t (fun p => (p:ℝ)) (fun _ _ => Nat.cast_nonneg _) s]
  rfl

private lemma inverse_weight (hη:0 ≤ η) (hη':η ≤ 1) {u:ℕ} (hu:0 < u):
    (Y:ℝ)^η * ((max Y u:ℕ):ℝ)⁻¹ ≤ (u:ℝ)^(η-1):=by
  have hp:0 < (u:ℝ):=Nat.cast_pos.mpr hu
  rcases le_total Y u with h|h
  · rw [max_eq_right h,Real.rpow_sub_one hp.ne',div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg Y) (Nat.cast_le.mpr h) hη) (by positivity)
  · rw [max_eq_left h, ← div_eq_mul_inv,
      ← Real.rpow_sub_one (Nat.cast_ne_zero.mpr (hu.trans_le h).ne')]
    exact Real.rpow_le_rpow_of_nonpos hp (Nat.cast_le.mpr h) (sub_nonpos.mpr hη')

theorem rankin_finite (hn:0 < n) (Y:ℕ) (hη:0 ≤ η) (hη':η ≤ 1):
    (Y:ℝ)^η * (∑ u ∈ n.divisors.filter Squarefree,((max Y u:ℕ):ℝ)⁻¹) ≤
      ∏ p ∈ n.primeFactors,(1 + (p:ℝ)^(η-1)):=by
  rw [← rank_prod hn,mul_sum]
  exact sum_le_sum fun _ hu => inverse_weight hη hη'
    (Nat.pos_of_mem_divisors (mem_filter.mp hu).1)

private lemma rank_factor {p:ℕ} (hp:p.Prime)
    (hL:0 < L) (hη:0 ≤ η) (hη':η ≤ 1) (hpow:L ^ η ≤ 8):
    1 + (p:ℝ)^(η-1) ≤ ((1 - (p:ℝ)⁻¹)⁻¹)^8 * Real.exp (8/L):=by
  have hp':(2:ℝ) ≤ p:=by exact_mod_cast hp.two_le
  have hp₀:(0:ℝ) < p:=by linarith
  have hv:(p:ℝ)⁻¹ ≤ (2:ℝ)⁻¹:=inv_anti₀ (by norm_num) hp'
  have hv₀:(0:ℝ) ≤ (p:ℝ)⁻¹:=by positivity
  have hw:0 < 1 - (p:ℝ)⁻¹:=by linarith
  have hf:1 + (p:ℝ)⁻¹ ≤ (1 - (p:ℝ)⁻¹)⁻¹:=by
    rw [← one_div (1 - (p:ℝ)⁻¹),le_div_iff₀ hw]
    nlinarith only [sq_nonneg ((p:ℝ)⁻¹)]
  rcases le_total (p:ℝ) L with h|h
  · have hlocal:=(Real.rpow_le_rpow hp₀.le h hη).trans hpow
    have hu:(p:ℝ)^(η-1) ≤ 8 * (p:ℝ)⁻¹:=by
      rw [Real.rpow_sub_one hp₀.ne',div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hlocal hv₀
    have hstep:=one_add_mul_le_pow (by linarith : -2 ≤ (p:ℝ)⁻¹) 8
    norm_num only [Nat.cast_ofNat] at hstep
    exact ((add_le_add_right hu 1).trans hstep).trans
      ((pow_le_pow_left₀ (by positivity) hf 8).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))))
  · have hu:(p:ℝ)^(η-1) ≤ 8/L:=by
      refine (Real.rpow_le_rpow_of_nonpos hL h (sub_nonpos.mpr hη')).trans ?_
      rw [Real.rpow_sub_one hL.ne']
      exact div_le_div_of_nonneg_right hpow hL.le
    have hb:1 ≤ ((1 - (p:ℝ)⁻¹)⁻¹)^8:=
      one_le_pow₀ ((le_add_of_nonneg_right hv₀).trans hf)
    refine le_trans ?_ (le_mul_of_one_le_left (Real.exp_pos _).le hb)
    linarith only [hu,Real.add_one_le_exp (8/L)]

private lemma rank_count (hn:0 < n) (hnX:n ≤ 2*X):
    (n.primeFactors.card:ℝ) ≤ 2 * level X:=by
  have hx:(0:ℝ) < X:=Nat.cast_pos.mpr (by omega)
  have hp:(2:ℕ)^n.primeFactors.card ≤ 2*X:=by
    calc
      _ = ∏ _ ∈ n.primeFactors,(2:ℕ):=(prod_const _).symm
      _ ≤ ∏ p ∈ n.primeFactors,p:=prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
      _ ≤ _:=(Nat.le_of_dvd hn n.prod_primeFactors_dvd).trans hnX
  have hlog:=Real.log_le_log (by positivity:0 < (2:ℝ)^n.primeFactors.card)
    (show (2:ℝ)^n.primeFactors.card ≤ 2*X by exact_mod_cast hp)
  rw [Real.log_pow,Real.log_mul (by norm_num) hx.ne'] at hlog
  have hlow:(1:ℝ)/2 ≤ Real.log 2:=by linarith only [Real.log_two_gt_d9]
  unfold level
  linarith only [hlog,Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2),
    mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α:=ℝ) n.primeFactors.card)]

private lemma rank_row (hn:0 < n) (hnX:n ≤ 2*X):
    rowScale n ≤ 6 * level X:=by
  have hx:(0:ℝ) < X:=Nat.cast_pos.mpr (by omega)
  refine (row_le hn hnX).trans ?_
  unfold level
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hx.ne']
  linarith only [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2),
    Real.log_natCast_nonneg X]

theorem rankin_product (hn:0 < n) (hnX:n ≤ 2*X)
    (hη:0 ≤ η) (hη':η ≤ 1) (hpow:(level X)^η ≤ 8):
    (∏ p ∈ n.primeFactors,(1 + (p:ℝ)^(η-1))) ≤
      (6 * level X)^8 * Real.exp 16:=by
  have hl:=level_pos X
  refine (prod_le_prod₀ (fun _ _ => by positivity)
    (fun p hp => rank_factor (Nat.prime_of_mem_primeFactors hp) hl hη hη' hpow)).trans ?_
  rw [prod_mul_distrib,prod_pow, ← dprod hn,prod_const, ← Real.exp_nat_mul]
  have hr:0 ≤ rowScale n:=by unfold rowScale; positivity
  refine mul_le_mul (pow_le_pow_left₀ hr (rank_row hn hnX) 8)
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
  rw [← mul_div_assoc,div_le_iff₀ hl]
  linarith only [rank_count hn hnX]

variable {R d:ℕ}

theorem rankin_scaled (hR:R ≤ X) (hY:Y ≤ R) (hn:0 < n) (hnX:n ≤ 2*X)
    (hη:0 ≤ η) (hη':η ≤ 1) (hpow:(level X)^η ≤ 8):
    (Y:ℝ)^η * |progressionSingular R d n - progressionSingular Y d n| ≤
      9 * 6^8 * Real.exp 16 * level X^11:=by
  have hl:=level_pos X
  have hs:=(rankin_finite hn Y hη hη').trans (rankin_product hn hnX hη hη' hpow)
  refine (mul_le_mul_of_nonneg_left (rank_sf_tail (d:=d) hR hY hn)
    (Real.rpow_nonneg (Nat.cast_nonneg Y) η)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hs (by positivity:0 ≤ 9 * level X ^ 3)).trans_eq (by ring)

private lemma eta_data (hL:0 < L) (hl:2 ≤ Real.log L):
    0 ≤ 2 / Real.log L ∧ 2 / Real.log L ≤ 1 ∧ L ^ (2 / Real.log L) ≤ 8:=by
  have hp:0 < Real.log L:=by linarith only [hl]
  refine ⟨by positivity,(div_le_one hp).mpr hl,?_⟩
  rw [Real.rpow_def_of_pos hL,mul_div_cancel₀ _ hp.ne',
    show (2:ℝ) = 1 + 1 by norm_num,Real.exp_add]
  nlinarith only [Real.exp_one_lt_d9,Real.exp_pos 1]

private lemma scale_cut (k:ℕ) (hL:0 < L) (hl:2 ≤ Real.log L)
    (hY:Real.exp ((((k:ℝ)+12)/2)*(Real.log L)^2) ≤ Y):
    L^(k+12) ≤ (Y:ℝ) ^ (2 / Real.log L):=by
  have hp:0 < Real.log L:=by linarith only [hl]
  refine le_trans ?_ (Real.rpow_le_rpow (Real.exp_pos _).le hY
    (by positivity:0 ≤ 2 / Real.log L))
  rw [← Real.exp_mul,← Real.rpow_natCast,Real.rpow_def_of_pos hL]
  have hcast:((k+12:ℕ):ℝ) = (k:ℝ)+12:=by norm_cast
  rw [hcast]
  exact le_of_eq (congrArg Real.exp (by field_simp))

/-- The cutoff grows more slowly than every positive power of the ambient scale. -/
theorem rank_small (k:ℕ):
    ∀ᶠ X:ℕ in atTop, ∀ R Y d n:ℕ,
      R ≤ X → Y ≤ R →
      (Y = R ∨ Real.exp ((((k:ℝ)+12)/2)*(Real.log (level X))^2) ≤ Y) →
      0 < n → n ≤ 2*X →
      level X ^ k * |progressionSingular R d n - progressionSingular Y d n| ≤ 1:=by
  have ht:Tendsto level atTop atTop:=by
    have hlog:Tendsto (fun X:ℕ => Real.log X) atTop atTop:=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono (fun X => le_add_of_nonneg_left zero_le_one) hlog
  filter_upwards [ht.eventually_ge_atTop (9 * 6^8 * Real.exp 16),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 2] with X hm hl
  intro R Y d n hR hY hcut hn hnX
  rcases hcut with rfl|hcut
  · simp
  have hL:=level_pos X
  obtain ⟨hη,hη',hpow⟩:=eta_data hL hl
  have hy:0 < (Y:ℝ):=lt_of_lt_of_le (Real.exp_pos _) hcut
  have hy':=Real.rpow_pos_of_pos hy (2 / Real.log (level X))
  apply le_of_mul_le_mul_left _ hy'
  rw [mul_one,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left
    (rankin_scaled (d:=d) hR hY hn hnX hη hη' hpow) (pow_nonneg hL.le k)).trans ?_
  calc
    _ ≤ level X ^ k * (level X * level X^11):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity)
    _ = level X ^ (k+12):=by rw [pow_add]; ring
    _ ≤ _:=scale_cut k hL hl hcut

end BX.Fast.Gram
end
end

section
/- BXGramRankFar. Only the results needed here are retained. -/
open Finset Filter
open scoped Classical
noncomputable section

namespace BX.Fast.Gram

def cutoffRank (X:ℕ):ℝ:=Real.exp (10 * (Real.log (level X))^2)

private lemma far_weight (X d:ℕ):
    (∑ e ∈ d.divisors.filter (fun e:ℕ => Squarefree e ∧ cutoffRank X < (e:ℝ)),(e:ℝ)⁻¹) ≤
      ∑ e ∈ d.divisors.filter Squarefree,((max ⌈cutoffRank X⌉₊ e:ℕ):ℝ)⁻¹:=by
  let S:Finset ℕ:=d.divisors.filter (fun e:ℕ => Squarefree e ∧ cutoffRank X < (e:ℝ))
  have hsub:S ⊆ d.divisors.filter Squarefree:=by
    intro e he
    obtain ⟨h,h',_⟩:=mem_filter.mp he
    exact mem_filter.mpr ⟨h,h'⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  refine le_of_eq (sum_congr rfl fun e he => ?_)
  have hem : ⌈cutoffRank X⌉₊ ≤ e:=Nat.ceil_le.mpr (mem_filter.mp he).2.2.le
  rw [max_eq_right hem]

theorem far_divisor:
    ∀ᶠ X:ℕ in atTop, ∀ d:ℕ,0 < d → d ≤ X →
      level X ^ 8 *
        (∑ e ∈ d.divisors.filter (fun e:ℕ => Squarefree e ∧ cutoffRank X < (e:ℝ)),(e:ℝ)⁻¹) ≤ 1:=by
  have ht:Tendsto level atTop atTop:=by
    have hlog:Tendsto (fun X:ℕ => Real.log X) atTop atTop:=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono (fun X => le_add_of_nonneg_left zero_le_one) hlog
  filter_upwards [ht.eventually_ge_atTop (6^8 * Real.exp 16),
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 2] with X hm hl
  intro d hd hX
  have hL:=level_pos X
  change 2 ≤ Real.log (level X) at hl
  have hp:0 < Real.log (level X):=by linarith only [hl]
  let η:=2 / Real.log (level X)
  have hn:0 ≤ η:=by unfold η; positivity
  have hu:η ≤ 1:=(div_le_one hp).mpr hl
  have hw:level X ^ η ≤ 8:=by
    unfold η
    rw [Real.rpow_def_of_pos hL,mul_div_cancel₀ _ hp.ne',
      show (2:ℝ) = 1 + 1 by norm_num,Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9,Real.exp_pos 1]
  have hc:level X ^ 20 ≤ (⌈cutoffRank X⌉₊:ℝ) ^ η:=by
    refine le_trans ?_ (Real.rpow_le_rpow (Real.exp_pos _).le (Nat.le_ceil (cutoffRank X)) hn)
    unfold η
    rw [← Real.exp_mul, ← Real.rpow_natCast,Real.rpow_def_of_pos hL]
    norm_num
    apply le_of_eq
    field_simp <;> ring
  have hsum:=(mul_le_mul_of_nonneg_left (far_weight X d)
    (Real.rpow_nonneg (Nat.cast_nonneg ⌈cutoffRank X⌉₊) η)).trans
    ((rankin_finite hd ⌈cutoffRank X⌉₊ hn hu).trans
      (rankin_product hd (by omega:d ≤ 2*X) hn hu hw))
  apply le_of_mul_le_mul_left _ (lt_of_lt_of_le (pow_pos hL 20) hc)
  rw [mul_one,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hsum (pow_nonneg hL.le 8)).trans ?_
  calc
    _ = (6^8 * Real.exp 16) * level X ^ 16:=by ring
    _ ≤ level X * level X ^ 16:=mul_le_mul_of_nonneg_right hm (by positivity)
    _ = level X ^ 17:=by ring
    _ ≤ level X ^ 20:=pow_le_pow_right₀ (level_one X) (by decide:17 ≤ 20)
    _ ≤ _:=hc

end BX.Fast.Gram
end
end

section
/- BXGramSlow. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression Filter
open scoped Classical
noncomputable section
namespace BX.Fast.Gram
open BX.Fast.Scope

variable {X n₀ d H J n:ℕ} {K:ℝ}

def rankCut (X H:ℕ):ℕ:=min (Nat.nthRoot 4 H) ⌈cutoffRank X⌉₊

def rankPool (X:ℕ):Finset ℕ:=
  (Icc 1 ⌊2 * cutoffRank X ^ 2⌋₊).filter (fun m => Squarefree m ∧ ¬ 2 ∣ m)

def rankBV:Prop:=
  ∀ᶠ X:ℕ in atTop, ∀ n:ℕ,X ≤ n → n ≤ 2 * X → Even n →
    ∃ E:ℕ → ℝ,32000 * level X ^ 2 *
      (∑ m ∈ (rankPool X).filter (fun m => n.Coprime m),E m) ≤ 11 * X ∧
    ∀ m ∈ rankPool X,n.Coprime m → ∀ y ≤ 2*X, |ap centered 0 y m n| ≤ E m

namespace Slow

private def near (X d:ℕ):Finset ℕ:=
  (front d X).filter (fun e:ℕ => (e:ℝ) ≤ cutoffRank X)
private def away (X d:ℕ):Finset ℕ:=
  (front d X).filter (fun e:ℕ => ¬ (e:ℝ) ≤ cutoffRank X)

private def labels (X d J n:ℕ):=
  (((near X d) ×ˢ modelDivisors (Nat.nthRoot 4 J) d).image key).filter
    (fun m => Squarefree m ∧ n.Coprime m)

private lemma labels_sum (cj:Frame X n₀ d J) (n:ℕ) (F:ℕ → ℝ):
    (∑ e ∈ near X d, ∑ u ∈ modelDivisors (Nat.nthRoot 4 J) d,
      if Squarefree (e*u) ∧ n.Coprime (e*u) then F (e*u) else 0) =
      ∑ m ∈ labels X d J n,F m:=by
  have hs:near X d ×ˢ modelDivisors (Nat.nthRoot 4 J) d ⊆ pairs X d J:=
    fun _ h => mem_product.mpr ⟨(mem_filter.mp (mem_product.mp h).1).1,(mem_product.mp h).2⟩
  have hi:Set.InjOn key (↑(near X d ×ˢ modelDivisors (Nat.nthRoot 4 J) d):Set (ℕ × ℕ)):=
    (key_injective cj).mono hs
  rw [labels,sum_filter,sum_image hi,sum_product]
  rfl

private lemma labels_subset (cj:Frame X n₀ d J) (he:Even n)
    (hJ:(Nat.nthRoot 4 J:ℝ) ≤ 2 * cutoffRank X):
    labels X d J n ⊆ (rankPool X).filter (fun m => n.Coprime m):=by
  intro m hm
  obtain ⟨hi,hs,hn⟩:=mem_filter.mp hm
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,hs,
    Nat.prime_two.coprime_iff_not_dvd.mp (hn.coprime_dvd_left (even_iff_two_dvd.mp he))⟩,hn⟩
  obtain ⟨⟨e,u⟩,hz,rfl⟩:=mem_image.mp hi
  obtain ⟨het,hu⟩:=mem_product.mp hz
  obtain ⟨hef,her⟩:=mem_filter.mp het
  have hp:=(mem_Icc.mp (front_modulus cj hef hu)).1
  refine mem_Icc.mpr ⟨hp,Nat.le_floor ?_⟩
  change ((e*u:ℕ):ℝ) ≤ _
  rw [Nat.cast_mul]
  exact (mul_le_mul her ((Nat.cast_le.mpr (mem_modelDivisors.mp hu).2.1).trans hJ)
    (Nat.cast_nonneg _) ((Nat.cast_nonneg e).trans her)).trans_eq (by ring)

private def spend (X n₀ d H n:ℕ):ℝ:=
  ∑ m ∈ (rankPool X).filter (fun m => n.Coprime m),
    |ap (fun k => centered k * Real.log k) (midI X d H) (topI X n₀) m n|

private lemma cost (h:rankBV):
    ∀ᶠ X:ℕ in atTop, ∀ n₀ d H:ℕ,Frame X n₀ d H →
      ∀ j:ℕ,n₀+d*j ≤ 2*X → Even (n₀+d*j) →
        8000 * level X * spend X n₀ d H (n₀+d*j) ≤ 11 * X:=by
  filter_upwards [h] with X hx
  intro n₀ d H c j hn he
  let n:=n₀+d*j
  obtain ⟨E,hcost,hap⟩:=hx n (le_trans c.hx (Nat.le_add_right _ _)) hn he
  obtain ⟨_,_,hmid,htop⟩:=c.edges
  have hl:=level_pos X
  have hc:spend X n₀ d H n ≤ 4 * level X *
      ∑ m ∈ (rankPool X).filter (fun m => n.Coprime m),E m:=by
    unfold spend
    rw [mul_sum]
    refine sum_le_sum fun m hm => ?_
    obtain ⟨hm',hcop⟩:=mem_filter.mp hm
    have hbound:=hap m hm' hcop
    exact ap_log_bound (by have:=c.large; omega) hmid (htop.le.trans c.hy)
      ((abs_nonneg _).trans (hbound 0 (Nat.zero_le _))) hbound
  change 8000 * level X * spend X n₀ d H n ≤ 11 * X
  linarith only [hcost,mul_le_mul_of_nonneg_left hc hl.le]

private lemma signal_bound (cj:Frame X n₀ d J) (he:Even n)
    (hJ:(Nat.nthRoot 4 J:ℝ) ≤ 2 * cutoffRank X):
    |agg d J (near X d) (signal X n₀ d H n)| ≤ 4 * level X * spend X n₀ d H n:=by
  have hl:=level_pos X
  have hs:=labels_subset cj he hJ
  unfold spend
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => abs_nonneg _) (by positivity))
  rw [agg, ← labels_sum cj n,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
  rw [signal,abs_mul]
  by_cases h:Squarefree (e*u) ∧ n.Coprime (e*u)
  · rw [ite_eq_left h,ite_eq_left h]
    exact mul_le_mul_of_nonneg_right (sharp_coef cj hu e) (abs_nonneg _)
  · rw [ite_eq_right h,ite_eq_right h,abs_zero,mul_zero,mul_zero]

private lemma coef_crude (cj:Frame X n₀ d J) (e:ℕ) {u:ℕ}
    (hu:u ∈ modelDivisors (Nat.nthRoot 4 J) d):
    |coef d J e u| ≤ 9 * level X^3:=
  (coef_three cj e hu).trans (by
    linarith only [mul_nonneg (sq_nonneg (level X))
      (show 0 ≤ 9 * level X - 3 by linarith only [level_one X])])

/-- Price arbitrary rows by nonnegative sums on the original larger divisor range. -/
private lemma agg_bound (cj:Frame X n₀ d J) (hJ:J ≤ H) (S:Finset ℕ) (f:ℕ → ℝ):
    |agg d J S f| ≤ 9 * level X^3 * (∑ e ∈ S,
      ∑ u ∈ modelDivisors (Nat.nthRoot 4 H) d, |f (e*u)|):=by
  have hl:=level_pos X
  have hroot:Nat.nthRoot 4 J ≤ Nat.nthRoot 4 H:=
    (Nat.le_nthRoot_iff (by decide:4 ≠ 0)).mpr
      ((Nat.pow_nthRoot_le (Or.inl (by decide:4 ≠ 0))).trans hJ)
  have hs:modelDivisors (Nat.nthRoot 4 J) d ⊆ modelDivisors (Nat.nthRoot 4 H) d:=by
    intro u hu
    obtain ⟨hp,hr,hc⟩:=mem_modelDivisors.mp hu
    exact mem_modelDivisors.mpr ⟨hp,hr.trans hroot,hc⟩
  rw [agg,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => abs_nonneg _) (by positivity))
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (coef_crude cj e hu) (abs_nonneg _)

/-- All nonsquarefree rows vanish before their cost is summed. -/
private lemma away_bound (c:Frame X n₀ d H) (cj:Frame X n₀ d J)
    (hJ:J ≤ H) (hn:n ≤ 2*X) (hL:1000 ≤ level X)
    (hfar:level X ^ 8 *
      (∑ e ∈ d.divisors.filter (fun e:ℕ => Squarefree e ∧ cutoffRank X < (e:ℝ)),(e:ℝ)⁻¹) ≤ 1):
    |agg d J (away X d) (delta (weight X n₀ d H) (budget X n₀ d H) n)| ≤ (X:ℝ)/2000:=by
  let f:=delta (weight X n₀ d H) (budget X n₀ d H) n
  let S:Finset ℕ:=(away X d).filter Squarefree
  let T:Finset ℕ:=d.divisors.filter (fun e:ℕ => Squarefree e ∧ cutoffRank X < (e:ℝ))
  have h0:=level_pos X
  have hs:S ⊆ T:=by
    intro e he
    obtain ⟨hh,hq⟩:=mem_filter.mp he
    obtain ⟨he',hlt⟩:=mem_filter.mp hh
    exact mem_filter.mpr ⟨(mem_filter.mp he').1,hq,lt_of_not_ge hlt⟩
  have hcut:agg d J (away X d) f = agg d J S f:=by
    symm
    unfold agg
    refine sum_subset (filter_subset _ _) ?_
    intro e he he'
    have hsf : ¬Squarefree e:=fun h => he' (mem_filter.mpr ⟨he,h⟩)
    refine sum_eq_zero fun u hu => ?_
    have hne : ¬Squarefree (e*u):=fun h => hsf (h.squarefree_of_dvd (dvd_mul_right e u))
    rw [coef_zero (mem_filter.mp (mem_filter.mp he).1).1 hu hne,zero_mul]
  have hsum:(∑ e ∈ S, ∑ u ∈ modelDivisors (Nat.nthRoot 4 H) d, |f (e*u)|) ≤
      7 * (X:ℝ) * level X^2 * ∑ e ∈ T,(e:ℝ)⁻¹:=by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity)
    exact sum_le_sum fun e he => price_row c hn (mem_filter.mp (hs he)).1
  change |agg d J (away X d) f| ≤ _
  rw [hcut]
  apply le_of_mul_le_mul_left _ (pow_pos h0 3)
  calc
    _ ≤ level X^3 * (9 * level X^3 * (7 * (X:ℝ) * level X^2 * ∑ e ∈ T,(e:ℝ)⁻¹)):=
      mul_le_mul_of_nonneg_left ((agg_bound cj hJ S f).trans
        (mul_le_mul_of_nonneg_left hsum (by positivity))) (by positivity)
    _ = 63 * (X:ℝ) * (level X^8 * ∑ e ∈ T,(e:ℝ)⁻¹):=by ring
    _ ≤ 63 * X:=mul_le_of_le_one_right (by positivity) hfar
    _ ≤ level X^3 * ((X:ℝ)/2000):=by
      have hpow:(126000:ℝ) ≤ level X^3:=
        le_trans (by norm_num:(126000:ℝ) ≤ 1000^3) (pow_le_pow_left₀ (by norm_num) hL 3)
      linarith only [mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg (α:=ℝ) X)]

private lemma tiny_bound (c:Frame X n₀ d H) (cj:Frame X n₀ d J)
    (hn:n₀ ≤ n) (hK:0 < K) (hr:regular K):
    |agg d J (near X d) (delta (weight X n₀ d H) (budget X n₀ d H) n) -
      agg d J (near X d) (signal X n₀ d H n) / 11| ≤
        9 * level X^3 * ((moduli X).card * trivialCost X K):=by
  have hk:near X d ⊆ front d X:=filter_subset _ _
  have hL:=level_pos X
  have hp:0 ≤ trivialCost X K:=by unfold trivialCost; positivity
  have hc:=front_le cj (fun _ => trivialCost X K) (fun _ => hp)
  rw [sum_const (s:=moduli X),nsmul_eq_mul] at hc
  have hh:(∑ _e ∈ near X d, ∑ _u ∈ modelDivisors (Nat.nthRoot 4 J) d,trivialCost X K) ≤
      ((moduli X).card:ℝ) * trivialCost X K:=
    le_trans (sum_le_sum_of_subset_of_nonneg hk fun _ _ _ => sum_nonneg fun _ _ => hp) hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity:0 ≤ 9 * level X^3))
  rw [agg,agg,sum_div, ← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e he => ?_)
  rw [sum_div, ← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
  by_cases hs:Squarefree (e*u)
  · rw [mul_div_assoc, ← mul_sub,abs_mul]
    exact mul_le_mul (coef_crude cj e hu) (remaining c hn hK hr (front_modulus cj (hk he) hu) hs)
      (abs_nonneg _) (by positivity)
  · rw [coef_zero (mem_filter.mp (hk he)).1 hu hs,zero_mul,zero_mul,zero_div,sub_zero,abs_zero]
    positivity

private lemma split_error (cj:Frame X n₀ d J) (f:ℕ → ℝ) (A:ℝ) (n:ℕ):
    conv (model d J) f n - A * (factor n d * progressionSingular (Nat.nthRoot 4 J) d n) =
      agg d J (near X d) (delta f A n) + agg d J (away X d) (delta f A n) +
      agg d J (rest d X) (delta f A n):=by
  rw [error_eq cj]
  unfold agg near away
  rw [sum_filter_add_sum_filter_not]

private lemma large : ∀ᶠ X:ℕ in atTop,1000 ≤ level X:=by
  have hlog:Tendsto (fun X:ℕ => Real.log X) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht:Tendsto level atTop atTop:=
    tendsto_atTop_mono (fun X => le_add_of_nonneg_left zero_le_one) hlog
  exact ht.eventually_ge_atTop 1000

end Slow
open Slow

theorem rank_low (h:rankBV):
    ∀ᶠ X:ℕ in atTop, ∀ n₀ d H:ℕ,Frame X n₀ d H → 2 ≤ Nat.nthRoot 4 H →
      modelFloor X n₀ d H (rowModel (rankCut X H) d):=by
  obtain ⟨K,hK,hr⟩:=regular_exists
  filter_upwards [Slow.cost h,rest_small,far_divisor,Slow.large,logs_small (9000*(2*K+4)) 5
    (by norm_num:(0:ℝ) < 6/25)] with X hi hrest hf hL ht
  intro n₀ d H c hR
  let r:=rankCut X H
  have hcut:1 < cutoffRank X:=by
    have hl:=Real.log_pos (show 1 < level X by linarith only [hL])
    unfold cutoffRank
    exact Real.one_lt_exp_iff.mpr (by positivity)
  have hceil:1 < ⌈cutoffRank X⌉₊ := Nat.lt_ceil.mpr (by rw [Nat.cast_one]; exact hcut)
  have hr2:2 ≤ r:=le_min hR hceil
  have hrH:r ≤ Nat.nthRoot 4 H:=min_le_left _ _
  have hJ:=(Nat.le_nthRoot_iff (by decide:4 ≠ 0)).mp hrH
  have cj:Frame X n₀ d (r^4):=
    ⟨c.hd,pow_pos (by omega) _,(Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d hJ)).trans c.short,
      c.hx,c.hy⟩
  have hroot:=Nat.nthRoot_pow (by decide:4 ≠ 0) r
  have hsmall:(Nat.nthRoot 4 (r^4):ℝ) ≤ 2 * cutoffRank X:=by
    rw [hroot]
    have hc:(r:ℝ) ≤ (⌈cutoffRank X⌉₊:ℝ):=Nat.cast_le.mpr (min_le_right _ _)
    linarith only [hc,hcut,Nat.ceil_lt_add_one (show 0 ≤ cutoffRank X by linarith only [hcut])]
  have heq:rowModel (rankCut X H) d = model d (r^4):=by rw [model,hroot]
  rw [heq]
  intro j hj h2 he
  have hsig:=(abs_le.mp (Slow.signal_bound (H:=H) cj he hsmall)).1
  have hl:=hi n₀ d H c j h2 he
  have hp:0 < n₀+d*j:=by have:=c.hx; have:=c.large; omega
  have hbase:=mul_le_mul_of_nonneg_left (singular_lower c.hd hp he
    (show 2 ≤ Nat.nthRoot 4 (r^4) by rw [hroot]; exact hr2)) c.budget_nonneg
  have htail:=(abs_le.mp ((Slow.agg_bound cj hJ (rest d X)
    (delta (weight X n₀ d H) (budget X n₀ d H) (n₀+d*j))).trans
      (rest_price c h2 (hrest d c.hd c.long_le.2.1)))).1
  have hfar:=(abs_le.mp (Slow.away_bound c cj hJ h2 hL (hf d c.hd c.long_le.2.1))).1
  have hfront:=(abs_le.mp (Slow.tiny_bound c cj (Nat.le_add_right n₀ (d*j)) hK hr)).1
  unfold trivialCost at hfront
  have hbulk:=bulk hK (show 1 ≤ X by have:=c.large; omega) ht
  linarith only [hl,hsig,hbase,htail,hfar,hfront,hbulk,c.lower_budget hj,
    Slow.split_error cj (weight X n₀ d H) (budget X n₀ d H) (n₀+d*j)]

end BX.Fast.Gram
end
end

section
/- BXGramReach. Only the results needed here are retained. -/
open Finset Goldbach Goldbach.Progression Goldbach.ProgressionSqrt Filter
open scoped Classical
noncomputable section
namespace BX.Fast.Gram

/-- The long tail is tested against arbitrary subsets of the same exceptional
progression. Its bound does not assume that any particular row is typical. -/
theorem slow_bound:
    ∀ᶠ X:ℕ in atTop, ∀ n₀ d H:ℕ,Frame X n₀ d H →
      ∀ A ⊆ Short.hits (bad X) n₀ d H,level X ^ 9 ≤ (A.card:ℝ) →
        |∑ j ∈ A,deltaRow X n₀ d H (model d H) (rowModel (rankCut X H) d) j| ≤
          (A.card:ℝ)*X/8000:=by
  filter_upwards [levels_large,logs_small 36 12 (by norm_num:(0:ℝ)<1/2),
    rank_small 8] with X hL hx hs
  intro n₀ d H c A hsub hz
  have ha:A ⊆ range H:=fun j hj => (mem_filter.mp (hsub hj)).1
  let R:=Nat.nthRoot 4 H
  have hR:R ≤ X:=c.long_le.2.2.2.trans c.long_le.2.2.1
  have hy:rankCut X H ≤ R:=min_le_left _ _
  have hcut:rankCut X H = R ∨ cutoffRank X ≤ rankCut X H:=by
    unfold rankCut R
    rcases le_total (Nat.nthRoot 4 H) ⌈cutoffRank X⌉₊ with h|h
    · exact Or.inl (min_eq_left h)
    · right; rw [min_eq_right h]; exact Nat.le_ceil _
  have hs':=fun n => hs R (rankCut X H) d n hR hy (by
    change rankCut X H = R ∨ _ at hcut
    unfold cutoffRank at hcut
    norm_num
    exact hcut)
  have h:=score c hy hL hx hs' A ha hz
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  refine sum_congr rfl fun j _ => ?_
  rw [deltaRow,model,reflect c,reflect c, ← sum_sub_distrib]
  exact sum_congr rfl fun t _ => by rw [tail,mul_sub]

theorem via_rank (h:rankBV):target:=
  average_finish rankCut (rank_low h) slow_bound

end BX.Fast.Gram
end
end

section
/- BXGramTiny. Only the results needed here are retained. -/
open Finset Filter
open scoped Classical
noncomputable section

namespace BX.Fast.Gram

private lemma tiny_level:Tendsto level atTop atTop:=by
  have ht:Tendsto (fun X:ℕ => Real.log X) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  exact tendsto_atTop_mono (fun X => le_add_of_nonneg_left zero_le_one) ht

/-- The actual upper endpoint used for the odd squarefree moduli is subpower. -/
theorem cutoffRank_small (a:ℝ) (ha:0 < a):
    ∀ᶠ X:ℕ in atTop,2 * (cutoffRank X)^2 ≤ (X:ℝ)^a:=by
  have ho:=isLittleO_log_rpow_rpow_atTop 2 (by norm_num:(0:ℝ) < 1)
  filter_upwards [tiny_level.eventually (ho.bound (by positivity:0 < a/40)),
    tiny_level.eventually_ge_atTop (2 * (Real.log 2 + a) / a),
    eventually_ge_atTop (1:ℕ)] with X hs hm hx
  have hX:0 < (X:ℝ):=Nat.cast_pos.mpr hx
  change ‖(Real.log (level X))^(2:ℝ)‖ ≤ a/40 * ‖level X ^ (1:ℝ)‖ at hs
  rw [Real.rpow_two,Real.rpow_one,Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (level_pos X).le] at hs
  have hb:=(div_le_iff₀ ha).mp hm
  unfold cutoffRank
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_exp,Real.log_rpow hX]
  norm_num only [Nat.cast_ofNat]
  unfold level at hs hb ⊢
  linarith only [hs,hb]

end BX.Fast.Gram
end
end

section
/- BXTagReach. Only the results needed here are retained. -/
open Finset Filter
open scoped Classical
namespace BX.Tag
open BX.Fast BX.Fast.Gram

theorem pool_small (δ:ℝ) (hδ:0 < δ):
    ∀ᶠ X:ℕ in atTop, ∀ m ∈ rankPool X,(m:ℝ) ≤ (X:ℝ)^δ:=by
  filter_upwards [cutoffRank_small δ hδ] with X hx
  intro m hm
  have hu:=(mem_Icc.mp (mem_filter.mp hm).1).2
  exact (Nat.cast_le.mpr hu).trans
    ((Nat.floor_le (by positivity:(0:ℝ) ≤ 2 * cutoffRank X ^ 2)).trans hx)

/-- Split the saving equally between the number of moduli and the logarithmic cost. -/
theorem via_progression {β A:ℝ} (hb:0 < β) (hu:β ≤ 1/4) (hA:0 < A)
    (h : ∀ᶠ X:ℕ in atTop, ∀ m ∈ rankPool X, ∀ n:ℕ,n.Coprime m →
      ∀ y ≤ 2*X, |ap centered 0 y m n| ≤ A * (X:ℝ)^(1-β)):BX.target:=by
  clear hu
  apply via_rank
  filter_upwards [h,cutoffRank_small (β/2) (half_pos hb),
    logs_small (32000*A) 2 (half_pos hb),eventually_ge_atTop (1:ℕ)] with X hv hp hl hx
  intro n _ _ _
  have hx0:0 < (X:ℝ):=Nat.cast_pos.mpr hx
  have hs:(rankPool X).filter (fun m => n.Coprime m) ⊆ Icc 1 ⌊2 * cutoffRank X ^ 2⌋₊ :=
    (filter_subset _ _).trans (filter_subset _ _)
  have hc:(((rankPool X).filter (fun m => n.Coprime m)).card:ℝ) ≤ (X:ℝ)^(β/2):=by
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [show (Icc 1 ⌊2 * cutoffRank X ^ 2⌋₊).card = ⌊2 * cutoffRank X ^ 2⌋₊ by simp]
    exact (Nat.floor_le (by positivity)).trans hp
  refine ⟨fun _ => A * (X:ℝ)^(1-β), ?_,fun m hm => hv m hm n⟩
  rw [sum_const,nsmul_eq_mul]
  calc
    _ ≤ 32000 * level X ^ 2 * ((X:ℝ)^(β/2) * (A * (X:ℝ)^(1-β))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _ = (32000*A * level X ^ 2) * ((X:ℝ)^(β/2) * (X:ℝ)^(1-β)):=by ring
    _ ≤ (X:ℝ)^(β/2) * ((X:ℝ)^(β/2) * (X:ℝ)^(1-β)):=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = X:=by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0,
        show β/2 + (β/2 + (1-β)) = 1 by ring,Real.rpow_one]
    _ ≤ 11 * X:=by linarith only [hx0]

end BX.Tag
end

section
/- BXTagAbel. Only the results needed here are retained. -/
namespace BX.Tag

open Finset

private lemma abel_interval (f w:ℕ → ℝ) (T:ℕ) (B:ℝ)
    (hp : ∀ n:ℕ,T ≤ n → 0 < w n)
    (hm : ∀ n:ℕ,T ≤ n → w n ≤ w (n + 1))
    (h : ∀ V:ℕ,T ≤ V → V ≤ 2*T → |∑ n ∈ Ioc T V,w n * f n| ≤ B)
    (y:ℕ) (hy:T ≤ y) (hy':y ≤ 2*T):
    |∑ n ∈ Ioc T y,f n| ≤ B / w T:=by
  let F (r:ℕ) := ∑ n ∈ Ioc T r,f n
  let S (r:ℕ) := ∑ n ∈ Ioc T r,w n * f n
  have err (m:ℕ) (hTm:T ≤ m) (hmT:m ≤ 2*T):
      |F m - S m * (w m)⁻¹| ≤ B * ((w T)⁻¹ - (w m)⁻¹):=by
    induction m,hTm using Nat.le_induction with
    | base => simp [F,S,Finset.Ioc_self]
    | succ m hTm ih =>
      have hp':=hp (m+1) (by omega)
      have he:F (m+1) - S (m+1) * (w (m+1))⁻¹ =
          F m - S m * (w m)⁻¹ + S m * ((w m)⁻¹ - (w (m+1))⁻¹):=by
        have hc:w (m+1) * f (m+1) * (w (m+1))⁻¹ = f (m+1):=by
          rw [mul_right_comm,mul_inv_cancel₀ hp'.ne',one_mul]
        have hf:F (m+1) = F m + f (m+1):=sum_Ioc_succ_top hTm f
        have hs:S (m+1) = S m + w (m+1) * f (m+1):=
          sum_Ioc_succ_top hTm (fun n => w n * f n)
        rw [hf,hs,add_mul,hc]
        ring
      have hdiff:=sub_nonneg.mpr (inv_anti₀ (hp m hTm) (hm m hTm))
      have hm':m ≤ 2*T:=by omega
      rw [he]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hdiff]
      exact (add_le_add (ih hm')
        (mul_le_mul_of_nonneg_right (h m hTm hm') hdiff)).trans_eq (by ring)
  have hlast : |S y * (w y)⁻¹| ≤ B * (w y)⁻¹:=by
    have hi:=(inv_pos.mpr (hp y hy)).le
    rw [abs_mul,abs_of_nonneg hi]
    exact mul_le_mul_of_nonneg_right (h y hy hy') hi
  calc
    |F y| = |F y - S y * (w y)⁻¹ + S y * (w y)⁻¹| := by rw [sub_add_cancel]
    _ ≤ _:=abs_add_le _ _
    _ ≤ B * ((w T)⁻¹ - (w y)⁻¹) + B * (w y)⁻¹:=add_le_add (err y hy hy') hlast
    _ = B / w T:=by rw [mul_sub,sub_add_cancel,div_eq_mul_inv]

theorem remove_price (f:ℕ → ℝ) (T:ℕ) (hT:2 ≤ T) (B:ℝ) (hB:0 ≤ B)
    (h : ∀ V:ℕ,T ≤ V → V ≤ 2*T →
      |∑ n ∈ Ioc T V,(n:ℝ)^2 * Real.log n * f n| ≤ B)
    (y:ℕ) (hy:T ≤ y) (hy':y ≤ 2*T):
    |∑ n ∈ Ioc T y,f n| ≤ B / ((T:ℝ)^2 * Real.log T):=by
  have hp (n:ℕ) (ht:T ≤ n):0 < (n:ℝ)^2 * Real.log n:=by
    have hn:(1:ℝ) < n:=by exact_mod_cast (show 1 < n by omega)
    exact mul_pos (pow_pos (zero_lt_one.trans hn) _) (Real.log_pos hn)
  rcases hy.eq_or_lt with hty | hty
  · subst y
    rw [Ioc_self,sum_empty,abs_zero]
    exact div_nonneg hB (hp T le_rfl).le
  refine abel_interval f (fun n => (n:ℝ)^2 * Real.log n) T B hp ?_ h y hty.le hy'
  intro n htn
  have hn:0 < (n:ℝ):=Nat.cast_pos.mpr (by omega)
  have hn':(n:ℝ) ≤ ((n+1:ℕ):ℝ):=Nat.cast_le.mpr (Nat.le_succ _)
  exact mul_le_mul (pow_le_pow_left₀ hn.le hn' 2) (Real.log_le_log hn hn')
    (Real.log_natCast_nonneg n) (sq_nonneg _)

private lemma half_power (d:ℝ) (hd:1/2 ≤ d) {T y:ℕ} (hy:0 < y)
    (ht:3*T ≤ 2*y):(T:ℝ)^d ≤ (9/10:ℝ) * (y:ℝ)^d:=by
  have hy':(0:ℝ) < y:=Nat.cast_pos.mpr hy
  have hrat:(T:ℝ) / y ≤ 81/100:=by
    apply (div_le_iff₀ hy').mpr
    have ht':3*(T:ℝ) ≤ 2*(y:ℝ):=by exact_mod_cast ht
    linarith
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hy' d), ← Real.div_rpow (Nat.cast_nonneg _) hy'.le]
  calc
    _ ≤ (81/100:ℝ)^d:=
      Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hy'.le) hrat (by linarith)
    _ ≤ (81/100:ℝ)^(1/2:ℝ):=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hd
    _ ≤ (9/10:ℝ):=by rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]; norm_num

private lemma small_prefix (f:ℕ → ℝ) (hf : ∀ n, |f n| ≤ 9)
    {T₀ y:ℕ} (hy:y ≤ T₀) : |∑ n ∈ Ioc 0 y,f n| ≤ 9*(T₀:ℝ):=by
  calc
    _ ≤ ∑ n ∈ Ioc 0 y, |f n| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ Ioc 0 y,(9:ℝ):=sum_le_sum fun n _ => hf n
    _ = 9 * (y:ℝ):=by rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,mul_comm]
    _ ≤ _:=mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hy) (by norm_num)

private lemma prefix_bound (f:ℕ → ℝ) (hf : ∀ n, |f n| ≤ 9) (T₀:ℕ)
    (hT₀:1 ≤ T₀) (d:ℝ) (hd:1/2 ≤ d) (A:ℝ) (hA:0 ≤ A)
    (h : ∀ T V:ℕ,T₀ ≤ T → T ≤ V → V ≤ 2*T →
      |∑ n ∈ Ioc T V,f n| ≤ A*(T:ℝ)^d) (y:ℕ):
    |∑ n ∈ Ioc 0 y,f n| ≤ 10*A*(y:ℝ)^d + 9*(T₀:ℝ):=by
  induction y using Nat.strong_induction_on with
  | ind y ih =>
    have hpow:0 ≤ A*(y:ℝ)^d:=mul_nonneg hA (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    by_cases hsmall:y ≤ T₀
    · exact (small_prefix f hf hsmall).trans (by linarith)
    by_cases hnear:y ≤ 2*T₀
    · have hle:T₀ ≤ y:=by omega
      have hmon:=Real.rpow_le_rpow (Nat.cast_nonneg T₀) (Nat.cast_le.mpr hle)
        (show 0 ≤ d by linarith)
      rw [← sum_Ioc_consecutive f (Nat.zero_le T₀) hle]
      refine (abs_add_le _ _).trans ((add_le_add (small_prefix f hf (le_refl T₀))
        (h T₀ y le_rfl hle hnear)).trans ?_)
      linarith [mul_le_mul_of_nonneg_left hmon hA]
    let T:=(y+1)/2
    have hty:T < y:=by dsimp [T]; omega
    have ht:T₀ ≤ T:=by dsimp [T]; omega
    have hyt:y ≤ 2*T:=by dsimp [T]; omega
    have h3:3*T ≤ 2*y:=by dsimp [T]; omega
    have hhalf:=half_power d hd (show 0 < y by omega) h3
    rw [← sum_Ioc_consecutive f (Nat.zero_le T) hty.le]
    refine (abs_add_le _ _).trans ((add_le_add (ih T hty) (h T y ht hty.le hyt)).trans ?_)
    linarith [mul_le_mul_of_nonneg_left hhalf hA]

theorem dyadic_sum (f:ℕ → ℝ) (hf : ∀ n, |f n| ≤ 9) (T₀:ℕ)
    (hT₀:1 ≤ T₀) (β:ℝ) (hβ:0 < β) (hu:β ≤ 1/4)
    (A:ℝ) (hA:0 ≤ A)
    (h : ∀ T V:ℕ,T₀ ≤ T → T ≤ V → V ≤ 2*T →
      |∑ n ∈ Ioc T V,f n| ≤ A*(T:ℝ)^(1-β))
    (X y:ℕ) (hy:y ≤ 2*X):
    |∑ n ∈ Ioc 0 y,f n| ≤ 20*A*(X:ℝ)^(1-β) + 9*(T₀:ℝ):=by
  have hpow:(y:ℝ)^(1-β) ≤ 2 * (X:ℝ)^(1-β):=by
    have hy':(y:ℝ) ≤ (2:ℝ)*X:=by exact_mod_cast hy
    refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hy' (show 0 ≤ 1-β by linarith)).trans ?_
    rw [Real.mul_rpow (by norm_num:(0:ℝ) ≤ 2) (Nat.cast_nonneg X)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_self_of_one_le (by norm_num) (by linarith))
      (Real.rpow_nonneg (Nat.cast_nonneg X) _)
  refine (prefix_bound f hf T₀ hT₀ (1-β) (by linarith) A hA h y).trans ?_
  linarith [mul_le_mul_of_nonneg_left hpow hA]

end BX.Tag
end

section
/- BXTagEnd. Only the results needed here are retained. -/
open Finset Filter
open scoped Classical
noncomputable section
namespace BX.Tag
open BX.Fast BX.Fast.Gram

def row (m n j:ℕ):ℝ:=if j ≡ n [MOD m] then centered j else 0

theorem row_le (m n j:ℕ) : |row m n j| ≤ 9:=by
  rw [row]
  split
  · rw [centered]
    split
    · have hl:=BX.Fast.bounds (arg_bounds Hasse j).1 (arg_bounds Hasse j).2
      rw [abs_le]
      constructor <;> linarith
    · norm_num
  · norm_num

theorem row_ap (m n i j:ℕ):
    (∑ k ∈ Ioc i j,row m n k) = ap centered i j m n:=by
  rw [ap,sum_filter]
  rfl

/-- Above the square-root cutoff, every required modulus fits the
local bound throughout the dyadic summation. -/
theorem via_boxes {β δ A:ℝ} (hb:0 < β) (hu:β ≤ 1/4) (hd:0 < δ) (hA:0 < A)
    (h : ∀ᶠ T:ℕ in atTop, ∀ m:ℕ,Squarefree m → (m:ℝ) ≤ (T:ℝ)^δ →
      ∀ n:ℕ,n.Coprime m → ∀ y:ℕ,T ≤ y → y ≤ 2*T →
        |∑ j ∈ Ioc T y,row m n j| ≤ A * (T:ℝ)^(1-β)):BX.target:=by
  obtain ⟨t,ht⟩:=eventually_atTop.1 h
  refine via_progression (A:=20*A+18) hb hu (by positivity) ?_
  filter_upwards [pool_small (δ/2) (half_pos hd),eventually_ge_atTop (1:ℕ),
    eventually_ge_atTop (t^2)] with X hp hx hxt
  let T₀ := ⌈Real.sqrt X⌉₊
  have hs:Real.sqrt X ≤ (T₀:ℝ):=Nat.le_ceil _
  have hs1:1 ≤ Real.sqrt (X:ℝ):=Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hx)
  have ht₀:1 ≤ T₀:=Nat.one_le_cast.mp (hs1.trans hs)
  have htx:t ≤ T₀:=by
    refine Nat.cast_le.mp (le_trans ?_ hs)
    calc
      (t:ℝ) = Real.sqrt ((t:ℝ)^2):=(Real.sqrt_sq (Nat.cast_nonneg t)).symm
      _ ≤ Real.sqrt (X:ℝ):=Real.sqrt_le_sqrt (by exact_mod_cast hxt)
  have hcost:9 * (T₀:ℝ) ≤ 18 * (X:ℝ)^(1-β):=by
    have he:Real.sqrt X ≤ (X:ℝ)^(1-β):=by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hx) (by linarith)
    have hc:(T₀:ℝ) < Real.sqrt X + 1:=Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    linarith only [hs1,he,hc]
  intro m hm n hn y hy
  have hbox : ∀ T V:ℕ,T₀ ≤ T → T ≤ V → V ≤ 2*T →
      |∑ j ∈ Ioc T V,row m n j| ≤ A * (T:ℝ)^(1-β):=by
    intro T V hT
    have hmT:(m:ℝ) ≤ (T:ℝ)^δ:=by
      refine (hp m hm).trans ?_
      rw [show δ/2 = 1/2*δ by ring,Real.rpow_mul (Nat.cast_nonneg X), ← Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (hs.trans (Nat.cast_le.mpr hT)) hd.le
    exact ht T (htx.trans hT) m (mem_filter.mp hm).2.1 hmT n hn V
  rw [← row_ap]
  refine (dyadic_sum (row m n) (row_le m n) T₀ ht₀ β hb hu A hA.le hbox X y hy).trans ?_
  rw [add_mul]
  exact add_le_add le_rfl hcost

end BX.Tag
end
end

section
/- BXProofFive with unused declarations omitted and local symbols made explicit. -/
namespace BX.Five

theorem frobenius31:A 31 = -3:=by decide +kernel

theorem frobenius29:A 29 = -7:=by decide +kernel

end BX.Five
end

section
/- BXFiveGroup with unused declarations omitted and local symbols made explicit. -/
namespace BX.Five

open Matrix

local instance:Fact (Nat.Prime 5):=⟨by decide⟩

private abbrev M:=Matrix (Fin 2) (Fin 2) (ZMod 5)

private theorem fixed_vector (A:M) (ht:A.trace = 2) (hd:A.det = 1):
    ∃ e:Fin 2 → ZMod 5,e ≠ 0 ∧ A *ᵥ e = e:=by
  have hd':(A - 1).det = 0:=by
    rw [det_fin_two] at hd ⊢
    rw [trace_fin_two] at ht
    change (A 0 0 - 1) * (A 1 1 - 1) - (A 0 1 - 0) * (A 1 0 - 0) = 0
    linear_combination hd - ht
  obtain ⟨e,he,hf⟩:=exists_mulVec_eq_zero_iff.mpr hd'
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at hf
  exact ⟨e,he,hf⟩

private theorem independent (B:M) (ht:B.trace = 3) (hd:B.det = 4)
    (e:Fin 2 → ZMod 5) (he:e ≠ 0):
    ∃ P:M,IsUnit P.det ∧ (fun i => P i 0) = e ∧ (fun i => P i 1) = B *ᵥ e:=by
  let P:M:=Matrix.of fun i => ![e i,(B *ᵥ e) i]
  refine ⟨P,isUnit_iff_ne_zero.mpr ?_,rfl,rfl⟩
  intro h
  obtain ⟨x,hx,hzero⟩:=exists_mulVec_eq_zero_iff.mpr h
  have heq:(x 0 • (1:M) + x 1 • B) *ᵥ e = 0:=by
    rw [add_mulVec,smul_mulVec,smul_mulVec,one_mulVec, ← hzero]
    ext i
    change x 0 * e i + x 1 * (B *ᵥ e) i = ∑ j,P i j * x j
    rw [Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)
  have hh:(x 0 • (1:M) + x 1 • B).det = 0:=
    exists_mulVec_eq_zero_iff.mp ⟨e,he,heq⟩
  have hz:(x 0)^2 + 3 * x 0 * x 1 + 4 * (x 1)^2 = 0:=by
    rw [det_fin_two] at hh hd
    rw [trace_fin_two] at ht
    change (x 0 * 1 + x 1 * B 0 0) * (x 0 * 1 + x 1 * B 1 1) -
      (x 0 * 0 + x 1 * B 0 1) * (x 0 * 0 + x 1 * B 1 0) = 0 at hh
    linear_combination hh - (x 0 * x 1) * ht - (x 1)^2 * hd
  have hq : ∀ a b:ZMod 5,a^2 + 3*a*b + 4*b^2 = 0 → a = 0 ∧ b = 0:=by decide
  obtain ⟨h0,h1⟩:=hq _ _ hz
  apply hx
  funext i
  fin_cases i
  · exact h0
  · exact h1

private theorem conj_det (P:M) (hp:IsUnit P.det) (A:M):
    (P⁻¹ * A * P).det = A.det:=by
  rw [det_mul,det_mul,mul_right_comm, ← det_mul,P.nonsing_inv_mul hp,det_one,one_mul]

private theorem trans_of_fixed (A P:M) (hp:IsUnit P.det) (hd:A.det = 1)
    (hne:A ≠ 1) (i j:Fin 2) (hij:i ≠ j)
    (hf:A *ᵥ (fun r => P r i) = fun r => P r i):
    ∃ t:ZMod 5,t ≠ 0 ∧ A * P = P * transvection i j t:=by
  let C:=P⁻¹ * A * P
  have hc:P * C = A * P:=by
    dsimp [C]
    rw [← mul_assoc, ← mul_assoc,P.mul_nonsing_inv hp,one_mul]
  have hcol (r:Fin 2):C r i = (1:M) r i:=by
    change ((P⁻¹ * A) *ᵥ (fun r => P r i)) r = _
    rw [← mulVec_mulVec,hf]
    change (P⁻¹ * P) r i = _
    rw [P.nonsing_inv_mul hp]
  have hdet:C.det = 1:=(conj_det P hp A).trans hd
  have he:C = transvection i j (C i j):=by
    have h0:=hcol 0
    have h1:=hcol 1
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change C 0 0 = 1 at h0
      change C 1 0 = 0 at h1
      simp [det_fin_two,h0,h1] at hdet
      ext a b
      fin_cases a <;> fin_cases b <;> simp [transvection,h0,h1,hdet]
    · change C 0 1 = 0 at h0
      change C 1 1 = 1 at h1
      simp [det_fin_two,h0,h1] at hdet
      ext a b
      fin_cases a <;> fin_cases b <;> simp [transvection,h0,h1,hdet]
    · exact (hij rfl).elim
  refine ⟨C i j, ?_,hc.symm.trans (congrArg (P * ·) he)⟩
  intro hz
  rw [hz,transvection_zero] at he
  rw [he,mul_one] at hc
  apply hne
  have hh:=congrArg (· * P⁻¹) hc
  rw [mul_assoc,P.mul_nonsing_inv hp,mul_one] at hh
  exact hh.symm

variable {G:Type*} [Group G]

private theorem all_params (ρ:G →* M) (P:M) (u:G)
    (i j:Fin 2) (hij:i ≠ j) (t:ZMod 5) (ht:t ≠ 0)
    (hu:ρ u * P = P * transvection i j t) (c:ZMod 5):
    ∃ g,ρ g * P = P * transvection i j c:=by
  have step (n:ℕ):ρ (u ^ n) * P = P * transvection i j ((n:ZMod 5) * t):=by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,map_mul,mul_assoc,hu, ← mul_assoc,ih,mul_assoc,
        transvection_mul_transvection_same i j hij,Nat.cast_succ,add_mul,one_mul]
  refine ⟨u ^ (c / t).val, ?_⟩
  rw [step,ZMod.natCast_zmod_val,div_mul_cancel₀ _ ht]

theorem hit (ρ:G →* Matrix (Fin 2) (Fin 2) (ZMod 5)) (u v:G)
    (hu:(ρ u).trace = 2) (hd:(ρ u).det = 1) (hn:ρ u ≠ 1)
    (hv:(ρ v).trace = 3) (he:(ρ v).det = 4):
    ∀ a:Matrix (Fin 2) (Fin 2) (ZMod 5),a.det = 1 → ∃ g,ρ g = a:=by
  obtain ⟨e,he0,hfix⟩:=fixed_vector (ρ u) hu hd
  obtain ⟨P,hp,h0,h1⟩:=independent (ρ v) hv he e he0
  let w:=v * u * v⁻¹
  have hw:ρ w * ρ v = ρ v * ρ u:=by
    rw [← map_mul, ← map_mul]
    simp [w]
  have hwd:(ρ w).det = 1:=by
    dsimp [w]
    rw [map_mul,map_mul,det_mul,det_mul,hd,mul_one, ← det_mul, ← map_mul,
      mul_inv_cancel,map_one,det_one]
  have hwn:ρ w ≠ 1:=by
    intro h
    apply hn
    have hu':u = v⁻¹ * w * v:=by simp [w,mul_assoc]
    rw [hu',map_mul,map_mul,h,mul_one, ← map_mul,inv_mul_cancel,map_one]
  have hwf:ρ w *ᵥ (fun r => P r 1) = fun r => P r 1:=by
    rw [h1,mulVec_mulVec,hw, ← mulVec_mulVec,hfix]
  obtain ⟨t,ht,hU⟩:=trans_of_fixed (ρ u) P hp hd hn 0 1 zero_ne_one (by rw [h0,hfix])
  obtain ⟨s,hs,hL⟩:=trans_of_fixed (ρ w) P hp hwd hwn 1 0 one_ne_zero hwf
  intro a ha
  let b:Matrix.SpecialLinearGroup (Fin 2) (ZMod 5):=
    ⟨P⁻¹ * a * P,(conj_det P hp a).trans ha⟩
  have reach : ∃ g,ρ g * P = P * b.val:=by
    refine Matrix.SL2.transvection_induction
      (fun z:Matrix.SpecialLinearGroup (Fin 2) (ZMod 5) => ∃ g,ρ g * P = P * z.val)
      ?_ ?_ b
    · intro i j hij c
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact all_params ρ P u 0 1 zero_ne_one t ht hU c
      · exact all_params ρ P w 1 0 one_ne_zero s hs hL c
      · exact (hij rfl).elim
    · rintro A B ⟨g,hg⟩ ⟨h,hh⟩
      refine ⟨g*h, ?_⟩
      change ρ (g*h) * P = P * (A.val * B.val)
      rw [map_mul,mul_assoc,hh, ← mul_assoc,hg,mul_assoc]
  obtain ⟨g,hg⟩:=reach
  change ρ g * P = P * (P⁻¹ * a * P) at hg
  rw [← mul_assoc, ← mul_assoc,P.mul_nonsing_inv hp,one_mul] at hg
  refine ⟨g, ?_⟩
  have eq:=congrArg (· * P⁻¹) hg
  simpa only [mul_assoc,P.mul_nonsing_inv hp,mul_one] using eq

end BX.Five
end

section
/- BXFiveLocal with unused declarations omitted and local symbols made explicit. -/
namespace BX.Five

local instance:Fact (Nat.Prime 5):=⟨by decide⟩

private lemma not_identity (A:Matrix (Fin 2) (Fin 2) ℤ_[5])
    (ha:A.trace = -3) (had:A.det = 31):A.map PadicInt.toZMod ≠ 1:=by
  intro h
  have hm:(A - 1).map PadicInt.toZMod = 0:=by
    change (PadicInt.toZMod (p:=5)).mapMatrix (A - 1) = 0
    rw [map_sub,map_one,RingHom.mapMatrix_apply,h,sub_self]
  have hd (i j:Fin 2):((5:ℕ):ℤ_[5]) ∣ (A - 1) i j:=by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod,RingHom.mem_ker]
    exact congrArg (fun M:Matrix (Fin 2) (Fin 2) (ZMod 5) => M i j) hm
  have hdvd:((5:ℕ):ℤ_[5]) ^ 2 ∣ (A - 1).det:=by
    rw [pow_two,Matrix.det_fin_two]
    exact dvd_sub (mul_dvd_mul (hd 0 0) (hd 1 1)) (mul_dvd_mul (hd 0 1) (hd 1 0))
  have he:(A - 1).det = 35:=by
    calc
      _ = 1 + A.det - A.trace:=by
        rw [Matrix.det_fin_two,Matrix.det_fin_two A,Matrix.trace_fin_two]
        norm_num [Matrix.sub_apply,Matrix.one_apply]
        ring
      _ = _:=by rw [ha,had]; norm_num
  rw [he, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_ofNat] at hdvd
  exact (show (35:ZMod (5^2)) ≠ 0 by decide) hdvd

theorem local_data (A B:Matrix (Fin 2) (Fin 2) ℤ_[5])
    (ha:A.trace = -3) (had:A.det = 31) (hb:B.trace = -7) (hbd:B.det = 29):
    (A.map PadicInt.toZMod).trace = 2 ∧ (A.map PadicInt.toZMod).det = 1 ∧
    A.map PadicInt.toZMod ≠ 1 ∧
    (B.map PadicInt.toZMod).trace = 3 ∧ (B.map PadicInt.toZMod).det = 4:=by
  refine ⟨?_,?_,not_identity A ha had,?_,?_⟩
  · rw [← AddMonoidHom.map_trace,ha,map_neg,map_ofNat]
    decide
  · change ((PadicInt.toZMod (p:=5)).mapMatrix A).det = 1
    rw [← RingHom.map_det,had,map_ofNat]
    decide
  · rw [← AddMonoidHom.map_trace,hb,map_neg,map_ofNat]
    decide
  · change ((PadicInt.toZMod (p:=5)).mapMatrix B).det = 4
    rw [← RingHom.map_det,hbd,map_ofNat]
    decide

end BX.Five
end

section
/- BXFiveCom with unused declarations omitted and local symbols made explicit. -/
namespace BX.Five

variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {D:Type*} [CommMonoid D] [TopologicalSpace D] [T2Space D]

variable {S:Type*} [CommRing S]

section General

variable {ι:Type*} [Fintype ι] [DecidableEq ι]
    (R:G →* Matrix ι ι S)
    (h : ∀ x:Matrix ι ι S,x.det = 1 →
      ∃ g ∈ (commutator G).topologicalClosure,R g = x)

include h

/-- The replacement is independent of the choice of an abelian quotient. -/
theorem replace_comm (g₀:G) (x:Matrix ι ι S) (hx:x.det = (R g₀).det):
    ∃ g,R g = x ∧ g * g₀⁻¹ ∈ (commutator G).topologicalClosure:=by
  have hd:(x * R g₀⁻¹).det = 1:=by
    rw [Matrix.det_mul,hx, ← Matrix.det_mul, ← map_mul,mul_inv_cancel,
      map_one,Matrix.det_one]
  obtain ⟨k,hk,hr⟩:=h _ hd
  refine ⟨k * g₀, ?_, ?_⟩
  · rw [map_mul,hr,mul_assoc, ← map_mul,inv_mul_cancel,map_one,mul_one]
  · rwa [mul_inv_cancel_right]

end General

end BX.Five
end

section
/- BXFiveTag with unused declarations omitted and local symbols made explicit. -/
namespace BX.Five

variable {G:Type*} [Group G]

/-- Lift two compatible tags, one of them trivial. The product modulus
is valid even when the moduli are not coprime. -/
theorem tag_crt
    (τ:(m:ℕ) → [NeZero m] → G →* (ZMod m)ˣ)
    (hs : ∀ (m:ℕ) [NeZero m],Function.Surjective (τ m))
    (hc : ∀ {m n:ℕ} [NeZero m] [NeZero n] (g:G) (d:m ∣ n),
      (τ m g).val = ZMod.castHom d (ZMod m) (τ n g).val)
    (m n:ℕ) [NeZero m] [NeZero n] (g₀:G)
    (hg:ZMod.castHom (Nat.gcd_dvd_left n m) (ZMod (Nat.gcd n m))
      (τ n g₀).val = 1):
    ∃ γ,τ n γ = τ n g₀ ∧ τ m γ = 1:=by
  have hcong:(τ n g₀).val.val ≡ 1 [MOD Nat.gcd n m]:=by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one, ← hg, ← map_natCast
      (ZMod.castHom (Nat.gcd_dvd_left n m) (ZMod (Nat.gcd n m))),ZMod.natCast_zmod_val]
  obtain ⟨a,ha,hb⟩:=Nat.chineseRemainder' hcong
  have han:(a:ZMod n) = (τ n g₀).val:=by
    simpa only [ZMod.natCast_zmod_val] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr ha
  have ham:(a:ZMod m) = 1:=by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hb
  have hn:Nat.Coprime a n:=(ZMod.isUnit_iff_coprime _ _).mp (han.symm ▸ (τ n g₀).isUnit)
  have hm:Nat.Coprime a m:=(ZMod.isUnit_iff_coprime _ _).mp (ham.symm ▸ isUnit_one)
  obtain ⟨γ,hγ⟩:=hs (n * m) (ZMod.unitOfCoprime a (hn.mul_right hm))
  refine ⟨γ,Units.ext ?_,Units.ext ?_⟩
  · rw [hc γ (dvd_mul_right n m),hγ,ZMod.coe_unitOfCoprime,map_natCast,han]
  · rw [hc γ (dvd_mul_left m n),hγ,ZMod.coe_unitOfCoprime,map_natCast,ham,Units.val_one]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Correct a determinant without changing the reduced matrix, then use
the closed commutator to keep the corrected matrix in the tag kernel. -/
theorem adjust_tag {S L:Type*} [CommRing S] [CommRing L]
    {D:Type*} [CommGroup D]
    (R:G →* Matrix (Fin 2) (Fin 2) S)
    (h : ∀ x:Matrix (Fin 2) (Fin 2) S,x.det = 1 →
      ∃ g ∈ (commutator G).topologicalClosure,R g = x)
    (π:S →+* L) (φ:G →* D) (ho:IsOpen (φ.ker:Set G))
    (g₀ γ:G) (he:π (R γ).det = π (R g₀).det) (ht:φ γ = 1):
    ∃ g,(R g).map π = (R g₀).map π ∧ φ g = 1:=by
  let r:=(R γ).det * (R g₀⁻¹).det
  have hr:π r = 1:=by
    dsimp only [r]
    rw [map_mul,he, ← map_mul, ← Matrix.det_mul, ← map_mul,mul_inv_cancel,
      map_one,Matrix.det_one,map_one]
  let A := !![r,(0:S); 0,1]
  have hA:A.map π = 1:=by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,Matrix.one_apply,hr]
  have hx:(A * R g₀).det = (R γ).det:=by
    have ha:A.det = r:=by simp [A,Matrix.det_fin_two_of]
    rw [Matrix.det_mul,ha]
    dsimp only [r]
    rw [mul_assoc, ← Matrix.det_mul, ← map_mul,inv_mul_cancel,map_one,
      Matrix.det_one,mul_one]
  obtain ⟨g,hg,hk⟩:=replace_comm R h γ (A * R g₀) hx
  refine ⟨g, ?_, ?_⟩
  · rw [hg,Matrix.map_mul,hA,one_mul]
  · have hφ:commutator G ≤ φ.ker:=Group.Abelianization.commutator_le_ker φ
    have hmem:φ (g * γ⁻¹) = 1:=
      Subgroup.topologicalClosure_minimal _ hφ (φ.ker.isClosed_of_isOpen ho) hk
    simpa only [map_mul,map_inv,ht,inv_one,mul_one] using hmem

local instance:Fact (Nat.Prime 5):=⟨by decide⟩

/-- Squarefree tags only test one power of five on the overlap. -/
theorem lift_tag
    (R:G →* Matrix (Fin 2) (Fin 2) ℤ_[5])
    (h : ∀ x:Matrix (Fin 2) (Fin 2) ℤ_[5],x.det = 1 →
      ∃ g ∈ (commutator G).topologicalClosure,R g = x)
    (τ:(m:ℕ) → [NeZero m] → G →* (ZMod m)ˣ)
    (hs : ∀ (m:ℕ) [NeZero m],Function.Surjective (τ m))
    (ho : ∀ (m:ℕ) [NeZero m],IsOpen ((τ m).ker:Set G))
    (hc : ∀ {m n:ℕ} [NeZero m] [NeZero n] (g:G) (d:m ∣ n),
      (τ m g).val = ZMod.castHom d (ZMod m) (τ n g).val)
    (hd : ∀ (g:G) (J:ℕ),PadicInt.toZModPow J (R g).det = (τ (5 ^ J) g).val)
    (m:ℕ) [NeZero m] (hm:Squarefree m) (J:ℕ) (g₀:G)
    (hg:PadicInt.toZModPow 1 (R g₀).det = 1):
    ∃ g,(R g).map (PadicInt.toZModPow J) = (R g₀).map (PadicInt.toZModPow J) ∧
      τ m g = 1:=by
  let d:=Nat.gcd (5 ^ J) m
  letI:NeZero d:=⟨Nat.gcd_ne_zero_left (NeZero.ne (5 ^ J:ℕ))⟩
  have hd5:d ∣ (5:ℕ) ^ 1:=by
    rw [pow_one]
    exact (hm.squarefree_of_dvd (Nat.gcd_dvd_right _ _)).isRadical J 5
      (Nat.gcd_dvd_left _ _)
  have hc₀:ZMod.castHom (Nat.gcd_dvd_left (5 ^ J) m) (ZMod d)
      (τ (5 ^ J) g₀).val = 1:=by
    rw [← hc (m:=d) g₀ (Nat.gcd_dvd_left _ _),hc g₀ hd5, ← hd g₀ 1,hg,map_one]
  obtain ⟨γ,hγ,ht⟩:=tag_crt τ hs hc m (5 ^ J) g₀ hc₀
  exact adjust_tag R h (PadicInt.toZModPow J) (τ m) (ho m) g₀ γ
    (by rw [hd,hd,hγ]) ht

end BX.Five
end

section
/- BXTagRank with unused declarations omitted and local symbols made explicit. -/
namespace BX.Tag

open scoped Pointwise

variable {K G H:Type*} [Field K]

def value (A:Matrix (Fin 2) (Fin 2) K):K:=
  A.trace ^ 6 - 8 * A.trace ^ 4 * A.det + 20 * A.trace ^ 2 * A.det ^ 2 - 9 * A.det ^ 3

variable (g:G → Matrix (Fin 2) (Fin 2) K) (h:H → Matrix (Fin 2) (Fin 2) K)

def col (b:H) (a:G):K:=value (g a * h b)

/-- Each word is an unordered product of entries of the first matrix. -/
def word (d:ℕ) (v:Sym (Fin 2 × Fin 2) d):G → K:=
  (v.toMultiset.map (fun e a => g a e.1 e.2)).prod

noncomputable def layer (d:ℕ):Submodule K (G → K):=
  Submodule.span K (Set.range (word g d))

theorem layer_finite (d:ℕ):Module.Finite K (layer g d):=
  Module.Finite.span_of_finite K (Set.finite_range (word g d))

theorem layer_finrank (d:ℕ):Module.finrank K (layer g d) ≤ (4 + d - 1).choose d:=by
  refine (finrank_range_le_card (R:=K) (word g d)).trans ?_
  rw [Sym.card_sym_eq_choose,Fintype.card_prod,Fintype.card_fin]

private theorem layer_mul {i j:ℕ} {u v:G → K}
    (hu:u ∈ layer g i) (hv:v ∈ layer g j):u * v ∈ layer g (i + j):=by
  have hsub:layer g i * layer g j ≤ layer g (i + j):=by
    unfold layer
    rw [Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨w,rfl⟩,_,⟨z,rfl⟩,rfl⟩
    refine ⟨w.append z, ?_⟩
    simp only [word,Sym.coe_append,Multiset.map_add,Multiset.prod_add]
  exact hsub (Submodule.mul_mem_mul hu hv)

private theorem layer_pow {i:ℕ} {u:G → K}
    (hu:u ∈ layer g i) (k:ℕ):u ^ k ∈ layer g (i * k):=by
  induction k with
  | zero =>
    rw [pow_zero,Nat.mul_zero]
    exact Submodule.subset_span ⟨0,by simp [word]⟩
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ]
    exact layer_mul g ih hu

private theorem entry (b:H) (i j:Fin 2):
    (fun a => (g a * h b) i j) ∈ layer g 1:=by
  have hem (k:Fin 2):(fun a => g a i k) ∈ layer g 1:=
    Submodule.subset_span ⟨Sym.mk {(i,k)} (by simp),by simp [word]⟩
  have he:(fun a => (g a * h b) i j) =
      ∑ k:Fin 2,(h b k j) • fun a => g a i k:=by
    ext a
    simp only [Matrix.mul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (hem k))

private theorem det_mem (b:H):(fun a => (g a * h b).det) ∈ layer g 2:=by
  let u (i j:Fin 2):G → K:=fun a => (g a * h b) i j
  have hu (i j:Fin 2):u i j ∈ layer g 1:=entry g h b i j
  have he:(fun a => (g a * h b).det) = u 0 0 * u 1 1 - u 0 1 * u 1 0:=
    funext fun a => Matrix.det_fin_two (g a * h b)
  rw [he]
  have h₁:=layer_mul g (hu 0 0) (hu 1 1)
  have h₂:=layer_mul g (hu 0 1) (hu 1 0)
  exact (layer g (1 + 1)).sub_mem h₁ h₂

private theorem poly_mem (t d:G → K) (ht:t ∈ layer g 1) (hd:d ∈ layer g 2):
    t ^ 6 - (8:K) • (t ^ 4 * d) + (20:K) • (t ^ 2 * d ^ 2) - (9:K) • d ^ 3 ∈
      layer g 6:=by
  have h₁:=layer_pow g ht 6
  have h₂:=layer_mul g (layer_pow g ht 4) hd
  have h₃:=layer_mul g (layer_pow g ht 2) (layer_pow g hd 2)
  have h₄:=layer_pow g hd 3
  rw [show 1 * 6 = 6 by rfl] at h₁
  rw [show 1 * 4 + 2 = 6 by rfl] at h₂
  rw [show 1 * 2 + 2 * 2 = 6 by rfl] at h₃
  rw [show 2 * 3 = 6 by rfl] at h₄
  have u:=(layer g 6).sub_mem h₁ ((layer g 6).smul_mem (8:K) h₂)
  have v:=(layer g 6).add_mem u ((layer g 6).smul_mem (20:K) h₃)
  exact (layer g 6).sub_mem v ((layer g 6).smul_mem (9:K) h₄)

theorem col_mem (b:H):col g h b ∈ layer g 6:=by
  let t:G → K:=fun a => (g a * h b).trace
  let d:G → K:=fun a => (g a * h b).det
  have ht:t ∈ layer g 1:=by
    simp only [t,Matrix.trace_fin_two]
    exact (layer g 1).add_mem (entry g h b 0 0) (entry g h b 1 1)
  have he:col g h b =
      t ^ 6 - (8:K) • (t ^ 4 * d) + (20:K) • (t ^ 2 * d ^ 2) - (9:K) • d ^ 3:=by
    ext a
    simp only [col,value,t,d,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,
      Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [he]
  exact poly_mem g t d ht (det_mem g h b)

theorem col_span_le:Submodule.span K (Set.range (col g h)) ≤ layer g 6:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  exact col_mem g h b

theorem col_finite:Module.Finite K (Submodule.span K (Set.range (col g h))):=by
  have:=layer_finite g 6
  exact Submodule.finiteDimensional_of_le (col_span_le g h)

theorem col_finrank:Module.finrank K (Submodule.span K (Set.range (col g h))) ≤ 84:=by
  have:=layer_finite g 6
  exact (Submodule.finrank_mono (col_span_le g h)).trans ((layer_finrank g 6).trans (by decide))

end BX.Tag
end

section
/- BXTagFrame with unused declarations omitted and local symbols made explicit. -/
namespace BX.Tag

open scoped Matrix

variable {G K:Type*} [TopologicalSpace G] [CompactSpace G] [NormedField K] {r:ℕ}

/-- Choose rows of maximum determinant norm at the prescribed evaluation points. -/
theorem frame_max (f:G → G → K) (hc : ∀ g,Continuous fun t => f t g)
    (x p:Fin r → G) (hp:(Matrix.of fun i j => f (p i) (x j)).det ≠ 0):
    ∃ h : Fin r → G, let U := Matrix.of fun i j => f (h i) (x j)
                     U.det ≠ 0 ∧ ∀ t i, ‖(U.updateRow i (fun j => f t (x j))).det‖ ≤ ‖U.det‖ := by
  let M:(Fin r → G) → Matrix (Fin r) (Fin r) K:=
    fun a => Matrix.of fun i j => f (a i) (x j)
  have hM:Continuous M:=continuous_matrix fun i j => (hc (x j)).comp (continuous_apply i)
  have hnorm:Continuous (fun a => ‖(M a).det‖):=hM.matrix_det.norm
  obtain ⟨h,_,hh⟩:=isCompact_univ.exists_isMaxOn ⟨p,Set.mem_univ _⟩ hnorm.continuousOn
  have hmax (a:Fin r → G) : ‖(M a).det‖ ≤ ‖(M h).det‖ :=
    hh (Set.mem_univ a)
  refine ⟨h,norm_pos_iff.mp ((norm_pos_iff.mpr hp).trans_le (hmax p)), ?_⟩
  intro t i
  have he:M (Function.update h i t) = (M h).updateRow i (fun j => f t (x j)):=by
    ext l j
    by_cases hl:l = i
    · subst l
      simp only [Matrix.updateRow_self,M,Matrix.of_apply,Function.update_self]
    · rw [Matrix.updateRow_ne hl]
      simp only [M,Matrix.of_apply,Function.update_of_ne hl]
  have hm:=hmax (Function.update h i t)
  rw [he] at hm
  exact hm

/-- Interpolate through a maximum determinant minor. Every coefficient lies
in the closed unit ball, including when the norm is archimedean. -/
theorem frame (f:G → G → K) (hc : ∀ g,Continuous fun t => f t g)
    (x:Fin r → G)
    (he:Set.InjOn (fun u:G → K => fun i => u (x i))
      (Submodule.span K (Set.range f):Set (G → K)))
    (p:Fin r → G) (hp:(Matrix.of fun i j => f (p i) (x j)).det ≠ 0):
    ∃ h:Fin r → G, ∃ row:G → Fin r → K,
      let U := Matrix.of fun i j => f (h i) (x j)
      U.det ≠ 0 ∧
      (∀ t,row t = (fun j => f t (x j)) ᵥ* U⁻¹) ∧
      (∀ t i, ‖row t i‖ ≤ 1) ∧
      (∀ i j,row (h i) j = if i = j then 1 else 0) ∧
      ∀ t g,f t g = ∑ i,row t i * f (h i) g:=by
  obtain ⟨h,hdet,hm⟩:=frame_max f hc x p hp
  let U := Matrix.of fun i j => f (h i) (x j)
  let row (t:G):=(fun j => f t (x j)) ᵥ* U⁻¹
  have hu:IsUnit U.det:=isUnit_iff_ne_zero.mpr hdet
  have hrow (t:G):row t ᵥ* U = fun j => f t (x j):=by
    dsimp only [row]
    rw [Matrix.vecMul_vecMul,U.nonsing_inv_mul hu,Matrix.vecMul_one]
  refine ⟨h,row,hdet,fun _ => rfl, ?_, ?_, ?_⟩
  · intro t i
    have hr:(U.updateRow i (fun j => f t (x j))).det = row t i * U.det:=by
      have h:=U.det_updateRow_sum i (row t)
      rw [← Matrix.vecMul_eq_sum,hrow,smul_eq_mul] at h
      exact h
    have ht:=hm t i
    rw [hr,norm_mul] at ht
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact ht) (norm_pos_iff.mpr hdet)
  · intro i j
    change (U i ᵥ* U⁻¹) j = _
    rw [← Matrix.mul_apply_eq_vecMul,U.mul_nonsing_inv hu,Matrix.one_apply]
  · intro t g
    let V:=Submodule.span K (Set.range f)
    have hf (s:G):f s ∈ V:=Submodule.subset_span ⟨s,rfl⟩
    have hs:(∑ i,row t i • f (h i)) ∈ V:=
      V.sum_mem fun i _ => V.smul_mem _ (hf (h i))
    have heq:f t = ∑ i,row t i • f (h i):=by
      apply he (hf t) hs
      funext j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
      exact (congrFun (hrow t) j).symm
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun heq g

end BX.Tag
end

section
/- BXRuleSixA with unused declarations omitted and local symbols made explicit. -/
namespace BX.Tag.Design

structure Row where
  w:ℤ
  a:ℤ
  b:ℤ
  c:ℤ
  d:ℤ

/-- The row is the numerator of the weight followed by the coefficients
of the form on X₀₀, X₁₁, X₁₀, −X₀₁. The determinant condition is ab+cd=1. -/
def rows:List Row:=
  [⟨-3264120,0,0,1,1⟩,
   ⟨-3264120,1,1,0,0⟩,
   ⟨1584040,0,1, -1, -1⟩,
   ⟨1584040,0,1,1,1⟩,
   ⟨1584040,1,0, -1, -1⟩,
   ⟨1584040,1,0,1,1⟩,
   ⟨1584040,1,1, -1,0⟩,
   ⟨1584040,1,1,0, -1⟩,
   ⟨1584040,1,1,0,1⟩,
   ⟨1584040,1,1,1,0⟩,
   ⟨-742314,0,2, -1, -1⟩,
   ⟨-742314,0,2,1,1⟩,
   ⟨-742314,1,1, -2,0⟩,
   ⟨-742314,1,1,0, -2⟩,
   ⟨-742314,1,1,0,2⟩,
   ⟨-742314,1,1,2,0⟩,
   ⟨-742314,2,0, -1, -1⟩,
   ⟨-742314,2,0,1,1⟩,
   ⟨-93320,1, -1, -2, -1⟩,
   ⟨-93320,1, -1, -1, -2⟩,
   ⟨-93320,1, -1,1,2⟩,
   ⟨-93320,1, -1,2,1⟩,
   ⟨-93320,1,2, -1,1⟩,
   ⟨-93320,1,2,1, -1⟩,
   ⟨-93320,2,1, -1,1⟩,
   ⟨-93320,2,1,1, -1⟩,
   ⟨135304,0,3, -1, -1⟩,
   ⟨135304,0,3,1,1⟩,
   ⟨135304,1,1, -3,0⟩,
   ⟨135304,1,1,0, -3⟩,
   ⟨135304,1,1,0,3⟩,
   ⟨135304,1,1,3,0⟩,
   ⟨135304,3,0, -1, -1⟩,
   ⟨135304,3,0,1,1⟩,
   ⟨12541,1, -3, -2, -2⟩,
   ⟨12541,1, -3,2,2⟩,
   ⟨12541,2,2, -3,1⟩,
   ⟨12541,2,2, -1,3⟩,
   ⟨12541,2,2,1, -3⟩,
   ⟨12541,2,2,3, -1⟩,
   ⟨12541,3, -1, -2, -2⟩,
   ⟨12541,3, -1,2,2⟩,
   ⟨-4466,2, -4, -3, -3⟩,
   ⟨-4466,2, -4,3,3⟩,
   ⟨-4466,3,3, -4,2⟩,
   ⟨-4466,3,3, -2,4⟩,
   ⟨-4466,3,3,2, -4⟩,
   ⟨-4466,3,3,4, -2⟩,
   ⟨-4466,4, -2, -3, -3⟩,
   ⟨-4466,4, -2,3,3⟩,
   ⟨-7075,1,5, -2,2⟩,
   ⟨-7075,1,5,2, -2⟩,
   ⟨-7075,2, -2, -5, -1⟩,
   ⟨-7075,2, -2, -1, -5⟩,
   ⟨-7075,2, -2,1,5⟩,
   ⟨-7075,2, -2,5,1⟩,
   ⟨-7075,5,1, -2,2⟩,
   ⟨-7075,5,1,2, -2⟩,
   ⟨2920,2,5, -3,3⟩,
   ⟨2920,2,5,3, -3⟩,
   ⟨2920,3, -3, -5, -2⟩,
   ⟨2920,3, -3, -2, -5⟩,
   ⟨2920,3, -3,2,5⟩,
   ⟨2920,3, -3,5,2⟩,
   ⟨2920,5,2, -3,3⟩,
   ⟨2920,5,2,3, -3⟩,
   ⟨18200,1, -2, -3, -1⟩,
   ⟨18200,1, -2, -1, -3⟩,
   ⟨18200,1, -2,1,3⟩,
   ⟨18200,1, -2,3,1⟩,
   ⟨18200,1,3, -2,1⟩,
   ⟨18200,1,3, -1,2⟩,
   ⟨18200,1,3,1, -2⟩,
   ⟨18200,1,3,2, -1⟩,
   ⟨18200,2, -1, -3, -1⟩,
   ⟨18200,2, -1, -1, -3⟩,
   ⟨18200,2, -1,1,3⟩,
   ⟨18200,2, -1,3,1⟩,
   ⟨18200,3,1, -2,1⟩,
   ⟨18200,3,1, -1,2⟩,
   ⟨18200,3,1,1, -2⟩,
   ⟨18200,3,1,2, -1⟩]

abbrev Slot:=Fin rows.length

def entry (j:Slot):=rows[j.val]

theorem unimodular (j:Slot):
    (entry j).a * (entry j).b + (entry j).c * (entry j).d = 1:=by
  have h : ∀ r ∈ rows,r.a * r.b + r.c * r.d = 1:=by decide +kernel
  exact h (entry j) (List.getElem_mem j.isLt)

def moment (i j k l:ℕ):ℤ:=
  (rows.map fun r => r.w * r.a^i * r.b^j * r.c^k * r.d^l).sum

private lemma table0_0:
    moment 0 0 0 0 = 864000:=by decide +kernel

private lemma table2_0:
    moment 2 0 0 0 = 0 ∧
    moment 1 1 0 0 = 432000 ∧
    moment 1 0 1 0 = 0 ∧
    moment 1 0 0 1 = 0 ∧
    moment 0 2 0 0 = 0 ∧
    moment 0 1 1 0 = 0:=by decide +kernel

private lemma table2_1:
    moment 0 1 0 1 = 0 ∧
    moment 0 0 2 0 = 0 ∧
    moment 0 0 1 1 = 432000 ∧
    moment 0 0 0 2 = 0:=by decide +kernel

private lemma table4_0:
    moment 4 0 0 0 = 0 ∧
    moment 3 1 0 0 = 0 ∧
    moment 3 0 1 0 = 0 ∧
    moment 3 0 0 1 = 0 ∧
    moment 2 2 0 0 = 288000 ∧
    moment 2 1 1 0 = 0:=by decide +kernel

private lemma table4_1:
    moment 2 1 0 1 = 0 ∧
    moment 2 0 2 0 = 0 ∧
    moment 2 0 1 1 = 0 ∧
    moment 2 0 0 2 = 0 ∧
    moment 1 3 0 0 = 0 ∧
    moment 1 2 1 0 = 0:=by decide +kernel

private lemma table4_2:
    moment 1 2 0 1 = 0 ∧
    moment 1 1 2 0 = 0 ∧
    moment 1 1 1 1 = 144000 ∧
    moment 1 1 0 2 = 0 ∧
    moment 1 0 3 0 = 0 ∧
    moment 1 0 2 1 = 0:=by decide +kernel

private lemma table4_3:
    moment 1 0 1 2 = 0 ∧
    moment 1 0 0 3 = 0 ∧
    moment 0 4 0 0 = 0 ∧
    moment 0 3 1 0 = 0 ∧
    moment 0 3 0 1 = 0 ∧
    moment 0 2 2 0 = 0:=by decide +kernel

private lemma table4_4:
    moment 0 2 1 1 = 0 ∧
    moment 0 2 0 2 = 0 ∧
    moment 0 1 3 0 = 0 ∧
    moment 0 1 2 1 = 0 ∧
    moment 0 1 1 2 = 0 ∧
    moment 0 1 0 3 = 0:=by decide +kernel

private lemma table4_5:
    moment 0 0 4 0 = 0 ∧
    moment 0 0 3 1 = 0 ∧
    moment 0 0 2 2 = 288000 ∧
    moment 0 0 1 3 = 0 ∧
    moment 0 0 0 4 = 0:=by decide +kernel

lemma table6_0:
    moment 6 0 0 0 = 0 ∧
    moment 5 1 0 0 = 0 ∧
    moment 5 0 1 0 = 0 ∧
    moment 5 0 0 1 = 0 ∧
    moment 4 2 0 0 = 0 ∧
    moment 4 1 1 0 = 0:=by decide +kernel

lemma table6_1:
    moment 4 1 0 1 = 0 ∧
    moment 4 0 2 0 = 0 ∧
    moment 4 0 1 1 = 0 ∧
    moment 4 0 0 2 = 0 ∧
    moment 3 3 0 0 = 216000 ∧
    moment 3 2 1 0 = 0:=by decide +kernel

lemma table6_2:
    moment 3 2 0 1 = 0 ∧
    moment 3 1 2 0 = 0 ∧
    moment 3 1 1 1 = 0 ∧
    moment 3 1 0 2 = 0 ∧
    moment 3 0 3 0 = 0 ∧
    moment 3 0 2 1 = 0:=by decide +kernel

lemma table6_3:
    moment 3 0 1 2 = 0 ∧
    moment 3 0 0 3 = 0 ∧
    moment 2 4 0 0 = 0 ∧
    moment 2 3 1 0 = 0 ∧
    moment 2 3 0 1 = 0 ∧
    moment 2 2 2 0 = 0:=by decide +kernel

lemma table6_4:
    moment 2 2 1 1 = 72000 ∧
    moment 2 2 0 2 = 0 ∧
    moment 2 1 3 0 = 0 ∧
    moment 2 1 2 1 = 0 ∧
    moment 2 1 1 2 = 0 ∧
    moment 2 1 0 3 = 0:=by decide +kernel

lemma table6_5:
    moment 2 0 4 0 = 0 ∧
    moment 2 0 3 1 = 0 ∧
    moment 2 0 2 2 = 0 ∧
    moment 2 0 1 3 = 0 ∧
    moment 2 0 0 4 = 0 ∧
    moment 1 5 0 0 = 0:=by decide +kernel

lemma table6_6:
    moment 1 4 1 0 = 0 ∧
    moment 1 4 0 1 = 0 ∧
    moment 1 3 2 0 = 0 ∧
    moment 1 3 1 1 = 0 ∧
    moment 1 3 0 2 = 0 ∧
    moment 1 2 3 0 = 0:=by decide +kernel

lemma table6_7:
    moment 1 2 2 1 = 0 ∧
    moment 1 2 1 2 = 0 ∧
    moment 1 2 0 3 = 0 ∧
    moment 1 1 4 0 = 0 ∧
    moment 1 1 3 1 = 0 ∧
    moment 1 1 2 2 = 72000:=by decide +kernel

lemma table6_8:
    moment 1 1 1 3 = 0 ∧
    moment 1 1 0 4 = 0 ∧
    moment 1 0 5 0 = 0 ∧
    moment 1 0 4 1 = 0 ∧
    moment 1 0 3 2 = 0 ∧
    moment 1 0 2 3 = 0:=by decide +kernel

lemma table6_9:
    moment 1 0 1 4 = 0 ∧
    moment 1 0 0 5 = 0 ∧
    moment 0 6 0 0 = 0 ∧
    moment 0 5 1 0 = 0 ∧
    moment 0 5 0 1 = 0 ∧
    moment 0 4 2 0 = 0:=by decide +kernel

lemma table6_10:
    moment 0 4 1 1 = 0 ∧
    moment 0 4 0 2 = 0 ∧
    moment 0 3 3 0 = 0 ∧
    moment 0 3 2 1 = 0 ∧
    moment 0 3 1 2 = 0 ∧
    moment 0 3 0 3 = 0:=by decide +kernel

lemma table6_11:
    moment 0 2 4 0 = 0 ∧
    moment 0 2 3 1 = 0 ∧
    moment 0 2 2 2 = 0 ∧
    moment 0 2 1 3 = 0 ∧
    moment 0 2 0 4 = 0 ∧
    moment 0 1 5 0 = 0:=by decide +kernel

lemma table6_12:
    moment 0 1 4 1 = 0 ∧
    moment 0 1 3 2 = 0 ∧
    moment 0 1 2 3 = 0 ∧
    moment 0 1 1 4 = 0 ∧
    moment 0 1 0 5 = 0 ∧
    moment 0 0 6 0 = 0:=by decide +kernel

lemma table6_13:
    moment 0 0 5 1 = 0 ∧
    moment 0 0 4 2 = 0 ∧
    moment 0 0 3 3 = 216000 ∧
    moment 0 0 2 4 = 0 ∧
    moment 0 0 1 5 = 0 ∧
    moment 0 0 0 6 = 0:=by decide +kernel

variable {F:Type*} [CommRing F]

def coeff (r:Row) (i j k l:ℕ):F:=
  (r.w:F) * (r.a:F)^i * (r.b:F)^j * (r.c:F)^k * (r.d:F)^l

lemma sum_coeff (i j k l:ℕ) (z:F):
    (∑ s:Slot,coeff (entry s) i j k l * z) = (moment i j k l:F) * z:=by
  rw [← Finset.sum_mul]
  unfold moment
  rw [← List.ofFn_getElem_eq_map,Fin.sum_ofFn,Int.cast_sum]
  simp only [entry,coeff,Int.cast_mul,Int.cast_pow]

def form (r:Row) (x y z t:F):F:=
  (r.a:F)*x + (r.b:F)*y + (r.c:F)*z + (r.d:F)*t

theorem mass:(∑ s:Slot,((entry s).w:F)) = 864000:=by
  simpa only [coeff,pow_zero,mul_one,table0_0,Int.cast_ofNat] using sum_coeff 0 0 0 0 (1:F)

theorem degree2 (x y z t:F):
    (∑ s:Slot,((entry s).w:F) * form (entry s) x y z t ^ 2) =
      864000 * (x*y+z*t)^1:=by
  calc
    _ = ∑ s:Slot,(
        coeff (entry s) 2 0 0 0 * (x^2) +
        coeff (entry s) 1 1 0 0 * (2*x*y) +
        coeff (entry s) 1 0 1 0 * (2*x*z) +
        coeff (entry s) 1 0 0 1 * (2*x*t) +
        coeff (entry s) 0 2 0 0 * (y^2) +
        coeff (entry s) 0 1 1 0 * (2*y*z) +
        coeff (entry s) 0 1 0 1 * (2*y*t) +
        coeff (entry s) 0 0 2 0 * (z^2) +
        coeff (entry s) 0 0 1 1 * (2*z*t) +
        coeff (entry s) 0 0 0 2 * (t^2)):=by
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold form coeff
      ring
    _ = _:=by
      simp only [Finset.sum_add_distrib,sum_coeff,table2_0,table2_1,
        Int.cast_zero,Int.cast_ofNat,zero_mul,zero_add,add_zero]
      ring

theorem degree4 (x y z t:F):
    (∑ s:Slot,((entry s).w:F) * form (entry s) x y z t ^ 4) =
      1728000 * (x*y+z*t)^2:=by
  calc
    _ = ∑ s:Slot,(
        coeff (entry s) 4 0 0 0 * (x^4) +
        coeff (entry s) 3 1 0 0 * (4*x^3*y) +
        coeff (entry s) 3 0 1 0 * (4*x^3*z) +
        coeff (entry s) 3 0 0 1 * (4*x^3*t) +
        coeff (entry s) 2 2 0 0 * (6*x^2*y^2) +
        coeff (entry s) 2 1 1 0 * (12*x^2*y*z) +
        coeff (entry s) 2 1 0 1 * (12*x^2*y*t) +
        coeff (entry s) 2 0 2 0 * (6*x^2*z^2) +
        coeff (entry s) 2 0 1 1 * (12*x^2*z*t) +
        coeff (entry s) 2 0 0 2 * (6*x^2*t^2) +
        coeff (entry s) 1 3 0 0 * (4*x*y^3) +
        coeff (entry s) 1 2 1 0 * (12*x*y^2*z) +
        coeff (entry s) 1 2 0 1 * (12*x*y^2*t) +
        coeff (entry s) 1 1 2 0 * (12*x*y*z^2) +
        coeff (entry s) 1 1 1 1 * (24*x*y*z*t) +
        coeff (entry s) 1 1 0 2 * (12*x*y*t^2) +
        coeff (entry s) 1 0 3 0 * (4*x*z^3) +
        coeff (entry s) 1 0 2 1 * (12*x*z^2*t) +
        coeff (entry s) 1 0 1 2 * (12*x*z*t^2) +
        coeff (entry s) 1 0 0 3 * (4*x*t^3) +
        coeff (entry s) 0 4 0 0 * (y^4) +
        coeff (entry s) 0 3 1 0 * (4*y^3*z) +
        coeff (entry s) 0 3 0 1 * (4*y^3*t) +
        coeff (entry s) 0 2 2 0 * (6*y^2*z^2) +
        coeff (entry s) 0 2 1 1 * (12*y^2*z*t) +
        coeff (entry s) 0 2 0 2 * (6*y^2*t^2) +
        coeff (entry s) 0 1 3 0 * (4*y*z^3) +
        coeff (entry s) 0 1 2 1 * (12*y*z^2*t) +
        coeff (entry s) 0 1 1 2 * (12*y*z*t^2) +
        coeff (entry s) 0 1 0 3 * (4*y*t^3) +
        coeff (entry s) 0 0 4 0 * (z^4) +
        coeff (entry s) 0 0 3 1 * (4*z^3*t) +
        coeff (entry s) 0 0 2 2 * (6*z^2*t^2) +
        coeff (entry s) 0 0 1 3 * (4*z*t^3) +
        coeff (entry s) 0 0 0 4 * (t^4)):=by
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold form coeff
      ring
    _ = _:=by
      simp only [Finset.sum_add_distrib,sum_coeff,table4_0,table4_1,table4_2,table4_3,table4_4,table4_5,
        Int.cast_zero,Int.cast_ofNat,zero_mul,zero_add,add_zero]
      ring

end BX.Tag.Design
end

section
/- BXRuleSixB with unused declarations omitted and local symbols made explicit. -/
namespace BX.Tag.Design

variable {F:Type*} [CommRing F]

theorem degree6 (x y z t:F):
    (∑ s:Slot,((entry s).w:F) * form (entry s) x y z t ^ 6) =
      4320000 * (x*y+z*t)^3:=by
  calc
    _ = ∑ s:Slot,(
        coeff (entry s) 6 0 0 0 * (x^6) +
        coeff (entry s) 5 1 0 0 * (6*x^5*y) +
        coeff (entry s) 5 0 1 0 * (6*x^5*z) +
        coeff (entry s) 5 0 0 1 * (6*x^5*t) +
        coeff (entry s) 4 2 0 0 * (15*x^4*y^2) +
        coeff (entry s) 4 1 1 0 * (30*x^4*y*z) +
        coeff (entry s) 4 1 0 1 * (30*x^4*y*t) +
        coeff (entry s) 4 0 2 0 * (15*x^4*z^2) +
        coeff (entry s) 4 0 1 1 * (30*x^4*z*t) +
        coeff (entry s) 4 0 0 2 * (15*x^4*t^2) +
        coeff (entry s) 3 3 0 0 * (20*x^3*y^3) +
        coeff (entry s) 3 2 1 0 * (60*x^3*y^2*z) +
        coeff (entry s) 3 2 0 1 * (60*x^3*y^2*t) +
        coeff (entry s) 3 1 2 0 * (60*x^3*y*z^2) +
        coeff (entry s) 3 1 1 1 * (120*x^3*y*z*t) +
        coeff (entry s) 3 1 0 2 * (60*x^3*y*t^2) +
        coeff (entry s) 3 0 3 0 * (20*x^3*z^3) +
        coeff (entry s) 3 0 2 1 * (60*x^3*z^2*t) +
        coeff (entry s) 3 0 1 2 * (60*x^3*z*t^2) +
        coeff (entry s) 3 0 0 3 * (20*x^3*t^3) +
        coeff (entry s) 2 4 0 0 * (15*x^2*y^4) +
        coeff (entry s) 2 3 1 0 * (60*x^2*y^3*z) +
        coeff (entry s) 2 3 0 1 * (60*x^2*y^3*t) +
        coeff (entry s) 2 2 2 0 * (90*x^2*y^2*z^2) +
        coeff (entry s) 2 2 1 1 * (180*x^2*y^2*z*t) +
        coeff (entry s) 2 2 0 2 * (90*x^2*y^2*t^2) +
        coeff (entry s) 2 1 3 0 * (60*x^2*y*z^3) +
        coeff (entry s) 2 1 2 1 * (180*x^2*y*z^2*t) +
        coeff (entry s) 2 1 1 2 * (180*x^2*y*z*t^2) +
        coeff (entry s) 2 1 0 3 * (60*x^2*y*t^3) +
        coeff (entry s) 2 0 4 0 * (15*x^2*z^4) +
        coeff (entry s) 2 0 3 1 * (60*x^2*z^3*t) +
        coeff (entry s) 2 0 2 2 * (90*x^2*z^2*t^2) +
        coeff (entry s) 2 0 1 3 * (60*x^2*z*t^3) +
        coeff (entry s) 2 0 0 4 * (15*x^2*t^4) +
        coeff (entry s) 1 5 0 0 * (6*x*y^5) +
        coeff (entry s) 1 4 1 0 * (30*x*y^4*z) +
        coeff (entry s) 1 4 0 1 * (30*x*y^4*t) +
        coeff (entry s) 1 3 2 0 * (60*x*y^3*z^2) +
        coeff (entry s) 1 3 1 1 * (120*x*y^3*z*t) +
        coeff (entry s) 1 3 0 2 * (60*x*y^3*t^2) +
        coeff (entry s) 1 2 3 0 * (60*x*y^2*z^3) +
        coeff (entry s) 1 2 2 1 * (180*x*y^2*z^2*t) +
        coeff (entry s) 1 2 1 2 * (180*x*y^2*z*t^2) +
        coeff (entry s) 1 2 0 3 * (60*x*y^2*t^3) +
        coeff (entry s) 1 1 4 0 * (30*x*y*z^4) +
        coeff (entry s) 1 1 3 1 * (120*x*y*z^3*t) +
        coeff (entry s) 1 1 2 2 * (180*x*y*z^2*t^2) +
        coeff (entry s) 1 1 1 3 * (120*x*y*z*t^3) +
        coeff (entry s) 1 1 0 4 * (30*x*y*t^4) +
        coeff (entry s) 1 0 5 0 * (6*x*z^5) +
        coeff (entry s) 1 0 4 1 * (30*x*z^4*t) +
        coeff (entry s) 1 0 3 2 * (60*x*z^3*t^2) +
        coeff (entry s) 1 0 2 3 * (60*x*z^2*t^3) +
        coeff (entry s) 1 0 1 4 * (30*x*z*t^4) +
        coeff (entry s) 1 0 0 5 * (6*x*t^5) +
        coeff (entry s) 0 6 0 0 * (y^6) +
        coeff (entry s) 0 5 1 0 * (6*y^5*z) +
        coeff (entry s) 0 5 0 1 * (6*y^5*t) +
        coeff (entry s) 0 4 2 0 * (15*y^4*z^2) +
        coeff (entry s) 0 4 1 1 * (30*y^4*z*t) +
        coeff (entry s) 0 4 0 2 * (15*y^4*t^2) +
        coeff (entry s) 0 3 3 0 * (20*y^3*z^3) +
        coeff (entry s) 0 3 2 1 * (60*y^3*z^2*t) +
        coeff (entry s) 0 3 1 2 * (60*y^3*z*t^2) +
        coeff (entry s) 0 3 0 3 * (20*y^3*t^3) +
        coeff (entry s) 0 2 4 0 * (15*y^2*z^4) +
        coeff (entry s) 0 2 3 1 * (60*y^2*z^3*t) +
        coeff (entry s) 0 2 2 2 * (90*y^2*z^2*t^2) +
        coeff (entry s) 0 2 1 3 * (60*y^2*z*t^3) +
        coeff (entry s) 0 2 0 4 * (15*y^2*t^4) +
        coeff (entry s) 0 1 5 0 * (6*y*z^5) +
        coeff (entry s) 0 1 4 1 * (30*y*z^4*t) +
        coeff (entry s) 0 1 3 2 * (60*y*z^3*t^2) +
        coeff (entry s) 0 1 2 3 * (60*y*z^2*t^3) +
        coeff (entry s) 0 1 1 4 * (30*y*z*t^4) +
        coeff (entry s) 0 1 0 5 * (6*y*t^5) +
        coeff (entry s) 0 0 6 0 * (z^6) +
        coeff (entry s) 0 0 5 1 * (6*z^5*t) +
        coeff (entry s) 0 0 4 2 * (15*z^4*t^2) +
        coeff (entry s) 0 0 3 3 * (20*z^3*t^3) +
        coeff (entry s) 0 0 2 4 * (15*z^2*t^4) +
        coeff (entry s) 0 0 1 5 * (6*z*t^5) +
        coeff (entry s) 0 0 0 6 * (t^6)):=by
      refine Finset.sum_congr rfl fun s _ => ?_
      unfold form coeff
      ring
    _ = _:=by
      simp only [Finset.sum_add_distrib,sum_coeff,table6_0,table6_1,table6_2,table6_3,table6_4,table6_5,table6_6,table6_7,table6_8,table6_9,table6_10,table6_11,table6_12,table6_13,
        Int.cast_zero,Int.cast_ofNat,zero_mul,zero_add,add_zero]
      ring

end BX.Tag.Design
end

section
/- BXRuleSixC with unused declarations omitted and local symbols made explicit. -/
noncomputable section
namespace BX.Tag.Design

def mat (s:Slot):Matrix (Fin 2) (Fin 2) ℤ:=
  !![(entry s).a,(entry s).c; -(entry s).d,(entry s).b]

theorem det_mat (s:Slot):(mat s).det = 1:=by
  rw [mat,Matrix.det_fin_two_of,mul_neg,sub_neg_eq_add]
  exact unimodular s

abbrev M (F:Type*):=Matrix (Fin 2) (Fin 2) F
variable {F:Type*} [CommRing F]

def rot (s:Slot):M F:=(mat s).map (Int.castRingHom F)

theorem det_rot (s:Slot):(rot s:M F).det = 1:=by
  change ((Int.castRingHom F).mapMatrix (mat s)).det = 1
  rw [← RingHom.map_det,det_mat,map_one]

def translate (s:Slot) (X:M F):F:=
  ((mat s).map (Int.castRingHom F) * X).trace

lemma translate_eq (s:Slot) (X:M F):
    translate s X = form (entry s) (X 0 0) (X 1 1) (X 1 0) (-X 0 1):=by
  rw [translate,Matrix.trace_fin_two,Matrix.mul_apply,Matrix.mul_apply,
    Fin.sum_univ_two,Fin.sum_univ_two]
  change ((entry s).a:F)*X 0 0 + ((entry s).c:F)*X 1 0 +
    (((-(entry s).d:ℤ):F)*X 0 1 + ((entry s).b:F)*X 1 1) = _
  rw [Int.cast_neg,form]
  ring

def value (X:M F):F:=
  X.trace ^ 6 - 8 * X.trace ^ 4 * X.det + 20 * X.trace ^ 2 * X.det ^ 2 - 9 * X.det ^ 3

theorem trace2 (X:M F):
    (∑ s:Slot,((entry s).w:F) * translate s X ^ 2) = 864000 * X.det ^ 1:=by
  simp only [translate_eq,degree2,Matrix.det_fin_two]
  ring

theorem trace4 (X:M F):
    (∑ s:Slot,((entry s).w:F) * translate s X ^ 4) = 1728000 * X.det ^ 2:=by
  simp only [translate_eq,degree4,Matrix.det_fin_two]
  ring

theorem trace6 (X:M F):
    (∑ s:Slot,((entry s).w:F) * translate s X ^ 6) = 4320000 * X.det ^ 3:=by
  simp only [translate_eq,degree6,Matrix.det_fin_two]
  ring

theorem cancel (X:M F):
    (∑ s:Slot,((entry s).w:F) * value (rot s * X)) = 0:=by
  calc
    _ = ∑ s:Slot,(
        ((entry s).w:F) * translate s X ^ 6 -
        ((entry s).w * translate s X ^ 4) * (8*X.det) +
        ((entry s).w * translate s X ^ 2) * (20*X.det^2) -
        (entry s).w * (9*X.det^3)):=by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [value,Matrix.det_mul,det_rot,one_mul]
      unfold rot translate
      ring
    _ = 0:=by
      rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,trace6,trace4,trace2,mass]
      ring

end BX.Tag.Design
end
end

section
/- BXTagSpan with unused declarations omitted and local symbols made explicit. -/
noncomputable section
namespace BX.Tag.Span
open Polynomial

local instance:Fact (Nat.Prime 5):=⟨by decide⟩

variable {G:Type*} [Group G] (ρ:G →* (Matrix (Fin 2) (Fin 2) ℤ_[5]))

/-- The determinant-one congruence class already contains the distinct
determinants of all nonnegative powers of the given element. -/
private theorem poly_zero (h31 : ∃ g,(ρ g).det = 31) (p:Polynomial ℚ_[5])
    (hz : ∀ g:G,PadicInt.toZModPow 1 (ρ g).det = 1 → p.eval ((ρ g).det:ℚ_[5]) = 0):
    p = 0:=by
  obtain ⟨g,hg⟩:=h31
  have hi:Function.Injective (fun k:ℕ => (31:ℚ_[5])^k):=by
    intro j k hjk
    apply (pow_right_strictMono₀ (by decide:1 < (31:ℕ))).injective
    change (31:ℚ_[5])^j = (31:ℚ_[5])^k at hjk
    exact_mod_cast hjk
  apply p.eq_zero_of_infinite_isRoot
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨k,rfl⟩
  have hk:=hz (g^k) (by
    rw [map_pow,Matrix.det_pow,hg,map_pow,map_ofNat,
      show (31:ZMod (5^1)) = 1 by decide,one_pow])
  rw [map_pow,Matrix.det_pow,hg,PadicInt.coe_pow] at hk
  exact hk

/-- The determinant powers retain full rank on the congruence class. -/
theorem det_zero (h31 : ∃ g,(ρ g).det = 31) {u:ℕ} (b:Fin u → ℚ_[5])
    (hz : ∀ g:G,PadicInt.toZModPow 1 (ρ g).det = 1 →
      (∑ j:Fin u,b j * ((ρ g).det:ℚ_[5])^j.val) = 0):b = 0:=by
  have h:=poly_zero ρ h31 (∑ j:Fin u,C (b j) * X ^ j.val) (by
    intro g hg
    simpa only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X] using hz g hg)
  funext j
  have hc:=congrArg (fun p:Polynomial ℚ_[5] => p.coeff j.val) h
  simpa [finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj] using hc

private def diag (t:ℤ_[5]):(Matrix (Fin 2) (Fin 2) ℤ_[5]) := !![t,0; 0,1]

private lemma diag_one:diag 1 = 1:=by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,Matrix.one_apply]

private def line (g:G) (d:ℤ_[5]):(Matrix (Fin 2) (Fin 2) ℤ_[5]):=ρ g * diag ((ρ g⁻¹).det * d)

private lemma line_det (g:G) (d:ℤ_[5]):(line ρ g d).det = d:=by
  have hd (t:ℤ_[5]):(diag t).det = t:=by simp [diag,Matrix.det_fin_two_of]
  rw [line,Matrix.det_mul,hd, ← mul_assoc, ← Matrix.det_mul, ← map_mul,
    mul_inv_cancel,map_one,Matrix.det_one,one_mul]

private lemma line_self (g:G):line ρ g (ρ g).det = ρ g:=by
  rw [line, ← Matrix.det_mul, ← map_mul,inv_mul_cancel,map_one,Matrix.det_one,
    diag_one,mul_one]

private lemma line_trace (g:G) (d:ℤ_[5]) (H:(Matrix (Fin 2) (Fin 2) ℤ_[5])):
    (line ρ g d * H).trace =
      (H * ρ g) 0 0 * ((ρ g⁻¹).det * d) + (H * ρ g) 1 1:=by
  rw [line,Matrix.trace_mul_cycle,Matrix.trace_fin_two]
  simp [Matrix.mul_apply,Fin.sum_univ_two,diag]

private def sectionPoly (g:G) (H:(Matrix (Fin 2) (Fin 2) ℤ_[5])):Polynomial ℚ_[5]:=
  let T:=C ((H * ρ g) 0 0:ℚ_[5]) * (C ((ρ g⁻¹).det:ℚ_[5]) * X) + C ((H * ρ g) 1 1:ℚ_[5])
  let D:=X * C (H.det:ℚ_[5])
  T^6 - 8*T^4*D + 20*T^2*D^2 - 9*D^3

private lemma eval_section (value:(Matrix (Fin 2) (Fin 2) ℤ_[5]) → ℤ_[5])
    (hvalue : ∀ V:(Matrix (Fin 2) (Fin 2) ℤ_[5]),value V =
      V.trace^6 - 8*V.trace^4*V.det + 20*V.trace^2*V.det^2 - 9*V.det^3)
    (g:G) (d:ℤ_[5]) (H:(Matrix (Fin 2) (Fin 2) ℤ_[5])):
    (sectionPoly ρ g H).eval (d:ℚ_[5]) = (value (line ρ g d * H):ℚ_[5]):=by
  rw [hvalue,line_trace,Matrix.det_mul,line_det]
  simp only [sectionPoly,eval_add,eval_sub,eval_pow,eval_mul,eval_X,eval_C,
    eval_ofNat,PadicInt.coe_pow,PadicInt.coe_mul,PadicInt.coe_add,PadicInt.coe_sub]
  <;> rfl

/-- Vary the determinant along one integral matrix line, then specialize
back to the original matrix. -/
theorem extend_value
    (hdet : ∀ g:G, ∀ x:(Matrix (Fin 2) (Fin 2) ℤ_[5]),x.det = (ρ g).det → ∃ h,ρ h = x)
    (h31 : ∃ g,(ρ g).det = 31) (value:(Matrix (Fin 2) (Fin 2) ℤ_[5]) → ℤ_[5])
    (hvalue : ∀ V:(Matrix (Fin 2) (Fin 2) ℤ_[5]),value V =
      V.trace^6 - 8*V.trace^4*V.det + 20*V.trace^2*V.det^2 - 9*V.det^3)
    {ι:Type*} [Fintype ι] (H:ι → (Matrix (Fin 2) (Fin 2) ℤ_[5])) (c:ι → ℚ_[5])
    (hz : ∀ g:G,PadicInt.toZModPow 1 (ρ g).det = 1 →
      (∑ i,c i * (value (ρ g * H i):ℚ_[5])) = 0) (g:G):
    (∑ i,c i * (value (ρ g * H i):ℚ_[5])) = 0:=by
  let p := ∑ i,C (c i) * sectionPoly ρ g (H i)
  have he (d:ℤ_[5]):
      p.eval (d:ℚ_[5]) = ∑ i,c i * (value (line ρ g d * H i):ℚ_[5]):=by
    simp only [p,eval_finsetSum,eval_mul,eval_C,eval_section ρ value hvalue]
  have hp:p = 0:=by
    apply poly_zero ρ h31
    intro t ht
    obtain ⟨h,hh⟩:=hdet t _ (line_det ρ g (ρ t).det)
    rw [he, ← hh]
    exact hz h (by rw [hh,line_det]; exact ht)
  have hs:=he (ρ g).det
  rw [line_self,hp,eval_zero] at hs
  exact hs.symm

end BX.Tag.Span
end
end

section
/- BXTagSep with unused declarations omitted and local symbols made explicit. -/
noncomputable section
open Finset
namespace BX.Tag.Design
local instance:Fact (Nat.Prime 5):=⟨by decide⟩

variable {G ι:Type*} [Group G] [Fintype ι] (ρ:G →* M ℤ_[5])

lemma weighted_zero (X:M ℤ_[5]):
    (∑ s:Slot,((entry s).w:ℚ_[5]) * (value (F:=ℤ_[5]) (rot s * X):ℚ_[5])) = 0:=by
  have h:=congrArg (algebraMap ℤ_[5] ℚ_[5]) (cancel X)
  simpa only [map_sum,map_mul,map_intCast,map_zero,PadicInt.algebraMap_apply] using h

theorem separate (H:ι → M ℤ_[5]) (c:ι → ℚ_[5]) (X:M ℤ_[5]) (v:ℚ_[5])
    (h : ∀ s:Slot,(∑ i,c i * (value (F:=ℤ_[5]) (rot s * X * H i):ℚ_[5])) + v = 0):
    v = 0:=by
  let w:=fun s:Slot => ((entry s).w:ℚ_[5])
  have ht:(∑ s:Slot,w s * ((∑ i,c i * (value (F:=ℤ_[5]) (rot s * X * H i):ℚ_[5])) + v)) = 0:=
    sum_eq_zero fun s _ => by rw [h s,mul_zero]
  have hsum : ∑ s:Slot,w s = 864000:=mass
  simp only [mul_add,sum_add_distrib,Finset.mul_sum] at ht
  rw [← Finset.sum_mul,hsum] at ht
  have h0:(∑ s:Slot, ∑ i,w s * (c i * (value (F:=ℤ_[5]) (rot s * X * H i):ℚ_[5]))) = 0:=by
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    simp_rw [mul_left_comm (w _) (c i),Matrix.mul_assoc]
    rw [← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (weighted_zero (X * H i))
  rw [h0,zero_add] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

theorem independent
    (hdet : ∀ g:G, ∀ x:M ℤ_[5],x.det = (ρ g).det → ∃ h,ρ h = x)
    (h31 : ∃ g,(ρ g).det = 31)
    (H:ι → M ℤ_[5])
    (lin : ∀ c:ι → ℚ_[5],(∀ g,(∑ i,c i * (value (F:=ℤ_[5]) (ρ g * H i):ℚ_[5])) = 0) → c = 0)
    {u:ℕ} (c:ι → ℚ_[5]) (b:Fin u → ℚ_[5])
    (hz : ∀ g,PadicInt.toZModPow 1 (ρ g).det = 1 →
      (∑ i,c i * (value (F:=ℤ_[5]) (ρ g * H i):ℚ_[5])) +
      (∑ j,b j * ((ρ g).det:ℚ_[5])^j.val) = 0):c = 0 ∧ b = 0:=by
  have hv (g:G) (hg:PadicInt.toZModPow 1 (ρ g).det = 1):
      (∑ j,b j * ((ρ g).det:ℚ_[5])^j.val) = 0:=by
    apply separate H c (ρ g)
    intro s
    have de:(rot s * ρ g).det = (ρ g).det:=by rw [Matrix.det_mul,det_rot,one_mul]
    obtain ⟨t,ht⟩:=hdet g _ de
    have hdt:(ρ t).det = (ρ g).det:=(congrArg Matrix.det ht).trans de
    have hs:=hz t (by rwa [hdt])
    rwa [hdt,ht] at hs
  refine ⟨lin c (Span.extend_value ρ hdet h31 (value (F:=ℤ_[5])) (fun _ => rfl) H c ?_),
    Span.det_zero ρ h31 b hv⟩
  intro g hg
  simpa only [hv g hg,add_zero] using hz g hg

end BX.Tag.Design
end
end

section
/- BXTagPivot with unused declarations omitted and local symbols made explicit. -/
namespace BX.Tag.Pivot

variable {G H ι K:Type*} [Field K] [Fintype ι]

private theorem spans (f:G → ι → K) (S:G → Prop)
    (h : ∀ c:ι → K,(∀ g,S g → (∑ i,c i * f g i) = 0) → c = 0):
    Submodule.span K (Set.range (fun g:{x // S x} => f g.1)) = ⊤:=by
  by_contra hn
  have hs:Submodule.span K (Set.range (fun g:{x // S x} => f g.1)) < ⊤:=
    lt_top_iff_ne_top.mpr hn
  obtain ⟨φ,hne,hφ⟩:=
    Submodule.exists_dual_map_eq_bot_of_lt_top hs inferInstance
  let c:=fun i => φ (Pi.basisFun K ι i)
  have he (x:ι → K):(∑ i,c i * x i) = φ x:=by
    have hx:=congrArg φ ((Pi.basisFun K ι).sum_repr x)
    simp only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul] at hx
    exact (Finset.sum_congr rfl (fun i _ => mul_comm (c i) (x i))).trans hx
  have hc:c = 0:=by
    apply h
    intro g hg
    rw [he, ← Submodule.mem_bot K, ← hφ,Submodule.mem_map]
    exact ⟨f g,Submodule.subset_span ⟨⟨g,hg⟩,rfl⟩,rfl⟩
  apply hne
  apply LinearMap.ext
  intro x
  rw [← he,hc]
  simp

variable [DecidableEq ι]

/-- A separating family supplies a square sample with independent columns.
Only points satisfying the prescribed predicate are used. -/
theorem columns (f:G → ι → K) (S:G → Prop)
    (h : ∀ c:ι → K,(∀ g,S g → (∑ i,c i * f g i) = 0) → c = 0):
    ∃ p:ι → G,(∀ i,S (p i)) ∧ (Matrix.of (fun j i => f (p i) j)).det ≠ 0:=by
  let v:=fun g:{x // S x} => f g.1
  obtain ⟨κ,a,_,hs,hi⟩:=exists_linearIndependent' K v
  have ht:Submodule.span K (Set.range v) = ⊤:=spans f S h
  let b:=Module.Basis.mk hi (by rw [hs,ht])
  let e:=(Pi.basisFun K ι).indexEquiv b
  refine ⟨fun i => (a (e i)).1,fun i => (a (e i)).2, ?_⟩
  apply Matrix.nonsingular_iff_det_ne_zero.mp
  apply Matrix.Nonsingular.of_linearIndependent_col
  exact hi.comp e e.injective

/-- Evaluation at finitely many points detects a linearly independent
family of functions even when the original domain is infinite. -/
theorem evaluation (f:ι → G → K) (h:LinearIndependent K f):
    ∃ p:ι → G,(Matrix.of (fun j i => f j (p i))).det ≠ 0:=by
  have hs : ∀ c:ι → K,(∀ g:G,True → (∑ i,c i * f i g) = 0) → c = 0:=by
    intro c hc
    apply funext
    apply Fintype.linearIndependent_iff.mp h c
    funext g
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hc g trivial
  obtain ⟨p,_,hp⟩:=columns (fun g i => f i g) (fun _ => True) hs
  exact ⟨p,hp⟩

/-- Select rows from the original finite-rank family, then select columns
by evaluation. Both index sets have size equal to the rank. -/
theorem sample (f:H → G → K) [Module.Finite K (Submodule.span K (Set.range f))]:
    ∃ (t:Fin (Module.finrank K (Submodule.span K (Set.range f))) → H)
      (x:Fin (Module.finrank K (Submodule.span K (Set.range f))) → G),
      LinearIndependent K (f ∘ t) ∧
      Submodule.span K (Set.range (f ∘ t)) = Submodule.span K (Set.range f) ∧
      (Matrix.of (fun i j => f (t i) (x j))).det ≠ 0:=by
  obtain ⟨v,hv,hs,hi⟩:=Submodule.exists_fun_fin_finrank_span_eq K (Set.range f)
  let t:=fun i => Classical.choose (hv i)
  have he:f ∘ t = v:=funext fun i => Classical.choose_spec (hv i)
  obtain ⟨x,hx⟩:=evaluation (f ∘ t) (he.symm ▸ hi)
  exact ⟨t,x,he.symm ▸ hi,by rw [he,hs],hx⟩

theorem augment {u:ℕ} (f:G → ι → K) (d:G → Fin u → K) (S:G → Prop)
    (h : ∀ c:ι → K, ∀ b:Fin u → K,(∀ g,S g →
      (∑ i,c i * f g i) + (∑ j,b j * d g j) = 0) → c = 0 ∧ b = 0):
    ∃ p:(ι ⊕ Fin u) → G,(∀ i,S (p i)) ∧
      (Matrix.of (fun j i => Sum.elim (f (p i)) (d (p i)) j)).det ≠ 0:=by
  apply columns (fun g => Sum.elim (f g) (d g)) S
  intro v hv
  obtain ⟨hc,hb⟩:=h (fun i => v (.inl i)) (fun j => v (.inr j)) (by
    intro g hg
    simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using hv g hg)
  funext j
  cases j with
  | inl i => exact congrFun hc i
  | inr i => exact congrFun hb i

theorem augment_fin {r u:ℕ} (f:G → Fin r → K) (d:G → Fin u → K) (S:G → Prop)
    (h : ∀ c:Fin r → K, ∀ b:Fin u → K,(∀ g,S g →
      (∑ i,c i * f g i) + (∑ j,b j * d g j) = 0) → c = 0 ∧ b = 0):
    ∃ p:Fin (r+u) → G,(∀ i,S (p i)) ∧
      (Matrix.of (fun j i => Sum.elim (f (p i)) (d (p i)) (finSumFinEquiv.symm j))).det ≠ 0:=by
  obtain ⟨q,hq,ht⟩:=augment f d S h
  let M:=Matrix.of (fun j i => Sum.elim (f (q i)) (d (q i)) j)
  let e:Fin (r+u) ≃ Fin r ⊕ Fin u:=finSumFinEquiv.symm
  refine ⟨q ∘ e,fun i => hq (e i), ?_⟩
  change (M.submatrix e e).det ≠ 0
  rw [Matrix.det_submatrix_equiv_self]
  exact ht

end BX.Tag.Pivot
end

section
/- BXTagCut with unused declarations omitted and local symbols made explicit. -/
namespace BX.Tag

open Filter
open scoped ContDiff Topology

noncomputable section

private def step (x:ℝ):ℂ:=Real.smoothTransition x

private theorem smooth_step:ContDiff ℝ ∞ step:=
  Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff

private theorem step_zero {x:ℝ} (hx:x ≤ 0):step x = 0:=by
  rw [step,Real.smoothTransition.zero_of_nonpos hx,Complex.ofReal_zero]

private theorem step_one {x:ℝ} (hx:1 ≤ x):step x = 1:=by
  rw [step,Real.smoothTransition.one_of_one_le hx,Complex.ofReal_one]

private theorem bounded_step (j:ℕ) : ∃ C:ℝ,0 < C ∧
    ∀ x:ℝ, ‖iteratedDeriv j step x‖ ≤ C:=by
  have hc:=(contDiff_infty.mp smooth_step j).continuous_iteratedDeriv' j
  obtain ⟨C,hC⟩:=(isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hpos:0 < max C 1:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨max C 1,hpos,fun x => ?_⟩
  by_cases hl:x < 0
  · have h:step =ᶠ[𝓝 x] (fun _ => (0:ℂ)):=by
      filter_upwards [gt_mem_nhds hl] with z hz using step_zero hz.le
    rw [h.iteratedDeriv_eq j,iteratedDeriv_const]
    split <;> rw [norm_zero] <;> exact hpos.le
  by_cases hr:1 < x
  · have h:step =ᶠ[𝓝 x] (fun _ => (1:ℂ)):=by
      filter_upwards [lt_mem_nhds hr] with z hz using step_one hz.le
    rw [h.iteratedDeriv_eq j,iteratedDeriv_const]
    split
    · rw [norm_one]
      exact le_max_right _ _
    · rw [norm_zero]
      exact hpos.le
  exact (hC x ⟨not_lt.mp hl,not_lt.mp hr⟩).trans (le_max_left _ _)

private theorem common_bound (k:ℕ) : ∃ C:ℝ,0 < C ∧
    ∀ j ≤ k, ∀ x:ℝ, ‖iteratedDeriv j step x‖ ≤ C:=by
  induction k with
  | zero =>
    obtain ⟨C,hC,h⟩:=bounded_step 0
    exact ⟨C,hC,fun j hj => (Nat.eq_zero_of_le_zero hj) ▸ h⟩
  | succ k ih =>
    obtain ⟨C,hC,h⟩:=ih
    obtain ⟨D,_,hd⟩:=bounded_step (k+1)
    refine ⟨max C D,lt_of_lt_of_le hC (le_max_left _ _),fun j hj x => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hj'
    · exact (hd x).trans (le_max_right _ _)
    · exact (h j (Nat.le_of_lt_succ hj') x).trans (le_max_left _ _)

private def ramp (c h x:ℝ):ℂ:=step (h⁻¹ * (x - c))

private theorem smooth_ramp (c h:ℝ):ContDiff ℝ ∞ (ramp c h):=
  smooth_step.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

private theorem ramp_bound {j k:ℕ} (hj:j ≤ k) {C:ℝ} (hc:0 < C)
    (hC : ∀ x, ‖iteratedDeriv j step x‖ ≤ C) {h:ℝ} (hh:0 < h) (hu:h ≤ 1)
    (c x:ℝ) : ‖iteratedDeriv j (ramp c h) x‖ ≤ C / h^k:=by
  have hs:=contDiff_infty.mp smooth_step j
  have hd:iteratedDeriv j (ramp c h) x =
      (h⁻¹)^j • iteratedDeriv j step (h⁻¹ * (x - c)):=by
    rw [show ramp c h = fun z => (fun t => step (h⁻¹ * t)) (z - c) from rfl,
        iteratedDeriv_comp_sub_const j (fun t => step (h⁻¹ * t)) c,
        iteratedDeriv_comp_const_smul hs h⁻¹]
  rw [hd,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (inv_pos.mpr hh) _),
    inv_pow,inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right (hC _) (pow_pos hh _).le).trans
    (div_le_div_of_nonneg_left hc.le (pow_pos hh _) (pow_le_pow_of_le_one hh.le hu hj))

private theorem ramp_zero {c h x:ℝ} (hh:0 < h) (hx:x ≤ c):
    ramp c h x = 0:=
  step_zero (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hh).le (sub_nonpos.mpr hx))

private theorem ramp_one {c h x:ℝ} (hh:0 < h) (hx:c + h ≤ x):
    ramp c h x = 1:=by
  apply step_one
  rw [inv_mul_eq_div,le_div_iff₀ hh,one_mul]
  linarith

/-- A difference of translated steps includes the endpoints even when they coincide. -/
theorem cutoff (k:ℕ) : ∃ C:ℝ,0 < C ∧ ∀ a b h:ℝ,
    -1 ≤ a → a ≤ b → b ≤ 1 → 0 < h → h ≤ 1 →
    ∃ ψ:ℝ → ℂ,ContDiff ℝ ∞ ψ ∧ Function.support ψ ⊆ Set.Icc (-2) 2 ∧
      (∀ x:ℝ, ‖ψ x‖ ≤ 1) ∧
      (∀ x:ℝ,a ≤ x → x ≤ b → ψ x = 1) ∧
      (∀ x:ℝ,x ≤ a-h ∨ b+h ≤ x → ψ x = 0) ∧
      (∀ j ≤ k, ∀ x:ℝ, ‖iteratedDeriv j ψ x‖ ≤ C / h^k):=by
  obtain ⟨C,hc,hC⟩:=common_bound k
  refine ⟨C+C,add_pos hc hc, ?_⟩
  intro a b h ha hab hb hh hu
  let ψ:=ramp (a-h) h - ramp b h
  have hout (x:ℝ) (hx:x ≤ a-h ∨ b+h ≤ x):ψ x = 0:=by
    change ramp (a-h) h x - ramp b h x = 0
    rcases hx with hl | hr
    · rw [ramp_zero hh hl,ramp_zero hh (show x ≤ b by linarith),sub_self]
    · rw [ramp_one hh (show a-h+h ≤ x by linarith),ramp_one hh hr,sub_self]
  refine ⟨ψ,(smooth_ramp _ _).sub (smooth_ramp _ _), ?_, ?_, ?_,hout, ?_⟩
  · intro x hx
    change ψ x ≠ 0 at hx
    have hl:=lt_of_not_ge (fun hx':x ≤ a-h => hx (hout _ (.inl hx')))
    have hr:=lt_of_not_ge (fun hx':b+h ≤ x => hx (hout _ (.inr hx')))
    exact ⟨by linarith,by linarith⟩
  · intro x
    change ‖((Real.smoothTransition (h⁻¹ * (x - (a-h))):ℝ):ℂ) -
      ((Real.smoothTransition (h⁻¹ * (x-b)):ℝ):ℂ)‖ ≤ 1
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor
    · exact neg_le_sub_iff_le_add.mpr
        (le_trans (Real.smoothTransition.le_one _) (le_add_of_nonneg_left
          (Real.smoothTransition.nonneg _)))
    · exact (sub_le_self _ (Real.smoothTransition.nonneg _)).trans
        (Real.smoothTransition.le_one _)
  · intro x hax hxb
    change ramp (a-h) h x - ramp b h x = 1
    rw [ramp_one hh (show a-h+h ≤ x by linarith),ramp_zero hh hxb,sub_zero]
  · intro j hj x
    have hleft:=(contDiff_infty.mp (smooth_ramp (a-h) h) j).contDiffAt (x:=x)
    have hright:=(contDiff_infty.mp (smooth_ramp b h) j).contDiffAt (x:=x)
    rw [show ψ = ramp (a-h) h - ramp b h from rfl,iteratedDeriv_sub hleft hright,add_div]
    exact (norm_sub_le _ _).trans
      (add_le_add (ramp_bound hj hc (hC j hj) hh hu _ _) (ramp_bound hj hc (hC j hj) hh hu _ _))

end

end BX.Tag
end

section
/- BXTagCutBox with unused declarations omitted and local symbols made explicit. -/
namespace BX.Tag

open scoped ContDiff

private theorem log_right {T V h n:ℝ}
    (ht:0 < T) (hv:0 < V) (hV:V ≤ 2*T) (hh:0 < h) (hu:h ≤ 1/4)
    (hn:0 < n) (hr:V + 4*h*T ≤ n):
    Real.log (V/T) + h ≤ Real.log (n/T):=by
  have hs:0 ≤ 4*T - V - 4*h*T:=by
    linarith [mul_le_mul_of_nonneg_right hu ht.le]
  have hratio:V / n ≤ 1 - h:=by
    apply (div_le_iff₀ hn).mpr
    calc
      V ≤ (1-h) * (V + 4*h*T):=by linarith [mul_nonneg hh.le hs]
      _ ≤ (1-h) * n:=mul_le_mul_of_nonneg_left hr (by linarith)
  have he:=Real.log_le_sub_one_of_pos (div_pos hv hn)
  rw [Real.log_div hv.ne' hn.ne'] at he
  rw [Real.log_div hv.ne' ht.ne',Real.log_div hn.ne' ht.ne']
  linarith

/-- On a real box the left endpoint, when integral, is charged to the left edge. -/
theorem cutoff_box (k:ℕ) : ∃ C:ℝ,0 < C ∧ ∀ T V h:ℝ,
    2 ≤ T → T ≤ V → V ≤ 2*T → 0 < h → h ≤ 1/4 →
    ∃ ψ:ℝ → ℂ,ContDiff ℝ ∞ ψ ∧ Function.support ψ ⊆ Set.Icc (-2) 2 ∧
      (∀ x:ℝ, ‖ψ x‖ ≤ 1) ∧
      (∀ n:ℝ,T ≤ n → n ≤ V → ψ (Real.log (n/T)) = 1) ∧
      (∀ n:ℝ,0 < n → n ≤ T-2*h*T ∨ V+4*h*T ≤ n → ψ (Real.log (n/T)) = 0) ∧
      (∀ j ≤ k, ∀ x:ℝ, ‖iteratedDeriv j ψ x‖ ≤ C / h^k) ∧
      (∀ n:ℕ,0 < n → ‖ψ (Real.log ((n:ℝ)/T)) -
        (if (n:ℝ) ∈ Set.Ioc T V then (1:ℂ) else 0)‖ ≤ 1) ∧
      (∀ n:ℕ,0 < n → ψ (Real.log ((n:ℝ)/T)) ≠
        (if (n:ℝ) ∈ Set.Ioc T V then (1:ℂ) else 0) →
        (n:ℝ) ∈ Set.Icc (T-2*h*T) T ∨ (n:ℝ) ∈ Set.Icc V (V+4*h*T)):=by
  obtain ⟨C,hc,H⟩:=cutoff k
  refine ⟨C,hc,?_⟩
  intro T V h hT hTV hV hh hu
  have ht:0 < T:=by linarith
  have hv:=ht.trans_le hTV
  have ha:0 ≤ Real.log (V/T):=
    Real.log_nonneg ((le_div_iff₀ ht).mpr (by simpa using hTV))
  have hb:Real.log (V/T) ≤ 1:=by
    have h1:V / T ≤ 2:=(div_le_iff₀ ht).mpr hV
    linarith [Real.log_le_sub_one_of_pos (div_pos hv ht)]
  obtain ⟨ψ,hψ,hs,hm,h1,h0,hd⟩:=
    H 0 (Real.log (V/T)) h (by norm_num) ha hb hh (by linarith)
  have hin (n:ℝ) (hn:T ≤ n) (hy:n ≤ V):ψ (Real.log (n/T)) = 1:=by
    refine h1 _ (Real.log_nonneg ((le_div_iff₀ ht).mpr (by simpa using hn))) ?_
    exact Real.log_le_log (div_pos (ht.trans_le hn) ht) (div_le_div_of_nonneg_right hy ht.le)
  have hout (n:ℝ) (hn:0 < n) (hz:n ≤ T-2*h*T ∨ V+4*h*T ≤ n):
      ψ (Real.log (n/T)) = 0:=by
    apply h0
    rcases hz with hl | hr
    · left
      have hr0:n / T ≤ 1-h:=by
        apply (div_le_iff₀ ht).mpr
        linarith [mul_nonneg hh.le ht.le]
      linarith [Real.log_le_sub_one_of_pos (div_pos hn ht)]
    · exact Or.inr (log_right ht hv hV hh hu hn hr)
  refine ⟨ψ,hψ,hs,hm,hin,hout,hd,?_,?_⟩
  · intro n _
    split
    · next hn => rw [hin _ hn.1.le hn.2,sub_self,norm_zero]; exact zero_le_one
    · rw [sub_zero]
      exact hm _
  · intro n hn hne
    have hn':0 < (n:ℝ):=by exact_mod_cast hn
    by_cases hi:(n:ℝ) ∈ Set.Ioc T V
    · exact (hne ((hin _ hi.1.le hi.2).trans (if_pos hi).symm)).elim
    rw [if_neg hi] at hne
    by_cases hl:(n:ℝ) ≤ T
    · exact Or.inl ⟨(lt_of_not_ge (fun he => hne (hout _ hn' (.inl he)))).le,hl⟩
    · exact Or.inr ⟨(lt_of_not_ge (fun he => hi ⟨lt_of_not_ge hl,he⟩)).le,
        (lt_of_not_ge (fun he => hne (hout _ hn' (.inr he)))).le⟩

end BX.Tag
end

section
/- BXTagRim with unused declarations omitted and local symbols made explicit. -/
open Finset
open scoped ContDiff
noncomputable section
namespace BX.Tag

def price (f:ℕ → ℝ) (n:ℕ):ℝ:=(n:ℝ)^2 * Real.log n * f n

def priceTest (f:ℕ → ℝ) (T:ℕ) (ψ:ℝ → ℂ):ℂ:=
  ∑ n ∈ Icc 2 (3*T),(price f n:ℂ) * ψ (Real.log ((n:ℝ)/T))

def BoxTest (k:ℕ) (f:ℕ → ℝ) (T:ℕ):Prop:=
  ∀ ψ:ℝ → ℂ,ContDiff ℝ ∞ ψ → Function.support ψ ⊆ Set.Icc (-2) 2 →
   (∀ n:ℕ,3*T < n → ψ (Real.log ((n:ℝ)/T)) = 0) →
   ∀ R:ℝ,0 ≤ R → (∀ j ≤ k, ∀ x:ℝ, ‖iteratedDeriv j ψ x‖ ≤ R) →
   ‖priceTest f T ψ‖ ≤ (T:ℝ)^(11/4:ℝ) * R

private lemma card_edge {a b:ℝ} (h:a ≤ b):
    ((Icc ⌈a⌉₊ ⌊b⌋₊).card:ℝ) ≤ b - a + 1:=by
  by_cases ht : ⌈a⌉₊ ≤ ⌊b⌋₊
  · rw [Nat.card_Icc,Nat.cast_sub (by omega : ⌈a⌉₊ ≤ ⌊b⌋₊+1),Nat.cast_add,Nat.cast_one]
    by_cases hb:0 ≤ b
    · linarith only [Nat.floor_le hb,Nat.le_ceil a]
    · rw [Nat.floor_of_nonpos (le_of_not_ge hb),Nat.cast_zero]
      linarith only [h,Nat.cast_nonneg (α:=ℝ) ⌈a⌉₊]
  rw [Icc_eq_empty_of_lt (lt_of_not_ge ht),card_empty,Nat.cast_zero]
  linarith

def rim (T V:ℕ) (h:ℝ):Finset ℕ:=
  Icc ⌈(T:ℝ)-2*h*T⌉₊ ⌊(T:ℝ)⌋₊ ∪ Icc ⌈(V:ℝ)⌉₊ ⌊(V:ℝ)+4*h*T⌋₊

lemma rim_card (T V:ℕ) {h:ℝ} (hh:0 < h):
    ((rim T V h).card:ℝ) ≤ 6*h*T + 2:=by
  refine ((Nat.cast_le (α:=ℝ)).mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add (card_edge (sub_le_self _ (by positivity)))
    (card_edge (le_add_of_nonneg_right (by positivity)))).trans ?_
  linarith

private lemma in_rim {n T V:ℕ} {h:ℝ}
    (he:(n:ℝ) ∈ Set.Icc ((T:ℝ)-2*h*T) (T:ℝ) ∨
          (n:ℝ) ∈ Set.Icc (V:ℝ) ((V:ℝ)+4*h*T)):n ∈ rim T V h:=by
  apply mem_union.mpr
  rcases he with he | he
  · exact .inl (mem_Icc.mpr ⟨Nat.ceil_le.mpr he.1,Nat.le_floor he.2⟩)
  · exact .inr (mem_Icc.mpr ⟨Nat.ceil_le.mpr he.1,Nat.le_floor he.2⟩)

private lemma price_bound {f:ℕ → ℝ} (hf : ∀ n, |f n| ≤ 9) {n T:ℕ} (ht:2 ≤ T)
    (hn:n ∈ Icc 2 (3*T)):
    ‖(price f n:ℂ)‖ ≤ 243 * ((T:ℝ)^2 * Real.log T):=by
  obtain ⟨hn,hb⟩:=mem_Icc.mp hn
  have hn1:(1:ℝ) ≤ n:=by exact_mod_cast (by omega:1 ≤ n)
  have ht1:(1:ℝ) ≤ T:=by exact_mod_cast (by omega:1 ≤ T)
  have hlog:Real.log n ≤ 3 * Real.log T:=by
    rw [show (3:ℝ) * Real.log T = Real.log ((T:ℝ)^3) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by linarith) (by
      have hc:3*T ≤ T^3:=by
        have:3 ≤ T^2:=by nlinarith
        calc
          _ ≤ T^2*T:=Nat.mul_le_mul_right _ this
          _ = _:=by ring
      exact_mod_cast hb.trans hc)
  rw [Complex.norm_real,Real.norm_eq_abs,price,abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg _),abs_of_nonneg (Real.log_nonneg hn1)]
  have hs:=Real.log_nonneg ht1
  calc
    _ ≤ (3*(T:ℝ))^2 * (3 * Real.log T) * 9:=by
      have hn3:(n:ℝ) ≤ 3 * (T:ℝ):=by exact_mod_cast hb
      exact mul_le_mul (mul_le_mul (by gcongr) hlog (Real.log_nonneg hn1) (by positivity))
        (hf n) (abs_nonneg _) (by positivity)
    _ = _:=by ring

lemma rim_bound {f:ℕ → ℝ} (hf : ∀ n, |f n| ≤ 9)
    {T V:ℕ} (ht:2 ≤ T) (hv:V ≤ 2*T) {h:ℝ} (hh:0 < h)
    (ψ:ℝ → ℂ)
    (herr : ∀ n:ℕ,0 < n → ‖ψ (Real.log ((n:ℝ)/T)) -
      (if (n:ℝ) ∈ Set.Ioc (T:ℝ) V then (1:ℂ) else 0)‖ ≤ 1)
    (hedge : ∀ n:ℕ,0 < n → ψ (Real.log ((n:ℝ)/T)) ≠
      (if (n:ℝ) ∈ Set.Ioc (T:ℝ) V then (1:ℂ) else 0) →
      (n:ℝ) ∈ Set.Icc ((T:ℝ)-2*h*T) (T:ℝ) ∨
      (n:ℝ) ∈ Set.Icc (V:ℝ) ((V:ℝ)+4*h*T)):
    |∑ n ∈ Ioc T V,price f n| ≤ ‖priceTest f T ψ‖ +
      (6*h*T+2) * (243 * ((T:ℝ)^2 * Real.log T)):=by
  let I:=Icc 2 (3*T)
  let g (n:ℕ):ℂ:=if (n:ℝ) ∈ Set.Ioc (T:ℝ) V then 1 else 0
  let w (n:ℕ):=(price f n:ℂ) * (ψ (Real.log ((n:ℝ)/T)) - g n)
  have hg:(↑(∑ n ∈ Ioc T V,price f n):ℂ) = ∑ n ∈ I,(price f n:ℂ) * g n:=by
    have hI:I.filter (fun n:ℕ => (n:ℝ) ∈ Set.Ioc (T:ℝ) V) = Ioc T V:=by
      ext n
      simp [I,Set.mem_Ioc]
      omega
    rw [Complex.ofReal_sum, ← hI,sum_filter]
    exact sum_congr rfl fun n _ => by simp [g]
  have hw:priceTest f T ψ - (↑(∑ n ∈ Ioc T V,price f n):ℂ) =
      ∑ n ∈ I ∩ rim T V h,w n:=by
    rw [hg,priceTest,← sum_sub_distrib]
    have he:(∑ n ∈ I,w n) = ∑ n ∈ I ∩ rim T V h,w n:=by
      symm
      refine sum_subset inter_subset_left (fun n hn hn' => ?_)
      have hp:=(mem_Icc.mp hn).1
      have he:ψ (Real.log ((n:ℝ)/T)) = g n:=by
        by_contra hne
        exact hn' (mem_inter.mpr ⟨hn,in_rim (hedge n (by omega) hne)⟩)
      simp [w,he]
    rw [← he]
    exact sum_congr rfl fun _ _ => (mul_sub ..).symm
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  refine (norm_le_norm_add_norm_sub (priceTest f T ψ) _).trans ?_
  rw [hw]
  apply add_le_add_right
  let D:=243 * ((T:ℝ)^2 * Real.log T)
  have hD:0 ≤ D:=by
    have:=Real.log_natCast_nonneg T
    unfold D
    positivity
  calc
    _ ≤ ∑ _ ∈ I ∩ rim T V h,D:=by
      refine norm_sum_le_of_le _ fun n hn => ?_
      have hi:=(mem_inter.mp hn).1
      have hp:=(mem_Icc.mp hi).1
      dsimp only [w]
      rw [norm_mul]
      exact (mul_le_mul (price_bound hf ht hi) (herr n (by omega))
        (norm_nonneg _) hD).trans (mul_one D).le
    _ ≤ _:=by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr
        (card_le_card inter_subset_right)).trans (rim_card T V hh)) hD

end BX.Tag
end
end
