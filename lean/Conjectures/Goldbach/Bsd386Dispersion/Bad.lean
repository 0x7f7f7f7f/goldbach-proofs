import Conjectures.Goldbach.Bsd386Dispersion.Sum
import Mathlib
import Conjectures.Goldbach.Bsd386Dispersion.Volume010
import Conjectures.Goldbach.Bsd386Dispersion.Volume003
import Conjectures.Goldbach.Bsd386Dispersion.Volume084
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/

section
/- BXTagLocal with unused declarations omitted and local symbols made explicit. -/
open Finset Filter
open scoped ContDiff
noncomputable section
namespace BX.Tag

def beta (k:ℕ):ℝ:=1 / (4 * ((k:ℝ)+1))

lemma beta_pos (k:ℕ):0 < beta k:=by unfold beta; positivity
lemma beta_le (k:ℕ):beta k ≤ 1/4:=by
  unfold beta
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) k])

lemma test_cost (k:ℕ) {T:ℝ} (ht:0 < T) {C:ℝ} (hc:0 < C) (hl:1 ≤ Real.log T):
    T^(11/4:ℝ) * (C / (T^(-beta k))^k) ≤ C * T^(1-beta k) * (T^2 * Real.log T):=by
  have he:(11:ℝ)/4 + beta k * k = 1-beta k + 2:=by
    unfold beta
    field_simp
    ring
  calc
    _ = C * T^((11:ℝ)/4 + beta k * k):=by
      rw [Real.rpow_add ht,Real.rpow_mul_natCast ht.le,
        Real.rpow_neg ht.le,inv_pow,div_inv_eq_mul]
      ring
    _ = C * T^(1-beta k) * T^2:=by
      rw [he,Real.rpow_add ht,Real.rpow_two]
      ring
    _ ≤ _:=by
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg T) hl)
        (by positivity)

lemma width_cost (k:ℕ) {T:ℝ} (ht:1 ≤ T):
    6*T^(-beta k)*T+2 ≤ 8*T^(1-beta k):=by
  have h:=Real.one_le_rpow ht (show 0 ≤ 1-beta k by linarith [beta_le k])
  have ht':0 < T:=zero_lt_one.trans_le ht
  rw [sub_eq_add_neg,Real.rpow_add ht',Real.rpow_one] at h ⊢
  linarith

/-- A smooth estimate only at this scale gives every subinterval with this left end. -/
theorem box_to_plain (k:ℕ):
    ∃ A:ℝ,0 < A ∧ ∀ᶠ T:ℕ in atTop, ∀ f:ℕ → ℝ,
    (∀ n, |f n| ≤ 9) → BoxTest k f T → ∀ y:ℕ,T ≤ y → y ≤ 2*T →
    |∑ n ∈ Ioc T y,f n| ≤ A*(T:ℝ)^(1-beta k):=by
  obtain ⟨C,hc,H⟩:=cutoff_box k
  refine ⟨C+1944,by positivity, ?_⟩
  have hw:Tendsto (fun T:ℕ => (T:ℝ)^(beta k)) atTop atTop:=
    (tendsto_rpow_atTop (beta_pos k)).comp tendsto_natCast_atTop_atTop
  have hl:Tendsto (fun T:ℕ => Real.log T) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),hw.eventually_ge_atTop 4,
    hl.eventually_ge_atTop 1] with T ht hb hlog
  have ht':2 ≤ (T:ℝ):=by exact_mod_cast ht
  have hp:0 < (T:ℝ):=by linarith
  have hv:0 < Real.log T:=by linarith
  let h:=(T:ℝ)^(-beta k)
  have hh:0 < h:=by unfold h; positivity
  have hu:h ≤ 1/4:=by
    unfold h
    rw [Real.rpow_neg hp.le, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hb
  let D:=(T:ℝ)^2 * Real.log T
  let F:=(T:ℝ)^(1-beta k)
  have hd:0 < D:=by unfold D; positivity
  have hF:0 < F:=by unfold F; positivity
  intro f hf hs y hy hy'
  have hev : |∑ n ∈ Ioc T y,f n| ≤ (C+1944)*F*D / D:=by
    refine remove_price f T ht _ (by positivity) ?_ y hy hy'
    intro V hl hu'
    have htV:(V:ℝ) ≤ 2*T:=by exact_mod_cast hu'
    obtain ⟨ψ,hp',hs',_,_,hout,hder,herr,hedge⟩:=
      H T V h ht' (by exact_mod_cast hl) htV hh hu
    have hz (n:ℕ) (hn:3*T < n):ψ (Real.log ((n:ℝ)/T)) = 0:=by
      have hn':3*(T:ℝ) < n:=by exact_mod_cast hn
      exact hout n (by linarith) (.inr (by linarith [mul_le_mul_of_nonneg_right hu hp.le]))
    have h₁ : ‖priceTest f T ψ‖ ≤ C * F * D:=
      (hs ψ hp' hs' hz (C/h^k) (by positivity) hder).trans (test_cost k hp hc hlog)
    apply (rim_bound hf ht hu' hh ψ herr hedge).trans
    have h₂:6*h*T + 2 ≤ 8*F:=width_cost k (by linarith)
    have h₃:(6*h*T+2) * (243*D) ≤ 8*F * (243*D):=
      mul_le_mul_of_nonneg_right h₂ (by positivity)
    refine (add_le_add h₁ h₃).trans ?_
    exact le_of_eq (by ring)
  rwa [mul_div_cancel_right₀ _ hd.ne'] at hev

end BX.Tag
end
end

section
/- BXTagSample with unused declarations omitted and local symbols made explicit. -/
namespace BX.Tag.Pivot

variable {G H ι K:Type*} [Field K]

/-- If the chosen rows span the family, an invertible evaluation minor
makes restriction to those points injective on the entire span. -/
theorem inj_on [Fintype ι] [DecidableEq ι] (f:H → G → K) (t:ι → H) (x:ι → G)
    (hs:Submodule.span K (Set.range (f ∘ t)) = Submodule.span K (Set.range f))
    (hd:(Matrix.of fun i j => f (t i) (x j)).det ≠ 0):
    Set.InjOn (fun u:G → K => fun i => u (x i))
      (Submodule.span K (Set.range f):Set (G → K)):=by
  intro u hu v hv huv
  have hmem:u - v ∈ Submodule.span K (Set.range (f ∘ t)):=by
    rw [hs]
    exact Submodule.sub_mem _ hu hv
  obtain ⟨c,hc⟩:=(Submodule.mem_span_range_iff_exists_fun K).mp hmem
  have hz:c = 0:=by
    refine Matrix.eq_zero_of_vecMul_eq_zero
      (M:=Matrix.of fun i j => f (t i) (x j)) (v:=c) hd ?_
    funext j
    change (∑ i,c i * f (t i) (x j)) = 0
    have hj:u (x j) = v (x j):=congrFun huv j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      Pi.sub_apply,hj,sub_self]
      using congrFun hc (x j)
  apply sub_eq_zero.mp
  rw [← hc,hz]
  simp

theorem sample_injective (f:H → G → K) [Module.Finite K (Submodule.span K (Set.range f))]:
    ∃ (t:Fin (Module.finrank K (Submodule.span K (Set.range f))) → H)
      (x:Fin (Module.finrank K (Submodule.span K (Set.range f))) → G),
      LinearIndependent K (f ∘ t) ∧
      Submodule.span K (Set.range (f ∘ t)) = Submodule.span K (Set.range f) ∧
      (Matrix.of (fun i j => f (t i) (x j))).det ≠ 0 ∧
      Set.InjOn (fun u:G → K => fun i => u (x i))
        (Submodule.span K (Set.range f):Set (G → K)):=by
  obtain ⟨t,x,hi,hs,hd⟩:=sample f
  exact ⟨t,x,hi,hs,hd,inj_on f t x hs hd⟩

/-- The data in the order needed for the maximum determinant construction. -/
theorem sample_frame (f:H → G → K) [Module.Finite K (Submodule.span K (Set.range f))]:
    ∃ x:Fin (Module.finrank K (Submodule.span K (Set.range f))) → G,
      Set.InjOn (fun u:G → K => fun i => u (x i))
        (Submodule.span K (Set.range f):Set (G → K)) ∧
      ∃ p:Fin (Module.finrank K (Submodule.span K (Set.range f))) → H,
        (Matrix.of (fun i j => f (p i) (x j))).det ≠ 0:=by
  obtain ⟨p,x,_,_,hp,he⟩:=sample_injective f
  exact ⟨x,he,p,hp⟩

end BX.Tag.Pivot
end

section
/- BXTagBasis with unused declarations omitted and local symbols made explicit. -/
noncomputable section

namespace BX.Tag

open scoped Matrix

local instance:Fact (Nat.Prime 5):=⟨by decide⟩

variable {G:Type*} [Group G] (ρ:G →* Design.M ℤ_[5])

/-- The order of factors here is fixed before any change of variables on G. -/
def basisFunction (h g:G):ℚ_[5]:=
  (Design.value (F:=ℤ_[5]) (ρ g * ρ h):ℚ_[5])

private theorem value_map {R K:Type*} [CommRing R] [Field K]
    (φ:R →+* K) (A:Design.M R):φ (Design.value A) = value (A.map φ):=by
  simp only [Design.value,value,Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.map_apply,
    map_sub,map_add,map_mul,map_pow,map_ofNat]

private theorem basis_col:
    basisFunction ρ =
      col (fun g => (ρ g).map (algebraMap ℤ_[5] ℚ_[5]))
        (fun h => (ρ h).map (algebraMap ℤ_[5] ℚ_[5])):=by
  funext h g
  unfold col basisFunction
  rw [← PadicInt.algebraMap_apply,value_map,Matrix.map_mul]

theorem basis_one:basisFunction ρ 1 1 = 7:=by
  rw [basisFunction,map_one,one_mul, ← PadicInt.algebraMap_apply,value_map]
  norm_num [value,Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.one_apply]

theorem basis_finite:
    Module.Finite ℚ_[5] (Submodule.span ℚ_[5] (Set.range (basisFunction ρ))):=by
  rw [basis_col]
  exact col_finite _ _

theorem basis_finrank:
    Module.finrank ℚ_[5] (Submodule.span ℚ_[5] (Set.range (basisFunction ρ))) ≤ 84:=by
  rw [basis_col]
  exact col_finrank _ _

theorem basis_continuous [TopologicalSpace G] (hc:Continuous ρ) (g:G):
    Continuous fun t => basisFunction ρ t g:=by
  have hm:Continuous (fun t => ρ g * ρ t):=continuous_const.mul hc
  have ht:=hm.matrix_trace
  have hd:=hm.matrix_det
  have hv:Continuous (fun t => Design.value (ρ g * ρ t)):=by
    unfold Design.value
    exact ((((continuous_pow 6).comp ht).sub
      ((continuous_const.mul ((continuous_pow 4).comp ht)).mul hd)).add
      ((continuous_const.mul ((continuous_pow 2).comp ht)).mul
        ((continuous_pow 2).comp hd))).sub (continuous_const.mul ((continuous_pow 3).comp hd))
  exact (show Continuous (fun z:ℤ_[5] => (z:ℚ_[5])) from continuous_subtype_val).comp hv

omit [Group G] in
private theorem independent_of_minor {K:Type*} [Field K] {r:ℕ}
    (f:G → G → K) (x h:Fin r → G)
    (hd:(Matrix.of fun i j => f (h i) (x j)).det ≠ 0)
    (c:Fin r → K) (hz : ∀ g,(∑ i,c i * f (h i) g) = 0):c = 0:=by
  refine Matrix.eq_zero_of_vecMul_eq_zero
    (M:=Matrix.of fun i j => f (h i) (x j)) (v:=c) hd ?_
  funext j
  exact hz (x j)

private theorem rank_pos {r:ℕ} (h:Fin r → G) (row:G → Fin r → ℚ_[5])
    (hd : ∀ t g,basisFunction ρ t g = ∑ i,row t i * basisFunction ρ (h i) g):1 ≤ r:=by
  cases r with
  | zero =>
    have e:=hd 1 1
    norm_num [basis_one] at e
  | succ r => exact Nat.succ_le_succ (Nat.zero_le r)

/-- Choose evaluation points and rows simultaneously. No nontriviality
assumption on the representation is used. -/
theorem basis_frame [TopologicalSpace G] [CompactSpace G] (hc:Continuous ρ):
    ∃ r:ℕ,1 ≤ r ∧ r ≤ 84 ∧ ∃ x h:Fin r → G, ∃ row:G → Fin r → ℚ_[5],
      let U:=Matrix.of fun i j => basisFunction ρ (h i) (x j)
      U.det ≠ 0 ∧
      (∀ t,row t = (fun j => basisFunction ρ t (x j)) ᵥ* U⁻¹) ∧
      (∀ t i, ‖row t i‖ ≤ 1) ∧
      (∀ i j,row (h i) j = if i = j then 1 else 0) ∧
      (∀ t g,basisFunction ρ t g = ∑ i,row t i * basisFunction ρ (h i) g) ∧
      ∀ c:Fin r → ℚ_[5],(∀ g,(∑ i,c i * basisFunction ρ (h i) g) = 0) → c = 0:=by
  have:=basis_finite ρ
  obtain ⟨x,he,p,hp⟩:=Pivot.sample_frame (K:=ℚ_[5]) (basisFunction ρ)
  obtain ⟨h,row,hu,hr,hn,hi,hs⟩:=
    frame (basisFunction ρ) (basis_continuous ρ hc) x he p hp
  exact ⟨_,rank_pos ρ h row hs,basis_finrank ρ,x,h,row,hu,hr,hn,hi,hs,
    independent_of_minor (basisFunction ρ) x h hu⟩

end BX.Tag
end
end

section
/- BXTagAug with unused declarations omitted and local symbols made explicit. -/
noncomputable section
namespace BX.Tag.Design

local instance:Fact (Nat.Prime 5):=⟨by decide⟩

variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ρ:G →* M ℤ_[5]) {r:ℕ} (h:Fin r → G)

def column (g:G) (i:Fin r):ℤ_[5]:=value (ρ g⁻¹ * ρ (h i))

def augmentColumn (u:ℕ) (g:G) (j:Fin (r+u)):ℤ_[5]:=
  Sum.elim (column ρ h g) (fun t:Fin u => (ρ g⁻¹).det^t.val) (finSumFinEquiv.symm j)

theorem augment_pivots
    (hit : ∀ x:M ℤ_[5],x.det = 1 → ∃ g ∈ (commutator G).topologicalClosure,ρ g = x)
    (h31 : ∃ g,(ρ g).det = 31)
    (lin : ∀ c:Fin r → ℚ_[5],(∀ g,(∑ i,c i *
      (value (F:=ℤ_[5]) (ρ g * ρ (h i)):ℚ_[5])) = 0) → c = 0)
    (u:ℕ):
    ∃ p:Fin (r+u) → G,(∀ i,PadicInt.toZModPow 1 (ρ (p i)⁻¹).det = 1) ∧
      (Matrix.of (fun j i => augmentColumn ρ h u (p i) j)).det ≠ 0:=by
  have hf (g:G) (x:M ℤ_[5]) (hx:x.det = (ρ g).det) : ∃ t,ρ t = x:=by
    obtain ⟨t,ht,_⟩:=BX.Five.replace_comm ρ hit g x hx
    exact ⟨t,ht⟩
  let a:G → Fin r → ℚ_[5]:=fun g i => value (F:=ℤ_[5]) (ρ g * ρ (h i))
  let d:G → Fin u → ℚ_[5]:=fun g j => ((ρ g).det:ℚ_[5]) ^ j.val
  let S (g:G):=PadicInt.toZModPow 1 (ρ g).det = 1
  obtain ⟨t,ht,hn⟩:=Pivot.augment_fin a d S
    (fun c b => independent ρ hf h31 (fun i => ρ (h i)) lin c b)
  let p i:=(t i)⁻¹
  refine ⟨p,fun i => by simpa only [p,inv_inv] using ht i,?_⟩
  let D:=Matrix.of (fun j i => augmentColumn ρ h u (p i) j)
  let φ:=algebraMap ℤ_[5] ℚ_[5]
  have hh:φ.mapMatrix D =
      Matrix.of (fun j i => Sum.elim (a (t i)) (d (t i)) (finSumFinEquiv.symm j)):=by
    ext j i
    change φ (augmentColumn ρ h u (p i) j) = _
    simp only [augmentColumn,Matrix.of_apply]
    cases finSumFinEquiv.symm j with
    | inl v => simp only [Sum.elim_inl,column,p,inv_inv,a,φ,PadicInt.algebraMap_apply]
    | inr v => simp only [Sum.elim_inr,p,inv_inv,d,map_pow,φ,PadicInt.algebraMap_apply]
  intro hzero
  apply hn
  rw [← hh, ← RingHom.map_det,show D.det = 0 from hzero,map_zero]

theorem unit_value:value (1:M ℤ_[5]) = 7:=by
  simp only [value,Matrix.trace_one,Matrix.det_one,Fintype.card_fin]
  norm_num

end BX.Tag.Design
end
end

section
/- BXTagMod with unused declarations omitted and local symbols made explicit. -/
namespace BX.Tag.Mod
open scoped Matrix

local instance:Fact (Nat.Prime 5):=⟨by decide⟩

variable {ι:Type*} [Fintype ι]

/-- A single exponent clears all entries, including for an empty matrix. -/
theorem clear_matrix (N:Matrix ι ι ℚ_[5]):
    ∃ e:ℕ, ∃ B:Matrix ι ι ℤ_[5], ∀ i j,(B i j:ℚ_[5]) = (5:ℚ_[5])^e * N i j:=by
  let C:ℝ:=(∑ i, ∑ j, ‖N i j‖) + 1
  have hrow (i:ι):0 ≤ ∑ j, ‖N i j‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hC:0 < C:=add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => hrow i) zero_lt_one
  have hN (i j:ι) : ‖N i j‖ ≤ C:=by
    calc
      _ ≤ ∑ l, ‖N i l‖ := Finset.single_le_sum (fun l _ => norm_nonneg (N i l)) (Finset.mem_univ j)
      _ ≤ ∑ k, ∑ l, ‖N k l‖ := Finset.single_le_sum (fun k _ => hrow k) (Finset.mem_univ i)
      _ ≤ C:=le_add_of_nonneg_right zero_le_one
  have h5 : ‖(5:ℚ_[5])‖ < 1:=Padic.norm_p_lt_one (p:=5)
  obtain ⟨e,he⟩:=exists_pow_lt_of_lt_one (inv_pos.mpr hC) h5
  have hB (i j:ι) : ‖(5:ℚ_[5])^e * N i j‖ ≤ 1:=by
    rw [norm_mul,norm_pow]
    exact (mul_le_mul he.le (hN i j) (norm_nonneg _) (inv_pos.mpr hC).le).trans_eq
      (inv_mul_cancel₀ hC.ne')
  exact ⟨e,Matrix.of fun i j => (⟨(5:ℚ_[5])^e * N i j,hB i j⟩:ℤ_[5]),fun _ _ => rfl⟩

private lemma scaled (N:Matrix ι ι ℚ_[5]) (e:ℕ) (B:Matrix ι ι ℤ_[5])
    (he : ∀ i j,(B i j:ℚ_[5]) = (5:ℚ_[5])^e * N i j) (a:ι → ℤ_[5]) (j:ι) (x:ℤ_[5])
    (hx:(x:ℚ_[5]) = ((fun i => (a i:ℚ_[5])) ᵥ* N) j):
    (5:ℤ_[5])^e * x = (a ᵥ* B) j:=by
  apply PadicInt.coe_inj.mp
  rw [PadicInt.coe_mul,PadicInt.coe_pow,hx,Matrix.vecMul_apply_eq_sum,
    Matrix.vecMul_apply_eq_sum,PadicInt.coe_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PadicInt.coe_mul,he]
  exact mul_left_comm _ _ _

/-- Right multiplication loses at most the chosen denominator exponent.
Only the output coordinate being compared needs to be integral. -/
theorem row_congr_of_clear (N:Matrix ι ι ℚ_[5]) (e:ℕ) (B:Matrix ι ι ℤ_[5])
    (he : ∀ i j,(B i j:ℚ_[5]) = (5:ℚ_[5])^e * N i j) (s:ℕ) (a b:ι → ℤ_[5])
    (hab : ∀ i,PadicInt.toZModPow (s+e) (a i) = PadicInt.toZModPow (s+e) (b i))
    (j:ι) (x y:ℤ_[5])
    (hx:(x:ℚ_[5]) = ((fun i => (a i:ℚ_[5])) ᵥ* N) j)
    (hy:(y:ℚ_[5]) = ((fun i => (b i:ℚ_[5])) ᵥ* N) j):
    PadicInt.toZModPow s x = PadicInt.toZModPow s y:=by
  have hxy:PadicInt.toZModPow (s+e) ((5:ℤ_[5])^e * x) =
      PadicInt.toZModPow (s+e) ((5:ℤ_[5])^e * y):=by
    rw [scaled N e B he a j x hx,scaled N e B he b j y hy,
      Matrix.vecMul_apply_eq_sum,Matrix.vecMul_apply_eq_sum,map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_mul,hab i]
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton, ← mul_sub,Nat.add_comm s e,pow_add] at hxy
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]
  exact (mul_dvd_mul_iff_left (pow_ne_zero e (Nat.cast_ne_zero.mpr
    (by decide:(5:ℕ) ≠ 0):((5:ℕ):ℤ_[5]) ≠ 0))).mp hxy

theorem row_congr (N:Matrix ι ι ℚ_[5]):
    ∃ e:ℕ, ∀ s:ℕ, ∀ a b:ι → ℤ_[5],
      (∀ i,PadicInt.toZModPow (s+e) (a i) = PadicInt.toZModPow (s+e) (b i)) →
      ∀ j:ι, ∀ x y:ℤ_[5],
        (x:ℚ_[5]) = ((fun i => (a i:ℚ_[5])) ᵥ* N) j →
        (y:ℚ_[5]) = ((fun i => (b i:ℚ_[5])) ᵥ* N) j →
        PadicInt.toZModPow s x = PadicInt.toZModPow s y:=by
  obtain ⟨e,B,he⟩:=clear_matrix N
  exact ⟨e,row_congr_of_clear N e B he⟩

end BX.Tag.Mod
end

section
/- BXTagIntegral with unused declarations omitted and local symbols made explicit. -/
noncomputable section

namespace BX.Tag.Design

open scoped Matrix

local instance:Fact (Nat.Prime 5):=⟨by decide⟩

theorem map_value {R S:Type*} [CommRing R] [CommRing S] (φ:R →+* S) (X:M R):
    φ (value X) = value (X.map φ):=by
  simp only [value,Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.map_apply,
    map_sub,map_add,map_mul,map_pow,map_ofNat]

variable {G:Type*} [Group G] (ρ:G →* M ℤ_[5])

/-- Integral coordinates with a common precision loss for every finite level. -/
structure Table (r:ℕ) where
  h:Fin r → G
  row:G → Fin r → ℤ_[5]
  e:ℕ
  hit : ∀ i j,row (h i) j = if i = j then 1 else 0
  dot : ∀ t g,row t ⬝ᵥ column ρ h g = value (ρ g⁻¹ * ρ t)
  congr : ∀ (s:ℕ) (t t':G),
    (ρ t).map (PadicInt.toZModPow (s + e)) = (ρ t').map (PadicInt.toZModPow (s + e)) →
      ∀ j,PadicInt.toZModPow s (row t j) = PadicInt.toZModPow s (row t' j)
  lin : ∀ c:Fin r → ℚ_[5],(∀ g,(∑ i,c i * basisFunction ρ (h i) g) = 0) → c = 0

theorem get_table [TopologicalSpace G] [CompactSpace G] (hc:Continuous ρ):
    ∃ r:ℕ,1 ≤ r ∧ r ≤ 84 ∧ Nonempty (Table ρ r):=by
  obtain ⟨r,hr,h84,x,h,a,_,ha,hn,hi,hs,hl⟩:=basis_frame ρ hc
  let row (t:G) (i:Fin r):ℤ_[5]:=⟨a t i,hn t i⟩
  let U:=Matrix.of fun i j => basisFunction ρ (h i) (x j)
  let z (t:G) (j:Fin r):ℤ_[5]:=value (ρ (x j) * ρ t)
  obtain ⟨e,he⟩:=BX.Tag.Mod.row_congr U⁻¹
  refine ⟨r,hr,h84,⟨⟨h,row,e, ?_, ?_, ?_,hl⟩⟩⟩
  · intro i j
    apply PadicInt.coe_inj.mp
    change a (h i) j = ((if i = j then 1 else 0:ℤ_[5]):ℚ_[5])
    rw [hi]
    split <;> rfl
  · intro t g
    apply PadicInt.coe_inj.mp
    rw [dotProduct,PadicInt.coe_sum]
    simp only [PadicInt.coe_mul]
    exact (hs t g⁻¹).symm
  · intro s t t' hmod j
    have hz (i:Fin r):PadicInt.toZModPow (s + e) (z t i) =
        PadicInt.toZModPow (s + e) (z t' i):=by
      simp only [z,map_value,Matrix.map_mul,hmod]
    exact he s (z t) (z t') hz j (row t j) (row t' j)
      (congrFun (ha t) j) (congrFun (ha t') j)

end BX.Tag.Design
end
end

section
/- BXTagClear with unused declarations omitted and local symbols made explicit. -/
namespace BX.Tag.Mod
open scoped Matrix

local instance:Fact (Nat.Prime 5):=⟨by decide⟩

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

/-- Clear the inverse over the field and return the product identity
inside the integer ring. -/
theorem clear_inverse (A:Matrix ι ι ℤ_[5]) (hA:A.det ≠ 0):
    ∃ k:ℕ, ∃ D:Matrix ι ι ℤ_[5],D * A = (5:ℤ_[5])^k • (1:Matrix ι ι ℤ_[5]):=by
  let φ:=algebraMap ℤ_[5] ℚ_[5]
  have hM:(φ.mapMatrix A).det ≠ 0:=by
    rw [← RingHom.map_det]
    exact PadicInt.coe_ne_zero.mpr hA
  obtain ⟨k,D,hd⟩:=clear_matrix (φ.mapMatrix A)⁻¹
  have hD:φ.mapMatrix D = (5:ℚ_[5])^k • (φ.mapMatrix A)⁻¹:=by
    ext i j
    exact hd i j
  have hp:φ.mapMatrix ((5:ℤ_[5])^k • (1:Matrix ι ι ℤ_[5])) =
      (5:ℚ_[5])^k • (1:Matrix ι ι ℚ_[5]):=by
    ext i j
    change φ ((5:ℤ_[5])^k * (1:Matrix ι ι ℤ_[5]) i j) = (5:ℚ_[5])^k * (1:Matrix ι ι ℚ_[5]) i j
    rw [map_mul,map_pow,map_ofNat,Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  have he:φ.mapMatrix (D * A) = φ.mapMatrix ((5:ℤ_[5])^k • (1:Matrix ι ι ℤ_[5])):=by
    rw [map_mul,hD,Matrix.smul_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM),hp]
  refine ⟨k,D, ?_⟩
  apply Matrix.ext
  intro i j
  exact PadicInt.coe_inj.mp (congrArg (fun M:Matrix ι ι ℚ_[5] => M i j) he)

theorem exact_col (A:Matrix ι ι ℤ_[5]) (k:ℕ) (D:Matrix ι ι ℤ_[5])
    (hd:D * A = (5:ℤ_[5])^k • (1:Matrix ι ι ℤ_[5])) (i:ι):
    D *ᵥ (fun j => A j i) = (5:ℤ_[5])^k • Pi.single i 1:=by
  change D *ᵥ A.col i = _
  rw [← Matrix.mulVec_single_one,Matrix.mulVec_mulVec,hd,Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- An input column known to one more digit than the denominator yields
the corresponding coordinate vector modulo five after scaling. -/
theorem near_col (A:Matrix ι ι ℤ_[5]) (k:ℕ) (D:Matrix ι ι ℤ_[5])
    (hd:D * A = (5:ℤ_[5])^k • (1:Matrix ι ι ℤ_[5])) (i:ι) (x:ι → ℤ_[5])
    (hx : ∀ j,PadicInt.toZModPow (k+1) (x j) = PadicInt.toZModPow (k+1) (A j i)):
    ∃ v:ι → ℤ_[5],D *ᵥ x = (5:ℤ_[5])^k • v ∧
      ∀ j,(5:ℤ_[5]) ∣ v j - (if j = i then 1 else 0):=by
  have he (j:ι):(5:ℤ_[5])^(k+1) ∣ x j - A j i:=by
    have h:=hx j
    rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,PadicInt.ker_toZModPow,
      Ideal.mem_span_singleton] at h
    exact h
  let z:ι → ℤ_[5]:=fun j => Classical.choose (he j)
  have hvec:x = (fun j => A j i) + (5:ℤ_[5])^(k+1) • z:=by
    funext j
    exact (sub_eq_iff_eq_add.mp (Classical.choose_spec (he j))).trans (add_comm _ _)
  refine ⟨(Pi.single i 1:ι → ℤ_[5]) + (5:ℤ_[5]) • (D *ᵥ z), ?_, ?_⟩
  · rw [hvec,Matrix.mulVec_add,exact_col A k D hd i,Matrix.mulVec_smul,
      pow_succ,smul_add,mul_smul]
  · intro j
    have hj:(Pi.single i 1:ι → ℤ_[5]) j = if j = i then 1 else 0:=by
      by_cases h:j = i <;> simp [h]
    rw [Pi.add_apply,hj,add_sub_cancel_left,Pi.smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _

end BX.Tag.Mod
end

section
/- BXTagSpreadAlg with unused declarations omitted and local symbols made explicit. -/
noncomputable section
namespace BX.Tag.Join
open scoped Matrix

variable {r u:ℕ}
variable {R S:Type*} [CommRing R] [CommRing S]

def join (r u:ℕ) (S:Type*) [CommRing S]:
    ((Fin r → S) × (Fin u → S)) →ₗ[S] (Fin (r+u) → S) where
  toFun p j:=Sum.elim p.1 p.2 (finSumFinEquiv.symm j)
  map_add' x y:=by
    ext i
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply]
    cases finSumFinEquiv.symm i <;> rfl
  map_smul' c x:=by
    ext i
    simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,Pi.smul_apply]
    cases finSumFinEquiv.symm i <;> rfl

def read (r u:ℕ) (φ:R →+* S) (D:Matrix (Fin (r+u)) (Fin (r+u)) R):
    ((Fin r → S) × (Fin u → S)) →ₗ[S] (Fin (r+u) → S):=
  (Matrix.mulVecLin (D.map φ)).comp (join r u S)

theorem eval {φ:R →+* S} {D:Matrix (Fin (r+u)) (Fin (r+u)) R}
    (x:Fin r → R) (y:Fin u → R) (v:Fin (r+u) → R) (t:R)
    (h:D *ᵥ (fun j => Sum.elim x y (finSumFinEquiv.symm j)) = t • v):
    read r u φ D (φ ∘ x,φ ∘ y) = φ t • (φ ∘ v):=by
  let w:Fin (r+u) → R:=fun j => Sum.elim x y (finSumFinEquiv.symm j)
  have hz:join r u S (φ ∘ x,φ ∘ y) = φ ∘ w:=by
    funext j
    change Sum.elim (φ ∘ x) (φ ∘ y) (finSumFinEquiv.symm j) =
      φ (Sum.elim x y (finSumFinEquiv.symm j))
    cases finSumFinEquiv.symm j <;> rfl
  change D.map φ *ᵥ join r u S (φ ∘ x,φ ∘ y) = _
  rw [hz]
  funext j
  have hh:φ ((D *ᵥ w) j) = φ ((t • v) j):=congrArg φ (congrFun h j)
  simpa only [Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,
    Function.comp_apply,Pi.smul_apply,smul_eq_mul] using hh

theorem eval_single {φ:R →+* S} {D:Matrix (Fin (r+u)) (Fin (r+u)) R}
    (x:Fin r → R) (y:Fin u → R) (i:Fin (r+u)) (t:R)
    (h:D *ᵥ (fun j => Sum.elim x y (finSumFinEquiv.symm j)) = t • Pi.single i 1):
    read r u φ D (φ ∘ x,φ ∘ y) = Pi.single i (φ t):=by
  rw [eval x y (Pi.single i 1) t h]
  funext j
  by_cases e:j = i <;> simp [e]

theorem map_indicator {ι:Type*} [DecidableEq ι] (φ:R →+* S)
    {t v:R} {i j:ι} (h:t ∣ v - (if j = i then 1 else 0)):
    φ t ∣ φ v - (if j = i then 1 else 0):=by
  simpa only [map_sub,apply_ite φ,map_one,map_zero] using map_dvd φ h

end BX.Tag.Join
end
end

section
/- BXTagLayerBase with unused declarations omitted and local symbols made explicit. -/
noncomputable section

namespace BX.Tag.Layer

local instance:Fact (Nat.Prime 5):=⟨by decide⟩

abbrev Mat (L:ℕ):=Matrix (Fin 2) (Fin 2) (ZMod (5 ^ L))

variable {G:Type*} [Group G] {m:ℕ}
    (ρ:G →* Matrix (Fin 2) (Fin 2) ℤ_[5]) (τ:G →* (ZMod m)ˣ)

/-- The inverse is the reduction of the matrix of the inverse group element. -/
def D (L:ℕ):G →* (Mat L)ˣ:=
  (((PadicInt.toZModPow L).mapMatrix).toMonoidHom.comp ρ).toHomUnits

theorem D_val (L:ℕ) (g:G):
    (D ρ L g).val = (ρ g).map (PadicInt.toZModPow L):=rfl

theorem D_eq_of_le {J L:ℕ} (hJ:J ≤ L) {a b:G} (hab:D ρ L a = D ρ L b):
    D ρ J a = D ρ J b:=by
  apply Units.ext
  rw [D_val,D_val]
  have hm:=congrArg Units.val hab
  rw [D_val,D_val] at hm
  ext i j
  have he:=congrArg (fun A:Mat L => A i j) hm
  let π:=ZMod.castHom (pow_dvd_pow (5:ℕ) hJ) (ZMod (5 ^ J))
  change PadicInt.toZModPow J (ρ a i j) = PadicInt.toZModPow J (ρ b i j)
  rw [← PadicInt.zmod_cast_comp_toZModPow J L hJ,RingHom.comp_apply,RingHom.comp_apply]
  exact congrArg π he

def pair (L:ℕ):G →* (Mat L)ˣ × (ZMod m)ˣ:=(D ρ L).prod τ

theorem pair_apply (L:ℕ) (g:G):pair ρ τ L g = (D ρ L g,τ g):=rfl

theorem pair_ker (L:ℕ) (g:G):
    g ∈ (pair ρ τ L).ker ↔ (ρ g).map (PadicInt.toZModPow L) = 1 ∧ τ g = 1:=by
  rw [pair,MonoidHom.ker_prod,Subgroup.mem_inf,MonoidHom.mem_ker,MonoidHom.mem_ker]
  exact and_congr ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩ Iff.rfl

theorem continuous_reduce (L:ℕ):Continuous (PadicInt.toZModPow (p:=5) L):=by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hp:0 < (5:ℝ) ^ (-(L:ℤ)):=zpow_pos (by norm_num) _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.ball_mem_nhds x hp] with y hy
  symm
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
  exact (Metric.mem_ball.mp hy).le

section Continuous

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem D_continuous (L:ℕ) (hρ:Continuous ρ):Continuous (D ρ L):=by
  have hv:Continuous (fun g => (D ρ L g).val):=
    continuous_matrix (fun i j => (continuous_reduce L).comp (hρ.matrix_elem i j))
  refine Units.continuous_iff.mpr ⟨hv, ?_⟩
  simp only [← map_inv]
  exact hv.comp continuous_inv

end Continuous

theorem matrix_card (L:ℕ):Nat.card (Mat L)ˣ ≤ 5 ^ (4 * L):=by
  refine (Nat.card_le_card_of_injective
    (fun u:(Mat L)ˣ => (u.val:Fin 2 → Fin 2 → ZMod (5 ^ L))) (fun _ _ h => Units.ext h)).trans ?_
  change Nat.card (Fin 2 → Fin 2 → ZMod (5 ^ L)) ≤ 5 ^ (4 * L)
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,ZMod.card,
    ← pow_mul, ← pow_mul,mul_comm L,show (2:ℕ) * 2 = 4 by rfl]

theorem tag_card (m:ℕ) [NeZero m]:Nat.card (ZMod m)ˣ ≤ m:=by
  refine (Nat.card_le_card_of_injective (fun u:(ZMod m)ˣ => u.val) (fun _ _ h => Units.ext h)).trans ?_
  rw [Nat.card_eq_fintype_card,ZMod.card]

theorem target_card (m:ℕ) [NeZero m] (L:ℕ):
    Nat.card ((Mat L)ˣ × (ZMod m)ˣ) ≤ 5 ^ (4 * L) * m:=by
  rw [Nat.card_prod]
  exact Nat.mul_le_mul (matrix_card L) (tag_card m)

end BX.Tag.Layer
end
end

section
/- BXTagLayer with unused declarations omitted and local symbols made explicit. -/
noncomputable section

namespace BX.Tag.Layer

local instance:Fact (Nat.Prime 5):=⟨by decide⟩

variable {G H:Type*} [Group G] [Group H] {m:ℕ}
    (ρ:G →* Matrix (Fin 2) (Fin 2) ℤ_[5]) (τ:G →* (ZMod m)ˣ)
    (L:ℕ) (res:G →* H)

/-- The two projections on a quotient realizing the actual joint image. -/
structure Data where
  proj : ∀ J:ℕ,J ≤ L → H →* (Mat J)ˣ
  tag:H →* (ZMod m)ˣ
  proj_res : ∀ J:ℕ, ∀ hJ:J ≤ L, ∀ g:G,proj J hJ (res g) = D ρ J g
  tag_res : ∀ g:G,tag (res g) = τ g
  onto:Function.Surjective res
  ker_eq:res.ker = (pair ρ τ L).ker

def descend (hs:Function.Surjective res) (hk:res.ker = (pair ρ τ L).ker):
    Data ρ τ L res:=by
  have hp (J:ℕ) (hJ:J ≤ L):res.ker ≤ (D ρ J).ker:=by
    rw [hk,pair,MonoidHom.ker_prod]
    intro g hg
    have hu:D ρ L g = 1:=hg.1
    have h₁:D ρ L g = D ρ L 1:=hu.trans (map_one _).symm
    exact (D_eq_of_le ρ hJ h₁).trans (map_one _)
  have ht:res.ker ≤ τ.ker:=by
    rw [hk,pair,MonoidHom.ker_prod]
    exact inf_le_right
  exact {
    proj:=fun J hJ => (res.liftOfSurjective hs) ⟨D ρ J,hp J hJ⟩
    tag:=(res.liftOfSurjective hs) ⟨τ,ht⟩
    proj_res:=fun J hJ g => res.liftOfRightInverse_comp_apply (Function.surjInv hs)
      (Function.rightInverse_surjInv hs) ⟨D ρ J,hp J hJ⟩ g
    tag_res:=fun g => res.liftOfRightInverse_comp_apply (Function.surjInv hs)
      (Function.rightInverse_surjInv hs) ⟨τ,ht⟩ g
    onto:=hs
    ker_eq:=hk
  }

private theorem card_at_ker {P Q:Type*} [Group P] [Group Q] [Finite Q]
    (f:P →* Q) (B:ℕ) (hB:Nat.card Q ≤ B):Nat.card P ≤ B * Nat.card f.ker:=by
  have hr:Nat.card f.range ≤ Nat.card Q:=
    Nat.card_le_card_of_injective (fun a:f.range => a.val) Subtype.val_injective
  calc
    Nat.card P = Nat.card f.range * Nat.card f.ker:=by
      rw [Nat.mul_comm,Subgroup.card_ker_mul_card_range]
    _ ≤ B * Nat.card f.ker:=Nat.mul_le_mul_right _ (hr.trans hB)

namespace Data

variable {ρ τ L res} (A:Data ρ τ L res)

def low (J:ℕ) (hJ:J ≤ L):Subgroup H:=(A.proj J hJ).ker

theorem proj_val (J:ℕ) (hJ:J ≤ L) (g:G):
    (A.proj J hJ (res g)).val = (ρ g).map (PadicInt.toZModPow J):=by
  rw [A.proj_res,D_val]

theorem injective:Function.Injective ((A.proj L le_rfl).prod A.tag):=by
  intro a b hab
  obtain ⟨g,rfl⟩:=A.onto a
  obtain ⟨g',rfl⟩:=A.onto b
  rw [res.eq_iff,A.ker_eq, ← (pair ρ τ L).eq_iff]
  simpa only [MonoidHom.prod_apply,A.proj_res,A.tag_res,pair_apply] using hab

include A in
theorem card_le [NeZero m]:Nat.card H ≤ 5 ^ (4 * L) * m:=
  (Nat.card_le_card_of_injective _ A.injective).trans (target_card m L)

theorem card_low (J:ℕ) (hJ:J ≤ L):
    Nat.card H ≤ 5 ^ (4 * J) * Nat.card (A.low J hJ):=
  card_at_ker (A.proj J hJ) _ (matrix_card J)

theorem card_both [NeZero m] (J:ℕ) (hJ:J ≤ L):
    Nat.card H ≤ 5 ^ (4 * J) * m * Nat.card (A.low J hJ ⊓ A.tag.ker:Subgroup H):=by
  have h:=card_at_ker ((A.proj J hJ).prod A.tag) _ (target_card m J)
  rw [MonoidHom.ker_prod] at h
  exact h

end Data
end BX.Tag.Layer
end
end

section
/- BXTagScales with unused declarations omitted and local symbols made explicit. -/
noncomputable section
namespace BX.Tag.Scale
open Filter
open scoped Topology

variable (X m:ℕ → ℕ)

def score (k:ℕ):ℝ:=Real.log (X k) / Real.log 5
def Y (k:ℕ):ℝ:=2 + (m k:ℝ) + Real.log (X k) + score X k
def B (k:ℕ):ℝ:=Y X m k ^ 20

private lemma log_five:0 < Real.log 5:=Real.log_pos (by norm_num)

theorem score_nonneg (k:ℕ):0 ≤ score X k:=
  div_nonneg (Real.log_natCast_nonneg _) log_five.le

theorem two_le_Y (k:ℕ):2 ≤ Y X m k:=by
  unfold Y
  linarith only [Nat.cast_nonneg (α:=ℝ) (m k),Real.log_natCast_nonneg (X k),
    score_nonneg X k]

theorem m_le_Y (k:ℕ):(m k:ℝ) ≤ Y X m k:=by
  unfold Y
  linarith only [Real.log_natCast_nonneg (X k),score_nonneg X k]

theorem score_le_Y (k:ℕ):score X k ≤ Y X m k:=
  le_add_of_nonneg_left (add_nonneg (by positivity) (Real.log_natCast_nonneg _))

theorem Y_le_B (k:ℕ):Y X m k ≤ B X m k:=
  le_self_pow₀ ((by norm_num:(1:ℝ) ≤ 2).trans (two_le_Y X m k)) (by decide:20 ≠ (0:ℕ))

theorem two_le_B (k:ℕ):2 ≤ B X m k:=(two_le_Y X m k).trans (Y_le_B X m k)

theorem score_le_B (k:ℕ):score X k ≤ B X m k:=
  (score_le_Y X m k).trans (Y_le_B X m k)

variable (hx : ∀ k:ℕ,k + 25 ≤ X k)

include hx

theorem X_tendsto:Tendsto X atTop atTop:=
  tendsto_atTop_mono (fun k => (Nat.le_add_right k 25).trans (hx k)) tendsto_id

theorem cast_tendsto:Tendsto (fun k => (X k:ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp (X_tendsto X hx)

theorem X_gt_one (k:ℕ):1 < (X k:ℝ):=by
  have h:=hx k
  exact_mod_cast (show 1 < X k by omega)

theorem score_tendsto:Tendsto (score X) atTop atTop:=
  (Real.tendsto_log_atTop.comp (cast_tendsto X hx)).atTop_div_const log_five

theorem Y_tendsto:Tendsto (Y X m) atTop atTop:=
  tendsto_atTop_mono (score_le_Y X m) (score_tendsto X hx)

theorem B_tendsto:Tendsto (B X m) atTop atTop:=
  tendsto_atTop_mono (score_le_B X m) (score_tendsto X hx)

variable (hsmall : ∀ k:ℕ,(m k:ℝ) ≤ (X k:ℝ) ^ (1 / ((k:ℝ) + 1)))

include hsmall

/-- Half the exponent absorbs the modulus and logarithms, and the other
half absorbs their fixed coefficients. -/
theorem Y_small (a:ℝ) (ha:0 < a):
    ∀ᶠ k:ℕ in atTop,Y X m k ≤ (X k:ℝ)^a:=by
  let b:=a/2
  have hb:0 < b:=half_pos ha
  have ht:Tendsto (fun k => (X k:ℝ)^b) atTop atTop:=
    (tendsto_rpow_atTop hb).comp (cast_tendsto X hx)
  have hn:Tendsto (fun k:ℕ => (k:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (4 + (Real.log 5)⁻¹),
    hn.eventually_ge_atTop (1/b),(cast_tendsto X hx).eventually
      ((isLittleO_log_rpow_atTop hb).bound (by norm_num:(0:ℝ) < 1))] with k hC hk hl
  have hX:=X_gt_one X hx k
  have hX0:=zero_lt_one.trans hX
  have hk':1 / ((k:ℝ) + 1) ≤ b:=by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hb,(div_le_iff₀ hb).mp hk]
  have hm:=(hsmall k).trans (Real.rpow_le_rpow_of_exponent_le hX.le hk')
  change ‖Real.log (X k)‖ ≤ 1 * ‖(X k:ℝ)^b‖ at hl
  rw [one_mul,Real.norm_of_nonneg (Real.log_natCast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hl
  have hs:score X k ≤ (Real.log 5)⁻¹ * (X k:ℝ)^b:=by
    rw [score,div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left hl (inv_pos.mpr log_five).le
  calc
    Y X m k ≤ (4 + (Real.log 5)⁻¹) * (X k:ℝ)^b:=by
      unfold Y
      linarith only [hm,hl,hs,Real.one_le_rpow hX.le hb.le]
    _ ≤ (X k:ℝ)^b * (X k:ℝ)^b:=
      mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hX0.le _)
    _ = (X k:ℝ)^a:=by rw [← Real.rpow_add hX0,show b + b = a from add_halves a]

theorem B_small (a:ℝ) (ha:0 < a):
    ∀ᶠ k:ℕ in atTop,B X m k ≤ (X k:ℝ)^a:=by
  filter_upwards [Y_small X m hx hsmall (a/20) (by positivity)] with k hy
  have hy0:0 ≤ Y X m k:=(by norm_num:(0:ℝ) ≤ 2).trans (two_le_Y X m k)
  refine (pow_le_pow_left₀ hy0 hy 20).trans_eq ?_
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg (X k)),
    show a/20 * ((20:ℕ):ℝ) = a by norm_num]

theorem log_B:Tendsto (fun k => Real.log (B X m k) / Real.log (X k)) atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [B_small X m hx hsmall (ε/2) (half_pos hε)] with k hk
  have hX:=X_gt_one X hx k
  have hl:=Real.log_pos hX
  have hb:1 ≤ B X m k:=(by norm_num:(1:ℝ) ≤ 2).trans (two_le_B X m k)
  have hg:=Real.log_le_log (zero_lt_one.trans_le hb) hk
  rw [Real.log_rpow (zero_lt_one.trans hX)] at hg
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Real.log_nonneg hb) hl.le)]
  exact ((div_le_iff₀ hl).mpr hg).trans_lt (half_lt_self hε)

theorem cube_lt (C:ℝ) (hC:1 ≤ C) (a:ℝ) (ha:0 < a):
    ∀ᶠ k:ℕ in atTop,(C * (m k:ℝ))^3 < (X k:ℝ)^a:=by
  have ht:Tendsto (fun k => (X k:ℝ)^(a/2)) atTop atTop:=
    (tendsto_rpow_atTop (half_pos ha)).comp (cast_tendsto X hx)
  filter_upwards [Y_small X m hx hsmall (a/6) (by positivity),
    ht.eventually_gt_atTop (C^3)] with k hy hc
  have hm:=(m_le_Y X m k).trans hy
  have hp:=zero_lt_one.trans (X_gt_one X hx k)
  have hC0:0 ≤ C:=zero_le_one.trans hC
  rw [mul_pow]
  calc
    _ ≤ C^3 * ((X k:ℝ)^(a/6))^3:=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 3) (pow_nonneg hC0 _)
    _ < (X k:ℝ)^(a/2) * ((X k:ℝ)^(a/6))^3:=mul_lt_mul_of_pos_right hc (by positivity)
    _ = (X k:ℝ)^a:=by
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp,
        show a/2 + a/6 * ((3:ℕ):ℝ) = a by norm_num; ring]

theorem band_le (a:ℝ) (ha:a < 1):
    ∀ᶠ k:ℕ in atTop,(X k:ℝ)^a * (B X m k)^10 ≤ (X k:ℝ):=by
  have hpos:=sub_pos.mpr ha
  filter_upwards [B_small X m hx hsmall ((1-a)/10) (by positivity)] with k hb
  have hb0:0 ≤ B X m k:=(by norm_num:(0:ℝ) ≤ 2).trans (two_le_B X m k)
  have hp:=zero_lt_one.trans (X_gt_one X hx k)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb 10)
    (Real.rpow_nonneg hp.le a)).trans_eq ?_
  rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp,
    show a + (1-a)/10 * ((10:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]

end BX.Tag.Scale
end
end

section
/- BXTagCost with unused declarations omitted and local symbols made explicit. -/
noncomputable section
namespace BX.Tag.Scale
open Filter

private lemma first_cost {x b c t:ℝ} {u:ℕ}
    (hx:0 < x) (hb:2 ≤ b) (ht:0 < t) (hc:c ≤ b)
    (hp:(2*t*2^u)*b^(1+11*u) ≤ x^4):
    c*x*(1/x^6+1/x^6)*(b^11+1+1)^u*(t*x) ≤ 1:=by
  have hb1:1 ≤ b:=(by norm_num:(1:ℝ) ≤ 2).trans hb
  have hb0:=zero_lt_one.trans_le hb1
  have hv:b^11 + 1 + 1 ≤ 2*b^11:=by
    linarith only [hb.trans (le_self_pow₀ hb1 (by decide:11 ≠ (0:ℕ)))]
  have hpay:2*t*c*(b^11+1+1)^u ≤ x^4:=by
    calc
      _ ≤ 2*t*b*(2*b^11)^u:=
        mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity))
          (pow_le_pow_left₀ (by positivity) hv u) (by positivity) (by positivity)
      _ = (2*t*2^u)*b^(1+11*u):=by
        rw [mul_pow (2:ℝ) (b^11) u,pow_add b 1 (11*u),pow_one,pow_mul b 11 u]
        ring
      _ ≤ _:=hp
  calc
    _ = (2*t*c*(b^11+1+1)^u*x^2) / x^6:=by ring
    _ ≤ 1:=by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact (mul_le_mul_of_nonneg_right hpay (sq_nonneg x)).trans_eq (by ring)

private lemma second_cost {x b c t a θ:ℝ}
    (hx:0 < x) (ht:0 < t) (hc0:0 ≤ c) (hc:c ≤ b)
    (hp:t*b^34 ≤ x^θ):
    c*(c*(x^a*b^10))^(3:ℝ)*(t*x^(-(a*3+θ))) ≤ 1:=by
  have hb:=hc0.trans hc
  have hpay:t*c^4*b^30 ≤ x^θ:=by
    calc
      _ ≤ t*b^4*b^30:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hc 4) ht.le) (by positivity)
      _ = t*b^34:=by ring
      _ ≤ _:=hp
  have hxp:(x^a)^3*x^θ = x^(a*3+θ):=by
    rw [← Real.rpow_mul_natCast hx.le, ← Real.rpow_add hx]
    norm_num
  have h3:(c*(x^a*b^10))^(3:ℝ) = (c*(x^a*b^10))^(3:ℕ):=by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [h3,Real.rpow_neg hx.le]
  calc
    _ = ((x^a)^3*(t*c^4*b^30)) / x^(a*3+θ):=by ring
    _ ≤ 1:=by
      rw [div_le_iff₀ (by positivity),one_mul]
      exact (mul_le_mul_of_nonneg_left hpay (by positivity:0 ≤ (x^a)^3)).trans_eq hxp

variable (X m:ℕ → ℕ) (hx : ∀ k:ℕ,k + 25 ≤ X k)
  (hsmall : ∀ k:ℕ,(m k:ℝ) ≤ (X k:ℝ) ^ (1 / ((k:ℝ) + 1)))
include hx hsmall

/-- One extra power of the scale pays the entire fixed coefficient. -/
theorem absorb (L:ℝ) (n:ℕ) (a:ℝ) (ha:0 < a):
    ∀ᶠ k:ℕ in atTop,L * (B X m k)^n ≤ (X k:ℝ)^a:=by
  let e:=a / ((n:ℝ) + 1)
  have he:0 < e:=by unfold e; positivity
  filter_upwards [(B_tendsto X m hx).eventually_ge_atTop L,
    B_small X m hx hsmall e he] with k hL hbX
  have hb:0 ≤ B X m k:=(by norm_num:(0:ℝ) ≤ 2).trans (two_le_B X m k)
  calc
    _ ≤ B X m k * B X m k ^ n:=mul_le_mul_of_nonneg_right hL (pow_nonneg hb _)
    _ = B X m k ^ (n+1):=(pow_succ' _ _).symm
    _ ≤ ((X k:ℝ)^e)^(n+1):=pow_le_pow_left₀ hb hbX _
    _ = (X k:ℝ)^a:=by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg (X k)),Nat.cast_add,Nat.cast_one,
        show e * ((n:ℝ)+1) = a from div_mul_cancel₀ a (by positivity)]

theorem costs (C:ℝ) (hC:1 ≤ C) (u:ℕ) (t:ℝ) (ht:0 < t)
    (a θ:ℝ) (hθ:0 < θ):
    ∀ᶠ k:ℕ in atTop,
      let x:ℝ:=X k
      let R:=x^a
      let b:=B X m k
      let c:=C * (m k:ℝ)
      c ≤ b ∧
      c*b^10+1 ≤ b^11 ∧
      c*x*(1/x^6+1/x^6)*(b^11+1+1)^u*(t*x) ≤ 1 ∧
      c*(c*(R*b^10))^(3:ℝ)*(t*x^(-(a*3+θ))) ≤ 1 ∧
      (u:ℝ)*c*max 1 t ≤ b:=by
  filter_upwards [(Y_tendsto X m hx).eventually_ge_atTop (C+1),
    (Y_tendsto X m hx).eventually_ge_atTop ((u:ℝ)*C*max 1 t),
    absorb X m hx hsmall (2*t*2^u) (1+11*u) ((4:ℕ):ℝ) (by norm_num),
    absorb X m hx hsmall t 34 θ hθ] with k hCk huk hpk hqk
  rw [Real.rpow_natCast] at hpk
  have hx0:=zero_lt_one.trans (X_gt_one X hx k)
  have hC0:=zero_le_one.trans hC
  have hy1:1 ≤ Y X m k:=(by norm_num:(1:ℝ) ≤ 2).trans (two_le_Y X m k)
  have hy0:=zero_le_one.trans hy1
  have hyb:Y X m k ^ 2 ≤ B X m k:=pow_le_pow_right₀ hy1 (by decide:(2:ℕ) ≤ 20)
  have hb:=two_le_B X m k
  have hb1:1 ≤ B X m k:=(by norm_num:(1:ℝ) ≤ 2).trans hb
  have hm:=m_le_Y X m k
  have hc:C * (m k:ℝ) + 1 ≤ B X m k:=by
    calc
      _ ≤ C * Y X m k + Y X m k:=add_le_add (mul_le_mul_of_nonneg_left hm hC0) hy1
      _ = (C+1) * Y X m k:=by ring
      _ ≤ Y X m k ^ 2:=by rw [sq]; exact mul_le_mul_of_nonneg_right hCk hy0
      _ ≤ _:=hyb
  have hc':C * (m k:ℝ) ≤ B X m k:=by linarith only [hc]
  refine ⟨hc', ?_,first_cost hx0 hb ht hc' hpk,
    second_cost (a:=a) hx0 ht (mul_nonneg hC0 (Nat.cast_nonneg _)) hc' hqk, ?_⟩
  · calc
      _ ≤ C * (m k:ℝ) * B X m k ^ 10 + B X m k ^ 10:= add_le_add le_rfl (one_le_pow₀ hb1)

      _ = (C * (m k:ℝ) + 1) * B X m k ^ 10:=by ring
      _ ≤ B X m k * B X m k ^ 10:=
        mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_le_one.trans hb1) _)
      _ = B X m k ^ 11:=by ring
  · calc
      _ = ((u:ℝ)*C*max 1 t) * (m k:ℝ):=by ring
      _ ≤ Y X m k * Y X m k:=mul_le_mul huk hm (Nat.cast_nonneg _) hy0
      _ ≤ B X m k:=by rw [← sq]; exact hyb

end BX.Tag.Scale
end
end

section
/- BXTagBad with unused declarations omitted and local symbols made explicit. -/
noncomputable section
namespace BX.Tag.Scale

def bad (m:ℕ):Finset Nat.Primes:=
  ((Finset.range (24 + m)).filter (fun p => p ≤ 23 ∨ p ∣ m)).subtype Nat.Prime

theorem mem_bad (q:Nat.Primes) (m:ℕ) (hm:1 ≤ m):
    q ∈ bad m ↔ q.val ≤ 23 ∨ q.val ∣ m:=by
  change (⟨q.val,q.prop⟩:{p:ℕ // p.Prime}) ∈
    ((Finset.range (24 + m)).filter (fun p => p ≤ 23 ∨ p ∣ m)).subtype Nat.Prime ↔ _
  rw [Finset.mem_subtype,Finset.mem_filter,Finset.mem_range]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  change q.val < 24 + m
  rcases h with h | h
  · omega
  · have:=Nat.le_of_dvd hm h
    omega

private lemma card_bad (m:ℕ):(bad m).card ≤ 24 + m:=by
  change (((Finset.range (24 + m)).filter (fun p => p ≤ 23 ∨ p ∣ m)).subtype Nat.Prime).card
    ≤ 24 + m
  rw [Finset.card_subtype]
  exact (Finset.card_filter_le _ _).trans
    ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))

private lemma log_modulus {m M J d:ℕ} (hm:1 ≤ m)
    (hd:d ≤ 5^(4*(M+J))*m):
    Real.log d ≤ 20*((M:ℝ) + J) + m:=by
  by_cases h:d = 0
  · rw [h,Nat.cast_zero,Real.log_zero]
    positivity
  have hd0:0 < (d:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero h
  have hm0:0 < (m:ℝ):=by exact_mod_cast (show 0 < m from hm)
  have hh:(d:ℝ) ≤ (5:ℝ)^(4*(M+J))*(m:ℝ):=by exact_mod_cast hd
  refine (Real.log_le_log hd0 hh).trans ?_
  rw [Real.log_mul (by positivity) hm0.ne',Real.log_pow,
      Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add]
  calc
    _ ≤ 4*((M:ℝ)+J)*5 + (m:ℝ):=add_le_add
      (mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num:(0:ℝ) ≤ 5)) (by positivity))
      (Real.log_le_self hm0.le)
    _ = _:=by ring

theorem bad_bound (X m:ℕ → ℕ) (hm : ∀ k:ℕ,1 ≤ m k)
    (J:ℕ) (M:ℕ → ℕ) (hM : ∀ k:ℕ,(M k:ℝ) ≤ 12*B X m k):
    ∃ C:ℝ,1 ≤ C ∧ ∀ k:ℕ,((bad (m k)).card:ℝ) ≤ C * B X m k ∧
      ∀ d:ℕ,d ≤ 5^(4*(M k+J))*m k →
        (∑ q ∈ bad (m k),Real.log (q.val:ℝ)) + Real.log d ≤ C * B X m k:=by
  refine ⟨1000 + 20*(J:ℝ),by linarith only [Nat.cast_nonneg (α:=ℝ) J], ?_⟩
  intro k
  let y:=Y X m k
  let b:=B X m k
  have hy:1 ≤ y:=(by norm_num:(1:ℝ) ≤ 2).trans (two_le_Y X m k)
  have hyb:y ≤ b:=Y_le_B X m k
  have hb:1 ≤ b:=hy.trans hyb
  have hy0:=zero_le_one.trans hy
  have hb0:=hy0.trans hyb
  have hmy:(m k:ℝ) ≤ y:=m_le_Y X m k
  have hj:(J:ℝ) ≤ (J:ℝ)*b:=le_mul_of_one_le_right (Nat.cast_nonneg J) hb
  have hc:((bad (m k)).card:ℝ) ≤ 25*y:=by
    have hn:((bad (m k)).card:ℝ) ≤ 24 + (m k:ℝ):=by exact_mod_cast card_bad (m k)
    linarith only [hn,hmy,hy]
  constructor
  · change _ ≤ (1000+20*(J:ℝ))*b
    linarith only [hc,hyb,hb0,hj,Nat.cast_nonneg (α:=ℝ) J]
  intro d hd
  have hsum:(∑ q ∈ bad (m k),Real.log (q.val:ℝ)) ≤ 625*b:=by
    calc
      _ ≤ ∑ _q ∈ bad (m k),25*y:=by
        refine Finset.sum_le_sum fun q hq => (Real.log_le_self (Nat.cast_nonneg q.val)).trans ?_
        have hp:q.val ≤ 23 + m k:=by
          rcases (mem_bad q (m k) (hm k)).mp hq with h | h
          · omega
          · have:=Nat.le_of_dvd (hm k) h
            omega
        have hp':(q.val:ℝ) ≤ 23 + (m k:ℝ):=by exact_mod_cast hp
        linarith only [hp',hmy,hy]
      _ = ((bad (m k)).card:ℝ) * (25*y):=by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (25*y)*(25*y):=mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 625*y^2:=by ring
      _ ≤ 625*b:=mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hy (by decide:(2:ℕ) ≤ 20)) (by norm_num)
  have hMk:(M k:ℝ) ≤ 12*b:=hM k
  have hd':=log_modulus (hm k) hd
  change _ ≤ (1000+20*(J:ℝ))*b
  linarith only [hd',hsum,hMk,hmy,hyb,hj,hb0]

end BX.Tag.Scale
end
end

section
/- BXTagPay with unused declarations omitted and local symbols made explicit. -/
noncomputable section
namespace BX.Tag.Scale
open Filter

private lemma pay_of_ineq {x b D t c G a w s:ℝ} (hx:0 < x) (hb:0 < b)
    (h₁:t * D^4 * b^0 * x^((3:ℝ)+(1-11)) ≤ x^((0:ℝ)-2))
    (h₂:(G+1) * D^1 * b^0 * x^((1:ℝ)-2) ≤ x^(0:ℝ))
    (h₃:Real.log 4 * c^2 * D^5 * b^0 * x^(-s+1+(0-1)+3+1/2+1+(0-11)) ≤ x^(-(2:ℝ)))
    (h₄:t * D^5 * b^4 * x^((3:ℝ)+w+ -s) ≤ x^((1-a)*(1/2))):
    D*(D*x)^(3:ℝ)*(t*x^(1-(11:ℝ))) ≤ 1/x^2 ∧
    (G+1)*(D*x*(1/x^2)) ≤ 1 ∧
    x^(-s)*(Real.log 4*(D*x)*((D/x)*(c*(D*x)^(3:ℝ))*(c*(Real.sqrt x*x)*(1/x^(11:ℝ))))) ≤
      x^(-(2:ℝ)) ∧
    (t*D^4)*x^(3:ℝ)*x^w*((x^(-s))*D) ≤ Real.sqrt (x / (1*x^a))/b^4:=by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Real.rpow_add hx,Real.rpow_sub hx,Real.rpow_zero,
      Real.rpow_one,Real.rpow_ofNat] at h₁ ⊢
    refine le_trans (le_of_eq ?_) h₁
    ring
  · simp only [Real.rpow_sub hx,Real.rpow_one,Real.rpow_zero,Real.rpow_ofNat] at h₂
    refine le_trans (le_of_eq ?_) h₂
    ring
  · simp only [Real.sqrt_eq_rpow,Real.rpow_add hx,Real.rpow_sub hx,Real.rpow_zero,
      Real.rpow_one,Real.rpow_ofNat] at h₃ ⊢
    refine le_trans (le_of_eq ?_) h₃
    ring
  · rw [le_div_iff₀ (by positivity)]
    have hroot:x^((1-a)*(1/2)) = Real.sqrt (x / (1*x^a)):=by
      rw [Real.rpow_mul hx.le,Real.rpow_sub hx,Real.rpow_one,Real.sqrt_eq_rpow,one_mul]
    rw [hroot] at h₄
    simp only [Real.rpow_add hx] at h₄
    refine le_trans (le_of_eq ?_) h₄
    ring

variable (X m:ℕ → ℕ) (hx : ∀ k:ℕ,k + 25 ≤ X k)
  (hsmall : ∀ k:ℕ,(m k:ℝ) ≤ (X k:ℝ) ^ (1 / ((k:ℝ) + 1)))
include hx hsmall

theorem monomial (C:ℝ) (hC:1 ≤ C) (L:ℝ) (hL:0 ≤ L)
    (d n:ℕ) (e f:ℝ) (hef:e < f):
    ∀ᶠ k:ℕ in atTop,L * (C * (m k:ℝ))^d * (B X m k)^n * (X k:ℝ)^e ≤ (X k:ℝ)^f:=by
  filter_upwards [absorb X m hx hsmall (L*C^d) (d+n) (f-e) (sub_pos.mpr hef)] with k hk
  have hC0:=zero_le_one.trans hC
  have hm:=(m_le_Y X m k).trans (Y_le_B X m k)
  have hb:=(Nat.cast_nonneg (α:=ℝ) (m k)).trans hm
  have hx0:=zero_lt_one.trans (X_gt_one X hx k)
  rw [Real.rpow_sub hx0] at hk
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hx0 e)).mp
  have hd:=pow_le_pow_left₀ (Nat.cast_nonneg (m k)) hm d
  rw [mul_pow, ← mul_assoc L]
  rw [pow_add, ← mul_assoc] at hk
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by positivity:0 ≤ L*C^d)) (pow_nonneg hb n)) hk

theorem pay (C:ℝ) (hC:1 ≤ C) (t:ℝ) (ht:0 < t) (c:ℝ) (hc:1 ≤ c)
    (G:ℝ) (hG:0 ≤ G) (a w s:ℝ) (ha:0 < a) (hw:0 < w)
    (hs:3-1/2+a/2+w < s):
    ∀ᶠ k:ℕ in atTop,
      let x:ℝ:=X k
      let b:=B X m k
      let D:=C * (m k:ℝ)
      D*(D*x)^(3:ℝ)*(t*x^(1-(11:ℝ))) ≤ 1/x^2 ∧
      (G+1)*(D*x*(1/x^2)) ≤ 1 ∧
      x^(-s)*(Real.log 4*(D*x)*((D/x)*(c*(D*x)^(3:ℝ))*(c*(Real.sqrt x*x)*(1/x^(11:ℝ))))) ≤
        x^(-(2:ℝ)) ∧
      (t*D^4)*x^(3:ℝ)*x^w*((x^(-s))*D) ≤ Real.sqrt (x / (1*x^a))/b^4:=by
  have hc0:=zero_le_one.trans hc
  have hl:0 ≤ Real.log 4 * c^2:=
    mul_nonneg (Real.log_nonneg (by norm_num)) (pow_nonneg hc0 _)
  filter_upwards [
    monomial X m hx hsmall C hC t ht.le 4 0 (3+(1-11)) (0-2) (by norm_num),
    monomial X m hx hsmall C hC (G+1) (by positivity) 1 0 (1-2) 0 (by norm_num),
    monomial X m hx hsmall C hC (Real.log 4 * c^2) hl 5 0
      (-s+1+(0-1)+3+1/2+1+(0-11)) (-2) (by linarith only [hs,ha,hw]),
    monomial X m hx hsmall C hC t ht.le 5 4 (3+w+ -s) ((1-a)*(1/2))
      (by linarith only [hs])] with k h₁ h₂ h₃ h₄
  exact pay_of_ineq (zero_lt_one.trans (X_gt_one X hx k))
    ((by norm_num:(0:ℝ) < 2).trans_le (two_le_B X m k)) h₁ h₂ h₃ h₄

end BX.Tag.Scale
end
end

section
/- BXTagGuard with unused declarations omitted and local symbols made explicit. -/
noncomputable section
namespace BX.Tag.Scale
open Filter

variable (X m:ℕ → ℕ)

def W (k:ℕ):ℝ:=(Y X m k)^22

theorem W_eq (k:ℕ):W X m k = (Y X m k)^2 * B X m k:=by
  unfold W B
  ring

theorem guards (hx : ∀ k:ℕ,k + 25 ≤ X k)
    (hsmall : ∀ k:ℕ,(m k:ℝ) ≤ (X k:ℝ) ^ (1 / ((k:ℝ) + 1)))
    (hm : ∀ k:ℕ,1 ≤ m k)
    (C:ℝ) (hC:8 ≤ C) (K:ℝ) (hK:0 < K)
    (t:ℝ) (ht:0 < t) (c:ℝ) (hc:1 ≤ c) (A:ℝ) (hA:1 ≤ A):
    ∀ᶠ k:ℕ in atTop,
      let D:=C * (m k:ℝ)
      let x:=(X k:ℝ)
      let y:=Y X m k
      let b:=B X m k
      8 ≤ D ∧
      A ≤ W X m k ∧
      Real.log (D*x) ≤ W X m k ∧
      K*(c*b+(Real.log 3 + D*Real.log x)) ≤ W X m k ∧
      1 ≤ y^2 ∧
      200*y^2*D^4 ≤ b ∧
      W X m k = y^2*b ∧
      t*x^(-(11:ℝ))*(D*x)^2 < 1:=by
  have hC1:1 ≤ C:=(by norm_num:(1:ℝ) ≤ 8).trans hC
  have htY:=Y_tendsto X m hx
  filter_upwards [htY.eventually_ge_atTop C,htY.eventually_ge_atTop A,
    htY.eventually_ge_atTop (K*(3*c)),htY.eventually_ge_atTop 200,
    monomial X m hx hsmall C hC1 t ht.le 2 0 (2+ -11) (-1) (by norm_num)]
    with k hCk hAk hKk h200 hp
  let x:=(X k:ℝ)
  let y:=Y X m k
  let b:=B X m k
  let D:=C * (m k:ℝ)
  have hx1:1 < x:=X_gt_one X hx k
  have hx0:=zero_lt_one.trans hx1
  have hy1:1 ≤ y:=hA.trans hAk
  have hy0:=zero_lt_one.trans_le hy1
  have hy2:2 ≤ y:=two_le_Y X m k
  have hySq:y ≤ y^2:=le_self_pow₀ hy1 (by decide:2 ≠ (0:ℕ))
  have hb0:0 ≤ b:=hy0.le.trans (Y_le_B X m k)
  have hm1:1 ≤ (m k:ℝ):=by exact_mod_cast hm k
  have hD:8 ≤ D:=
    hC.trans (le_mul_of_one_le_right (zero_le_one.trans hC1) hm1)
  have hD0:=(by norm_num:(0:ℝ) < 8).trans_le hD
  have hDy:D ≤ y^2:=by
    rw [sq]
    exact mul_le_mul hCk (m_le_Y X m k) (Nat.cast_nonneg _) hy0.le
  have hl:Real.log x ≤ y:=by
    unfold x y Y
    linarith only [Nat.cast_nonneg (α:=ℝ) (m k),score_nonneg X k]
  refine ⟨hD,hAk.trans (le_self_pow₀ hy1 (by decide:22 ≠ (0:ℕ))),
    ?_, ?_,one_le_pow₀ hy1, ?_,W_eq X m k, ?_⟩
  · change Real.log (D*x) ≤ y^22
    rw [Real.log_mul hD0.ne' hx0.ne']
    calc
      _ ≤ 2*y^2:=by
        linarith only [Real.log_le_sub_one_of_pos hD0,hDy,hl,hySq]
      _ ≤ y*y^2:=mul_le_mul_of_nonneg_right hy2 (sq_nonneg y)
      _ = y^3:=by ring
      _ ≤ _:=pow_le_pow_right₀ hy1 (by decide:(3:ℕ) ≤ 22)
  · have hl3:Real.log 3 ≤ b:=by
      have hb2:2 ≤ b:=two_le_B X m k
      linarith only [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 3),hb2]
    have hDl:D*Real.log x ≤ b:=by
      calc
        _ ≤ y^2*y:=mul_le_mul hDy hl (Real.log_nonneg hx1.le) (sq_nonneg y)
        _ = y^3:=by ring
        _ ≤ b:=pow_le_pow_right₀ hy1 (by decide:(3:ℕ) ≤ 20)
    have hKt:K * (c+2) ≤ y^2:=
      (mul_le_mul_of_nonneg_left (by linarith only [hc]:c+2 ≤ 3*c) hK.le).trans
        (hKk.trans hySq)
    calc
      _ ≤ K*(c*b+(b+b)):=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add hl3 hDl)) hK.le
      _ = K*(c+2)*b:=by ring
      _ ≤ y^2*b:=mul_le_mul_of_nonneg_right hKt hb0
      _ = W X m k:=(W_eq X m k).symm
  · calc
      _ ≤ y*y^2*(y^2)^4:=
        mul_le_mul (mul_le_mul_of_nonneg_right h200 (sq_nonneg y))
          (pow_le_pow_left₀ hD0.le hDy 4) (by positivity) (by positivity)
      _ = y^11:=by ring
      _ ≤ b:=pow_le_pow_right₀ hy1 (by decide:(11:ℕ) ≤ 20)
  · rw [Real.rpow_neg_one,Real.rpow_add hx0,Real.rpow_ofNat] at hp
    refine lt_of_le_of_lt (le_trans (le_of_eq ?_) hp) (inv_lt_one_of_one_lt₀ hx1)
    ring

end BX.Tag.Scale
end
end

/-
Adapted from OpenAI/math, 0364b3e06d1c3b91010358658966a9ae79491f15.
Apache-2.0. See licence in Bsd386Dispersion.lean.
Paths relative to lean/OAI/NumberTheory/BirchSwinnertonDyer are given for each section.
Only lemmas for the tests are retained. Dependencies and scopes are grouped.
Matrix types and the scalar extension are written explicitly.
The colour index instance and the four Space inequalities are supplied directly.
-/
noncomputable section
/- Adapted from BSDSpec.Trace.Sums.Seq with the changes described above. -/
namespace CurveBSD.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

def logAt (X:ℝ) (n:ℕ):ℝ:=log ((n:ℝ) / X)
def weight (n:ℕ):ℝ:=log n / (n:ℝ)

/-- The sums. Used with compactly supported test so finite. -/
def test (d:ℕ → ℂ) (X:ℝ) (ψ:ℝ → ℂ):ℂ:=
  ∑ᶠ n ∈ Ici 2,(weight n:ℂ) * d n * ψ (logAt X n)

def l2 (g:ℝ → ℂ) (μ:Measure ℝ:=volume):ℝ := √(∫ t, ‖g t‖^2 ∂μ)

end CurveBSD.BSDSpec.Trace.Sums
end

noncomputable section
/- Adapted from BSDSpec.Trace.Sums.Basic with the changes described above. -/
namespace CurveBSD.BSDSpec.Trace.Sums

open Set Real MeasureTheory
open scoped ContDiff

open Filter

section

variable {ι:Type*} {K:Set ℝ} {X:ℝ} {ψ:ℝ → ℂ}

theorem logAt_exp (hX:0 < X) {n:ℕ} (hn:2 ≤ n):exp (logAt X n) = (n:ℝ) / X:=
  exp_log (by positivity)

def points (X:ℝ) (K:Set ℝ):Set ℕ:={n | 2 ≤ n ∧ logAt X n ∈ K}

theorem points_size (hK:IsCompact K):
    ∃ C:ℝ,1 ≤ C ∧ ∀ X:ℝ,0 < X → ∀ n ∈ points X K,(n:ℝ) ≤ C * X:=by
  obtain ⟨a,ha⟩:=hK.bddAbove
  refine ⟨exp a + 1,by linarith [exp_pos a],fun X hX n hn => ?_⟩
  rw [← div_le_iff₀ hX, ← logAt_exp hX hn.1]
  exact (exp_le_exp_of_le (ha hn.2)).trans (le_add_of_nonneg_right zero_le_one)

theorem finite_points (hX:0 < X) (hK:IsCompact K):(points X K).Finite:=by
  obtain ⟨C,_,h⟩:=points_size hK
  exact (finite_Iic ⌊C * X⌋₊).subset fun n hn => Nat.le_floor (h X hX n hn)

theorem card_points (hK:IsCompact K):
    ∃ C:ℝ,1 ≤ C ∧ ∀ X:ℝ,0 < X → ((points X K).ncard:ℝ) ≤ C * X:=by
  obtain ⟨C,hC,h⟩:=points_size hK
  refine ⟨C,hC,fun X hX => ?_⟩
  have hs:points X K ⊆ Ioc 0 ⌊C * X⌋₊ :=
    fun n hn => ⟨lt_of_lt_of_le (by decide) hn.1,Nat.le_floor (h X hX n hn)⟩
  apply le_trans (Nat.cast_le.mpr (ncard_le_ncard hs))
  rw [← Finset.coe_Ioc,ncard_coe_finset,Nat.card_Ioc,Nat.sub_zero]
  exact Nat.floor_le (by positivity)

theorem weight_nonneg {n:ℕ} (hn:2 ≤ n):0 ≤ weight n:=
  div_nonneg (log_nonneg (by exact_mod_cast show 1 ≤ n by omega)) (by positivity)

variable (d e:ℕ → ℂ)

theorem test_eq_sum (u:Finset ℕ) (hu : ∀ n ∈ u,2 ≤ n)
    (h : ∀ n:ℕ,2 ≤ n → n ∉ u → ψ (logAt X n) = 0):
    test d X ψ = ∑ n ∈ u,(weight n:ℂ) * d n * ψ (logAt X n):=by
  refine finsum_mem_eq_sum_of_subset _ ?_ (fun _ hn => hu _ hn)
  rintro n ⟨hn,h'⟩
  by_contra hnot
  exact h' (by simp [h n hn hnot])

theorem test_points (hψ:Function.support ψ ⊆ K):
    test d X ψ = ∑ᶠ n ∈ points X K,(weight n:ℂ) * d n * ψ (logAt X n):=
  finsum_mem_inter_support_eq' _ _ _ fun _ hn =>
    ⟨fun h => ⟨h,hψ (right_ne_zero_of_mul hn)⟩,fun h => h.1⟩

theorem test_sum (hX:0 < X) (hK:IsCompact K) (hψ:Function.support ψ ⊆ K):
    test d X ψ = ∑ n ∈ (finite_points hX hK).toFinset,(weight n:ℂ) * d n * ψ (logAt X n):=
  (test_points d hψ).trans (finsum_mem_eq_finite_toFinset_sum _ _)

variable {d e} {q:ι → ℕ}

variable (c b:ι → ℂ)

variable {c b} {α β:ℝ}

/-- Growth at a given constant. -/
def GrowthAt (d:ℕ → ℂ) (α C:ℝ):Prop:=
  ∀ n,2 ≤ n → ‖d n‖ ≤ C * (n:ℝ) ^ α

end

variable {d e:ℕ → ℂ} {K:Set ℝ} {X α C:ℝ} {ψ:ℝ → ℂ}

def mass (d:ℕ → ℂ) (X:ℝ) (K:Set ℝ):ℝ:=
  ∑ᶠ n ∈ points X K,weight n * ‖d n‖

theorem mass_eq (d:ℕ → ℂ) (hX:0 < X) (hK:IsCompact K):
    mass d X K = ∑ n ∈ (finite_points hX hK).toFinset,weight n * ‖d n‖ :=
  finsum_mem_eq_finite_toFinset_sum _ _

theorem logAt_rpow (hX:0 < X) {n:ℕ} (hn:2 ≤ n) (α:ℝ):
    (n:ℝ)^α = X^α * exp (α * logAt X n):=by
  rw [mul_comm α,exp_mul,logAt_exp hX hn,
    ← mul_rpow hX.le (by positivity),mul_div_cancel₀ _ hX.ne']

theorem rpow_points (α:ℝ) (hK:IsCompact K):
    ∃ D > (0:ℝ), ∀ X:ℝ,0 < X → ∀ n ∈ points X K,(n:ℝ)^α ≤ D * X^α:=by
  obtain ⟨D,hD⟩:=hK.exists_bound_of_continuousOn (f:=fun t => exp (α*t)) (by fun_prop)
  refine ⟨max D 1,by positivity,fun X hX n hn => ?_⟩
  rw [logAt_rpow hX hn.1,mul_comm]
  gcongr
  exact (le_abs_self _).trans ((hD _ hn.2).trans (le_max_left ..))

theorem log_points (hK:IsCompact K):
    ∃ D > (0:ℝ), ∀ X:ℝ,2 ≤ X → ∀ n ∈ points X K,log n ≤ D * log X:=by
  obtain ⟨D,hD⟩:=hK.bddAbove
  have h2:0 < log 2:=log_pos (by norm_num)
  refine ⟨max D 0 / log 2 + 1,by positivity,fun X hX n hn => ?_⟩
  obtain ⟨hn,ht⟩:=hn
  have ht:=(hD ht).trans (le_max_left D 0)
  rw [logAt,log_div (by positivity) (by positivity)] at ht
  have h:max D 0 ≤ max D 0 / log 2 * log X:=
    calc _ = max D 0 / log 2 * log 2:=by field_simp
         _ ≤ _:=by gcongr
  linarith

theorem atom_local (α C:ℝ) (hK:IsCompact K):
    ∃ D > (0:ℝ), ∀ X:ℝ,2 ≤ X → ∀ n ∈ points X K, ∀ a:ℝ,a ≤ C * (n:ℝ)^α →
      weight n * a ≤ D * X^α * log X / X:=by
  obtain ⟨D,hD,h⟩:=rpow_points (α-1) hK
  obtain ⟨E,hE,he⟩:=log_points hK
  refine ⟨E * (max C 1 * D),by positivity,fun X hX n hn a ha => ?_⟩
  have hn':=hn.1
  have hX':0 < X:=by positivity
  have hL:0 ≤ log X:=log_nonneg (by linarith)
  calc
    _ ≤ weight n * (max C 1 * (n:ℝ)^α):=by
      exact mul_le_mul_of_nonneg_left (ha.trans (by gcongr; exact le_max_left ..)) (weight_nonneg hn')
    _ = log n * (max C 1 * (n:ℝ)^(α-1)):=by rw [weight,rpow_sub_one (by positivity)]; ring
    _ ≤ E * log X * (max C 1 * (D * X^(α-1))):=by
      apply mul_le_mul (he X hX n hn) _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (h X hX' n hn) (by positivity)
    _ = _:=by rw [rpow_sub_one hX'.ne']; ring

theorem mass_log (α C:ℝ) (hK:IsCompact K):
    ∃ D > (0:ℝ), ∀ X:ℝ,2 ≤ X → ∀ d:ℕ → ℂ,
    GrowthAt d α C → mass d X K ≤ D * X^α * log X:=by
  obtain ⟨D,hD,h⟩:=atom_local α C hK
  obtain ⟨E,hE,he⟩:=card_points hK
  refine ⟨E*D,by positivity,fun X hX d hg => ?_⟩
  have hX':0 < X:=by positivity
  have hL:0 ≤ log X:=log_nonneg (by linarith)
  rw [mass_eq d hX' hK]
  calc
    _ ≤ ∑ _n ∈ (finite_points hX' hK).toFinset,D * X^α * log X / X:=by
      apply Finset.sum_le_sum
      intro n hn
      rw [Finite.mem_toFinset] at hn
      exact h X hX n hn _ (hg n hn.1)
    _ ≤ E * X * (D * X^α * log X / X):=by
      rw [Finset.sum_const,nsmul_eq_mul, ← ncard_eq_toFinset_card _ (finite_points hX' hK)]
      exact mul_le_mul_of_nonneg_right (he X hX') (by positivity)
    _ = _:=by field_simp

theorem absorb_log {X α C ε:ℝ} (hX:0 < X) (hC:0 ≤ C) (hε:0 < ε):
    C * X^α * log X ≤ C / ε * X^(α+ε):=by
  calc
    _ ≤ C * X^α * (X^ε / ε):=by gcongr; exact log_le_rpow_div hX.le hε
    _ = _:=by rw [rpow_add hX]; ring

theorem mass_local (α C:ℝ) (hK:IsCompact K) {ε:ℝ} (hε:0 < ε):
    ∃ D > (0:ℝ), ∀ X:ℝ,2 ≤ X → ∀ d:ℕ → ℂ,
    GrowthAt d α C → mass d X K ≤ D * X^(α+ε):=by
  obtain ⟨D,hD,h⟩:=mass_log α C hK
  exact ⟨D / ε,by positivity,fun X hX d hg =>
    (h X hX d hg).trans (absorb_log (by positivity) hD.le hε)⟩

end CurveBSD.BSDSpec.Trace.Sums
end

noncomputable section
/- Adapted from BSD.Plate.CyclTwo with the changes described above. -/
namespace CurveBSD.BSD.Plate
open Filter Topology

section
local instance (priority:=2000) (K:Type) [Field K]:Algebra K (AlgebraicClosure K):=
  inferInstance

lemma cycMod_rat_surjective (n:ℕ) [NeZero n]:
    Function.Surjective (Common.cycMod ℚ n):=by
  intro u
  obtain ⟨ζ,hζ⟩:=HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure ℚ) n
  have h':=hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  have h:=Polynomial.cyclotomic.irreducible_rat (NeZero.pos n)
  obtain ⟨g,hg⟩ : ∃ g:GalAbs ℚ,g ζ = ζ ^ u.val.val:=by
    apply minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic _)
    rw [← h'.minpoly_eq_cyclotomic_of_irreducible h,
      hζ.minpoly_eq_cyclotomic_of_irreducible h]
    exact minpoly.aeval _ _
  exact ⟨g,Units.ext ((Common.cycMod_unique g hζ _).mpr hg)⟩

end

end CurveBSD.BSD.Plate
end

noncomputable section
/- Adapted from BSD.P6.Patch.Rise.Rise with the changes described above. -/
open Filter
namespace CurveBSD.BSD.P6.Patch.Rise

open Filter Function Matrix
open scoped Topology

variable {p:ℕ} [Fact p.Prime]

def red:Matrix (Fin 2) (Fin 2) ℤ_[p] →+* Matrix (Fin 2) (Fin 2) (ZMod p):=PadicInt.toZMod.mapMatrix

private lemma div {x:Matrix (Fin 2) (Fin 2) ℤ_[p]} (h:red x = 0) : ∃ y,x = p • y:=by
  have this (i j):(p:ℤ_[p]) ∣ x i j:=by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod,RingHom.mem_ker]
    exact congrArg (fun a => a i j) h
  choose y e using this
  exact ⟨of y,ext fun i j => (e i j).trans (nsmul_eq_mul ..).symm⟩

@[simp] private lemma van (x:Matrix (Fin 2) (Fin 2) ℤ_[p]):red (p • x) = 0:=by
  rw [map_nsmul]
  ext
  simp [nsmul_eq_mul,ZMod.natCast_self]

/-- The indicated residue occurs at step n. -/
def born (S:Submonoid (Matrix (Fin 2) (Fin 2) ℤ_[p])) (n:ℕ) (a:Matrix (Fin 2) (Fin 2) (ZMod p)):Prop:=
  ∃ x,red x = a ∧ 1 + p^n • x ∈ S

private lemma pow (large:5 ≤ p) (x:Matrix (Fin 2) (Fin 2) ℤ_[p]) (h:red x ^ 2 = 0) (n:ℕ):
    ∃ y,red y = red x ∧ (1 + p^n • x)^p = 1 + p^(n+1) • y:=by
  let z:=p^n • x
  have hs:red (x*z) = 0:=by
    rw [mul_smul_comm,map_nsmul,map_mul, ← pow_two,h,smul_zero]
  obtain ⟨u,eu⟩:=div hs
  have hl:z ^ p = p^(n+1) • (u * z^(p-2)):=by
    calc
      _ = z*z * z^(p-2):=by rw [← pow_two, ← pow_add,show 2+(p-2)=p by omega]
      _ = _:=by rw [smul_mul_assoc,eu, ← mul_smul, ← pow_succ,smul_mul_assoc]
  rw [add_comm 1,(Commute.one_right z).add_pow_prime_eq Fact.out,hl]
  simp only [one_pow,mul_one]
  rw [← nsmul_eq_mul,show p • z = p^(n+1) • x by rw [pow_succ',mul_smul],
      smul_mul_assoc,add_comm _ (1:Matrix (Fin 2) (Fin 2) ℤ_[p]),add_assoc, ← smul_add]
  refine ⟨_, ?_,rfl⟩
  have hz:red (z^(p-2)) = 0:=by
    rw [show p-2=1+1+(p-4) by omega,pow_add,pow_add,pow_one,
        map_mul,smul_mul_assoc,map_nsmul,hs]
    simp
  rw [map_add,map_mul,hz,mul_zero,zero_add,Finset.mul_sum,map_sum,Finset.sum_eq_single 1]
  · simp [Nat.div_self (show 0<p by omega)]
  · intro k hk hk'
    rw [Finset.mem_Ioo] at hk
    rw [show k-1=1+(k-2) by omega,pow_add,pow_one,mul_assoc z, ← mul_assoc,map_mul,hs,zero_mul]
  · intro h; simp at h; omega

variable (S:Submonoid (Matrix (Fin 2) (Fin 2) ℤ_[p]))
    (large:5 ≤ p)
    (lift : ∀ a:Matrix (Fin 2) (Fin 2) (ZMod p),a.det = 1 → ∃ x ∈ S,red x = a)
    (only : ∀ x ∈ S,x.det = 1)

private lemma born.add {n:ℕ} {a b:Matrix (Fin 2) (Fin 2) (ZMod p)}:
    born S (n+1) a → born S (n+1) b → born S (n+1) (a+b):=by
  rintro ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
  refine ⟨x+y+p^(n+1) • (x*y),by rw [map_add,pow_succ',mul_smul,van,map_add,add_zero], ?_⟩
  convert S.mul_mem hx hy using 1
  simp only [mul_add,add_mul,mul_one,one_mul,smul_mul_assoc,mul_smul_comm,smul_add,add_assoc]

include large lift

private lemma born_nil (a:Matrix (Fin 2) (Fin 2) (ZMod p)) (ha:a^2 = 0) (hd:(1+a).det = 1) (n:ℕ):
    born S n a:=by
  induction n with
  | zero =>
    obtain ⟨x,m,e⟩:=lift _ hd
    exact ⟨x-1,by simp [e],by simpa⟩
  | succ n ih =>
    obtain ⟨x,rfl,hx⟩:=ih
    obtain ⟨y,e,f⟩:=pow large x ha n
    exact ⟨_,e,f ▸ S.pow_mem hx p⟩

private lemma born_trace (a:Matrix (Fin 2) (Fin 2) (ZMod p)) (ha:a.trace = 0) (n:ℕ):
    born S (n+1) a:=by
  let b:=a 0 0
  have e:a 1 1 = -b:=by
    rw [trace_fin_two] at ha
    exact eq_neg_of_add_eq_zero_right ha
  have decomp:a = !![b,b;-b,-b] + !![0,a 0 1-b;0,0] + !![0,0;a 1 0+b,0]:=by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e,b]
  rw [decomp]
  refine born.add _ (born.add _ ?_ ?_) ?_
  all_goals
    apply born_nil S large lift
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [sq,mul_apply,Fin.sum_univ_two]
    · simp [det_fin_two] <;> ring

omit large lift in
private lemma trace_nil {x:Matrix (Fin 2) (Fin 2) ℤ_[p]} {n:ℕ} (h:(1+p^(n+1) • x).det = 1):
    (red x).trace = 0:=by
  have t:x.trace + p^(n+1) • x.det = 0:=by
    have ne:(p:ℤ_[p]) ^ (n+1) ≠ 0:=pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)
    apply mul_left_cancel₀ ne
    simp only [det_fin_two,trace_fin_two,Matrix.add_apply,one_apply,Matrix.smul_apply] at *
    norm_num [nsmul_eq_mul] at h
    simp only [nsmul_eq_mul,Nat.cast_pow]
    linear_combination h
  have:=congrArg PadicInt.toZMod t
  rw [trace_fin_two,pow_succ',mul_smul,map_add,map_add,map_nsmul] at this
  rw [trace_fin_two]
  simpa [nsmul_eq_mul,ZMod.natCast_self] using! this

include only

private lemma approach (x:Matrix (Fin 2) (Fin 2) ℤ_[p]) (hx:x.det = 1) (n:ℕ):
    ∃ y ∈ S, ∃ z,x-y = p^(n+1) • z:=by
  induction n with
  | zero =>
    obtain ⟨y,m,e⟩:=lift (red x) (by rw [red, ← RingHom.map_det,hx,map_one])
    exact ⟨_,m,by simpa using div (x:=x-y) (by rw [map_sub,e,sub_self])⟩
  | succ n ih =>
    obtain ⟨y,m,z,e⟩:=ih
    let u:=y.adjugate*z
    have hy:=only y m
    have ex:x = y*(1+p^(n+1) • u):=by
      rw [mul_add,mul_smul_comm, ← mul_assoc,mul_adjugate,hy,one_smul,one_mul,mul_one, ← e]
      abel
    rw [ex,det_mul,hy,one_mul] at hx
    obtain ⟨v,hv,mv⟩:=born_trace S large lift _ (trace_nil hx) n
    obtain ⟨w,hw⟩:=div (x:=u-v) (by rw [map_sub,hv,sub_self])
    refine ⟨_,mul_mem m mv,y*w, ?_⟩
    rw [ex, ← mul_sub,add_sub_add_left_eq_sub, ← smul_sub,hw, ← mul_smul, ← pow_succ,mul_smul_comm]

theorem all (closed:IsClosed (S:Set (Matrix (Fin 2) (Fin 2) ℤ_[p]))) (x:Matrix (Fin 2) (Fin 2) ℤ_[p]) (hx:x.det = 1):x ∈ S:=by
  choose y m e using approach S large lift only x hx
  refine closed.mem_of_tendsto (f:=y) (b:=atTop) ?_ (Eventually.of_forall m)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have small:=(PadicInt.norm_lt_one_iff_dvd (p:ℤ_[p])).mpr dvd_rfl
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) small).comp (tendsto_add_atTop_nat 1))
  obtain ⟨z,hz⟩:=e n
  rw [norm_sub_rev, ← Matrix.sub_apply,hz,Matrix.smul_apply,nsmul_eq_mul,
    Nat.cast_pow,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

end CurveBSD.BSD.P6.Patch.Rise
end

noncomputable section
/- Adapted from BSD.P6.Patch.Comm with the changes described above. -/
namespace CurveBSD.BSD.P6.Patch

open scoped commutatorElement

lemma closedComm_le {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R:Type*} [CommMonoid R] [TopologicalSpace R] [T2Space R]
    {d:G →* R} (hc:Continuous d):
    (commutator G).topologicalClosure ≤ d.ker:=by
  refine Subgroup.topologicalClosure_minimal _ (Subgroup.commutator_le.mpr ?_)
    (isClosed_eq hc continuous_const)
  intro g _ h _
  have q:d.toHomUnits ⁅g,h⁆ = 1:=by
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm ..
  exact congrArg Units.val q

end CurveBSD.BSD.P6.Patch
end

noncomputable section
/- Adapted from BSD.P6.Patch.Rise.Lift with the changes described above. -/
namespace CurveBSD.BSD.P6.Patch.Rise

open Filter Function Matrix
open scoped Topology

variable {p:ℕ} [Fact p.Prime]

open scoped MatrixGroups

variable {G:Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

private lemma perfect (large:5 ≤ p):commutator SL(2,ZMod p) = ⊤:=by
  have k (n:ℕ) (a:0 < n) (b:n < p):(n:ZMod p) ≠ 0:=
    mt (ZMod.natCast_eq_zero_iff ..).mp (Nat.not_dvd_of_pos_of_lt a b)
  have h:=k 2 (by omega) (by omega)
  have g:=k 3 (by omega) (by omega)
  refine SL2.commutator_eq_top h (fun e => g ?_)
  push_cast at *
  linear_combination e

private lemma derive_two (large:5 ≤ p) (ρ:G →* Matrix (Fin 2) (Fin 2) ℤ_[p]) (hc:Continuous ρ)
    (hit : ∀ a:Matrix (Fin 2) (Fin 2) (ZMod p),a.det = 1 → ∃ g,red (ρ g) = a)
    (x:Matrix (Fin 2) (Fin 2) ℤ_[p]) (hx:x.det = 1):
    ∃ g ∈ (commutator G).topologicalClosure,ρ g = x:=by
  let f:G →* GL (Fin 2) (ZMod p):=(red.toMonoidHom.comp ρ).toHomUnits
  let i:SL(2,ZMod p) →* GL (Fin 2) (ZMod p):=Matrix.SpecialLinearGroup.toGL
  have r:i.range ≤ f.range:=by
    rintro _ ⟨a,rfl⟩
    obtain ⟨g,hg⟩:=hit _ a.2
    exact ⟨g,Units.ext hg⟩
  have rr:Subgroup.map i ⊤ ≤ Subgroup.map f (commutator G):=by
    rw [← perfect large,map_commutator_eq,map_commutator_eq]
    exact Subgroup.commutator_mono r r
  let d:=detMonoidHom.comp ρ
  have kd:(commutator G).topologicalClosure ≤ d.ker:=closedComm_le hc.matrix_det
  refine all ((commutator G).topologicalClosure.toSubmonoid.map ρ) large ?_ ?_ ?_ x hx
  · intro a ha
    obtain ⟨g,hg,e⟩:=rr (show i ⟨a,ha⟩ ∈ _ from ⟨_,Subgroup.mem_top _,rfl⟩)
    exact ⟨_,⟨_,Subgroup.le_topologicalClosure _ hg,rfl⟩,congrArg Units.val e⟩
  · rintro _ ⟨g,hg,rfl⟩; exact kd hg
  · exact (((commutator G).isClosed_topologicalClosure).isCompact.image hc).isClosed

theorem derive {ι:Type*} [Fintype ι] [DecidableEq ι] (dim:Fintype.card ι = 2)
    (large:5 ≤ p) (ρ:G →* Matrix ι ι ℤ_[p]) (hc:Continuous ρ)
    (hit : ∀ a:Matrix ι ι (ZMod p),a.det = 1 → ∃ g,(ρ g).map PadicInt.toZMod = a)
    (x:Matrix ι ι ℤ_[p]) (hx:x.det = 1):
    ∃ g ∈ (commutator G).topologicalClosure,ρ g = x:=by
  let e:=Fintype.equivFinOfCardEq dim
  let m:=reindexAlgEquiv ℤ_[p] ℤ_[p] e
  let s:=m.toRingEquiv.toMulEquiv.toMonoidHom.comp ρ
  have l (a:Matrix (Fin 2) (Fin 2) (ZMod p)) (ha:a.det = 1) : ∃ g,red (s g) = a:=by
    obtain ⟨g,hg⟩:=hit _ ((det_reindex_self e.symm _).trans ha)
    exact ⟨g,(congrArg (reindex e e) hg).trans ((reindex e e).apply_symm_apply a)⟩
  obtain ⟨g,hg,q⟩:=derive_two large s (hc.matrix_reindex e e) l _ ((det_reindex_self e _).trans hx)
  exact ⟨_,hg,m.injective q⟩

end CurveBSD.BSD.P6.Patch.Rise
end

noncomputable section
/- Adapted from BSDSpec.Trace.Est.Probe with the changes described above. -/
open scoped ContDiff
namespace CurveBSD

namespace BSDSpec.Trace.Est

open scoped ContDiff
open Real Finset

def stirling:ℕ → ℕ → ℝ
  | 0,j => if j = 0 then 1 else 0
  | k+1,j =>
      -(k * stirling k j + (if j = 0 then 0 else stirling k (j-1))) / (k+1:ℝ)

lemma stirling_zero {k j:ℕ} (h:k < j):stirling k j = 0:=by
  induction k generalizing j with
  | zero => rw [stirling,ite_eq_right (by omega)]
  | succ k ih =>
    rw [stirling,ite_eq_right (by omega),ih (show k < j by omega),ih (by omega)]
    simp

def logCoeff (k:ℕ) (ψ:ℝ → ℂ) (y:ℝ):ℂ:=
  ∑ j ∈ range (k+1),stirling k j * iteratedDeriv j ψ y

lemma logCoeff_zero (ψ:ℝ → ℂ) (y:ℝ):logCoeff 0 ψ y = ψ y:=by
  simp [logCoeff,stirling]

variable {ψ:ℝ → ℂ}

lemma hasDerivAt_logCoeff (hψ:ContDiff ℝ ∞ ψ) (k:ℕ) (y:ℝ):
    HasDerivAt (logCoeff k ψ)
      (-(k+1:ℂ) * logCoeff (k+1) ψ y - k * logCoeff k ψ y) y:=by
  let S j:=(stirling k j:ℂ)
  let D j:=iteratedDeriv j ψ y
  let prev j:=if j = 0 then 0 else stirling k (j-1)
  have sum_prev:
      ∑ j ∈ range (k+2),(prev j:ℂ) * D j = ∑ j ∈ range (k+1),S j * D (j+1):=by
    rw [sum_range_succ']
    simp [prev,S]
  have pad:
      ∑ j ∈ range (k+2),S j * D j = logCoeff k ψ y:=by
    rw [sum_range_succ,show S (k+1) = 0 by simp [S,stirling_zero],zero_mul,add_zero]
    rfl
  have recu : -(k+1:ℂ) * logCoeff (k+1) ψ y =
      k * logCoeff k ψ y + ∑ j ∈ range (k+2),(prev j:ℂ) * D j:=by
    rw [← pad,logCoeff,mul_sum,mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [stirling]
    change -(k+1:ℂ) * (↑(-(k * stirling k j + prev j) / (k+1:ℝ)) * D j) = _
    unfold S
    push_cast
    field_simp
  rw [recu,sum_prev,add_sub_cancel_left]
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.const_mul _ ?_
  rw [show D (j+1) = _ from congrFun iteratedDeriv_succ y]
  exact (hψ.differentiable_iteratedDeriv _ (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)) _).hasDerivAt

def logPoly (u:ℕ) (ψ:ℝ → ℂ) (t x:ℝ):ℂ:=
  ∑ k ∈ range u,logCoeff k ψ t * (x:ℂ) ^ k

lemma logPoly_zero {u:ℕ} (hu:0 < u) (y:ℝ):
    logPoly u ψ y 0 = ψ y:=by
  obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hu.ne'
  simp [logPoly,sum_range_succ',logCoeff_zero]

lemma hasDerivAt_logPoly {r:ℝ} (hr:1 + r ≠ 0) (hψ:ContDiff ℝ ∞ ψ) (u:ℕ) (y:ℝ):
    HasDerivAt (fun s => logPoly u ψ (y + log (1 + s)) s)
      (-(u:ℂ) * logCoeff u ψ (y + log (1+r)) * (r:ℂ) ^ (u-1) / (1+r)) r:=by
  have ha:=(((hasDerivAt_id' r).const_add 1).log hr).const_add y
  induction u with
  | zero => simpa [logPoly] using (hasDerivAt_const r (0:ℂ))
  | succ k ih =>
    have hb:=(hasDerivAt_logCoeff hψ k _).scomp r ha
    have ht:=hb.mul ((hasDerivAt_id' r).ofReal_comp.pow k)
    unfold logPoly
    simp_rw [sum_range_succ]
    convert! ih.add ht using 1
    have:(1:ℂ) + r ≠ 0:=by exact_mod_cast hr
    simp only [Function.comp_apply,Complex.real_smul,Pi.pow_apply]
    cases k <;> simp only [Nat.add_sub_cancel] <;> push_cast <;> field_simp <;> ring

lemma logRemainder {u:ℕ} (hu:0 < u):
    ∃ B:ℝ,0 ≤ B ∧ ∀ {ψ:ℝ → ℂ},ContDiff ℝ ∞ ψ → ∀ {C:ℝ},
    (∀ j ≤ u, ∀ y, ‖iteratedDeriv j ψ y‖ ≤ C) →
    ∀ {x:ℝ}, |x| ≤ 1/2 → ∀ t,
      ‖ψ (t-log (1+x)) - logPoly u ψ t x‖ ≤ B * C * |x| ^ u:=by
  let A := ∑ j ∈ range (u+1), |stirling u j|
  have hA:0 ≤ A:=by unfold A; positivity
  refine ⟨2 * u * A,by positivity, ?_⟩
  intro ψ hψ C hC x hx t
  have hC0:=(norm_nonneg _).trans (hC u le_rfl t)
  have bound (y:ℝ) : ‖logCoeff u ψ y‖ ≤ A * C:=by
    unfold A
    rw [sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    gcongr
    exact hC j (Nat.lt_succ_iff.mp (mem_range.mp hj)) y
  let y:=t - log (1+x)
  let f (s:ℝ):=logPoly u ψ (y + log (1+s)) s
  let f' (r:ℝ):ℂ:=
    -(u:ℂ) * logCoeff u ψ (y + log (1+r)) * (r:ℂ) ^ (u-1) / (1+r)
  let I:=Set.Icc (-|x|) |x|
  have low {r} (hr:r ∈ I):(1:ℝ)/2 ≤ 1+r:=by linarith [hr.1]
  have D (r) (hr:r ∈ I):HasDerivWithinAt f (f' r) I r:=
    (hasDerivAt_logPoly (ne_of_gt <| lt_of_lt_of_le (by norm_num) (low hr)) hψ u y).hasDerivWithinAt
  have B (r) (hr:r ∈ I) : ‖f' r‖ ≤ 2 * u * A * C * |x| ^ (u-1):=by
    have lo:(1:ℝ)/2 ≤ ‖(1:ℂ)+r‖ := (low hr).trans (by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs]
      exact le_abs_self _)
    unfold f'
    rw [norm_div,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,norm_neg,
      Complex.norm_natCast]
    calc
      _ ≤ (u:ℝ) * (A*C) * |x| ^ (u-1) / (1/2):=by
        gcongr ?_ * ?_ * ?_ ^ _ / ?_
        · exact bound _
        · exact abs_le.mpr hr
      _ = _:=by ring
  have m:=(convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le D B
    (show x ∈ I from abs_le.mp le_rfl)
    (show 0 ∈ I from abs_le.mp (by simp))
  rw [zero_sub,norm_neg,Real.norm_eq_abs,mul_assoc, ← pow_succ,Nat.sub_add_cancel hu] at m
  simpa [f,logPoly_zero hu,y] using m

end BSDSpec.Trace.Est

namespace BSDSpec.Trace.Est

open Finset

/-- Tolerance in the active pivot block. -/
def tolerance (u:ℕ):ℝ:=1 / (2 * (u+1:ℝ))

lemma tolerance_pos (u:ℕ):0 < tolerance u:=by unfold tolerance; positivity

variable {u:ℕ}

/-- Start with a few rows, and leave the rest identity rows. If entries have norm
at most one and the active pivot block is sufficiently close to identity, we
get an invertible matrix, with bounded inverse. -/
lemma pivot (P:Matrix (Fin u) (Fin u) ℂ) (act:Fin u → Prop)
    (row : ∀ i, ¬ act i → ∀ j,P i j = if i = j then 1 else 0)
    (norm_le : ∀ i j, ‖P i j‖ ≤ 1)
    (diag : ∀ i,P i i = 1)
    (small : ∀ i j,act i → act j → i ≠ j → ‖P i j‖ ≤ tolerance u):
    ∃ Q,P * Q = 1 ∧ Q * P = 1 ∧ ∀ i j, ‖Q i j‖ ≤ 2 * (u+1:ℝ):=by
  have tol:=tolerance_pos u
  have est (x:Fin u → ℂ) : ‖x‖ ≤ 2 * (u+1:ℝ) * ‖P.mulVec x‖ := by
    let y:=P.mulVec x
    have off (j) (hj : ¬ act j):x j = y j:=by
      simp [y,Matrix.mulVec,dotProduct,row _ hj]
    have almost : ‖x-y‖ ≤ u * (tolerance u * ‖x‖ + ‖y‖):=by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
      by_cases hi : ¬ act i
      · rw [Pi.sub_apply,off i hi,sub_self,norm_zero]
        positivity
      have hi:act i:=not_not.mp hi
      rw [show x-y = (1-P).mulVec x by rw [Matrix.sub_mulVec,Matrix.one_mulVec]]
      rw [Matrix.mulVec,dotProduct]
      refine (norm_sum_le _ _).trans ?_
      rw [show u * (tolerance u * ‖x‖ + ‖y‖) =
        ∑ _j:Fin u,(tolerance u * ‖x‖ + ‖y‖) by simp [mul_add]]
      refine sum_le_sum fun j _ => ?_
      rw [Matrix.sub_apply,Matrix.one_apply]
      by_cases hij:i = j
      · rw [ite_eq_left hij,hij,diag,sub_self,zero_mul,norm_zero]
        positivity
      rw [ite_eq_right hij,zero_sub,norm_mul,norm_neg]
      by_cases hj:act j
      · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
        exact mul_le_mul (small i j hi hj hij) (norm_le_pi_norm x j) (norm_nonneg _) tol.le
      · refine le_add_of_nonneg_of_le (by positivity) ?_
        rw [off j hj]
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le _ _)).trans (norm_le_pi_norm y j)
    have t:u * tolerance u ≤ 1/(2:ℝ):=by
      unfold tolerance; field_simp; linarith
    change ‖x‖ ≤ 2 * (u+1:ℝ) * ‖y‖
    linarith [mul_le_mul_of_nonneg_right t (norm_nonneg x),norm_le_norm_sub_add x y]
  have inj:Function.Injective P.mulVec:=by
    change Function.Injective P.toLin'
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [Matrix.toLin'_apply] at hx
    simpa [hx] using est x
  obtain ⟨Q,h1,h2⟩:=isUnit_iff_exists.mp (Matrix.mulVec_injective_iff_isUnit.mp inj)
  refine ⟨Q,h1,h2,fun i j => ?_⟩
  let x:=Q.col j
  refine (norm_le_pi_norm x i).trans ((est _).trans ?_)
  apply mul_le_of_le_one_right (by positivity)
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
  change ‖(P*Q) k j‖ ≤ _
  rw [h1,Matrix.one_apply]
  split <;> simp

open scoped ComplexConjugate

lemma pivot_real {P Q:Matrix (Fin u) (Fin u) ℂ}
    (h1:P * Q = 1) (h2:Q * P = 1)
    (hp : ∀ i j,(P i j).im = 0) (i j):(Q i j).im = 0:=by
  have p:P.map conj = P:=Matrix.ext fun i j => Complex.conj_eq_iff_im.mpr (hp i j)
  have q:Q.map conj = Q:=by
    refine left_inv_eq_right_inv ?_ h1
    calc
      _ = Q.map conj * P.map conj:=by rw [p]
      _ = 1:=by rw [← Matrix.map_mul,h2,Matrix.map_one _ (map_zero _) (map_one _)]
  exact Complex.conj_eq_iff_im.mp (show (Q.map conj) i j = _ by rw [q])

end BSDSpec.Trace.Est

namespace BSDSpec.Trace.Est

open scoped ContDiff
open Sums Real MeasureTheory Filter

def tilt (c:ℕ → ℂ) (X:ℝ) (ψ:ℝ → ℂ) (j:ℕ):ℂ:=
  test c X (iteratedDeriv j ψ)

def jet (c:ℕ → ℂ) (X a:ℝ) (ψ:ℝ → ℂ) (i:ℕ):ℂ:=
  ((X ^ (-a):ℝ):ℂ) ^ i *
    ∑ j ∈ Finset.range (i+1),stirling i j * tilt c X ψ j

lemma jet_zero (c:ℕ → ℂ) (X a:ℝ) (ψ:ℝ → ℂ):
    jet c X a ψ 0 = test c X ψ:=by
  simp [jet,stirling,tilt]

/-- Test functions at scale Y. -/
structure Ready (real:Prop) (u:ℕ) (C Y:ℝ) (ψ:ℝ → ℂ):Prop where
  smooth:ContDiff ℝ ∞ ψ
  supp:Function.support ψ ⊆ Set.Icc (-C) C
  im:real → ∀ t,(ψ t).im = 0
  ltwo:l2 ψ ≤ C
  sup : ∀ j ≤ u, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ C * Y ^ (j + 1/2:ℝ)

variable {u:ℕ}

/-- Scale X^(−a) for shifts, X^b for test functions. Each active jet must be
large; we also ask pivot conditions. -/
def Hits (c:ℕ → ℂ) (real:Prop) (X a b:ℝ) (w s:Fin u → ℝ) (C:ℝ):Prop:=
  ∀ i,0 < w i → ∃ ψ,Ready real u C (X ^ b) ψ ∧
    X ^ s i ≤ ‖jet c X a ψ i.val‖ ∧
    (∀ j:Fin u, ‖jet c X a ψ j.val‖ ≤ ‖jet c X a ψ i.val‖) ∧
    (∀ j,0 < w j → i ≠ j → ‖jet c X a ψ j.val‖ ≤ tolerance u * ‖jet c X a ψ i.val‖)

/-- Range of the arithmetic obstruction. -/
structure Budget (α Z d a b:ℝ) (w s:Fin u → ℝ):Prop where
  many:0 < u
  bpos:0 < b
  gap:b < a
  below:a < 1
  depth:4 < u * (a-b)
  za:Z * a < 1
  nonneg : ∀ i,0 ≤ w i
  cap : ∀ i,d * w i < 1
  total:Z * a < ∑ i,d * w i
  target : ∀ i,0 < w i → α - 1/2 + a/2 + w i < s i

lemma Budget.apos {α Z d a b:ℝ} {w s:Fin u → ℝ} (h:Budget α Z d a b w s):
    0 < a:=h.bpos.trans h.gap

lemma Ready.mono {real:Prop} {C C' Y Y':ℝ} {ψ:ℝ → ℂ} (h:Ready real u C Y ψ)
    (hC:0 ≤ C) (hC':C ≤ C') (hY:0 ≤ Y) (hY':Y ≤ Y'):
    Ready real u C' Y' ψ:=
  ⟨h.smooth,h.supp.trans (Set.Icc_subset_Icc (neg_le_neg hC') hC'),h.im,h.ltwo.trans hC',
    fun j hj t => (h.sup j hj t).trans (by gcongr; exact hC.trans hC')⟩

lemma exists_depth {d:ℝ} (hd:0 < d) (n:ℕ) : ∃ u:ℕ,n < u ∧ 4 < u * d:=by
  obtain ⟨u,hu⟩:=exists_nat_gt (max (n:ℝ) (4/d))
  obtain ⟨h1,h2⟩:=max_lt_iff.mp hu
  exact ⟨u,by exact_mod_cast h1,(div_lt_iff₀ hd).mp h2⟩

end BSDSpec.Trace.Est

end CurveBSD
end

noncomputable section
/- Adapted from BSD.P7.Kick with the changes described above. -/
namespace CurveBSD.BSD.P7

/-- Weighted test on all primes (input zero at excluded ones). -/
def primeTest (v:Nat.Primes → ℂ) (X:ℝ) (ψ:ℝ → ℂ):ℂ:=
  ∑ᶠ p:Nat.Primes,((Real.log (p:ℝ) / (p:ℝ):ℝ):ℂ) *
    v p * ψ (Real.log ((p:ℝ) / X))

variable {u:ℕ}

/-- Conditions on response data.
`w` parametrizes digit allocations; `s` parametrizes response strengths.
`Q` inverse of coefficient matrix `P`.
Translation scale d = 1/R. No response needed on inactive rows. -/
structure TestData (real:Prop) (w s:Fin u → ℝ) (X R C:ℝ)
    (L:(ℝ → ℂ) → ℂ) (P Q:Matrix (Fin u) (Fin u) ℂ)
    (ψ:Fin u → ℝ → ℂ):Prop where
  mul:P * Q = 1
  inv:Q * P = 1
  norm_P (i j) : ‖P i j‖ ≤ C
  norm_Q (i j) : ‖Q i j‖ ≤ C
  real_P:real → ∀ i j,(P i j).im = 0

  real_Q:real → ∀ i j,(Q i j).im = 0
  real_ψ:real → ∀ i t,(ψ i t).im = 0
  support (i):Function.support (ψ i) ⊆ Set.Icc (-C) C
  sup (i t) : ‖ψ i t‖ ≤ C * Real.sqrt R
  integral (i) : ∫ t, ‖ψ i t‖ ^ 2 ≤ C
  lip (i x y):dist (ψ i x) (ψ i y) ≤ C * (Real.sqrt R * R) * dist x y
  response : ∀ i,0 < w i → ∀ t:ℝ, |t| ≤ 1 →
    ‖X ^ (-s i) • L (fun r => ψ i (r - Real.log (1 + t / R))) -
      ∑ j,P i j * (t:ℂ) ^ j.val‖ ≤ C * X ^ (-(2:ℝ))

def Kicks (real:Prop) (w s:Fin u → ℝ) (X R C:ℝ)
    (L:(ℝ → ℂ) → ℂ):Prop:=
  ∃ P Q ψ,TestData real w s X R C L P Q ψ

end CurveBSD.BSD.P7
end

noncomputable section
/- Adapted from BSDSpec.Trace.Est.Trigger with the changes described above. -/
open Filter
open scoped ContDiff
namespace CurveBSD

namespace BSDSpec.Trace.Est

open scoped ContDiff
open Sums Real MeasureTheory Filter

open BSD.P7

lemma test_scale (c:ℕ → ℂ) (X:ℝ) (z:ℂ) (ψ:ℝ → ℂ):
    test c X (fun t => z * ψ t) = z * test c X ψ:=by
  rw [test,test,mul_finsum_mem]
  exact finsum_mem_congr rfl (fun _ _ => mul_left_comm _ _ _)

/-- The cost of turning Hits into Kicks, including the bounds for
the tests and response matrices. -/
def fee (u:ℕ) (C:ℝ):ℝ:=max (max C (C^2)) (2*(u+1))

lemma fee_one_le (u:ℕ) (C:ℝ):1 ≤ fee u C:=
  le_max_of_le_right (by linarith [Nat.cast_nonneg (α:=ℝ) u])

variable {real:Prop} {u:ℕ} {w s:Fin u → ℝ}
  {C X a b:ℝ} {c:ℕ → ℂ}

/-- A request for precision of the jet approximation, in the unit
interval of shifts, and for reality of jets. -/
def Accurate (c:ℕ → ℂ) (real:Prop) (X a b:ℝ) (w s:Fin u → ℝ) (C:ℝ):=
  ∀ ψ:ℝ → ℂ,Ready real u C (X ^ b) ψ →
    (real → ∀ j,(jet c X a ψ j).im = 0) ∧
    ∀ i,0 < w i → ∀ t:ℝ, |t| ≤ 1 →
    ‖test c X (fun r => ψ (r - log (1 + t/X^a))) -
      ∑ j:Fin u,jet c X a ψ j.val * (t:ℂ) ^ j.val‖ ≤ X ^ (s i - 2)

lemma Ready.scale {Y:ℝ} {ψ:ℝ → ℂ} (h:Ready real u C Y ψ)
    {z:ℂ} (hz : ‖z‖ ≤ 1) (hz':real → z.im = 0):
    Ready real u C Y (fun t => z * ψ t) where
  smooth:=contDiff_const.mul h.smooth
  supp:=fun _ ht => h.supp (right_ne_zero_of_mul ht)
  im:=fun r t => by simp [Complex.mul_im,hz' r,h.im r t]
  sup j hj t:=by
    rw [iteratedDeriv_const_mul_field,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (h.sup j hj t)
  ltwo:=by
    simp_rw [l2,norm_mul,mul_pow,integral_const_mul,
      sqrt_mul (sq_nonneg _),sqrt_sq (norm_nonneg _)]
    exact (mul_le_of_le_one_left (sqrt_nonneg _) hz).trans h.ltwo

private lemma ready_zero (real:Prop) (u:ℕ) (hC:0 ≤ C) {Y:ℝ} (hY:0 ≤ Y):
    Ready real u C Y (fun _ => 0) where
  smooth:=contDiff_const
  supp:=by simp
  im:=by simp
  sup j _ t:=by simp; positivity
  ltwo:=by simpa [l2]

private structure HitRow (c:ℕ → ℂ) (real:Prop) (X a b:ℝ)
    (w s:Fin u → ℝ) (C:ℝ) (i:Fin u) (p:Fin u → ℂ) (ψ:ℝ → ℂ):Prop where
  diagonal:p i = 1
  norm : ∀ j, ‖p j‖ ≤ 1
  small : ∀ j,0 < w j → i ≠ j → ‖p j‖ ≤ tolerance u
  dormant : ¬ 0 < w i → ∀ j,p j = if i = j then 1 else 0
  im:real → ∀ j,(p j).im = 0
  ready:Ready real u C (X ^ b) ψ
  response:0 < w i → ∀ t:ℝ, |t| ≤ 1 →
    ‖X ^ (-s i) • test c X (fun r => ψ (r - log (1 + t/X^a))) -
      ∑ j,p j * (t:ℂ) ^ j.val‖ ≤ X ^ (-(2:ℝ))

private lemma get_row (hC:0 ≤ C) (hX:0 < X)
    (h:Hits c real X a b w s C) (ha:Accurate c real X a b w s C) (i:Fin u):
    ∃ p ψ,HitRow c real X a b w s C i p ψ:=by
  by_cases hi : ¬ 0 < w i
  · refine ⟨fun j => if i = j then 1 else 0,_,by simp,
      fun _ => by split <;> simp,fun j _ hij => by simpa [hij] using (tolerance_pos u).le,
      fun _ _ => rfl,fun _ _ => by split <;> simp,ready_zero _ _ hC (by positivity),
      fun hp => False.elim (hi hp)⟩
  obtain ⟨ψ,hψ,hlo,hmax,hsmall⟩:=h i (not_not.mp hi)
  obtain ⟨hr,hres⟩:=ha ψ hψ
  let z:=jet c X a ψ i
  have hz:0 < ‖z‖ := (rpow_pos_of_pos hX _).trans_le hlo
  let k:=((X ^ s i:ℝ):ℂ) / z
  have hk : ‖k‖ ≤ 1:=by
    unfold k
    rw [norm_div,Complex.norm_real]
    rw [Real.norm_of_nonneg (by positivity)]
    exact (div_le_one hz).mpr hlo
  have hk' (r:real):k.im = 0:=by simp [k,Complex.div_im,z,hr r]
  refine ⟨fun j => jet c X a ψ j.val / z,_,
    div_self (norm_pos_iff.mp hz),fun j => ?_,fun j hj hij => ?_,
    fun hn => False.elim (hi hn),
    fun r j => by simp [Complex.div_im,z,hr r],hψ.scale hk hk',
    fun hp t ht => ?_⟩
  · rw [norm_div]; exact (div_le_one hz).mpr (hmax j)
  · rw [norm_div]; exact (div_le_iff₀ hz).mpr (hsmall j hj hij)
  · have kk:((X ^ (-s i):ℝ):ℂ) * k = z⁻¹:=by
      unfold k
      rw [div_eq_mul_inv, ← mul_assoc, ← Complex.ofReal_mul, ← rpow_add hX]
      simp
    rw [test_scale,Complex.real_smul, ← mul_assoc,kk]
    simp_rw [div_eq_inv_mul _ z,mul_assoc, ← Finset.mul_sum]
    rw [← mul_sub,norm_mul,norm_inv, ← div_eq_inv_mul]
    apply (div_le_iff₀ hz).mpr
    refine (hres i hp t ht).trans ?_
    rw [sub_eq_add_neg,add_comm,rpow_add hX]
    gcongr

lemma trigger (hC:0 ≤ C) (hX:1 ≤ X) (hu:0 < u) (hb:b ≤ a)
    (h:Hits c real X a b w s C) (ha:Accurate c real X a b w s C):
    Kicks real w s X (X^a) (fee u C) (test c X):=by
  have hX0:0 < X:=zero_lt_one.trans_le hX
  choose f ψ hf using get_row hC hX0 h ha
  let P:Matrix (Fin u) (Fin u) ℂ := .of f
  obtain ⟨Q,h1,h2,hq⟩:=pivot P (fun i => 0 < w i)
    (fun i => (hf i).dormant) (fun i => (hf i).norm)
    (fun i => (hf i).diagonal) (fun i j _ => (hf i).small j)
  have hr (r:real) (i j):(P i j).im = 0:=(hf i).im r j
  have hc:C ≤ fee u C:=le_max_of_le_left (le_max_left ..)
  have ready (i):Ready real u (fee u C) (X ^ a) (ψ i):=
    (hf i).ready.mono hC hc (by positivity) (by gcongr)
  refine ⟨P,Q,ψ,h1,h2,
    fun i j => ((hf i).norm j).trans (fee_one_le u C),
    fun i j => (hq i j).trans (le_max_right ..),hr,
    fun r => pivot_real h1 h2 (hr r),fun r i => (ready i).im r,
    fun i => (ready i).supp, ?_, ?_, ?_, ?_⟩
  · intro i t
    simpa [sqrt_eq_rpow] using (ready i).sup 0 (Nat.zero_le _) t
  · intro i
    refine le_trans ?_ (le_max_of_le_left (le_max_right ..))
    exact (sqrt_le_iff.mp (hf i).ready.ltwo).2
  · intro i x y
    rw [dist_eq_norm,dist_eq_norm]
    apply convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (ready i).smooth.differentiable (by simp) _)
      _ (Set.mem_univ _) (Set.mem_univ _)
    intro t _
    have hpow:(X ^ a) ^ ((1:ℕ)+1/2:ℝ) = √(X ^ a) * X ^ a:=by
      rw [rpow_add (by positivity),sqrt_eq_rpow,Nat.cast_one,rpow_one,mul_comm]
    simpa [← hpow] using (ready i).sup 1 hu t
  · intro i hi t ht
    exact ((hf i).response hi t ht).trans (le_mul_of_one_le_left (by positivity) (fee_one_le u C))

end BSDSpec.Trace.Est

namespace BSDSpec.Trace.Est

open scoped ContDiff
open Sums Real MeasureTheory Filter

open Finset
open scoped ComplexConjugate

variable {c:ℕ → ℂ} {X a b C:ℝ}
  {ψ:ℝ → ℂ} {K:Set ℝ}

lemma supp_D (hK:IsCompact K) (h:Function.support ψ ⊆ K) (j:ℕ):
    Function.support (iteratedDeriv j ψ) ⊆ K:=by
  refine (subset_tsupport _).trans ?_
  induction j with
  | zero =>
    rw [iteratedDeriv_zero]
    exact hK.isClosed.closure_subset_iff.mpr h
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

section
variable (L:ℂ →L[ℝ] ℂ)

lemma D_map (h:ContDiff ℝ ∞ ψ) (j:ℕ):
    iteratedDeriv j (L ∘ ψ) = L ∘ iteratedDeriv j ψ:=by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih,iteratedDeriv_succ]
    ext1 y
    exact (L.hasFDerivAt.comp_hasDerivAt y (h.differentiable_iteratedDeriv _
      (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top _)) y).hasDerivAt).deriv

lemma supp_map (h:Function.support ψ ⊆ K):Function.support (L ∘ ψ) ⊆ K:=
  (Function.support_comp_subset (map_zero _) _).trans h

lemma test_map (hc : ∀ n,(c n).im = 0) (hX:0 < X) (hK:IsCompact K)
    (hs:Function.support ψ ⊆ K):
    test c X (L ∘ ψ) = L (test c X ψ):=by
  rw [test_sum _ hX hK (supp_map L hs),test_sum _ hX hK hs,map_sum]
  refine sum_congr rfl fun n _ => ?_
  have:c n = ↑(c n).re:=Complex.ext rfl (hc n)
  rw [this, ← Complex.ofReal_mul, ← Complex.real_smul, ← Complex.real_smul,map_smul]
  rfl

lemma tilt_map (hc : ∀ n,(c n).im = 0) (hX:0 < X) (hK:IsCompact K)
    (hs:Function.support ψ ⊆ K) (hψ:ContDiff ℝ ∞ ψ) (j:ℕ):
    tilt c X (L ∘ ψ) j = L (tilt c X ψ j):=by
  rw [tilt,D_map L hψ,test_map L hc hX hK (supp_D hK hs j)]
  rfl

end

lemma jet_real (hc : ∀ n,(c n).im = 0) (hX:0 < X) (hK:IsCompact K)
    (hs:Function.support ψ ⊆ K) (hψ:ContDiff ℝ ∞ ψ) (hr : ∀ t,(ψ t).im = 0)
    (j:ℕ):
    (jet c X a ψ j).im = 0:=by
  have ht (i:ℕ):conj (tilt c X ψ i) = tilt c X ψ i:=by
    let L:=Complex.conjCLE.toContinuousLinearMap
    have:L ∘ ψ = ψ:=funext fun t => Complex.conj_eq_iff_im.mpr (hr t)
    change L _ = _
    rw [← tilt_map L hc hX hK hs hψ,this]
  rw [← Complex.conj_eq_iff_im]
  simp [jet,ht]

private def outer (C:ℝ):=Set.Icc (-C-1) (C+1)

private lemma supp_shift {x:ℝ} (hs:Function.support ψ ⊆ Set.Icc (-C) C) (hx : |x| ≤ 1/2):
    Function.support (fun r => ψ (r - log (1+x))) ⊆ outer C:=by
  intro y hy
  obtain ⟨lo,hi⟩:=hs (a:=y - log (1+x)) hy
  obtain ⟨h1,h2⟩:=abs_le.mp hx
  have hp:0 < 1+x:=by linarith
  have:(1+x)⁻¹ ≤ 2:=by rw [← one_div,div_le_iff₀ hp]; linarith
  constructor
  · linarith [one_sub_inv_le_log_of_pos hp]
  · linarith [log_le_sub_one_of_pos hp]

private lemma poly_sum (hX:0 < X) (hK:IsCompact K) (hs:Function.support ψ ⊆ K)
    (u:ℕ) (a t:ℝ):
    ∑ j:Fin u,jet c X a ψ j.val * (t:ℂ) ^ j.val =
      ∑ n ∈ (finite_points hX hK).toFinset,(weight n:ℂ) * c n *
        logPoly u ψ (logAt X n) (t / X^a):=by
  rw [Fin.sum_univ_eq_sum_range (fun j => jet c X a ψ j * (t:ℂ)^j)]
  unfold logPoly
  simp_rw [mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [jet,tilt,test_sum _ hX hK (supp_D hK hs _),mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  simp_rw [logCoeff,sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [div_eq_mul_inv, ← rpow_neg hX.le,Complex.ofReal_mul,mul_pow]
  ring

variable {u:ℕ}

private lemma err_sum (hX:0 < X) (hs:Function.support ψ ⊆ Set.Icc (-C) C)
    {t R:ℝ} (hx : |t / X^a| ≤ 1/2)
    (err : ∀ y, ‖ψ (y - log (1+t/X^a)) - logPoly u ψ y (t/X^a)‖ ≤ R):
    ‖test c X (fun y => ψ (y - log (1+t/X^a))) -
      ∑ j:Fin u,jet c X a ψ j.val * (t:ℂ) ^ j.val‖ ≤ mass c X (outer C) * R:=by
  have hk:IsCompact (outer C):=isCompact_Icc
  have hs':Function.support ψ ⊆ outer C:=
    hs.trans (Set.Icc_subset_Icc (by linarith) (by linarith))
  rw [test_sum _ hX hk (supp_shift hs hx),poly_sum hX hk hs',mass_eq _ hX hk,
    sum_mul, ← sum_sub_distrib]
  refine norm_sum_le_of_le _ fun n hn => ?_
  have hw:=weight_nonneg ((finite_points hX hk).mem_toFinset.mp hn).1
  rw [← mul_sub,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (err _) (by positivity)

lemma accurate {α d Z:ℝ} {w s:Fin u → ℝ} (h:Budget α Z d a b w s)
    (hC:0 < C) (D:ℝ) (real:Prop):
    ∀ᶠ X:ℝ in atTop, ∀ c,GrowthAt c α D → (real → ∀ n,(c n).im = 0) →
      Accurate c real X a b w s C:=by
  obtain ⟨B,hB,hrem⟩:=logRemainder h.many
  obtain ⟨A,hA,hmass⟩:=mass_local α D
    (show IsCompact (outer C) from isCompact_Icc) (by norm_num:(0:ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop h.apos).eventually (eventually_ge_atTop 2),
    eventually_ge_atTop (A*B*C)] with X hX hXa hbig
  have h1:1 ≤ X:=by linarith
  have h0:0 < X:=by positivity
  intro c hg hr ψ hp
  refine ⟨fun r => jet_real (hr r) h0 isCompact_Icc hp.supp hp.smooth (hp.im r), ?_⟩
  intro i hi t ht
  have sup (j:ℕ) (hj:j ≤ u) (y):
      ‖iteratedDeriv j ψ y‖ ≤ C * (X ^ b) ^ ((u:ℝ)+1/2):=by
    refine (hp.sup j hj y).trans ?_
    have:1 ≤ X ^ b:=one_le_rpow h1 h.bpos.le
    gcongr
  have hxe : |t / X^a| ≤ X ^ (-a):=by
    rw [rpow_neg h0.le,abs_div,abs_of_pos (rpow_pos_of_pos h0 a), ← one_div]
    gcongr
  have hx : |t / X^a| ≤ 1/2:=hxe.trans (by rw [rpow_neg h0.le, ← one_div]; gcongr)
  refine (err_sum h0 hp.supp hx (hrem hp.smooth sup hx)).trans ?_
  calc
    _ ≤ (A * X ^ (α+1/2)) * (B * (C * (X ^ b) ^ ((u:ℝ)+1/2)) * (X ^ (-a)) ^ u):=by
      apply mul_le_mul (hmass X hX c hg) _ (by positivity) (by positivity)
      gcongr
    _ = A*B*C * X ^ (α+1/2 + b*(u+1/2) + -a*u):=by
      rw [rpow_add h0 (_ + _) _,rpow_add h0 (α+1/2) (b*_),
        rpow_mul h0.le,rpow_mul_natCast h0.le]
      ring
    _ ≤ _:=by
      refine (mul_le_mul_of_nonneg_right hbig (by positivity)).trans ?_
      nth_rw 1 [← rpow_one X]
      rw [← rpow_add h0]
      exact rpow_le_rpow_of_exponent_le h1 (by linarith [h.target i hi,h.depth,h.gap])

end BSDSpec.Trace.Est

end CurveBSD
end

noncomputable section
/- Adapted from BSD.P7.Graph.Comb with the changes described above. -/
namespace CurveBSD.BSD.P7.Graph

open P2 Real

open Set

lemma Slot.dur_pos (z:Slot):0 < z.dur:=sub_pos.mpr z.lt

/-- To cut a slot of width w to mesh comparable to 1/F. -/
structure Grid where
  w:ℝ
  F:ℝ
  wpos:0 < w
  fpos:0 < F
  wide:1 ≤ w * F

namespace Grid

variable (g:Grid)

/-- Number of cells and cell width. -/
def n := ⌈g.w * g.F⌉₊

def d:=g.w / g.n

lemma n_lower:g.w * g.F ≤ g.n:=Nat.le_ceil _

lemma n_upper:g.n ≤ 2 * g.w * g.F:=by
  unfold n
  linarith only [g.wide,Nat.ceil_lt_add_one (mul_pos g.wpos g.fpos).le]

lemma npos:(0:ℝ) < g.n:=(mul_pos g.wpos g.fpos).trans_le g.n_lower

lemma dpos:0 < g.d:=div_pos g.wpos g.npos

lemma n_mul:(g.n:ℝ) * g.d = g.w:=mul_div_cancel₀ _ g.npos.ne'

lemma d_upper:g.d ≤ 1/g.F:=
  (div_le_div_iff₀ g.npos g.fpos).mpr (by rw [one_mul]; exact g.n_lower)

lemma d_lower:1/(2*g.F) ≤ g.d:=by
  rw [d,div_le_div_iff₀ (mul_pos (by norm_num) g.fpos) g.npos]
  linarith only [g.n_upper]

variable (a:ℝ)

/-- Time cell in a slot beginning at a. -/
def slot (i:Fin g.n):Slot where
  a:=a + i.val * g.d
  b:=a + (i.val + 1:ℝ) * g.d
  lt:=by gcongr; exact g.dpos; exact lt_add_one _

lemma dur (i):(g.slot a i).dur = g.d:=by simp [slot,Slot.dur,add_mul]

lemma box (i):(g.slot a i).box ⊆ Icc a (a + g.w):=by
  apply Icc_subset_Icc
  · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) g.dpos.le)
  · rw [← g.n_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt) g.dpos.le)

lemma edge {i j} (h:i < j):(g.slot a i).b ≤ (g.slot a j).a:= add_le_add le_rfl (mul_le_mul_of_nonneg_right

    (by exact_mod_cast (show i.val+1 ≤ j.val from h)) g.dpos.le)

lemma apart {i j} (h:i ≠ j):Disjoint (g.slot a i).core (g.slot a j).core:=by
  refine Set.disjoint_left.mpr fun t hi hj => ?_
  rcases lt_or_gt_of_ne h with h|h
  · exact (g.edge a h).not_gt (hj.1.trans hi.2)
  · exact (g.edge a h).not_gt (hi.1.trans hj.2)

lemma cover {t} (ht:t ∈ Ico a (a + g.w)) : ∃ i,t ∈ (g.slot a i).box:=by
  let x:=(t-a)/g.d
  have hx:0 ≤ x:=div_nonneg (sub_nonneg.mpr ht.1) g.dpos.le
  have hx':x < g.n:=by
    rw [show x = (t-a)/g.d from rfl,div_lt_iff₀ g.dpos,g.n_mul]
    linarith only [ht.2]
  refine ⟨⟨⌊x⌋₊, (Nat.floor_lt hx).mpr hx'⟩, ?_, ?_⟩
  · change a + _ ≤ t
    rw [← le_sub_iff_add_le', ← le_div_iff₀ g.dpos]
    exact Nat.floor_le hx
  · change t ≤ a + _
    rw [← sub_le_iff_le_add', ← div_le_iff₀ g.dpos]
    exact (Nat.lt_floor_add_one x).le

open scoped Classical

/-- Cells lost for a given cutpoint. -/
def lost (t:ℝ):=Finset.univ.filter fun i => t ∈ (g.slot a i).box

lemma lost_card (t):(g.lost a t).card ≤ 2:=by
  let f (i):=decide ((g.slot a i).a = t)
  have sep {i j} (hi:i ∈ g.lost a t) (hj:j ∈ g.lost a t) (h:i < j):f i ≠ f j:=by
    have hi':=(Finset.mem_filter.mp hi).2.2
    have hj':=(Finset.mem_filter.mp hj).2.1
    have h1:(g.slot a j).a = t:=hj'.antisymm (hi'.trans (g.edge a h))
    have h2:(g.slot a i).a < t:=(g.slot a i).lt.trans_le ((g.edge a h).trans hj')
    simp [f,h1,h2.ne]
  change _ ≤ (Finset.univ (α:=Bool)).card
  refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
  intro i hi j hj he
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · exact sep hi hj h he
  · exact sep hj hi h he.symm

variable (B:Finset ℝ)

def keep:=(B.biUnion (g.lost a))ᶜ

lemma keeps (i:g.keep a B) {t} (ht:t ∈ B):t ∉ (g.slot a i).box:=
  fun h => Finset.mem_compl.mp i.prop (Finset.mem_biUnion.mpr
    ⟨_,ht,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)

lemma loss:g.w - (g.keep a B).card * g.d ≤ B.card * 2 * (1/g.F):=by
  have h:g.n ≤ B.card * 2 + (g.keep a B).card:=by
    have he:=(B.biUnion (g.lost a)).card_add_card_compl
    rw [Fintype.card_fin] at he
    exact he.ge.trans (Nat.add_le_add_right
      (Finset.card_biUnion_le_card_mul _ _ 2 (fun t _ => g.lost_card a t)) _)
  rw [← g.n_mul, ← sub_mul]
  exact mul_le_mul (sub_le_iff_le_add.mpr (by exact_mod_cast h)) g.d_upper g.dpos.le
    (by positivity)

end Grid

variable {Z:Type} [Fintype Z]

def cuts (s:Z → Slot) (U:ℝ):Finset ℝ:=
  (Finset.univ ×ˢ primes U).biUnion fun x =>
    {(s x.1).a - log (size x.2),(s x.1).b - log (size x.2)}

lemma cuts_card (s:Z → Slot) {U} (hu:0 ≤ U):
    (cuts s U).card ≤ (Fintype.card Z:ℝ) * U * 2:=by
  have h:(cuts s U).card ≤ (Finset.univ (α:=Z) ×ˢ primes U).card * 2:=
    Finset.card_biUnion_le_card_mul _ _ _ (fun x _ =>
      (Finset.card_insert_le ..).trans (by simp))
  rw [Finset.card_product,Finset.card_univ] at h
  exact le_trans (by exact_mod_cast h) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (card_primes hu) (by positivity)) (by positivity))

lemma avoids_cuts {s:Z → Slot} {y:Slot} {z U q}
    (h : ∀ t ∈ cuts s U,t ∉ y.box)
    (hq:size q ≤ U)
    (ht:y.Touch (s z) (log (size q))):
    y.Hit (s z) (log (size q)):=by
  have hz:(z,q) ∈ Finset.univ ×ˢ primes U:=
    Finset.mem_product.mpr ⟨Finset.mem_univ z,mem_primes.mpr hq⟩
  have ha:(s z).a - log (size q) ∉ y.box:=
    h _ (Finset.mem_biUnion.mpr ⟨(z,q),hz,Finset.mem_insert_self ..⟩)
  have hb:(s z).b - log (size q) ∉ y.box:=
    h _ (Finset.mem_biUnion.mpr ⟨(z,q),hz,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  obtain ⟨u,hu,hz⟩:=ht
  intro t ht
  constructor
  · by_contra! hn
    exact ha ⟨ht.1.trans (le_sub_iff_add_le.mpr hn),
      (sub_le_iff_le_add.mpr hz.1).trans hu.2⟩
  · by_contra! hn
    exact hb ⟨hu.1.trans (le_sub_iff_add_le.mpr hz.2),
      (sub_le_iff_le_add.mpr hn).trans ht.2⟩

/-- Time data for a family of sides. -/
structure Comb (I:Type) where
  T:Type
  [fin:Fintype T]
  slot:I × T → Slot
  wide : ∀ i,0 < ∑ t,(slot (i,t)).dur
  apart : ∀ i t t',t ≠ t' → Disjoint (slot (i,t)).core (slot (i,t')).core
  d:I × T → ℝ
  lower : ∀ x,1 ≤ d x

instance combIndex {I:Type} (c:Comb I):Fintype c.T:=c.fin

namespace Comb

variable {I J:Type} {F:Level} {c C:ℝ}
variable (P:Comb I) (col:Colors F I c)

def share:=(Nat.card col.idx:ℝ) / F.degree

lemma enough:1 ≤ c * share col:=by
  rw [share, ← mul_div_assoc,one_le_div (by exact_mod_cast F.degree_pos), ← F.card_G]
  exact col.dense

lemma share_pos:0 < share col:=
  lt_of_le_of_ne (by unfold share; positivity)
    (Ne.symm (right_ne_zero_of_mul (zero_lt_one.trans_le (enough col)).ne'))

lemma share_le [Nonempty I]:share col ≤ 1:=by
  rw [share,div_le_one (by exact_mod_cast F.degree_pos), ← F.card_G]
  exact_mod_cast Nat.card_le_card_of_injective _ (col.inj (Classical.ofNonempty:I))

def width (i) := ∑ t,(P.slot (i,t)).dur

def norming (i):=share col * ∑ t,P.d (i,t) * (P.slot (i,t)).dur

def moment (i) := ∑ t,P.d (i,t)^2 * (P.slot (i,t)).dur

lemma dpos (x):0 < P.d x:=zero_lt_one.trans_le (P.lower x)

lemma norming_ge (i):share col * P.width i ≤ P.norming col i:=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun _ _ =>
    le_mul_of_one_le_left (Slot.dur_pos _).le (P.lower _))) (share_pos col).le

lemma norming_pos (i):0 < P.norming col i:=
  (mul_pos (share_pos col) (P.wide i)).trans_le (P.norming_ge col i)

lemma norming_one {i} (h:c ≤ P.width i):1 ≤ P.norming col i:=by
  refine (enough col).trans (le_trans ?_ (P.norming_ge col i))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left h (share_pos col).le

lemma moment_pos (i):0 ≤ P.moment i:=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) (Slot.dur_pos _).le)

lemma norming_le (i):P.norming col i ≤ P.moment i:=by
  have:Nonempty I:=⟨i⟩
  refine le_trans ?_ (mul_le_of_le_one_left (P.moment_pos i) (share_le col))
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun t _ =>
    mul_le_mul_of_nonneg_right (le_self_pow₀ (P.lower _) (by decide)) (Slot.dur_pos _).le))
    (share_pos col).le

abbrev Index:=I × P.T
abbrev Vert:=P.T × col.idx

def strip (y:I × P.Vert col):P.Index:=(y.1,y.2.1)

def vertex (y:I × P.Vert col):Cell F:=
  ⟨P.slot (P.strip col y),col.color y.1 y.2.2⟩

lemma sum_weight (i) (d:P.Index → ℝ):
    (∑ y,d (P.strip col (i,y)) * (P.vertex col (i,y)).vol) =
      share col * ∑ t,d (i,t) * (P.slot (i,t)).dur:=by
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  change (∑ _:col.idx,d (i,t) * ((P.slot (i,t)).dur / F.degree)) = _
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,share,Nat.card_eq_fintype_card]
  ring

def sides:Sides F I (P.Vert col) where
  cell:=P.vertex col
  apart i y y' hn he:=P.apart _ _ _ (fun h => hn (Prod.ext h (col.inj i he)))
  ρ y:=P.d (P.strip col y) / P.norming col y.1
  pos _:=div_pos (P.dpos _) (P.norming_pos _ _)
  total i:=by
    simp only [div_mul_eq_mul_div, ← Finset.sum_div,sum_weight]
    exact div_self (P.norming_pos _ _).ne'

lemma tiled (i):(P.sides col).Tiled i:=by
  intro y y'
  by_cases h:y.1 = y'.1
  · left
    exact congrArg (fun t => P.slot (i,t)) h
  exact .inr (P.apart _ _ _ h)

lemma colored:(P.sides col).Colored col:=fun y => ⟨y.2.2,rfl⟩

lemma vol (i) : ∑ y,((P.sides col).cell (i,y)).vol ≤ P.width i:=by
  have:Nonempty I:=⟨i⟩
  refine le_trans ?_ (mul_le_of_le_one_left (P.wide i).le (share_le col))
  simpa only [one_mul] using! (P.sum_weight col i (fun _ => 1)).le

lemma rho (y) (h:c ≤ P.width y.1):
    (P.sides col).ρ y ≤ P.d (P.strip col y):=
  div_le_self (P.dpos _).le (P.norming_one _ h)

lemma rho_sq {i} (h:c ≤ P.width i):
    ∑ y,(P.sides col).ρ (i,y)^2 * ((P.sides col).cell (i,y)).vol ≤ P.moment i:=by
  have:Nonempty I:=⟨i⟩
  refine le_trans ?_ (mul_le_of_le_one_left (P.moment_pos i) (share_le col))
  exact le_trans (Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ((P.sides col).pos _).le (P.rho col (i,y) h) _)
    (Cell.vol_pos _).le)) (P.sum_weight col i (fun x => P.d x ^ 2)).le

lemma recover (y) (h:P.moment y.1 ≤ C):
    P.d (P.strip col y) ≤ (P.sides col).ρ y * C:=by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((P.norming_le col _).trans h)
    ((P.sides col).pos y).le)
  exact (div_mul_cancel₀ _ (P.norming_pos _ _).ne').ge

structure SourceOk (P:Comb I) (R X C:ℝ):Prop where
  range : ∀ x, ∀ t ∈ (P.slot x).box,exp (-t) ∈ Icc (1-1/R) (1+1/R)
  fine : ∀ x,(P.slot x).dur ∈ Icc (1/X^C) (1/X^6)
  wide : ∀ i,1/R ≤ P.width i
  trivial : ∀ x,P.d x = 1

structure SinkOk (P:Comb I) (c R L X C:ℝ):Prop where
  range : ∀ x, ∀ t ∈ (P.slot x).box,exp t ∈ Icc (2*(L/C)) (C*L/2)
  fine : ∀ x,(P.slot x).dur ∈ Icc (1/X^C) (1/X^6)
  wide : ∀ i,c ≤ P.width i
  width : ∀ i,P.width i ≤ C
  sep : ∀ x y:P.Index,x.1 ≠ y.1 → Disjoint (P.slot x).core (P.slot y).core
  sup : ∀ x,P.d x ≤ C * √R
  moment : ∀ i,P.moment i ≤ C

lemma geom [Fintype J] {R L X:ℝ} {P:Comb I} {Q:Comb J}
    (s:Colors F I c) (t:Colors F J c)
    (b:Band R L X C) (hc:c ≤ C)
    (hp:P.SourceOk R X C) (hq:Q.SinkOk c R L X C)
    (avoid : ∀ x, ∀ a ∈ cuts Q.slot (C*X),a ∉ (P.slot x).box):
    Geom (P.sides s) (Q.sides t) R L X C where
  band:=b
  src _:=hp.range _
  snk _:=hq.range _
  fine_src _:=hp.fine _
  fine_snk _:=hq.fine _
  sep:=by
    rintro ⟨j,y⟩ ⟨j',y'⟩ hn
    by_cases h:j = j'
    · subst j'
      exact (Q.sides t).apart _ _ _ (fun he => hn (by rw [he]))
    · exact fun _ => hq.sep _ _ h
  rho_src y:=by
    change P.d _ / P.norming s y.1 ≤ _
    rw [hp.trivial,div_le_iff₀ (P.norming_pos _ _)]
    have he:=(mul_le_mul_of_nonneg_left (hp.wide y.1)
      (share_pos s).le).trans (P.norming_ge s _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (mul_nonneg b.c0.le b.r0.le))
    rw [mul_comm (share s), ← mul_assoc,mul_assoc C,mul_one_div_cancel b.r0.ne',mul_one]
    exact (enough s).trans (mul_le_mul_of_nonneg_right hc (share_pos s).le)
  rho_snk z:=(Q.rho t z (hq.wide _)).trans (hq.sup _)
  rho_sq j:=(Q.rho_sq t (hq.wide j)).trans (hq.moment j)
  vol j:=(Q.vol t j).trans (hq.width j)
  align y z q ht:=by
    refine avoids_cuts (s:=Q.slot) (z:=Q.strip t z) (avoid (P.strip s y)) ?_ ht
    obtain ⟨_,ht,hz⟩:=ht
    have hi:=(b.radius (hp.range _ _ ht) (hq.range _ _ hz)).2
    rw [exp_log (size_pos q)] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left b.upper b.c0.le)

end Comb
end CurveBSD.BSD.P7.Graph
end

noncomputable section
/- Adapted from BSD.P7.Graph.Density with the changes described above. -/
namespace CurveBSD.BSD.P7.Graph

open P2 Real

open Set MeasureTheory

variable {u:ℕ} {ψ:Fin u → ℝ → ℂ} {c C R:ℝ}

structure TestBounds (c R:ℝ) (ψ:Fin u → ℝ → ℂ):Prop where
  support (i):Function.support (ψ i) ⊆ Icc (-c) c
  sup (i t) : ‖ψ i t‖ ≤ c * √R
  integral (i) : ∫ t, ‖ψ i t‖ ^ 2 ≤ c
  lip (i x y):dist (ψ i x) (ψ i y) ≤ c * (√R * R) * dist x y

/-- Unnormalized density at translated argument t. -/
def thickness (ψ:Fin u → ℝ → ℂ) (t:ℝ) := √(1 + ∑ i, ‖ψ i t‖^2)

lemma thick_lower (ψ:Fin u → ℝ → ℂ) (t):1 ≤ thickness ψ t:=
  one_le_sqrt.mpr (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))

lemma le_thick (ψ:Fin u → ℝ → ℂ) (i t) : ‖ψ i t‖ ≤ thickness ψ t:=
  le_sqrt_of_sq_le ((Finset.single_le_sum (f:=fun j => ‖ψ j t‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

namespace TestBounds

variable (h:TestBounds c R ψ)
include h

lemma high (hr:1 ≤ R) (t):
    thickness ψ t ≤ √(1+u*c^2) * √R:=by
  have hr':=zero_le_one.trans hr
  rw [← sqrt_mul (by positivity)]
  refine sqrt_le_sqrt ?_
  rw [add_mul,one_mul]
  refine add_le_add hr ?_
  calc
    _ ≤ ∑ _:Fin u,(c * √R)^2:=Finset.sum_le_sum (fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h.sup i t) _)
    _ = _:=by simp [mul_pow,sq_sqrt hr',mul_assoc]

variable (hc:0 ≤ c) (hr:0 ≤ R)
include hc hr

lemma integrable (i):Integrable (fun t => ‖ψ i t‖^2):=by
  have hl:LipschitzWith ⟨c*(√R * R),by positivity⟩ (ψ i):=
    LipschitzWith.of_dist_le_mul (h.lip i)
  apply (hl.continuous.norm.pow 2).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (Subset.trans ?_ (h.support i))
  intro t ht hzero
  exact ht (by simp [hzero])

lemma sample_slot (z:Slot) (hz:c*(√R * R) * z.dur ≤ 1) (i):
    ‖ψ i z.mid‖^2 * z.dur ≤ 2 * (∫ t in z.core, ‖ψ i t‖^2) + 2*z.dur:=by
  let v := ‖ψ i z.mid‖
  have hs:(∫ _ in z.core,(v^2/2 - 1)) ≤ ∫ t in z.core, ‖ψ i t‖^2:=by
    refine setIntegral_mono_on (integrableOn_const (by simp [Slot.core]))
      ((h.integrable hc hr i).integrableOn) measurableSet_Ioo (fun t ht => ?_)
    have hd:=(h.lip i z.mid t).trans ((mul_le_mul_of_nonneg_left
      (z.abs_sub_le z.mid_box (z.sub ht)) (by positivity)).trans hz)
    rw [dist_eq_norm] at hd
    have he:v ≤ ‖ψ i t‖ + 1:=by
      linarith only [show v - ‖ψ i t‖ ≤ 1 from (norm_sub_norm_le _ _).trans hd]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) he 2,sq_nonneg (‖ψ i t‖ - 1)]
  have:volume.real z.core = z.dur:=by
    simp [Slot.core,Slot.dur,Measure.real,z.lt.le]
  rw [setIntegral_const,this,smul_eq_mul] at hs
  change v^2 * _ ≤ _
  linarith only [hs]

variable (g:Grid) (hg:c*(√R * R) ≤ g.F)
include hg

lemma sample (a:ℝ) (i):
    ∑ t, ‖ψ i (g.slot a t).mid‖^2 * g.d ≤ 2*c + 2*g.w:=by
  have smp (t:Fin g.n):=h.sample_slot hc hr (g.slot a t) (by
    rw [g.dur]
    exact (mul_le_mul hg g.d_upper g.dpos.le g.fpos.le).trans
      (mul_one_div_cancel g.fpos.ne').le) i
  simp_rw [g.dur] at smp
  refine (Finset.sum_le_sum (fun t _ => smp t)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,g.n_mul]
  have hi:=h.integrable hc hr i
  gcongr
  rw [← integral_iUnion_fintype]
  · exact (setIntegral_le_integral hi (Filter.Eventually.of_forall (fun _ => sq_nonneg _))).trans
      (h.integral i)
  · exact fun _ => measurableSet_Ioo
  · exact fun _ _ => g.apart a
  · exact fun _ => hi.integrableOn

lemma moment (a b:ℝ):
    ∑ t,thickness ψ ((g.slot a t).mid - b)^2 * g.d ≤ g.w + u*(2*c+2*g.w):=by
  have he (t):(g.slot a t).mid - b = (g.slot (a-b) t).mid:=by
    simp only [Slot.mid,Grid.slot]
    ring
  have ht (t):thickness ψ t ^ 2 = 1 + ∑ i, ‖ψ i t‖^2:=sq_sqrt (by positivity)
  simp only [he,ht,add_mul,one_mul,Finset.sum_mul,Finset.sum_add_distrib]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,g.n_mul,
    Finset.sum_comm]
  refine add_le_add le_rfl ((Finset.sum_le_sum
    (fun i _ => h.sample hc hr g hg (a-b) i)).trans ?_)
  simp [mul_add]

end TestBounds

namespace Grid

variable (g:Grid) (L:ℝ) {m:ℕ}

def base (j:Fin m):=log L - g.w/2 + 2*g.w*j.val

def stop (x:Fin m × Fin g.n):=g.slot (g.base L x.1) x.2

lemma disjointStop (x y:Fin m × Fin g.n) (h:x.1 ≠ y.1):
    Disjoint (g.stop L x).box (g.stop L y).box:=by
  have sep {i j:Fin m} (h:i < j):g.base L i + g.w < g.base L j:=by
    have he:(i.val:ℝ)+1 ≤ j.val:=by exact_mod_cast (show i.val+1 ≤ j.val from h)
    unfold base
    linarith only [mul_le_mul_of_nonneg_left he g.wpos.le,g.wpos]
  refine Set.disjoint_left.mpr fun t hx hy => ?_
  have hx':=g.box (g.base L x.1) x.2 hx
  have hy':=g.box (g.base L y.1) y.2 hy
  rcases lt_or_gt_of_ne h with h|h
  · exact (sep h).not_ge (hy'.1.trans hx'.2)
  · exact (sep h).not_ge (hx'.1.trans hy'.2)

lemma stop_cover [NeZero m] {t} (hc:c < g.w/2) (ht : |t-log L| ≤ c):
    ∃ i,t ∈ (g.stop L ((0:Fin m),i)).box:=by
  refine g.cover (g.base L (0:Fin m)) ?_
  rw [base,Fin.val_zero,Nat.cast_zero,mul_zero,add_zero]
  rw [abs_le] at ht
  constructor <;> linarith only [hc,ht.1,ht.2]

lemma stop_range (hL:0 < L) {M} (hm:(m:ℝ) ≤ M)
    (hc:2 * exp (g.w + 2*g.w*M) ≤ C)
    {x:Fin m × Fin g.n} {t} (ht:t ∈ (g.stop L x).box):
    exp t ∈ Icc (2*(L/C)) (C*L/2):=by
  have hc':0 < C:=lt_of_lt_of_le (by positivity) hc
  obtain ⟨ha,hb⟩:=g.box (g.base L x.1) x.2 ht
  have hi:=mul_nonneg (mul_nonneg (by norm_num:(0:ℝ) ≤ 2) g.wpos.le)
    (Nat.cast_nonneg (α:=ℝ) x.1.val)
  have hj:=mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr x.1.isLt.le).trans hm)
    (mul_nonneg (by norm_num:(0:ℝ) ≤ 2) g.wpos.le)
  have bnd {s} (h:s ≤ g.w + 2*g.w*M):exp s ≤ C/2:=
    (exp_le_exp.mpr h).trans (by linarith only [hc])
  unfold base at ha hb
  constructor
  · have h:=bnd (s:=log L - t) (by linarith only [ha,g.wpos,hi,hj])
    rw [exp_sub,exp_log hL,div_le_div_iff₀ (exp_pos _) (by norm_num)] at h
    rw [← mul_div_assoc,div_le_iff₀ hc']
    linarith only [h]
  · have h:=bnd (s:=t - log L) (by linarith only [hb,g.wpos,hj])
    rw [exp_sub,exp_log hL,div_le_iff₀ hL] at h
    linarith only [h]

lemma stop_width (j:Fin m):
    ∑ t,(g.stop L (j,t)).dur = g.w:=by
  simp [stop,g.dur,g.n_mul]

variable (light:Fin m → Bool)

/-- Density chosen by the tests on the selected sides; 1 elsewhere.
Actual vertex densities will include normalization per side. -/
def weightOf (ψ:Fin u → ℝ → ℂ) (x:Fin m × Fin g.n):=
  if light x.1 then thickness ψ ((g.stop L x).mid - log L) else 1

def sink (ψ:Fin u → ℝ → ℂ):Comb (Fin m) where
  T:=Fin g.n
  slot:=g.stop L
  wide j:=(g.stop_width L j).symm ▸ g.wpos
  apart _ _ _:=g.apart _
  d:=g.weightOf L light ψ
  lower _:=by unfold weightOf; split; exact thick_lower ..; exact le_rfl

structure Space (u:ℕ) (M c w C:ℝ):Prop where
  width:w ≤ C
  range:2 * exp (w + 2*w*M) ≤ C
  height : √(1+u*c^2) ≤ C
  moment:w + u*(2*c+2*w) ≤ C

lemma exists_space (u:ℕ) (M c w D:ℝ) : ∃ C,D ≤ C ∧ Space u M c w C:=by
  have hs (R:ℝ):Space u M c w R ↔
      w ≤ R ∧ 2 * exp (w + 2*w*M) ≤ R ∧ √(1+u*c^2) ≤ R ∧ w + u*(2*c+2*w) ≤ R:=by
    constructor
    · exact fun v => ⟨v.width,v.range,v.height,v.moment⟩
    · exact fun v => ⟨v.1,v.2.1,v.2.2.1,v.2.2.2⟩
  simp only [hs, ← max_le_iff]
  exact ⟨_,le_rfl⟩

lemma sink_ok {X M} (b:Band R L X C) (hc:0 ≤ c) (hw:c ≤ g.w)
    (hs:Space u M c g.w C) (hm:(m:ℝ) ≤ M)
    (hd:g.d ∈ Icc (1/X^C) (1/X^6)) (hg:c * (√R * R) ≤ g.F)
    (h:TestBounds c R ψ):
    (g.sink L light ψ).SinkOk c R L X C where
  range _ _:=g.stop_range L b.l0 hm hs.range
  fine x:=by
    change (g.slot (g.base L x.1) x.2).dur ∈ _
    erw [g.dur]
    exact hd
  wide j:=hw.trans (g.stop_width L j).ge
  width j:=(g.stop_width L j).le.trans hs.width
  sep x y hn:=(g.disjointStop L x y hn).mono (Slot.sub _) (Slot.sub _)
  sup x:=by
    change g.weightOf L light ψ x ≤ _
    unfold weightOf
    split
    · exact (h.high b.r1 _).trans (mul_le_mul_of_nonneg_right hs.height (sqrt_nonneg _))
    exact one_le_mul_of_one_le_of_one_le b.c1 (one_le_sqrt.mpr b.r1)
  moment j:=by
    change ∑ t,g.weightOf L light ψ (j,t)^2 * (g.stop L (j,t)).dur ≤ C
    by_cases hj:light j = true
    · simp only [weightOf,hj, ↓reduceIte,stop,g.dur]
      exact (h.moment hc b.r0.le g hg _ _).trans hs.moment
    · simpa [weightOf,hj,g.stop_width] using hs.width

end Grid
end CurveBSD.BSD.P7.Graph
end

noncomputable section
/- Adapted from BSD.P7.Graph.Build with the changes described above. -/
open Filter
namespace CurveBSD.BSD.P7.Graph

open P2 Real

open Set Filter

def left (R:ℝ) := -log (1+1/R)
def breadth (R:ℝ):=log (1+1/R) - log (1-1/R)

section

variable {R:ℝ} (hr:4 ≤ R)
include hr

private lemma plus_minus:
    0 < 1-1/R ∧ 0 < 1+1/R ∧ 1+1/R ≤ 5/4:=by
  have hp:0 < R:=by linarith only [hr]
  have h:1/R ≤ 1/4:=one_div_le_one_div_of_le (by norm_num) hr
  exact ⟨by linarith,by positivity,by linarith⟩

lemma in_span {t} (ht:t ∈ Icc (left R) (left R + breadth R)):
    exp (-t) ∈ Icc (1-1/R) (1+1/R):=by
  obtain ⟨ha,hb⟩:=plus_minus hr
  obtain ⟨hl,hu⟩:=ht
  unfold left breadth at *
  constructor
  · rw [← log_le_log_iff ha (exp_pos _),log_exp]
    linarith only [hu]
  · rw [← log_le_log_iff (exp_pos _) hb.1,log_exp]
    linarith only [hl]

lemma breadth_ge:1/R + (1/2)/R ≤ breadth R:=by
  obtain ⟨ha,hb,hc⟩:=plus_minus hr
  have hp:0 < R:=by linarith only [hr]
  have h:=log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at h
  calc
    _ = ((3:ℝ)/2 * (1+1/R) / R) / (1+1/R):=by field_simp; ring
    _ ≤ (2/R) / (1+1/R):=by
      gcongr
      linarith only [hc]
    _ = - ((1-1/R) / (1+1/R) - 1):=by field_simp; ring
    _ ≤ _:=by unfold breadth; linarith only [h]

end

variable {p:Plan} {c C:ℝ} {n:ℕ}
variable {w:ℝ}

/-- Numerical setup for cutting the grids. The `loss` bound is the required
smallness of the discarded time bound (constant times X^(1-2K)). -/
structure Recipe (p:Plan) (n:ℕ) (w c C:ℝ):Prop where
  hc:1 ≤ c
  half:c < w/2
  space:Grid.Space p.u (p.r + 2) c w C
  bn:Band (p.R n) (nearL p n) (p.X n) C
  bf:Band (p.R n) (p.X n) (p.X n) C
  lip:c * (√(p.R n) * p.R n) ≤ p.X n ^ p.K
  fine:2 * (p.X n ^ p.K)^3 ≤ p.X n ^ C
  loss:
    ((p.r + 2:ℝ) * (2*w*p.X n^p.K) * (C*p.X n) * 2) * 2 *
      (1/(p.X n ^ p.K)^3) ≤ (1/2) / p.R n

lemma r_le_x (b:Band (p.R n) (nearL p n) (p.X n) C):p.R n ≤ p.X n:=
  le_trans (le_mul_of_one_le_right (p.R_pos n).le (one_le_pow₀ (p.one_le_B n))) b.upper

namespace Recipe

lemma eventually (p:Plan) (hc:1 ≤ c) (D:ℝ):
    ∃ w C,D ≤ C ∧ ∀ᶠ n in atTop,Recipe p n w c C:=by
  let w:=2*c+2
  have hw:0 < w:=by unfold w; positivity
  obtain ⟨C,hC,h⟩:=Grid.exists_space p.u (p.r + 2) c w (max D (3*p.K+1))
  rw [max_le_iff] at hC
  refine ⟨w,C,hC.1,?_⟩
  have hC8:8 ≤ C:=by linarith only [hC.2,p.K_ge]
  have hC0:0 < C:=by linarith only [hC8]
  have h1 : ∀ᶠ n in atTop,c * (√(p.X n) * p.X n) ≤ p.X n ^ p.K:=by
    have x := Speed.Rate.fast p.scale
    have t := Speed.Rate.const p.scale (zero_lt_one.trans_le hc)
    refine Speed.Rate.le p.scale (t.mul (x.sqrt.mul x)) (x.rpow p.K) (Or.inl ?_)
    linarith only [p.K_ge]
  have h2 : ∀ᶠ n in atTop,2 * (p.X n ^ p.K)^3 ≤ p.X n ^ C:=by
    have x := Speed.Rate.fast p.scale
    have t := Speed.Rate.const p.scale (show (0 : ℝ) < 2 by norm_num)
    refine Speed.Rate.le p.scale (t.mul ((x.rpow p.K).pow 3)) (x.rpow C) (Or.inl ?_)
    push_cast
    linarith only [hC.2]
  have h3 : ∀ᶠ n in atTop,
      ((p.r + 2:ℝ) * (2*w*p.X n^p.K) * (C*p.X n) * 2) * 2 *
        (1/(p.X n ^ p.K)^3) ≤ (1/2) / p.X n:=by
    have x := Speed.Rate.fast p.scale
    have k := x.rpow p.K
    have r := Speed.Rate.const p.scale (show (0 : ℝ) < p.r + 2 by positivity)
    have w' := Speed.Rate.const p.scale (show 0 < 2*w by positivity)
    have t := Speed.Rate.const p.scale (show (0 : ℝ) < 2 by norm_num)
    have z := Speed.Rate.const p.scale (show (0 : ℝ) < 1/2 by norm_num)
    have u := (r.mul (w'.mul k)).mul ((Speed.Rate.const p.scale hC0).mul x)
    have v := (Speed.Rate.const p.scale zero_lt_one).div (k.pow 3)
    refine Speed.Rate.le p.scale (((u.mul t).mul t).mul v) (z.div x) (Or.inl ?_)
    push_cast
    linarith only [p.K_ge]
  filter_upwards [bands p hC8,h1,h2,h3] with n b h1 h2 h3
  have:=r_le_x b.1
  have:=p.R_pos n
  refine ⟨hc,by unfold w; linarith only,h,b.1,b.2,?_,h2,h3.trans ?_⟩
  · refine le_trans ?_ h1
    gcongr
  · gcongr

lemma pow_hi (p:Plan) (n):p.X n ^ 6 ≤ p.X n ^ p.K:=by
  rw [← rpow_natCast]
  exact rpow_le_rpow_of_exponent_le (p.one_le_X n) (by push_cast; linarith only [p.K_ge])

lemma pow_ge_one' (p:Plan) (n):1 ≤ p.X n ^ p.K:=
  le_trans (one_le_pow₀ (p.one_le_X n)) (pow_hi p n)

lemma pow_pos' (p:Plan) (n):0 < p.X n ^ p.K:=
  zero_lt_one.trans_le (pow_ge_one' p n)

variable (h:Recipe p n w c C)
include h

lemma c0:0 < c:=zero_lt_one.trans_le h.hc
lemma width:c ≤ w:=by linarith only [h.half,h.c0]
lemma allowed:c ≤ C:=h.width.trans h.space.width

def grid:Grid where
  w:=w
  F:=p.X n ^ p.K
  wpos:=h.c0.trans_le h.width
  fpos:=pow_pos' p n
  wide:=one_le_mul_of_one_le_of_one_le (h.hc.trans h.width) (pow_ge_one' p n)

omit h in
lemma pow_cubed (p:Plan) (n):p.X n ^ p.K ≤ (p.X n ^ p.K)^3:=
  le_self_pow₀ (pow_ge_one' p n) (by decide)

def thin:Grid where
  w:=breadth (p.R n)
  F:=(p.X n ^ p.K)^3
  wpos:=lt_of_lt_of_le (by have:=p.R_pos n; positivity) (breadth_ge h.bn.rr)
  fpos:=(pow_pos' p n).trans_le (pow_cubed p n)
  wide:=by
    have hr:=p.R_pos n
    rw [← div_le_iff₀ ((pow_pos' p n).trans_le (pow_cubed p n))]
    refine le_trans ?_ (breadth_ge h.bn.rr)
    exact le_trans (one_div_le_one_div_of_le hr
      ((r_le_x h.bn).trans ((le_self_pow₀ (p.one_le_X n) (by decide)).trans
        ((pow_hi p n).trans (pow_cubed p n))))) (le_add_of_nonneg_right (by positivity))

lemma mesh {g:Grid} (hl:p.X n ^ p.K ≤ g.F) (hu:g.F ≤ (p.X n ^ p.K)^3):
    g.d ∈ Icc (1/(p.X n)^C) (1/(p.X n)^6):=
  ⟨le_trans (one_div_le_one_div_of_le (mul_pos (by norm_num) g.fpos)
    ((mul_le_mul_of_nonneg_left hu (by norm_num)).trans h.fine)) g.d_lower,
   g.d_upper.trans (one_div_le_one_div_of_le (pow_pos (p.X_pos n) _) ((pow_hi p n).trans hl))⟩

def trash:=
  cuts (h.grid.stop (nearL p n) (m:=p.r)) (C * p.X n) ∪
  cuts (h.grid.stop (p.X n) (m:=2)) (C * p.X n)

lemma trash_card:h.trash.card ≤
    (p.r + 2:ℝ) * (2*w*p.X n^p.K) * (C*p.X n) * 2:=by
  have hc:=(mul_pos h.bn.c0 (p.X_pos n)).le
  rw [trash]
  refine le_trans (Nat.cast_le.mpr (Finset.card_union_le ..)) ?_
  rw [Nat.cast_add]
  refine (add_le_add (cuts_card _ hc) (cuts_card _ hc)).trans ?_
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat, ← add_mul]
  gcongr
  exact h.grid.n_upper

def keep:=h.thin.keep (left (p.R n)) h.trash

lemma retained:
    1/p.R n ≤ ∑ i:h.keep,(h.thin.slot (left (p.R n)) i).dur:=by
  have hl:breadth (p.R n) - h.keep.card * h.thin.d ≤ (1/2) / p.R n:=by
    refine (h.thin.loss (left (p.R n)) h.trash).trans (le_trans ?_ h.loss)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h.trash_card (by norm_num))
      (div_pos zero_lt_one h.thin.fpos).le
  simp only [Grid.dur,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  linarith only [hl,breadth_ge h.bn.rr]

def sourceRow:Comb (Fin p.N) where
  T:=h.keep
  slot x:=h.thin.slot (left (p.R n)) x.2
  wide _:=(div_pos zero_lt_one (p.R_pos n)).trans_le h.retained
  apart _ _ _ hn:=h.thin.apart _ (fun he => hn (Subtype.ext he))
  d _:=1
  lower _:=le_rfl

lemma source_ok:h.sourceRow.SourceOk (p.R n) (p.X n) C where
  range _ _ ht:=in_span h.bn.rr (h.thin.box _ _ ht)
  fine x:=by
    change (h.thin.slot (left (p.R n)) x.2.val).dur ∈ _
    rw [Grid.dur]
    exact h.mesh (pow_cubed p n) le_rfl
  wide _:=h.retained
  trivial _:=rfl

lemma avoid (x) (t) (ht:t ∈ h.trash):t ∉ (h.sourceRow.slot x).box:=
  h.thin.keeps _ _ x.2 ht

open scoped Classical in
def allColors (F:Level):Colors F (Fin 2) c where
  idx:=F.G
  color _:=id
  inj _:=Function.injective_id
  dense:=le_mul_of_one_le_left (by positivity) h.hc

variable (ψ:Fin p.u → ℝ → ℂ)

def nearRow:=h.grid.sink (nearL p n) (fun _:Fin p.r => false) ψ

def farRow:=h.grid.sink (p.X n) (fun j:Fin 2 => decide (j = 0)) ψ

variable {ψ} (test:TestBounds c (p.R n) ψ)
include test

lemma near_ok:(h.nearRow ψ).SinkOk c (p.R n) (nearL p n) (p.X n) C:=
  h.grid.sink_ok _ _ h.bn h.c0.le h.width h.space (le_add_of_nonneg_right (by norm_num))
    (h.mesh le_rfl (pow_cubed p n)) h.lip test

lemma far_ok:(h.farRow ψ).SinkOk c (p.R n) (p.X n) (p.X n) C:=
  h.grid.sink_ok _ _ h.bf h.c0.le h.width h.space (by norm_num)
    (h.mesh le_rfl (pow_cubed p n)) h.lip test

def layout (pal:Palette p n c):Layout pal C where
  Y:=h.sourceRow.Vert pal.src
  Zn:=(h.nearRow ψ).Vert pal.snk
  Zf:=(h.farRow ψ).Vert (h.allColors pal.F)
  s:=h.sourceRow.sides pal.src
  nside:=(h.nearRow ψ).sides pal.snk
  fside:=(h.farRow ψ).sides (h.allColors pal.F)
  gn:=Comb.geom _ _ h.bn h.allowed h.source_ok (h.near_ok test)
    (fun x t ht => h.avoid x t (Finset.mem_union_left _ ht))
  gf:=Comb.geom _ _ h.bf h.allowed h.source_ok (h.far_ok test)
    (fun x t ht => h.avoid x t (Finset.mem_union_right _ ht))
  src:=h.sourceRow.colored _
  snk:=(h.nearRow ψ).colored _
  tiled:=(h.farRow ψ).tiled _ _

end Recipe

/-- Layout suitable to implement responses from tests. -/
structure Fits (ψ:Fin p.u → ℝ → ℂ) {pal:Palette p n c} (P:Layout pal C):Prop where
  covers:P.fside.Covers 0 (p.X n) c
  mesh (z:P.Zf):(P.fside.cell (0,z)).dur ≤ 1/(p.X n)^p.K
  thick (i) (z:P.Zf):
    ‖ψ i ((P.fside.cell (0,z)).mid - log (p.X n))‖ ≤ P.fside.ρ (0,z) * C

lemma Recipe.fits (h:Recipe p n w c C) {ψ:Fin p.u → ℝ → ℂ}
    (test:TestBounds c (p.R n) ψ) (pal:Palette p n c):
    Fits ψ (h.layout test pal) where
  covers g t ht:=by
    obtain ⟨i,hi⟩:=h.grid.stop_cover (p.X n) (m:=2) h.half ht
    exact ⟨(i,g),rfl,hi⟩
  mesh z:=le_trans (h.grid.dur (h.grid.base (p.X n) (0:Fin 2)) z.1).le h.grid.d_upper
  thick i z:=
    (le_thick ψ i _).trans ((h.farRow ψ).recover (h.allColors pal.F) (0,z)
      ((h.far_ok test).moment 0))

end CurveBSD.BSD.P7.Graph
end

noncomputable section
/- Adapted from BSD.P7.Graph.Shear with the changes described above. -/
namespace CurveBSD.BSD.P7.Graph

open P2 Real

open NumberField Arch Filter

variable {p:Plan} {c C:ℝ} {n:ℕ}

structure Jet (p:Plan) (C:ℝ) where
  A:Matrix (Fin p.u) (Fin p.u) (Arch p.E)
  D:Matrix (Fin p.u) (Fin p.u) (Arch p.E)
  inv:D * A = 1
  norm_A : ∀ i j, ‖A i j‖ ≤ C
  norm_D : ∀ i j, ‖D i j‖ ≤ C

def Jet.eval (m:Jet p C) (t:ℝ):=
  m.A.mulVec (fun i => algebraMap ℝ (Arch p.E) (t ^ i.val))

end CurveBSD.BSD.P7.Graph
end
