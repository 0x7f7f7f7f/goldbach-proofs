import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalBook086RankMellin
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include Book098AdjointSpan.
The imports, selections and namespaces are specialized to the discriminant. -/
namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime

-- AdjointSpan.Diagonal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lie
open GLPrime.Harmonic
open scoped Matrix
variable {K L G : Type*} [Field K] [Field L] [Group G]
  {ρ : G →* M₂ K} {a b c d : K} {u v g h : G}
def Full (ρ : G →* M₂ K) : Prop :=
  ∀ F : M₂ K →ₗ[K] K, (∀ g, (ρ g).trace ≠ 0 → F (ρ g) = 0) → ∀ A, F A = 0
lemma split_rows (F : M₂ K →ₗ[K] K) (A : M₂ K) (i j : ℕ)
    (hi : F (!![a^i,0;0,d^i] * A) = 0)
    (hj : F (!![a^j,0;0,d^j] * A) = 0)
    (hc : a^i*d^j ≠ a^j*d^i) (x y : K) : F (!![x,0;0,y] * A) = 0 := by
  have hn := sub_ne_zero.mpr hc
  apply (mul_eq_zero.mp (show (a^i*d^j - a^j*d^i)*F (!![x,0;0,y] * A) = 0 from ?_)).resolve_left hn
  have he : (a^i*d^j - a^j*d^i) • !![x,0;0,y] =
      (x*d^j-y*a^j) • !![a^i,0;0,d^i] + (y*a^i-x*d^i) • !![a^j,0;0,d^j] := by
    ext e f;fin_cases e <;> fin_cases f <;> simp <;> ring
  rw [← smul_eq_mul,← map_smul,← smul_mul_assoc,he,add_mul,smul_mul_assoc,
    smul_mul_assoc,map_add,map_smul,map_smul,hi,hj,smul_zero,smul_zero,zero_add]
lemma entry_vanish (F : M₂ K →ₗ[K] K) (A : M₂ K)
    (hb : A 0 1 ≠ 0) (hc : A 1 0 ≠ 0)
    (hi : ∀ x y, F !![x,0;0,y] = 0) (hv : ∀ x y, F (!![x,0;0,y] * A) = 0)
    (M : M₂ K) : F M = 0 := by
  let x := M 0 1 / A 0 1
  let y := M 1 0 / A 1 0
  have h : M = !![M 0 0 - x * A 0 0,0;0,M 1 1 - y * A 1 1] + !![x,0;0,y] * A := by
    ext i j;fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_two] <;> simp [x,y,hb,hc]
  conv_lhs => rw [h,map_add,hi,hv,zero_add]
lemma pivot_full [CharZero K] (h : Pivot ρ u v a d) : Full ρ := by
  intro F hF
  have hne : a ≠ d := by simpa using h.split 1 one_pos
  have hne' : a^2 ≠ d^2 := h.split 2 (by norm_num)
  have had : a+d ≠ 0 := fun he => hne' (by rw [eq_neg_of_add_eq_zero_left he];ring)
  have hI : F (1:M₂ K) = 0 := by
    simpa using hF 1 (by simp)
  have hd : ∀ x y, F !![x,0;0,y] = 0 := by
    have hu := hF u (by simpa [h.first,Matrix.trace,Fin.sum_univ_two] using had)
    rw [h.first] at hu
    have hi : !![(1:K),0;0,1] = 1 := by ext i j;fin_cases i <;> fin_cases j <;> simp
    intro x y
    simpa only [mul_one] using split_rows (a:=a) (d:=d) F 1 0 1
      (by simp [hi,hI]) (by simpa using hu) (by simpa using hne.symm) x y
  apply entry_vanish F (ρ v) h.upper h.lower hd
  have law (i : ℕ) (ht : a^i * ρ v 0 0 + d^i * ρ v 1 1 ≠ 0) :
      F (!![a^i,0;0,d^i] * ρ v) = 0 := by
    have ha : ρ (u^i*v) = !![a^i,0;0,d^i] * ρ v := by
      rw [map_mul,map_pow,h.first]
      have he (z w : K) : !![z,0;0,w] = Matrix.diagonal ![z,w] := by
        ext m n;fin_cases m <;> fin_cases n <;> simp
      rw [he,he,Matrix.diagonal_pow]
      congr 2
      ext m;fin_cases m <;> rfl
    rw [← ha]
    exact hF _ (by rw [ha];simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fin.sum_univ_two];simpa using ht)
  have disj (i j : ℕ) (e : a^i*d^j ≠ a^j*d^i)
      (hi : a^i * ρ v 0 0 + d^i * ρ v 1 1 = 0) :
      a^j * ρ v 0 0 + d^j * ρ v 1 1 ≠ 0 := by
    intro hj
    apply mul_ne_zero (sub_ne_zero.mpr e) h.last
    linear_combination a^i * hj - a^j * hi
  have e₀ : a^0*d^1 ≠ a^1*d^0 := by simpa using hne.symm
  have e₁ : a^0*d^2 ≠ a^2*d^0 := by simpa using hne'.symm
  have e₂ : a^1*d^2 ≠ a^2*d^1 := by
    intro he
    apply mul_ne_zero (mul_ne_zero h.unit_a h.unit_d) (sub_ne_zero.mpr hne.symm)
    linear_combination he
  by_cases ht : a^0 * ρ v 0 0 + d^0 * ρ v 1 1 = 0
  · exact split_rows F _ 1 2 (law _ (disj _ _ e₀ ht)) (law _ (disj _ _ e₁ ht)) e₂
  by_cases hs : a^1 * ρ v 0 0 + d^1 * ρ v 1 1 = 0
  · exact split_rows F _ 0 2 (law _ ht) (law _ (disj _ _ e₂ hs)) e₁
  exact split_rows F _ 0 1 (law _ ht) (law _ hs) e₀
end GLPrime.Lie
end
end

-- AdjointSpan.Descent
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lie
open GLPrime.Harmonic
open scoped Matrix
variable {K L G : Type*} [Field K] [Field L] [Group G]
  {ρ : G →* M₂ K} {a b c d : K} {u v g h : G}
private def extend (F : M₂ K →ₗ[K] K) (j : K →+* L) : M₂ L →ₗ[L] L where
  toFun A := ∑ r, ∑ s, A r s * j (F (Matrix.single r s 1))
  map_add' A B := by simp only [Matrix.add_apply,add_mul,sum_add_distrib]
  map_smul' x A := by simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_assoc]
private lemma extend_on (F : M₂ K →ₗ[K] K) (j : K →+* L) (A : M₂ K) :
    extend F j (j.mapMatrix A) = j (F A) := by
  have he : A = ∑ r, ∑ s, A r s • Matrix.single r s (1:K) := by
    ext r s
    fin_cases r <;> fin_cases s <;> simp [Matrix.sum_apply,Matrix.single_apply]
  conv_rhs => rw [he]
  simp only [map_sum,map_smul,smul_eq_mul,map_mul]
  rfl
private def convertBack (j : K →+* L) (U : (M₂ L)ˣ) (F : M₂ K →ₗ[K] K) :
    M₂ L →ₗ[L] L where
  toFun A := extend F j (U.val * A * (U⁻¹).val)
  map_add' A B := by rw [mul_add,add_mul,map_add]
  map_smul' x A := by rw [mul_smul_comm,smul_mul_assoc,map_smul];rfl
lemma full_of_extend [CharZero L] (j : K →+* L) (U : (M₂ L)ˣ)
    (h : Large (transport ρ j U)) : Full ρ := by
  obtain ⟨u,v,a,d,h⟩ := h
  intro F hF
  have hz : ∀ g, (transport ρ j U g).trace ≠ 0 → convertBack j U F (transport ρ j U g) = 0 := by
    intro g hg
    rw [transport_trace,map_ne_zero] at hg
    change extend F j (U.val * ((U⁻¹).val * j.mapMatrix (ρ g) * U.val) * (U⁻¹).val) = _
    rw [← mul_assoc,← mul_assoc,Units.mul_inv,one_mul,mul_assoc,Units.mul_inv,mul_one,
      extend_on,hF g hg,map_zero]
  intro A
  have he := pivot_full h _ hz ((U⁻¹).val * j.mapMatrix A * U.val)
  change extend F j (U.val * ((U⁻¹).val * j.mapMatrix A * U.val) * (U⁻¹).val) = _ at he
  rw [← mul_assoc,← mul_assoc,Units.mul_inv,one_mul,mul_assoc,Units.mul_inv,mul_one,
    extend_on,map_eq_zero] at he
  exact he
end GLPrime.Lie
end
end

-- Velocity.Gauge
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lie
open GLPrime.Harmonic
open scoped Matrix Matrix.Norms.Elementwise
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] {n k m : ℕ}
  {ρ : G →* M₂ ℚ_[p]} {a b : ℚ_[p]} {X Y Z : M₂ ℚ_[p]} {g h : G}
lemma prime_ne (p : ℕ) [h : Fact p.Prime] : (p:ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr h.out.ne_zero
lemma prime_small (p : ℕ) [h : Fact p.Prime] :
    Tendsto (fun n : ℕ => (p:ℚ_[p]) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one
lemma plus_bound (X Y : M₂ ℚ_[p]) : ‖X+Y‖ ≤ max ‖X‖ ‖Y‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  exact (Padic.nonarchimedean _ _).trans
    (max_le_max (Matrix.norm_apply_le_norm X) (Matrix.norm_apply_le_norm Y))
lemma prod_bound (X Y : M₂ ℚ_[p]) : ‖X*Y‖ ≤ ‖X‖ * ‖Y‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_) <;> rw [norm_mul] <;>
    exact mul_le_mul (Matrix.norm_apply_le_norm X) (Matrix.norm_apply_le_norm Y)
      (norm_nonneg _) (norm_nonneg _)
lemma norm_eq_of_small (h : ‖Y-X‖ < ‖X‖) : ‖Y‖ = ‖X‖ := by
  apply le_antisymm
  · simpa only [sub_add_cancel,max_eq_right h.le] using plus_bound (Y-X) X
  have ha : ‖X‖ ≤ max ‖Y-X‖ ‖Y‖ := by
    simpa only [sub_add_cancel,norm_sub_rev X Y] using plus_bound (X-Y) Y
  exact (le_max_iff.mp ha).resolve_left (not_le.mpr h)
def delta (p : ℕ) [Fact p.Prime] (n : ℕ) (A : M₂ ℚ_[p]) := ((p:ℚ_[p])^n)⁻¹ • (A-1)
lemma delta_eq {A : M₂ ℚ_[p]} : delta p n A = X ↔ A = 1 + ((p : ℚ_[p]))^n • X := by
  rw [delta,inv_smul_eq_iff₀ (pow_ne_zero _ (prime_ne p)),sub_eq_iff_eq_add']
lemma decompose (n : ℕ) (X : M₂ ℚ_[p]) : X = 1 + ((p : ℚ_[p]))^n • delta p n X :=
  delta_eq.mp rfl
lemma delta_prod (n : ℕ) (X Y : M₂ ℚ_[p]) :
    delta p n (X*Y) = delta p n X + delta p n Y + ((p : ℚ_[p]))^n • (delta p n X * delta p n Y) := by
  apply delta_eq.mpr
  conv_lhs => rw [decompose n X,decompose n Y]
  simp only [add_mul,mul_add,one_mul,mul_one,smul_add,smul_mul_assoc,mul_smul_comm,smul_smul]
  abel
lemma det_formula (A : M₂ ℚ_[p]) (x : ℚ_[p]) :
    (1 + x • A).det = 1 + x * (A.trace + x*A.det) := by
  simp [Matrix.det_fin_two,Matrix.trace,Fin.sum_univ_two]
  ring
lemma trace_small (n : ℕ) (h : X.det = 1) :
    (delta p n X).trace + ((p : ℚ_[p]))^n*(delta p n X).det = 0 := by
  conv_lhs at h => rw [decompose n X,det_formula]
  exact (mul_eq_zero.mp (add_eq_left.mp h)).resolve_left (pow_ne_zero _ (prime_ne p))
end GLPrime.Lie
end
end

-- Velocity.Directions
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lie
open GLPrime.Harmonic
open scoped Matrix Matrix.Norms.Elementwise
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] {n k m : ℕ}
  {ρ : G →* M₂ ℚ_[p]} {a b : ℚ_[p]} {X Y Z : M₂ ℚ_[p]} {g h : G}
def Direction (ρ : G →* M₂ ℚ_[p]) (X : M₂ ℚ_[p]) :=
  ∀ U ∈ 𝓝 X, ∀ᶠ n : ℕ in atTop, ∃ g ∈ commutator G, delta p n (ρ g) ∈ U
lemma of_limit {f : ℕ → G} (hf : ∀ n, f n ∈ commutator G)
    (ht : Tendsto (fun n => delta p n (ρ (f n))) atTop (𝓝 X)) : Direction ρ X := by
  intro U hU
  filter_upwards [ht.eventually hU] with n hn using ⟨f n,hf n,hn⟩
lemma zero_dir (ρ : G →* M₂ ℚ_[p]) : Direction ρ 0 := by
  intro U hU
  exact Eventually.of_forall fun n => ⟨1,one_mem _,by simpa [delta] using mem_of_mem_nhds hU⟩
lemma dir_closed (ρ : G →* M₂ ℚ_[p]) : IsClosed {X | Direction ρ X} := by
  apply isClosed_of_closure_subset
  intro X hX U hU
  obtain ⟨Y,hY,hy⟩ := mem_closure_iff_nhds.mp hX _ (interior_mem_nhds.mpr hU)
  exact hy U (mem_interior_iff_mem_nhds.mp hY)
set_option maxHeartbeats 450000 in
lemma Direction.sum (hX : Direction ρ X) (hY : Direction ρ Y) : Direction ρ (X+Y) := by
  intro U hU
  let f : ℚ_[p] × M₂ ℚ_[p] × M₂ ℚ_[p] → M₂ ℚ_[p] :=
    fun z => z.2.1 + z.2.2 + z.1 • (z.2.1 * z.2.2)
  have hc : Continuous f :=
    (continuous_snd.fst.add continuous_snd.snd).add
      (continuous_fst.smul (continuous_snd.fst.mul continuous_snd.snd))
  have hU' : f ⁻¹' U ∈ 𝓝 ((0:ℚ_[p]),X,Y) :=
    hc.continuousAt.preimage_mem_nhds (by simpa [f] using hU)
  rw [nhds_prod_eq,nhds_prod_eq] at hU'
  obtain ⟨W,hW,V,hV,hv⟩ := mem_prod_iff.mp hU'
  obtain ⟨A,hA,B,hB,hb⟩ := mem_prod_iff.mp hV
  filter_upwards [(prime_small p).eventually hW,hX A hA,hY B hB] with n hn ha hc
  obtain ⟨g,hg,hy⟩ := ha
  obtain ⟨h,hh,hz⟩ := hc
  refine ⟨g*h,mul_mem hg hh,?_⟩
  rw [map_mul,delta_prod]
  exact @hv (((p : ℚ_[p]))^n,delta p n (ρ g),delta p n (ρ h)) ⟨hn,@hb (delta p n (ρ g),delta p n (ρ h)) ⟨hy,hz⟩⟩
lemma Direction.nat (hX : Direction ρ X) (n : ℕ) : Direction ρ ((n : ℚ_[p]) • X) := by
  induction n with
  | zero => simpa using zero_dir ρ
  | succ n ih => simpa [add_smul] using ih.sum hX
lemma Direction.scale (hX : Direction ρ X) (x : ℤ_[p]) :
    Direction ρ ((x : ℚ_[p]) • X) := by
  let f : ℤ_[p] → M₂ ℚ_[p] := fun u => (u : ℚ_[p]) • X
  have hc : Continuous f := continuous_subtype_val.smul continuous_const
  refine closure_minimal (t:=f ⁻¹' {Y | Direction ρ Y}) ?_
    ((dir_closed ρ).preimage hc) (PadicInt.denseRange_natCast x)
  rintro _ ⟨n,rfl⟩
  change Direction ρ ((↑(n:ℤ_[p]) : ℚ_[p]) • X)
  rw [PadicInt.coe_natCast]
  exact hX.nat n
end GLPrime.Lie
end
end

-- Velocity.Linear
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lie
open GLPrime.Harmonic
open scoped Matrix Matrix.Norms.Elementwise
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] {n k m : ℕ}
  {ρ : G →* M₂ ℚ_[p]} {a b : ℚ_[p]} {X Y Z : M₂ ℚ_[p]} {g h : G}
lemma Direction.divide (hX : Direction ρ X) (k : ℕ) :
    Direction ρ ((((p : ℚ_[p]))^k)⁻¹ • X) := by
  intro U hU
  have hr : Continuous fun Z : M₂ ℚ_[p] => (((p : ℚ_[p]))^k)⁻¹ • Z := by fun_prop
  obtain ⟨N,hn⟩ := eventually_atTop.mp (hX _ (hr.continuousAt.preimage_mem_nhds hU))
  refine eventually_atTop.mpr ⟨N+k,fun n hn' => ?_⟩
  obtain ⟨g,hg,he⟩ := hn (n-k) (by omega)
  refine ⟨g,hg,?_⟩
  change (((p : ℚ_[p]))^k)⁻¹ • delta p (n-k) (ρ g) ∈ U at he
  rw [delta,smul_smul,← mul_inv,← pow_add,Nat.add_sub_of_le (by omega : k ≤ n)] at he
  exact he
lemma Direction.mul (hX : Direction ρ X) (a : ℚ_[p]) : Direction ρ (a • X) := by
  have ht : Tendsto (fun n : ℕ => ‖((p : ℚ_[p]))^n * a‖) atTop (𝓝 0) := by
    simpa using ((prime_small p).mul_const a).norm
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
  have he := (hX.scale ⟨((p : ℚ_[p]))^k * a,le_of_lt hk⟩).divide k
  change Direction ρ ((((p : ℚ_[p]))^k)⁻¹ • ((((p : ℚ_[p]))^k * a) • X)) at he
  rwa [smul_smul,inv_mul_cancel_left₀ (pow_ne_zero _ (prime_ne p))] at he
def space (ρ : G →* M₂ ℚ_[p]) : Submodule ℚ_[p] (M₂ ℚ_[p]) := {
  carrier := {X | Direction ρ X}
  zero_mem' := zero_dir ρ
  , add_mem' := fun ha hb => Direction.sum ha hb
  smul_mem' := fun a _ h => Direction.mul h a
}
lemma stable (hX : X ∈ space ρ) (g : G) : ρ g * X * ρ g⁻¹ ∈ space ρ := by
  intro U hU
  have hc : Continuous fun A : M₂ ℚ_[p] => ρ g * A * ρ g⁻¹ := by fun_prop
  filter_upwards [(show Direction ρ X from hX) _ (hc.continuousAt.preimage_mem_nhds hU)] with n hn
  obtain ⟨x,hx,he⟩ := hn
  refine ⟨g*x*g⁻¹,Subgroup.Normal.conj_mem _ hx g,?_⟩
  have hi : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  change ρ g * delta p n (ρ x) * ρ g⁻¹ ∈ U at he
  simpa only [delta,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,mul_one,hi,map_mul] using he
end GLPrime.Lie
end
end

-- Velocity.Powers
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lie
open GLPrime.Harmonic
open scoped Matrix Matrix.Norms.Elementwise
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] {n k m : ℕ}
  {ρ : G →* M₂ ℚ_[p]} {a b : ℚ_[p]} {X Y Z : M₂ ℚ_[p]} {g h : G}
lemma taylor {A : M₂ ℚ_[p]} (hA : ‖A-1‖ ≤ 1) (m : ℕ) :
    ‖A^m - 1‖ ≤ ‖A-1‖ ∧
    ‖(A^m - 1) - (m:ℚ_[p]) • (A-1)‖ ≤ ‖A-1‖^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hprod : ‖(A^m - 1)*(A-1)‖ ≤ ‖A-1‖^2 :=
      (prod_bound (A^m-1) (A-1)).trans ((mul_le_mul_of_nonneg_right ih.1 (norm_nonneg (A-1))).trans_eq (sq _).symm)
    have h₁ : A^(m+1) - 1 = ((A^m-1)+(A-1)) + (A^m-1)*(A-1) := by
      rw [pow_succ,sub_mul,mul_sub,one_mul,mul_one];abel
    have h₂ : (A^(m+1) - 1) - (↑(m+1 : ℕ):ℚ_[p]) • (A-1) =
        ((A^m - 1) - (m:ℚ_[p]) • (A-1)) + (A^m-1)*(A-1) := by
      rw [h₁,Nat.cast_add,Nat.cast_one,add_smul,one_smul];abel
    rw [h₂,h₁]
    refine ⟨(plus_bound _ _).trans (max_le ?_ (hprod.trans ?_)),
      (plus_bound _ _).trans (max_le ih.2 hprod)⟩
    · exact (plus_bound _ _).trans (max_le ih.1 le_rfl)
    exact pow_le_of_le_one (norm_nonneg _) hA (by norm_num)
lemma step {A : M₂ ℚ_[p]} (h : ‖delta p n A‖ ≤ 1) :
    ‖delta p (n+1) (A^p) - delta p n A‖ ≤
      (‖delta p n A‖^2 / ‖((p : ℚ_[p]))‖) * ‖((p : ℚ_[p]))‖^n := by
  have he : ‖A-1‖ = ‖((p : ℚ_[p]))‖^n * ‖delta p n A‖ := by
    rw [delta,norm_smul,norm_inv,norm_pow,mul_inv_cancel_left₀ (pow_ne_zero _
      (norm_ne_zero_iff.mpr (prime_ne p)))]
  have hm := taylor (A:=A) (by
    rw [he];exact (mul_le_of_le_one_right (by positivity) h).trans
      (pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le)) p
  have hx : delta p (n+1) (A^p) - delta p n A =
      (((p : ℚ_[p]))^(n+1))⁻¹ • ((A^p - 1) - ((p : ℚ_[p])) • (A-1)) := by
    conv_rhs => rw [smul_sub,smul_smul,pow_succ,mul_inv,inv_mul_cancel_right₀ (prime_ne p)]
    rw [delta,delta,pow_succ,mul_inv]
  rw [hx,norm_smul,norm_inv,norm_pow]
  refine (mul_le_mul_of_nonneg_left hm.2 (by positivity)).trans ?_
  rw [he,pow_succ]
  have := norm_ne_zero_iff.mpr (prime_ne p)
  exact le_of_eq (by field_simp)
end GLPrime.Lie
end
end

-- Velocity.Seed
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lie
open GLPrime.Harmonic
open scoped Matrix Matrix.Norms.Elementwise
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] {n k m : ℕ}
  {ρ : G →* M₂ ℚ_[p]} {a b : ℚ_[p]} {X Y Z : M₂ ℚ_[p]} {g h : G}
lemma det_one (ρ : G →* M₂ ℚ_[p]) (hg : g ∈ commutator G) : (ρ g).det = 1 :=
  congrArg Units.val (MonoidHom.mem_ker.mp
    (Group.Abelianization.commutator_le_ker (Matrix.detMonoidHom.comp ρ).toHomUnits hg))
theorem seed (ρ : G →* M₂ ℚ_[p]) (hg : g ∈ commutator G) (hne : ρ g ≠ 1)
    (hs : ‖ρ g - 1‖ < ‖((p : ℚ_[p]))‖) : ∃ X ∈ space ρ, X.trace = 0 ∧ X ≠ 0 := by
  let f : ℕ → G := fun n => g^(p^n)
  let u := fun n => delta p n (ρ (f n))
  let r := ‖ρ g - 1‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h₁ : r < 1 := hs.trans Padic.norm_p_lt_one
  have hc : r^2 / ‖((p : ℚ_[p]))‖ < r := by
    rw [div_lt_iff₀ (hr.trans hs),sq];exact mul_lt_mul_of_pos_left hs hr
  have hf (n) : f n ∈ commutator G := (commutator G).pow_mem hg _
  have hv (n : ℕ) (h : ‖u n‖ = r) :
      ‖u (n+1)-u n‖ ≤ r^2 / ‖((p : ℚ_[p]))‖ * ‖((p : ℚ_[p]))‖^n := by
    have hh : ρ (f (n+1)) = (ρ (f n))^p := by simp [f,pow_succ,pow_mul]
    dsimp only [u]
    rw [hh,← h]
    exact step (h.le.trans h₁.le)
  have hu (n : ℕ) : ‖u n‖ = r := by
    induction n with
    | zero => simp [u,r,f,delta]
    | succ n ih =>
      apply (norm_eq_of_small (X:=u n) ?_).trans ih
      rw [ih]
      exact (hv n ih).trans_lt ((mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le)).trans_lt hc)
  have hy : CauchySeq u := cauchySeq_of_le_geometric ‖((p : ℚ_[p]))‖ (r^2 / ‖((p : ℚ_[p]))‖)
    Padic.norm_p_lt_one (fun n => by rw [dist_comm,dist_eq_norm];exact hv n (hu n))
  obtain ⟨X,hX⟩ := cauchySeq_tendsto_of_complete hy
  have hd : Continuous fun A : M₂ ℚ_[p] => A.det := by fun_prop
  have ht : Continuous fun A : M₂ ℚ_[p] => A.trace := by fun_prop
  refine ⟨X,of_limit hf hX,?_,?_⟩
  · have h := (ht.continuousAt.tendsto.comp hX).add
      ((prime_small p).mul (hd.continuousAt.tendsto.comp hX))
    have hl : Tendsto (fun _ : ℕ => (0:ℚ_[p])) atTop (𝓝 (X.trace + 0*X.det)) :=
      h.congr (fun n => trace_small n (det_one ρ (hf n)))
    simpa using (tendsto_nhds_unique hl tendsto_const_nhds)
  have hh : ‖X‖ = r := tendsto_nhds_unique hX.norm ((tendsto_const_nhds (x:=r)).congr
    (fun n => (hu n).symm))
  exact norm_pos_iff.mp (hr.trans_eq hh.symm)
end GLPrime.Lie
end
end

-- AdjointSpan.Return
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lie
open GLPrime.Harmonic
open scoped Matrix commutatorElement
variable {K L G : Type*} [Field K] [Field L] [Group G]
  {ρ : G →* M₂ K} {a b c d : K} {u v g h : G}
lemma recurring [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (u : G)
    (S : Set G) (hS : S ∈ 𝓝 1) : ∃ n : ℕ, 0 < n ∧ u^n ∈ S := by
  have hu : u⁻¹ ∈ closure (Set.range fun n : ℕ => u^n) := by
    rw [← closure_range_zpow_eq_pow]
    exact subset_closure ⟨(-1:ℤ),zpow_neg_one _⟩
  have hc : Continuous fun g : G => g*u := by fun_prop
  obtain ⟨_,h,⟨n,rfl⟩⟩ := mem_closure_iff_nhds.mp hu _
    (hc.continuousAt.preimage_mem_nhds (by simpa using hS))
  exact ⟨n+1,Nat.succ_pos _,by rw [pow_succ];exact h⟩
lemma power_noncomm (h : Pivot ρ u v a d) {n : ℕ} (hn : 0 < n) :
    ρ (⁅u^n,v⁆) ≠ 1 := by
  intro he
  have hc : ρ (u^n*v) = ρ (v*u^n) := by
    have h₀ : ⁅u^n,v⁆ * (v*u^n) = u^n*v := by rw [commutatorElement_def];group
    conv_lhs => rw [← h₀,map_mul,he,one_mul]
  have hh : ρ (u^n) = !![a^n,0;0,d^n] := by
    clear hc hn he
    induction n with
    | zero => ext i j;fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ,map_mul,ih,h.first]
      ext i j;fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply,Fin.sum_univ_two] <;> simp [pow_succ]
  rw [map_mul,map_mul,hh] at hc
  have he := congrArg (fun A : M₂ K => A 0 1) hc
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at he
  apply h.split n hn
  exact mul_right_cancel₀ h.upper (by simpa [mul_comm] using he)
open scoped Matrix.Norms.Elementwise
variable {p : ℕ} [Fact p.Prime] {σ : G →* M₂ ℚ_[p]}
set_option maxHeartbeats 500000 in
lemma small_commutator [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (j : ℚ_[p] →+* L) (U : (M₂ L)ˣ) (h : Large (transport σ j U)) (hc : Continuous σ) :
    ∃ X ∈ space σ, X.trace = 0 ∧ X ≠ 0 := by
  obtain ⟨u,v,a,d,hu⟩ := h
  have hv : Continuous fun g : G => ⁅g,v⁆ := by
    simp only [commutatorElement_def]
    fun_prop
  have hp : 0 < ‖(p:ℚ_[p])‖ := norm_pos_iff.mpr (prime_ne p)
  have hh : {g : G | ‖σ ⁅g,v⁆ - 1‖ < ‖(p:ℚ_[p])‖} ∈ 𝓝 1 := by
    have ht : Tendsto (fun g : G => σ ⁅g,v⁆) (𝓝 1) (𝓝 1) := by
      simpa only [Function.comp_def,commutatorElement_def,one_mul,inv_one,mul_one,mul_inv_cancel,map_one]
        using (hc.comp hv).tendsto 1
    have hb : ∀ᶠ y : M₂ ℚ_[p] in 𝓝 1, ‖y-1‖ < ‖(p:ℚ_[p])‖ := by
      exact Metric.eventually_nhds_iff.mpr ⟨_,hp,fun y hy => by rwa [← dist_eq_norm]⟩
    exact ht.eventually hb
  obtain ⟨n,hn,hk⟩ := recurring u _ hh
  apply seed σ (g:=⁅u^n,v⁆) (Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
    (Subgroup.mem_top _)) _ hk
  intro he
  apply power_noncomm hu hn
  change (U⁻¹).val * j.mapMatrix (σ ⁅u^n,v⁆) * U.val = 1
  simp [he]
end GLPrime.Lie
end
end

-- AdjointSpan.Bracket
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lie
open GLPrime.Harmonic
open scoped Matrix
variable {K L G : Type*} [Field K] [Field L] [Group G]
  {ρ : G →* M₂ K} {a b c d : K} {u v g h : G}
lemma adj_formula (A : M₂ K) : A.adjugate = A.trace • (1 : M₂ K) - A := by
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace,Fin.sum_univ_two]
lemma adj_conj (ρ : G →* M₂ K) (g : G) : (ρ g).det • (ρ g⁻¹) = (ρ g).adjugate := by
  have hh : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  rw [← one_mul (ρ g⁻¹),← smul_mul_assoc,← Matrix.adjugate_mul,mul_assoc,hh,mul_one]
lemma pair_conj (ρ : G →* M₂ K) (g : G) (X : M₂ K) :
    (ρ g).det • (ρ g * X * ρ g⁻¹ - ρ g⁻¹ * X * ρ g) =
      (ρ g).trace • (ρ g * X - X * ρ g) := by
  rw [smul_sub,← mul_smul_comm,← smul_mul_assoc,← smul_mul_assoc,adj_conj,adj_formula,
    mul_sub,sub_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,one_mul,mul_smul_comm,
    mul_one,smul_sub,mul_assoc]
  abel
variable {p : ℕ} [Fact p.Prime] {σ : G →* M₂ ℚ_[p]} {X : M₂ ℚ_[p]}
lemma under (hX : X ∈ space σ) (g : G) (ht : (σ g).trace ≠ 0) :
    σ g * X - X * σ g ∈ space σ := by
  have hi := stable hX g⁻¹
  rw [inv_inv] at hi
  have hm := (space σ).smul_mem (σ g).det (sub_mem (stable hX g) hi)
  rw [pair_conj] at hm
  exact (space σ).smul_mem_iff ht |>.mp hm
def bracket (X : M₂ K) : M₂ K →ₗ[K] M₂ K where
  toFun Y := Y*X-X*Y
  map_add' Y Z := by rw [add_mul,mul_add];abel
  map_smul' c Y := by rw [smul_mul_assoc,mul_smul_comm,smul_sub];rfl
lemma bracket_mem (h : Full σ) (hX : X ∈ space σ) (B : M₂ ℚ_[p]) :
    B*X-X*B ∈ space σ := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  exact h (φ.comp (bracket X)) (fun g hg =>
    (Submodule.mem_dualAnnihilator _).mp hφ _ (under hX g hg)) B
end GLPrime.Lie
end
end

-- AdjointSpan.Simple
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lie
open GLPrime.Harmonic
open scoped Matrix
variable {K L G : Type*} [Field K] [Field L] [Group G]
  {ρ : G →* M₂ K} {a b c d : K} {u v g h : G}
def up (K : Type*) [Field K] : M₂ K := !![0,1;0,0]
def down (K : Type*) [Field K] : M₂ K := !![0,0;1,0]
def middle (K : Type*) [Field K] : M₂ K := !![1,0;0,-1]
private lemma twice_up (X : M₂ K) : bracket (bracket X (up K)) (up K) =
    (-2 * X 1 0) • up K := by
  change up K * (up K * X - X * up K) - (up K * X - X * up K) * up K = _
  ext i j;fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two] <;> simp [up] <;> ring
private lemma twice_down (X : M₂ K) : bracket (bracket X (down K)) (down K) =
    (-2 * X 0 1) • down K := by
  change down K * (down K * X - X * down K) - (down K * X - X * down K) * down K = _
  ext i j;fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two] <;> simp [down] <;> ring
private lemma vertical {X : M₂ K} (ht : X.trace = 0) (hn : X ≠ 0)
    (ha : X 1 0 = 0) (hb : X 0 1 = 0) : X 0 0 ≠ 0 ∧ X = X 0 0 • middle K := by
  have he : X 1 1 = -X 0 0 := eq_neg_of_add_eq_zero_right (by
    simpa [Matrix.trace,Fin.sum_univ_two] using ht)
  have hx : X = X 0 0 • middle K := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [middle,he,ha,hb]
  exact ⟨fun hz => hn (by rw [hx,hz,zero_smul]),hx⟩
lemma generate [CharZero K] (V : Submodule K (M₂ K))
    (hs : ∀ Y ∈ V, ∀ A, bracket Y A ∈ V) {X : M₂ K} (hx : X ∈ V)
    (ht : X.trace = 0) (hn : X ≠ 0) :
    middle K ∈ V ∧ up K ∈ V ∧ down K ∈ V := by
  have hm : middle K ∈ V := by
    by_cases ha : X 1 0 = 0
    · by_cases hb : X 0 1 = 0
      · obtain ⟨he,hv⟩ := vertical ht hn ha hb
        exact (V.smul_mem_iff he).mp (hv ▸ hx : X 0 0 • middle K ∈ V)
      have hd := hs _ (hs _ hx (down K)) (down K)
      rw [twice_down] at hd
      have hv := hs _ ((V.smul_mem_iff (mul_ne_zero (by norm_num) hb)).mp hd) (up K)
      suffices he : bracket (down K) (up K) = middle K by rwa [he] at hv
      change up K * down K - down K * up K = _
      ext i j;fin_cases i <;> fin_cases j <;>
        simp [up,down,middle,Matrix.mul_apply,Fin.sum_univ_two]
    have hu := hs _ (hs _ hx (up K)) (up K)
    rw [twice_up] at hu
    have hv := neg_mem (hs _ ((V.smul_mem_iff (mul_ne_zero (by norm_num) ha)).mp hu) (down K))
    suffices he : -bracket (up K) (down K) = middle K by rwa [he] at hv
    change -(down K * up K - up K * down K) = _
    ext i j;fin_cases i <;> fin_cases j <;>
      simp [up,down,middle,Matrix.mul_apply,Fin.sum_univ_two]
  refine ⟨hm,?_,?_⟩
  · have hu := hs _ hm (up K)
    have he : bracket (middle K) (up K) = (-2:K) • up K := by
      change up K * middle K - middle K * up K = _
      ext i j;fin_cases i <;> fin_cases j <;>
        norm_num [up,middle,Matrix.mul_apply,Fin.sum_univ_two]
    rw [he] at hu
    exact (V.smul_mem_iff (by norm_num : (-2:K) ≠ 0)).mp hu
  · have hd := hs _ hm (down K)
    have he : bracket (middle K) (down K) = (2:K) • down K := by
      change down K * middle K - middle K * down K = _
      ext i j;fin_cases i <;> fin_cases j <;>
        norm_num [down,middle,Matrix.mul_apply,Fin.sum_univ_two]
    rw [he] at hd
    exact (V.smul_mem_iff (by norm_num : (2:K) ≠ 0)).mp hd
lemma traceless [CharZero K] (V : Submodule K (M₂ K))
    (hs : ∀ Y ∈ V, ∀ A, bracket Y A ∈ V) {X : M₂ K} (hx : X ∈ V)
    (ht : X.trace = 0) (hn : X ≠ 0) {A : M₂ K} (ha : A.trace = 0) : A ∈ V := by
  obtain ⟨hm,hu,hd⟩ := generate V hs hx ht hn
  have he : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right (by
    simpa [Matrix.trace,Fin.sum_univ_two] using ha)
  convert V.add_mem (V.add_mem (V.smul_mem (A 0 0) hm)
    (V.smul_mem (A 0 1) hu)) (V.smul_mem (A 1 0) hd) using 1
  ext i j;fin_cases i <;> fin_cases j <;> simp [middle,up,down,he]
variable {p : ℕ} [Fact p.Prime] {σ : G →* M₂ ℚ_[p]}
theorem directions [CharZero L] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (j : ℚ_[p] →+* L) (U : (M₂ L)ˣ) (h : Large (transport σ j U)) (hc : Continuous σ)
    {A : M₂ ℚ_[p]} (ha : A.trace = 0) : Direction σ A := by
  obtain ⟨X,hX,ht,hn⟩ := small_commutator j U h hc
  exact traceless (space σ) (fun _ hY B => bracket_mem (full_of_extend j U h) hY B) hX ht hn ha
end GLPrime.Lie
end
end

-- Lifting.Cover
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lie
open GLPrime.Harmonic
open scoped Matrix Matrix.Norms.Elementwise
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] {n k m : ℕ}
  {ρ : G →* M₂ ℚ_[p]} {a b : ℚ_[p]} {X Y Z : M₂ ℚ_[p]} {g h : G}
lemma sub_bound (X Y : M₂ ℚ_[p]) : ‖X-Y‖ ≤ max ‖X‖ ‖Y‖ := by
  simpa only [sub_eq_add_neg,norm_neg] using plus_bound X (-Y)
lemma trans_bound {t : ℝ} (h : ‖X-Y‖ ≤ t) (k : ‖Y-Z‖ ≤ t) : ‖X-Z‖ ≤ t := by
  simpa only [sub_add_sub_cancel] using
    (plus_bound (X-Y) (Y-Z)).trans (max_le h k)
lemma unit_bound (h : ‖X-Y‖ ≤ 1) (hy : ‖Y‖ ≤ 1) : ‖X‖ ≤ 1 := by
  simpa only [sub_add_cancel] using (plus_bound (X-Y) Y).trans (max_le h hy)
lemma ball_compact (p : ℕ) [Fact p.Prime] :
    IsCompact {X : M₂ ℚ_[p] | ‖X‖ ≤ 1 ∧ X.trace = 0} := by
  let : ProperSpace (M₂ ℚ_[p]) :=
    inferInstanceAs (ProperSpace (Fin 2 → Fin 2 → ℚ_[p]))
  have hc : IsCompact {X : M₂ ℚ_[p] | ‖X‖ ≤ 1} := by
    simpa only [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0:M₂ ℚ_[p]) 1
  exact hc.inter_right (isClosed_eq continuous_id.matrix_trace continuous_const)
def Near (ρ : G →* M₂ ℚ_[p]) (n : ℕ) (X : M₂ ℚ_[p]) :=
  ∃ g ∈ commutator G, ‖X-delta p n (ρ g)‖ ≤ ‖((p : ℚ_[p]))‖
lemma uniform (hd : ∀ X : M₂ ℚ_[p], X.trace = 0 → Direction ρ X) :
    ∀ᶠ n : ℕ in atTop, ∀ X : M₂ ℚ_[p], ‖X‖ ≤ 1 → X.trace = 0 → Near ρ n X := by
  have h0 : 0 < ‖((p : ℚ_[p]))‖ := norm_pos_iff.mpr (prime_ne p)
  obtain ⟨t,ht,hf,hc⟩ := (ball_compact p).finite_cover_balls h0
  have he : ∀ᶠ n : ℕ in atTop, ∀ X ∈ t, Near ρ n X := by
    rw [hf.eventually_all]
    intro X hX
    filter_upwards [hd X (ht hX).2 _ (Metric.ball_mem_nhds X h0)] with n hn
    obtain ⟨g,hg,hn⟩ := hn
    refine ⟨g,hg,?_⟩
    rw [← dist_eq_norm,dist_comm]
    exact (Metric.mem_ball.mp hn).le
  filter_upwards [he] with n hn X hX ht
  obtain ⟨Y,hY,hy⟩ := Set.mem_iUnion₂.mp (hc (show X ∈ _ from ⟨hX,ht⟩))
  obtain ⟨g,hg,hh⟩ := hn Y hY
  exact ⟨g,hg,trans_bound (by rw [← dist_eq_norm];exact (Metric.mem_ball.mp hy).le) hh⟩
end GLPrime.Lie
end
end

-- Lifting.Correct
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lie
open GLPrime.Harmonic
open scoped Matrix Matrix.Norms.Elementwise
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] {n k m : ℕ}
  {ρ : G →* M₂ ℚ_[p]} {a b : ℚ_[p]} {X Y Z : M₂ ℚ_[p]} {g h : G}
lemma entry_bound (h : ‖X‖ ≤ 1) (i j : Fin 2) : ‖X i j‖ ≤ 1 :=
  (Matrix.norm_apply_le_norm X).trans h
lemma unit_det (h : ‖X‖ ≤ 1) : ‖X.det‖ ≤ 1 := by
  rw [Matrix.det_fin_two,sub_eq_add_neg]
  refine (Padic.nonarchimedean _ _).trans ?_
  rw [norm_neg,norm_mul,norm_mul]
  exact max_le ((mul_le_of_le_one_right (norm_nonneg _) (entry_bound h _ _)).trans (entry_bound h _ _))
    ((mul_le_of_le_one_right (norm_nonneg _) (entry_bound h _ _)).trans (entry_bound h _ _))
lemma monorad (p : ℕ) [Fact p.Prime] (n : ℕ) : ‖(p:ℚ_[p])‖^n ≤ 1 :=
  pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le
lemma delta_bound (h : ‖X-1‖ ≤ ‖((p : ℚ_[p]))‖^n) : ‖delta p n X‖ ≤ 1 := by
  have hp' := norm_pos_iff.mpr (prime_ne p)
  rw [delta,norm_smul,norm_inv,norm_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  exact h
lemma small_trace (hn : 0 < n) (h : ‖X-1‖ ≤ ‖((p : ℚ_[p]))‖^n) (hd : X.det = 1) :
    ‖(delta p n X).trace‖ ≤ ‖((p : ℚ_[p]))‖ := by
  rw [eq_neg_of_add_eq_zero_left (trace_small n hd),norm_neg,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (unit_det (delta_bound h))).trans
    (pow_le_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le hn.ne')
lemma linear_correction (h : ‖X‖ ≤ 1) (ht : ‖X.trace‖ ≤ ‖((p : ℚ_[p]))‖) :
    ∃ Y : M₂ ℚ_[p], ‖Y‖ ≤ 1 ∧ Y.trace = 0 ∧ ‖X-Y‖ ≤ ‖((p : ℚ_[p]))‖ := by
  let Y : M₂ ℚ_[p] := !![X 0 0,X 0 1;X 1 0,-X 0 0]
  have hh : ‖X-Y‖ ≤ ‖((p : ℚ_[p]))‖ := by
    rw [Matrix.norm_le_iff (norm_nonneg _)]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Y]
    simpa [Matrix.trace,Fin.sum_univ_two,add_comm] using ht
  exact ⟨Y,unit_bound (by rw [norm_sub_rev];exact hh.trans Padic.norm_p_lt_one.le) h,
    by simp [Y,Matrix.trace,Fin.sum_univ_two],hh⟩
lemma scaling : ‖X-Y‖ = ‖((p : ℚ_[p]))‖^n * ‖delta p n X - delta p n Y‖ := by
  rw [← norm_pow,← norm_smul,smul_sub,delta,delta,
      smul_inv_smul₀ (pow_ne_zero _ (prime_ne p)),smul_inv_smul₀ (pow_ne_zero _ (prime_ne p)),
      sub_sub_sub_cancel_right]
lemma approximate (hd : ∀ X : M₂ ℚ_[p], X.trace = 0 → Direction ρ X) :
    ∀ᶠ n : ℕ in atTop, ∀ X : M₂ ℚ_[p], ‖X-1‖ ≤ ‖((p : ℚ_[p]))‖^n → X.det = 1 →
      ∃ g ∈ commutator G, ‖X-ρ g‖ ≤ ‖((p : ℚ_[p]))‖^(n+1) := by
  filter_upwards [uniform hd,eventually_gt_atTop 0] with n huv hn X hX hd
  obtain ⟨Y,hY,ht,hy⟩ := linear_correction (delta_bound hX) (small_trace hn hX hd)
  obtain ⟨g,hg,hk⟩ := huv Y hY ht
  refine ⟨g,hg,?_⟩
  rw [scaling (n:=n),pow_succ]
  exact mul_le_mul_of_nonneg_left (trans_bound hy hk) (by positivity)
end GLPrime.Lie
end
end

-- Lifting.Iteration
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lie
open GLPrime.Harmonic
open scoped Matrix Matrix.Norms.Elementwise
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] {n k m : ℕ}
  {ρ : G →* M₂ ℚ_[p]} {a b : ℚ_[p]} {X Y Z : M₂ ℚ_[p]} {g h : G}
lemma unit_adj (h : ‖X‖ ≤ 1) : ‖X.adjugate‖ ≤ 1 := by
  rw [adj_formula]
  refine (sub_bound _ _).trans (max_le ?_ h)
  rw [norm_smul,norm_one,mul_one,Matrix.trace,Fin.sum_univ_two]
  exact (Padic.nonarchimedean _ _).trans (max_le (entry_bound h _ _) (entry_bound h _ _))
lemma unit_inv (hg : g ∈ commutator G) (h : ‖ρ g‖ ≤ 1) : ‖ρ g⁻¹‖ ≤ 1 := by
  have hh := adj_conj ρ g
  rw [det_one ρ hg,one_smul] at hh
  rw [hh]
  exact unit_adj h
lemma unit_mul {t : ℝ} (ha : ‖X‖ ≤ t) (hb : ‖Y‖ ≤ 1) : ‖X*Y‖ ≤ t :=
  (prod_bound X Y).trans ((mul_le_of_le_one_right (norm_nonneg _) hb).trans ha)
lemma correction (hX : ‖X‖ ≤ 1) (hdet : X.det = 1)
    (h : ∀ Y : M₂ ℚ_[p], ‖Y-1‖ ≤ ‖((p : ℚ_[p]))‖^n → Y.det = 1 →
      ∃ g ∈ commutator G, ‖Y-ρ g‖ ≤ ‖((p : ℚ_[p]))‖^(n+1))
    (hg : g ∈ commutator G) (ha : ‖X-ρ g‖ ≤ ‖((p : ℚ_[p]))‖^n) :
    ∃ g ∈ commutator G, ‖X-ρ g‖ ≤ ‖((p : ℚ_[p]))‖^(n+1) := by
  have hb : ‖ρ g‖ ≤ 1 := unit_bound (by rw [norm_sub_rev]; exact ha.trans (monorad p n)) hX
  have hu := unit_mul ha (unit_inv hg hb)
  rw [sub_mul,← map_mul,mul_inv_cancel,map_one] at hu
  obtain ⟨v,hv,hh⟩ := h (X * ρ g⁻¹) hu (by rw [Matrix.det_mul,hdet,one_mul,det_one ρ (inv_mem hg)])
  have he := unit_mul hh hb
  rw [sub_mul,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one,← map_mul] at he
  exact ⟨v*g,mul_mem hv hg,he⟩
lemma high (hd : ∀ Y : M₂ ℚ_[p], Y.trace = 0 → Direction ρ Y) :
    ∃ N : ℕ, ∀ X : M₂ ℚ_[p], ‖X-1‖ ≤ ‖((p : ℚ_[p]))‖^N → X.det = 1 →
      ∀ n ≥ N, ∃ g ∈ commutator G, ‖X-ρ g‖ ≤ ‖((p : ℚ_[p]))‖^n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (approximate hd)
  refine ⟨N,fun X hX hdet n hn => ?_⟩
  have hu := unit_bound (hX.trans (monorad p N)) (le_of_eq norm_one)
  induction n,hn using Nat.le_induction with
  | base => exact ⟨1,one_mem _,by rwa [map_one]⟩
  | succ n hn ih =>
    obtain ⟨g,hg,ha⟩ := ih
    exact correction hu hdet (hN n hn) hg ha
def Contains (ρ : G →* M₂ ℚ_[p]) (N : ℕ) :=
  ∀ X : M₂ ℚ_[p], ‖X-1‖ ≤ ‖((p : ℚ_[p]))‖^N → X.det = 1 →
    X ∈ closure (ρ '' (commutator G : Set G))
theorem contains (hd : ∀ Y : M₂ ℚ_[p], Y.trace = 0 → Direction ρ Y) :
    ∃ N, Contains ρ N := by
  obtain ⟨N,hN⟩ := high hd
  refine ⟨N,fun X hx hd => Metric.mem_closure_iff.mpr (fun ε hε => ?_)⟩
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ((p : ℚ_[p]))) Padic.norm_p_lt_one
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop N).and (ht.eventually (gt_mem_nhds hε))).exists
  obtain ⟨g,hg,hk⟩ := hN X hx hd n hn
  exact ⟨ρ g,⟨g,hg,rfl⟩,by rw [dist_eq_norm];exact hk.trans_lt he⟩
end GLPrime.Lie
end
end

-- Lifting.Image
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Lie
open GLPrime.Harmonic
open scoped Matrix Matrix.Norms.Elementwise
variable {G : Type*} [Group G] {p : ℕ} [hp : Fact p.Prime] {n k m : ℕ}
  {ρ : G →* M₂ ℚ_[p]} {a b : ℚ_[p]} {X Y Z : M₂ ℚ_[p]} {g h : G}
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
theorem Contains.lift {N : ℕ} (h : Contains ρ N) (hc : Continuous ρ)
    (hx : ‖X-1‖ ≤ ‖((p : ℚ_[p]))‖^N) (hd : X.det = 1) :
    ∃ g ∈ (commutator G).topologicalClosure, ρ g = X := by
  have ht : IsClosed (ρ '' closure (commutator G : Set G)) :=
    (isClosed_closure.isCompact.image hc).isClosed
  exact ht.closure_subset (closure_mono (Set.image_mono subset_closure) (h X hx hd))
open New GLPrime.PlaceTheory
variable {ℓ k₀ N : ℕ} [Fact ℓ.Prime] {c : GQ}
  {f : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
theorem open_derived (hℓ : ℓ ≠ 2) (hf : OGP.Form N k₀ χ f)
    (T : Table ℓ c k₀ f) (hc : IsComplexConj c) (hn : ¬HolShift.HasCM f) :
    ∃ B, Contains T.ρ B := by
  let j := algebraMap ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])
  obtain ⟨U,hu⟩ := GLPrime.Projective.large hℓ hf T hc hn
    (GammaMatch.infinite_ratio hf T hc) j
  exact contains (fun _ ht => directions j U hu T.cont ht)
end GLPrime.Lie
end
end

-- Vander.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
lemma nat_unit (p n : ℕ) [Fact p.Prime] : ‖(n:ℚ_[p])‖ ≤ 1 := by
  simpa only [Int.cast_natCast] using (Padic.norm_int_le_one (p:=p) (n:ℤ))
lemma nat_lower (hn : 0 < n) (h : n ≤ p^B) : ‖((p : ℚ_[p]))‖^B ≤ ‖(n:ℚ_[p])‖ := by
  have h1 : p^multiplicity p n ≤ p^B :=
    (Nat.le_of_dvd hn (pow_multiplicity_dvd p n)).trans h
  have he := (pow_le_pow_iff_right₀ hp.out.one_lt).mp h1
  have hv : ‖(n:ℚ_[p])‖ = ‖((p : ℚ_[p]))‖^multiplicity p n := by
    rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn.ne'),
      Padic.valuation_natCast,Padic.norm_p,zpow_neg,zpow_natCast,inv_pow]
  rw [hv]
  exact pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le he
lemma smul_closed {U : Submodule ℤ_[p] W} {v : W} (hv : v ∈ U) (hx : ‖x‖ ≤ 1) :
    x • v ∈ U := by
  let z : ℤ_[p] := ⟨x,hx⟩
  change (algebraMap ℤ_[p] ℚ_[p] z) • v ∈ U
  rw [algebraMap_smul]
  exact U.smul_mem _ hv
lemma lower_scale {U : Submodule ℤ_[p] W} {v : W} (hv : x • v ∈ U) (hx : ‖y‖ ≤ ‖x‖) :
    y • v ∈ U := by
  by_cases h : x = 0
  · rw [h,norm_zero,norm_le_zero_iff] at hx
    rw [hx,zero_smul]
    exact U.zero_mem
  have hu : ‖y/x‖ ≤ 1 := by rw [norm_div];exact div_le_one_of_le₀ hx (norm_nonneg _)
  simpa only [smul_smul,div_mul_cancel₀ _ h] using smul_closed hv hu
def read {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (f : Fin n → V) (x : K) : V := ∑ j, x ^ j.val • f j
lemma recover (U : Submodule ℤ_[p] W) (z : Fin n → ℤ_[p]) (f : Fin n → W)
    (h : ∀ i, read f (z i : ℚ_[p]) ∈ U) (i : Fin n) :
    ((Matrix.vandermonde z).det : ℚ_[p]) • f i ∈ U := by
  let A := Matrix.vandermonde z
  have he : (∑ j, (A.adjugate i j : ℚ_[p]) • read f (z j : ℚ_[p])) ∈ U :=
    U.sum_mem (fun j _ => smul_closed (p:=p) (x:=(A.adjugate i j : ℚ_[p])) (h j) (by rw [← PadicInt.norm_def];apply PadicInt.norm_le_one))
  simp only [read,Finset.smul_sum,smul_smul,← PadicInt.coe_pow,← PadicInt.coe_mul] at he
  rw [Finset.sum_comm] at he
  simp only [← Finset.sum_smul,← PadicInt.coe_sum] at he
  change (∑ j, ((A.adjugate * A) i j : ℚ_[p]) • f j) ∈ U at he
  rw [Matrix.adjugate_mul] at he
  rw [sum_eq_single i] at he
  · simpa [A] using he
  · intro j _ hj
    simp [Matrix.one_apply,hj.symm]
  · simp
end GLPrime.Fiber
end
end

-- Vander.Precision
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
lemma norm_prod_lower (x : Fin n → ℤ_[p]) (s : Finset (Fin n))
    (h : ∀ i ∈ s, ‖((p : ℚ_[p]))‖^B ≤ ‖(x i:ℚ_[p])‖) :
    ‖((p : ℚ_[p]))‖^(B*n) ≤ ‖((∏ i ∈ s, x i:ℤ_[p]):ℚ_[p])‖ := by
  rw [← PadicInt.algebraMap_apply,map_prod,norm_prod]
  have hc : #s ≤ n := by simpa using card_le_univ s
  refine (pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le (Nat.mul_le_mul_left B hc)).trans ?_
  rw [pow_mul,← Finset.prod_const]
  exact prod_le_prod₀ (by intros;positivity) (fun i hi => h i hi)
lemma separate (z : Fin n → ℤ_[p])
    (h : ∀ i j, i < j → ‖((p : ℚ_[p]))‖^B ≤ ‖(z j : ℚ_[p]) - z i‖) :
    ‖((p : ℚ_[p]))‖^(B*n*n) ≤ ‖((Matrix.vandermonde z).det : ℚ_[p])‖ := by
  rw [Matrix.det_vandermonde]
  refine norm_prod_lower _ _ (fun i _ => norm_prod_lower _ _ (fun j hj => ?_))
  rw [PadicInt.coe_sub]
  exact h i j (mem_Ioi.mp hj)
lemma extract (U : Submodule ℤ_[p] W) (z : Fin n → ℤ_[p]) (f : Fin n → W)
    (hz : ∀ i j, i < j → ‖((p : ℚ_[p]))‖^B ≤ ‖(z j : ℚ_[p]) - z i‖)
    (h : ∀ i, read f (z i : ℚ_[p]) ∈ U) (i : Fin n) :
    ((p : ℚ_[p]))^(B*n*n) • f i ∈ U :=
  lower_scale (recover U z f h i) (by rw [norm_pow];exact separate z hz)
def fee (B m : ℕ) := (B+m)*(m+1)*(m+1)
lemma extract_disk (U : Submodule ℤ_[p] W) (f : Fin (m+1) → W)
    (h : ∀ x : ℚ_[p], ‖x‖ ≤ ‖((p : ℚ_[p]))‖^B → read f x ∈ U) (i : Fin (m+1)) :
    ((p : ℚ_[p]))^fee B m • f i ∈ U := by
  let z : Fin (m+1) → ℤ_[p] := fun i => (p:ℤ_[p])^B * (i.val:ℤ_[p])
  have he (i) : (z i : ℚ_[p]) = ((p : ℚ_[p]))^B * (i.val:ℚ_[p]) := by simp [z]
  apply extract (B:=B+m) U z f _ _ i
  · intro i j hj
    have hij : i.val < j.val := hj
    rw [he,he,← mul_sub,← Nat.cast_sub hij.le,norm_mul,norm_pow,pow_add]
    exact mul_le_mul_of_nonneg_left (nat_lower (by omega)
      ((show j.val - i.val ≤ m by omega).trans
        ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hp.out.two_le _)))) (by positivity)
  · intro i
    apply h
    rw [he,norm_mul,norm_pow]
    exact mul_le_of_le_one_right (by positivity) (nat_unit p _)
end GLPrime.Fiber
end
end

-- Unipotent.Edges
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {K : Type*} [Field K] {n m i j : ℕ} {x y z : K}
abbrev Mat (m : ℕ) (K : Type*) := Matrix (Fin (m+1)) (Fin (m+1)) K
def U (x : K) : M₂ K := !![1,x;0,1]
def D (x : K) : M₂ K := !![1,0;x,1]
open Polynomial
lemma Uij (x : K) (i j : Fin (m+1)) :
    act m (U x) i j = x^(i.val-j.val) * (i.val.choose j.val : K) := by
  simp [act,U,row,affine,coeff_X_add_C_pow]
lemma lin_pow (x : K) (i j : ℕ) :
    (affine x 1 ^ i).coeff j = x^j * (i.choose j : K) := by
  rw [affine,C_1,add_pow,← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,mul_pow,one_pow,mul_one,← C_eq_natCast,← C_pow,
    coeff_mul_C,coeff_C_mul]
  rw [Finset.sum_eq_single j,coeff_X_pow_self,mul_one]
  · intro a _ ha
    simp [coeff_X_pow,ha.symm]
  · simp only [not_lt,mem_range]
    intro he
    simp [Nat.choose_eq_zero_of_lt he]
lemma Dleft (x : K) (i : Fin (m+1)) :
    act m (D x) i (Fin.last m) = x^(m-i.val) := by
  change ((affine 1 (0:K)) ^ i.val * affine x 1 ^ (m-i.val)).coeff m = _
  rw [show affine 1 (0:K) = X by simp [affine]]
  have he := coeff_X_pow_mul (affine x 1 ^ (m-i.val)) i.val (m-i.val)
  rw [Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)] at he
  rw [he,lin_pow,Nat.choose_self,Nat.cast_one,mul_one]
lemma Dright (x : K) (i : Fin (m+1)) :
    act m (D x) 0 i = x^i.val * (m.choose i.val : K) := by
  change (affine 1 (0:K)^0 * affine x 1 ^ (m-0)).coeff i.val = _
  rw [pow_zero,one_mul,Nat.sub_zero,lin_pow]
def upperCoeff (m : ℕ) (K : Type*) [Field K] (k : Fin (m+1)) : Mat m K :=
  fun i j => if i.val-j.val = k.val then (i.val.choose j.val:K) else 0
lemma readU (x : K) (m : ℕ) :
    read (upperCoeff m K) x = act m (U x) := by
  ext i j
  let k : Fin (m+1) := ⟨i.val-j.val,by omega⟩
  simp only [read,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,upperCoeff,Uij]
  rw [sum_eq_single k]
  · simp [k]
  · intro a _ ha
    have he : i.val-j.val ≠ a.val := fun h => ha (Fin.ext h.symm)
    simp [he]
  · simp
lemma topU (m : ℕ) : upperCoeff m K (Fin.last m) =
    Matrix.single (Fin.last m) 0 (1:K) := by
  ext i j
  simp only [upperCoeff,Fin.val_last,Matrix.single_apply]
  by_cases h : i.val-j.val = m
  · have ha : i = Fin.last m := Fin.ext (by rw [Fin.val_last];omega)
    have hb : j = 0 := Fin.ext (by change j.val = 0;have := j.isLt;omega)
    simp [ha,hb]
  simp only [ite_eq_right h]
  split
  · rename_i he
    exact False.elim (h (by simp [← he.1,← he.2]))
  · rfl
end GLPrime.Fiber
end
end

-- Unipotent.Outer
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {K : Type*} [Field K] {n m i j : ℕ} {x y z : K}
def corner (m : ℕ) (K : Type*) [Field K] : Mat m K := Matrix.single (Fin.last m) 0 1
lemma outer (x y : K) (i j : Fin (m+1)) :
    (act m (D x) * corner m K * act m (D y)) i j =
      x^i.rev.val * (y^j.val * (m.choose j.val:K)) := by
  rw [mul_assoc,Matrix.mul_apply,Finset.sum_eq_single (Fin.last m)]
  · rw [corner,Matrix.single_mul_apply_same,one_mul,Dleft,Dright,Fin.val_rev]
    rw [show m+1-(i.val+1) = m-i.val by omega]
  · intro a _ ha
    simp [corner,ha]
  · simp
def fiberRow (y : K) (i : Fin (m+1)) : Mat m K :=
  fun a b => if i = a then y^b.val * (m.choose b.val:K) else 0
lemma readL (x y : K) (m : ℕ) :
    read (fun k : Fin (m+1) => fiberRow y k.rev) x =
      act m (D x) * corner m K * act m (D y) := by
  ext i j
  rw [outer]
  simp only [read,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,fiberRow]
  rw [sum_eq_single i.rev]
  · simp
  · intro a _ ha
    have h : a.rev ≠ i := fun e => ha (by rw [← e,Fin.rev_rev])
    simp [h]
  · simp
def fiberCell (i j : Fin (m+1)) : Mat m K :=
  (m.choose j.val:K) • Matrix.single i j (1:K)
lemma readR (y : K) (i : Fin (m+1)) :
    read (fiberCell i) y = fiberRow y i := by
  ext a b
  simp only [read,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,fiberRow,
    fiberCell,Matrix.single_apply]
  rw [sum_eq_single b]
  · by_cases h : i = a <;> simp [h]
  · intro j _ hj
    simp [hj]
  · simp
def cut (m : ℕ) (x y : K) (j : Fin (m+1)) :=
  act m (D x) * upperCoeff m K j * act m (D y)
lemma readMiddle (x y z : K) (m : ℕ) :
    read (cut m x y) z = act m (D x * U z * D y) := by
  rw [act_mul,act_mul,← readU]
  simp only [read,cut,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
end GLPrime.Fiber
end
end

-- Unipotent.Scales
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
variable {V : Submodule ℤ_[p] W} {φ : Mat m ℚ_[p] →ₗ[ℚ_[p]] W} {c : W}
omit [Module ℤ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W] in
lemma read_add (f : Fin (m+1) → W) (c : W) (x : ℚ_[p]) :
    read (fun i => f i + if i = 0 then c else 0) x = read f x + c := by
  simp [read,smul_add,Finset.sum_add_distrib,smul_ite]
lemma extract_last (f : Fin (m+1) → Mat m ℚ_[p]) (hm : 0 < m)
    (h : ∀ z : ℚ_[p], ‖z‖ ≤ ‖((p : ℚ_[p]))‖^B → φ (read f z) + c ∈ V) :
    ((p : ℚ_[p]))^fee B m • φ (f (Fin.last m)) ∈ V := by
  have hh (z : ℚ_[p]) (hz : ‖z‖ ≤ ‖((p : ℚ_[p]))‖^B) :
      read (fun i => φ (f i) + if i = 0 then c else 0) z ∈ V := by
    rw [read_add (fun i => φ (f i))]
    simpa only [read,map_sum,map_smul] using h z hz
  have hl : Fin.last m ≠ 0 := fun he => hm.ne (by simpa using congrArg Fin.val he.symm)
  simpa only [ite_eq_right hl,add_zero] using extract_disk V _ hh (Fin.last m)
lemma extract_more (f : Fin (m+1) → Mat m ℚ_[p])
    (h : ∀ z : ℚ_[p], ‖z‖ ≤ ‖((p : ℚ_[p]))‖^B → ((p : ℚ_[p]))^C • φ (read f z) ∈ V)
    (i : Fin (m+1)) : ((p : ℚ_[p]))^(fee B m + C) • φ (f i) ∈ V := by
  rw [pow_add,mul_smul]
  apply extract_disk V (fun i => ((p : ℚ_[p]))^C • φ (f i)) _ i
  intro z hz
  simpa only [read,map_sum,map_smul,Finset.smul_sum,smul_comm (((p : ℚ_[p]))^C)] using h z hz
lemma get_outer (hm : 0 < m) (x y : ℚ_[p])
    (h : ∀ z : ℚ_[p], ‖z‖ ≤ ‖((p : ℚ_[p]))‖^B → φ (act m (D x * U z * D y)) + c ∈ V) :
    ((p : ℚ_[p]))^fee B m • φ (act m (D x) * corner m ℚ_[p] * act m (D y)) ∈ V := by
  have he := extract_last (φ:=φ) (c:=c) (V:=V) (B:=B) (cut m x y) hm
    (fun z hz => by rw [readMiddle]; exact h z hz)
  simpa only [cut,topU,corner] using he
def precision (B m : ℕ) := fee B m + (fee B m + fee B m) + m
lemma all_matrices (hm : 0 < m)
    (h : ∀ x : ℚ_[p], ‖x‖ ≤ ‖((p : ℚ_[p]))‖^B → ∀ y : ℚ_[p], ‖y‖ ≤ ‖((p : ℚ_[p]))‖^B →
      ∀ z : ℚ_[p], ‖z‖ ≤ ‖((p : ℚ_[p]))‖^B → φ (act m (D x * U z * D y)) + c ∈ V)
    (i j : Fin (m+1)) : ((p : ℚ_[p]))^precision B m • φ (Matrix.single i j 1) ∈ V := by
  have hx (y : ℚ_[p]) (hy : ‖y‖ ≤ ‖((p : ℚ_[p]))‖^B) :
      ((p : ℚ_[p]))^(fee B m + fee B m) • φ (fiberRow y i) ∈ V := by
    have hu := extract_more (φ:=φ) (C:=fee B m) (V:=V) (B:=B)
      (fun k => fiberRow y k.rev)
      (fun x hx => by rw [readL]; exact get_outer hm x y (h x hx y hy)) i.rev
    rwa [Fin.rev_rev] at hu
  have hu := extract_more (φ:=φ) (C:=fee B m + fee B m) (V:=V) (B:=B)
    (fiberCell i) (fun y hy => by rw [readR];exact hx y hy) j
  rw [fiberCell,map_smul,smul_smul] at hu
  refine lower_scale hu ?_
  rw [norm_mul,norm_pow,norm_pow,precision,pow_add]
  exact mul_le_mul_of_nonneg_left (nat_lower (Nat.choose_pos (Nat.le_of_lt_succ j.isLt))
    ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_left hp.out.two_le _))) (by positivity)
end GLPrime.Fiber
end
end

-- Unipotent.Translate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
variable {V : Submodule ℤ_[p] W} {φ : Mat m ℚ_[p] →ₗ[ℚ_[p]] W} {c : W}
open scoped Matrix.Norms.Elementwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ρ : G →* M₂ ℚ_[p]} {g : G}
lemma onDiskU (hx : ‖x‖ ≤ ‖((p : ℚ_[p]))‖^B) : ‖U x - 1‖ ≤ ‖((p : ℚ_[p]))‖^B := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [U] <;> first | positivity | simpa using hx
lemma onDiskD (hx : ‖x‖ ≤ ‖((p : ℚ_[p]))‖^B) : ‖D x - 1‖ ≤ ‖((p : ℚ_[p]))‖^B := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [D] <;> first | positivity | simpa using hx
theorem get_cell (hc : Continuous ρ) (hB : Contains ρ B) (hm : 0 < m)
    (h : ∀ g ∈ (commutator G).topologicalClosure, φ (act m (ρ g)) + c ∈ V)
    (i j : Fin (m+1)) : ((p : ℚ_[p]))^precision B m • φ (Matrix.single i j 1) ∈ V := by
  apply all_matrices (c:=c) hm _ i j
  intro x hx y hy z hz
  obtain ⟨a,ha,he⟩ := hB.lift hc (onDiskD hx) (by simp [Matrix.det_fin_two,D])
  obtain ⟨b,hb,hf⟩ := hB.lift hc (onDiskD hy) (by simp [Matrix.det_fin_two,D])
  obtain ⟨d,hd,hh⟩ := hB.lift hc (onDiskU hz) (by simp [Matrix.det_fin_two,U])
  rw [← he,← hf,← hh,← map_mul,← map_mul]
  exact h _ (mul_mem (mul_mem ha hd) hb)
omit [CompactSpace G] in
lemma vanish {H : Type*} [CommMonoid H] [TopologicalSpace H] [T1Space H]
    {χ : G →* H} (hc : Continuous χ) (hg : g ∈ (commutator G).topologicalClosure) :
    χ g = 1 := by
  have he : IsClosed {x | χ x = 1} := isClosed_singleton.preimage hc
  exact he.closure_subset (closure_mono
    (fun x hx => congrArg Units.val (MonoidHom.mem_ker.mp
      (Group.Abelianization.commutator_le_ker χ.toHomUnits hx))) hg)
end GLPrime.Fiber
end
end

-- Augment.Cyclotomic
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open New GLPrime.PlaceTheory
variable {q k N r s : ℕ} [NeZero q] {g : GQ} {ρ : GQ →* M₂ ℚ_[p]}
def eps (p : ℕ) [Fact p.Prime] :=
  (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom.comp
    (Units.coeHom _ |>.comp (cyclotomicChar (Γ:=GQ) Ω p))
lemma eps_cont (p : ℕ) [Fact p.Prime] : Continuous (eps p) := by
  have hc := continuous_cyclotomicChar (Γ:=GQ) (K:=ℚ) (Ω:=Ω) p
  have he : Continuous fun g : GQ => (cyclotomicChar Ω p g).val := Units.continuous_val.comp hc
  exact continuous_subtype_val.comp he
lemma eps_unit (p : ℕ) [Fact p.Prime] (g : GQ) : ‖eps p g‖ ≤ 1 :=
  PadicInt.norm_le_one _
lemma eps_eq (h : ∀ i : ℕ, (Eich.cycl (p^i) g).val = (n:ZMod (p^i))) :
    eps p g = n := by
  have hu : (cyclotomicChar Ω p g).val = n := by
    apply PadicInt.ext_of_toZModPow.mp
    intro i
    rw [map_natCast]
    have hi := h i
    unfold Eich.cycl at hi
    rw [cyclotomicCharMod_prime_pow_eq] at hi
    exact hi
  change ((cyclotomicChar Ω p g).val : ℚ_[p]) = _
  rw [hu,PadicInt.coe_natCast]
lemma eps_prime [Fact n.Prime] (hg : Arithmetic n g) (hn : n ≠ p) :
    eps p g = n :=
  eps_eq (fun i => Eich.cycl_frob hg
    ((Nat.coprime_primes Fact.out hp.out).mpr hn |>.pow_right i))
lemma fixed_closed (q n : ℕ) [NeZero q] :
    IsClosed {g : GQ | (Eich.cycl q g).val = (n:ZMod q)} := by
  apply isClosed_of_closure_subset
  intro g hg
  obtain ⟨y,hy,he⟩ := ((mem_closure_iff_frequently.mp hg).and_eventually
    ((Eich.cycl_quiet q).at_point g)).exists
  change (Eich.cycl q g).val = _
  rw [← he]
  exact hy
lemma prescribe (hc : n.Coprime (p*q)) :
    ∃ g : GQ, (Eich.cycl q g).val = n ∧ eps p g = n := by
  let t := fun i : ℕ => {g : GQ | (Eich.cycl (q*p^i) g).val = n}
  have ht (i : ℕ) : t (i+1) ⊆ t i :=
    fun g hg => cyclotomicCharMod_eq_of_dvd (a:=n)
      (mul_dvd_mul_left _ (pow_dvd_pow p (Nat.le_succ i))) hg
  have he (i : ℕ) : (t i).Nonempty := by
    have hq := hc.of_dvd_right (dvd_mul_left q p)
    have hp' := hc.of_dvd_right (dvd_mul_right p q)
    obtain ⟨g,hg⟩ := cyclotomicCharMod_surjective (q*p^i)
      (ZMod.unitOfCoprime n (hq.mul_right (hp'.pow_right i)))
    exact ⟨g,congrArg Units.val hg⟩
  have hs (i : ℕ) : IsClosed (t i) := fixed_closed _ _
  obtain ⟨g,hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    t ht he (hs 0).isCompact hs
  have hv := Set.mem_iInter.mp hg
  refine ⟨g,cyclotomicCharMod_eq_of_dvd (a:=n) (dvd_mul_right q _) (hv 0),?_⟩
  exact eps_eq (fun i => cyclotomicCharMod_eq_of_dvd (a:=n) (dvd_mul_left _ q) (hv i))
lemma prescribe_kernel (p q : ℕ) [Fact p.Prime] [NeZero q] (j : ℕ) :
    ∃ g ∈ (Eich.cycl q).ker, eps p g = 1 + (p:ℚ_[p])*q*j := by
  have h : (1+p*q*j).Coprime (p*q) := by
    rw [mul_comm (p*q),Nat.coprime_add_mul_right_left];simp
  obtain ⟨g,hu,hg⟩ := prescribe h
  refine ⟨g,MonoidHom.mem_ker.mpr (Units.ext ?_),?_⟩
  · rw [hu];simp [ZMod.natCast_self]
  · rw [hg];push_cast;rfl
lemma quiet_derived (q : ℕ) [NeZero q] (hg : g ∈ (commutator GQ).topologicalClosure) :
    g ∈ (Eich.cycl q).ker := by
  have hs : IsClosed ((Eich.cycl q).ker : Set GQ) := by
    convert fixed_closed q 1 using 1
    ext x
    change Eich.cycl q x = 1 ↔ (Eich.cycl q x).val = (↑(1:ℕ):ZMod q)
    rw [Nat.cast_one]
    exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
  exact hs.closure_subset (closure_mono (Group.Abelianization.commutator_le_ker (Eich.cycl q)) hg)
end GLPrime.Fiber
end
end

-- Augment.Samples
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open New GLPrime.PlaceTheory
variable {q k N r s : ℕ} [NeZero q] {g : GQ} {ρ : GQ →* M₂ ℚ_[p]}
def sample (p q : ℕ) [Fact p.Prime] (i : ℕ) : ℤ_[p] :=
  1 + (p : ℤ_[p]) * q * i
lemma samples_separate (hq : q ≤ p^B) (i j : Fin (k+1)) (h : i < j) :
    ‖((p : ℚ_[p]))‖^(1+B+k) ≤
      ‖(sample p q j.val : ℚ_[p]) - (sample p q i.val : ℚ_[p])‖ := by
  have hij : i.val < j.val := h
  have he : (sample p q j.val : ℚ_[p]) - sample p q i.val =
      ((p : ℚ_[p]))*q*(↑(j.val-i.val):ℚ_[p]) := by
    rw [Nat.cast_sub hij.le]
    simp [sample,mul_sub]
  have h₁ : ‖((p : ℚ_[p]))‖^B ≤ ‖(q:ℚ_[p])‖ := nat_lower (NeZero.pos _) hq
  have h₂ : ‖((p : ℚ_[p]))‖^k ≤ ‖(↑(j.val-i.val):ℚ_[p])‖ :=
    nat_lower (by omega) ((show j.val-i.val ≤ k by omega).trans
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hp.out.two_le _)))
  rw [he,norm_mul,norm_mul,pow_add,pow_add,pow_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)) h₂
    (by positivity) (by positivity)
lemma recover_extra (V : Submodule ℤ_[p] W) (f : Fin (k+1) → W) (hq : q ≤ p^B)
    (h : ∀ g ∈ (Eich.cycl q).ker, ((p : ℚ_[p]))^s • read f (eps p g) ∈ V) (i : Fin (k+1)) :
    ((p : ℚ_[p]))^(fee (1+B) k + s) • f i ∈ V := by
  rw [pow_add,mul_smul]
  apply extract (B:=1+B+k) V (fun j => sample p q j.val) (fun i => ((p : ℚ_[p]))^s • f i)
    (samples_separate hq) _ i
  intro j
  obtain ⟨g,hg,he⟩ := prescribe_kernel p q j.val
  simpa only [read,he,sample,PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_one,
    PadicInt.coe_natCast,Finset.smul_sum,smul_comm (((p : ℚ_[p]))^s)] using h g hg
end GLPrime.Fiber
end
end

-- IntegralImage.Maximal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open scoped Matrix.Norms.Elementwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ρ : G →* M₂ ℚ_[p]} {g h u v : G}
def together (ρ : G →* M₂ ℚ_[p]) (u v : G) : M₂ ℚ_[p] :=
  !![ρ u 0 0,ρ v 0 0; ρ u 1 0,ρ v 1 0]
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
lemma together_trans (ρ : G →* M₂ ℚ_[p]) (g u v : G) :
    ρ g * together ρ u v = together ρ (g*u) (g*v) := by
  ext i j;fin_cases j <;> fin_cases i <;> simp [together,map_mul,Matrix.mul_apply,Fin.sum_univ_two]
lemma exists_nonzero (hc : Continuous ρ) (hB : Contains ρ B) :
    ∃ g, (together ρ 1 g).det ≠ 0 := by
  have hu : ‖D (((p : ℚ_[p]))^B) - 1‖ ≤ ‖((p : ℚ_[p]))‖^B := onDiskD (by rw [norm_pow])
  have hd : (D (((p : ℚ_[p]))^B)).det = 1 := by simp [D,Matrix.det_fin_two]
  obtain ⟨g,_,hg⟩ := hB.lift hc hu hd
  refine ⟨g,?_⟩
  have he : (together ρ 1 g).det = ((p : ℚ_[p]))^B := by simp [together,map_one,hg,D,Matrix.det_fin_two]
  rw [he]
  exact pow_ne_zero B (prime_ne p)
omit [IsTopologicalGroup G] [CompactSpace G] in
lemma det_cont (hc : Continuous ρ) :
    Continuous (fun z : G × G => ‖(together ρ z.1 z.2).det‖) := by
  have ha (i : Fin 2) : Continuous fun g : G => ρ g i 0 :=
    hc.matrix_elem i 0
  simp only [together,Matrix.det_fin_two]
  exact (((ha 0).comp continuous_fst |>.mul ((ha 1).comp continuous_snd)).sub
    ((ha 0).comp continuous_snd |>.mul ((ha 1).comp continuous_fst))).norm
lemma compact_best {T : Type*} [TopologicalSpace T] [CompactSpace T] {K : Type*}
    [NormedField K] (f : T → T → K) (u : T)
    (hc : Continuous fun z : T × T => ‖f z.1 z.2‖) (hu : ∃ v, f u v ≠ 0) :
    ∃ u v, f u v ≠ 0 ∧ ∀ a b, ‖f a b‖ ≤ ‖f u v‖ := by
  obtain ⟨v,hv⟩ := hu
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set (T × T)).Nonempty from ⟨(u,v),Set.mem_univ _⟩) hc.continuousOn
  refine ⟨z.1,z.2,norm_pos_iff.mp ?_,fun a b => hz (Set.mem_univ (a,b))⟩
  exact (norm_pos_iff.mpr hv).trans_le (hz (Set.mem_univ (u,v)))
lemma max_translates (hc : Continuous ρ) (hB : Contains ρ B) :
    ∃ u v : G, (together ρ u v).det ≠ 0 ∧
      ∀ g h, ‖(together ρ g h).det‖ ≤ ‖(together ρ u v).det‖ := by
  exact compact_best (fun u v => (together ρ u v).det) 1 (det_cont hc) (exists_nonzero hc hB)
omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
lemma replacement (ρ : G →* M₂ ℚ_[p]) (u v g h : G) (i j : Fin 2) :
    ∃ a b, ((together ρ u v).adjugate * together ρ g h) i j = (together ρ a b).det := by
  fin_cases i <;> fin_cases j
  · exact ⟨g,v,by simp [together,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two];ring⟩
  · exact ⟨h,v,by simp [together,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two];ring⟩
  · exact ⟨u,g,by simp [together,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two];ring⟩
  · exact ⟨u,h,by simp [together,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two];ring⟩
lemma adj_unit (U : (M₂ ℚ_[p])ˣ) :
    U.val.det • (U⁻¹).val = U.val.adjugate := by
  rw [← one_mul (U⁻¹).val,← smul_mul_assoc,← Matrix.adjugate_mul,mul_assoc,Units.mul_inv,mul_one]
end GLPrime.Fiber
end
end

-- IntegralImage.Change
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open scoped Matrix.Norms.Elementwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ρ : G →* M₂ ℚ_[p]} {g h u v : G}
omit [TopologicalSpace G] [CompactSpace G] [IsTopologicalGroup G] in
lemma change_bound (hu : (together ρ u v).det ≠ 0)
    (hv : ∀ g h, ‖(together ρ g h).det‖ ≤ ‖(together ρ u v).det‖)
    (U : (M₂ ℚ_[p])ˣ) (hU : U.val = together ρ u v) (g : G) :
    ‖(U⁻¹).val * ρ g * U.val‖ ≤ 1 := by
  rw [Matrix.norm_le_iff zero_le_one]
  intro i j
  obtain ⟨a,b,he⟩ := replacement ρ u v (g*u) (g*v) i j
  have h0 : 0 < ‖U.val.det‖ := norm_pos_iff.mpr (by rwa [hU])
  apply (mul_le_mul_iff_of_pos_left h0).mp
  rw [mul_one,← norm_mul,← smul_eq_mul,← Matrix.smul_apply,
    ← smul_mul_assoc,← smul_mul_assoc,adj_unit,hU,mul_assoc,together_trans,he]
  exact hv a b
theorem integral_model (hc : Continuous ρ) (hB : Contains ρ B) :
    ∃ U : (M₂ ℚ_[p])ˣ, ∀ g, ‖transport ρ (RingHom.id _) U g‖ ≤ 1 := by
  obtain ⟨u,v,hu,hv⟩ := max_translates hc hB
  have he : IsUnit (together ρ u v) := by
    rwa [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  exact ⟨he.unit,change_bound hu hv _ he.unit_spec⟩
open New GLPrime.PlaceTheory
variable {k N : ℕ} {c : GQ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
def newBasis (T : Table p c k a) (U : (M₂ ℚ_[p])ˣ) : Table p c k a where
  E := T.E
  arch := T.arch
  localMap := T.localMap
  ρ := transport T.ρ (RingHom.id _) U
  cont := (continuous_const.mul T.cont).mul continuous_const
  odd := by rw [transport_det,T.odd];rfl
  primes := by
    filter_upwards [T.primes] with n h hi
    obtain ⟨h₁,h₂⟩ := h
    constructor
    · intro A hv i hm
      change (U⁻¹).val * T.ρ i * U.val = _
      rw [h₁ A hv i hm,mul_one,Units.inv_mul]
    intro m
    obtain ⟨u,hu,he,hg,hj⟩ := h₂ m
    refine ⟨u,hu,he,fun g hv => ?_,hj⟩
    rw [character,transport_trace,transport_det]
    exact hg g hv
theorem integral_table (h2 : p ≠ 2) (hf : OGP.Form N k χ a)
    (T : Table p c k a) (hc : IsComplexConj c) (hn : ¬HolShift.HasCM a) :
    ∃ (T : Table p c k a) (B : ℕ), (∀ g, ‖T.ρ g‖ ≤ 1) ∧ Contains T.ρ B := by
  obtain ⟨_,hB⟩ := open_derived h2 hf T hc hn
  obtain ⟨U,hu⟩ := integral_model T.cont hB
  obtain ⟨B,hh⟩ := open_derived h2 hf (newBasis T U) hc hn
  refine ⟨newBasis T U,B,?_,hh⟩
  exact hu
end GLPrime.Fiber
end
end

-- IntegralImage.Distance
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open scoped Matrix.Norms.Elementwise
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ρ : G →* M₂ ℚ_[p]} {g h u v : G}
variable {t : ℝ} {a b c d : ℚ_[p]} {A A' : M₂ ℚ_[p]}
structure Paired (t : ℝ) (a b : ℚ_[p]) : Prop where
  left : ‖a‖ ≤ 1
  right : ‖b‖ ≤ 1
  diff : ‖a-b‖ ≤ t
lemma pair_refl (ht : 0 ≤ t) (h : ‖a‖ ≤ 1) : Paired t a a :=
  ⟨h,h,by simpa using ht⟩
lemma Paired.add (h : Paired t a b) (k : Paired t c d) : Paired t (a+c) (b+d) := by
  refine ⟨(Padic.nonarchimedean _ _).trans (max_le h.left k.left),
    (Padic.nonarchimedean _ _).trans (max_le h.right k.right),?_⟩
  rw [show a+c-(b+d) = a-b+(c-d) by ring]
  exact (Padic.nonarchimedean _ _).trans (max_le h.diff k.diff)
lemma pair_mul {u v s : ℝ} (h : u ≤ 1) (h₀ : 0 ≤ v) (k : v ≤ s) : u*v ≤ s :=
  (mul_le_of_le_one_left h₀ h).trans k
lemma Paired.mul (h : Paired t a b) (k : Paired t c d) : Paired t (a*c) (b*d) := by
  refine ⟨by rw [norm_mul];exact pair_mul h.left (norm_nonneg _) k.left,
    by rw [norm_mul];exact pair_mul h.right (norm_nonneg _) k.right,?_⟩
  rw [show a*c-b*d = a*(c-d)+d*(a-b) by ring]
  refine (Padic.nonarchimedean _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
  · exact pair_mul h.left (norm_nonneg _) k.diff
  · exact pair_mul k.right (norm_nonneg _) h.diff
lemma Paired.pow (h : Paired t a b) (j : ℕ) : Paired t (a^j) (b^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero];exact pair_refl ((norm_nonneg _).trans h.diff) (le_of_eq norm_one)
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h
open Polynomial
lemma affine_pair {P Q : ℚ_[p][X]} (ha : Paired t a b) (hc : Paired t c d)
    (h : ∀ i, Paired t (P.coeff i) (Q.coeff i)) (i : ℕ) :
    Paired t ((affine a c * P).coeff i) ((affine b d * Q).coeff i) := by
  cases i with
  | zero => rw [aff_zero,aff_zero];exact hc.mul (h _)
  | succ i => rw [aff_next,aff_next];exact (ha.mul (h _)).add (hc.mul (h _))
lemma row_pair (h : ∀ i j, Paired t (A i j) (A' i j)) (a b i : ℕ) :
    Paired t ((row A a b).coeff i) ((row A' a b).coeff i) := by
  induction a generalizing i with
  | zero =>
    induction b generalizing i with
    | zero =>
      have ht : 0 ≤ t := (norm_nonneg _).trans (h 0 0).diff
      apply pair_refl ht
      simp only [row,pow_zero,one_mul,coeff_one]
      split <;> simp
    | succ b ih => rw [inc_right,inc_right];exact affine_pair (h 1 0) (h 1 1) ih i
  | succ a ih => rw [inc_left,inc_left];exact affine_pair (h 0 0) (h 0 1) ih i
lemma act_pair (h : ∀ i j, Paired t (A i j) (A' i j)) (i j : Fin (m+1)) :
    Paired t (act m A i j) (act m A' i j) :=
  row_pair h _ _ _
lemma act_integral (h : ‖A‖ ≤ 1) (i j : Fin (m+1)) : ‖act m A i j‖ ≤ 1 :=
  (act_pair (fun _ _ => pair_refl (le_refl 0) (entry_bound h _ _)) i j).left
end GLPrime.Fiber
end
end

-- Frame.Generate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open New GLPrime.PlaceTheory
variable {q k N r s : ℕ} [NeZero q] {g : GQ} {ρ : GQ →* M₂ ℚ_[p]}
open scoped Matrix.Norms.Elementwise
variable {V : Submodule ℤ_[p] W} {φ : Mat m ℚ_[p] →ₗ[ℚ_[p]] W} {f : Fin (k+1) → W}
def rich (ρ : GQ →* M₂ ℚ_[p]) (B : ℕ) :=
  Continuous ρ ∧ Contains ρ B ∧ ∀ g, ‖ρ g‖ ≤ 1
def Equation (ρ : GQ →* M₂ ℚ_[p]) (q : ℕ) [NeZero q]
    (φ : Mat m ℚ_[p] →ₗ[ℚ_[p]] W) (f : Fin (k+1) → W) (V : Submodule ℤ_[p] W) :=
  ∀ g ∈ (Eich.cycl q).ker, φ (act m (ρ g)) + read f (eps p g) ∈ V
lemma Equation.matrix (h : Equation ρ q φ f V) (hr : rich ρ B) (hm : 0 < m)
    (i j : Fin (m+1)) : ((p : ℚ_[p]))^precision B m • φ (Matrix.single i j 1) ∈ V := by
  refine get_cell (c:=read f (1:ℚ_[p])) hr.1 hr.2.1 hm ?_ i j
  intro g hg
  simpa only [vanish (eps_cont p) hg] using h g (quiet_derived q hg)
lemma all_units (h : ∀ i j : Fin (m+1), ((p : ℚ_[p]))^s • φ (Matrix.single i j 1) ∈ V)
    {M : Mat m ℚ_[p]} (hc : ∀ i j, ‖M i j‖ ≤ 1) : ((p : ℚ_[p]))^s • φ M ∈ V := by
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum,Finset.smul_sum]
  refine V.sum_mem (fun i _ => V.sum_mem (fun j _ => ?_))
  have ht := smul_closed (h i j) (hc i j)
  rwa [smul_comm,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one] at ht
lemma Equation.extra (h : Equation ρ q φ f V) (hr : rich ρ B) (hm : 0 < m)
    (hq : q ≤ p^C) (j : Fin (k+1)) :
    ((p : ℚ_[p]))^(fee (1+C) k + precision B m) • f j ∈ V := by
  refine recover_extra V f hq (fun g hg => ?_) j
  have he := smul_closed (h g hg) (show ‖((p : ℚ_[p]))^precision B m‖ ≤ 1 by rw [norm_pow];apply monorad)
  rw [smul_add] at he
  exact (V.add_mem_iff_right (all_units (h.matrix hr hm) (act_integral (hr.2.2 g)))).mp he
def loss (B C m k : ℕ) := fee (1+C) k + precision B m
theorem Equation.generate (h : Equation ρ q φ f V) (hr : rich ρ B) (hm : 0 < m)
    (hq : q ≤ p^C) : (∀ i j, ((p : ℚ_[p]))^loss B C m k • φ (Matrix.single i j 1) ∈ V) ∧
      ∀ j, ((p : ℚ_[p]))^loss B C m k • f j ∈ V := by
  refine ⟨fun i j => ?_,h.extra hr hm hq⟩
  rw [loss,pow_add,mul_smul]
  exact smul_closed (h.matrix hr hm i j) (by rw [norm_pow];apply monorad)
end GLPrime.Fiber
end
end

-- Frame.Minors
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℚ_[p]}
  {S : Set (ι → ℚ_[p])} {R : ℝ}
lemma row_ineq (M : Matrix ι ι ℚ_[p]) (i : ι) (hr : 0 ≤ R)
    (h : ∀ a ∈ S, ‖(M.updateRow i a).det‖ ≤ R)
    {b : ι → ℚ_[p]} (hb : b ∈ Submodule.span ℤ_[p] S) :
    ‖(M.updateRow i b).det‖ ≤ R := by
  induction hb using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero =>
    have he := M.det_updateRow_smul i (0:ℚ_[p]) (0:ι → ℚ_[p])
    rw [zero_smul,zero_mul] at he
    rwa [he,norm_zero]
  | add x y _ _ hx hy =>
    rw [Matrix.det_updateRow_add]
    exact (Padic.nonarchimedean _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [← IsScalarTower.algebraMap_smul ℚ_[p],Matrix.det_updateRow_smul,norm_mul]
    exact pair_mul (PadicInt.norm_le_one c) (norm_nonneg _) hx
lemma all_rows (hr : 0 ≤ R) (h : ∀ A : Matrix ι ι ℚ_[p], (∀ i, A i ∈ S) → ‖A.det‖ ≤ R)
    (s : Finset ι) (M : Matrix ι ι ℚ_[p]) (hs : ∀ i ∈ s, M i ∈ Submodule.span ℤ_[p] S)
    (hu : ∀ i ∉ s, M i ∈ S) : ‖M.det‖ ≤ R := by
  induction s using Finset.induction_on generalizing M with
  | empty => exact h _ (fun i => hu i (notMem_empty _))
  | @insert a s ha ih =>
    have hc (x : ι → ℚ_[p]) (hx : x ∈ S) : ‖(M.updateRow a x).det‖ ≤ R := by
      apply ih
      · intro i hi
        rw [Matrix.updateRow_ne (ne_of_mem_of_not_mem hi ha)]
        exact hs i (mem_insert_of_mem hi)
      intro i hi
      by_cases he : i = a
      · subst i
        rwa [Matrix.updateRow_self]
      rw [Matrix.updateRow_ne he]
      exact hu i (by simp [he,hi])
    simpa using row_ineq M a hr hc (hs a (mem_insert_self _ _))
def Thick (S : Set (ι → ℚ_[p])) (n : ℕ) :=
  ∀ i : ι, ((p : ℚ_[p]))^n • Pi.single i (1:ℚ_[p]) ∈ Submodule.span ℤ_[p] S
lemma Thick.minor (hs : Thick S n) (hr : 0 ≤ R)
    (h : ∀ A : Matrix ι ι ℚ_[p], (∀ i, A i ∈ S) → ‖A.det‖ ≤ R) :
    ‖((p : ℚ_[p]))‖^(n * Fintype.card ι) ≤ R := by
  have hu := all_rows hr h univ (((p : ℚ_[p]))^n • (1 : Matrix ι ι ℚ_[p])) (by
    intro i _
    convert hs i using 1
    ext j
    simp [Matrix.one_apply,Pi.single_apply,eq_comm]) (by simp)
  rwa [Matrix.det_smul,Matrix.det_one,mul_one,norm_pow,norm_pow,← pow_mul] at hu
end GLPrime.Fiber
end
end

-- Frame.Optimal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℚ_[p]}
  {S : Set (ι → ℚ_[p])} {R : ℝ}
structure Frame (S : Set (ι → ℚ_[p])) (d : ℕ) (A : Matrix ι ι ℚ_[p]) : Prop where
  rows : ∀ i, A i ∈ S
  nonzero : A.det ≠ 0
  lower : ‖((p : ℚ_[p]))‖^d ≤ ‖A.det‖
  maximal : ∀ B : Matrix ι ι ℚ_[p], (∀ i, B i ∈ S) → ‖B.det‖ ≤ ‖A.det‖
variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [Nonempty Z]
theorem optimal {f : Z → ι → ℚ_[p]} (hf : ∀ i, Continuous fun z => f z i)
    (h : Thick (Set.range f) n) :
    ∃ u : ι → Z, Frame (Set.range f) (n*Fintype.card ι) (Matrix.of fun i => f (u i)) := by
  let A := fun (u : ι → Z) => Matrix.of fun i => f (u i)
  have hc : Continuous A :=
    continuous_matrix (fun i j => (hf j).comp (continuous_apply i))
  obtain ⟨u,_,hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.matrix_det.norm.continuousOn
  have hm (B : Matrix ι ι ℚ_[p]) (hb : ∀ i, B i ∈ Set.range f) : ‖B.det‖ ≤ ‖(A u).det‖ := by
    choose v hv using hb
    have he : A v = B := Matrix.ext fun i j => congrFun (hv i) j
    rw [← he]
    exact hu (Set.mem_univ v)
  have hl := h.minor (norm_nonneg _) hm
  have hp' := norm_pos_iff.mpr (prime_ne p)
  exact ⟨u,fun i => ⟨u i,rfl⟩,norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hl),hl,hm⟩
lemma Frame.update (h : Frame S n M) (i : ι) {a : ι → ℚ_[p]}
    (ha : a ∈ Submodule.span ℤ_[p] S) : ‖(M.updateRow i a).det‖ ≤ ‖M.det‖ := by
  apply row_ineq M i (norm_nonneg _) _ ha
  intro v hv
  apply h.maximal
  intro j
  by_cases he : j = i
  · subst j
    rwa [Matrix.updateRow_self]
  rw [Matrix.updateRow_ne he]
  exact h.rows j
def coordinate (M : Matrix ι ι ℚ_[p]) (a : ι → ℚ_[p]) (i : ι) :=
  (M.updateRow i a).det / M.det
lemma Frame.integral (h : Frame S n M) {a : ι → ℚ_[p]} (ha : a ∈ Submodule.span ℤ_[p] S)
    (i : ι) : ‖coordinate M a i‖ ≤ 1 := by
  rw [coordinate,norm_div]
  exact div_le_one_of_le₀ (h.update i ha) (norm_nonneg _)
lemma Frame.column (h : Frame S n M) (i j : ι) :
    coordinate M (M i) j = if j = i then 1 else 0 := by
  by_cases he : j = i
  · subst j
    simp [coordinate,h.nonzero]
  rw [coordinate,Matrix.det_updateRow_eq_zero (Ne.symm he),zero_div,ite_eq_right he]
end GLPrime.Fiber
end
end

-- Frame.Coordinates
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℚ_[p]}
  {S : Set (ι → ℚ_[p])} {R : ℝ}
variable {a b : ι → ℚ_[p]} {j k : ℕ}
lemma Frame.expand (h : Frame S n M) (a : ι → ℚ_[p]) :
    a = ∑ i : ι, coordinate M a i • M i := by
  let b := Matrix.vecMul a M⁻¹
  have he : ∑ i, b i • M i = a := by
    rw [← Matrix.vecMul_eq_sum]
    unfold b
    rw [Matrix.vecMul_vecMul,M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr h.nonzero),Matrix.vecMul_one]
  have hh : coordinate M a = b := by
    ext i
    rw [coordinate,← he,Matrix.det_updateRow_sum,smul_eq_mul,mul_div_cancel_right₀ _ h.nonzero]
  rw [hh,he]
lemma coord_add (M : Matrix ι ι ℚ_[p]) (a b : ι → ℚ_[p]) (i : ι) :
    coordinate M (a+b) i = coordinate M a i + coordinate M b i := by
  rw [coordinate,coordinate,coordinate,Matrix.det_updateRow_add,add_div]
lemma coord_smul (M : Matrix ι ι ℚ_[p]) (a : ι → ℚ_[p]) (x : ℚ_[p]) (i : ι) :
    coordinate M (x • a) i = x * coordinate M a i := by
  rw [coordinate,coordinate,Matrix.det_updateRow_smul,mul_div_assoc]
lemma Thick.small (h : Thick S n) (ha : ∀ i, ‖a i‖ ≤ ‖((p : ℚ_[p]))‖^n) :
    a ∈ Submodule.span ℤ_[p] S := by
  classical
  have he : a = ∑ i, a i • (Pi.single i (1:ℚ_[p]) : ι → ℚ_[p]) := by
    funext j
    simp [← Pi.single_smul,Finset.sum_apply,Finset.sum_pi_single]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => lower_scale (h i) (by rw [norm_pow];exact ha i)
lemma Frame.digits (h : Frame S n M) (ht : Thick S j)
    (ha : ∀ i, ‖a i-b i‖ ≤ ‖((p : ℚ_[p]))‖^(k+j)) (i : ι) :
    ‖coordinate M a i - coordinate M b i‖ ≤ ‖((p : ℚ_[p]))‖^k := by
  have hp' := norm_pos_iff.mpr (prime_ne p)
  have hu : (((p : ℚ_[p]))^k)⁻¹ • (a-b) ∈ Submodule.span ℤ_[p] S := by
    apply ht.small
    intro l
    rw [Pi.smul_apply,Pi.sub_apply,norm_smul,norm_inv,norm_pow,inv_mul_le_iff₀ (by positivity),
      ← pow_add]
    exact ha l
  have he := h.integral hu i
  rw [coord_smul,norm_mul,norm_inv,norm_pow,inv_mul_le_iff₀ (by positivity),mul_one] at he
  rwa [← sub_add_cancel a b,coord_add,add_sub_cancel_right]
end GLPrime.Fiber
end
end

-- Readout.Flatten
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open New GLPrime.PlaceTheory
variable {q k N r s : ℕ} [NeZero q] {g : GQ} {ρ : GQ →* M₂ ℚ_[p]}
open scoped Matrix.Norms.Elementwise
variable {V : Submodule ℤ_[p] W} {φ : Mat m ℚ_[p] →ₗ[ℚ_[p]] W} {f : Fin (k+1) → W}
variable {γ : GQ}
abbrev Ix (m : ℕ) := Fin (m+1) × Fin (m+1)
abbrev Ext (m k : ℕ) := Ix m ⊕ Fin (k+1)
def rows (m : ℕ) (ρ : GQ →* M₂ ℚ_[p]) (g : GQ) (ij : Ix m) :=
  act m (ρ g) ij.2 ij.1
def cols (m k : ℕ) (ρ : GQ →* M₂ ℚ_[p]) (g : GQ) : Ext m k → ℚ_[p] :=
  Sum.elim (fun ij => act m (ρ g) ij.1 ij.2) (fun j => (eps p g)^j.val)
def stack (p m k : ℕ) [Fact p.Prime] : Mat m ℚ_[p] →ₗ[ℚ_[p]] (Ext m k → ℚ_[p]) where
  toFun a := Sum.elim (fun ij => a ij.1 ij.2) (fun _ => 0)
  map_add' a b := by ext i;cases i <;> simp
  map_smul' c a := by ext i;cases i <;> simp
lemma stack_cell (p k : ℕ) [Fact p.Prime] (i j : Fin (m+1)) :
    stack p m k (Matrix.single i j 1) =
      Pi.single (Sum.inl (i,j)) (1:ℚ_[p]) := by
  ext a
  cases a with
  | inl b => rcases b with ⟨l,n⟩;simp [stack,Pi.single_apply,Matrix.single_apply,eq_comm]
  | inr b => simp [stack]
lemma stack_cols (ρ : GQ →* M₂ ℚ_[p]) (m k : ℕ) (g : GQ) :
    stack p m k (act m (ρ g)) +
      read (fun i => Pi.single (Sum.inr i) (1:ℚ_[p])) (eps p g) =
    cols m k ρ g := by
  ext i
  cases i with
  | inl x => simp [stack,read,cols]
  | inr j => simp [stack,read,cols,Pi.single_apply]
abbrev Kernel (q : ℕ) [NeZero q] := (Eich.cycl q).ker
def sources (m k q : ℕ) [NeZero q] (ρ : GQ →* M₂ ℚ_[p]) :=
  fun g : Kernel q => cols m k ρ g
lemma cols_thick (hr : rich ρ B) (hm : 0 < m) (hq : q ≤ p^C) (k : ℕ) :
    Thick (Set.range (sources m k q ρ)) (loss B C m k) := by
  let L := Submodule.span ℤ_[p] (Set.range (sources m k q ρ))
  have he : Equation ρ q (stack p m k) (fun i => Pi.single (Sum.inr i) (1:ℚ_[p])) L := by
    intro g hg
    rw [stack_cols]
    exact Submodule.subset_span ⟨⟨g,hg⟩,rfl⟩
  obtain ⟨h₁,h₂⟩ := he.generate hr hm hq
  rintro (⟨i,j⟩ | j)
  · rw [← stack_cell]
    exact h₁ i j
  · exact h₂ j
end GLPrime.Fiber
end
end

-- Readout.Sink
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open New GLPrime.PlaceTheory
variable {q k N r s : ℕ} [NeZero q] {g : GQ} {ρ : GQ →* M₂ ℚ_[p]}
open scoped Matrix.Norms.Elementwise
variable {V : Submodule ℤ_[p] W} {φ : Mat m ℚ_[p] →ₗ[ℚ_[p]] W} {f : Fin (k+1) → W}
variable {γ : GQ}
def reverse (p m : ℕ) [Fact p.Prime] : Mat m ℚ_[p] →ₗ[ℚ_[p]] (Ix m → ℚ_[p]) where
  toFun a := fun ij => a ij.2 ij.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma reverse_cell (p : ℕ) [Fact p.Prime] (i j : Fin (m+1)) :
    reverse p m (Matrix.single j i 1) = Pi.single (i,j) (1:ℚ_[p]) := by
  ext a
  rcases a with ⟨l,n⟩
  change Matrix.single j i (1:ℚ_[p]) n l = _
  simp [Pi.single_apply,Matrix.single_apply,eq_comm,and_comm]
lemma rows_thick (hr : rich ρ B) (hm : 0 < m) :
    Thick (Set.range (rows m ρ)) (precision B m) := by
  rintro ⟨i,j⟩
  rw [← reverse_cell]
  refine get_cell (c:=0) hr.1 hr.2.1 hm ?_ j i
  intro g _
  rw [add_zero]
  exact Submodule.subset_span ⟨g,rfl⟩
lemma trace_pair (ρ : GQ →* M₂ ℚ_[p]) (g h : GQ) (m k : ℕ) :
    (∑ ij, cols m k ρ g (Sum.inl ij) * rows m ρ h ij) = character ρ m (g*h) := by
  rw [character,← Harmonic.trace,map_mul,act_mul,Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,rows,cols,Sum.elim_inl]
end GLPrime.Fiber
end
end

-- Readout.Choose
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open New GLPrime.PlaceTheory
variable {q k N r s : ℕ} [NeZero q] {g : GQ} {ρ : GQ →* M₂ ℚ_[p]}
open scoped Matrix.Norms.Elementwise
variable {V : Submodule ℤ_[p] W} {φ : Mat m ℚ_[p] →ₗ[ℚ_[p]] W} {f : Fin (k+1) → W}
variable {γ : GQ}
lemma act_cont (hr : rich ρ B) (i j : Fin (m+1)) :
    Continuous fun g => act m (ρ g) i j := by
  refine continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp (hr.1.tendsto g) ε hε] with a ha
  rw [dist_eq_norm] at ha ⊢
  have ht (x y : Fin 2) : Paired ‖ρ a-ρ g‖ (ρ a x y) (ρ g x y) :=
    ⟨entry_bound (hr.2.2 _) _ _,entry_bound (hr.2.2 _) _ _,Matrix.norm_apply_le_norm (ρ a-ρ g)⟩
  exact (act_pair ht i j).diff.trans_lt ha
lemma kernel_compact (q : ℕ) [NeZero q] : CompactSpace (Kernel q) := by
  have hs : IsClosed ((Kernel q) : Set GQ) := by
    convert fixed_closed q 1 using 1
    ext x
    change Eich.cycl q x = 1 ↔ (Eich.cycl q x).val = (↑(1:ℕ):ZMod q)
    rw [Nat.cast_one]
    exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
  exact isCompact_iff_compactSpace.mp hs.isCompact
def dim (m k : ℕ) := (m+1)^2+(k+1)
theorem source_basis (hr : rich ρ B) (hm : 0 < m) (hq : q ≤ p^C) (k : ℕ) :
    ∃ u : Ext m k → Kernel q, Frame (Set.range (sources m k q ρ))
      (loss B C m k * dim m k) (Matrix.of fun i => sources m k q ρ (u i)) := by
  let : CompactSpace (Kernel q) := kernel_compact q
  have he : dim m k = Fintype.card (Ext m k) := by
    simp [dim,Ext,Ix,sq]
  rw [he]
  refine optimal ?_ (cols_thick hr hm hq k)
  rintro (⟨i,j⟩ | j)
  · exact (act_cont hr i j).comp continuous_subtype_val
  exact ((eps_cont p).pow j.val).comp continuous_subtype_val
theorem sink_basis (hr : rich ρ B) (hm : 0 < m) :
    ∃ u : Ix m → GQ, Frame (Set.range (rows m ρ))
      (precision B m * (m+1)^2) (Matrix.of fun i => rows m ρ (u i)) := by
  rw [show (m+1)^2 = Fintype.card (Ix m) by simp [Ix,sq]]
  exact optimal (fun i => act_cont hr i.2 i.1) (rows_thick hr hm)
end GLPrime.Fiber
end
end

end DeltaShadowAngles
