import Mathlib

noncomputable section
namespace Apt
abbrev Mat (F : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) F
variable {F : Type*} [NontriviallyNormedField F] {n : ℕ}
def co (A : (Mat F n)ˣ) (w : Fin n → ℤ) (s : F) :=
   (A : Mat F n) * Matrix.diagonal (fun i => s ^ w i) * (↑A⁻¹ : Mat F n)
def fil (A : (Mat F n)ˣ) (w : Fin n → ℤ) (k : ℤ) :=
   Submodule.span F {x : Fin n → F | ∃ i, k ≤ w i ∧ x = fun j => (A : Mat F n) j i}
end Apt
end
open Filter Topology

private theorem aptPowBound {F : Type*} [NontriviallyNormedField F] {π : F}
    (hπ : 0 < ‖π‖) (hπ1 : ‖π‖ < 1) (a b : ℕ → ℤ)
    {f g : ℕ → F} {x y : F} (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y))
    (hx : x ≠ 0) (he : ∀ k, f k * π ^ b k = π ^ a k * g k) :
    ∃ N : ℤ, ∀ᶠ k in atTop, a k - b k ≤ N := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hπ.le hπ1).mul_const ‖y‖
  rw [zero_mul] at hlim
  obtain ⟨N, hN⟩ := (hlim.eventually_lt_const (norm_pos_iff.mpr hx)).exists
  refine ⟨N, ?_⟩
  have hi := (hg.norm.const_mul (‖π‖ ^ N)).eventually_lt hf.norm hN
  filter_upwards [hi] with k hk
  by_contra! h
  have hu := zpow_le_zpow_right_of_le_one₀ hπ hπ1.le h.le
  rw [zpow_natCast] at hu
  have eq : f k = π ^ (a k - b k) * g k := by
    rw [zpow_sub₀ (norm_pos_iff.mp hπ), div_mul_eq_mul_div, eq_div_iff
      (zpow_ne_zero _ (norm_pos_iff.mp hπ))]
    exact he k
  change ‖π‖ ^ N * ‖g k‖ < ‖f k‖ at hk
  rw [eq, norm_mul, norm_zpow] at hk
  exact hk.not_ge (mul_le_mul_of_nonneg_right hu (norm_nonneg _))

namespace Apt
open Filter Topology Finset Matrix
variable {F : Type*} [NontriviallyNormedField F] {n : ℕ}

theorem chooseEntries (A : (Mat F n)ˣ) : ∃ e : Equiv.Perm (Fin n),
    ∀ i, A.val (e i) i ≠ 0 := by
  have nz := ((Matrix.isUnit_iff_isUnit_det A.val).mp A.isUnit).ne_zero
  rw [Matrix.det_apply'] at nz
  obtain ⟨e,_,hn⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact ⟨e,fun i => prod_ne_zero_iff.mp (right_ne_zero_of_mul hn) i (mem_univ _)⟩

theorem compareDegrees {π : F} (hp : 0 < ‖π‖) (hp1 : ‖π‖ < 1)
    (w : Fin n → ℤ) (σ : ℕ → ℕ) (rise : StrictMono σ) (positive : ∀ k, 0 < σ k)
    (T : ℕ → Fin n → ℤ) (L R : ℕ → Mat F n) (U W : (Mat F n)ˣ)
    (hL : Tendsto L atTop (𝓝 U.val)) (hR : Tendsto R atTop (𝓝 W.val))
    (eq : ∀ k i j, L k i j * π ^ T k j = π ^ (-(σ k:ℤ) * w i) * R k i j) :
    ∃ e : Equiv.Perm (Fin n),
      (∀ j, Tendsto (fun k => (T k j:ℝ) / (σ k:ℝ)) atTop (𝓝 (-(w (e j):ℝ)))) ∧
      ∀ i j, w i < w (e j) → U.val i j = 0 := by
  let f (j : Fin n) (k : ℕ) : ℝ := T k j / (σ k:ℝ)
  have hl (i j : Fin n) : Tendsto (fun k => L k i j) atTop (𝓝 (U.val i j)) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hL i)) j
  have hr (i j : Fin n) : Tendsto (fun k => R k i j) atTop (𝓝 (W.val i j)) :=
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hR i)) j
  have lower (i j : Fin n) (nz : U.val i j ≠ 0) :
      ∃ g, Tendsto g atTop (𝓝 (-(w i:ℝ))) ∧ g ≤ᶠ[atTop] f j := by
    obtain ⟨C,hC⟩ := aptPowBound hp hp1 (fun k => -(σ k:ℤ)*w i)
      (fun k => T k j) (hl i j) (hr i j) nz (fun k => eq k i j)
    refine ⟨fun k => -(w i:ℝ) - C / (σ k:ℝ),?_,?_⟩
    · simpa using (tendsto_const_nhds (x := -(w i:ℝ))).sub
        ((tendsto_const_div_atTop_nhds_zero_nat (C:ℝ)).comp rise.tendsto_atTop)
    filter_upwards [hC] with k hk
    have le : -(σ k:ℝ)*w i - T k j ≤ (C:ℝ) := by exact_mod_cast hk
    have pos : (0:ℝ) < σ k := by exact_mod_cast positive k
    simp only [f]
    field_simp
    linarith
  have upper (i j : Fin n) (nz : W.val i j ≠ 0) :
      ∃ g, Tendsto g atTop (𝓝 (-(w i:ℝ))) ∧ f j ≤ᶠ[atTop] g := by
    obtain ⟨C,hC⟩ := aptPowBound hp hp1 (fun k => T k j)
      (fun k => -(σ k:ℤ)*w i) (hr i j) (hl i j) nz
      (fun k => by rw [mul_comm,← eq k i j,mul_comm])
    refine ⟨fun k => -(w i:ℝ) + C / (σ k:ℝ),?_,?_⟩
    · simpa using (tendsto_const_nhds (x := -(w i:ℝ))).add
        ((tendsto_const_div_atTop_nhds_zero_nat (C:ℝ)).comp rise.tendsto_atTop)
    filter_upwards [hC] with k hk
    have le : (T k j:ℝ) - -(σ k:ℝ)*w i ≤ (C:ℝ) := by exact_mod_cast hk
    have pos : (0:ℝ) < σ k := by exact_mod_cast positive k
    simp only [f]
    field_simp
    linarith
  obtain ⟨e,he⟩ := chooseEntries U
  obtain ⟨d,hd⟩ := chooseEntries W
  have edge (i j : Fin n) (nz : U.val i j ≠ 0) : w (d j) ≤ w i := by
    obtain ⟨g,tg,lo⟩ := lower i j nz
    obtain ⟨h,th,hi⟩ := upper _ _ (hd j)
    have t := neg_le_neg_iff.mp (le_of_tendsto_of_tendsto tg th (lo.trans hi))
    exact_mod_cast t
  have same (j : Fin n) : w (d j) = w (e j) :=
    (sum_eq_sum_iff_of_le (s:=univ) (fun k _ => edge _ k (he k))).mp
      ((Equiv.sum_comp d w).trans (Equiv.sum_comp e w).symm) j (mem_univ _)
  refine ⟨e,fun j => ?_,fun i j lt => ?_⟩
  · obtain ⟨g,tg,lo⟩ := lower _ _ (he j)
    obtain ⟨h,th,hi⟩ := upper _ _ (hd j)
    rw [same] at th
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tg th lo hi
  · by_contra nz
    exact lt.not_ge (by rw [← same];exact edge i j nz)

end Apt
namespace Apt
open Filter Topology Finset
theorem decode {r n : ℕ} (χ : Fin n → Fin r → ℤ)
    (span : Submodule.span ℤ (Set.range χ) = ⊤)
    (lam : ℕ → Fin r → ℤ) (σ : ℕ → ℕ) (v : Fin n → ℤ)
    (h : ∀ i, Tendsto (fun k => ((∑ j, χ i j * lam k j : ℤ):ℝ) / (σ k:ℝ))
      atTop (𝓝 (-(v i:ℝ)))) :
    ∃ d : Fin r → ℤ, Tendsto (fun k j => (lam k j:ℝ) / (σ k:ℝ))
      atTop (𝓝 (fun j => -(d j:ℝ))) ∧ (∀ i, ∑ j, χ i j * d j = v i) := by
  let L (x : Fin r → ℤ) (k : ℕ) := ((∑ j, x j * lam k j : ℤ):ℝ) / (σ k:ℝ)
  have all (x : Fin r → ℤ) : ∃ a : ℤ, Tendsto (L x) atTop (𝓝 (-(a:ℝ))) := by
    have hx : x ∈ Submodule.span ℤ (Set.range χ) := span.symm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact ⟨v i,h i⟩
    | zero => exact ⟨0,by simp [L]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,by simpa [L,add_mul,sum_add_distrib,add_div,add_comm] using ha.add hb⟩
    | smul c x _ hx =>
      obtain ⟨a,ha⟩ := hx
      refine ⟨c*a,?_⟩
      simpa [L,mul_assoc,← Finset.mul_sum,mul_div_assoc] using ha.const_mul (c:ℝ)
  have coord (j : Fin r) : ∃ a : ℤ, Tendsto (fun k => (lam k j:ℝ)/(σ k:ℝ))
      atTop (𝓝 (-(a:ℝ))) := by simpa [L,Pi.single_apply] using all (Pi.single j 1)
  choose d hd using coord
  refine ⟨d,tendsto_pi_nhds.mpr hd,fun i => ?_⟩
  have conv : Tendsto (L (χ i)) atTop (𝓝 (-((∑ j, χ i j*d j : ℤ):ℝ))) := by
    have lim := tendsto_finsetSum univ (fun j _ => (hd j).const_mul (χ i j:ℝ))
    simpa [L,Finset.sum_div,mul_div_assoc] using lim
  have eq := neg_injective (tendsto_nhds_unique conv (h i))
  exact_mod_cast eq
end Apt
namespace Apt
open Filter Topology Finset
variable {F : Type*} [NontriviallyNormedField F] {r n : ℕ}
set_option maxHeartbeats 1400000 in
theorem extract {π : F} (hp : 0 < ‖π‖) (hp1 : ‖π‖ < 1)
    (χ : Fin n → Fin r → ℤ) (span : Submodule.span ℤ (Set.range χ) = ⊤)
    (A : (Mat F n)ˣ) (w : Fin n → ℤ) (K : Set (Mat F n)ˣ) (hk : IsCompact K)
    (left right : ℕ → (Mat F n)ˣ) (lam : ℕ → Fin r → ℤ)
    (eq : ∀ k, 0 < k → left k ∈ K ∧ right k ∈ K ∧
      co A w (π ^ (-(k:ℤ))) = (left k).val *
        Matrix.diagonal (fun i => π ^ (∑ j, χ i j * lam k j)) * (right k).val)
    (τ : ℕ → ℕ) (ht : StrictMono τ) (pt : ∀ j, 0 < τ j) :
    ∃ (d : Fin r → ℤ) (σ : ℕ → ℕ) (i : (Mat F n)ˣ) (e : Equiv.Perm (Fin n)),
      StrictMono σ ∧ i ∈ K ∧ Tendsto (fun k => left (τ (σ k))) atTop (𝓝 i) ∧
      Tendsto (fun k j => (lam (τ (σ k)) j:ℝ) / (τ (σ k):ℝ)) atTop (𝓝 (fun j => -(d j:ℝ))) ∧
      (∀ u, ∑ j, χ u j * d j = w (e u)) := by
  let _ : FirstCountableTopology (Mat F n) :=
    inferInstanceAs (FirstCountableTopology (Fin n → Fin n → F))
  let _ : FirstCountableTopology (Mat F n)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.firstCountableTopology
  let _ : FirstCountableTopology (Mat F n)ˣ := Units.isInducing_embedProduct.firstCountableTopology
  let seq (k : ℕ) := (left (τ k),right (τ k))
  obtain ⟨⟨U,W⟩,hu,σ,hs,lim⟩ := (hk.prod hk).tendsto_subseq (x:=seq)
    (fun k => ⟨(eq _ (pt k)).1,(eq _ (pt k)).2.1⟩)
  let S := τ ∘ σ
  let T (k : ℕ) (i : Fin n) := ∑ j, χ i j * lam (S k) j
  let L (k : ℕ) := A⁻¹.val * (left (S k)).val
  let R (k : ℕ) := A⁻¹.val * (right (S k))⁻¹.val
  have ll : Tendsto (left ∘ S) atTop (𝓝 U) := (continuous_fst.tendsto (U,W)).comp lim
  have lr : Tendsto (right ∘ S) atTop (𝓝 W) := (continuous_snd.tendsto (U,W)).comp lim
  have hL : Tendsto L atTop (𝓝 (A⁻¹ * U).val) :=
    ((Units.continuous_val.tendsto U).comp ll).const_mul A⁻¹.val
  have hR : Tendsto R atTop (𝓝 (A⁻¹ * W⁻¹).val) :=
    ((Units.continuous_coe_inv.tendsto W).comp lr).const_mul A⁻¹.val
  have hmatrix (k : ℕ) :
      L k * Matrix.diagonal (fun j => π^T k j) =
      Matrix.diagonal (fun i => (π^(-(S k:ℤ)))^w i) * R k := by
    have h := (eq (S k) (pt (σ k))).2.2
    let D := Matrix.diagonal (fun j => π^T k j)
    let E := Matrix.diagonal (fun i => (π^(-(S k:ℤ)))^w i)
    let l := left (S k)
    let b := right (S k)
    change A.val * E * A⁻¹.val = l.val * D * b.val at h
    change A⁻¹.val * l.val * D = E * (A⁻¹.val * b⁻¹.val)
    calc
      _ = A⁻¹.val * (l.val * D * b.val) * b⁻¹.val := by
        simp only [mul_assoc,b.mul_inv,mul_one]
      _ = _ := by rw [← h, ←mul_assoc,←mul_assoc,A.inv_mul,one_mul,mul_assoc]
  have hentry (k : ℕ) (i j : Fin n) :
      L k i j * π ^ T k j = π ^ (-(S k:ℤ) * w i) * R k i j := by
    have m := congrArg (fun X => X i j) (hmatrix k)
    simpa only [Matrix.mul_diagonal,Matrix.diagonal_mul,zpow_mul] using m
  obtain ⟨e,sl,zero⟩ := compareDegrees hp hp1 w S (ht.comp hs) (fun k => pt _) T L R
      (A⁻¹ * U) (A⁻¹ * W⁻¹) hL hR hentry
  obtain ⟨d,hd,hχ⟩ := decode χ span (lam ∘ S) S (fun i => w (e i)) sl
  exact ⟨d,σ,U,e,hs,hu.1,ll,hd,hχ⟩
end Apt
namespace Apt
open Filter Topology Finset
theorem bound_of_subsequences {r : ℕ} (u : ℕ → Fin r → ℝ)
    (h : ∀ τ : ℕ → ℕ, StrictMono τ → (∀ i, 0 < τ i) →
      ∃ (σ : ℕ → ℕ) (d : Fin r → ℝ), StrictMono σ ∧ Tendsto (fun i => u (τ (σ i))) atTop (𝓝 d)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 0 < k → ∀ j, |u k j| ≤ C := by
  by_contra! unb
  have ex (n : ℕ) : ∃ k, n < k ∧ (n:ℝ) < ‖u k‖ := by
    let T := ∑ i ∈ range (n+1), ‖u i‖
    have pos : 0 ≤ T := sum_nonneg fun i _ => norm_nonneg _
    obtain ⟨k,_,j,large⟩ := unb (T+n) (by positivity)
    have gt : T + n < ‖u k‖ := large.trans_le (by simpa using norm_le_pi_norm (u k) j)
    refine ⟨k,?_,by linarith⟩
    by_contra! low
    have b : ‖u k‖ ≤ T := single_le_sum (f:=fun i => ‖u i‖)
      (fun _ _ => norm_nonneg _) (mem_range.mpr (by omega : k < n+1))
    linarith
  choose v hv big using ex
  obtain ⟨ρ,rho,rise⟩ := strictMono_subseq_of_id_le (u:=v) (fun n => (hv n).le)
  obtain ⟨σ,d,mono,lim⟩ := h _ rise (fun i => Nat.zero_lt_of_lt (hv _))
  have large : Tendsto (fun i => ‖u ((v ∘ ρ) (σ i))‖) atTop atTop :=
    tendsto_atTop_mono (fun i => (big (ρ (σ i))).le)
      (tendsto_natCast_atTop_atTop.comp (rho.tendsto_atTop.comp mono.tendsto_atTop))
  exact not_tendsto_atTop_of_tendsto_nhds lim.norm large
end Apt

set_option maxHeartbeats 1000000 in

theorem Conjectures.EdgePublic.HcCompactFactorizationWeightBound : ((∀ (F : Type*) [NontriviallyNormedField F] [IsUltrametricDist F]
    (r n : ℕ) (χ : Fin n → Fin r → ℤ),
    Submodule.span ℤ (Set.range χ) = ⊤ →
    ∀ (π : F), 0 < ‖π‖ → ‖π‖ < 1 →
    ∀ (A : (Matrix (Fin n) (Fin n) F)ˣ) (w : Fin n → ℤ)
      (K : Set (Matrix (Fin n) (Fin n) F)ˣ), IsCompact K →
    ∀ (left right : ℕ → (Matrix (Fin n) (Fin n) F)ˣ)
      (lam : ℕ → Fin r → ℤ),
    (∀ k, 0 < k → left k ∈ K ∧ right k ∈ K ∧
      (A : Matrix (Fin n) (Fin n) F) *
        Matrix.diagonal (fun i => (π ^ (-(k : ℤ))) ^ w i) *
        (↑A⁻¹ : Matrix (Fin n) (Fin n) F) =
      (left k : Matrix (Fin n) (Fin n) F) *
        Matrix.diagonal (fun i => π ^ (∑ j, χ i j * lam k j)) *
        (right k : Matrix (Fin n) (Fin n) F)) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, 0 < k → ∀ j,
      |(lam k j : ℝ) / (k : ℝ)| ≤ C)) := by
  classical
  intro F _ _ r n χ span π hp hp1 A w K hk left right lam eq
  have get := Apt.extract hp hp1 χ span A w K hk left right lam eq
  apply Apt.bound_of_subsequences (fun k j => (lam k j:ℝ)/(k:ℝ))
  intro τ ht pt
  obtain ⟨d,σ,_,_,hs,_,_,hd,_⟩ := get τ ht pt
  exact ⟨σ,_,hs,hd⟩
