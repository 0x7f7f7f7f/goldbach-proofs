import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace Weyl

private theorem shift_mem {R E W : Type} [CommRing R] [AddCommGroup E] [Module R E]
    [Group W] {r : ℕ} (ρ : W →* (E ≃ₗ[R] E)) (s : Fin r → W)
    (hs : Subgroup.closure (Set.range s) = ⊤) (M : Submodule R E)
    (h : ∀ i x, x - ρ (s i) x ∈ M) (w : W) : ∀ x, x - ρ w x ∈ M := by
  have hw : w ∈ Subgroup.closure (Set.range s) := by rw [hs]; trivial
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨i, rfl⟩ := hw
    exact h i
  | one => simp
  | mul g k _ _ hg hk =>
    intro x
    rw [map_mul, mul_apply_eq_comp]
    simpa using M.add_mem (hk x) (hg (ρ k x))
  | inv g _ hg =>
    intro x
    have he : ρ g (ρ g⁻¹ x) = x := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    simpa only [he, neg_sub] using M.neg_mem (hg (ρ g⁻¹ x))

theorem projection :
  ∀ (R E W:Type) [CommRing R] [IsDomain R] [AddCommGroup E] [Module R E]
  [Module.IsTorsionFree R E] [Group W] [Fintype W]
  (r:ℕ) (a:Fin r → E →ₗ[R] R) (v:Fin r → E)
  (ρ:W →* (E ≃ₗ[R] E)) (s:Fin r → W) (u:R),
  u*(Fintype.card W:R)=1 → (r≠0 → IsUnit (2:R)) →
  Subgroup.closure (Set.range s)=⊤ →
  (∀ i,a i (v i)=2) → (∀ i x,ρ (s i) x=x-a i x • v i) →
  let P:E →ₗ[R] E:=u • ∑ w:W,(ρ w).toLinearMap
  let L:=Submodule.span R (Set.range v)
  P.comp P=P ∧
  (∀ x,x∈LinearMap.range P ↔ ∀ w,ρ w x=x) ∧
  (∀ x,x∈LinearMap.range P ↔ ∀ i,a i x=0) ∧
  LinearMap.ker P=Submodule.span R {z | ∃ i x,z=x-ρ (s i) x} ∧
  LinearMap.ker P=L ∧ IsCompl (LinearMap.range P) L ∧
  ∀ (b:R) (x:E),b≠0 → b • x∈L → x∈L := by
  intro R E W _ _ _ _ _ _ _ r a v ρ s u hu ht hs ha hρ P L
  have two (i : Fin r) : (2 : R) ≠ 0 := (ht (Nat.ne_of_gt (Nat.zero_le i.val |>.trans_lt i.isLt))).ne_zero
  have avg (x : E) : P x = u • ∑ w : W, ρ w x := by
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, LinearEquiv.coe_coe]
  have mass (x : E) : u • ∑ _w : W, x = x := by
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul, hu, one_smul]
  have left (x : E) (g : W) : ρ g (P x) = P x := by
    rw [avg, map_smul, map_sum]
    have h : ∑ w : W, ρ (g * w) x = ∑ w : W, ρ w x :=
      Equiv.sum_comp (Equiv.mulLeft g) (fun w => ρ w x)
    simpa only [map_mul, mul_apply_eq_comp] using congrArg (fun y : E => u • y) h
  have right (x : E) (g : W) : P (ρ g x) = P x := by
    rw [avg, avg]
    have h : ∑ w : W, ρ (w * g) x = ∑ w : W, ρ w x :=
      Equiv.sum_comp (Equiv.mulRight g) (fun w => ρ w x)
    simpa only [map_mul, mul_apply_eq_comp] using congrArg (fun y : E => u • y) h
  have fix (x : E) (h : ∀ w, ρ w x = x) : P x = x := by
    rw [avg]
    simp only [h, mass]
  have rng (x : E) : x ∈ LinearMap.range P ↔ ∀ w, ρ w x = x := by
    constructor
    · rintro ⟨y, rfl⟩
      exact left y
    · exact fun h => ⟨x, fix x h⟩
  have proj : LinearMap.IsProj (LinearMap.range P) P :=
    ⟨fun x => ⟨x, rfl⟩, fun x hx => fix x ((rng x).mp hx)⟩
  let D := Submodule.span R {z | ∃ i x,z=x-ρ (s i) x}
  have kd : LinearMap.ker P ≤ D := by
    intro x hx
    have hd : ∀ i y, y - ρ (s i) y ∈ D :=
      fun i y => Submodule.subset_span ⟨i, y, rfl⟩
    have hm := D.smul_mem u (D.sum_mem (t := univ) (f := fun w => x - ρ w x)
      (fun w _ => shift_mem ρ s hs D hd w x))
    rw [sum_sub_distrib, smul_sub, mass, ← avg, LinearMap.mem_ker.mp hx, sub_zero] at hm
    exact hm
  have dl : D ≤ L := by
    apply Submodule.span_le.mpr
    rintro z ⟨i, x, rfl⟩
    rw [hρ, sub_sub_cancel]
    exact L.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have lk : L ≤ LinearMap.ker P := by
    apply Submodule.span_le.mpr
    rintro z ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    have h := right (v i) (s i)
    rw [hρ, ha, map_sub, map_smul, sub_eq_self] at h
    exact (smul_eq_zero.mp h).resolve_left (two i)
  have kl := le_antisymm (kd.trans dl) lk
  refine ⟨LinearMap.ext (fun x => fix _ (left x)), rng, ?_, le_antisymm kd (dl.trans lk),
    kl, kl ▸ proj.isCompl, ?_⟩
  · intro x
    rw [rng]
    constructor
    · intro h i
      have hh := h (s i)
      rw [hρ, sub_eq_self] at hh
      exact (smul_eq_zero.mp hh).resolve_right (fun hv => two i (by rw [← ha i, hv, map_zero]))
    · intro h w
      have hw : w ∈ Subgroup.closure (Set.range s) := by rw [hs]; trivial
      induction hw using Subgroup.closure_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        rw [hρ, h, zero_smul, sub_zero]
      | one => simp
      | mul g k _ _ hg hk => rw [map_mul, mul_apply_eq_comp, hk, hg]
      | inv g _ hg =>
        apply (ρ g).injective
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, hg]
        rfl
  · intro b x hb hx
    rw [← kl, LinearMap.mem_ker, map_smul] at hx
    rw [← kl, LinearMap.mem_ker]
    exact (smul_eq_zero.mp hx).resolve_left hb

end Weyl
