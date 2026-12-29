import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Common
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Assembly
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Simple
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Form
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Cubic
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.InvStep

noncomputable section
open scoped Classical Matrix
namespace MCV

private def geoRoots (K : Type) [Field K] : Set (AutV K) :=
  {g | ∃ i s hs, ∃ t : K, g = Geo.root i s hs t}

def geoGroup (K : Type) [Field K] : Subgroup (AutV K) where
  toSubmonoid := Submonoid.closure (geoRoots K)
  inv_mem' := by
    intro g hg
    change g ∈ Submonoid.closure (geoRoots K) at hg
    change g⁻¹ ∈ Submonoid.closure (geoRoots K)
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, s, hs, t, rfl⟩ := hx
      exact Submonoid.subset_closure ⟨i, s, hs, -t, Geo.root_inv i s hs t⟩
    | one =>
      rw [inv_one]
      exact Submonoid.one_mem _
    | mul x y _ _ hx hy =>
      rw [mul_inv_rev]
      exact Submonoid.mul_mem _ hy hx

theorem geoGroup_simple (K : Type) [Field K] : Geo.Simple (geoGroup K) := by
  intro i s hs t
  exact Submonoid.subset_closure (s := geoRoots K) ⟨i, s, hs, t, rfl⟩

variable {K : Type} [Field K]

theorem geoGroup_induction {P : AutV K → Prop} (h₁ : P 1)
    (hr : ∀ i s hs (t : K), P (Geo.root i s hs t))
    (hm : ∀ x y, P x → P y → P (x * y)) (g : AutV K) (hg : g ∈ geoGroup K) : P g := by
  change g ∈ Submonoid.closure (geoRoots K) at hg
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, s, hs, t, rfl⟩ := hx
    exact hr i s hs t
  | one => exact h₁
  | mul x y _ _ hx hy => exact hm x y hx hy

theorem geoGroup_det (g : AutV K) (hg : g ∈ geoGroup K) : LinearEquiv.det g = 1 := by
  refine geoGroup_induction (P := fun g => LinearEquiv.det g = 1) (map_one _)
    (fun i s hs t => Geo.root_det i s hs t) ?_ g hg
  intro x y hx hy
  rw [map_mul, hx, hy, one_mul]

def geoMat (g : AutV K) : Mat K := (LinearMap.toMatrix' g.toLinearMap)ᵀ

theorem geoMat_apply (g : AutV K) (v : V K) : (geoMat g)ᵀ *ᵥ v = g v := by
  rw [geoMat, Matrix.transpose_transpose, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  rfl

theorem geoMat_mul (g h : AutV K) : geoMat (g * h) = geoMat h * geoMat g := by
  change (LinearMap.toMatrix' (g.toLinearMap.comp h.toLinearMap))ᵀ = _
  rw [LinearMap.toMatrix'_comp, Matrix.transpose_mul]
  rfl

theorem geoMat_root (i : J) (s : ℤ) (hs : s = 1 ∨ s = -1) (t : K) :
    geoMat (Geo.root i s hs t) = 1 + t • op K wt i (-s) := by
  change (LinearMap.toMatrix' (Matrix.toLin' (1 + t • op K wt i s)))ᵀ = _
  rw [LinearMap.toMatrix'_toLin', Geo.rootMat_transpose]

theorem geoMat_det (g : AutV K) (hg : g ∈ geoGroup K) : (geoMat g).det = 1 := by
  rw [geoMat, Matrix.det_transpose, LinearMap.det_toMatrix', ← LinearEquiv.coe_det,
    geoGroup_det g hg]
  rfl

theorem inv_qTen (K : Type) [Field K] [CharZero K] {a b : ℕ} {F : Ten ℚ a b}
    (hF : Inv wt F) : Inv wt (qTen K F) := by
  intro i s hs x y
  have h := congrArg (algebraMap ℚ K) (hF i s hs x y)
  simpa only [qTen, op, Matrix.of_apply, map_sum, map_mul, apply_ite, map_one, map_zero] using h

theorem cubic_qCub (K : Type) [Field K] [CharZero K] {c : Cub ℚ} (hc : Canon c) :
    Cubic (qCub K c) := by
  apply cubic_of_symm
  · intro x π
    exact congrArg (algebraMap ℚ K) (hc.1 x π)
  · intro i j k
    rw [← cub_support hc.2.1 hc.2.2 i j k, qCub]
    exact not_congr (map_eq_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective)

variable [CharZero K]

theorem geoGroup_act {a b : ℕ} {F : Ten K a b} {g : AutV K} (hg : g ∈ geoGroup K)
    (hF : Inv wt F) : act (geoMat g) (geoMat g)⁻¹ᵀ F = F := by
  refine geoGroup_induction (P := fun g => act (geoMat g) (geoMat g)⁻¹ᵀ F = F) ?_ ?_ ?_ g hg
  · have h : geoMat (1 : AutV K) = 1 := by
      change (LinearMap.toMatrix' (LinearMap.id : V K →ₗ[K] V K))ᵀ = _
      rw [LinearMap.toMatrix'_id, Matrix.transpose_one]
    rw [h, inv_one, Matrix.transpose_one, act_one]
  · intro i s hs t
    have hn : -s = 1 ∨ -s = -1 := by omega
    rw [geoMat_root, Geo.rootMat_inv i hn, Matrix.transpose_add, Matrix.transpose_one,
      Matrix.transpose_smul, neg_smul, ← sub_eq_add_neg]
    exact inv_step hF i (-s) hn t
  · intro x y hx hy
    rw [geoMat_mul, Matrix.mul_inv_rev, Matrix.transpose_mul, act_mul, hx, hy]

theorem geoGroup_push {c : Cub K} (hc : CubInv c) {g : AutV K} (hg : g ∈ geoGroup K) :
    push (geoMat g) c = c := by
  have h := geoGroup_act (a := 3) (b := 0) (F := fun x _ => c x) hg hc
  funext x
  have hh := congrFun (congrFun h x) (default : Word 0)
  simpa only [push, act, Fintype.sum_unique, liftMat, Fintype.prod_empty, mul_one] using hh

theorem geoGroup_stab {c : Cub ℚ} (hc : Canon c) (g : AutV K) (hg : g ∈ geoGroup K) :
    Stab (qCub K c) g := by
  have h : CubInv (qCub K c) :=
    inv_qTen K (a := 3) (b := 0) (F := fun x _ => c x) hc.2.1
  intro x y z
  simpa only [geoMat_apply] using
    (push_iff (geoMat g) _ _).mp (geoGroup_push h hg) x y z

end MCV
