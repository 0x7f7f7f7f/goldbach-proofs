import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Classification
import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Radical
import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Integral

noncomputable section
namespace Residual.Bridge
open QME RankOne RankOne.RawBridge

variable {k : Type} [Field k] {r : F k}

def rPsi (r : F k) (v : Raw (F k)) :=
  v.2 (unit 1) + v.2 (unit 0) + v.2 (unit 2) + v.2 (unit 3) + r * v.2 (-ρ)

def rGroup (w : W (F k)) : Prop := ∀ p ∈ w, vRoot p.1
def rRad (w : W (F k)) : Prop := ∀ p ∈ w, vRoot p.1 ∧ p.1 1 < 0
def rOk (r : F k) (h : Raw (F k) → Raw (F k)) : Prop :=
  ∀ v ∈ vBase k, pole k 0 (rPsi r (h v))
def rEq (g h : Raw (F k) → Raw (F k)) : Prop := ∀ v, vInv v → g v = h v
def rCentre (r : F k) (h : Raw (F k) → Raw (F k)) : Prop :=
  ∀ v, vInv v → rPsi r (h v) = rPsi r v
def rC (r x z : F k) := vAct (Residual.H r x ++ [(-θ,z)])
def rG (r : F k) (m : ℕ) (x y z : F k) :=
  vAct (P r x y (if m = 1 then r⁻¹ else 0) z) ∘ vTor (t k) m
def rScaled (k : Type) [Field k] (j : ℕ) : Raw (F k) :=
  (0,fun b => if b = -θ then t k ^ (-(j : ℤ)) else 0)

lemma rPsi_emb (r : F k) (x : M (F k)) : rPsi r (emb x) = Ψ r x := by
  unfold rPsi
  rw [unit_eq]
  rfl

lemma rScaled_emb (j : ℕ) : emb (scaled k j) = rScaled k j := by
  rw [scaled,map_smul,emb_E _ ((root_neg_iff _).mpr root_theta)]
  refine Prod.ext ?_ ?_
  · simp [rawE,rScaled]
  · funext i
    simp [rawE,rScaled]

lemma rGroup_iff {w : W (F k)} : rGroup w ↔ valid w :=
  by simp only [rGroup,valid,vRoot_eq]

lemma rRad_iff {w : W (F k)} : rRad w ↔ rad w :=
  by simp only [rRad,rad,vRoot_eq]

variable {h h' : Raw (F k) → Raw (F k)} {g g' : M (F k) → M (F k)}

lemma composite (h1 : transports h g) (h2 : transports h' g') :
    transports (h ∘ h') (g ∘ g') := by
  intro x
  rw [Function.comp_apply,Function.comp_apply,h2 x,h1]

lemma rOk_iff (r : F k) (ht : transports h g) : rOk r h ↔ ok r g := by
  constructor
  · intro hh x hx
    have hv := hh _ ((vBase_emb _).mpr hx)
    rwa [ht x,rPsi_emb] at hv
  · intro hg v hv
    obtain ⟨x,hx,rfl⟩ := vBase_ex hv
    rw [ht x,rPsi_emb]
    exact hg x hx

lemma rEq_iff (h1 : transports h g) (h2 : transports h' g') :
    rEq h h' ↔ Residual.eq g g' := by
  constructor
  · intro he x hx
    have hv := he _ ((vInv_emb _).mpr hx)
    rw [h1 x,h2 x] at hv
    exact emb_inj hv
  · intro he v hv
    obtain ⟨x,rfl⟩ : ∃ x, emb x = v := ⟨_,emb_takeM hv⟩
    rw [h1 x,h2 x,he x ((vInv_emb _).mp hv)]

lemma rCentre_iff (r : F k) (ht : transports h g) : rCentre r h ↔ centre r g := by
  constructor
  · intro hh x hx
    have hv := hh _ ((vInv_emb _).mpr hx)
    rwa [ht x,rPsi_emb,rPsi_emb] at hv
  · intro hg v hv
    obtain ⟨x,rfl⟩ : ∃ x, emb x = v := ⟨_,emb_takeM hv⟩
    rw [ht x,rPsi_emb,rPsi_emb]
    exact hg x ((vInv_emb _).mp hv)

lemma rScaled_iff (ht : transports h g) (j : ℕ) :
    rScaled k j ∈ h '' vBase k ↔ scaled k j ∈ g '' base k := by
  rw [trans_image ht,← rScaled_emb]
  constructor
  · rintro ⟨y,hy,he⟩
    rw [← emb_inj he]
    exact hy
  · intro hy
    exact ⟨_,hy,rfl⟩

lemma rTor_tr (m : ℕ) : transports (vTor (t k) m) (tor (t k) m) :=
  vTor_emb _ _

variable [CharP k 2]

lemma rAct_tr {w : W (F k)} (hw : valid w) : transports (vAct w) (act w) :=
  vAct_emb hw

lemma rC_tr (r x z : F k) : transports (rC r x z) (Residual.C r x z) := by
  have hw : valid (Residual.H r x ++ [(-θ,z)]) := by
    simp [valid,Residual.H,root_neg_iff,root_a,root_theta]
  exact rAct_tr hw

lemma rG_tr (r : F k) (m : ℕ) (x y z : F k) :
    transports (rG r m x y z) (Residual.G r m x y z) :=
  by
    intro X
    rw [rG,Residual.G,Function.comp_apply,LinearMap.comp_apply,vTor_emb,
      vAct_emb (valid_P r x y (if m = 1 then r⁻¹ else 0) z)]

end Residual.Bridge
end
noncomputable section
namespace Residual.Bridge
open QME RankOne RankOne.RawBridge

set_option maxHeartbeats 600000 in
theorem from_internal {k : Type} [Field k] [CharP k 2] (r : F k)
    (h : Residual.goal k r) :
  (∀ w : W (F k), rGroup w →
    (rOk r (vAct w) ↔ ∃ (m : ℕ) (x y z : F k), pole k m y ∧ vSame (vAct w) (rG r m x y z))) ∧
  (∀ x z : F k, rCentre r (rC r x z) ∧
    ∀ x' z' : F k, rEq (rC r x z ∘ rC r x' z') (rC r (x + x') (z + z')) ∧
      (rEq (rC r x z) (rC r x' z') ↔ x = x' ∧ z = z')) ∧
  (∀ w : W (F k), rRad w → (rCentre r (vAct w) ↔ ∃ x z : F k, rEq (vAct w) (rC r x z))) ∧
  ∀ m : ℕ,
    (rOk r (vTor (t k) m) ↔ m ≠ 1) ∧
    (∀ y : F k, pole k m y →
      ∃! d : Fin (m / 2) → k, ∃ p : O k, t k ^ m * y =
        (∑ i, ι k (PowerSeries.C (d i)) * t k ^ i.val) + t k ^ (m / 2) * ι k p) ∧
    ∀ x y z : F k, pole k m y →
      rOk r (rG r m x y z) ∧
      (∀ j : ℕ, rScaled k j ∈ rG r m x y z '' vBase k ↔ j ≤ m) ∧
      ∀ (l : ℕ) (x' y' z' : F k), pole k l y' →
        (vSame (rG r m x y z) (rG r l x' y' z') ↔
          m = l ∧ pole k (m / 2) (x - x') ∧
          pole k ((m + 1) / 2) (y - y') ∧ pole k m (z - z')) ∧
        ((∃ u v : F k, vSame (rC r u v ∘ rG r m x y z) (rG r l x' y' z')) ↔
          m = l ∧ pole k ((m + 1) / 2) (y - y')) := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro w hw
    have hw' := rGroup_iff.mp hw
    have ht := rAct_tr hw'
    simp only [rOk_iff r ht,vSame_iff ht (rG_tr _ _ _ _ _)]
    exact ha w hw'
  · intro x z
    have ht := rC_tr r x z
    obtain ⟨hz,hxz⟩ := hb x z
    simp only [rCentre_iff r ht,hz,true_and]
    intro x' z'
    have ht' := rC_tr r x' z'
    rw [rEq_iff (composite ht ht') (rC_tr _ _ _),rEq_iff ht ht']
    specialize hxz x' z'
    simp only [hxz.1,hxz.2,iff_self,true_and]
  · intro w hw
    have hw' := rRad_iff.mp hw
    have ht := rAct_tr hw'.valid
    simp only [rCentre_iff r ht,rEq_iff ht (rC_tr _ _ _)]
    specialize hc w hw'
    simp only [hc,iff_self]
  · intro m
    obtain ⟨hm,hn,hp⟩ := hd m
    refine ⟨(rOk_iff r (rTor_tr m)).trans hm,hn,?_⟩
    intro x y z hy
    obtain ⟨ho,hs,hr⟩ := hp x y z hy
    have ht := rG_tr r m x y z
    refine ⟨(rOk_iff r ht).mpr ho,fun j => (rScaled_iff ht j).trans (hs j),?_⟩
    intro l x' y' z' hy'
    have ht' := rG_tr r l x' y' z'
    simp only [vSame_iff ht ht',vSame_iff (composite (rC_tr _ _ _) ht) ht']
    specialize hr l x' y' z' hy'
    simp only [hr.1,hr.2,iff_self,true_and]

end Residual.Bridge
end
