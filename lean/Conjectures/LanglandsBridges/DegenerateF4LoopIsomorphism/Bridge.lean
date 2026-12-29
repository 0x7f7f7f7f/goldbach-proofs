import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Derivation
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Integral
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Cells

noncomputable section
namespace Loop.Bridge
open QME RankOne RankOne.RawBridge

variable {k : Type} [Field k]

def rE (b : D) : Raw (F k) :=
  (0,fun h => if h = b ∨ h = flip b then 1 else 0)

def rA (r : F k) : Raw (F k) := rE (a 0) + r • (rE (a 9) + rE (a 10))
def rY (r : F k) : Raw (F k) := rE (a 3) + rE (a 4) + r • rE (a 13)
def rZ (r : F k) : Raw (F k) := rE (-rb) + rE (-rc) + r • (rE rb + rE rc)
def rH (k : Type) [Field k] : Raw (F k) := (fun i => (θ i : F k),0)

def rMid (r : F k) : Submodule (F k) (Raw (F k)) :=
  Submodule.span (F k) ({rA r,rY r,vAct (sw _) (rA r),vAct (sw _) (rY r),rZ r,rH k} :
    Set (Raw (F k)))

def rPi (w : W (F k)) : Mat (F k) :=
  !![(vAct w (rE θ)).2 θ, (vAct w (rE (-θ))).2 θ;
     (vAct w (rE θ)).2 (-θ), (vAct w (rE (-θ))).2 (-θ)]

def rEq (u w : W (F k)) : Prop := ∀ v, vInv v → vAct u v = vAct w v

def rTest (r : F k) (w : W (F k)) := ∀ v ∈ vBase k, pole k 0 (vPsi r (vAct w v))

def rLog (der : F k → F k) (w : W (F k)) : Raw (F k) :=
  w.foldr (fun p v => der p.2 • rE p.1 + vMove v p) 0

def rInt (m : Mat (F k)) := ∀ i j, pole k 0 (m i j)

def rRep (r : F k) : Prop :=
  (∀ u : W (F k), loop r u →
    (∀ v ∈ rMid r, vAct u v ∈ rMid r) ∧ (rPi u).det = 1 ∧
    (∀ v : Raw (F k), vInv v → vPsi r (vAct u v) = vPsi r v) ∧
    ∀ w : W (F k), loop r w →
      rPi (u ++ w) = rPi u * rPi w ∧
      (rPi u = rPi w ↔ rEq u w) ∧
      (vSame (vAct u) (vAct w) ↔ ∃ m : Mat (F k), rInt m ∧ m.det = 1 ∧ rPi u * m = rPi w)) ∧
  (∀ m : Mat (F k), m.det = 1 → (∃ w, loop r w ∧ rPi w = m) ∧
    (rInt m ↔ ∃ w, loop0 r w ∧ rPi w = m))

end Loop.Bridge
end

namespace Loop.Bridge
open QME RankOne RankOne.RawBridge

variable {k : Type} [Field k]

lemma emb_root (s : D) (hs : root s) :
    emb (rootVec s : M (F k)) = rE s := by
  rw [rootVec]
  split
  · rename_i h
    rw [emb_E _ hs]
    simp [rE,rawE,h]
  · rename_i h
    rw [map_add,emb_E _ hs,emb_E _ ((pFlipRoot _).mpr hs)]
    apply Prod.ext
    · simp [rawE,rE]
    · funext t
      change ((if t = s then 1 else 0) + (if t = flip s then 1 else 0) : F k) =
        if t = s ∨ t = flip s then 1 else 0
      by_cases ht : t = s
      · subst t; simp [Ne.symm h]
      · simp [ht]

lemma emb_θ : emb (E θ : M (F k)) = rE θ := by
  have hh := emb_root (k:=k) _ root_theta
  rwa [rootVec,ite_eq_left (show flip θ = θ by decide +kernel)] at hh

lemma emb_nθ : emb (E (-θ) : M (F k)) = rE (-θ) := by
  have hh := emb_root (k:=k) _ ((root_neg_iff _).mpr root_theta)
  rwa [rootVec,ite_eq_left (show flip (-θ) = -θ by decide +kernel)] at hh

lemma emb_A (r : F k) : emb (A r) = rA r := by
  rw [A,rA,map_add,map_smul,map_add,emb_root (a 0) (by decide +kernel),
    emb_root (a 9) (by decide +kernel),emb_root (a 10) (by decide +kernel)]

lemma emb_Y (r : F k) : emb (Y r) = rY r := by
  rw [Y,rY,map_add,map_add,map_smul,emb_root (a 3) (by decide +kernel),
    emb_root (a 4) (by decide +kernel),emb_root (a 13) (by decide +kernel)]

lemma emb_Z (r : F k) : emb (Z r) = rZ r := by
  rw [Z,rZ,map_add,map_add,map_smul,map_add,emb_root (-rb) (by decide +kernel),
    emb_root (-rc) (by decide +kernel),emb_root rb (by decide +kernel),emb_root rc (by decide +kernel)]

lemma emb_H : emb (H θ : M (F k)) = rH k := by
  refine Prod.ext rfl ?_
  funext s
  exact cf_H _ _

variable [CharP k 2]

lemma map_mid (r : F k) : Submodule.map emb (mid r) = rMid r := by
  rw [mid,rMid,Submodule.map_span]
  simp only [Set.image_insert_eq,Set.image_singleton,← vAct_emb valid_sw,emb_A,emb_Y,emb_Z,emb_H]

lemma pi_eq {w : W (F k)} (hw : valid w) : rPi w = π w := by
  rw [rPi,π,← emb_θ,← emb_nθ,vAct_emb hw,vAct_emb hw]
  rfl

lemma eq_iff {u w : W (F k)} (hu : valid u) (hw : valid w) :
    rEq u w ↔ ∀ v : M (F k), Mirror v v → act u v = act w v := by
  constructor
  · intro he x hx
    have hv := he _ ((vInv_emb _).mpr hx)
    rw [vAct_emb hu,vAct_emb hw] at hv
    exact emb_inj hv
  · intro he v hv
    obtain ⟨x,rfl⟩ : ∃ x, emb x = v := ⟨_,emb_takeM hv⟩
    rw [vAct_emb hu,vAct_emb hw,he x ((vInv_emb _).mp hv)]

lemma log_eq (der : F k → F k) {w : W (F k)} (hw : valid w) :
    rLog der w = emb (lg der w) := by
  induction w with
  | nil => simp [rLog,lg]
  | cons p w ih =>
    obtain ⟨hp,hw⟩ := List.forall_mem_cons.mp hw
    change der p.2 • rE p.1 + vMove (rLog der w) p =
      emb (der p.2 • rootVec p.1 + folded p.1 p.2 (lg der w))
    rw [ih hw,vMove_emb _ _ hp,map_add,map_smul,emb_root _ hp]

lemma test_iff (r : F k) {w : W (F k)} (hw : valid w) : rTest r w ↔ test r w := by
  constructor
  · intro hh x hx
    have hv := hh _ ((vBase_emb _).mpr hx)
    rwa [vAct_emb hw,vPsi_emb] at hv
  · intro hg v hv
    obtain ⟨x,hx,rfl⟩ := vBase_ex hv
    rw [vAct_emb hw,vPsi_emb]
    exact hg x hx

end Loop.Bridge

namespace Loop.Bridge
open QME RankOne RankOne.RawBridge

theorem from_internal {k : Type} [Field k] [CharP k 2] (r : F k) (h : Loop.goal k r) (ha : rRep r) :
  rRep r ∧
  ∀ der : F k → F k, deriv der →
    ∀ log : W (F k) → Raw (F k), log = rLog der →
    ∀ w : W (F k), (∀ p ∈ w, vRoot p.1) →
      (rTest r w ↔ ∃ u, loop r u ∧ vSame (vAct u) (vAct w)) ∧
      (rTest r w → ∃ (n : ℕ) (f : O k), t k ^ n * vPsi r (log w) = ι k f ∧
        (n = 0 ∨ PowerSeries.coeff (n-1) f = 0)) := by
  refine ⟨ha,?_⟩
  intro der hd log hl w hw
  have hv : valid w := by simpa only [valid,vRoot_eq] using hw
  obtain ⟨he,hg⟩ := h.2.2 der hd w hv
  rw [test_iff r hv,he]
  constructor
  · apply exists_congr
    intro u
    refine and_congr_right fun hu => ?_
    exact (vSame_iff (vAct_emb hu.valid) (vAct_emb hv)).symm
  · intro hi
    obtain ⟨p,hp⟩ := hg (he.mpr hi)
    refine ⟨0,p,?_,Or.inl rfl⟩
    rw [hl,log_eq der hv,vPsi_emb]
    exact hp

end Loop.Bridge

namespace Loop.Bridge
open QME RankOne RankOne.RawBridge

private lemma transport_mid {k : Type} [Field k] [CharP k 2] {u : W (F k)} (hv : valid u)
    (S : Submodule (F k) (M (F k))) (hS : ∀ X ∈ S, act u X ∈ S) :
    ∀ v ∈ S.map emb, vAct u v ∈ S.map emb := by
  intro v h
  obtain ⟨X,hX,rfl⟩ := Submodule.mem_map.mp h
  rw [vAct_emb hv]
  exact Submodule.mem_map.mpr ⟨act u X,hS X hX,rfl⟩

lemma rep_raw {k : Type} [Field k] [CharP k 2] (r : F k) (h : Loop.goal k r) : rRep r := by
  constructor
  · intro u hu
    obtain ⟨hd,hψ,hw⟩ := (h.1 u hu).2
    refine ⟨?_,by rw [pi_eq hu.valid]; exact hd,?_,?_⟩
    · rw [← map_mid]
      unfold goal at h
      generalize mid r = mid' at h ⊢
      exact transport_mid hu.valid mid' (h.1 u hu).1
    · intro v hv
      obtain ⟨X,rfl⟩ : ∃ X, emb X = v := ⟨_,emb_takeM hv⟩
      rw [vAct_emb hu.valid,vPsi_emb,vPsi_emb]
      exact hψ X ((vInv_emb _).mp hv)
    · intro w hW
      obtain ⟨hm,he,hs⟩ := hw w hW
      rw [pi_eq (valid_append hu.valid hW.valid),pi_eq hu.valid,pi_eq hW.valid,
        eq_iff hu.valid hW.valid,vSame_iff (vAct_emb hu.valid) (vAct_emb hW.valid)]
      refine ⟨hm,he,hs.trans ⟨?_,?_⟩⟩
      · rintro ⟨m,hi,hd,hm⟩
        exact ⟨m,(integer hd).mp hi,hd,hm⟩
      · rintro ⟨m,hi,hd,hm⟩
        exact ⟨m,(integer hd).mpr hi,hd,hm⟩
  · intro m hm
    obtain ⟨⟨w,hw,hπ⟩,hi⟩ := h.2.1 m hm
    refine ⟨⟨w,hw,(pi_eq hw.valid).trans hπ⟩,?_,?_⟩
    · intro h'
      obtain ⟨v,hv,hv'⟩ := hi.mp ((integer hm).mpr h')
      exact ⟨v,hv,(pi_eq hv.loop.valid).trans hv'⟩
    · rintro ⟨v,hv,hv'⟩
      exact (integer hm).mp (hi.mpr ⟨v,hv,(pi_eq hv.loop.valid).symm.trans hv'⟩)

end Loop.Bridge
