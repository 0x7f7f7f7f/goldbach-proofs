import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Minimal
import Mathlib.Topology.Instances.Matrix
import Conjectures.LanglandsBridges.WeilGeometricNormalizationPurity.Closure

/- 子表示、有限轨道平均和有限阶行列式。把不可约表示的特征根结论推广到可完全分解的表示。 -/

section
noncomputable section
namespace WeilNormalization

variable {k Γ : Type} [Field k] [Group Γ] {m l : ℕ}

theorem embedding_left {i : Matrix (Fin m) (Fin l) k} (hi : Function.Injective i.mulVec) :
    ∃ t : Matrix (Fin l) (Fin m) k, t * i = 1 := by
  obtain ⟨q,hq⟩ := i.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨LinearMap.toMatrix' q, ?_⟩
  have h := congrArg LinearMap.toMatrix' hq
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at h

theorem embedding_cancel {i : Matrix (Fin m) (Fin l) k} (hi : Function.Injective i.mulVec)
    {A B : Mat k l} (h : i * A = i * B) : A = B := by
  obtain ⟨t,ht⟩ := embedding_left hi
  have he := congrArg (t * ·) h
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, ht, Matrix.one_mul, Matrix.one_mul] at he

theorem restrict_embedding (R : Γ →* Mat k m) (i : Matrix (Fin m) (Fin l) k)
    (hi : Function.Injective i.mulVec)
    (hs : ∀ g, ∀ x ∈ LinearMap.range i.toLin', (R g).mulVec x ∈ LinearMap.range i.toLin') :
    ∃ u : Γ →* Mat k l, ∀ g, i * u g = R g * i := by
  obtain ⟨t,ht⟩ := embedding_left hi
  let U (g : Γ) := t * (R g * i)
  have hU (g : Γ) : i * U g = R g * i := by
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨w,hw⟩ := hs g (i.mulVec v) ⟨v,rfl⟩
    change i.mulVec w = (R g).mulVec (i.mulVec v) at hw
    unfold U
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← hw, Matrix.mulVec_mulVec w t i, ht, Matrix.one_mulVec]
  refine ⟨{ toFun := U, map_one' := ?_, map_mul' := ?_ }, hU⟩
  · apply embedding_cancel hi
    rw [hU, map_one, Matrix.one_mul, Matrix.mul_one]
  · intro g h
    apply embedding_cancel hi
    rw [hU, map_mul, ← Matrix.mul_assoc i, hU, Matrix.mul_assoc (R g) i, hU, Matrix.mul_assoc]

theorem embed_stable (R : Γ →* Mat k m) (P : Submodule k (Fin m → k))
    (hP : ∀ g, ∀ x ∈ P, (R g).mulVec x ∈ P) :
    ∃ (l : ℕ) (u : Γ →* Mat k l) (i : Matrix (Fin m) (Fin l) k),
      Function.Injective i.mulVec ∧ (∀ g, i * u g = R g * i) ∧ LinearMap.range i.toLin' = P := by
  let L := Module.finrank k P
  let e : (Fin L → k) ≃ₗ[k] P := (Module.finBasis k P).equivFun.symm
  let i := LinearMap.toMatrix' (P.subtype.comp e.toLinearMap)
  have he (x) : i.mulVec x = (e x : Fin m → k) := LinearMap.toMatrix'_mulVec _ x
  have hi : Function.Injective i.mulVec := by
    intro x y h
    exact e.injective (Subtype.ext ((he x).symm.trans (h.trans (he y))))
  have hr : LinearMap.range i.toLin' = P := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      rw [Matrix.toLin'_apply, he]
      exact (e x).property
    · intro v hv
      obtain ⟨x,hx⟩ := e.surjective ⟨v,hv⟩
      exact ⟨x, (he x).trans (congrArg Subtype.val hx)⟩
  obtain ⟨u,hu⟩ := restrict_embedding R i hi (by rw [hr]; exact hP)
  exact ⟨L,u,i,hi,hu,hr⟩

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization

variable {k J Γ : Type} [Field k] [Group J] [Group Γ] {m : ℕ}

theorem der_ker {D K : Subgroup J} (hDK : D ≤ K) (hd : der D = D) (χ : K →* k) :
    D ≤ χ.ker.map K.subtype := by
  suffices der D ≤ χ.ker.map K.subtype by rwa [hd] at this
  unfold der
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  let a : K := ⟨x,hDK hx⟩
  let b : K := ⟨y,hDK hy⟩
  refine ⟨a * b * a⁻¹ * b⁻¹, MonoidHom.mem_ker.mpr ?_, rfl⟩
  rw [map_mul, map_mul, map_mul, mul_assoc (χ a) (χ b), mul_comm (χ b),
    ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, ← map_mul,
    mul_inv_cancel, map_one]

theorem sub_fd (f : Γ →* J) (r : J →* Mat k m) {D K : Subgroup J} (hDK : D ≤ K)
    (hd : der D = D) (he : ∃ e : ℕ, 0 < e ∧ ∀ x ∈ K, x ^ e ∈ D)
    (hf : f.range ≤ K) (hs : ∀ P, stable r f.range P → stable r K P)
    (l : ℕ) (u : Γ →* Mat k l) (i : Matrix (Fin m) (Fin l) k)
    (hi : Function.Injective i.mulVec) (hu : ∀ g, i * u g = r (f g) * i) : fd u := by
  have hP : stable r K (LinearMap.range i.toLin') := by
    apply hs
    rintro _ ⟨g,rfl⟩ _ ⟨x,rfl⟩
    refine ⟨(u g).mulVec x, ?_⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hu]
  obtain ⟨U,hU⟩ := restrict_embedding (r.comp K.subtype) i hi (fun g => hP g g.property)
  let χ : K →* k := Matrix.detMonoidHom.comp U
  obtain ⟨e,he₀,he⟩ := he
  refine ⟨e,he₀,?_⟩
  intro g
  let z : K := ⟨f g,hf ⟨g,rfl⟩⟩
  have hz : u g = U z := embedding_cancel hi ((hu g).trans (hU z).symm)
  rw [hz]
  change χ z ^ e = 1
  rw [← map_pow]
  have hp : (z ^ e : K).val ∈ D := he z z.property
  obtain ⟨y,hy,heq⟩ := der_ker hDK hd χ hp
  have hyz : y = z ^ e := Subtype.ext heq
  exact MonoidHom.mem_ker.mp (hyz ▸ hy)

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization

variable {k J Γ : Type} [Field k] [Group J] [Group Γ] {m : ℕ}

theorem projection_commutes {P Q : Submodule k (Fin m → k)} (hpq : IsCompl P Q)
    (A : Mat k m) (hP : ∀ v ∈ P, A.mulVec v ∈ P) (hQ : ∀ v ∈ Q, A.mulVec v ∈ Q)
    (v : Fin m → k) :
    P.projection Q hpq (A.mulVec v) = A.mulVec (P.projection Q hpq v) := by
  obtain ⟨x,y,rfl,_⟩ := Submodule.existsUnique_add_of_isCompl hpq v
  rw [Matrix.mulVec_add, map_add, map_add,
    Submodule.projection_apply_of_mem_left hpq (hP _ x.property),
    Submodule.projection_apply_of_mem_right hpq (hQ _ y.property),
    Submodule.projection_apply_of_mem_left hpq x.property,
    Submodule.projection_apply_of_mem_right hpq y.property, add_zero, add_zero]

namespace Average

variable (r : J →* Mat k m)
abbrev End (k : Type) [Field k] (m : ℕ) := (Fin m → k) →ₗ[k] (Fin m → k)

def conj (p : End k m) (g : J) : End k m :=
  (r g⁻¹).toLin'.comp (p.comp (r g).toLin')

theorem conj_apply (p : End k m) (g : J) (v : Fin m → k) :
    conj r p g v = (r g⁻¹).mulVec (p ((r g).mulVec v)) := rfl

theorem conj_mul (p : End k m) (g h : J) :
    conj r (conj r p g) h = conj r p (g*h) := by
  apply LinearMap.ext
  intro v
  simp only [conj_apply, mul_inv_rev, map_mul, ← Matrix.mulVec_mulVec]

theorem conj_one (p : End k m) : conj r p 1 = p := by
  apply LinearMap.ext
  intro v
  rw [conj_apply, inv_one, map_one, Matrix.one_mulVec, Matrix.one_mulVec]

theorem finite_orbit {D K : Subgroup J} (hfi : fi K D) (p : End k m)
    (hp : ∀ d ∈ D, conj r p d = p) : (conj r p '' (K : Set J)).Finite := by
  obtain ⟨C,hC⟩ := hfi
  apply (C.finite_toSet.image (conj r p)).subset
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨c,hc,hd⟩ := hC g hg
  refine ⟨c,hc,?_⟩
  calc
    _ = conj r (conj r p (g*c⁻¹)) c := by rw [hp _ hd]
    _ = _ := by rw [conj_mul, inv_mul_cancel_right]

theorem invariant_sum {K : Subgroup J} {p : End k m} (F : Finset (End k m))
    (hF : ∀ T, T ∈ F ↔ T ∈ conj r p '' (K : Set J)) (g : J) (hg : g ∈ K) (x : Fin m → k) :
    (∑ T ∈ F, T ((r g).mulVec x)) = (r g).mulVec (∑ T ∈ F, T x) := by
  have hmem (s : J) (hs : s ∈ K) (T : End k m) (hT : T ∈ F) : conj r T s ∈ F := by
    obtain ⟨a,ha,rfl⟩ := (hF T).mp hT
    exact (hF _).mpr ⟨a*s,K.mul_mem ha hs,(conj_mul _ _ _ _).symm⟩
  rw [Matrix.mulVec_sum]
  refine Finset.sum_bij' (fun T _ => conj r T g) (fun T _ => conj r T g⁻¹)
    (hmem g hg) (hmem g⁻¹ (K.inv_mem hg)) ?_ ?_ ?_
  · intro T _
    rw [conj_mul, mul_inv_cancel, conj_one]
  · intro T _
    rw [conj_mul, inv_mul_cancel, conj_one]
  · intro T _
    rw [conj_apply, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one,
      Matrix.one_mulVec]

theorem average_compl [CharZero k] {K : Subgroup J} {P : Submodule k (Fin m → k)}
    (hP : stable r K P) (p : End k m) (hp : LinearMap.IsProj P p)
    (hfin : (conj r p '' (K : Set J)).Finite) :
    ∃ Q, stable r K Q ∧ IsCompl P Q := by
  classical
  let F := hfin.toFinset
  have hF (T) : T ∈ F ↔ T ∈ conj r p '' (K : Set J) := hfin.mem_toFinset
  have hne : F.Nonempty := ⟨_,(hF _).mpr ⟨1,K.one_mem,rfl⟩⟩
  let c : k := F.card
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  let q : End k m := c⁻¹ • ∑ T ∈ F, T
  have hq (x : Fin m → k) : q x = c⁻¹ • ∑ T ∈ F, T x := by
    simp only [q, LinearMap.smul_apply, LinearMap.sum_apply]
  have hproj : LinearMap.IsProj P q := by
    constructor
    · intro x
      rw [hq]
      refine P.smul_mem _ (P.sum_mem ?_)
      intro T hT
      obtain ⟨g,hg,rfl⟩ := (hF _).mp hT
      exact hP _ (K.inv_mem hg) _ (hp.map_mem _)
    · intro x hx
      have hTx (T) (hT : T ∈ F) : T x = x := by
        obtain ⟨g,hg,rfl⟩ := (hF _).mp hT
        rw [conj_apply, hp.map_id _ (hP g hg x hx), Matrix.mulVec_mulVec, ← map_mul,
          inv_mul_cancel, map_one, Matrix.one_mulVec]
      rw [hq, Finset.sum_congr rfl hTx, Finset.sum_const, ← Nat.cast_smul_eq_nsmul k,
        inv_smul_smul₀ hc]
  refine ⟨LinearMap.ker q, ?_, hproj.isCompl⟩
  intro g hg x hx
  apply LinearMap.mem_ker.mpr
  rw [hq, invariant_sum r F hF g hg, ← Matrix.mulVec_smul, ← hq, LinearMap.mem_ker.mp hx,
    Matrix.mulVec_zero]

end Average

theorem range_compl [CharZero k] (f : Γ →* J) (r : J →* Mat k m)
    {D K : Subgroup J} (hDK : D ≤ K) (hfi : fi K D) (hf : f.range ≤ K)
    (hs : ∀ P, stable r f.range P → stable r K P)
    (hD : ∀ P, stable r D P → ∃ Q, stable r D Q ∧ IsCompl P Q) :
    ∀ P, stable r f.range P → ∃ Q, stable r f.range Q ∧ IsCompl P Q := by
  intro P h
  have hP := hs P h
  obtain ⟨Q,hQ,hc⟩ := hD P (fun g hg => hP g (hDK hg))
  let p := P.projection Q hc
  have hp : LinearMap.IsProj P p :=
    ⟨Submodule.projection_apply_mem hc, fun _ hv => Submodule.projection_apply_of_mem_left hc hv⟩
  have hfix (g : J) (hg : g ∈ D) : Average.conj r p g = p := by
    apply LinearMap.ext
    intro v
    unfold p
    rw [Average.conj_apply, projection_commutes hc (r g) (hP g (hDK hg)) (hQ g hg),
      Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
  obtain ⟨T,hT,ht⟩ := Average.average_compl r hP p hp (Average.finite_orbit r hfi p hfix)
  exact ⟨T,fun g hg => hT g (hf hg),ht⟩

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization

variable {J Γ : Type} [Group J] [Group Γ] {m l : ℕ}

section
variable {k : Type} [Field k]

theorem root_mulVec (A : Mat k m) (x : k) :
    A.charpoly.eval x = 0 ↔ ∃ v, v ≠ 0 ∧ A.mulVec v = x • v := by
  rw [← Matrix.charpoly_toLin', ← Polynomial.IsRoot.def,
    ← Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff,
    Submodule.ne_bot_iff]
  simp only [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, and_comm]

theorem simple_root (f : Γ →* J) (r : J →* Mat k m)
    (hss : ∀ P, stable r f.range P → ∃ Q, stable r f.range Q ∧ IsCompl P Q)
    (g : Γ) (x : k) (hx : (r (f g)).charpoly.eval x = 0) :
    ∃ P, stable r f.range P ∧ (∃ v ∈ P, v ≠ 0 ∧ (r (f g)).mulVec v = x • v) ∧
      ∀ W, stable r f.range W → W ≤ P → W = ⊥ ∨ W = P := by
  classical
  let A := fun P => stable r f.range P ∧
    ∃ v ∈ P, v ≠ 0 ∧ (r (f g)).mulVec v = x • v
  have ha : ∃ P, A P := by
    obtain ⟨v,hv,he⟩ := (root_mulVec _ _).mp hx
    exact ⟨⊤,fun _ _ _ _ => Submodule.mem_top,v,Submodule.mem_top,hv,he⟩
  obtain ⟨P,⟨hP,v,hv,hv₀,he⟩,hm⟩ :=
    exists_minimalFor_of_wellFoundedLT A (fun P => Module.finrank k P) ha
  have small (W) (hW : stable r f.range W) (h : W < P) (w) (hw : w ∈ W)
      (hwx : (r (f g)).mulVec w = x • w) : w = 0 := by
    by_contra hw₀
    have ht := Submodule.finrank_lt_finrank_of_lt h
    exact (not_le_of_gt ht) (hm (show A W from ⟨hW,w,hw,hw₀,hwx⟩) ht.le)
  refine ⟨P,hP,⟨v,hv,hv₀,he⟩,?_⟩
  intro W hW hle
  by_cases h : W = P
  · exact Or.inr h
  left
  obtain ⟨Q,hQ,hc⟩ := hss W hW
  have hg : f g ∈ f.range := ⟨g,rfl⟩
  have hvQ : v ∈ Q := by
    apply (Submodule.projection_apply_eq_zero_iff hc).mp
    apply small W hW (lt_of_le_of_ne hle h) _ (Submodule.projection_apply_mem hc v)
    rw [← projection_commutes hc (r (f g)) (hW _ hg) (hQ _ hg), he, map_smul]
  have hPQ : P ≤ Q := by
    by_contra hne
    have hinv : stable r f.range (P ⊓ Q) := fun a ha y hy =>
      ⟨hP a ha y hy.1,hQ a ha y hy.2⟩
    have hlt : P ⊓ Q < P := lt_iff_le_not_ge.mpr
      ⟨inf_le_left, fun ht => hne (ht.trans inf_le_right)⟩
    exact hv₀ (small _ hinv hlt v ⟨hv,hvQ⟩ he)
  exact W.eq_bot_iff.mpr fun w hw =>
    (Submodule.projection_apply_of_mem_left hc hw).symm.trans
      (Submodule.projection_apply_of_mem_right hc (hPQ (hle hw)))

theorem embedded_irr (f : Γ →* J) (r : J →* Mat k m)
    (P : Submodule k (Fin m → k))
    (hm : ∀ W, stable r f.range W → W ≤ P → W = ⊥ ∨ W = P)
    (u : Γ →* Mat k l) (i : Matrix (Fin m) (Fin l) k)
    (hi : Function.Injective i.mulVec) (hu : ∀ g, i * u g = r (f g) * i)
    (hr : LinearMap.range i.toLin' = P) : irr u := by
  intro W hW
  have hle : W.map i.toLin' ≤ P := by
    rw [← hr]
    rintro _ ⟨w,_,rfl⟩
    exact ⟨w,rfl⟩
  have hinv : stable r f.range (W.map i.toLin') := by
    rintro _ ⟨g,rfl⟩ _ ⟨w,hw,rfl⟩
    refine ⟨_,hW g w hw,?_⟩
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hu]
  rcases hm _ hinv hle with h | h
  · left
    refine W.eq_bot_iff.mpr fun w hw => hi ?_
    rw [Matrix.mulVec_zero]
    exact (W.map i.toLin').eq_bot_iff.mp h _ (Submodule.mem_map_of_mem hw)
  · right
    apply Submodule.eq_top_iff'.mpr
    intro w
    have hw : i.toLin' w ∈ W.map i.toLin' := by
      rw [h, ← hr]
      exact ⟨w,rfl⟩
    obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp hw
    exact hi he ▸ hy

end

variable {k : Type} [Field k] [TopologicalSpace k] [ContinuousAdd k] [ContinuousMul k] [TopologicalSpace Γ]

theorem continuous_embedding (R : Γ →* Mat k m) (hc : Continuous R)
    (u : Γ →* Mat k l) (i : Matrix (Fin m) (Fin l) k)
    (hi : Function.Injective i.mulVec) (hu : ∀ g, i * u g = R g * i) : Continuous u := by
  obtain ⟨t,ht⟩ := embedding_left hi
  have h : Continuous (fun g => t * (R g * i)) :=
    continuous_const.matrix_mul (hc.matrix_mul continuous_const)
  refine h.congr fun g => ?_
  rw [← hu, ← Matrix.mul_assoc, ht, Matrix.one_mul]

theorem range_pure (f : Γ →* J) (r : J →* Mat k m)
    (hss : ∀ P, stable r f.range P → ∃ Q, stable r f.range Q ∧ IsCompl P Q)
    (hfd : ∀ (l : ℕ) (u : Γ →* Mat k l) (i : Matrix (Fin m) (Fin l) k),
      Function.Injective i.mulVec → (∀ g, i * u g = r (f g) * i) → fd u)
    (hc : Continuous (r.comp f)) (g : Γ) (H : k → Prop)
    (hh : ∀ l (u : Γ →* Mat k l), Continuous u → irr u → fd u →
      ∀ x, (u g).charpoly.eval x = 0 → H x) :
    ∀ x, (r (f g)).charpoly.eval x = 0 → H x := by
  intro x hx
  obtain ⟨P,hP,⟨v,hv,hv₀,he⟩,hm⟩ := simple_root f r hss g x hx
  obtain ⟨l,u,i,hi,hu,hr⟩ := embed_stable (r.comp f) P (fun a => hP _ ⟨a,rfl⟩)
  refine hh l u (continuous_embedding _ hc u i hi hu) (embedded_irr f r P hm u i hi hu hr)
    (hfd l u i hi hu) x ((root_mulVec _ _).mpr ?_)
  rw [← hr] at hv
  obtain ⟨w,hw⟩ := LinearMap.mem_range.mp hv
  change i.mulVec w = v at hw
  refine ⟨w,fun h => hv₀ (hw.symm.trans (by rw [h, Matrix.mulVec_zero])),hi ?_⟩
  rw [Matrix.mulVec_mulVec, hu, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hw]
  exact he

end WeilNormalization
end
end
