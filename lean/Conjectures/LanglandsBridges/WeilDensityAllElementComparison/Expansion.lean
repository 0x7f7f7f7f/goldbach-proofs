import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.TypeTags.Hom
import Conjectures.LanglandsBridges.ValuationSeparation
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Conjectures.LanglandsBridges.WeilDensityAllElementComparison.Cyclic
import Conjectures.LanglandsBridges.WeilDensityAllElementComparison.Extension
import Conjectures.LanglandsBridges.WeilDensityAllElementComparison.Characters

/- 矩阵元的次数展开。对可展开向量的稳定补空间取特征向量，合并相同绝对值的项后应用社区的赋值分离定理。 -/

section
noncomputable section
namespace WeilDensityComparison
variable {W G k : Type} [Group W] [Group G] [TopologicalSpace G]
  [NormedField k]
  {i : W →* G} {d : W →* Multiplicative ℤ} {f g : W → k}

def degree (d : W →* Multiplicative ℤ) (w : W) : ℤ := (d w).toAdd

theorem degree_mul (d : W →* Multiplicative ℤ) (x y : W) :
    degree d (x*y) = degree d x + degree d y := by rw [degree,map_mul]; rfl

/-- An exponential polynomial in the degree, with coefficients on the compact group. -/
def Expansion (i : W →* G) (d : W →* Multiplicative ℤ) (f : W → k) : Prop :=
  ∃ (T : Type) (_ : Fintype T) (a : T → k) (F : T → G → k),
    (∀ t, a t ≠ 0) ∧ (∀ t, Continuous (F t)) ∧
    ∀ w, f w = ∑ t, a t ^ degree d w * F t (i w)

theorem expansion_atom (i : W →* G) (d : W →* Multiplicative ℤ)
    {a : k} (ha : a ≠ 0) (F : G → k) (hc : Continuous F) :
    Expansion i d (fun w => a ^ degree d w * F (i w)) :=
  ⟨Unit,inferInstance,fun _ => a,fun _ => F,fun _ => ha,fun _ => hc,fun _ => by simp⟩

theorem expansion_const (c : k) : Expansion i d (fun _ => c) := by
  simpa only [one_zpow,one_mul] using
    expansion_atom i d (one_ne_zero : (1 : k) ≠ 0) (fun _ => c) continuous_const

theorem Expansion.add (hf : Expansion i d f) (hg : Expansion i d g) :
    Expansion i d (fun x => f x + g x) := by
  obtain ⟨T,hT,a,F,ha,hF,he⟩ := hf
  obtain ⟨U,hU,b,H,hb,hH,hj⟩ := hg
  refine ⟨T ⊕ U,inferInstance,Sum.elim a b,Sum.elim F H,?_,?_,?_⟩
  · exact fun t => Sum.rec ha hb t
  · exact fun t => Sum.rec hF hH t
  · intro w
    dsimp only
    rw [Fintype.sum_sum_type,he,hj]
    rfl

theorem Expansion.mul (hf : Expansion i d f) (hg : Expansion i d g) :
    Expansion i d (fun x => f x * g x) := by
  obtain ⟨T,hT,a,F,ha,hF,he⟩ := hf
  obtain ⟨U,hU,b,H,hb,hH,hj⟩ := hg
  refine ⟨T × U,inferInstance,fun t => a t.1 * b t.2,
    fun t x => F t.1 x * H t.2 x, fun t => mul_ne_zero (ha _) (hb _),
    fun _ => (hF _).mul (hH _),?_⟩
  intro w
  dsimp only
  rw [Fintype.sum_prod_type,he,hj,Finset.sum_mul_sum]
  dsimp only
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    rw [mul_zpow, mul_mul_mul_comm]

theorem Expansion.sub (hf : Expansion i d f) (hg : Expansion i d g) :
    Expansion i d (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((expansion_const (-1)).mul hg)

theorem Expansion.right [IsTopologicalGroup G] (hf : Expansion i d f) (v : W) :
    Expansion i d (fun w => f (w * v)) := by
  obtain ⟨T,hT,a,F,ha,hF,he⟩ := hf
  refine ⟨T,hT,a,fun t y => a t ^ degree d v * F t (y * i v),ha,?_,?_⟩
  · exact fun t => continuous_const.mul ((hF t).comp (continuous_id.mul continuous_const))
  · intro w
    dsimp only
    rw [he, map_mul, degree_mul]
    exact Finset.sum_congr rfl fun t _ => by rw [zpow_add₀ (ha t),mul_assoc]

theorem expansion_sum {T : Type} [Fintype T] (F : W → T → k)
    (h : ∀ t, Expansion i d (fun w => F w t)) : Expansion i d (fun w => ∑ t, F w t) := by
  classical
  suffices ∀ S : Finset T, Expansion i d (fun w => ∑ t ∈ S, F w t) from this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact expansion_const _
  | @insert a S ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih

theorem expansion_eval {T : Type} (F : W → T → k) (p : MvPolynomial T k)
    (h : ∀ t, Expansion i d (fun w => F w t)) :
    Expansion i d (fun w => MvPolynomial.eval (F w) p) := by
  induction p using MvPolynomial.induction_on with
  | C x => simp only [MvPolynomial.eval_C]; exact expansion_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p t hp => simp only [map_mul,MvPolynomial.eval_X]; exact hp.mul (h t)

end WeilDensityComparison
end
end

section
noncomputable section
namespace WeilDensityComparison

variable {W G k : Type} [Group W] [Group G] [TopologicalSpace G] [NormedField k]
  {i : W →* G} {d : W →* Multiplicative ℤ} {f : W → k}

def PowerExtension (k : Type) [NormedField k] (i : W →* G) (d : W →* Multiplicative ℤ) : Prop :=
  ∀ x : k, ‖x‖ = 1 → ∃ F : G → k, Continuous F ∧ ∀ w, F (i w) = x ^ degree d w

/-- Fold all equal absolute values into one coefficient. -/
theorem Expansion.distinct (hf : Expansion i d f) (hu : PowerExtension k i d) :
    ∃ (T : Type) (_ : Fintype T) (a : T → k) (F : T → G → k),
      (∀ t, a t ≠ 0) ∧ Function.Injective (fun t => ‖a t‖) ∧ (∀ t, Continuous (F t)) ∧
      ∀ w, f w = ∑ t, a t ^ degree d w * F t (i w) := by
  classical
  obtain ⟨T,ht,a,F,ha,hF,he⟩ := hf
  let U := Set.range (fun t => ‖a t‖)
  let b : T → U := fun t => ⟨_, Set.mem_range_self t⟩
  have hrep (u : U) : ∃ t, ‖a t‖ = u.val := u.property
  choose s hs using hrep
  have hinj : Function.Injective (fun u => ‖a (s u)‖) := by
    intro u v h
    exact Subtype.ext ((hs u).symm.trans (h.trans (hs v)))
  have hunit (t : T) : ‖a t / a (s (b t))‖ = 1 := by
    rw [norm_div,hs]
    exact div_self (norm_ne_zero_iff.mpr (ha t))
  choose R hR hr using fun t => hu _ (hunit t)
  let H : U → G → k := fun u x =>
    ∑ t ∈ Finset.univ.filter (fun t => b t = u), R t x * F t x
  let _ : Fintype U := Fintype.ofFinite U
  refine ⟨U,inferInstance,fun u => a (s u),H,fun u => ha _,hinj,?_,?_⟩
  · intro u
    exact continuous_finsetSum _ (fun t _ => (hR t).mul (hF t))
  intro w
  dsimp only
  rw [he,← Finset.sum_fiberwise Finset.univ b]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold H
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := (Finset.mem_filter.mp ht).2
  rw [hr,ht',← mul_assoc,← mul_zpow,mul_div_cancel₀ _ (ha _)]

theorem Expansion.vanish [CompactSpace G] (hf : Expansion i d f)
    (hu : PowerExtension k i d)
    (hd : ∀ O : Set G, IsOpen O → O.Nonempty → ∀ N : ℕ,
      ∃ w, i w ∈ O ∧ (N : ℤ) ≤ degree d w ∧ f w = 0) : ∀ w, f w = 0 := by
  obtain ⟨T,ht,a,F,ha,hinj,hF,he⟩ := hf.distinct hu
  let S := {w : W // 0 ≤ degree d w ∧ f w = 0}
  let D : S → ℕ := fun w => (degree d w.val).toNat
  have hD (w : S) : (D w : ℤ) = degree d w.val := Int.toNat_of_nonneg w.property.1
  have hzero : ∀ t y, F t y = 0 := by
    apply Conjectures.LanglandsBridges.ValuationSeparation k G T S (fun w => i w.val)
      D a F ha hinj hF
    · intro O hO hne N
      obtain ⟨w,hw,hle,hf⟩ := hd O hO hne N
      let v : S := ⟨w,(Int.natCast_nonneg N).trans hle,hf⟩
      refine ⟨v,hw,?_⟩
      change N ≤ (degree d w).toNat
      omega
    · intro s
      have h := he s.val
      rw [s.property.2] at h
      simp only [← hD s,zpow_natCast] at h
      exact h.symm
  intro w
  rw [he]
  simp only [hzero, mul_zero, Finset.sum_const_zero]

end WeilDensityComparison
end
end

section
noncomputable section
namespace WeilDensityComparison
open Cyclic
open scoped Topology
variable {W G k : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [NormedField k] {n : ℕ}

omit [TopologicalSpace W] [IsTopologicalGroup W] in
theorem degree_zero (d : W →* Multiplicative ℤ) : degree d 1 = 0 := by
  rw [degree,map_one]; rfl

omit [TopologicalSpace W] [IsTopologicalGroup W] in
theorem degree_pow {d : W →* Multiplicative ℤ} {z : W} (hz : degree d z = 1)
    (a : ℤ) : degree d (z ^ a) = a := by
  rw [degree, map_zpow, toAdd_zpow]
  change a • degree d z = a
  simp only [hz,zsmul_eq_mul,mul_one,Int.cast_id]

theorem continuous_degree {X : Type} [TopologicalSpace X] (d : W →* Multiplicative ℤ)
    (ho : IsOpen (d.ker : Set W)) (f : ℤ → X) :
    Continuous (fun w => f (degree d w)) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  have he : ∀ᶠ x in 𝓝 w, d (w⁻¹ * x) = 1 :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (ho.mem_nhds (show w⁻¹ * w ∈ d.ker by rw [inv_mul_cancel]; exact d.ker.one_mem))
  refine (show ContinuousAt (fun _ : W => f (degree d w)) w from continuousAt_const).congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy
  rw [map_mul, map_inv, inv_mul_eq_one] at hy
  simp only [degree, hy]

theorem power_extension {l : ℕ} [Fact l.Prime] [NormedAlgebra (Padic l) k]
    [Algebra.IsAlgebraic (Padic l) k] (i : W →* G) (hi : DenseRange i)
    (hlift : FiniteLift i) (d : W →* Multiplicative ℤ) (ho : IsOpen (d.ker : Set W)) :
    PowerExtension k i d := by
  intro x hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  let _ : IsUltrametricDist k :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (ultra l k)
  let R : W →* k := {
    toFun := fun w => x ^ degree d w
    map_one' := by rw [degree_zero,zpow_zero]
    map_mul' := fun u v => by rw [degree_mul,zpow_add₀ hx0] }
  obtain ⟨K,hK,h⟩ := unit_powers_compact (l := l) x hx
  exact lift_monoid i hi hlift R (continuous_degree d ho (fun a => x ^ a))
    ⟨K,hK,fun _ => h _⟩

def scaled (R : W →* Mat k n) (d : W →* Multiplicative ℤ) (x : k) (hx : x ≠ 0) :
    W →* Mat k n where
  toFun w := (x ^ degree d w)⁻¹ • R w
  map_one' := by rw [degree_zero,zpow_zero,inv_one,map_one,one_smul]
  map_mul' u v := by
    rw [degree_mul,zpow_add₀ hx,map_mul,mul_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

theorem bounded_scaled (R : W →* Mat k n) (d : W →* Multiplicative ℤ)
    (z : W) (hz : degree d z = 1) (x : k) (hx : x ≠ 0)
    (hc : Continuous R) (hk : IsCompact (d.ker : Set W))
    (ho : IsOpen (d.ker : Set W))
    (hp : InCompact (fun a : ℤ => (x ^ a)⁻¹ • R (z ^ a))) :
    Continuous (scaled R d x hx) ∧
    ∃ C : Set (Mat k n), IsCompact C ∧ ∀ w, scaled R d x hx w ∈ C := by
  let σ := scaled R d x hx
  have hσ : Continuous σ := continuous_matrix fun i j =>
    (continuous_degree d ho (fun a => (x ^ a)⁻¹)).mul (hc.matrix_elem i j)
  obtain ⟨C,hC,h⟩ := hp
  have hm : Continuous (fun y : Mat k n × Mat k n => y.1 * y.2) := continuous_mul
  refine ⟨hσ,_, ((hk.image hσ).prod hC).image hm, fun w => ?_⟩
  let a := degree d w
  have he : w * (z ^ a)⁻¹ ∈ d.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,mul_inv_eq_one]
    exact Multiplicative.toAdd.injective (degree_pow hz a).symm
  refine ⟨(σ (w * (z ^ a)⁻¹),σ (z ^ a)),⟨⟨_,he,rfl⟩,?_⟩,?_⟩
  · change (x ^ degree d (z ^ a))⁻¹ • R (z ^ a) ∈ C
    rw [degree_pow hz]
    exact h a
  · change σ (w * (z ^ a)⁻¹) * σ (z ^ a) = σ w
    rw [← map_mul,inv_mul_cancel_right]

end WeilDensityComparison
end
end

section
noncomputable section
namespace WeilDensityComparison
open Cyclic
variable {W G k : Type} [Group W] [Group G] [TopologicalSpace G] [NormedField k]
  {n m : ℕ} {i : W →* G} {d : W →* Multiplicative ℤ}

theorem expansion_mulVec (R : W → Matrix (Fin n) (Fin m) k)
    (v : W → Fin m → k)
    (hR : ∀ a b, Expansion i d (fun w => R w a b))
    (hv : ∀ b, Expansion i d (fun w => v w b)) (a : Fin n) :
    Expansion i d (fun w => (R w).mulVec (v w) a) := by
  simp only [Matrix.mulVec,dotProduct]
  exact expansion_sum _ fun b => (hR a b).mul (hv b)

def goodSpace (i : W →* G) (d : W →* Multiplicative ℤ) (R : W →* Mat k n) :
    Submodule k (Fin n → k) := by
  refine Submodule.ofLinearComb {v | ∀ a, Expansion i d (fun w => (R w).mulVec v a)}
    ⟨0,?_⟩ ?_
  · intro a
    simp only [Matrix.mulVec_zero,Pi.zero_apply]
    exact expansion_const _
  · intro v hv u hu c b a
    simp only [Matrix.mulVec_add,Pi.add_apply,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
    exact ((expansion_const c).mul (hv a)).add ((expansion_const b).mul (hu a))

theorem good_stable [IsTopologicalGroup G] (i : W →* G) (d : W →* Multiplicative ℤ)
    (R : W →* Mat k n) (g : W) (v : Fin n → k) (hv : v ∈ goodSpace i d R) :
    (R g).mulVec v ∈ goodSpace i d R := by
  intro a
  simpa only [map_mul,Matrix.mulVec_mulVec] using (hv a).right g

theorem same_on_subspace (R : W →* Mat k n) (U : W →* Mat k m)
    (t : Matrix (Fin n) (Fin m) k) (hu : ∀ w, t * U w = R w * t)
    (hU : ∀ a b, Expansion i d (fun w => U w a b)) :
    LinearMap.range t.toLin' ≤ goodSpace i d R := by
  rintro _ ⟨v,rfl⟩ a
  have h1 := expansion_mulVec U (fun _ => v) hU (fun b => expansion_const _)
  have h2 := expansion_mulVec (fun _ => t) (fun w => (U w).mulVec v)
    (fun _ _ => expansion_const _) h1 a
  simpa only [Matrix.toLin'_apply, Matrix.mulVec_mulVec,hu] using h2

theorem good_eq_top [IsTopologicalGroup G] [IsAlgClosed k]
    (i : W →* G) (d : W →* Multiplicative ℤ) (a : W →* (Mat k n)ˣ)
    (hs : ∀ T, stable a T → ∃ Q, stable a Q ∧ IsCompl T Q)
    (z : W) (he : ∀ v : Fin n → k, v ≠ 0 → ∀ x : k, (a z).val.mulVec v = x • v →
      v ∈ goodSpace i d ((Units.coeHom _ : (Mat k n)ˣ →* Mat k n).comp a)) :
    goodSpace i d ((Units.coeHom _ : (Mat k n)ˣ →* Mat k n).comp a) = ⊤ := by
  let R := (Units.coeHom _ : (Mat k n)ˣ →* Mat k n).comp a
  let P := goodSpace i d R
  obtain ⟨Q,hQ,hc⟩ := hs P (good_stable i d R)
  by_cases h : Q = ⊥
  · change P = ⊤
    simpa only [h,sup_bot_eq] using hc.sup_eq_top
  have : Nontrivial Q := Submodule.nontrivial_iff_ne_bot.mpr h
  let T : Module.End k Q := (R z).toLin'.restrict (hQ z)
  obtain ⟨x,hx⟩ := T.exists_eigenvalue
  obtain ⟨v,hv⟩ := hx.exists_hasEigenvector
  have hv0 : (v : Fin n → k) ≠ 0 := fun he => hv.2 (Subtype.ext he)
  have hvP : (v : Fin n → k) ∈ P := he v hv0 x (congrArg Subtype.val hv.apply_eq_smul)
  exact (hv0 (Submodule.disjoint_def.mp hc.disjoint _ hvP v.property)).elim

variable [TopologicalSpace W] [IsTopologicalGroup W] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G]

omit [IsTopologicalGroup W] in
theorem cont_restrict (R : W →* Mat k n) (U : W →* Mat k m) (hR : Continuous R)
    (t : Matrix (Fin n) (Fin m) k) (ht : Function.Injective t.mulVec)
    (hu : ∀ w, t * U w = R w * t) : Continuous U := by
  obtain ⟨s,hs⟩ := embedding_left ht
  have hc : Continuous (fun w => s * (R w * t)) :=
    continuous_const.matrix_mul (hR.matrix_mul continuous_const)
  refine hc.congr fun w => ?_
  rw [← hu, ← Matrix.mul_assoc, hs, Matrix.one_mul]

/-- A single eigenvector already gives an expandable orbit. Restrict to its
cyclic space, where dividing by its eigenvalue to the degree makes the image
relatively compact. -/
theorem eigenvector_good {l : ℕ} [Fact l.Prime] [NormedAlgebra (Padic l) k]
    (i : W →* G) (hi : DenseRange i) (hlift : FiniteLift i)
    (d : W →* Multiplicative ℤ) (ho : IsOpen (d.ker : Set W))
    (hk : IsCompact (d.ker : Set W)) (z : W) (hz : degree d z = 1)
    (R : W →* Mat k n) (hR : Continuous R)
    (v : Fin n → k) (hv : v ≠ 0) (x : k) (he : (R z).mulVec v = x • v) :
    v ∈ goodSpace i d R := by
  obtain ⟨hx,hp⟩ := zpow_eigenvector R v z x hv he
  obtain ⟨m,U,t,ht,hu,hr⟩ := embed_stable R _ (cyclic_stable R v)
  have hK : IsCompact (R '' {w | degree d w = 0}) := hk.image hR
  have hb : InCompact (fun a : ℤ => (x ^ a)⁻¹ • U (z ^ a)) := by
    apply compact_restriction R U t ht hu
    rw [hr]
    exact cyclic_compact R (degree d) (degree_mul d) hK v z x hp
  obtain ⟨hc,hcpt⟩ := bounded_scaled U d z hz x hx (cont_restrict R U hR t ht hu) hk ho hb
  have hU (a b : Fin m) : Expansion i d (fun w => U w a b) := by
    obtain ⟨F,hF,heF⟩ := extend_entry (l := l) i hi hlift _ hc hcpt a b
    have h (w : W) : x ^ degree d w * F (i w) = U w a b := by
      rw [heF]
      change x ^ degree d w * ((x ^ degree d w)⁻¹ * U w a b) = _
      rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hx), one_mul]
    simpa only [h] using expansion_atom i d hx F hF
  apply same_on_subspace R U t hu hU
  rw [hr]
  exact Submodule.subset_span ⟨1,by simp only [map_one,Matrix.one_mulVec]⟩

theorem all_entries {l : ℕ} [Fact l.Prime] [NormedAlgebra (Padic l) k] [IsAlgClosed k] (i : W →* G) (hi : DenseRange i)
    (hlift : FiniteLift i) (d : W →* Multiplicative ℤ)
    (ho : IsOpen (d.ker : Set W)) (hk : IsCompact (d.ker : Set W))
    (z : W) (hz : degree d z = 1) (a : W →* (Mat k n)ˣ)
    (hc : ∀ j b, Continuous (fun w => (a w).val j b))
    (hs : ∀ T, stable a T → ∃ Q, stable a Q ∧ IsCompl T Q)
    (j b : Fin n) : Expansion i d (fun w => (a w).val j b) := by
  let R := (Units.coeHom _ : (Mat k n)ˣ →* Mat k n).comp a
  have hR : Continuous R := continuous_matrix hc
  have htop := good_eq_top i d a hs z (eigenvector_good (l := l) i hi hlift d ho hk z hz R hR)
  have hv : Pi.single b (1 : k) ∈ goodSpace i d R := htop.ge (Submodule.mem_top)
  change Expansion i d (fun w => R w j b)
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using hv j

end WeilDensityComparison
end
end
