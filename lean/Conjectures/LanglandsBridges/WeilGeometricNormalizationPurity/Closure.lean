import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Conjectures.LanglandsBridges.WeilGeometricNormalizationPurity.Components

/- 矩阵及其逆的坐标代数。证明交换子、幂条件和不变子空间可传到扎里斯基闭包，并计算几何单值群的连通分支。 -/

section
noncomputable section
namespace WeilNormalization

abbrev Mat (k : Type) (n : ℕ) := Matrix (Fin n) (Fin n) k
abbrev Key (n : ℕ) := Bool × Fin n × Fin n
variable {k J Γ : Type} [Field k] [Group J] [Group Γ] {n m : ℕ}

def pts (A : J →* Mat k n) (x : J) (t : Key n) : k :=
  if t.1 then A x t.2.1 t.2.2 else A (x⁻¹) t.2.1 t.2.2
def zar (A : J →* Mat k n) (B : Set J) : Subgroup J :=
  Subgroup.closure {x : J | ∀ p : MvPolynomial (Key n) k,
    ((∀ y ∈ B, MvPolynomial.eval (pts A y) p = 0) → MvPolynomial.eval (pts A x) p = 0)}
def stable (r : J →* Mat k m) (G : Subgroup J) (P : Submodule k (Fin m → k)) : Prop :=
  ∀ g ∈ G, ∀ x ∈ P, (r g).mulVec x ∈ P
def alg (A : J →* Mat k n) (r : J →* Mat k m) : Prop :=
  ∀ i j, ∃ P : MvPolynomial (Key n) k, ∀ g, r g i j = MvPolynomial.eval (pts A g) P
def irr (r : Γ →* Mat k m) : Prop :=
  ∀ P : Submodule k (Fin m → k),
    ((∀ g x, (x ∈ P → (r g).mulVec x ∈ P)) → P = ⊥ ∨ P = ⊤)
def fd (r : Γ →* Mat k m) : Prop :=
  ∃ e : ℕ, 0 < e ∧ ∀ g, (r g).det ^ e = 1

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization
open MvPolynomial
variable {k J : Type} [Field k] [Group J] {n : ℕ} {A : J →* Mat k n}

/-- A function in the coordinate algebra of the fixed matrix embedding. -/
def Reg (A : J →* Mat k n) (f : J → k) : Prop :=
  ∃ p : MvPolynomial (Key n) k, ∀ g, f g = eval (pts A g) p

variable {f h : J → k}

theorem reg_const (c : k) : Reg A (fun _ => c) :=
  ⟨C c, fun _ => (eval_C _).symm⟩

theorem Reg.add (hf : Reg A f) (hh : Reg A h) : Reg A (fun x => f x + h x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hh
  exact ⟨p + q, fun x => by simp only [hp, hq, map_add]⟩

theorem Reg.sub (hf : Reg A f) (hh : Reg A h) : Reg A (fun x => f x - h x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hh
  exact ⟨p - q, fun x => by simp only [hp, hq, map_sub]⟩

theorem Reg.mul (hf : Reg A f) (hh : Reg A h) : Reg A (fun x => f x * h x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hh
  exact ⟨p * q, fun x => by simp only [hp, hq, map_mul]⟩

theorem reg_sum {ι : Type} [Fintype ι] (t : J → ι → k)
    (ht : ∀ i, Reg A (fun x => t x i)) : Reg A (fun x => ∑ i, t x i) := by
  choose p hp using ht
  exact ⟨∑ i, p i, fun x => by simp only [map_sum, hp]⟩

def Pol (A : J →* Mat k n) (u : J → J) : Prop :=
  ∀ i, Reg A (fun x => pts A (u x) i)

variable {u v : J → J}

theorem pol_id : Pol A (fun x => x) :=
  fun i => ⟨X i, fun _ => (eval_X _).symm⟩

theorem alg_self (A : J →* Mat k n) : alg A A :=
  fun i j => pol_id (A := A) (true, i, j)

theorem pol_const (a : J) : Pol A (fun _ => a) :=
  fun i => reg_const (pts A a i)

theorem Pol.inv (hu : Pol A u) : Pol A (fun x => (u x)⁻¹) := by
  rintro ⟨b,i,j⟩
  cases b
  · simpa only [pts, Bool.false_eq_true, ↓reduceIte, inv_inv] using hu (true,i,j)
  · exact hu (false,i,j)

theorem Pol.product (hu : Pol A u) (hv : Pol A v) (i j : Fin n) :
    Reg A (fun x => A (u x * v x) i j) := by
  simp only [map_mul, Matrix.mul_apply]
  exact reg_sum _ (fun a => (hu (true,i,a)).mul (hv (true,a,j)))

theorem Pol.mul (hu : Pol A u) (hv : Pol A v) : Pol A (fun x => u x * v x) := by
  rintro ⟨b,i,j⟩
  cases b
  · simp only [pts, Bool.false_eq_true, ↓reduceIte, mul_inv_rev]
    exact hv.inv.product hu.inv i j
  · exact hu.product hv i j

theorem Pol.pow (hu : Pol A u) (m : ℕ) : Pol A (fun x => (u x)^m) := by
  induction m with
  | zero => simpa only [pow_zero] using (pol_const (A := A) 1)
  | succ m ih => simp only [pow_succ]; exact ih.mul hu

theorem Pol.eval_reg (hu : Pol A u) (p : MvPolynomial (Key n) k) :
    Reg A (fun x => eval (pts A (u x)) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact reg_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (hu i)

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization
open MvPolynomial
variable {k J : Type} [Field k] [Group J] {n : ℕ} {A : J →* Mat k n}
  {B E : Set J} {G H : Subgroup J} {x : J}

def Zmem (A : J →* Mat k n) (B : Set J) (x : J) : Prop :=
  ∀ p : MvPolynomial (Key n) k,
    (∀ y ∈ B, eval (pts A y) p = 0) → eval (pts A x) p = 0

theorem Zmem.of_mem (hx : x ∈ B) : Zmem A B x :=
  fun _ hp => hp x hx

theorem Zmem.zero (hx : Zmem A B x) {f : J → k} (hf : Reg A f)
    (hz : ∀ y ∈ B, f y = 0) : f x = 0 := by
  obtain ⟨p,hp⟩ := hf
  rw [hp]
  exact hx p fun y hy => (hp y).symm.trans (hz y hy)

theorem Zmem.eq (hx : Zmem A B x) {f h : J → k} (hf : Reg A f) (hh : Reg A h)
    (he : ∀ y ∈ B, f y = h y) : f x = h x :=
  sub_eq_zero.mp (hx.zero (hf.sub hh) fun y hy => sub_eq_zero.mpr (he y hy))

theorem Zmem.map (hx : Zmem A B x) {u : J → J} (hu : Pol A u)
    (he : ∀ y ∈ B, Zmem A E (u y)) : Zmem A E (u x) :=
  fun p hp => hx.zero (hu.eval_reg p) fun y hy => he y hy p hp

theorem subset_zar (A : J →* Mat k n) (B : Set J) : B ⊆ zar A B :=
  fun _ hx => Subgroup.subset_closure (Zmem.of_mem hx)

theorem zar_mono (A : J →* Mat k n) (h : B ⊆ E) : zar A B ≤ zar A E :=
  Subgroup.closure_mono fun _ hx p hp => hx p fun y hy => hp y (h hy)

theorem Zmem.prod {a b : J} (ha : Zmem A (G : Set J) a) (hb : Zmem A (G : Set J) b) :
    Zmem A (G : Set J) (a * b) := by
  refine ha.map (u := fun t => t * b) (pol_id.mul (pol_const b)) ?_
  intro c hc
  refine hb.map (u := fun t => c * t) ((pol_const c).mul pol_id) ?_
  exact fun _ hd => Zmem.of_mem (G.mul_mem hc hd)

/-- For a subgroup the polynomial vanishing locus is itself a subgroup. -/
theorem mem_zar : x ∈ zar A (G : Set J) ↔ Zmem A (G : Set J) x := by
  let L : Subgroup J := {
    carrier := {y | Zmem A (G : Set J) y}
    one_mem' := Zmem.of_mem G.one_mem
    inv_mem' := fun {a} ha => Zmem.map (E := (G : Set J)) (A := A) ha pol_id.inv fun _ hb =>
      Zmem.of_mem (G.inv_mem hb)
    mul_mem' := fun {_ _} ha hb => Zmem.prod (G := G) ha hb }
  have h : zar A (G : Set J) ≤ L := (Subgroup.closure_le _).mpr fun _ hy => hy
  exact ⟨fun hx => h hx, fun hx => Subgroup.subset_closure hx⟩

theorem zar_zar (A : J →* Mat k n) (G : Subgroup J) :
    zar A (zar A (G : Set J) : Set J) = zar A (G : Set J) := by
  refine le_antisymm ?_ (subset_zar _ _)
  intro y hy
  exact mem_zar.mpr fun p hp => mem_zar.mp hy p fun z hz => mem_zar.mp hz p hp

theorem zar_top (A : J →* Mat k n) : zar A (↑(⊤ : Subgroup J) : Set J) = ⊤ :=
  top_unique (subset_zar _ _)

theorem map_zar {u : J → J} (hu : Pol A u)
    (h : ∀ y ∈ G, u y ∈ H) (hc : zar A (H : Set J) = H)
    (hx : x ∈ zar A (G : Set J)) : u x ∈ H := by
  rw [← hc]
  exact mem_zar.mpr ((mem_zar.mp hx).map hu fun y hy => Zmem.of_mem (h y hy))

theorem zar_pow (hc : zar A (H : Set J) = H) {m : ℕ}
    (h : ∀ y ∈ G, y ^ m ∈ H) : ∀ y ∈ zar A (G : Set J), y ^ m ∈ H :=
  fun _ hx => map_zar (pol_id.pow m) h hc hx

theorem zar_cen (hinj : Function.Injective (pts A)) (hc : zar A (G : Set J) = G) :
    zar A (cen G : Set J) = cen G := by
  refine le_antisymm ?_ (subset_zar _ _)
  intro y hy
  refine ⟨(zar_mono A (show (cen G : Set J) ⊆ (G : Set J) from fun _ h => h.1)
    |>.trans hc.le) hy, Subgroup.mem_centralizer_iff.mpr ?_⟩
  intro x hx
  apply hinj
  funext i
  apply (mem_zar.mp hy).eq (((pol_const x).mul pol_id) i) ((pol_id.mul (pol_const x)) i)
  intro z hz
  exact congrArg (fun r => pts A r i) (Subgroup.mem_centralizer_iff.mp hz.2 x hx)

theorem der_zar_le (hc : zar A (H : Set J) = H) (h : der G ≤ H) :
    der (zar A (G : Set J)) ≤ H := by
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨a,ha,b,hb,rfl⟩
  refine map_zar (x := a) (u := fun x => x*b*x⁻¹*b⁻¹)
    (((pol_id.mul (pol_const b)).mul pol_id.inv).mul (pol_const b⁻¹)) ?_ hc ha
  intro c hcg
  refine map_zar (x := b) (u := fun x => c*x*c⁻¹*x⁻¹)
    ((((pol_const c).mul pol_id).mul (pol_const c⁻¹)).mul pol_id.inv) ?_ hc hb
  exact fun e he => h (Subgroup.subset_closure ⟨c,hcg,e,he,rfl⟩)

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization
variable {k J : Type} [Field k] [Group J] {n m : ℕ} {A : J →* Mat k n}
  {r : J →* Mat k m} {G : Subgroup J}

theorem reg_mulVec (M : J → Mat k m) (v : J → Fin m → k)
    (hM : ∀ i j, Reg A (fun y => M y i j)) (hv : ∀ j, Reg A (fun y => v y j))
    (i : Fin m) : Reg A (fun y => (M y).mulVec (v y) i) := by
  simp only [Matrix.mulVec, dotProduct]
  exact reg_sum _ (fun j => (hM i j).mul (hv j))

/-- The invariant subspaces of an algebraic representation depend only on the
Zariski closure of the acting subgroup. -/
theorem stable_zar (hr : alg A r) (P : Submodule k (Fin m → k))
    (hP : stable r G P) : stable r (zar A (G : Set J)) P := by
  intro y hy x hx
  obtain ⟨Q,hQ⟩ := P.exists_isCompl
  let L := Q.projection P hQ.symm
  apply (Submodule.projection_apply_eq_zero_iff hQ.symm).mp
  funext i
  let v : J → Fin m → k := fun z => (r z).mulVec x
  have hv : ∀ j, Reg A (fun z => v z j) :=
    reg_mulVec r (fun _ => x) hr (fun _ => reg_const _)
  have hf : Reg A (fun z => L (v z) i) := by
    have hm := reg_mulVec (A := A) (fun _ => LinearMap.toMatrix' L) v
      (fun _ _ => reg_const _) hv i
    simpa only [LinearMap.toMatrix'_mulVec] using hm
  refine (mem_zar.mp hy).zero hf ?_
  intro z hz
  exact congrFun (Submodule.projection_apply_of_mem_right hQ.symm (hP z hz x hx)) i

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization
open MvPolynomial
variable {k J Γ : Type} [NontriviallyNormedField k] [Group J] [TopologicalSpace J]
  [Group Γ] [TopologicalSpace Γ] {n m : ℕ} {A : J →* Mat k n}

theorem continuous_eval_pts (hc : Continuous (pts A)) (p : MvPolynomial (Key n) k) :
    Continuous (fun x => eval (pts A x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul ((continuous_apply i).comp hc)

theorem alg_continuous {r : J →* Mat k m} (hc : Continuous (pts A))
    (hr : alg A r) : Continuous r := by
  apply continuous_matrix
  intro i j
  obtain ⟨p,hp⟩ := hr i j
  simp only [hp]
  exact continuous_eval_pts hc p

theorem zar_extension (W : Subgroup Γ) (f : Γ →* J) (ψ : W →* J)
    (hc : Continuous (pts A)) (hW : Dense (W : Set Γ)) (hf : Continuous f)
    (he : ∀ w : W, f (w : Γ) = ψ w) :
    zar A (Set.range f) = zar A (Set.range ψ) := by
  refine le_antisymm ?_ (zar_mono A ?_)
  · change zar A (f.range : Set J) ≤ zar A (ψ.range : Set J)
    apply (Subgroup.closure_le _).mpr
    intro y hy
    refine mem_zar.mpr fun p hp => hy p ?_
    rintro _ ⟨x,rfl⟩
    have hclosed : IsClosed {g : Γ | eval (pts A (f g)) p = 0} :=
      isClosed_eq ((continuous_eval_pts hc p).comp hf) continuous_const
    refine closure_minimal ?_ hclosed (hW x)
    exact fun g hg => hp _ ⟨⟨g,hg⟩,(he ⟨g,hg⟩).symm⟩
  · rintro _ ⟨w,rfl⟩
    exact ⟨w,he w⟩

end WeilNormalization
end
end

section
noncomputable section
namespace WeilNormalization
variable {k W J : Type} [Field k] [Group W] [Group J] {n : ℕ}
  {A : J →* Mat k n} {d : W → ℤ}

theorem deg_one (hd : ∀ u v, d (u * v) = d u + d v) : d 1 = 0 := by
  have h := hd 1 1
  rw [one_mul] at h
  exact add_eq_left.mp h.symm

theorem deg_inv (hd : ∀ u v, d (u * v) = d u + d v) (w : W) : d w⁻¹ = -d w :=
  eq_neg_of_add_eq_zero_left (by rw [← hd, inv_mul_cancel, deg_one hd])

theorem deg_comm (hd : ∀ u v, d (u * v) = d u + d v) (u v : W) :
    d (u * v * u⁻¹ * v⁻¹) = 0 := by
  rw [hd, hd, hd, deg_inv hd, deg_inv hd]
  omega

def geo (d : W → ℤ) (hd : ∀ u v, d (u * v) = d u + d v) (ρ : W →* J) : Subgroup J where
  carrier := {x | ∃ g, d g = 0 ∧ ρ g = x}
  one_mem' := ⟨1,deg_one hd,map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    exact ⟨u*v,by rw [hd,hu,hv,zero_add],map_mul _ _ _⟩
  inv_mem' := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨u⁻¹,by rw [deg_inv hd,hu,neg_zero], map_inv _ _⟩

theorem der_geom (hd : ∀ u v, d (u * v) = d u + d v) (ρ : W →* J)
    (hρ : zar A (Set.range ρ) = ⊤) :
    der ⊤ ≤ zar A (geo d hd ρ : Set J) := by
  have he : zar A (ρ.range : Set J) = ⊤ := hρ
  rw [← he]
  apply der_zar_le (zar_zar _ _)
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
  apply subset_zar
  exact ⟨_,deg_comm hd u v, by rw [map_mul, map_mul, map_mul, map_inv, map_inv]⟩

theorem normal_of_der {N : Subgroup J} (h : der ⊤ ≤ N) : N.Normal := by
  constructor
  intro x hx y
  have hc : y*x*y⁻¹*x⁻¹ ∈ N :=
    h (Subgroup.subset_closure ⟨y, Subgroup.mem_top _, x, Subgroup.mem_top _, rfl⟩)
  simpa only [inv_mul_cancel_right] using N.mul_mem hc hx

theorem der_le_der_top (C : Subgroup J) : der C ≤ der ⊤ := by
  apply Subgroup.closure_mono
  rintro _ ⟨x,_,y,_,rfl⟩
  exact ⟨x, Subgroup.mem_top _, y, Subgroup.mem_top _, rfl⟩

def HasFiniteComponents (A : J →* Mat k n) : Prop :=
  ∀ G : Subgroup J, fi G (conn G) ∨ zar A (G : Set J) ≠ G

theorem HasFiniteComponents.closed (h : HasFiniteComponents A)
    {G : Subgroup J} (hG : zar A (G : Set J) = G) : fi G (conn G) :=
  (h G).resolve_right (not_not.mpr hG)

theorem HasFiniteComponents.range (h : HasFiniteComponents A) (η : W →* J) :
    fi (zar A (Set.range η)) (conn (zar A (Set.range η))) :=
  h.closed (zar_zar _ η.range)

theorem conn_geo (hd : ∀ u v, d (u * v) = d u + d v) (ρ : W →* J)
    (hρ : zar A (Set.range ρ) = ⊤) {C D : Subgroup J} (hc : fi ⊤ C)
    (hdc : D = der C) (hconn : conn D = D) (hclosed : zar A (D : Set J) = D)
    (he : ∃ m : ℕ, 0 < m ∧ ∀ w, d w = 0 → ρ w ^ m ∈ D) :
    conn (zar A (geo d hd ρ : Set J)) = D := by
  apply component_eq hc hdc hconn (hdc.le.trans ((der_le_der_top C).trans (der_geom hd ρ hρ)))
  obtain ⟨m,hm,hpow⟩ := he
  refine ⟨m,hm,zar_pow hclosed ?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact hpow w hw

theorem geo_le_zar_range (hd : ∀ u v, d (u * v) = d u + d v) (ρ η : W →* J)
    (he : ∀ w, d w = 0 → η w = ρ w) :
    zar A (geo d hd ρ : Set J) ≤ zar A (Set.range η) := by
  apply zar_mono
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨w,he w hw⟩

/-- If the geometric component is a closed derived group, equality of connected
components can be tested by finiteness in the geometric quotient. -/
theorem conn_iff_fi {C D N : Subgroup J}
    (hfin : HasFiniteComponents A) (hc : fi ⊤ C) (hdc : D = der C)
    (hconn : conn D = D) (hclosed : zar A (D : Set J) = D)
    (hDN : D ≤ N) (hfi : fi N D)
    (η : W →* J) (hη : N ≤ zar A (Set.range η)) :
    conn (zar A (Set.range η)) = D ↔ fi η.range N := by
  have hle : η.range ≤ zar A (Set.range η) := subset_zar _ _
  constructor
  · intro he
    have hf := hfin.range η
    rw [he] at hf
    obtain ⟨B,hB⟩ := fi_restrict hf hle
    refine ⟨B, fun y hy => ?_⟩
    obtain ⟨b,hb,h⟩ := hB y hy
    exact ⟨b,hb,hDN h⟩
  · intro hf
    apply component_eq hc hdc hconn (hDN.trans hη)
    obtain ⟨m,hm,hpow⟩ := fi_pow (fi_trans hf hfi)
    exact ⟨m,hm,zar_pow (G := η.range) hclosed hpow⟩

end WeilNormalization
end
end
