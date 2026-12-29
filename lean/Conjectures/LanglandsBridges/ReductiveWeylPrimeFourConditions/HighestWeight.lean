import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Reverse
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.MatrixGroup
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.OpenCell
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Curves
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Conjugacy

/- 单模的极端权线及其轨道，利用组成因子检测幺幂元。 -/

namespace LiuWeyl

noncomputable section
namespace WC
open WY WG

abbrev Vec (k : Type) (n : ℕ) := Fin n → k
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)}

def orbit (G : Set (M k n)) (R : M k n → M k d) (x : Vec k d) :=
  {y | ∃ g ∈ G, (R g).mulVec x = y}

structure Rep (G : Set (M k n)) (d : ℕ) where
  R : M k n → M k d
  idx : Fin d → Fin n
  one : R 1 = 1
  mul : ∀ g ∈ G, ∀ h ∈ G, R (g*h) = R g * R h
  poly : ∀ i j, ∃ f : P k n, ∀ g ∈ G, ev g f = R g i j
  tor : ∀ t, T G t → R t = Matrix.diagonal (fun i => t (idx i) (idx i))
  span : ∀ x ≠ 0, Submodule.span k (orbit G R x) = ⊤

def Stable (G : Set (M k n)) (A : Submodule k (Vec k n)) : Prop :=
  ∀ g ∈ G, ∀ x ∈ A, g.mulVec x ∈ A

structure Factor (G : Set (M k n)) (A B : Submodule k (Vec k n)) : Prop where
  up : Stable G A
  low : Stable G B
  lt : B < A
  max : ∀ C, Stable G C → B ≤ C → C ≤ A → C = B ∨ C = A

structure Coordinates (G : Set (M k n)) (A B : Submodule k (Vec k n)) (d : ℕ) where
  p : Vec k n →ₗ[k] Vec k d
  vec : Fin d → Vec k n
  idx : Fin d → Fin n
  mem : ∀ j, vec j ∈ A
  proj : ∀ j, p (vec j) = Pi.single j 1
  tor : ∀ t, T G t → ∀ j, t.mulVec (vec j) = t (idx j) (idx j) • vec j
  ker : ∀ x ∈ A, p x = 0 ↔ x ∈ B

theorem diagonal_vec {t : M k n} (ht : WY.diag t) (x : Vec k n) (i : Fin n) :
    t.mulVec x i = t i i * x i := by
  rw [diag_eq ht, Matrix.mulVec_diagonal, Matrix.diagonal_apply_eq]

def weightVec (G : Set (M k n)) (x : Vec k n) : Prop :=
  ∃ i : Fin n, ∀ t, T G t → t.mulVec x = t i i • x

variable {A B : Submodule k (Vec k n)}

theorem weight_induction {U : Submodule k (Vec k n)} (hA : Stable G A)
    (hU : ∀ x ∈ A, weightVec G x → x ∈ U) : A ≤ U := by
  classical
  have H (s : Finset (Fin n)) (x : Vec k n) (hx : x ∈ A)
      (hs : ∀ i, x i ≠ 0 → i ∈ s) : x ∈ U := by
    induction s using Finset.strongInductionOn generalizing x with
    | _ s ih =>
      by_cases hz : x = 0
      · rw [hz]
        exact U.zero_mem
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
      by_cases h : ∀ t, T G t → t.mulVec x = t i i • x
      · exact hU x hx ⟨i,h⟩
      push Not at h
      obtain ⟨t,ht,he⟩ := h
      obtain ⟨j,hj⟩ := Function.ne_iff.mp he
      rw [diagonal_vec ht.2, Pi.smul_apply, smul_eq_mul] at hj
      have hj' : x j ≠ 0 := fun h => hj (by rw [h,mul_zero,mul_zero])
      have hd : t j j ≠ t i i := fun h => hj (by rw [h])
      have step (a : Fin n) (ha : x a ≠ 0) : t.mulVec x - t a a • x ∈ U := by
        refine ih (s.erase a) (Finset.erase_ssubset (hs a ha)) _
          (A.sub_mem (hA _ ht.1 _ hx) (A.smul_mem _ hx)) ?_
        intro b hb
        rw [Pi.sub_apply, diagonal_vec ht.2, Pi.smul_apply, smul_eq_mul] at hb
        apply Finset.mem_erase.mpr
        refine ⟨fun e => hb (by rw [e,sub_self]),hs _ ?_⟩
        intro hz'
        exact hb (by rw [hz',mul_zero,mul_zero,sub_self])
      have hh := U.sub_mem (step i hi) (step j hj')
      rw [sub_sub_sub_cancel_left, ← sub_smul] at hh
      exact (U.smul_mem_iff (sub_ne_zero.mpr hd)).mp hh
  exact fun x hx => H Finset.univ x hx (fun _ _ => Finset.mem_univ _)

end WC
end

noncomputable section
namespace WC
open WY WG
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)}
variable {A B : Submodule k (Vec k n)}

theorem choose_coordinates (hA : Stable G A) (B : Submodule k (Vec k n)) :
    ∃ d, Nonempty (Coordinates G A B d) := by
  classical
  let C := B.comap A.subtype
  obtain ⟨p,hp⟩ := C.mkQ.exists_extend
  have hker (x : Vec k n) (hx : x ∈ A) : p x = 0 ↔ x ∈ B := by
    change p.comp A.subtype ⟨x,hx⟩ = 0 ↔ _
    rw [hp, ← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact Iff.rfl
  let s := p '' {x | x ∈ A ∧ weightVec G x}
  have hs : Submodule.span k s = ⊤ := by
    have he : A ≤ (Submodule.span k s).comap p :=
      weight_induction hA fun x hx hw => Submodule.subset_span ⟨x,⟨hx,hw⟩,rfl⟩
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := C.mkQ_surjective y
    rw [← hp]
    exact he x.property
  obtain ⟨t,hsub,ht,hi⟩ := exists_linearIndependent k s
  have hspan : ⊤ ≤ Submodule.span k (Set.range ((↑) : t → ↥A ⧸ C)) := by
    rw [Subtype.range_val, ht, hs]
  let b := Module.Basis.mk hi hspan
  have : Finite t := hi.finite
  let _ : Fintype t := Fintype.ofFinite t
  let r := b.reindex (Fintype.equivFin t)
  have hv (j : Fin (Fintype.card t)) :
      ∃ x ∈ A, p x = r j ∧ ∃ i : Fin n, ∀ a, T G a → a.mulVec x = a i i • x := by
    have hh : r j ∈ t := by
      rw [show r = b.reindex (Fintype.equivFin t) from rfl, Module.Basis.reindex_apply]
      unfold b
      rw [Module.Basis.mk_apply]
      exact ((Fintype.equivFin t).symm j).property
    obtain ⟨x,⟨hx,hw⟩,he⟩ := hsub hh
    exact ⟨x,hx,he,hw⟩
  choose v hmem hv' using hv
  choose idx heig using fun j => (hv' j).2
  refine ⟨Fintype.card t,⟨⟨r.equivFun.toLinearMap.comp p,v,idx,hmem,?_,
    fun _ ha j => heig j _ ha,?_⟩⟩⟩
  · intro j
    funext i
    change r.equivFun (p (v j)) i = _
    rw [(hv' j).1, Module.Basis.equivFun_self, Pi.single_apply]
    simp only [eq_comm]
  · intro x hx
    change r.equivFun (p x) = 0 ↔ _
    rw [map_eq_zero_iff _ r.equivFun.injective, hker x hx]

namespace Coordinates
variable (D : Coordinates G A B d)

def lift (x : Vec k d) : Vec k n := ∑ j, x j • D.vec j

theorem lift_mem (x : Vec k d) : D.lift x ∈ A :=
  A.sum_mem fun j _ => A.smul_mem _ (D.mem j)

theorem lift_right (x : Vec k d) : D.p (D.lift x) = x := by
  rw [lift, map_sum]
  funext i
  simp [D.proj,Finset.sum_apply,Pi.single_apply]

theorem split {x : Vec k n} (hx : x ∈ A) : x - D.lift (D.p x) ∈ B := by
  rw [← D.ker _ (A.sub_mem hx (D.lift_mem _)), map_sub, D.lift_right, sub_self]

def action (g : M k n) : M k d :=
  Matrix.of fun i j => D.p (g.mulVec (D.vec j)) i

theorem action_apply (g : M k n) (x : Vec k d) :
    (D.action g).mulVec x = D.p (g.mulVec (D.lift x)) := by
  rw [lift, Matrix.mulVec_sum, map_sum]
  funext i
  simp only [action, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
    Matrix.mulVec_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem equivariant (ha : Factor G A B) {g : M k n} (hg : g ∈ G)
    {x : Vec k n} (hx : x ∈ A) : (D.action g).mulVec (D.p x) = D.p (g.mulVec x) := by
  have hb := ha.low g hg _ (D.split hx)
  have eq := (D.ker _ (ha.lt.le hb)).mpr hb
  rw [Matrix.mulVec_sub, map_sub, sub_eq_zero] at eq
  exact (D.action_apply _ _).trans eq.symm

end Coordinates
end WC
end

noncomputable section
namespace WC
open WY WG
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)}
variable {A B : Submodule k (Vec k n)}

theorem orbit_stable (h : GroupData G) {R : M k n → M k d}
    (hm : ∀ g ∈ G, ∀ a ∈ G, R (g*a) = R g * R a)
    (x : Vec k d) {g : M k n} (hg : g ∈ G) :
    ∀ y ∈ Submodule.span k (orbit G R x), (R g).mulVec y ∈ Submodule.span k (orbit G R x) := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a,ha,rfl⟩ := hy
    apply Submodule.subset_span
    exact ⟨g*a,(h.group _ hg).2.2 _ ha,by rw [hm g hg a ha,Matrix.mulVec_mulVec]⟩
  | zero =>
    rw [Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ a hy

namespace Coordinates
variable (D : Coordinates G A B d)

theorem action_one : D.action 1 = 1 := by
  ext i j
  change D.p ((1 : M k n).mulVec (D.vec j)) i = _
  rw [Matrix.one_mulVec, D.proj, Pi.single_apply, Matrix.one_apply]

theorem action_mul (ha : Factor G A B) (g : M k n) (hg : g ∈ G) (a : M k n) (hu : a ∈ G) :
    D.action (g*a) = D.action g * D.action a := by
  ext i j
  have he := D.equivariant ha hg (ha.up _ hu _ (D.mem j))
  rw [Matrix.mulVec_mulVec] at he
  exact congrArg (fun v => v i) he.symm

theorem action_poly (i j : Fin d) :
    ∃ f : P k n, ∀ g ∈ G, ev g f = D.action g i j := by
  let q := LinearMap.toMatrix' D.p
  refine ⟨∑ r, MvPolynomial.C (q i r) * ∑ s,
    MvPolynomial.X (r,s) * MvPolynomial.C (D.vec j s), ?_⟩
  intro g _
  change _ = D.p (g.mulVec (D.vec j)) i
  rw [← LinearMap.toMatrix'_mulVec D.p]
  simp only [ev, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    coords, Algebra.algebraMap_self_apply, Matrix.mulVec, dotProduct,q]

theorem action_tor (t : M k n) (ht : T G t) :
    D.action t = Matrix.diagonal (fun i => t (D.idx i) (D.idx i)) := by
  ext i j
  change D.p (t.mulVec (D.vec j)) i = _
  rw [D.tor t ht, map_smul, D.proj, Pi.smul_apply, smul_eq_mul]
  by_cases he : i = j
  · subst j
    simp
  simp [he]

theorem action_span (h : GroupData G) (ha : Factor G A B) (x : Vec k d) (hx : x ≠ 0) :
    Submodule.span k (orbit G D.action x) = ⊤ := by
  let W := Submodule.span k (orbit G D.action x)
  let C := A ⊓ W.comap D.p
  have hc : Stable G C := by
    intro g hg y hy
    refine ⟨ha.up _ hg _ hy.1,?_⟩
    change D.p (g.mulVec y) ∈ W
    rw [← D.equivariant ha hg hy.1]
    exact orbit_stable h (D.action_mul ha) x hg _ hy.2
  have he : B ≤ C := by
    intro y hy
    refine ⟨ha.lt.le hy,?_⟩
    change D.p y ∈ W
    rw [(D.ker _ (ha.lt.le hy)).mpr hy]
    exact W.zero_mem
  have hx' : D.lift x ∈ C := by
    refine ⟨D.lift_mem _,?_⟩
    change D.p (D.lift x) ∈ W
    rw [D.lift_right]
    exact Submodule.subset_span ⟨1,h.one,by rw [D.action_one, Matrix.one_mulVec]⟩
  rcases ha.max C hc he inf_le_left with hB | hA
  · rw [hB] at hx'
    exact (hx ((D.lift_right x).symm.trans ((D.ker _ (D.lift_mem x)).mpr hx'))).elim
  apply top_unique
  intro y _
  have hy : D.lift y ∈ C := hA.symm ▸ D.lift_mem y
  have hh : D.p (D.lift y) ∈ W := hy.2
  rwa [D.lift_right] at hh

def rep (h : GroupData G) (ha : Factor G A B) : Rep G d where
  R := D.action
  idx := D.idx
  one := D.action_one
  mul := D.action_mul ha
  poly := D.action_poly
  tor := D.action_tor
  span := D.action_span h ha

theorem trivial (ha : Factor G A B) {g : M k n} (hg : g ∈ G) (ht : D.action g = 1)
    {x : Vec k n} (hx : x ∈ A) : (g-1).mulVec x ∈ B := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← D.ker _ (A.sub_mem (ha.up _ hg _ hx) hx),
    map_sub, ← D.equivariant ha hg hx, ht, Matrix.one_mulVec, sub_self]

end Coordinates
end WC
end

noncomputable section
namespace WC
open WY WG Module
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)}

def Reductive (G : Set (M k n)) :=
  ∀ N : Submonoid (M k n), (∀ x ∈ N, x ∈ G ∧ x⁻¹ ∈ N ∧ (x-1)^n = 0 ∧
    ∀ y ∈ G, y*x*y⁻¹ ∈ N) → ∀ x ∈ N, x = 1

theorem maximal_factor {A : Submodule k (Vec k n)} (hA : Stable G A) (h0 : A ≠ ⊥) :
    ∃ B, Factor G A B := by
  classical
  let prop (d : ℕ) := ∃ B : Submodule k (Vec k n), Stable G B ∧ B < A ∧ finrank k B = d
  let m := finrank k A
  have hb : Stable G (⊥ : Submodule k (Vec k n)) := by
    intro _ _ x hx
    simp only [Submodule.mem_bot] at *
    rw [hx, Matrix.mulVec_zero]
  have hs : prop 0 := ⟨⊥,hb,bot_lt_iff_ne_bot.mpr h0,by simp⟩
  obtain ⟨B,hB,hlt,he⟩ := Nat.findGreatest_spec (Nat.zero_le m) hs
  refine ⟨B,hA,hB,hlt,?_⟩
  intro C hC hBC hCA
  by_cases hcb : C = B
  · exact Or.inl hcb
  right
  by_contra hca
  have hcb' := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hBC (Ne.symm hcb))
  rw [he] at hcb'
  have hca' := lt_of_le_of_ne hCA hca
  exact Nat.findGreatest_is_greatest hcb' (Submodule.finrank_lt_finrank_of_lt hca').le
    ⟨C,hC,hca',rfl⟩

def kernel (h : GroupData G) : Submonoid (M k n) where
  carrier := {g | g ∈ G ∧ ∀ (d : ℕ) (V : Rep G d), V.R g = 1}
  one_mem' := ⟨h.one,fun _ V => V.one⟩
  mul_mem' := by
    intro x y hx hy
    exact ⟨(h.group _ hx.1).2.2 _ hy.1,fun d V => by
      rw [V.mul _ hx.1 _ hy.1, hx.2 d V, hy.2 d V, Matrix.one_mul]⟩

theorem Rep.mul_inv (V : Rep G d) (h : GroupData G) {g : M k n} (hg : g ∈ G) :
    V.R g * V.R g⁻¹ = 1 := by
  rw [← V.mul _ hg _ (h.group _ hg).2.1, Matrix.mul_nonsing_inv _ (h.det hg), V.one]

theorem Rep.inv_mul (V : Rep G d) (h : GroupData G) {g : M k n} (hg : g ∈ G) :
    V.R g⁻¹ * V.R g = 1 := by
  rw [← V.mul _ (h.group _ hg).2.1 _ hg, Matrix.nonsing_inv_mul _ (h.det hg), V.one]

theorem kernel_inv (h : GroupData G) {g : M k n} (hg : g ∈ kernel h) : g⁻¹ ∈ kernel h := by
  refine ⟨(h.group _ hg.1).2.1,?_⟩
  intro d V
  have he := V.mul_inv h hg.1
  rwa [hg.2 d V, Matrix.one_mul] at he

theorem kernel_conj (h : GroupData G) {x : M k n} (hx : x ∈ kernel h) {g : M k n}
    (hg : g ∈ G) : g*x*g⁻¹ ∈ kernel h := by
  have hx' := (h.group _ hg).2.2 _ hx.1
  have hg' := (h.group _ hg).2.1
  refine ⟨(h.group _ hx').2.2 _ hg',?_⟩
  intro d V
  rw [V.mul _ hx' _ hg', V.mul _ hg _ hx.1, hx.2 d V, Matrix.mul_one, V.mul_inv h hg]

theorem kernel_nil (h : GroupData G) {g : M k n} (hg : g ∈ kernel h) : (g-1)^n = 0 := by
  have step (m : ℕ) (A : Submodule k (Vec k n)) (hA : Stable G A) (hm : finrank k A ≤ m) :
      ∀ x ∈ A, ((g-1)^m).mulVec x = 0 := by
    induction m generalizing A with
    | zero =>
      have hbot : A = ⊥ := by
        by_contra hn
        have he := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hn)
        exact (Nat.not_lt_of_le hm) (Nat.lt_of_le_of_lt (Nat.zero_le _) he)
      intro x hx
      rw [hbot, Submodule.mem_bot] at hx
      rw [hx,Matrix.mulVec_zero]
    | succ m ih =>
      intro x hx
      by_cases hb : A = ⊥
      · rw [hb,Submodule.mem_bot] at hx
        rw [hx,Matrix.mulVec_zero]
      obtain ⟨B,ha⟩ := maximal_factor hA hb
      obtain ⟨d,⟨D⟩⟩ := choose_coordinates hA B
      have ht : D.action g = 1 := hg.2 d (D.rep h ha)
      have hn := Submodule.finrank_lt_finrank_of_lt ha.lt
      rw [pow_succ, ← Matrix.mulVec_mulVec]
      exact ih B ha.low (by omega) _ (D.trivial ha hg.1 ht hx)
  apply Matrix.mulVec_injective
  funext x
  rw [Matrix.zero_mulVec]
  exact step n ⊤ (fun _ _ _ _ => Submodule.mem_top) (by simp) x Submodule.mem_top

theorem simple_sep (h : GroupData G) (hred : Reductive G) {u : M k n}
    (hu : u ∈ G) (hne : u ≠ 1) : ∃ (d : ℕ) (V : Rep G d), V.R u ≠ 1 := by
  by_contra! he
  apply hne
  apply hred (kernel h) _ u ⟨hu,he⟩
  intro x hx
  exact ⟨hx.1,kernel_inv h hx,kernel_nil h hx,fun _ hg => kernel_conj h hx hg⟩

end WC
end

noncomputable section
namespace WC
open WY WG WN Polynomial
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)}
variable {w : Fin n → ℤ} {g : M k n}

def Generic (G : Set (M k n)) (w : Fin n → ℤ) : Prop :=
  ∀ i j, w i = w j → ∀ v, co G v → v i = v j

theorem Generic.neg (hw : Generic G w) : Generic G (-w) :=
  fun i j he => hw i j (neg_injective he)

def ray (w : Fin n → ℤ) (g : M k n) (t : k) : M k n :=
  Matrix.of fun i j => g i j * t ^ (w i - w j).toNat

theorem ray_co (hh : High w 0 g) (c : kˣ) :
    ray w g c = pt w c * g * pt w c⁻¹ := by
  ext i j
  rw [ray,Matrix.of_apply, pt,pt,Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases he : w i - w j < 0
  · rw [hh i j he,zero_mul,mul_zero,zero_mul]
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (le_of_not_gt he),
    zpow_sub,inv_zpow,Units.val_mul]
  ring

theorem ray_mem (h : GroupData G) (hw : co G w) (hg : g ∈ G) (hh : High w 0 g)
    (c : kˣ) : ray w g c ∈ G := by
  rw [ray_co hh]
  exact (h.group _ ((h.group _ (hw c)).2.2 _ hg)).2.2 _ (hw c⁻¹)

theorem ray_poly (w : Fin n → ℤ) (g : M k n) (f : P k n) :
    ∃ p : k[X], ∀ t, p.eval t = ev (ray w g t) f := by
  let r : M k[X] n := Matrix.of fun i j => C (g i j) * X ^ (w i - w j).toNat
  refine ⟨ev r f,?_⟩
  intro t
  have he : r.map (aeval t) = ray w g t := by
    ext i j
    simp [r,ray]
  change aeval t (ev r f) = _
  rw [ev_map,he]

theorem ray_eq [Infinite k] {f : P k n} {a : k} {m : ℕ}
    (h : ∀ c : kˣ, ev (ray w g c) f * (c : k)^m = a) :
    ev (ray w g 0) f * (0 : k)^m = a := by
  obtain ⟨p,hp⟩ := ray_poly w g f
  have he : p*X^m = C a := by
    apply eq_of_infinite_eval_eq
    apply ((Set.infinite_univ (α:=k)).sdiff (Set.finite_singleton 0)).mono
    intro z hz
    change eval z _ = eval z _
    rw [eval_mul,eval_pow,eval_X,hp,eval_C]
    exact h (Units.mk0 z hz.2)
  simpa only [eval_mul,eval_pow,eval_X,hp,eval_C] using congrArg (Polynomial.eval (0:k)) he

theorem ray_const [Infinite k] {f : P k n} {a : k} (h : ∀ c : kˣ, ev (ray w g c) f = a) :
    ev (ray w g 0) f = a := by
  simpa only [pow_zero, mul_one] using
    ray_eq (w:=w) (g:=g) (f:=f) (a:=a) (m:=0) (fun c => by rw [h,pow_zero,mul_one])

theorem ray_limit [Infinite k] (h : GroupData G) (hc : closed G)
    (hw : co G w) (hg : g ∈ G) (hh : High w 0 g) : ray w g 0 ∈ G := by
  apply hc
  · rw [Matrix.isUnit_iff_isUnit_det]
    have he : (ray w g 0).det = g.det := by
      have hdet (x : M k n) : ev x (genericMatrix k n).det = x.det := by
        rw [AlgHom.map_det,generic_eval]
      rw [← hdet]
      apply ray_const
      intro c
      have h1 : pt w c * pt w c⁻¹ = 1 := by
        rw [pt,pt, Matrix.diagonal_mul_diagonal]
        simp only [inv_zpow, ← Units.val_mul, mul_inv_cancel, Units.val_one]
        exact Matrix.diagonal_one
      rw [hdet,ray_co hh, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
        ← Matrix.det_mul,h1,Matrix.det_one,one_mul]
    rw [he]
    exact h.det hg
  · intro f hf
    exact ray_const fun c => rational_point (ray_mem h hw hg hh c) f hf

theorem ray_diag [Infinite k] (h : GroupData G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hw : co G w) (hw' : Generic G w)
    (hg : g ∈ G) (hh : High w 0 g) : T G (ray w g 0) := by
  have h0 := ray_limit h hc hw hg hh
  refine ⟨h0,(fixed_co_iff_diag ht hm h0).mp ?_⟩
  intro v hv i j he
  have hn : w i ≠ w j := fun e => he (hw' i j e v hv)
  rw [ray,Matrix.of_apply]
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · rw [hh i j (sub_neg.mpr hlt),zero_mul]
  rw [zero_pow (by omega : (w i - w j).toNat ≠ 0),mul_zero]

theorem contract_high (hh : High w 1 (g-1)) : High w 0 g := by
  intro i j he
  have hne : i ≠ j := fun e => by rw [e,sub_self] at he; exact lt_irrefl _ he
  have h := hh i j (by omega)
  rwa [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at h

theorem ray_one (hh : High w 1 (g-1)) : ray w g 0 = 1 := by
  ext i j
  rw [ray, Matrix.of_apply]
  by_cases he : w i - w j < 1
  · have e := hh i j he
    rw [Matrix.sub_apply,sub_eq_zero] at e
    rw [Int.toNat_eq_zero.mpr (by omega), pow_zero,mul_one,e]
  have hij : i ≠ j := fun e => by rw [e,sub_self] at he; omega
  rw [zero_pow (by omega : (w i-w j).toNat ≠ 0), mul_zero, Matrix.one_apply_ne hij]

end WC
end

noncomputable section
namespace WC
open WY WG WN
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)}
variable {w : Fin n → ℤ} {g : M k n}

theorem contract_inv (hh : High w 1 (g-1)) : High w 1 (g⁻¹-1) := by
  have hl : Lower (-w) g := by
    intro i j hij
    have e := hh i j (by simp only [Pi.neg_apply] at hij; omega)
    exact sub_eq_zero.mp e
  intro i j hij
  rw [Matrix.sub_apply,hl.inv i j (by simp only [Pi.neg_apply];omega),sub_self]

namespace Rep
variable (V : Rep G d)

theorem ray_entry (h : GroupData G) (hw : co G w) (hg : g ∈ G)
    (hh : High w 0 g) (i j : Fin d) (c : kˣ) :
    V.R (ray w g c) i j =
      ((c ^ (w (V.idx i) - w (V.idx j)) : kˣ) : k) * V.R g i j := by
  rw [ray_co hh, V.mul _ ((h.group _ (hw c)).2.2 _ hg) _ (hw c⁻¹),
    V.mul _ (hw c) _ hg, V.tor _ ⟨hw c, pt_diag _ _⟩, V.tor _ ⟨hw c⁻¹, pt_diag _ _⟩,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [pt, Matrix.diagonal_apply_eq, zpow_sub,inv_zpow,Units.val_mul]
  ring

theorem ray_degree [Infinite k] (h : GroupData G) (hc : closed G) (hw : co G w)
    (hg : g ∈ G) (hh : High w 0 g) (i j : Fin d) (hij : w (V.idx i) ≤ w (V.idx j)) :
    V.R (ray w g 0) i j * (0 : k) ^ (w (V.idx j) - w (V.idx i)).toNat = V.R g i j := by
  obtain ⟨f,hf⟩ := V.poly i j
  rw [← hf _ (ray_limit h hc hw hg hh)]
  apply ray_eq
  intro c
  rw [hf _ (ray_mem h hw hg hh c), V.ray_entry h hw hg hh, mul_right_comm,
    ← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hij),
    ← Units.val_mul, ← zpow_add, sub_add_sub_cancel, sub_self, zpow_zero, Units.val_one, one_mul]

theorem contract [Infinite k] (h : GroupData G) (hc : closed G) (hw : co G w)
    (hg : g ∈ G) (hh : High w 1 (g-1)) : High (w ∘ V.idx) 1 (V.R g - 1) := by
  intro i j hij
  simp only [Function.comp_apply] at hij
  have he := V.ray_degree h hc hw hg (contract_high hh) i j (by omega)
  rw [ray_one hh,V.one] at he
  rw [Matrix.sub_apply,sub_eq_zero,← he]
  by_cases e : i = j
  · subst j
    simp
  rw [Matrix.one_apply_ne e,zero_mul]

theorem edge [Infinite k] (h : GroupData G) (hc : closed G) (ht : torusParam G) (hm : maxT G)
    (hw : co G w) (hw' : Generic G w) (hg : g ∈ G) (hh : High w 0 g)
    (i j : Fin d) (hne : i ≠ j) (hij : w (V.idx i) ≤ w (V.idx j)) : V.R g i j = 0 := by
  rw [← V.ray_degree h hc hw hg hh i j hij,
    V.tor _ (ray_diag h hc ht hm hw hw' hg hh), Matrix.diagonal_apply_ne _ hne,zero_mul]

end Rep
end WC
end

noncomputable section
namespace WC
open WY WG
open scoped Matrix

variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)}

theorem dot_repr (f : Vec k d →ₗ[k] k) :
    ∃ u, ∀ x, f x = dotProduct u x := by
  refine ⟨fun i => f (Pi.single i 1),?_⟩
  intro x
  have hx : (∑ i, x i • (Pi.single i 1 : Vec k d)) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← hx]
  simp only [map_sum, map_smul, dotProduct, smul_eq_mul, mul_comm]

theorem dot_zero_of_span {s : Set (Vec k d)} (hs : Submodule.span k s = ⊤)
    {x : Vec k d} (hh : ∀ y ∈ s, dotProduct x y = 0) : x = 0 := by
  have he (z : Vec k d) : dotProduct x z = 0 := by
    have h : z ∈ Submodule.span k s := by rw [hs]; exact Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem _ hy => exact hh _ hy
    | zero => exact dotProduct_zero _
    | add _ _ _ _ h1 h2 => rw [dotProduct_add,h1,h2,add_zero]
    | smul c _ _ he => rw [dotProduct_smul,he,smul_zero]
  funext i
  simpa using he (Pi.single i 1)

namespace Rep
variable (V : Rep G d)

def dual (g : M k n) : M k d := (V.R g⁻¹)ᵀ

theorem dual_one : V.dual 1 = 1 := by rw [dual,inv_one,V.one,Matrix.transpose_one]

theorem dual_mul (h : GroupData G) (g : M k n) (hg : g ∈ G) (a : M k n) (ha : a ∈ G) :
    V.dual (g*a) = V.dual g * V.dual a := by
  rw [dual,Matrix.mul_inv_rev,V.mul _ (h.group _ ha).2.1 _ (h.group _ hg).2.1, Matrix.transpose_mul]
  rfl

theorem dual_poly (h : GroupData G) (i j : Fin d) :
    ∃ f : P k n, ∀ g ∈ G, ev g⁻¹ f = V.dual g i j := by
  obtain ⟨f,hf⟩ := V.poly j i
  exact ⟨f,fun _ hg => hf _ (h.group _ hg).2.1⟩

theorem dual_det_poly (h : GroupData G) (i j : Fin d) :
    ∃ (m : ℕ) (f : P k n), ∀ g ∈ G, ev g f = g.det^m * V.dual g i j := by
  obtain ⟨q,hq⟩ := V.dual_poly h i j
  obtain ⟨m,f,hf⟩ := clear_inv q
  exact ⟨m,f,fun g hg => by rw [hf _ g (h.det hg), hq _ hg]⟩

theorem dual_span (h : GroupData G) (x : Vec k d) (hx : x ≠ 0) :
    Submodule.span k (orbit G V.dual x) = ⊤ := by
  by_contra hn
  let A := Submodule.span k (orbit G V.dual x)
  obtain ⟨f,hf,hker⟩ := A.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
  obtain ⟨u,hu⟩ := dot_repr f
  have hne : u ≠ 0 := by
    intro he
    apply hf
    apply LinearMap.ext
    intro y
    rw [hu,he,zero_dotProduct]
    rfl
  apply hx
  apply dot_zero_of_span (V.span u hne)
  rintro _ ⟨g,hg,rfl⟩
  have he : f ((V.dual g⁻¹).mulVec x) = 0 := hker (Submodule.subset_span
    ⟨g⁻¹,(h.group _ hg).2.1,rfl⟩)
  rwa [hu,dual,Matrix.nonsing_inv_nonsing_inv _ (h.det hg), Matrix.dotProduct_transpose_mulVec] at he

theorem dual_pair (h : GroupData G) {g : M k n} (hg : g ∈ G) (x y : Vec k d) :
    dotProduct ((V.R g).mulVec x) ((V.dual g).mulVec y) = dotProduct x y := by
  rw [dual,Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, V.inv_mul h hg,
    Matrix.one_mulVec,dotProduct_comm]

end Rep
end WC
end

noncomputable section
namespace WC
open WY WG WN
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)}

def Detects (G : Set (M k n)) (R : M k n → M k d) (w : Fin n → ℤ) :=
  ∀ (i : Fin d) (x : Vec k d), (∀ g ∈ G, OpenCell w g → (R g).mulVec x i = 0) → x = 0

theorem detect_poly (h : GroupData G) (hi : irred G) {R : M k n → M k d}
    (hp : ∀ (i : Fin d) (x : Vec k d), ∃ (m : ℕ) (f : P k n), ∀ g ∈ G,
      ev g f = g.det ^ m * (R g).mulVec x i)
    (hs : ∀ x ≠ 0, Submodule.span k (orbit G R x) = ⊤) (w : Fin n → ℤ) : Detects G R w := by
  intro i x he
  obtain ⟨m,f,hf⟩ := hp i x
  let u := cellPoly w (1 : M k n)
  have hu (g : M k n) : ev g u ≠ 0 ↔ OpenCell w g := by
    rw [ev_self,show u = cellPoly w (1 : M k n) from rfl,cell_open, Matrix.one_mul]
  have huf : zero G (u * f) := by
    intro g hg
    rw [← ev_self, map_mul, hf g hg]
    by_cases hn : ev g u = 0
    · rw [hn,zero_mul]
    rw [he g hg ((hu g).mp hn),mul_zero,mul_zero]
  have hz := (hi u f huf).resolve_left
    (fun h0 => (hu 1).mpr (open_cell_one w) (rational_point h.one u h0))
  by_contra hx
  have hall : ∀ y ∈ Submodule.span k (orbit G R x), y i = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨g,hg,rfl⟩ := ha
      apply ((h.det hg).pow m).mul_right_eq_zero.mp
      rw [← hf _ hg, ev_self, hz _ hg]
    | zero => rfl
    | add _ _ _ _ ha hb => rw [Pi.add_apply,ha,hb,add_zero]
    | smul _ _ _ ha => rw [Pi.smul_apply,ha,smul_zero]
  rw [hs x hx] at hall
  exact one_ne_zero (by simpa using hall (Pi.single i 1) Submodule.mem_top : (1 : k) = 0)

namespace Rep
variable (V : Rep G d)

theorem vec_poly (x : Vec k d) (i : Fin d) :
    ∃ f : P k n, ∀ g ∈ G, ev g f = (V.R g).mulVec x i := by
  choose f hf using V.poly i
  refine ⟨∑ j, f j * MvPolynomial.C (x j), ?_⟩
  intro g hg
  rw [map_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,hf _ _ hg,ev, MvPolynomial.aeval_C]
  rfl

theorem dual_vec_poly (h : GroupData G) (x : Vec k d) (i : Fin d) :
    ∃ f : P k n, ∀ g ∈ G, ev g⁻¹ f = (V.dual g).mulVec x i := by
  choose f hf using V.dual_poly h i
  refine ⟨∑ j, f j * MvPolynomial.C (x j), ?_⟩
  intro g hg
  rw [map_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,hf _ _ hg,ev, MvPolynomial.aeval_C]
  rfl

theorem detects (h : GroupData G) (hi : irred G) (w : Fin n → ℤ) : Detects G V.R w := by
  apply detect_poly h hi _ V.span w
  intro i x
  obtain ⟨f,hf⟩ := V.vec_poly x i
  exact ⟨0,f,fun _ hg => by rw [hf _ hg,pow_zero,one_mul]⟩

theorem dual_detects (h : GroupData G) (hi : irred G) (w : Fin n → ℤ) : Detects G V.dual w := by
  apply detect_poly h hi _ (V.dual_span h) w
  intro i x
  obtain ⟨q,hq⟩ := V.dual_vec_poly h x i
  obtain ⟨m,f,hf⟩ := clear_inv q
  exact ⟨m,f,fun g hg => by rw [hf _ g (h.det hg),hq _ hg]⟩

end Rep
end WC
end

noncomputable section
namespace WC
open WY WG WN
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)}
variable {R : M k n → M k d} {w : Fin n → ℤ} {v : Fin d → ℤ} {i : Fin d}

def Edge (G : Set (M k n)) (R : M k n → M k d) (w : Fin n → ℤ) (v : Fin d → ℤ) :=
  ∀ g ∈ G, High w 0 g → ∀ i j, i ≠ j → v i ≤ v j → R g i j = 0

structure Adapted (G : Set (M k n)) (R : M k n → M k d)
    (w : Fin n → ℤ) (v : Fin d → ℤ) : Prop where
  one : R 1 = 1
  mul : ∀ g ∈ G, ∀ a ∈ G, R (g*a) = R g * R a
  high : Edge G R w v
  low : Edge G R (-w) (-v)
  contract : ∀ g ∈ G, High w 1 (g-1) → High v 1 (R g - 1)
  detects : Detects G R (-w)

def Fixed (G : Set (M k n)) (R : M k n → M k d) (w : Fin n → ℤ) (x : Vec k d) :=
  ∀ g ∈ G, High w 1 (g-1) → (R g).mulVec x = x

structure Highest (G : Set (M k n)) (w : Fin n → ℤ) (R : M k n → M k d)
    (v : Fin d → ℤ) (i : Fin d) : Prop where
  max : ∀ j, v j ≤ v i
  only : ∀ j, v j = v i → j = i
  fixed : ∀ x, Fixed G R w x ↔ ∃ c : k, x = c • Pi.single i 1
  line : ∀ q ∈ G, High w 0 q → ∃ c : k, c ≠ 0 ∧
    (R q).mulVec (Pi.single i 1) = c • Pi.single i 1

theorem single_ne (k : Type) [Field k] (i : Fin d) : (Pi.single i 1 : Vec k d) ≠ 0 := by
  intro he
  have hz := congrFun he i
  simp at hz

theorem edge_col (ha : Edge G R w v) (hi : ∀ j, v j ≤ v i)
    {q : M k n} (hq : q ∈ G) (hh : High w 0 q) :
    (R q).mulVec (Pi.single i 1) = R q i i • Pi.single i 1 := by
  rw [Matrix.mulVec_single_one]
  funext j
  change R q j i = _
  by_cases hij : j = i
  · subst j
    simp
  rw [ha q hq hh _ _ hij (hi j)]
  simp [hij]

namespace Adapted

theorem fixed_top (ha : Adapted G R w v) (hi : ∀ j, v j ≤ v i) :
    Fixed G R w (Pi.single i 1) := by
  intro g hg hh
  rw [edge_col ha.high hi hg (contract_high hh)]
  have he := ha.contract _ hg hh i i (by omega)
  rw [Matrix.sub_apply,sub_eq_zero,Matrix.one_apply_eq] at he
  rw [he, one_smul]

theorem fixed_zero [Infinite k] (h : GroupData G) (hc : closed G) (hw : co G w)
    (ha : Adapted G R w v) (hi : ∀ j, v j ≤ v i)
    {x : Vec k d} (hx : Fixed G R w x) (hz : x i = 0) : x = 0 := by
  apply ha.detects i
  intro g hg hcell
  obtain ⟨q,u,hq,hu,he,hqu,huu,hqp,hup⟩ := big_cell h (h.co_neg hw) g
    (rational_point hg) (h.group _ hg).1 hcell
  have hgq := hc q hqu hqp
  have hgq' := (h.group _ hgq).2.1
  have hgu := hc u huu hup
  have hu' : High w 1 (u-1) := by
    intro a b hab
    rw [Matrix.sub_apply,hu a b (by simp only [Pi.neg_apply];omega),sub_self]
  have hm : (R g).mulVec x = (R q⁻¹).mulVec x := by
    calc
      _ = (R (q⁻¹*u)).mulVec x := by
        rw [← he, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (h.det hgq), Matrix.one_mul]
      _ = _ := by rw [ha.mul _ hgq' _ hgu,← Matrix.mulVec_mulVec,hx u hgu hu']
  rw [hm, Matrix.mulVec,dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases e : i = j
  · subst j
    rw [hz,mul_zero]
  rw [ha.low _ hgq' (hq.inv hqu) i j e (neg_le_neg (hi j)), zero_mul]

theorem highest [Infinite k] (h : GroupData G) (hc : closed G) (hw : co G w)
    (ha : Adapted G R w v) (hi : ∀ j, v j ≤ v i) : Highest G w R v i := by
  refine ⟨hi,?_,?_,?_⟩
  · intro j hj
    by_contra hne
    have hj' : ∀ r, v r ≤ v j := fun r => (hi r).trans hj.ge
    exact single_ne k j (ha.fixed_zero h hc hw hi (ha.fixed_top hj')
      (Pi.single_eq_of_ne (Ne.symm hne) _))
  · intro x
    constructor
    · intro hx
      refine ⟨x i,sub_eq_zero.mp (ha.fixed_zero h hc hw hi ?_ ?_)⟩
      · intro g hg hh
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hx _ hg hh, ha.fixed_top hi _ hg hh]
      · simp
    · rintro ⟨c,rfl⟩ g hg hh
      rw [Matrix.mulVec_smul, ha.fixed_top hi _ hg hh]
  · intro q hq hh
    have e := edge_col ha.high hi hq hh
    refine ⟨_,?_,e⟩
    intro hz
    have he := congrArg (fun x => (R q⁻¹).mulVec x) e
    rw [Matrix.mulVec_mulVec,← ha.mul _ (h.group _ hq).2.1 _ hq,
      Matrix.nonsing_inv_mul _ (h.det hq),ha.one,Matrix.one_mulVec,hz,zero_smul,
      Matrix.mulVec_zero] at he
    exact single_ne k i he

end Adapted
end WC
end

noncomputable section
namespace WC
open WY WG WN
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)}
variable {w : Fin n → ℤ} {u : M k n}

namespace Rep
variable (V : Rep G d)

theorem nonempty (hu : V.R u ≠ 1) : Nonempty (Fin d) := by
  by_contra hn
  apply hu
  ext i
  exact (hn ⟨i⟩).elim

variable [Infinite k] (h : GroupData G) (hi : irred G) (hc : closed G)
  (ht : torusParam G) (hm : maxT G) (hw : co G w) (hw' : Generic G w)
include h hi hc ht hm hw hw'

theorem adapted : Adapted G V.R w (w ∘ V.idx) :=
  ⟨V.one,V.mul,
    fun _ hg hh => V.edge h hc ht hm hw hw' hg hh,
    fun _ hg hh => V.edge h hc ht hm (h.co_neg hw) hw'.neg hg hh,
    fun _ hg hh => V.contract h hc hw hg hh,V.detects h hi _⟩

theorem dual_adapted : Adapted G V.dual w (-(w ∘ V.idx)) := by
  refine ⟨V.dual_one,V.dual_mul h,?_,?_,?_,V.dual_detects h hi _⟩
  · intro g hg hh i j hij he
    exact V.edge h hc ht hm hw hw' (h.group _ hg).2.1 (hh.inv (h.group _ hg).1)
      j i hij.symm (neg_le_neg_iff.mp he)
  · intro g hg hh i j hij he
    exact V.edge h hc ht hm (h.co_neg hw) hw'.neg (h.group _ hg).2.1 (hh.inv (h.group _ hg).1)
      j i hij.symm (neg_le_neg_iff.mp he)
  · intro g hg hh i j hij
    have ha := V.contract h hc hw (h.group _ hg).2.1 (contract_inv hh)
    have he := ha j i (by simp only [Pi.neg_apply] at hij; omega)
    rw [Matrix.sub_apply] at he
    rw [Matrix.sub_apply,dual,Matrix.transpose_apply,← Matrix.transpose_one (α:=k),
      Matrix.transpose_apply]
    exact he

theorem highest_at {i : Fin d} (he : ∀ j, w (V.idx j) ≤ w (V.idx i)) :
    Highest G w V.R (w ∘ V.idx) i :=
  (V.adapted h hi hc ht hm hw hw').highest h hc hw he

theorem dual_highest_at {i : Fin d} (he : ∀ j, w (V.idx i) ≤ w (V.idx j)) :
    Highest G w V.dual (-(w ∘ V.idx)) i :=
  (V.dual_adapted h hi hc ht hm hw hw').highest h hc hw (fun j => neg_le_neg (he j))

theorem highest [Nonempty (Fin d)] : ∃ i, Highest G w V.R (w ∘ V.idx) i := by
  obtain ⟨i,_,he⟩ := Finset.exists_max_image Finset.univ (w ∘ V.idx) Finset.univ_nonempty
  exact ⟨i,V.highest_at h hi hc ht hm hw hw' fun j => he j (Finset.mem_univ j)⟩

theorem dual_highest [Nonempty (Fin d)] : ∃ i, Highest G w V.dual (-(w ∘ V.idx)) i := by
  obtain ⟨i,_,he⟩ := Finset.exists_min_image Finset.univ (w ∘ V.idx) Finset.univ_nonempty
  exact ⟨i,V.dual_highest_at h hi hc ht hm hw hw' fun j => he j (Finset.mem_univ j)⟩

theorem opposite {i : Fin d} (hh : Highest G w V.R (w ∘ V.idx) i) :
    Highest G (-w) V.dual (w ∘ V.idx) i := by
  have he : -((-w) ∘ V.idx) = w ∘ V.idx := by ext; simp
  rw [← he]
  exact V.dual_highest_at h hi hc ht hm (h.co_neg hw) hw'.neg fun j => neg_le_neg (hh.max j)

theorem perfect_extreme {x y : Vec k d} (hx : Fixed G V.R w x) (hy : Fixed G V.dual (-w) y)
    (hn : x ≠ 0) (hm' : y ≠ 0) : dotProduct x y ≠ 0 := by
  obtain ⟨j,_⟩ := Function.ne_iff.mp hn
  have : Nonempty (Fin d) := ⟨j⟩
  obtain ⟨i,he⟩ := V.highest h hi hc ht hm hw hw'
  have he' := V.opposite h hi hc ht hm hw hw' he
  obtain ⟨a,rfl⟩ := (he.fixed _).mp hx
  obtain ⟨b,rfl⟩ := (he'.fixed _).mp hy
  have ha : a ≠ 0 := fun e => hn (by rw [e,zero_smul])
  have hb : b ≠ 0 := fun e => hm' (by rw [e,zero_smul])
  rw [smul_dotProduct, dotProduct_smul, dotProduct_single, Pi.single_eq_same]
  simpa using mul_ne_zero ha hb

end Rep
end WC
end

noncomputable section
namespace WC
open WY WG MvPolynomial
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)} {R : M k n → M k d}

structure Acts (G : Set (M k n)) (R : M k n → M k d) : Prop where
  one : R 1 = 1
  mul : ∀ g ∈ G, ∀ a ∈ G, R (g*a) = R g * R a

theorem Rep.acts (V : Rep G d) : Acts G V.R := ⟨V.one,V.mul⟩
theorem Rep.dual_acts (V : Rep G d) (h : GroupData G) : Acts G V.dual :=
  ⟨V.dual_one,V.dual_mul h⟩

theorem Acts.unit (a : Acts G R) (h : GroupData G) {g : M k n} (hg : g ∈ G) :
    IsUnit (R g) :=
  ⟨⟨R g,R g⁻¹,by rw [← a.mul _ hg _ (h.group _ hg).2.1,Matrix.mul_nonsing_inv _ (h.det hg),a.one],
    by rw [← a.mul _ (h.group _ hg).2.1 _ hg,Matrix.nonsing_inv_mul _ (h.det hg),a.one]⟩,rfl⟩

theorem Acts.undo (a : Acts G R) (h : GroupData G) {g : M k n} (hg : g ∈ G) (x : Vec k d) :
    (R g⁻¹).mulVec ((R g).mulVec x) = x := by
  rw [Matrix.mulVec_mulVec, ← a.mul _ (h.group _ hg).2.1 _ hg,
    Matrix.nonsing_inv_mul _ (h.det hg), a.one,Matrix.one_mulVec]

theorem Acts.ne_zero (a : Acts G R) (h : GroupData G) {g : M k n} (hg : g ∈ G)
    {x : Vec k d} (hx : x ≠ 0) : (R g).mulVec x ≠ 0 := by
  intro he
  apply hx
  rw [← a.undo h hg x, he, Matrix.mulVec_zero]

def cone (G : Set (M k n)) (R : M k n → M k d) (v : Vec k d) (s : ↥G × k) : Vec k d :=
  s.2 • (R s.1.val).mulVec v

def OrbitClosed (G : Set (M k n)) (R : M k n → M k d) (v : Vec k d) : Prop :=
  ∀ y : Vec k d, y ≠ 0 → limitOf (cone G R v) y →
    ∃ g ∈ G, ∃ c : k, c • (R g).mulVec v = y

theorem limit_self {S ι : Type} (v : S → ι → k) (s : S) : limitOf v (v s) :=
  fun _ h => h s

theorem limit_act {v y : Vec k d} (h : GroupData G) (a : Acts G R)
    (hy : limitOf (cone G R v) y) {g : M k n} (hg : g ∈ G) (c : k) :
    limitOf (cone G R v) (c • (R g).mulVec y) := by
  intro f hf
  let u (i : Fin d) : MvPolynomial (Fin d) k := C c * ∑ j, C (R g i j) * X j
  have he (x : Vec k d) :
      eval x (bind₁ u f) = eval (c • (R g).mulVec x) f := by
    rw [← aeval_eq_eval, aeval_bind₁, ← aeval_eq_eval]
    congr 2
    funext i
    simp [u,Matrix.mulVec,dotProduct]
  rw [← he]
  apply hy
  rintro ⟨⟨z,hz⟩,b⟩
  rw [he]
  change eval (c • (R g).mulVec (b • (R z).mulVec v)) f = 0
  rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, ← a.mul _ hg _ hz]
  exact hf (⟨g*z,(h.group _ hg).2.2 _ hz⟩,c*b)

theorem limit_trans {v y z : Vec k d} (h : GroupData G) (a : Acts G R)
    (hy : limitOf (cone G R v) y) (hz : limitOf (cone G R y) z) :
    limitOf (cone G R v) z :=
  fun f hf => hz f (fun s => limit_act h a hy s.1.property s.2 f hf)

theorem limit_zero [Infinite k] {S ι : Type} {v : S → ι → k} (a : ι → Polynomial k)
    (ha : ∀ t : kˣ, limitOf v (fun i => Polynomial.eval (t:k) (a i))) :
    limitOf v (fun i => Polynomial.eval 0 (a i)) := by
  intro f hf
  have he (t : k) : Polynomial.eval t (aeval a f) =
      eval (fun i => Polynomial.eval t (a i)) f :=
    WG.eval_map a f (Polynomial.aeval t)
  have hz : aeval a f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply ((Set.infinite_univ (α:=k)).sdiff (Set.finite_singleton 0)).mono
    intro t ht
    exact (he t).trans (ha (Units.mk0 t ht.2) f hf)
  rw [← he,hz,Polynomial.eval_zero]

theorem cone_self (h : GroupData G) (a : Acts G R) (x : Vec k d) :
    limitOf (cone G R x) x := by
  have e : cone G R x (⟨1,h.one⟩,1) = x := by
    change (1 : k) • (R 1).mulVec x = x
    rw [a.one, Matrix.one_mulVec,one_smul]
  have hx := limit_self (cone G R x) (⟨1,h.one⟩,1)
  rwa [e] at hx

end WC
end

noncomputable section
namespace WC
open WY WG MvPolynomial
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)} {ι : Type}

def polyCone (G : Set (M k n)) (p : ι → P k n) (s : ↥G × k) (i : ι) : k :=
  s.2 * ev s.1.val (p i)

def Param (G : Set (M k n)) (C : ↥G × k → ι → k) :=
  ∃ p : ι → P k n, Set.range (polyCone G p) = Set.range C

theorem Rep.param (V : Rep G d) (v : Vec k d) : Param G (cone G V.R v) := by
  choose p hp using V.vec_poly v
  refine ⟨p,?_⟩
  have he : polyCone G p = cone G V.R v := by
    funext s i
    rw [polyCone, hp i _ s.1.property]
    rfl
  rw [he]

theorem Rep.dual_param (V : Rep G d) (h : GroupData G) (v : Vec k d) :
    Param G (cone G V.dual v) := by
  choose p hp using V.dual_vec_poly h v
  have he (g : M k n) (hg : g ∈ G) (c : k) :
      polyCone G p (⟨g⁻¹,(h.group _ hg).2.1⟩,c) = cone G V.dual v (⟨g,hg⟩,c) := by
    funext i
    change c * ev g⁻¹ (p i) = c * (V.dual g).mulVec v i
    rw [hp _ _ hg]
  refine ⟨p,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨⟨g,hg⟩,c⟩,rfl⟩
    refine ⟨(⟨g⁻¹,(h.group _ hg).2.1⟩,c),?_⟩
    rw [← he]
    funext i
    change c * ev g⁻¹⁻¹ (p i) = c * ev g (p i)
    rw [Matrix.nonsing_inv_nonsing_inv _ (h.det hg)]
  · rintro _ ⟨⟨⟨g,hg⟩,c⟩,rfl⟩
    exact ⟨_,he g hg c⟩

theorem line_eval (x : ι → k) (p : MvPolynomial ι k) (a : k) :
    Polynomial.eval a (aeval (fun i => Polynomial.X * Polynomial.C (x i)) p) =
      eval (a • x) p := by
  change Polynomial.aeval a (aeval _ p) = _
  rw [WG.eval_map]
  simp only [map_mul,Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_self_apply]
  rfl

theorem line_zero [Infinite k] (x : ι → k) {p q : MvPolynomial ι k}
    (h : ∀ a : k, eval (a • x) (p*q) = 0) (a b : k) :
    eval (a • x) p * eval (b • x) q = 0 := by
  let e : MvPolynomial ι k →ₐ[k] Polynomial k :=
    aeval (fun i => Polynomial.X * Polynomial.C (x i))
  have h0 : e (p*q) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_univ.mono
    exact fun t _ => (line_eval x (p*q) t).trans (h t)
  rw [map_mul] at h0
  rw [← line_eval, ← line_eval]
  rcases mul_eq_zero.mp h0 with hp | hq
  · change Polynomial.eval _ (e p) * _ = _
    rw [hp,Polynomial.eval_zero,zero_mul]
  · change _ * Polynomial.eval _ (e q) = _
    rw [hq,Polynomial.eval_zero,mul_zero]

theorem polyCone_prime [Infinite k] (hi : irred G) (p : ι → P k n) :
    primeRange (polyCone G p) := by
  intro f q h
  by_cases he : van (polyCone G p) f
  · exact Or.inl he
  right
  unfold van at he
  push Not at he
  obtain ⟨⟨g,a⟩,hg⟩ := he
  rintro ⟨y,b⟩
  let push (c : k) : MvPolynomial ι k →ₐ[k] P k n := aeval (fun i => C c * p i)
  have hv (x : ↥G) (c : k) (z : MvPolynomial ι k) :
      eval (coords x.val) (push c z) = eval (polyCone G p (x,c)) z := by
    rw [← ev_self]
    unfold push
    rw [WG.eval_map]
    simp only [map_mul,ev,aeval_C, Algebra.algebraMap_self_apply]
    rfl
  have h0 : zero G (push a f * push b q) := by
    intro x hx
    let u : ↥G := ⟨x,hx⟩
    change eval (coords u.val) _ = 0
    rw [map_mul,hv,hv]
    exact line_zero (fun i => ev x (p i)) (fun c => h (u,c)) a b
  have hq := (hi _ _ h0).resolve_left
    (fun hf => hg ((hv g a f).symm.trans (hf _ g.property)))
  rw [← hv]
  exact hq _ y.property

end WC
end

noncomputable section
namespace WC
open WY WG MvPolynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {ι : Type}

theorem van_range {S : Type} {u v : S → ι → k} (hv : Set.range u = Set.range v) :
    van u = van v := by
  funext f
  apply propext
  constructor
  · intro h s
    obtain ⟨r,e⟩ := (show v s ∈ Set.range u by rw [hv]; exact Set.mem_range_self s)
    rw [← e]
    exact h r
  · intro h s
    obtain ⟨r,e⟩ := (show u s ∈ Set.range v by rw [← hv]; exact Set.mem_range_self s)
    rw [← e]
    exact h r

theorem polyCone_open [IsAlgClosed k] [Finite ι] (h : GroupData G)
    (hi : irred G) (hc : closed G) (p : ι → P k n) :
    ∃ f, ¬ van (polyCone G p) f ∧
      ∀ x, limitOf (polyCone G p) x → eval x f ≠ 0 → x ∈ Set.range (polyCone G p) := by
  let v : Option (Option (IX n)) → ↥G × k → k
    | none, s => s.2
    | some none, s => s.1.val.det⁻¹
    | some (some i), s => s.1.val i.1 i.2
  obtain ⟨B,_,_,_,u,z,hu,hz⟩ := finite_coords v
  let Y : M B n := Matrix.of fun i j => z (some (some (i,j)))
  have he (s : ↥G × k) : Y.map (u s) = s.1.val := by
    ext i j
    exact hz s (some (some (i,j)))
  have hY : point G Y := by
    intro f hf
    apply hu
    intro s
    rw [ev_map,he,ev_self,hf _ s.1.property]
  have hdet : IsUnit Y.det := by
    have hd : Y.det * z (some none) - 1 = 0 := by
      apply hu
      intro s
      rw [map_sub,map_mul,hz,map_one,(u s).map_det,AlgHom.mapMatrix_apply,he]
      exact sub_eq_zero.mpr (mul_inv_cancel₀ (h.det s.1.property).ne_zero)
    exact isUnit_of_dvd_unit (dvd_mul_right Y.det (z (some none)))
      (by rw [sub_eq_zero.mp hd]; exact isUnit_one)
  let w := fun i => z none * ev Y (p i)
  have hv : (fun s i => u s (w i)) = polyCone G p := by
    funext s i
    unfold w
    rw [map_mul,hz,ev_map,he]
    rfl
  have : Nonempty (↥G × k) := ⟨(⟨1,h.one⟩,0)⟩
  obtain ⟨f,hf,hl⟩ := open_image u hu w (by rw [hv]; exact polyCone_prime hi p)
  rw [hv] at hf hl
  refine ⟨f,hf,?_⟩
  intro x hx hne
  obtain ⟨e,he'⟩ := hl x hx hne
  have hg : Y.map e ∈ G := by
    apply hc _ _ (point_map hY e)
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    have h' := hdet.map e
    rw [e.map_det] at h'
    exact h'
  refine ⟨(⟨Y.map e,hg⟩,e (z none)),?_⟩
  funext i
  rw [← he' i]
  unfold w
  rw [map_mul,ev_map]
  rfl

theorem Param.open [IsAlgClosed k] [Finite ι] {v : ↥G × k → ι → k}
    (hp : Param G v) (h : GroupData G) (hi : irred G) (hc : closed G) :
    ∃ f, ¬ van v f ∧ ∀ x, limitOf v x → eval x f ≠ 0 → x ∈ Set.range v := by
  obtain ⟨p,hp⟩ := hp
  have he := polyCone_open h hi hc p
  unfold limitOf at *
  rwa [van_range hp,hp] at he

end WC
end

noncomputable section
namespace WC
open WY WG Polynomial
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)} {R : M k n → M k d}
variable {w : Fin n → ℤ} {v : Fin d → ℤ} {i : Fin d}

def Weights (R : M k n → M k d) (w : Fin n → ℤ) (v : Fin d → ℤ) :=
  ∀ c : kˣ, R (pt w c) = pt v c

theorem Rep.weights (V : Rep G d) (hw : co G w) : Weights V.R w (w ∘ V.idx) := by
  intro c
  rw [V.tor _ ⟨hw c,pt_diag _ _⟩]
  simp only [pt,Matrix.diagonal_apply_eq,Function.comp_apply]

theorem pt_inverse (w : Fin n → ℤ) (c : kˣ) : (pt w c)⁻¹ = pt w c⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [pt,pt,Matrix.diagonal_mul_diagonal]
  simp only [inv_zpow,← Units.val_mul,mul_inv_cancel,Units.val_one]
  exact Matrix.diagonal_one

theorem Rep.dual_weights (V : Rep G d) (hw : co G w) :
    Weights V.dual w (-(w ∘ V.idx)) := by
  intro c
  rw [dual, pt_inverse, V.weights hw]
  simp only [pt, Matrix.diagonal_transpose, Pi.neg_apply, inv_zpow, zpow_neg]

def peak (v : Fin d → ℤ) (m : ℤ) (x : Vec k d) : Vec k d :=
  fun j => if v j = m then x j else 0

theorem limit_peak [Infinite k] {S : Type} {F : S → Vec k d} {x : Vec k d} (m : ℤ)
    (hm : ∀ j, x j ≠ 0 → v j ≤ m)
    (ha : ∀ c : kˣ, limitOf F (((c^m : kˣ) : k) • (pt v c⁻¹).mulVec x)) :
    limitOf F (peak v m x) := by
  let p := fun j => C (x j) * X ^ (m - v j).toNat
  have hp (c : kˣ) : (fun j => eval (c:k) (p j)) =
      ((c^m : kˣ) : k) • (pt v c⁻¹).mulVec x := by
    funext j
    unfold p
    rw [eval_mul,eval_C,eval_pow,eval_X,Pi.smul_apply,smul_eq_mul,pt,Matrix.mulVec_diagonal]
    by_cases e : x j = 0
    · rw [e,zero_mul,mul_zero,mul_zero]
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hm j e)),
      zpow_sub, inv_zpow, Units.val_mul]
    ring
  have hz : (fun j => eval (0:k) (p j)) = peak v m x := by
    funext j
    unfold p peak
    rw [eval_mul,eval_C,eval_pow,eval_X]
    by_cases e : v j = m
    · simp [e]
    by_cases h : x j = 0
    · simp [h]
    have hle := hm j h
    rw [zero_pow (by omega : (m-v j).toNat ≠ 0), mul_zero, ite_eq_right e]
  rw [← hz]
  exact limit_zero p (fun c => by rw [hp]; exact ha c)

theorem top_from [Infinite k] (h : GroupData G) (a : Acts G R) (hw : co G w)
    (hv : Weights R w v) (hh : Highest G w R v i) (hd : Detects G R (-w))
    {x : Vec k d} (hx : x ≠ 0) : limitOf (cone G R x) (Pi.single i 1) := by
  have hn : ∃ g ∈ G, (R g).mulVec x i ≠ 0 := by
    by_contra! he
    exact hx (hd i x fun g hg _ => he g hg)
  obtain ⟨g,hg,hn⟩ := hn
  let y := (R g).mulVec x
  have hy : limitOf (cone G R x) y := by
    simpa only [one_smul] using limit_act h a (cone_self h a x) hg 1
  have hp : limitOf (cone G R x) (peak v (v i) y) := by
    apply limit_peak _ (fun j _ => hh.max j)
    intro c
    rw [← hv]
    exact limit_act h a hy (hw c⁻¹) _
  have he : (y i)⁻¹ • peak v (v i) y = Pi.single i 1 := by
    funext j
    rw [Pi.smul_apply,smul_eq_mul,peak]
    by_cases hij : j = i
    · subst j
      rw [ite_eq_left rfl,inv_mul_cancel₀ hn,Pi.single_eq_same]
    have hne : v j ≠ v i := fun e => hij (hh.only j e)
    rw [ite_eq_right hne,mul_zero,Pi.single_eq_of_ne hij]
  have hh' := limit_act h a hp h.one (y i)⁻¹
  rwa [a.one, Matrix.one_mulVec, he] at hh'

end WC
end

noncomputable section
namespace WC
open WY WG MvPolynomial
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)} {R : M k n → M k d}
variable {w : Fin n → ℤ} {v : Fin d → ℤ} {i : Fin d}

theorem line_nonzero [Infinite k] (x : Vec k d) {b : k} {f : MvPolynomial (Fin d) k}
    (hb : eval (b • x) f ≠ 0) : ∃ c : k, c ≠ 0 ∧ eval (c • x) f ≠ 0 := by
  by_contra! hn
  have he : aeval (fun i => Polynomial.X * Polynomial.C (x i)) f = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply ((Set.infinite_univ (α:=k)).sdiff (Set.finite_singleton 0)).mono
    intro t ht
    exact (line_eval x f t).trans (hn t ht.2)
  apply hb
  rw [← line_eval, he, Polynomial.eval_zero]

theorem closed_of_top [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (a : Acts G R) {x : Vec k d} (hp : Param G (cone G R x))
    (ht : ∀ y : Vec k d, y ≠ 0 → limitOf (cone G R y) x) : OrbitClosed G R x := by
  obtain ⟨f,hf,he⟩ := hp.open h hi hc
  intro y hne hy
  have hn : ¬ van (cone G R y) f := by
    intro h0
    apply hf
    intro s
    exact limit_act h a (ht y hne) s.1.property s.2 f h0
  unfold van at hn
  push Not at hn
  obtain ⟨⟨⟨g,hg⟩,b⟩,hb⟩ := hn
  obtain ⟨c,hnc,hc'⟩ := line_nonzero ((R g).mulVec y) (b:=b) (f:=f) hb
  obtain ⟨⟨⟨z,hz⟩,r⟩,hr⟩ := he _ (limit_act h a hy hg c) hc'
  change r • (R z).mulVec x = c • (R g).mulVec y at hr
  have hgi := (h.group _ hg).2.1
  refine ⟨g⁻¹*z,(h.group _ hgi).2.2 _ hz,c⁻¹*r,?_⟩
  rw [a.mul _ hgi _ hz, ← Matrix.mulVec_mulVec, ← smul_smul, ← Matrix.mulVec_smul,
    hr, Matrix.mulVec_smul, a.undo h hg, inv_smul_smul₀ hnc]

theorem closed_highest [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (a : Acts G R) (hw : co G w) (hv : Weights R w v) (hh : Highest G w R v i)
    (hd : Detects G R (-w)) (hp : Param G (cone G R (Pi.single i 1))) :
    OrbitClosed G R (Pi.single i 1) :=
  closed_of_top h hi hc a hp fun _ hn => top_from h a hw hv hh hd hn

theorem Rep.closed_highest [IsAlgClosed k] (V : Rep G d)
    (h : GroupData G) (hi : irred G) (hc : closed G) (hw : co G w)
    (hh : Highest G w V.R (w ∘ V.idx) i) : OrbitClosed G V.R (Pi.single i 1) :=
  WC.closed_highest h hi hc V.acts hw (V.weights hw) hh (V.detects h hi _) (V.param _)

theorem Rep.dual_closed_highest [IsAlgClosed k] (V : Rep G d)
    (h : GroupData G) (hi : irred G) (hc : closed G) (hw : co G w)
    (hh : Highest G w V.dual (-(w ∘ V.idx)) i) : OrbitClosed G V.dual (Pi.single i 1) :=
  WC.closed_highest h hi hc (V.dual_acts h) hw (V.dual_weights hw) hh
    (V.dual_detects h hi _) (V.dual_param h _)

end WC
end

noncomputable section
namespace WC
open WY WG
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)} {R : M k n → M k d}
variable {w : Fin n → ℤ} {v : Fin d → ℤ} {i : Fin d}

def MatPoly (G : Set (M k n)) (R : M k n → M k d) : Prop :=
  ∀ i j, ∃ (m : ℕ) (p : P k n), ∀ g ∈ G, ev g p = g.det^m * R g i j

def Graded (G : Set (M k n)) (R : M k n → M k d) (v : Fin d → ℤ) : Prop :=
  ∀ t, T G t → WY.diag (R t) ∧ ∀ i j, v i = v j → R t i i = R t j j

def TLine (G : Set (M k n)) (R : M k n → M k d) (x : Vec k d) :=
  ∀ t, T G t → ∃ c : k, (R t).mulVec x = c • x

theorem Rep.matPoly (V : Rep G d) : MatPoly G V.R := by
  intro i j
  obtain ⟨p,hp⟩ := V.poly i j
  exact ⟨0,p,fun _ hg => by rw [hp _ hg,pow_zero,one_mul]⟩

theorem Rep.dual_matPoly (V : Rep G d) (h : GroupData G) : MatPoly G V.dual :=
  V.dual_det_poly h

theorem Rep.graded (V : Rep G d) (ht : torusParam G) (hw : Generic G w) :
    Graded G V.R (w ∘ V.idx) := by
  intro t h
  rw [V.tor _ h]
  refine ⟨fun _ _ hij => Matrix.diagonal_apply_ne _ hij,?_⟩
  intro i j he
  rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  obtain ⟨r,a,u,hu,hq⟩ := ht t h
  rw [hq,hq]
  exact Finset.prod_congr rfl fun l _ => by rw [hw _ _ he _ (hu l)]

theorem Rep.dual_graded (V : Rep G d) (h : GroupData G) (ht : torusParam G)
    (hw : Generic G w) : Graded G V.dual (-(w ∘ V.idx)) := by
  intro t he
  have ht' : T G t⁻¹ := by
    refine ⟨(h.group _ he.1).2.1,?_⟩
    intro i j hij
    rw [diag_eq he.2,Matrix.inv_diagonal,Matrix.diagonal_apply_ne _ hij]
  obtain ⟨hd,hq⟩ := V.graded ht hw _ ht'
  exact ⟨fun i j hij => hd j i hij.symm, fun i j hij => hq i j (neg_injective hij)⟩

theorem Graded.single (hv : Graded G R v) (i : Fin d) : TLine G R (Pi.single i 1) := by
  intro t ht
  refine ⟨R t i i,?_⟩
  rw [Matrix.mulVec_single_one]
  funext j
  change R t j i = _
  by_cases h : j = i
  · subst j
    simp
  rw [(hv t ht).1 _ _ h]
  simp [h]

theorem Graded.line (hv : Graded G R v) {x : Vec k d}
    (hj : ∀ j, x j ≠ 0 → v j = v i) : TLine G R x := by
  intro t ht
  refine ⟨R t i i,?_⟩
  funext j
  rw [diagonal_vec (hv _ ht).1,Pi.smul_apply,smul_eq_mul]
  by_cases h : x j = 0
  · rw [h,mul_zero,mul_zero]
  rw [(hv _ ht).2 _ _ (hj j h)]

def lineStab (G : Set (M k n)) (R : M k n → M k d) (i : Fin d) :=
  {g | g ∈ G ∧ ∃ c : k, (R g).mulVec (Pi.single i 1) = c • Pi.single i 1}

theorem lineStab_group (h : GroupData G) (a : Acts G R) (i : Fin d) :
    GroupData (lineStab G R i) := by
  refine ⟨⟨h.one,1,by rw [a.one, Matrix.one_mulVec,one_smul]⟩,?_⟩
  rintro g ⟨hg,c,he⟩
  obtain ⟨hu,hi,hm⟩ := h.group _ hg
  refine ⟨hu,⟨hi,c⁻¹,?_⟩,?_⟩
  · have hn : c ≠ 0 := by
      intro hz
      exact a.ne_zero h hg (single_ne k i) (he.trans (by rw [hz,zero_smul]))
    have h' := a.undo h hg (Pi.single i 1)
    rw [he, Matrix.mulVec_smul] at h'
    exact (inv_smul_smul₀ hn _).symm.trans (congrArg (c⁻¹ • ·) h')
  · rintro y ⟨hy,b,hb⟩
    exact ⟨hm _ hy,b*c,by rw [a.mul _ hg _ hy, ← Matrix.mulVec_mulVec, hb,
      Matrix.mulVec_smul, he, smul_smul]⟩

theorem lineStab_closed (h : GroupData G) (hc : closed G) (hp : MatPoly G R) (i : Fin d) :
    closed (lineStab G R i) := by
  intro x hu hx
  have hg : x ∈ G := hc _ hu (fun f hf => hx f (fun _ hy => hf _ hy.1))
  refine ⟨hg,R x i i,?_⟩
  rw [Matrix.mulVec_single_one]
  funext j
  change R x j i = _
  by_cases e : j = i
  · subst j
    simp
  rw [Pi.smul_apply,Pi.single_eq_of_ne e,smul_zero]
  obtain ⟨m,p,he⟩ := hp j i
  have hp' : zero (lineStab G R i) p := by
    rintro g ⟨hg,c,hc⟩
    rw [← ev_self,he _ hg]
    rw [Matrix.mulVec_single_one] at hc
    have hh := congrFun hc j
    rw [Pi.smul_apply,Pi.single_eq_of_ne e,smul_zero] at hh
    exact mul_eq_zero_of_right _ hh
  have hz := hx _ hp'
  rw [he _ hg] at hz
  exact ((h.det hg).pow m).mul_right_eq_zero.mp hz

end WC
end

noncomputable section
namespace WC
open WY WG MvPolynomial
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)} {R : M k n → M k d}
variable {w : Fin n → ℤ} {v : Fin d → ℤ} {i : Fin d}

theorem T_normal (h : GroupData G) {t : M k n} (ht : T G t) : normal G t := by
  have he {u : M k n} (hu : T G u) : t*u = u*t := by
    rw [diag_eq ht.2,diag_eq hu.2,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    simp only [mul_comm]
  refine ⟨ht.1,?_,?_⟩
  · intro u hu
    rw [he hu,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (h.det ht.1), Matrix.mul_one]
    exact hu
  · intro u hu
    rw [Matrix.mul_assoc,← he hu,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (h.det ht.1),
      Matrix.one_mul]
    exact hu

theorem orbit_normal (h : GroupData G) (hc : closed G) (hT : ToriConj G)
    (a : Acts G R) (hp : MatPoly G R) (hv : Graded G R v)
    (ho : OrbitClosed G R (Pi.single i 1))
    {y : Vec k d} (hne : y ≠ 0) (hy : limitOf (cone G R (Pi.single i 1)) y)
    (hl : TLine G R y) :
    ∃ z, normal G z ∧ ∃ b : k, b • (R z).mulVec (Pi.single i 1) = y := by
  obtain ⟨g,hg,c,he⟩ := ho y hne hy
  have hn : c ≠ 0 := fun h0 => hne (he.symm.trans (by rw [h0,zero_smul]))
  have hs : ∀ t, T G t → g⁻¹*t*g ∈ lineStab G R i := by
    intro t ht
    obtain ⟨b,hb⟩ := hl t ht
    rw [← he, Matrix.mulVec_smul, smul_comm b c] at hb
    have eq := smul_right_injective _ hn hb
    have hgi := (h.group _ hg).2.1
    have hy' := (h.group _ hgi).2.2 _ ht.1
    refine ⟨(h.group _ hy').2.2 _ hg,b,?_⟩
    rw [a.mul _ hy' _ hg,a.mul _ hgi _ ht.1, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, eq, Matrix.mulVec_smul,a.undo h hg]
  obtain ⟨s,⟨hsg,b,hb⟩,hz⟩ := hT (lineStab G R i) (fun _ ht => ht.1) (lineStab_group h a i)
    (lineStab_closed h hc hp i) (fun _ ht => ⟨ht.1,hv.single i _ ht⟩) g hg hs
  have hnb : b ≠ 0 := by
    intro e
    exact a.ne_zero h hsg (single_ne k i) (hb.trans (by rw [e,zero_smul]))
  refine ⟨g*s,hz,c*b⁻¹,?_⟩
  rw [a.mul _ hg _ hsg, ← Matrix.mulVec_mulVec, hb, Matrix.mulVec_smul,← smul_smul,
    inv_smul_smul₀ hnb, he]

def OnExtreme (G : Set (M k n)) (R : M k n → M k d) (i : Fin d) :=
  ∀ y ≠ 0, limitOf (cone G R (Pi.single i 1)) y →
    ∃ z, normal G z ∧ (R z).mulVec y i ≠ 0

set_option maxHeartbeats 440000 in
theorem extreme [Infinite k] (h : GroupData G) (hc : closed G) (hT : ToriConj G)
    (a : Acts G R) (hp : MatPoly G R) (hv : Graded G R v)
    (hw : co G w) (hr : Weights R w v) (ho : OrbitClosed G R (Pi.single i 1)) :
    OnExtreme G R i := by
  classical
  intro y hne hy
  let s := Finset.univ.filter (fun j => y j ≠ 0)
  have hs (j) : j ∈ s ↔ y j ≠ 0 := by simp [s]
  have hs' : s.Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
    exact ⟨j,(hs j).mpr hj⟩
  obtain ⟨j,hj,hj'⟩ := Finset.exists_max_image s v hs'
  let z := peak v (v j) y
  have hn : z ≠ 0 := by
    intro hz
    apply (hs j).mp hj
    simpa [z,peak] using congrFun hz j
  have hsub : limitOf (cone {g | normal G g} R y) z := by
    apply limit_peak _ (fun r hx => hj' r ((hs r).mpr hx))
    intro c
    rw [← hr]
    exact fun _ hf => hf (⟨pt w c⁻¹,T_normal h ⟨hw c⁻¹,pt_diag w c⁻¹⟩⟩,((c^v j : kˣ) : k))
  have hz : limitOf (cone G R (Pi.single i 1)) z :=
    fun f hf => hsub f (fun s => limit_act h a hy s.1.property.1 s.2 f hf)
  have hl : TLine G R z := by
    apply hv.line (i:=j)
    intro r hne'
    by_contra he
    exact hne' (by simp [z,peak,he])
  obtain ⟨g,hg,b,he⟩ := orbit_normal h hc hT a hp hv ho hn hz hl
  have hn' : b ≠ 0 := fun h0 => hn (he.symm.trans (by rw [h0,zero_smul]))
  by_contra! hnall
  let f : MvPolynomial (Fin d) k := ∑ r, C (R g⁻¹ i r) * X r
  have heval (x : Vec k d) : eval x f = (R g⁻¹).mulVec x i := by
    simp only [f, map_sum,map_mul,eval_C,eval_X,Matrix.mulVec,dotProduct]
  have h0 : van (cone {g | normal G g} R y) f := by
    rintro ⟨⟨u,hu⟩,t⟩
    rw [heval]
    change (R g⁻¹).mulVec (t • (R u).mulVec y) i = 0
    rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,← a.mul _ (h.group _ hg.1).2.1 _ hu.1,
      Pi.smul_apply,hnall _ (h.norm_mul (h.norm_inv hg) hu),smul_zero]
  have e := hsub f h0
  rw [heval,← he,Matrix.mulVec_smul,a.undo h hg.1,Pi.smul_apply,
    Pi.single_eq_same,smul_eq_mul,mul_one] at e
  exact hn' e

end WC
end

noncomputable section
namespace WC
open WY WG Polynomial
variable {k : Type} [Field k] {d : ℕ}

def vecEval (p : Fin d → k[X]) (t : k) : Vec k d := fun j => (p j).eval t

theorem reflect_eval (m : ℕ) (p : k[X]) (hm : p.natDegree ≤ m) (t : kˣ) :
    eval (t:k) (Polynomial.reflect m p) = (t:k)^m * p.eval (t:k)⁻¹ := by
  let _ := invertibleOfNonzero (inv_ne_zero t.ne_zero)
  have he := eval₂_reflect_mul_pow (RingHom.id k) (t:k)⁻¹ m p hm
  rw [invOf_eq_inv,inv_inv,inv_pow] at he
  change eval (t:k) (Polynomial.reflect m p) * ((t:k)^m)⁻¹ = p.eval (t:k)⁻¹ at he
  rw [← he,mul_comm,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ t.ne_zero),mul_one]

theorem const_coeff [Infinite k] {m : ℕ} (hm : 0 < m) (p : Fin d → k[X]) (u : Vec k d)
    (c : k) (hc : ∀ t, dotProduct u (vecEval p t) = c) :
    dotProduct u (fun j => (p j).coeff m) = 0 := by
  have he : (∑ j, C (u j) * p j) = C c := by
    apply eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro t _
    change eval t _ = _
    simp only [eval_finsetSum,eval_mul,eval_C]
    exact hc t
  have hh := congrArg (fun r : k[X] => r.coeff m) he
  simpa only [finsetSum_coeff,coeff_C_mul,coeff_C,ite_eq_right hm.ne',dotProduct] using hh

theorem infinity_signal [Infinite k] {S : Type} {F : S → Vec k d} (p : Fin d → k[X])
    {b : k} (hp : vecEval p b ≠ vecEval p 0)
    (hs : ∀ t c : k, limitOf F (c • vecEval p t)) :
    ∃ y, y ≠ 0 ∧ limitOf F y ∧ ∀ u : Vec k d, ∀ c : k,
      (∀ t, dotProduct u (vecEval p t) = c) → dotProduct u y = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hp
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => (p i).natDegree)
    ⟨j,Finset.mem_univ j⟩
  let m := (p i).natDegree
  have hle (a : Fin d) : (p a).natDegree ≤ m := hi _ (Finset.mem_univ _)
  have hm : 0 < m := by
    by_contra! hn
    have he := eq_C_of_natDegree_le_zero ((hle j).trans hn)
    exact hj (by rw [vecEval, vecEval,he, eval_C, eval_C])
  let y := fun a => (p a).coeff m
  refine ⟨y,?_,?_,fun u c => const_coeff hm p u c⟩
  · intro hz
    have hn : p i ≠ 0 := fun he => (Nat.not_le_of_gt hm) (by unfold m; rw [he,natDegree_zero])
    exact (leadingCoeff_ne_zero.mpr hn) (congrFun hz i)
  · let q := fun a => Polynomial.reflect m (p a)
    have he : y = (fun a => (q a).eval 0) := by
      funext a
      unfold y q
      rw [← coeff_zero_eq_eval_zero, coeff_reflect,revAt_zero]
    rw [he]
    apply limit_zero q
    intro t
    have ht : (fun a => eval (t:k) (q a)) = (t:k)^m • vecEval p (t:k)⁻¹ := by
      funext a
      exact reflect_eval m _ (hle a) t
    rw [ht]
    exact hs _ _

end WC
end

noncomputable section
namespace WC
open WY WG Polynomial
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)}
variable {R D : M k n → M k d} {i : Fin d}

def PolyPath (R : M k n → M k d) (F : k → M k n) : Prop :=
  ∀ y : Vec k d, ∃ p : Fin d → k[X], ∀ t, vecEval p t = (R (F t)).mulVec y

def Paired (G : Set (M k n)) (R D : M k n → M k d) : Prop :=
  ∀ g ∈ G, ∀ x y : Vec k d, dotProduct ((R g).mulVec x) ((D g).mulVec y) = dotProduct x y

theorem Paired.symm (e : Paired G R D) : Paired G D R := by
  intro g hg x y
  rw [dotProduct_comm, e _ hg, dotProduct_comm]

theorem Rep.paired (V : Rep G d) (h : GroupData G) : Paired G V.R V.dual :=
  fun _ hg => V.dual_pair h hg

theorem moved_orbit {x : Vec k d} (hs : Submodule.span k (orbit G R x) = ⊤)
    {u : M k d} (hu : u ≠ 1) : ∃ g ∈ G, u.mulVec ((R g).mulVec x) ≠ (R g).mulVec x := by
  by_contra! he
  apply hu
  apply Matrix.mulVec_injective
  funext y
  rw [Matrix.one_mulVec]
  have hy : y ∈ Submodule.span k (orbit G R x) := by rw [hs]; exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨g,hg,rfl⟩ := hy
    exact he g hg
  | zero => exact Matrix.mulVec_zero _
  | add _ _ _ _ h₁ h₂ => rw [Matrix.mulVec_add,h₁,h₂]
  | smul _ _ _ h₁ => rw [Matrix.mulVec_smul,h₁]

theorem paired_coord (h : GroupData G) (b : Acts G D) (e : Paired G R D)
    {z : M k n} (hz : z ∈ G) (x : Vec k d) (i : Fin d) :
    dotProduct x ((D z⁻¹).mulVec (Pi.single i 1)) = (R z).mulVec x i := by
  rw [← e _ hz, Matrix.mulVec_mulVec, ← b.mul _ hz _ (h.group _ hz).2.1,
    Matrix.mul_nonsing_inv _ (h.det hz), b.one, Matrix.one_mulVec, dotProduct_single_one]

theorem motion [Infinite k] (h : GroupData G) (a : Acts G R) (b : Acts G D)
    (e : Paired G R D) (he : OnExtreme G R i)
    (hs : Submodule.span k (orbit G R (Pi.single i 1)) = ⊤)
    (F : k → M k n) (hf : ∀ t, F t ∈ G) (h0 : F 0 = 1) (hp : PolyPath R F)
    (hm : ∃ t, R (F t) ≠ 1) :
    ∃ z, normal G z ∧ ∃ t,
      (D (F t)).mulVec ((D z).mulVec (Pi.single i 1)) ≠ (D z).mulVec (Pi.single i 1) := by
  obtain ⟨t,ht⟩ := hm
  obtain ⟨g,hg,hg'⟩ := moved_orbit hs ht
  let x := (R g).mulVec (Pi.single i 1)
  obtain ⟨p,hp'⟩ := hp x
  have hm : vecEval p t ≠ vecEval p 0 := by
    rw [hp',hp',h0,a.one,Matrix.one_mulVec]
    exact hg'
  have hl (s c : k) : limitOf (cone G R (Pi.single i 1)) (c • vecEval p s) := by
    rw [hp']
    unfold x
    rw [Matrix.mulVec_mulVec, ← a.mul _ (hf s) _ hg]
    exact fun _ h' => h' (⟨_,(h.group _ (hf s)).2.2 _ hg⟩,c)
  obtain ⟨y,hne,hy,hc⟩ := infinity_signal p hm hl
  obtain ⟨z,hz,hz'⟩ := he y hne hy
  refine ⟨z⁻¹,h.norm_inv hz,?_⟩
  by_contra! hn
  apply hz'
  apply hc (R z i) ((R z).mulVec x i)
  intro s
  rw [hp']
  change (R z).mulVec ((R (F s)).mulVec x) i = _
  rw [← paired_coord h b e hz.1, ← paired_coord h b e hz.1]
  exact (congrArg (dotProduct ((R (F s)).mulVec x)) (hn s).symm).trans
    (e _ (hf s) x _)

end WC
end

noncomputable section
namespace WC
open WY WG WN Polynomial
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)}
variable {R D : M k n → M k d} {i : Fin d}
variable {w : Fin n → ℤ} {u : M k n}

theorem MatPoly.path (hp : MatPoly G R) (F : k → M k n)
    (hf : ∀ t, F t ∈ G) (hd : ∀ t, (F t).det = 1)
    (he : ∀ f : P k n, ∃ p : k[X], ∀ t, p.eval t = ev (F t) f) : PolyPath R F := by
  have hx (i j : Fin d) : ∃ p : k[X], ∀ t, p.eval t = R (F t) i j := by
    obtain ⟨m,q,hq⟩ := hp i j
    obtain ⟨p,he'⟩ := he q
    exact ⟨p,fun t => by rw [he',hq _ (hf t),hd,one_pow,one_mul]⟩
  choose p h using hx
  intro y
  refine ⟨fun i => ∑ j, p i j * C (y j),?_⟩
  intro t
  funext i
  simp only [vecEval,eval_finsetSum,eval_mul,eval_C,h,Matrix.mulVec,dotProduct]

theorem MatPoly.polyPath (hp : MatPoly G R) (F : M k[X] n) (hf : point G F)
    (hc : closed G) (hd : F.det = 1) :
    PolyPath R (fun t => F.map (evalRingHom t)) := by
  have he (t : k) : (F.map (evalRingHom t)).det = 1 := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det,hd,map_one]
  apply hp.path _ _ he
  · intro f
    exact ⟨ev F f,fun t => ev_map _ (Polynomial.aeval t) _⟩
  · intro t
    apply hc
    · rw [Matrix.isUnit_iff_isUnit_det,he]
      exact isUnit_one
    exact point_map hf (Polynomial.aeval t)

theorem ray_det_unit (hh : High w 0 u) (c : kˣ) : (ray w u c).det = u.det := by
  have h1 : pt w c * pt w c⁻¹ = 1 := by
    rw [pt,pt, Matrix.diagonal_mul_diagonal]
    simp only [inv_zpow, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact Matrix.diagonal_one
  rw [ray_co hh, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
    ← Matrix.det_mul,h1,Matrix.det_one,one_mul]

theorem ray_det_one [Infinite k] (hh : High w 1 (u-1)) (t : k) : (ray w u t).det = 1 := by
  by_cases hn : t = 0
  · rw [hn, ray_one hh, Matrix.det_one]
  have hdet (x : M k n) : ev x (genericMatrix k n).det = x.det := by
    rw [AlgHom.map_det,generic_eval]
  have he := ray_const (w:=w) (g:=u) (f:=(genericMatrix k n).det) (a:=u.det)
    (fun c => by rw [hdet,ray_det_unit (contract_high hh)])
  rw [hdet,ray_one hh, Matrix.det_one] at he
  exact (ray_det_unit (contract_high hh) (Units.mk0 t hn)).trans he.symm

theorem normal_line (h : GroupData G) (a : Acts G D) {z : M k n}
    (hz : normal G z) {x : Vec k d} (hx : TLine G D x) : TLine G D ((D z).mulVec x) := by
  intro t ht
  have hu := hz.2.2 t ht
  obtain ⟨c,hc⟩ := hx _ hu
  refine ⟨c,?_⟩
  have he : t*z = z*(z⁻¹*t*z) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (h.det hz.1),
      Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, ← a.mul _ ht.1 _ hz.1, he, a.mul _ hz.1 _ hu.1,
    ← Matrix.mulVec_mulVec,hc, Matrix.mulVec_smul]

theorem ray_fixed (h : GroupData G) (b : Acts G D) (hw : co G w) (hu : u ∈ G)
    (hh : High w 1 (u-1)) {x : Vec k d} (hx : TLine G D x)
    (he : (D u).mulVec x = x) (t : k) : (D (ray w u t)).mulVec x = x := by
  by_cases hn : t = 0
  · rw [hn,ray_one hh,b.one,Matrix.one_mulVec]
  let c := Units.mk0 t hn
  have hi := h.group _ (hw c)
  have hd : T G (pt w c)⁻¹ := by
    rw [pt_inverse]
    exact ⟨hw _,pt_diag _ _⟩
  obtain ⟨r,hr⟩ := hx _ hd
  change (D (ray w u c)).mulVec x = _
  rw [ray_co (contract_high hh), ← pt_inverse, b.mul _ (hi.2.2 _ hu) _ hi.2.1,
    b.mul _ (hw c) _ hu, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    hr, Matrix.mulVec_smul, he, ← hr, Matrix.mulVec_mulVec, ← b.mul _ (hw c) _ hi.2.1,
    Matrix.mul_nonsing_inv _ (h.det (hw c)), b.one, Matrix.one_mulVec]

theorem Paired.nontrivial (e : Paired G R D) (hu : u ∈ G) (hne : D u ≠ 1) :
    R u ≠ 1 := by
  intro h0
  apply hne
  ext a b
  have he := e _ hu (Pi.single a 1) (Pi.single b 1)
  rw [h0,Matrix.one_mulVec,single_one_dotProduct,single_one_dotProduct,
    Matrix.mulVec_single_one] at he
  exact he.trans (by rw [Pi.single_apply, Matrix.one_apply])

theorem move_normal [Infinite k] (h : GroupData G) (a : Acts G R) (b : Acts G D)
    (e : Paired G R D) (hp : MatPoly G R) (he : OnExtreme G R i)
    (hs : Submodule.span k (orbit G R (Pi.single i 1)) = ⊤)
    (hl : TLine G D (Pi.single i 1)) (hw : co G w) (hu : u ∈ G)
    (hh : High w 1 (u-1)) (hne : D u ≠ 1) :
    ∃ z, normal G z ∧
      (D u).mulVec ((D z).mulVec (Pi.single i 1)) ≠ (D z).mulVec (Pi.single i 1) := by
  have hf (t : k) : ray w u t ∈ G := by
    by_cases ht : t = 0
    · rw [ht,ray_one hh]
      exact h.one
    exact ray_mem h hw hu (contract_high hh) (Units.mk0 t ht)
  have hm : ∃ t, R (ray w u t) ≠ 1 := by
    refine ⟨1,?_⟩
    have he : ray w u 1 = u := by ext; simp [ray]
    rw [he]
    exact e.nontrivial hu hne
  obtain ⟨z,hz,t,ht⟩ := motion h a b e he hs _ hf (ray_one hh)
    (hp.path _ hf (ray_det_one hh) (ray_poly w u)) hm
  exact ⟨z,hz,fun h0 => ht (ray_fixed h b hw hu hh (normal_line h b hz hl) h0 t)⟩

end WC
end

namespace WG

open WY WN
variable {k : Type} [Field k] {n : ℕ}

def General (G : Set (M k n)) (w : Fin n → ℤ) : Prop :=
  co G w ∧ ∀ i j, w i = w j → ∀ v, co G v → v i = v j

structure BiWeight (G : Set (M k n)) (w : Fin n → ℤ) (f : P k n) : Prop where
  one : ev (1:M k n) f = 1
  left : ∀ p ∈ G, High w 0 p → ∀ x ∈ G, ev (p*x) f = ev p f * ev x f
  right : ∀ q ∈ G, High (-w) 0 q → ∀ x ∈ G, ev (x*q) f = ev x f * ev q f

def ExtremeDetection (G : Set (M k n)) :=
  ∀ a, co G a → ∀ u ∈ G, High a 1 (u-1) → u ≠ 1 →
    ∃ (w : Fin n → ℤ) (f : P k n), General G w ∧ BiWeight G w f ∧
      ∃ x ∈ G, ev (x*u) f ≠ ev x f

end WG

noncomputable section
namespace WC
open WY WG WN
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)} {R : M k n → M k d}
variable {w v : Fin n → ℤ} {z : M k n}

theorem exists_general [Infinite k] (h : GroupData G) : ∃ w, General G w := by
  obtain ⟨w,_,he⟩ := fixed_separator_only (⊥ : Subgroup ↥(WY.WG h))
  refine ⟨w.val,w.property,?_⟩
  intro i j hij u hu
  apply (he i j).mp hij (⟨u,hu⟩ : Co G)
  intro σ
  rw [show σ.val = 1 from σ.property, act_one]

theorem general_neg (h : GroupData G) (hw : General G w) : General G (-w) :=
  ⟨h.co_neg hw.1,Generic.neg hw.2⟩

theorem support_conj [Infinite k] {z : M k n}
    (he : ∀ c : kˣ, z * pt w c = pt v c * z) {i j : Fin n} (hij : z i j ≠ 0) :
    v i = w j := by
  apply zpow_eq_ext (k := k)
  intro c
  have hh := congrArg (fun a => a i j) (he c)
  rw [pt,pt,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (z i j)] at hh
  exact (mul_right_cancel₀ hij hh).symm

theorem high_conj [Infinite k] (hu : IsUnit z.det)
    (he : ∀ c : kˣ, z * pt w c * z⁻¹ = pt v c) {x : M k n} {r : ℤ}
    (hx : High v r x) : High w r (z⁻¹*x*z) := by
  have h1 (c : kˣ) : z * pt w c = pt v c * z := by
    rw [← he, Matrix.mul_assoc _ z⁻¹, Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
  have h2 (c : kˣ) : z⁻¹ * pt v c = pt w c * z⁻¹ := by
    rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : z b j = 0
  · rw [hb,mul_zero]
  apply mul_eq_zero_of_left
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases ha : z⁻¹ i a = 0
  · rw [ha,zero_mul]
  rw [hx a b (by rw [← support_conj h2 ha, support_conj h1 hb]; exact hij), mul_zero]

theorem general_conj [Infinite k] (h : GroupData G) (hw : General G w) (hz : normal G z) :
    ∃ v, General G v ∧ ∀ (x : M k n) (r : ℤ), High v r x → High w r (z⁻¹*x*z) := by
  let u := (⟨w,hw.1⟩ : Co G)
  let g := (⟨z,hz⟩ : Norm G)
  let σ := (⟨onT h g,⟨g,rfl⟩⟩ : ↥(WY.WG h))
  refine ⟨(act σ u).val,⟨(act σ u).property,?_⟩,?_⟩
  · intro i j hij v hv
    let a := (⟨v,hv⟩ : Co G)
    have he : act σ (act σ⁻¹ a) = a := by rw [← act_mul,mul_inv_cancel,act_one]
    change a.val i = a.val j
    rw [← he, act_apply, act_apply]
    exact hw.2 (coord σ i) (coord σ j) hij _ (act σ⁻¹ a).property
  · intro x r hx
    exact high_conj (h.det hz.1) (fun c => coord_pt σ u c) hx

theorem fixed_change [Infinite k] (h : GroupData G) (a : Acts G R)
    (hw : General G w) (hz : normal G z) {x : Vec k d} (hx : Fixed G R w x) :
    ∃ v, General G v ∧ Fixed G R v ((R z).mulVec x) := by
  obtain ⟨u,hu,he⟩ := general_conj h hw hz
  refine ⟨u,hu,?_⟩
  intro g hg hh
  have hz' := (h.group _ hz.1).2.1
  have hv : z⁻¹*g*z ∈ G := (h.group _ ((h.group _ hz').2.2 _ hg)).2.2 _ hz.1
  have hp := he _ _ hh
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
    Matrix.nonsing_inv_mul _ (h.det hz.1)] at hp
  have eq : g*z = z*(z⁻¹*g*z) := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (h.det hz.1),
      Matrix.one_mul]
  rw [Matrix.mulVec_mulVec, ← a.mul _ hg _ hz.1,eq,a.mul _ hz.1 _ hv,
    ← Matrix.mulVec_mulVec,hx _ hv hp]

end WC
end

noncomputable section
namespace WC
open WY WG WN
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)} {R : M k n → M k d}
variable {w a : Fin n → ℤ} {u : M k n} {i : Fin d}

theorem Highest.base {v : Fin d → ℤ} (hh : Highest G w R v i) :
    Fixed G R w (Pi.single i 1) := (hh.fixed _).mpr ⟨1,(one_smul _ _).symm⟩

theorem Highest.move {v : Fin d → ℤ} (hh : Highest G w R v i)
    {x : Vec k d} (hx : Fixed G R w x) (hu : (R u).mulVec x ≠ x) :
    (R u).mulVec (Pi.single i 1) ≠ Pi.single i 1 := by
  obtain ⟨c,rfl⟩ := (hh.fixed _).mp hx
  exact fun e => hu (by rw [Matrix.mulVec_smul,e])

namespace Rep
variable [IsAlgClosed k] (V : Rep G d) (h : GroupData G) (hi : irred G) (hc : closed G)
  (ht : torusParam G) (hm : maxT G) (hT : ToriConj G)
include h hi hc ht hT

theorem onExtreme (hw : General G w) (hh : Highest G w V.R (w ∘ V.idx) i) :
    OnExtreme G V.R i :=
  extreme h hc hT V.acts V.matPoly (V.graded ht hw.2) hw.1 (V.weights hw.1)
    (V.closed_highest h hi hc hw.1 hh)

theorem dual_onExtreme (hw : General G w) (hh : Highest G w V.dual (-(w ∘ V.idx)) i) :
    OnExtreme G V.dual i :=
  extreme h hc hT (V.dual_acts h) (V.dual_matPoly h) (V.dual_graded h ht hw.2)
    hw.1 (V.dual_weights hw.1) (V.dual_closed_highest h hi hc hw.1 hh)

include hm in
theorem moved_normal (hw : General G w) (hh : Highest G w V.R (w ∘ V.idx) i)
    (ha : co G a) (hu : u ∈ G) (hh' : High a 1 (u-1)) (hne : V.R u ≠ 1) :
    ∃ z, normal G z ∧
      (V.R u).mulVec ((V.R z).mulVec (Pi.single i 1)) ≠ (V.R z).mulVec (Pi.single i 1) := by
  have he : Highest G (-w) V.dual (-((-w) ∘ V.idx)) i := by
    rw [show -((-w) ∘ V.idx) = w ∘ V.idx by ext; simp]
    exact V.opposite h hi hc ht hm hw.1 hw.2 hh
  exact move_normal h (V.dual_acts h) V.acts (V.paired h).symm (V.dual_matPoly h)
    (V.dual_onExtreme h hi hc ht hT (general_neg h hw) he)
    (V.dual_span h _ (single_ne _ _)) ((V.graded ht hw.2).single i) ha hu hh' hne

theorem dual_moved_normal (hw : General G w) (hh : Highest G w V.R (w ∘ V.idx) i)
    (ha : co G a) (hu : u ∈ G) (hh' : High a 1 (u-1)) (hne : V.dual u ≠ 1) :
    ∃ z, normal G z ∧
      (V.dual u).mulVec ((V.dual z).mulVec (Pi.single i 1)) ≠ (V.dual z).mulVec (Pi.single i 1) :=
  move_normal h V.acts (V.dual_acts h) (V.paired h) V.matPoly
    (V.onExtreme h hi hc ht hT hw hh) (V.span _ (single_ne _ _))
    ((V.dual_graded h ht hw.2).single i) ha hu hh' hne

include hm

theorem moved_line (ha : co G a) (hu : u ∈ G) (hh' : High a 1 (u-1)) (hne : V.R u ≠ 1) :
    ∃ w, General G w ∧ ∃ i, Highest G w V.R (w ∘ V.idx) i ∧
      (V.R u).mulVec (Pi.single i 1) ≠ Pi.single i 1 := by
  have := V.nonempty hne
  obtain ⟨w,hw⟩ := exists_general h
  obtain ⟨i,hh⟩ := V.highest h hi hc ht hm hw.1 hw.2
  obtain ⟨z,hz,he⟩ := V.moved_normal h hi hc ht hm hT hw hh ha hu hh' hne
  obtain ⟨r,hr,hf⟩ := fixed_change h V.acts hw hz hh.base
  obtain ⟨j,hj⟩ := V.highest h hi hc ht hm hr.1 hr.2
  exact ⟨r,hr,j,hj,hj.move hf he⟩

theorem dual_moved_line (ha : co G a) (hu : u ∈ G) (hh' : High a 1 (u-1))
    (hne : V.dual u ≠ 1) :
    ∃ w, General G w ∧ ∃ i, Highest G w V.dual (-(w ∘ V.idx)) i ∧
      (V.dual u).mulVec (Pi.single i 1) ≠ Pi.single i 1 := by
  have := V.nonempty ((V.paired h).nontrivial hu hne)
  obtain ⟨w,hw⟩ := exists_general h
  obtain ⟨i,hh⟩ := V.highest h hi hc ht hm hw.1 hw.2
  obtain ⟨z,hz,he⟩ := V.dual_moved_normal h hi hc ht hT hw hh ha hu hh' hne
  have hop := V.opposite h hi hc ht hm hw.1 hw.2 hh
  obtain ⟨r,hr,hf⟩ := fixed_change h (V.dual_acts h) (general_neg h hw) hz hop.base
  obtain ⟨j,hj⟩ := V.dual_highest h hi hc ht hm hr.1 hr.2
  exact ⟨r,hr,j,hj,hj.move hf he⟩

end Rep
end WC
end

noncomputable section
namespace WC
open WY WG WN
variable {k : Type} [Field k] {n d : ℕ} {G : Set (M k n)}
variable {w : Fin n → ℤ} {u : M k n} {i : Fin d}

theorem Rep.coefficient [Infinite k] (V : Rep G d) (h : GroupData G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hw : General G w)
    (hh : Highest G w V.R (w ∘ V.idx) i) :
    ∃ f, (∀ x ∈ G, ev x f = V.R x i i) ∧ BiWeight G (-w) f := by
  obtain ⟨f,hf⟩ := V.poly i i
  refine ⟨f,hf,?_,?_,?_⟩
  · rw [hf _ h.one,V.one,Matrix.one_apply_eq]
  · intro p hp hq x hx
    rw [hf _ ((h.group _ hp).2.2 _ hx), hf _ hp,hf _ hx, V.mul _ hp _ hx,
      Matrix.mul_apply, Finset.sum_eq_single i]
    · intro j _ hne
      rw [V.edge h hc ht hm (h.co_neg hw.1) (Generic.neg hw.2) hp hq i j
        hne.symm (neg_le_neg (hh.max j)), zero_mul]
    · simp
  · intro q hq hp x hx
    rw [neg_neg] at hp
    rw [hf _ ((h.group _ hx).2.2 _ hq),hf _ hx,hf _ hq, V.mul _ hx _ hq,
      Matrix.mul_apply,Finset.sum_eq_single i]
    · intro j _ hne
      rw [V.edge h hc ht hm hw.1 hw.2 hq hp j i hne (hh.max j),mul_zero]
    · simp

theorem Rep.coefficient_moves (V : Rep G d) (h : GroupData G) (hi : irred G)
    (hu : u ∈ G) (hh : (V.R u).mulVec (Pi.single i 1) ≠ Pi.single i 1)
    {f : P k n} (hf : ∀ x ∈ G, ev x f = V.R x i i) :
    ∃ x ∈ G, ev (x*u) f ≠ ev x f := by
  by_contra! he
  apply hh
  apply sub_eq_zero.mp
  apply V.detects h hi 0 i
  intro x hx _
  have hm := he x hx
  rw [hf _ ((h.group _ hx).2.2 _ hu),hf _ hx,V.mul _ hx _ hu] at hm
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one, Pi.sub_apply,sub_eq_zero]
  exact hm

theorem extreme_detection [IsAlgClosed k] (h : GroupData G) (hi : irred G)
    (hc : closed G) (hred : Reductive G) (ht : torusParam G) (hm : maxT G)
    (hT : ToriConj G) : ExtremeDetection G := by
  intro a ha u hu hh hn
  obtain ⟨d,V,hv⟩ := simple_sep h hred hu hn
  obtain ⟨w,hw,i,hi',he⟩ := V.moved_line h hi hc ht hm hT ha hu hh hv
  obtain ⟨f,hf,hb⟩ := V.coefficient h hc ht hm hw hi'
  exact ⟨-w,f,general_neg h hw,hb,V.coefficient_moves h hi hu he hf⟩

end WC
end

noncomputable section
namespace WC
open WY WN WG
variable {k : Type} [Field k] [Infinite k] {n : ℕ} {G : Set (M k n)}
    {w : Fin n → ℤ}

theorem refine_order (h : GroupData G) (hw : co G w) :
    ∃ v, General G v ∧ ∀ i j, w i < w j → v i < v j := by
  obtain ⟨u,hu⟩ := exists_general h
  obtain ⟨m,hm⟩ := (Set.finite_range (fun p : Fin n × Fin n => u p.1 - u p.2)).bddAbove
  let t := |m| + 1
  let v := t • w + u
  have hlt (i j) (hij : w i < w j) : v i < v j := by
    have hub : u i - u j ≤ m := hm ⟨(i,j),rfl⟩
    have hm' : m < t := lt_of_le_of_lt (le_abs_self m) (lt_add_one _)
    have ht : 0 ≤ t := by unfold t;have := abs_nonneg m;omega
    have he := mul_le_mul_of_nonneg_left (by omega : 1 ≤ w j - w i) ht
    rw [mul_one,mul_sub] at he
    change t*w i + u i < t*w j + u j
    omega
  refine ⟨v,⟨h.co_add (h.co_zsmul t hw) hu.1,?_⟩,hlt⟩
  intro i j he
  have hw' : w i = w j := by
    rcases lt_trichotomy (w i) (w j) with h₁|h₁|h₁
    · exact ((hlt _ _ h₁).ne he).elim
    · exact h₁
    · exact ((hlt _ _ h₁).ne' he).elim
  change t*w i + u i = t*w j + u j at he
  rw [hw'] at he
  exact hu.2 i j (add_left_cancel he)

theorem bruhat_of_general (h : GroupData G) (hb : ∀ v, General G v → Bruhat G v)
    (hw : co G w) : Bruhat G w := by
  obtain ⟨v,hv,hlt⟩ := refine_order h hw
  have hh (x : M k n) (hx : High v 0 x) : High w 0 x :=
    fun i j e => hx i j (sub_neg.mpr (hlt i j (sub_neg.mp e)))
  intro g hg
  obtain ⟨p,q,z,hp,hq,hp',hq',hz,he⟩ := hb v hv g hg
  exact ⟨p,q,z,hp,hq,hh _ hp',hh _ hq',hz,he⟩

end WC
end

end LiuWeyl
