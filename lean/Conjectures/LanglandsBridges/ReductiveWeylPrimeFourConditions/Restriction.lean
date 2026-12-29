import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Curves
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.MatrixGroup
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Polarization

/- 正则半单元的稠密性和 Levi 上的限制映射。 -/

namespace LiuWeyl

noncomputable section
namespace WC
open WY WG MvPolynomial

variable {k : Type} [Field k] {n : ℕ} {U : Submodule k (M k n)}

structure Chart (G : Set (M k n)) (F : Frame U) (δ : P k n)
    {B : Type} [CommRing B] [Algebra k B] (g : M B n) (a : Fin F.d → B) : Prop where
  pt : point G g
  unit : IsUnit g.det
  reg : IsUnit (ev (F.assemble a) δ)
  lift : ∀ (C : Type) [CommRing C] [Algebra k C] (x : M C n) (z : Fin F.d → C),
    point G x → IsUnit x.det → IsUnit (ev (F.assemble z) δ) →
    ∃ e : B →ₐ[k] C, g.map e = x ∧ ∀ j, e (a j) = z j
  ext : ∀ e e' : B →ₐ[k] k, g.map e = g.map e' → (∀ j, e (a j) = e' (a j)) → e = e'

namespace Chart

variable (G : Set (M k n)) (F : Frame U) (δ : P k n)

theorem reduced : IsReduced (CoordRing G) := by
  rw [isReduced_iff]
  intro x hx
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨m,hm⟩ := hx
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem_I] at hm
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_I]
  intro y hy
  exact eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact hm y hy)

abbrev Base (G : Set (M k n)) (d : ℕ) := MvPolynomial (Fin d) (CoordRing G)

def mat (G : Set (M k n)) (d : ℕ) : M (Base G d) n :=
  matrixOf (IsScalarTower.toAlgHom k (CoordRing G) (Base G d))

theorem base_lift {C : Type} [CommRing C] [Algebra k C] {x : M C n}
    (hx : point G x) {d : ℕ} (z : Fin d → C) :
    ∃ u : Base G d →ₐ[k] C, (mat G d).map u = x ∧ ∀ j, u (X j) = z j := by
  let p := pointAlg hx
  let u : Base G d →ₐ[k] C := {
    MvPolynomial.eval₂Hom p.toRingHom z with
    commutes' := by
      intro c
      change MvPolynomial.eval₂Hom p.toRingHom z (algebraMap k (Base G d) c) = _
      rw [MvPolynomial.algebraMap_apply, MvPolynomial.eval₂Hom_C]
      exact p.commutes c }
  refine ⟨u, ?_, fun j => eval₂Hom_X' p.toRingHom z j⟩
  ext i j
  change MvPolynomial.eval₂Hom p.toRingHom z (MvPolynomial.C
    (Ideal.Quotient.mk (I G) (X (i,j)))) = x i j
  rw [eval₂Hom_C]
  change ev x (X (i,j)) = _
  rw [ev, aeval_X]
  rfl

theorem base_ext {d : ℕ} {e e' : Base G d →ₐ[k] k}
    (h : (mat G d).map e = (mat G d).map e')
    (he : ∀ i, e (X i) = e' (X i)) : e = e' := by
  refine MvPolynomial.algHom_ext' ?_ he
  let c := IsScalarTower.toAlgHom k (CoordRing G) (Base G d)
  have hv : (e.comp c).comp (Ideal.Quotient.mkₐ k (I G)) =
      (e'.comp c).comp (Ideal.Quotient.mkₐ k (I G)) := by
    ext x
    exact congrArg (fun m => m x.1 x.2) h
  apply AlgHom.ext
  intro x
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun hv f

abbrev denom : Base G F.d :=
  (mat G F.d).det * ev (F.assemble (MvPolynomial.X (R := CoordRing G))) δ

abbrev Ring := Localization.Away (denom G F δ)
abbrev loc : Base G F.d →ₐ[k] Ring G F δ :=
  IsScalarTower.toAlgHom k (Base G F.d) (Ring G F δ)

theorem build {A : Type} [CommRing A] [Algebra k A] (m : M A n) (u : Fin F.d → A)
    (hp : point G m)
    (hl : ∀ (C : Type) [CommRing C] [Algebra k C] (x : M C n) (z : Fin F.d → C),
      point G x → ∃ e : A →ₐ[k] C, m.map e = x ∧ ∀ j, e (u j) = z j)
    (he : ∀ e e' : A →ₐ[k] k, m.map e = m.map e' → (∀ j, e (u j) = e' (u j)) → e = e')
    (B : Type) [CommRing B] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [IsLocalization.Away (m.det * ev (F.assemble u) δ) B] :
    let L := IsScalarTower.toAlgHom k A B
    Chart G F δ (m.map L) (fun j => L (u j)) := by
  let L := IsScalarTower.toAlgHom k A B
  let d := m.det * ev (F.assemble u) δ
  have eq (C : Type) [CommRing C] [Algebra k C] (p : A →ₐ[k] C) :
      p d = (m.map p).det * ev (F.assemble (fun j => p (u j))) δ := by
    unfold d
    rw [map_mul, ev_map, F.assemble_map]
    exact congrArg (· * _) (p.map_det _)
  have h : IsUnit (L d) := IsLocalization.Away.algebraMap_isUnit d
  rw [eq] at h
  refine ⟨point_map hp L, isUnit_of_dvd_unit (dvd_mul_right _ _) h,
    isUnit_of_dvd_unit (dvd_mul_left _ _) h, ?_, ?_⟩
  · intro C _ _ x z hx hu hδ
    obtain ⟨v,hx',hz⟩ := hl C x z hx
    have hd : IsUnit (v d) := by
      rw [eq, hx', funext hz]
      exact hu.mul hδ
    let e : B →ₐ[k] C := IsLocalization.Away.liftAlgHom _ hd
    have hv (q : A) : e (L q) = v q := IsLocalization.Away.lift_eq _ hd q
    refine ⟨e,?_,fun j => (hv _).trans (hz j)⟩
    ext i j
    exact (hv _).trans (congrArg (fun a => a i j) hx')
  · intro e e' hm hz
    have hc : e.comp L = e'.comp L := he _ _ hm hz
    apply AlgHom.toRingHom_injective
    exact IsLocalization.ringHom_ext (Submonoid.powers d)
      (RingHom.ext fun x => DFunLike.congr_fun hc x)

set_option maxHeartbeats 480000 in
theorem mat_point (d : ℕ) : point G (mat G d) := by
  unfold mat
  apply matrixOf_point

set_option maxHeartbeats 430000 in
theorem universal : Chart G F δ ((mat G F.d).map (loc G F δ)) (fun j => loc G F δ (X j)) := by
  exact build G F δ (mat G F.d) (MvPolynomial.X (R := CoordRing G))
    (mat_point G F.d)
    (fun _ _ _ _ z h => base_lift G h z) (fun _ _ h e => base_ext G h e) (Ring G F δ)

end Chart
end WC
end

noncomputable section
namespace WC
open WY WG
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {U V : Submodule k (M k n)} {δ : P k n}

structure Regular (G : Set (M k n)) (U V : Submodule k (M k n)) (δ : P k n) : Prop where
  group : GroupData G
  closed : WG.closed G
  diag : ∀ x ∈ U, WY.diag x
  le : U ≤ V
  stable : ∀ g ∈ G, ∀ x ∈ V, g*x*g⁻¹ ∈ V
  exists_reg : ∃ x ∈ U, ev x δ ≠ 0
  tangent : ∀ x ∈ U, ev x δ ≠ 0 → ∀ v ∈ V,
    ∃ y, lie G y ∧ ∃ u ∈ U, v = y*x - x*y + u

variable {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]

def ad (g x : M B n) := g * x * g⁻¹

theorem ad_map {g : M B n} (hg : IsUnit g.det) (x : M B n) (e : B →ₐ[k] C) :
    (ad g x).map e = ad (g.map e) (x.map e) := by
  have he : (g.map e)⁻¹ = g⁻¹.map e := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hg]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [ad, ad, he, Matrix.map_mul, Matrix.map_mul]

theorem ad_mul (g h x : M k n) : ad (g*h) x = ad g (ad h x) := by
  simp only [ad, Matrix.mul_inv_rev, Matrix.mul_assoc]

theorem ad_one (x : M k n) : ad 1 x = x := by
  rw [ad, inv_one, Matrix.one_mul, Matrix.mul_one]

theorem ad_right {g : M k n} (hg : IsUnit g.det) (x : M k n) :
    ad g (ad g⁻¹ x) = x := by
  rw [← ad_mul, Matrix.mul_nonsing_inv _ hg, ad_one]

theorem ad_left {g : M k n} (hg : IsUnit g.det) (x : M k n) :
    ad g⁻¹ (ad g x) = x := by
  rw [← ad_mul, Matrix.nonsing_inv_mul _ hg, ad_one]

theorem Regular.cover (D : Regular G U V δ) {g t : M k n} (hg : g ∈ G)
    (ht : t ∈ U) (hδ : ev t δ ≠ 0) {v} (hv : v ∈ V) :
    ∃ y, lie G y ∧ ∃ u ∈ U, ad g (y*t - t*y + u) = v := by
  have hgt := D.stable g⁻¹ (D.group.group _ hg).2.1 v hv
  obtain ⟨y,hy,u,hu,he⟩ := D.tangent t ht hδ _ hgt
  refine ⟨y,hy,u,hu,?_⟩
  rw [← he]
  exact ad_right (D.group.det hg) v

theorem Regular.extend [Infinite k] (D : Regular G U V δ)
    {f : P k n} (h : ∀ x ∈ U, ev x δ ≠ 0 → ev x f = 0) : ∀ x ∈ U, ev x f = 0 := by
  let F := frame U
  have eq : F.poly δ * F.poly f = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [← MvPolynomial.aeval_eq_eval, map_mul, F.poly_eval, F.poly_eval, map_zero]
    by_cases he : ev (F.make v) δ = 0
    · rw [he,zero_mul]
    rw [h _ (F.mem v) he,mul_zero]
  obtain ⟨x,hx,hδ⟩ := D.exists_reg
  have hn : F.poly δ ≠ 0 := by
    intro hz
    apply hδ
    rw [← F.make_read x hx, ← F.poly_eval, hz, map_zero]
  intro y hy
  rw [← F.make_read y hy, ← F.poly_eval, (mul_eq_zero.mp eq).resolve_left hn, map_zero]

end WC
end

noncomputable section
namespace WC
open WY WG MvPolynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {U V : Submodule k (M k n)} {δ : P k n}
variable {B C : Type} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
variable {F : Frame U} (R : Frame V) {g : M B n} {a : Fin F.d → B}

def sample (F : Frame U) (R : Frame V) (g : M B n) (a : Fin F.d → B) :
    MvPolynomial (Fin R.d) k →ₐ[k] B :=
  aeval (R.project (ad g (F.assemble a)))

theorem sample_map (c : Chart G F δ g a) (e : B →ₐ[k] C) (i : Fin R.d) :
    e (sample F R g a (X i)) =
      R.project (ad (g.map e) ((F.assemble a).map e)) i := by
  rw [sample, aeval_X, R.project_map, ad_map c.unit]

theorem sample_value (c : Chart G F δ g a) (e : B →ₐ[k] k) (z : MvPolynomial (Fin R.d) k) :
    e (sample F R g a z) =
      aeval (R.read (ad (g.map e) ((F.assemble a).map e))) z := by
  have h : e.comp (sample F R g a) = aeval (R.read (ad (g.map e) ((F.assemble a).map e))) := by
    ext j
    rw [AlgHom.comp_apply, sample_map R c, R.project_base, aeval_X]
  exact DFunLike.congr_fun h z

theorem Chart.specialize (D : Regular G U V δ) (c : Chart G F δ g a) (e : B →ₐ[k] k) :
    g.map e ∈ G ∧ (F.assemble a).map e ∈ U ∧ ev ((F.assemble a).map e) δ ≠ 0 := by
  refine ⟨D.closed _ ?_ (point_map c.pt e), ?_, ?_⟩
  · have h := c.unit.map e
    rw [e.map_det] at h
    exact (Matrix.isUnit_iff_isUnit_det _).mpr h
  · rw [F.assemble_map, F.assemble_base]
    exact F.mem _
  · rw [← ev_map]
    exact (c.reg.map e).ne_zero

theorem Chart.realize (D : Regular G U V δ) (c : Chart G F δ g a)
    {h t : M k n} (hh : h ∈ G) (ht : t ∈ U) (hδ : ev t δ ≠ 0) :
    ∃ e : B →ₐ[k] k, g.map e = h ∧ (F.assemble a).map e = t := by
  have hA : F.assemble (F.read t) = t := by rw [F.assemble_base, F.make_read t ht]
  obtain ⟨e,he,hz⟩ := c.lift k h (F.read t) (rational_point hh)
    (D.group.det hh) (by rw [hA]; exact isUnit_iff_ne_zero.mpr hδ)
  exact ⟨e,he,by rw [F.assemble_map, funext hz, hA]⟩

theorem Chart.nontrivial (D : Regular G U V δ) (c : Chart G F δ g a) : Nontrivial B := by
  obtain ⟨t,ht,hδ⟩ := D.exists_reg
  obtain ⟨e,_⟩ := c.realize D D.group.one ht hδ
  exact e.toRingHom.domain_nontrivial

theorem path_unit {h : M k n} (hh : IsUnit h.det) (y : M k n) :
    IsUnit (path h y).det := by
  apply eps_unit (show 0 < 2 by decide)
  have he : drop k (path h y).det = ((path h y).map (drop k)).det := (drop k).map_det _
  rw [path_drop] at he
  exact he ▸ hh.ne_zero

set_option maxHeartbeats 470000 in
theorem jet_sample (D : Regular G U V δ) (c : Chart G F δ g a) :
    JetFull (sample F R g a) := by
  intro e i
  let h := g.map e
  let t := (F.assemble a).map e
  obtain ⟨hh,ht,hδ⟩ := c.specialize D e
  obtain ⟨y,hy,u,hu,he⟩ := D.cover hh ht hδ (R.mem (Pi.single i 1))
  let z := fun j => jet2 (e (a j)) (F.read u j)
  have hz : F.assemble z = path t u := by
    unfold z t
    rw [F.assemble_jet, F.make_read u hu, F.assemble_map, F.assemble_base]
  have huδ : IsUnit (ev (F.assemble z) δ) := by
    apply eps_unit (show 0 < 2 by decide)
    change drop k _ ≠ 0
    rw [ev_map, hz, path_drop]
    exact hδ
  obtain ⟨φ,hφ,hz'⟩ := c.lift (J k) (path h (h*y)) z (path_point D.group hh hy)
    (path_unit (D.group.det hh) _) huδ
  have hφe : (drop k).comp φ = e := by
    apply c.ext
    · change (g.map φ).map (drop k) = _
      rw [hφ, path_drop]
    · intro j
      rw [AlgHom.comp_apply, hz']
      exact jet2_drop _ _
  refine ⟨φ,fun b => DFunLike.congr_fun hφe b,?_⟩
  intro j
  rw [sample_map R c φ, hφ, F.assemble_map a φ, funext hz', hz]
  change R.project (path h (h*y) * path t u * (path h (h*y))⁻¹) j = _
  rw [path_conj (D.group.det hh), R.project_jet, sample_map R c e, R.project_base]
  change jet2 _ (R.read (ad h (y*t - t*y + u)) j) = _
  rw [he, R.read_make]
  by_cases hj : j = i
  · subst j
    simp [ad,t]
  · simp [pderiv_X_of_ne hj, Pi.single_eq_of_ne hj,ad,t]

end WC
end

noncomputable section
namespace WC
open WY WG MvPolynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {U V : Submodule k (M k n)} {δ : P k n}

theorem Chart.use (G : Set (M k n)) (F : Frame U) (δ : P k n) {Z : Prop}
    (H : ∀ (B : Type) [CommRing B] [Algebra k B] [Algebra.FiniteType k B]
      [IsReduced B] (g : M B n) (a : Fin F.d → B), Chart G F δ g a → Z) : Z := by
  have : IsReduced (CoordRing G) := Chart.reduced G
  exact H (Chart.Ring G F δ) _ _ (Chart.universal G F δ)

variable [IsAlgClosed k]

theorem dense (p : ℕ) [Fact p.Prime] [CharP k p] (D : Regular G U V δ) {f : P k n}
    (h : ∀ g ∈ G, ∀ t ∈ U, ev t δ ≠ 0 → ev (ad g t) f = 0) :
    ∀ x ∈ V, ev x f = 0 := by
  let R := frame V
  let F := frame U
  apply Chart.use G F δ
  intro B _ _ _ _ g a c
  have : Nontrivial B := c.nontrivial D
  have eq : R.poly f = 0 := by
    apply injective p _ (full_diff p _ (jet_sample R D c))
    rw [map_zero]
    apply IsNilpotent.eq_zero
    apply nil_of_points k
    intro e
    obtain ⟨hg,ht,hδ⟩ := c.specialize D e
    rw [sample_value R c e, R.poly_eval, R.make_read (ad (g.map e) ((F.assemble a).map e)) (D.stable _ hg _ (D.le ht))]
    exact h _ hg _ ht hδ
  intro x hx
  rw [← R.make_read x hx, ← R.poly_eval, eq, map_zero]

def conj (g : M k n) (f : P k n) : P k n :=
  bind₁ (WG.right g⁻¹) (bind₁ (WG.left g) f)

omit [IsAlgClosed k] in
theorem conj_eval (g x : M k n) (f : P k n) :
    ev x (conj g f) = ev (ad g x) f := by
  rw [conj, right_eval, left_eval]
  change ev (g * (x * g⁻¹)) f = _
  rw [← Matrix.mul_assoc, ad]

theorem dense_invariant (p : ℕ) [Fact p.Prime] [CharP k p] (D : Regular G U V δ) (f h : P k n)
    (hf : ∀ g ∈ G, ∀ t ∈ U, ev t δ ≠ 0 → ev (ad g t) h = ev t f) :
    (∀ g ∈ G, ∀ x ∈ V, ev (ad g x) h = ev x h) ∧
    ∀ x ∈ U, ev x h = ev x f := by
  constructor
  · intro g hg x hx
    rw [← conj_eval, ← sub_eq_zero, ← map_sub]
    apply dense p D _ x hx
    intro b hb t ht hδ
    rw [map_sub, conj_eval, ← ad_mul, hf _ ((D.group.group _ hg).2.2 _ hb) t ht hδ,
      hf b hb t ht hδ, sub_self]
  · intro x hx
    rw [← sub_eq_zero, ← map_sub]
    apply D.extend _ x hx
    intro t ht hδ
    rw [map_sub, sub_eq_zero]
    simpa only [ad_one] using hf 1 D.group.one t ht hδ

end WC
end

noncomputable section
namespace WC
open WY WG
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

def Cartan (x : M k n) (G : Set (M k n)) : Prop :=
  ∀ y, lie G y → ∀ i j, i ≠ j → y i j ≠ 0 → x i i ≠ x j j

theorem regular_diag {x y : M k n} (hx : WY.diag x) (hr : Cartan x G)
    (hy : lie G y) (he : Commute y x) : WY.diag y := by
  intro i j h
  by_contra hne
  exact hr y hy i j h hne ((diag_comm hx).mp he i j hne)

theorem comm_entry {x : M k n} (hx : WY.diag x) (y : M k n) (i j : Fin n) :
    (y*x-x*y) i j = y i j * (x j j - x i i) := by
  rw [diag_eq hx]
  simp only [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
  ring

theorem shift_lie (h : GroupData G) {x y : M k n} (hx : lie G x) (hd : WY.diag x)
    (hy : lie G y) (c : k) : lie G (y - c • (y*x - x*y)) := by
  let v := fun i => x i i
  let a := algebraMap k (Jet k 2)
  have hv : lie G (Matrix.diagonal v) := (diag_eq hd) ▸ hx
  have he : firstJet (y - c • (y*x - x*y)) = shift v (a c) (firstJet y) := by
    ext i j
    simp only [firstJet_eq, shift, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, Matrix.sub_apply y, comm_entry hd, map_sub, map_mul, v, a]
    by_cases hij : i = j
    · subst j
      simp
    · rw [Matrix.one_apply_ne hij]
      ring
  rw [lie_jet h.one, he]
  apply shift_point h hv (a c) ((lie_jet h.one y).mp hy) (cut_sq (by decide : 1 ≤ 1))
  intro i j
  apply RingHom.mem_ker.mpr
  have hd' : cut k (show 1 ≤ 2 by decide) (delta k) = 0 := by
    rw [delta, cut_jet, jet_zero, pow_one]
  by_cases hij : i = j
  · simp [hij]
  · simp only [firstJet_eq, Matrix.add_apply, Matrix.one_apply_ne hij, zero_add,
      Matrix.smul_apply, smul_eq_mul, map_mul, hd', zero_mul, mul_zero]

theorem tangent_step (h : GroupData G) {x : M k n} (hx : lie G x) (hd : WY.diag x)
    (hr : Cartan x G) {v : M k n} (hv : lie G v) (S : Finset (IX n)) :
    ∃ y, lie G y ∧ ∃ u, lie G u ∧ v = y*x - x*y + u ∧
    ∀ b ∈ S, b.1 ≠ b.2 → u b.1 b.2 = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,lie_0 h,v,hv,by simp,by simp⟩
  | @insert b S _ ih =>
    obtain ⟨y,hy,u,hu,he,hs⟩ := ih
    by_cases hb : b.1 ≠ b.2 → u b.1 b.2 = 0
    · refine ⟨y,hy,u,hu,he,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hb
      exact hs j hj
    push Not at hb
    have hn := sub_ne_zero.mpr (hr u hu _ _ hb.1 hb.2).symm
    let c := (x b.2 b.2 - x b.1 b.1)⁻¹
    refine ⟨y+c • u,lie_linear y u hy hu c,u-c • (u*x-x*u),shift_lie h hx hd hu c,?_,?_⟩
    · rw [he, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
      abel
    · intro j hj hij
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, comm_entry hd]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [mul_left_comm, inv_mul_cancel₀ hn, mul_one, sub_self]
      · rw [hs _ hj hij, zero_mul, mul_zero, sub_zero]

def torSpace (h : GroupData G) : Submodule k (M k n) :=
  Submodule.ofLinearComb {x | lie G x ∧ WY.diag x}
    ⟨0,lie_0 h, fun _ _ _ => rfl⟩ (by
      intro x hx y hy a b
      refine ⟨lie_plus (lie_scale h hx.1 a) (lie_scale h hy.1 b),?_⟩
      intro i j hij
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        hx.2 i j hij, hy.2 i j hij, smul_zero, smul_zero, add_zero])

theorem tangent (h : GroupData G) {x : M k n} (hx : x ∈ torSpace h) (hr : Cartan x G)
    {v : M k n} (hv : v ∈ tangentSpace h) :
    ∃ y, lie G y ∧ ∃ u ∈ torSpace h, v = y*x - x*y + u := by
  obtain ⟨y,hy,u,hu,he,hs⟩ := tangent_step h hx.1 hx.2 hr hv Finset.univ
  exact ⟨y,hy,u,⟨hu,fun i j => hs (i,j) (Finset.mem_univ _)⟩,he⟩

end WC
end

noncomputable section
namespace WC
open WY WG MvPolynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

def Distinct (G : Set (M k n)) : Prop :=
  ∀ y, lie G y → ∀ i j, i ≠ j → y i j ≠ 0 → ∃ w, co G w ∧ (w i : k) ≠ (w j : k)

def active (G : Set (M k n)) : Finset (IX n) := by
  classical
  exact Finset.univ.filter (fun b => b.1 ≠ b.2 ∧ ∃ y, lie G y ∧ y b.1 b.2 ≠ 0)

theorem mem_active {b : IX n} :
    b ∈ active G ↔ b.1 ≠ b.2 ∧ ∃ y, lie G y ∧ y b.1 b.2 ≠ 0 := by
  classical
  simp only [active, Finset.mem_filter, Finset.mem_univ, true_and]

def discr (G : Set (M k n)) : P k n :=
  ∏ b ∈ active G, (X (b.1,b.1) - X (b.2,b.2))

theorem discr_Cartan {x : M k n} (hx : ev x (discr G) ≠ 0) : Cartan x G := by
  intro y hy i j hij hne
  rw [discr, map_prod, Finset.prod_ne_zero_iff] at hx
  have hh := hx (i,j) (mem_active.mpr ⟨hij,y,hy,hne⟩)
  simpa only [ev, map_sub, aeval_X, coords, sub_ne_zero] using hh

theorem exists_discr [Infinite k] (h : GroupData G) (hd : Distinct G) :
    ∃ x ∈ torSpace h, ev x (discr G) ≠ 0 := by
  let R := frame (torSpace h)
  have hn : R.poly (discr G) ≠ 0 := by
    rw [Frame.poly, discr, map_prod, Finset.prod_ne_zero_iff]
    intro b hb he
    obtain ⟨hne,y,hy,hb⟩ := mem_active.mp hb
    obtain ⟨w,hw,hd'⟩ := hd y hy _ _ hne hb
    let t := Matrix.diagonal (coVec (⟨w,hw⟩ : Co G))
    have ht : t ∈ torSpace h :=
      ⟨co_lie h ⟨w,hw⟩,fun _ _ hij => Matrix.diagonal_apply_ne _ hij⟩
    have ht' := congrArg (aeval (R.read t)) he
    change aeval (R.read t) (R.poly (X (b.1,b.1) - X (b.2,b.2))) = _ at ht'
    rw [R.poly_eval, R.make_read t ht, map_zero] at ht'
    exact hd' (by simpa only [ev, t, map_sub, aeval_X, coords, Matrix.diagonal_apply_eq,
      coVec, sub_eq_zero] using ht')
  by_contra! hz
  apply hn
  apply MvPolynomial.funext
  intro v
  rw [← MvPolynomial.aeval_eq_eval, R.poly_eval, hz _ (R.mem v), map_zero]

theorem regular [Infinite k] (h : GroupData G) (hc : closed G) (hd : Distinct G) :
    Regular G (torSpace h) (tangentSpace h) (discr G) :=
  ⟨h,hc,fun _ hx => hx.2, fun _ hx => hx.1,
    fun _ hg _ hx => lie_conj h hx hg, exists_discr h hd,
    fun _ hx hδ _ hv => tangent h hx (discr_Cartan hδ) hv⟩

theorem dense_lie [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : GroupData G) (hc : closed G) (hd : Distinct G) {f : P k n}
    (hf : ∀ g ∈ G, ∀ t, lie G t → WY.diag t → ev (g*t*g⁻¹) f = 0) :
    ∀ x, lie G x → ev x f = 0 :=
  dense p (regular h hc hd) fun g hg t ht _ => hf g hg t ht.1 ht.2

end WC
end

noncomputable section
namespace WC
open WY WG Polynomial
variable {k : Type} [Field k] {n m : ℕ} {G : Set (M k n)}

def high (k : Type) [Field k] (m : ℕ) : Jet k (m+1) := jet k (m+1) (X^m)

theorem high_sq (k : Type) [Field k] (hm : 0 < m) : high k m ^ 2 = 0 := by
  rw [high, ← map_pow, jet_zero, ← pow_mul]
  exact pow_dvd_pow _ (by omega)

theorem high_ne (k : Type) [Field k] (m : ℕ) : high k m ≠ 0 := by
  rw [high, Ne, jet_zero, X_pow_dvd_iff]
  intro h
  simpa using h m m.lt_succ_self

def jetLift (k : Type) [Field k] (hm : 0 < m) : J k →ₐ[k] Jet k (m+1) :=
  Ideal.Quotient.liftₐ (XI k ^ 2) (aeval (high k m)) (by
    intro f hf
    rw [XI, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hf
    obtain ⟨q,rfl⟩ := hf
    rw [map_mul, map_pow, aeval_X, high_sq k hm, zero_mul])

theorem jetLift_apply (hm : 0 < m) (a b : k) :
    jetLift k hm (jet2 a b) =
      algebraMap k (Jet k (m+1)) a + algebraMap k (Jet k (m+1)) b * high k m := by
  rw [jet2, map_add, map_mul, (jetLift k hm).commutes, (jetLift k hm).commutes]
  exact congrArg (fun t => _ + _ * t) (aeval_X (high k m))

theorem jetLift_zero (hm : 0 < m) {x : J k} (hx : jetLift k hm x = 0) : x = 0 := by
  obtain ⟨b,hb⟩ := jet2_repr x
  rw [hb, jetLift_apply] at hx
  have ha := congrArg (eps k (by omega : 0 < m+1)) hx
  simp only [map_add, map_mul, high, eps_jet, map_pow, aeval_X, zero_pow hm.ne',
    mul_zero, add_zero, AlgHom.commutes, Algebra.algebraMap_self_apply, map_zero] at ha
  rw [ha, map_zero, zero_add] at hx
  have hz : b = 0 := by
    by_contra hn
    have hu : IsUnit (algebraMap k (Jet k (m+1)) b) :=
      (isUnit_iff_ne_zero.mpr hn).map _
    exact high_ne k m (hu.mul_right_eq_zero.mp hx)
  rw [hb, ha, hz, jet2_base, map_zero]

theorem cut_repr {z : Jet k (m+1)} (hz : cut k m.le_succ z = 0) :
    ∃ a : k, z = algebraMap k (Jet k (m+1)) a * high k m := by
  obtain ⟨f,rfl⟩ := jet_surj z
  rw [cut_jet, jet_zero, X_pow_dvd_iff] at hz
  refine ⟨f.coeff m, ?_⟩
  change jet k (m+1) f = jet k (m+1) (C (f.coeff m)) * jet k (m+1) (X^m)
  rw [← map_mul, ← sub_eq_zero, ← map_sub, jet_zero, X_pow_dvd_iff]
  intro i hi
  rw [coeff_sub, coeff_C_mul_X_pow]
  by_cases he : m = i
  · simp [he]
  · simp [Ne.symm he, hz i (by omega)]

theorem cut_lie (h : GroupData G) (hm : 0 < m) {z : M (Jet k (m+1)) n}
    (hz : point G z) (hc : z.map (cut k m.le_succ) = 1) :
    ∃ y, lie G y ∧ ∀ i j, i ≠ j → z i j ≠ 0 → y i j ≠ 0 := by
  have hw (i j : Fin n) : cut k m.le_succ (z i j - (1 : M (Jet k (m+1)) n) i j) = 0 := by
    rw [map_sub, sub_eq_zero]
    change (z.map (cut k m.le_succ)) i j = ((1 : M (Jet k (m+1)) n).map (cut k m.le_succ)) i j
    rw [hc, Matrix.map_one _ (map_zero _) (map_one _)]
  choose v hv using fun i j => cut_repr (hw i j)
  let y := Matrix.of v
  have he : (firstJet y).map (jetLift k hm) = z := by
    ext i j
    change jetLift k hm (jet2 ((1 : M k n) i j) (v i j)) = _
    rw [jetLift_apply, ← hv]
    have h1 : algebraMap k (Jet k (m+1)) ((1 : M k n) i j) =
        (1 : M (Jet k (m+1)) n) i j := by
      exact congrArg (fun z : M (Jet k (m+1)) n => z i j)
        (Matrix.map_one (algebraMap k (Jet k (m+1))) (map_zero _) (map_one _))
    rw [h1, add_sub_cancel]
  refine ⟨y,(lie_jet h.one y).mpr ?_,?_⟩
  · intro f hf
    apply jetLift_zero hm
    rw [ev_map, he, hz f hf]
  · intro i j hij hne hy
    have hh := hv i j
    change v i j = 0 at hy
    rw [hy, map_zero, zero_mul, Matrix.one_apply_ne hij, sub_zero] at hh
    exact hne hh

end WC
end

noncomputable section
namespace WC
open WY WG Polynomial
variable {k : Type} [Field k] {n m : ℕ} {G : Set (M k n)}

theorem eps_one {x : Jet k 1} (hx : eps k (show 0 < 1 by decide) x = 0) : x = 0 := by
  obtain ⟨f,rfl⟩ := jet_surj x
  rw [eps_jet] at hx
  rw [jet_zero, pow_one, X_dvd_iff, coeff_zero_eq_eval_zero]
  simpa using hx

theorem matrix_eps {x : M (Jet k 1) n} (hx : x.map (eps k (by decide : 0 < 1)) = 1) :
    x = 1 := by
  ext i j
  apply sub_eq_zero.mp
  apply eps_one
  rw [map_sub,sub_eq_zero]
  change (x.map (eps k (by decide : 0 < 1))) i j =
    ((1 : M (Jet k 1) n).map (eps k (by decide : 0 < 1))) i j
  rw [hx, Matrix.map_one _ (map_zero _) (map_one _)]

theorem near_unit {x : M (Jet k (m+1)) n} (hx : x.map (eps k (by omega : 0 < m+1)) = 1) :
    IsUnit x := by
  rw [Matrix.isUnit_iff_isUnit_det]
  apply eps_unit (by omega)
  have he := (eps k (by omega : 0 < m+1)).map_det x
  change eps k _ x.det = (x.map (eps k (by omega : 0 < m+1))).det at he
  rw [he, hx, Matrix.det_one]
  exact one_ne_zero

theorem near_diag {x : M (Jet k (m+1)) n} (hx : x.map (eps k (by omega : 0 < m+1)) = 1)
    (i : Fin n) : IsUnit (x i i) := by
  apply eps_unit (by omega)
  change (x.map (eps k (by omega : 0 < m+1))) i i ≠ 0
  rw [hx, Matrix.one_apply_eq]
  exact one_ne_zero

theorem cut_diag (h : GroupData G) (hm : 0 < m) {z : M (Jet k (m+1)) n}
    (hz : point G z) (hc : z.map (cut k m.le_succ) = 1)
    {t : Fin n → k} (hr : Cartan (Matrix.diagonal t) G)
    (he : Commute z ((Matrix.diagonal t).map (algebraMap k (Jet k (m+1))))) :
    z = Matrix.diagonal (fun i => z i i) := by
  obtain ⟨y,hy,hw⟩ := cut_lie h hm hz hc
  ext i j
  by_cases hij : i = j
  · subst j
    rw [Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ hij]
  by_contra hne
  have hv := hr y hy i j hij (hw i j hij hne)
  rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at hv
  have hu : IsUnit (algebraMap k (Jet k (m+1)) (t j - t i)) :=
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hv.symm)).map _
  apply hne
  apply hu.mul_left_eq_zero.mp
  have eq := congrArg (fun a => a i j) he.eq
  rw [Matrix.diagonal_map (map_zero _), Matrix.mul_diagonal, Matrix.diagonal_mul] at eq
  rw [map_sub, mul_sub, eq, mul_comm, sub_self]

theorem one_of_diagonal {B : Type} [CommRing B] {x z : M B n} {w : Fin n → B}
    (hw : ∀ i, IsUnit (w i)) (hx : ∀ i, IsUnit (x i i))
    (hd : z = Matrix.diagonal (fun i => z i i))
    (he : z * (Matrix.diagonal w * x) = x * Matrix.diagonal w) : z = 1 := by
  rw [hd] at he
  ext i j
  by_cases hij : i = j
  · subst j
    have eq := congrArg (fun a => a i i) he
    rw [Matrix.diagonal_mul, Matrix.diagonal_mul, Matrix.mul_diagonal] at eq
    rw [Matrix.one_apply_eq]
    apply ((hw i).mul (hx i)).mul_right_cancel
    rw [eq, one_mul, mul_comm]
  · rw [hd, Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]

theorem commute_mul_inv {B : Type} [CommRing B] {x y z : M B n}
    (hx : Commute x z) (hy : Commute y z) (hu : IsUnit y) :
    Commute (x*y⁻¹) z := by
  have he : x*y⁻¹*y = x := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
      Matrix.mul_one]
  apply hu.mul_right_cancel
  change x*y⁻¹*z*y = z*(x*y⁻¹)*y
  rw [Matrix.mul_assoc, ← hy.eq, ← Matrix.mul_assoc, he, Matrix.mul_assoc, he, hx.eq]

end WC
end

noncomputable section
namespace WC
open WY WG
variable {k : Type} [Field k] {n m : ℕ} {G : Set (M k n)}

theorem commute_diagonal {B : Type} [CommRing B] (u v : Fin n → B) :
    Commute (Matrix.diagonal u) (Matrix.diagonal v) := by
  show _ * _ = _ * _
  simp only [Matrix.diagonal_mul_diagonal, mul_comm]

theorem det_nonzero (h : GroupData G) {d : Fin n → k} (hd : Matrix.diagonal d ∈ G) :
    ∀ i, IsUnit (d i) := by
  have hn := (h.det hd).ne_zero
  rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hn
  exact fun i => isUnit_iff_ne_zero.mpr (hn i (Finset.mem_univ _))

theorem commute_cut_step (h : GroupData G) (hm : 0 < m) {x : M (Jet k (m+1)) n}
    (hx : point G x) (he : x.map (eps k m.succ_pos) = 1)
    {t : Fin n → k} (hr : Cartan (Matrix.diagonal t) G)
    (hc : Commute x ((Matrix.diagonal t).map (algebraMap k (Jet k (m+1)))))
    {d : Fin n → k} (hd : Matrix.diagonal d ∈ G)
    (ih : Commute (x.map (cut k m.le_succ)) ((Matrix.diagonal d).map (algebraMap k (Jet k m)))) :
    Commute x ((Matrix.diagonal d).map (algebraMap k (Jet k (m+1)))) := by
  let A := algebraMap k (Jet k (m+1))
  let D := (Matrix.diagonal d).map A
  let z := x * D * (D * x)⁻¹
  let q := cut k m.le_succ
  have hu : IsUnit D := ((h.group _ hd).1).map A.mapMatrix
  have hw := hu.mul (near_unit he)
  have hz : point G z := point_mul h (point_right h hd hx)
    (point_inv h (point_left h hd hx) hw)
  have heq : z * (D*x) = x*D := by
    rw [show z = x*D*(D*x)⁻¹ from rfl, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hw), Matrix.mul_one]
  have hq : z.map q = 1 := by
    have hu' : IsUnit ((D*x).map q) := hw.map q.mapMatrix
    apply hu'.mul_right_cancel
    rw [← Matrix.map_mul, heq, Matrix.one_mul, Matrix.map_mul, Matrix.map_mul]
    unfold D A
    rw [map_base]
    exact ih.eq
  have hc' : Commute D ((Matrix.diagonal t).map A) := by
    unfold D
    rw [Matrix.diagonal_map (map_zero _), Matrix.diagonal_map (map_zero _)]
    exact commute_diagonal _ _
  have hz' := cut_diag h hm hz hq hr (commute_mul_inv (hc.mul_left hc') (hc'.mul_left hc) hw)
  have hz1 : z = 1 := by
    unfold D at heq
    rw [Matrix.diagonal_map (map_zero _)] at heq
    exact one_of_diagonal (fun i => (det_nonzero h hd i).map A) (near_diag he) hz' heq
  rw [hz1, Matrix.one_mul] at heq
  exact heq.symm

theorem commute_jet (h : GroupData G) {t : Fin n → k} (hr : Cartan (Matrix.diagonal t) G)
    {d : Fin n → k} (hd : Matrix.diagonal d ∈ G)
    {x : M (Jet k (m+1)) n} (hx : point G x) (he : x.map (eps k m.succ_pos) = 1)
    (hc : Commute x ((Matrix.diagonal t).map (algebraMap k (Jet k (m+1))))) :
    Commute x ((Matrix.diagonal d).map (algebraMap k (Jet k (m+1)))) := by
  induction m with
  | zero =>
    rw [matrix_eps he]
    exact Commute.one_left _
  | succ m ih =>
    let q := cut k (m+1).le_succ
    apply commute_cut_step h m.succ_pos hx he hr hc hd
    apply ih (point_map hx q)
    · have hq : (x.map q).map (eps k m.succ_pos) = x.map (eps k (m+1).succ_pos) := by
        ext i j
        exact eps_cut (m+1).le_succ m.succ_pos (m+1).succ_pos (x i j)
      rw [hq,he]
    · have hh := congrArg (fun a => a.map q) hc.eq
      rw [Matrix.map_mul,Matrix.map_mul,map_base] at hh
      exact hh

end WC
end

noncomputable section
namespace WC
open WY WG Polynomial
variable {k : Type} [Field k] {n : ℕ}

theorem translate_comp {B : Type} [CommRing B] [Algebra k B]
    (e : k[X] →ₐ[k] B) (p : k[X]) :
    e (aeval (X+1 : k[X]) p) = aeval (e (X+1)) p := by
  have h : e.comp (aeval (X+1 : k[X])) = aeval (e (X+1)) := by
    ext
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
  exact DFunLike.congr_fun h p

theorem translate_zero (p : k[X])
    (hp : ∀ m : ℕ, aeval (jet k (m+1) (X+1)) p = 0) (x : k) : aeval x p = 0 := by
  have he : aeval (X+1 : k[X]) p = 0 := by
    ext m
    have hz := hp m
    rw [← translate_comp, jet_zero, X_pow_dvd_iff] at hz
    rw [coeff_zero, hz m m.lt_succ_self]
  have hh := translate_comp (aeval (x-1)) p
  rwa [he, map_zero, map_add, aeval_X, map_one, sub_add_cancel, eq_comm] at hh

theorem co_zero (w : Fin n → ℤ) (f : P k n)
    (h : ∀ (m : ℕ) (a : (Jet k (m+1))ˣ), eps k m.succ_pos a = 1 → ev (ptB w a) f = 0)
    (c : kˣ) : ev (pt w c) f = 0 := by
  obtain ⟨d,p,hp⟩ := co_poly w f
  have he : aeval (c : k) p = 0 := by
    apply translate_zero
    intro m
    let x := jet k (m+1) (X+1)
    have hx : eps k m.succ_pos x = 1 := by
      rw [show x = jet k (m+1) (X+1) from rfl,eps_jet,map_add,aeval_X,map_one,zero_add]
    have hu := eps_unit _ x (by rw [hx]; exact one_ne_zero)
    have ha := hp _ hu.unit
    rw [h m hu.unit hx,mul_zero] at ha
    exact ha.symm
  rw [← hp k c] at he
  exact (c.isUnit.pow d).mul_right_eq_zero.mp he

end WC
end

noncomputable section
namespace WC
open WY WG
variable {k : Type} [Field k] {n m : ℕ} {G : Set (M k n)}
variable {B : Type} [CommRing B] [Algebra k B]

theorem commute_conj {u v x y : M B n} (h : v*u = 1) (hc : Commute x y) :
    Commute (u*x*v) (u*y*v) := by
  change u*x*v*(u*y*v) = u*y*v*(u*x*v)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc v u, h, Matrix.one_mul, ← Matrix.mul_assoc v u, h,
    Matrix.one_mul, ← Matrix.mul_assoc x y, hc.eq, Matrix.mul_assoc y x]

theorem pt_eps (w : Fin n → ℤ) (a : Bˣ) (e : B →ₐ[k] k) (he : e a = 1) :
    (ptB w a).map e = 1 := by
  let r := Units.map e.toMonoidHom
  have hr : r a = 1 := Units.ext he
  have hd : (fun i => e ((a^w i : Bˣ) : B)) = (fun _ : Fin n => (1 : k)) := by
    funext i
    change ((r (a^w i) : kˣ) : k) = 1
    rw [map_zpow, hr, one_zpow, Units.val_one]
  rw [ptB, Matrix.diagonal_map (map_zero _), hd]
  exact Matrix.diagonal_one

def move (g : M k n) (x : M B n) : M B n :=
  g.map (algebraMap k B) * x * g⁻¹.map (algebraMap k B)

theorem move_one {g : M k n} (hg : IsUnit g.det) {x : M B n}
    (e : B →ₐ[k] k) (he : x.map e = 1) : (move g x).map e = 1 := by
  rw [move, Matrix.map_mul, Matrix.map_mul, map_base, map_base, he, Matrix.mul_one]
  exact Matrix.mul_nonsing_inv _ hg

theorem move_commute {g y : M k n} (hg : IsUnit g.det) (hy : WY.diag y)
    (w : Fin n → ℤ) (a : Bˣ) :
    Commute (move g (ptB w a)) ((ad g y).map (algebraMap k B)) := by
  rw [move, ad, Matrix.map_mul, Matrix.map_mul]
  apply commute_conj
  · rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hg]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  · rw [ptB, diag_eq hy, Matrix.diagonal_map (map_zero _)]
    exact commute_diagonal _ _

theorem jet_co [Infinite k] (h : GroupData G) {g x : M k n} (hg : g ∈ G) (hx : WY.diag x)
    (hy : WY.diag (ad g x)) (hr : Cartan (ad g x) G)
    {d : M k n} (hd : T G d) {w : Fin n → ℤ} (hw : co G w)
    (a : (Jet k (m+1))ˣ) (he : eps k m.succ_pos a = 1) :
    Commute (move g (ptB w a)) (d.map (algebraMap k (Jet k (m+1)))) := by
  have hz : point G (move g (ptB w a)) :=
    point_right h (h.group _ hg).2.1 (point_left h hg (co_point hw a))
  have hc := move_commute (h.det hg) hx w a
  rw [diag_eq hy] at hc hr
  have he' := move_one (h.det hg) _ (pt_eps w a _ he)
  have hd' := hd.1
  rw [diag_eq hd.2] at hd' ⊢
  exact commute_jet h hr hd' hz he' hc

theorem commute_co [Infinite k] (h : GroupData G) {g x : M k n} (hg : g ∈ G)
    (hx : WY.diag x) (hy : WY.diag (ad g x)) (hr : Cartan (ad g x) G)
    {d : M k n} (hd : T G d) {w : Fin n → ℤ} (hw : co G w) (c : kˣ) :
    Commute (ad g (pt w c)) d := by
  change ad g (pt w c) * d = d * ad g (pt w c)
  ext i j
  let f : P k n := conj g (MvPolynomial.bind₁ (WG.right d) (MvPolynomial.X (i,j)) -
    MvPolynomial.bind₁ (WG.left d) (MvPolynomial.X (i,j)))
  have hf (C : Type) [CommRing C] [Algebra k C] (u : M C n) :
      ev u f = (move g u * d.map (algebraMap k C)) i j -
        (d.map (algebraMap k C) * move g u) i j := by
    unfold f
    rw [conj, right_eval, left_eval, map_sub, right_eval, left_eval,
      move, ← Matrix.mul_assoc (g.map (algebraMap k C)) u]
    simp only [ev, MvPolynomial.aeval_X, coords]
  apply sub_eq_zero.mp
  change (move g (pt w c) * d.map (algebraMap k k)) i j -
    (d.map (algebraMap k k) * move g (pt w c)) i j = 0
  rw [← hf]
  apply co_zero
  intro m a ha
  rw [hf, (jet_co h hg hx hy hr hd hw a ha).eq, sub_self]

end WC
end

noncomputable section
namespace WC
open WY WG MvPolynomial
variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} {G : Set (M k n)}
variable {U V : Submodule k (M k n)} {δ : P k n}
variable {B : Type} [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B]
variable {F : Frame U} (R : Frame V) {g : M B n} {a : Fin F.d → B}

theorem sample_matrix (D : Regular G U V δ) (c : Chart G F δ g a) :
    (R.assemble (MvPolynomial.X (R:=k))).map (sample F R g a) =
      ad g (F.assemble a) := by
  ext i j
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply nil_of_points k
  intro e
  rw [map_sub, sub_eq_zero]
  have hme : ((R.assemble (MvPolynomial.X (R:=k))).map (sample F R g a)).map e =
      (ad g (F.assemble a)).map e := by
    obtain ⟨hg,ht,_⟩ := c.specialize D e
    rw [R.assemble_map, R.assemble_map, R.assemble_base, ad_map c.unit]
    have he : (fun i => e (sample F R g a (X i))) =
        R.read (ad (g.map e) ((F.assemble a).map e)) := by
      funext i
      rw [sample_map R c e, R.project_base]
    rw [he, R.make_read (ad (g.map e) ((F.assemble a).map e)) (D.stable _ hg _ (D.le ht))]
  exact congrArg (fun z => z i j) hme

theorem Chart.diagonal (D : Regular G U V δ) (c : Chart G F δ g a)
    {i j : Fin n} (h : i ≠ j) : F.assemble a i j = 0 := by
  apply IsNilpotent.eq_zero
  apply nil_of_points k
  intro e
  exact D.diag _ (c.specialize D e).2.1 _ _ h

theorem diag_integral (D : Regular G U V δ) (c : Chart G F δ g a) (i : Fin n) :
    let := (sample F R g a).toAlgebra
    IsIntegral (MvPolynomial (Fin R.d) k) (F.assemble a i i) := by
  let t := sample F R g a
  let : Algebra (MvPolynomial (Fin R.d) k) B := t.toAlgebra
  let Q := R.assemble (MvPolynomial.X (R:=k))
  have hm : Q.map (algebraMap (MvPolynomial (Fin R.d) k) B) = ad g (F.assemble a) :=
    sample_matrix R D c
  let b := fun j => F.assemble a j j
  have hd : F.assemble a = Matrix.diagonal b := by
    ext l m
    by_cases h : l = m
    · subst m
      exact (Matrix.diagonal_apply_eq _ _).symm
    · rw [c.diagonal D h, Matrix.diagonal_apply_ne _ h]
  refine ⟨Q.charpoly, Q.charpoly_monic, ?_⟩
  change Polynomial.aeval (b i) Q.charpoly = 0
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, hm,
    ad, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ c.unit,
    Matrix.one_mul, hd, Matrix.charpoly_diagonal, Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

theorem sample_integral (D : Regular G U V δ) (c : Chart G F δ g a) (f : P k n) :
    let := (sample F R g a).toAlgebra
    IsIntegral (MvPolynomial (Fin R.d) k) (ev (F.assemble a) f) := by
  let t := sample F R g a
  let : Algebra (MvPolynomial (Fin R.d) k) B := t.toAlgebra
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [ev, aeval_C, ← t.commutes]
    exact isIntegral_algebraMap
  | add f z hf hz =>
    rw [map_add]
    exact hf.add hz
  | mul_X f j hf =>
    rw [map_mul]
    apply hf.mul
    rw [ev, aeval_X, coords]
    by_cases h : j.1 = j.2
    · rw [h]
      exact diag_integral R D c _
    rw [c.diagonal D h]
    exact isIntegral_zero

end WC
end

noncomputable section
namespace WC
open WY WG MvPolynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
variable {U V : Submodule k (M k n)} {δ f : P k n}
variable {B : Type} [CommRing B] [Algebra k B]
variable {F : Frame U} (R : Frame V) {g : M B n} {a : Fin F.d → B}

def Compatible (G : Set (M k n)) (U : Submodule k (M k n)) (δ f : P k n) : Prop :=
  ∀ g ∈ G, ∀ t ∈ U, ev t δ ≠ 0 → ad g t ∈ U →
    ev (ad g t) δ ≠ 0 → ev (ad g t) f = ev t f

theorem fiber (D : Regular G U V δ) (c : Chart G F δ g a) (hf : Compatible G U δ f)
    (e q : B →ₐ[k] k)
    (h : ∀ i, e (sample F R g a (X i)) = q (sample F R g a (X i))) :
    e (ev (F.assemble a) f) = q (ev (F.assemble a) f) := by
  obtain ⟨he,ht,hδ⟩ := c.specialize D e
  obtain ⟨hq,hu,hδ'⟩ := c.specialize D q
  let t := (F.assemble a).map e
  let u := (F.assemble a).map q
  have h1 : R.read (ad (g.map e) t) = R.read (ad (g.map q) u) := by
    funext i
    simpa only [sample_map R c, R.project_base] using h i
  have h2 : ad (g.map e) t = ad (g.map q) u := by
    have h2 := congrArg R.make h1
    rw [R.make_read _ (show ad (g.map e) t ∈ V from D.stable _ he _ (D.le ht)),
      R.make_read _ (show ad (g.map q) u ∈ V from D.stable _ hq _ (D.le hu))] at h2
    exact h2
  let b := (g.map q)⁻¹ * g.map e
  have hb : b ∈ G := (D.group.group _ (D.group.group _ hq).2.1).2.2 _ he
  have ht' : ad b t = u := by
    rw [show b = (g.map q)⁻¹ * g.map e from rfl,ad_mul,h2,ad_left (D.group.det hq)]
  rw [ev_map,ev_map]
  have h3 := hf b hb t ht hδ
  rw [ht'] at h3
  exact (h3 hu hδ').symm

theorem extend [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (D : Regular G U V δ) (hf : Compatible G U δ f) :
    ∃ h : P k n, (∀ g ∈ G, ∀ x ∈ V, ev (ad g x) h = ev x h) ∧
    ∀ x ∈ U, ev x h = ev x f := by
  let R := frame V
  let F := frame U
  apply Chart.use G F δ
  intro B _ _ _ _ g a c
  have : Nontrivial B := c.nontrivial D
  obtain ⟨z,hz⟩ := descent p (sample F R g a) (full_diff p _ (jet_sample R D c))
    (ev (F.assemble a) f) (sample_integral R D c f) (fiber R D c hf)
  refine ⟨R.lift z, dense_invariant p D f _ ?_⟩
  intro b hb t ht hδ
  obtain ⟨e,he,ht'⟩ := c.realize D hb ht hδ
  have eq := congrArg e hz
  rw [sample_value R c e, ev_map, he, ht'] at eq
  rw [R.lift_eval]
  exact eq

end WC
end

noncomputable section
namespace WC
open WY WG
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}

theorem normal_one [Infinite k] (h : GroupData G) (ht : torusParam G) (hm : maxT G)
    {g x : M k n} (hg : g ∈ G) (hx : WY.diag x) (hr : Cartan x G)
    (hy : WY.diag (ad g x)) {t : M k n} (hd : T G t) : T G (ad g t) := by
  have hg' := (h.group _ hg).2.1
  have ht' : ad g t ∈ G := (h.group _ ((h.group _ hg).2.2 _ hd.1)).2.2 _ hg'
  refine ⟨ht',(fixed_co_iff_diag ht hm ht').mp ?_⟩
  intro w hw i j he
  by_contra hne
  apply he
  apply zpow_eq_ext (k := k)
  intro c
  have h1 := commute_co h hg' hy (by rw [ad_left (h.det hg)]; exact hx)
    (by rw [ad_left (h.det hg)]; exact hr) hd hw c
  have h2 := commute_conj (Matrix.nonsing_inv_mul _ (h.det hg)) h1
  change Commute (ad g (ad g⁻¹ (pt w c))) (ad g t) at h2
  rw [ad_right (h.det hg)] at h2
  simpa only [pt, Matrix.diagonal_apply_eq] using
    (diag_comm (pt_diag w c)).mp h2.symm i j hne

theorem regular_normal [Infinite k] (h : GroupData G) (ht : torusParam G) (hm : maxT G)
    {g x : M k n} (hg : g ∈ G) (hx : WY.diag x) (hr : Cartan x G)
    (hy : WY.diag (ad g x)) (hr' : Cartan (ad g x) G) : normal G g := by
  refine ⟨hg,fun _ hd => normal_one h ht hm hg hx hr hy hd,?_⟩
  intro t hd
  have he := normal_one h ht hm (h.group _ hg).2.1 hy hr'
    (by rw [ad_left (h.det hg)]; exact hx) hd
  rwa [ad,Matrix.nonsing_inv_nonsing_inv _ (h.det hg)] at he

theorem chevalley [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : GroupData G) (hc : closed G) (ht : torusParam G) (hm : maxT G)
    (hd : RootNonzero G) :
    (∀ f, InvPoly (· ∈ G) (lie G) f → (∀ x, torLie G x → MvPolynomial.eval (coords x) f = 0) →
      ∀ x, lie G x → MvPolynomial.eval (coords x) f = 0) ∧
    ∀ f, InvPoly (normal G) (torLie G) f → ∃ a, InvPoly (· ∈ G) (lie G) a ∧
      ∀ x, torLie G x → MvPolynomial.eval (coords x) a = MvPolynomial.eval (coords x) f := by
  constructor
  · intro f hf hz x hx
    rw [← ev_self]
    apply dense_lie p h hc hd _ x hx
    intro g hg y hy hdiag
    rw [ev_self, hf g y hg hy, hz y ⟨hy,hdiag⟩]
  · intro f hf
    have hcompat : Compatible G (torSpace h) (discr G) f := by
      intro g hg x hx hδ hy hδ'
      rw [ev_self, ev_self]
      exact hf g x (regular_normal h ht hm hg hx.2 (discr_Cartan hδ)
        hy.2 (discr_Cartan hδ')) hx
    obtain ⟨a,ha,he⟩ := extend p (regular h hc hd) hcompat
    refine ⟨a,?_,?_⟩
    · intro g x hg hx
      rw [← ev_self, ← ev_self]
      exact ha g hg x hx
    · intro x hx
      rw [← ev_self, ← ev_self]
      exact he x hx

end WC
end

noncomputable section
namespace WC
open WY WG
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ}

def levi (G : Set (M k n)) (w : Fin n → ℤ) := {x | x ∈ G ∧ block w x}

theorem block_diag {x : M k n} (hx : WY.diag x) (w : Fin n → ℤ) : block w x :=
  fun i j h => hx i j (fun e => h (congrArg w e))

theorem block_commute [Infinite k] {x : M k n} :
    block w x ↔ ∀ c : kˣ, Commute x (pt w c) := by
  constructor
  · intro h c
    apply (diag_comm (pt_diag w c)).mpr
    intro i j hne
    have e : w i = w j := Classical.byContradiction (fun h' => hne (h i j h'))
    simp only [pt, Matrix.diagonal_apply_eq,e]
  · intro h i j hne
    by_contra hij
    apply hne
    apply zpow_eq_ext (k := k)
    intro c
    simpa only [pt, Matrix.diagonal_apply_eq] using (diag_comm (pt_diag w c)).mp (h c) i j hij

theorem levi_group [Infinite k] (h : GroupData G) (w : Fin n → ℤ) :
    GroupData (levi G w) := by
  refine ⟨⟨h.one,block_commute.mpr (fun _ => Commute.one_left _)⟩,?_⟩
  intro x hx
  obtain ⟨hu,hi,hm⟩ := h.group x hx.1
  refine ⟨hu,⟨hi,block_commute.mpr ?_⟩,?_⟩
  · intro c
    simpa only [Matrix.one_mul] using
      commute_mul_inv (Commute.one_left (pt w c)) (block_commute.mp hx.2 c) hu
  · intro y hy
    exact ⟨hm _ hy.1, block_commute.mpr fun c =>
      (block_commute.mp hx.2 c).mul_left (block_commute.mp hy.2 c)⟩

theorem levi_closed (hc : closed G) (w : Fin n → ℤ) : closed (levi G w) := by
  intro x hu hx
  refine ⟨hc x hu (fun f hf => hx f (fun y hy => hf y hy.1)),?_⟩
  intro i j hne
  have hh : zero (levi G w) (MvPolynomial.X (i,j)) := by
    intro g hg
    rw [MvPolynomial.eval_X]
    exact hg.2 i j hne
  exact (MvPolynomial.aeval_X (coords x) (i,j)).symm.trans (hx _ hh)

theorem levi_co {u : Fin n → ℤ} (hu : co G u) (w : Fin n → ℤ) : co (levi G w) u :=
  fun c => ⟨hu c,block_diag (pt_diag _ _) w⟩

theorem levi_T {x : M k n} (hx : T G x) (w : Fin n → ℤ) : T (levi G w) x :=
  ⟨⟨hx.1,block_diag hx.2 w⟩,hx.2⟩

theorem levi_param (ht : torusParam G) (w : Fin n → ℤ) : torusParam (levi G w) := by
  intro t h
  obtain ⟨r,a,u,hu,he⟩ := ht t ⟨h.1.1,h.2⟩
  exact ⟨r,a,u,fun i => levi_co (hu i) w,he⟩

theorem levi_max (hm : maxT G) (w : Fin n → ℤ) : maxT (levi G w) :=
  fun g hg he => levi_T (hm g hg.1 fun t ht => he t (levi_T ht w)) w

theorem levi_hd (hd : RootNonzero G) (w : Fin n → ℤ) : RootNonzero (levi G w) := by
  intro x hx i j hij hne
  obtain ⟨u,hu,hv⟩ := hd x (lie_mono (H := levi G w) (fun _ hy => hy.1) hx) i j hij hne
  exact ⟨u,levi_co hu w,hv⟩

theorem levi_normal {g : M k n} (hg : normal (levi G w) g) : normal G g := by
  refine ⟨hg.1.1,?_,?_⟩
  · intro t ht
    obtain ⟨h,h'⟩ := hg.2.1 _ (levi_T ht w)
    exact ⟨h.1,h'⟩
  · intro t ht
    obtain ⟨h,h'⟩ := hg.2.2 _ (levi_T ht w)
    exact ⟨h.1,h'⟩

theorem levi_lie [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (hw : co G w) {x : M k n} : lie (levi G w) x ↔ leviLie G w x := by
  constructor
  · intro hx
    exact ⟨lie_mono (H := levi G w) (fun _ hy => hy.1) hx,
      fun i j hij => lie_zero_coord hx (fun _ hy => hy.2 i j hij)⟩
  · exact fun hx => lie_levi h hi hc hw hx.1 hx.2

theorem rest [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : GroupData G) (hi : irred G) (hc : closed G) (ht : torusParam G) (hm : maxT G)
    (hd : RootNonzero G) : Restrict G := by
  intro w hw
  obtain ⟨inj,surj⟩ := chevalley p (levi_group h w) (levi_closed hc w)
    (levi_param ht w) (levi_max hm w) (levi_hd hd w)
  have ht' (x : M k n) : torLie (levi G w) x ↔ torLie G x :=
    ⟨fun hx => ⟨((levi_lie h hi hc hw).mp hx.1).1,hx.2⟩,
      fun hx => ⟨(levi_lie h hi hc hw).mpr ⟨hx.1,block_diag hx.2 w⟩,hx.2⟩⟩
  constructor
  · intro f hf hz x hx
    exact inj f (fun g y hg hy => hf g y hg ((levi_lie h hi hc hw).mp hy))
      (fun y hy => hz y ((ht' y).mp hy)) x ((levi_lie h hi hc hw).mpr hx)
  · intro f hf
    obtain ⟨a,ha,he⟩ := surj f (fun g x hg hx =>
      hf g x ⟨hg.1,levi_normal hg⟩ ((ht' x).mp hx))
    exact ⟨a,fun g y hg hy => ha g y hg ((levi_lie h hi hc hw).mpr hy),
      fun y hy => he y ((ht' y).mpr hy)⟩

end WC
end

end LiuWeyl
