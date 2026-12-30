import Conjectures.Bsd.PortErStripZeroFree.L103
import Conjectures.Bsd.PortErStripZeroFree.L105
import Conjectures.Bsd.PortErStripZeroFree.L106
import Conjectures.Bsd.PortErStripZeroFree.L107

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- SlidingFunctions/SatoTate/Kernel.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Filter Topology NumberField ComplexConjugate
open Matrix hiding zpow_mul
open Systems hiding kernel classes

theorem polynomials.exists_eval {n f} (m : f ∈ polynomials (Mat n)) : ∃ p : MvPolynomial (Fin n × Fin n) ℂ, ∀ x, p.eval (fun i => x i.1 i.2) = f x :=
  polynomials.monomials (P := fun g => ∃ p : MvPolynomial (Fin n × Fin n) ℂ, ∀ x, p.eval (fun i => x i.1 i.2) = g x) m (fun _ a b => ⟨∏ i, .X (a i, b i), by simp [tensor_apply]⟩) (fun _ _ ⟨p, e⟩ ⟨q, f⟩ => ⟨p + q, by simp [e, f]⟩)
    fun c _ ⟨p, e⟩ => ⟨c • p, by simp [e]⟩

theorem exists_form {Γ : Type} [Group Γ] {n} {ρ : Γ →* Mat n} (s : IsSemisimple ρ) (a : Algebraic (envelope (MonoidHom.mrange ρ))) :
    ∃ H, IsForm (envelope (MonoidHom.mrange ρ)) (mats H) := by
  obtain ⟨x, h⟩ := Chevalley.mostow ρ s
  simp only [← inner_apply] at h
  let G := (envelope (MonoidHom.mrange ρ)).comap (inner x).symm
  have p : IsPoly (inner x).symm := .linear (inner x).symm.toLinearMap
  have b : Algebraic G := ⟨fun g m => zariski.map m _ (fun _ => id) p, fun {g} m => by
    rw [← a.det m, ← det_units_conj x ((inner x).symm g), ← inner_apply, AlgEquiv.apply_symm_apply]⟩
  refine (Submonoid.map_comap_eq_of_surjective (inner x).symm.surjective (envelope (MonoidHom.mrange ρ)) ▸ (b.isForm fun g m f q z => ?_).map (inner x).symm).exists_mats
  obtain ⟨P, e⟩ := polynomials.exists_eval (p.pull q)
  specialize h P
  simp only [e, AlgEquiv.symm_apply_apply] at h
  suffices (fun y => conj (f ((inner x).symm (star (inner x y))))) ∈ polynomials _ by
    simpa using m _ this (forall_mem_range.2 fun γ => (map_eq_zero _).2 (h (fun γ => z _ ⟨γ, rfl⟩) γ))
  exact polynomials.induction (motive := fun f _ => (fun y => conj (f ((inner x).symm (star (inner x y))))) ∈ polynomials _)
    (fun L => dual_mem ⟨⟨fun y => conj (L ((inner x).symm (star (inner x y)))), by simp⟩, by simp⟩) (fun c => Subalgebra.algebraMap_mem _ (conj c))
    (fun _ _ _ _ a b => by simp only [Pi.add_apply, map_add]; exact add_mem a b) (fun _ _ _ _ a b => by simp only [Pi.mul_apply, map_mul]; exact mul_mem a b) q

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (S : GaloisData k ℓ) (ι : ℚ_[ℓ] →+* ℂ) (w : ℤ) {𝔭 : PrimeIndex k}
  {σ : k.fixingSubgroup} {t : ℂ}

def chi : k.fixingSubgroup →* ℂ where
  toFun σ := cyclo ι σ
  map_one' := (zpow_one _).symm.trans (cycloPow ι 1).map_one
  map_mul' σ τ := by simpa only [cycloPow_apply, zpow_one, Subgroup.coe_mul] using (cycloPow ι 1).map_mul σ τ

def cover : Subgroup (k.fixingSubgroup × ℂˣ) := ((chi ι).coprod (Units.coeHom ℂ ^ 2)).ker

def normal : cover (k := k) ι →* Mat S.r where
  toFun x := x.1.2.1 ^ w • S.hom ι x.1.1
  map_one' := by simp
  map_mul' x y := by simp [mul_zpow, smul_smul, mul_comm]

def core : Submonoid (Mat S.r) := envelope (MonoidHom.mrange (normal S ι w))

variable {S ι w}

theorem point_mul (σ τ) : point S ι (σ * τ) = point S ι σ * point S ι τ := ((S.hom ι).prod (chi ι)).map_mul σ τ

theorem group_eq : group S ι = Units.val '' ((envelope (MonoidHom.mrange ((S.hom ι).prod (chi ι)))).units : Set (Mat S.r × ℂ)ˣ) := by
  ext x; constructor
  · rintro ⟨m, x, rfl⟩; exact ⟨x, ⟨m, envelope.inv_mem m⟩, rfl⟩
  · rintro ⟨x, m, rfl⟩; exact ⟨m.1, x.isUnit⟩

theorem group_mul {x y} (a : x ∈ group S ι) (b : y ∈ group S ι) : x * y ∈ group S ι :=
  ⟨(envelope (MonoidHom.mrange ((S.hom ι).prod (chi ι)))).mul_mem a.1 b.1, a.2.mul b.2⟩

theorem point_mem (σ) : point S ι σ ∈ group S ι := ⟨subset_zariski ⟨σ, rfl⟩, (Group.isUnit σ).map ((S.hom ι).prod (chi ι))⟩

theorem normal_mem (e : cyclo ι σ * t ^ 2 = 1) : t ^ w • S.hom ι σ ∈ MonoidHom.mrange (normal S ι w) :=
  ⟨⟨(σ, .mk0 t (by rintro rfl; simp at e)), e⟩, rfl⟩

theorem forall_normal {P : Mat S.r → Prop} (h : ∀ (σ : k.fixingSubgroup) (t : ℂ), t ≠ 0 → cyclo ι σ * t ^ 2 = 1 → P (t ^ w • S.hom ι σ)) :
    ∀ x ∈ MonoidHom.mrange (normal S ι w), P x := forall_mem_range.2 fun x => h _ _ x.1.2.ne_zero x.2

theorem exists_root {c : ℂ} (n : c ≠ 0) : ∃ t ≠ 0, c * t ^ 2 = 1 :=
  (IsAlgClosed.exists_pow_nat_eq c⁻¹ two_pos).imp fun t e => ⟨by rintro rfl; simp [n.symm] at e, by simp [e, n]⟩

theorem semisimple_normal [Calculus] : IsSemisimple (normal S ι w) := fun V s => ((Calculus.links S).semisimple_map ι V fun σ x m => by
  obtain ⟨t, n, e⟩ := exists_root (cyclo_ne_zero (ι := ι) (σ := σ))
  obtain ⟨γ, e⟩ := normal_mem (S := S) (w := w) e
  exact (V.smul_mem_iff (zpow_ne_zero w n)).1 (smul_mulVec (t ^ w) (S.hom ι σ) x ▸ e ▸ s γ x m)).imp fun W h =>
    ⟨fun γ x m => (smul_mulVec (γ.1.2.1 ^ w) (S.hom ι γ.1.1) x).symm.subst (motive := (· ∈ W)) (W.smul_mem _ (h.1 _ x m)), h.2⟩

theorem isClosed_point [Calculus] {f g : Mat S.r × ℂ → ℂ} (a : IsPoly f) (b : IsPoly g) : IsClosed {σ | f (point S ι σ) = g (point S ι σ)} := by
  let A : Subalgebra ℂ (Mat S.r × ℂ → ℂ) := ((adic ι).map (AlgHom.pi fun σ : k.fixingSubgroup => Pi.evalAlgHom ℂ _ σ.1)).comap
    (AlgHom.pi fun σ => Pi.evalAlgHom ℂ _ (point S ι σ))
  suffices polynomials _ ≤ A by
    obtain ⟨⟨u, a, e⟩, v, b, f⟩ := And.intro (this a.mem) (this b.mem)
    convert (isClosed_eq_of_adic a b).preimage (continuous_subtype_val (p := (· ∈ k.fixingSubgroup))) using 1
    ext σ; exact congr($e σ = $f σ).to_iff.symm
  refine Algebra.adjoin_le (range_subset_iff.2 fun L => ?_)
  rw [show ⇑L = (fun x => L (x.1, 0)) + L (0, 1) • Prod.snd by ext x; dsimp; rw [mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]; simp]
  refine add_mem (polynomials.monomials (P := fun f => (fun x : Mat S.r × ℂ => f x.1) ∈ A) (dual_mem (L ∘ₗ .inl ..)) (fun d a b => ?_) (fun _ _ => add_mem)
    fun c _ m => A.smul_mem m c) (A.smul_mem ⟨_, (Calculus.operations ι).cyclo.mem_adic, rfl⟩ _)
  exact ⟨_, mem_adic (continuous_char (ρ := fun σ => .of fun _ _ : Unit => ∏ i, S.ρ σ (a i) (b i)) k.fixingSubgroup_isOpen
    (continuous_matrix fun _ _ => continuous_finsetProd _ fun _ _ => (map_continuous S.ρ).matrix_elem ..)), by ext; simp [trace, point, tensor_apply]⟩

theorem exists_goodAt [Calculus] (S : GaloisData k ℓ) : ∃ 𝔭, S.GoodAt 𝔭 :=
  have ⟨σ, ⟨_, _, g, f⟩, m⟩ := (Calculus.densities.chebotarev (usual_of_eventually (Calculus.links S).eventually_good)).exists_mem_open
    k.fixingSubgroup_isOpen ⟨1, one_mem _⟩
  (exists_frobAt (σ := ⟨σ, m⟩) g f).imp fun _ h => h.2.1

namespace OneWeight
variable [Calculus] (W : OneWeight S ι w)
include W

theorem norm_eq (g : S.GoodAt 𝔭) (f : IsFrobAt 𝔭 σ) {z} (m : z ∈ spectrum ℂ (S.hom ι σ)) : ‖z‖ = size w 𝔭 := by
  rw [mem_spectrum_iff_isRoot_charpoly, ← Polynomial.mem_roots (charpoly_monic _).ne_zero, ← eigen_char, S.char_hom, (S.isChar ι).eigen_eq_bind σ.2] at m
  obtain ⟨u, p, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨U, rfl⟩ := (Calculus.links S).mem_pieces.1 p
  exact congr_arg _ (W U 𝔭 σ g f z (eigen_char U.ρ σ ▸ m))

theorem scalars (n : t ≠ 0) : (t ^ w • 1, t ^ 2) ∈ group S ι := by
  obtain ⟨𝔭, g⟩ := exists_goodAt S
  have l := one_lt_sqrt 𝔭
  obtain ⟨z, e⟩ : ∃ z : ℂ, ∀ w, size w 𝔭 ^ z = t ^ w := ⟨t.log / (√(normOf 𝔭)).log, fun w => by
    rw [Complex.cpow_def_of_ne_zero size_ne_zero, size_eq, ← Complex.ofReal_zpow, ← Complex.ofReal_log (by positivity), Real.log_zpow, Complex.ofReal_mul,
      mul_assoc, mul_div_cancel₀ _ (mod_cast (Real.log_pos l).ne'), Complex.ofReal_intCast, Complex.exp_int_mul, Complex.exp_log n]⟩
  have : IsChevalleyReplica (fun a => (‖a‖ : ℂ) ^ z) (point S ι (frobAt 𝔭)) (t ^ w • 1, t ^ 2 • 1) :=
    .prod (.scalar fun a m => by rw [W.norm_eq g (frob 𝔭) m, e]) (.scalar fun a m => by
      obtain rfl : a = cyclo ι (frobAt 𝔭) := by simpa [spectrum.mem_iff, sub_eq_zero] using m
      rw [cyclo_eq g (frob 𝔭), ← zpow_natCast, ← size_eq, norm_size, e, zpow_natCast])
  rw [smul_eq_mul, mul_one] at this
  exact ⟨envelope.of_powers (M := MonoidHom.mrange ((S.hom ι).prod (chi ι))) (point_mem _).1
    (this.mem_zariski (by simp) (by simp [Complex.mul_cpow_ofReal_nonneg])), by simp [Prod.isUnit_iff, isUnit_iff_isUnit_det, n, zpow_ne_zero]⟩

theorem mem_core {x} : x ∈ core S ι w ↔ (x, 1) ∈ zariski (range (point S ι)) := by
  refine ⟨fun m => zariski.map m (·, (1 : ℂ)) (forall_normal fun σ t n e => ?_) (IsPoly.id.prodMk (.const 1)), fun m f p z => ?_⟩
  · simpa [point, e] using! (group_mul (point_mem σ) (W.scalars n)).1
  obtain ⟨N, a, b, p, q, e⟩ : ∃ (N : ℕ) (a b : Mat S.r × ℂ → ℂ), IsPoly a ∧ IsPoly b ∧
      ∀ x (c t : ℂ), c * t ^ 2 = 1 → a (x, c) + t * b (x, c) = c ^ N * f (t ^ w • x) := by
    refine polynomials.monomials (P := fun g => ∃ (N : ℕ) (a b : Mat S.r × ℂ → ℂ), IsPoly a ∧ IsPoly b ∧
      ∀ x (c t : ℂ), c * t ^ 2 = 1 → a (x, c) + t * b (x, c) = c ^ N * g (t ^ w • x)) p (fun d i j => ?_) (fun _ _ ⟨N, a, b, ha, hb, e⟩ ⟨M, a', b', ha', hb', f⟩ => ?_) fun s _ ⟨N, a, b, ha, hb, e⟩ => ?_
    · obtain ⟨N, M, r, l, e⟩ : ∃ N M r : ℕ, r < 2 ∧ w * d = (2 * N + r : ℕ) - (2 * M : ℕ) := ⟨(w * d / 2).toNat, (-(w * d / 2)).toNat, (w * d % 2).toNat, by omega⟩
      have p (s : ℂ) : IsPoly fun x : Mat S.r × ℂ => s * x.2 ^ M * tensor d x.1 i j := .mul ((IsPoly.const s).mul (IsPoly.id.snd.pow M)) ((isPoly_tensor.comp IsPoly.id.fst).entry i j)
      refine ⟨N, _, _, p (1 - r), p r, fun x c t h => ?_⟩
      have n : t ≠ 0 := by rintro rfl; simp at h
      simp only [tensor_smul, ← zpow_natCast (t ^ w), ← zpow_mul, e, zpow_sub₀ n, eq_inv_of_mul_eq_one_left h]
      simp only [zpow_natCast, pow_add, pow_mul]
      interval_cases r <;> simp <;> field_simp
    · exact ⟨N + M, fun x => x.2 ^ M * a x + x.2 ^ N * a' x, fun x => x.2 ^ M * b x + x.2 ^ N * b' x,
        ((IsPoly.id.snd.pow M).mul ha).add ((IsPoly.id.snd.pow N).mul ha'),
        ((IsPoly.id.snd.pow M).mul hb).add ((IsPoly.id.snd.pow N).mul hb'),
        fun x c t h => by dsimp; linear_combination c ^ M * e x c t h + c ^ N * f x c t h⟩
    · exact ⟨N, (s * a ·), (s * b ·), (IsPoly.const s).mul ha, (IsPoly.const s).mul hb, fun x c t h => by dsimp; linear_combination s * e x c t h⟩
  refine .trans (by simpa using (e x 1 1 (by simp)).symm) (m _ (p.add q).mem (forall_mem_range.2 fun σ => ?_))
  obtain ⟨t, n, h⟩ := exists_root (cyclo_ne_zero (ι := ι) (σ := σ))
  have k (t) (h : cyclo ι σ * t ^ 2 = 1) : a (point S ι σ) + t * b (point S ι σ) = 0 := (e _ _ t h).trans (mul_eq_zero_of_right _ (z _ (normal_mem h)))
  apply mul_left_cancel₀ n
  linear_combination (t + 1) / 2 * k t h + (t - 1) / 2 * k (-t) (by simpa)

theorem mem_kernel {g} : g ∈ kernel S ι ↔ g.1 ∈ core S ι w := by simp [kernel, group, Prod.isUnit_iff, W.mem_core]

theorem isGroup_iff {H} : IsGroup S ι H ↔ IsMaximal (core S ι w) H := by simp only [IsGroup, IsMaximal, subset_def, W.mem_kernel, SetLike.mem_coe]

theorem det_sq (I : IntegerTraces) (σ) : (S.hom ι σ).det ^ 2 = (cyclo ι σ ^ w) ^ S.r := by
  obtain ⟨a, b, e⟩ : ∃ a b : ℕ, w = a - b := ⟨w.toNat, (-w).toNat, by omega⟩
  have c : IsClosed {σ | (S.hom ι σ).det ^ 2 = (cyclo ι σ ^ w) ^ S.r} := by
    simp only [e, zpow_sub₀ cyclo_ne_zero, zpow_natCast, div_pow, eq_div_iff (pow_ne_zero _ (pow_ne_zero _ cyclo_ne_zero))]
    exact isClosed_point (S := S) (f := fun x => x.1.det ^ 2 * (x.2 ^ b) ^ S.r) (g := fun x => (x.2 ^ a) ^ S.r)
      ((IsPoly.id.fst.det.pow 2).mul ((IsPoly.id.snd.pow b).pow S.r)) ((IsPoly.id.snd.pow a).pow S.r)
  refine closure_minimal ?_ c ((Calculus.densities.chebotarev (usual_of_eventually (Calculus.links S).eventually_good)).preimage
    k.fixingSubgroup_isOpen.isOpenMap_subtype_val σ)
  rintro (σ : k.fixingSubgroup) ⟨p, -, g, f⟩
  obtain ⟨𝔭, -, g, f⟩ := exists_frobAt g f
  obtain ⟨Q, q, -⟩ := I k ℓ S 𝔭 g
  obtain ⟨d, i⟩ : ∃ d : ℤ, (S.hom ι σ).det = d := ⟨(-1) ^ S.r * Q.coeff 0, (ι.map_det _).symm.trans (by simp [det_eq_sign_charpoly_coeff, q σ f])⟩
  have : ‖(S.hom ι σ).det‖ = size w 𝔭 ^ S.r := by
    rw [det_eq_prod_roots_charpoly]
    refine (map_multiset_prod (Complex.ofRealHom.toMonoidHom.comp (normHom (α := ℂ)).toMonoidHom) _).trans ?_
    rw [Multiset.map_congr rfl (g := fun _ => size w 𝔭) fun z m => by
      exact W.norm_eq g f (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m))]
    simp [IsAlgClosed.card_roots_eq_natDegree]
  calc (S.hom ι σ).det ^ 2 = ‖(S.hom ι σ).det‖ ^ 2 := by rw [← Complex.ofReal_pow]; simp [i]
    _ = _ := by rw [this, cyclo_eq g f, size_eq]; simp only [← zpow_natCast, ← zpow_mul]; ring_nf

theorem algebraic (I : IntegerTraces) : Algebraic (core S ι w) where
  closed _ m := zariski.trans m subset_rfl
  det m := zariski.eq m (·.det ^ 2) (fun _ => 1) (a := IsPoly.id.det.pow 2) (b := .const 1) <| forall_normal fun σ t _ e => calc
    _ = ((cyclo ι σ * t ^ 2) ^ w) ^ S.r := by rw [det_smul, mul_pow, W.det_sq I]; simp only [sq, mul_zpow, Fintype.card_fin]; ring
    _ = 1 := by simp [e]

theorem isForm (I : IntegerTraces) {H} (h : IsGroup S ι H) : IsForm (core S ι w) (mats H) :=
  have ⟨_, f⟩ := exists_form semisimple_normal (W.algebraic I)
  f.of_maximal (W.algebraic I) (W.isGroup_iff.1 h)

end GaussianFoundations.SlidingFunctions.SatoTate.OneWeight
end
end

-- SlidingFunctions/SatoTate/IrreduciblesAndMotives.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module NumberField
open Matrix hiding zpow_mul zpow_mul'
open Systems hiding kernel classes
variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ d m : ℕ} [Fact ℓ.Prime] {S S' : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {w : ℤ} {𝔭 : PrimeIndex k}
  {σ : k.fixingSubgroup} {H : Subgroup (GL (Fin S.r) ℂ)} {ρ : k.fixingSubgroup →* Mat m} {R : Mat S.r → Mat m}

theorem mem_roots_iff {x : Mat m} {z} : z ∈ x.charpoly.roots ↔ z ∈ spectrum ℂ x := by
  rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.mem_roots (charpoly_monic _).ne_zero]

theorem IsChevalleyReplica.of_scalar {x : Mat m} {φ a} {b : ℂ} (r : IsChevalleyReplica φ x (b • 1)) (h : a ∈ spectrum ℂ x) : φ a = b := by
  by_contra n
  have : IsUnit (x - a • 1) := IsArtinianRing.isUnit_iff_isLeftRegular.2 <| isLeftRegular_of_non_zero_divisor _ fun y e =>
    by_contra fun z => n (smul_left_injective ℂ z (by simpa using (r (a := a) (x := y) ⟨1, by simpa⟩).symm))
  exact spectrum.mem_iff.1 h (by simpa [Algebra.algebraMap_eq_smul_one] using this.neg)

variable (S ι) in
structure Extends (d : ℕ) (ρ : k.fixingSubgroup →* Mat m) (R : Mat S.r → Mat m) : Prop where
  poly : IsPoly R
  smul (t : ℂ) (x) : R (t • x) = t ^ d • R x
  eq (σ : k.fixingSubgroup) : R (S.hom ι σ) = ρ σ

theorem Extends.one (e : Extends S ι d ρ R) : R 1 = 1 := by simpa using e.eq 1

theorem Extends.mul (e : Extends S ι d ρ R) {x y} (a : x ∈ core S ι w) (b : y ∈ core S ι w) : R (x * y) = R x * R y :=
  have := e.poly
  zariski.eq a (fun x => R (x * y)) (R · * R y) (a := e.poly.comp (IsPoly.id.mul (.const y))) (b := e.poly.mul (.const (R y))) <| forall_normal fun σ t _ _ =>
    zariski.eq b (fun y => R (t ^ w • S.hom ι σ * y)) (R (t ^ w • S.hom ι σ) * R ·)
      (a := e.poly.comp ((IsPoly.const _).mul IsPoly.id)) (b := (IsPoly.const _).mul e.poly) <| forall_normal fun _ _ _ _ => by simp [e.smul, ← map_mul, e.eq]

def Extends.rep (e : Extends S ι d ρ R) (f : IsForm (core S ι w) (mats H)) : H →ₜ* Mat m where
  toFun h := R h.1
  map_one' := e.one
  map_mul' a b := e.mul (f.mem a) (f.mem b)
  continuous_toFun := continuous_matrix fun i j => (polynomials.continuous (e.poly.entry i j).mem).comp (by fun_prop)

namespace IsTensorPower
variable (p : IsTensorPower S d S')
include p

theorem hom (ι : ℚ_[ℓ] →+* ℂ) : ∃ e : Fin S'.r ≃ _, ∀ σ, (S'.ρ σ).map ⇑ι = (tensor d (S.hom ι σ)).submatrix e e :=
  p.imp fun e h σ => by ext; simp [h, tensor_apply, GaloisData.hom]

theorem good (g : S.GoodAt 𝔭) : S'.GoodAt 𝔭 := g.imp fun _ => And.imp_left fun g => ⟨g.1, g.2, fun i => (g.3 i).imp fun _ h => by
  obtain ⟨e, p⟩ := p
  ext; rw [p, ← tensor_apply, h]; simp [Matrix.one_apply]⟩

theorem exists_extends (U : Motive S' ι) : ∃ R, Extends S ι d U.ρ R := by
  obtain ⟨A, n, a⟩ := U.piece
  obtain ⟨B, b⟩ := exists_left_inv U.irreducible n a
  obtain ⟨e, h⟩ := p.hom ι
  exact ⟨fun x => B * ((tensor d x).submatrix e e * A), .matMul (.const B) (.matMul (.of_entries fun i j => isPoly_tensor.entry (e i) (e j)) (.const A)),
    by simp [tensor_smul, submatrix_smul], fun σ => by rw [← h, a, ← Matrix.mul_assoc, b, one_mul]⟩

end IsTensorPower

variable [Calculus]

theorem exists_power (S : GaloisData k ℓ) : ∀ d, ∃ S', IsTensorPower S d S'
  | 0 =>
    have ⟨a, b, c⟩ := Calculus.of_finite (k := k) (ℓ := ℓ) (r := 1) 1 finite_range_const fun _ => ⟨1, by simp⟩
    ⟨⟨1, 1, a, b, 0, c⟩, Equiv.ofUnique (Fin 1) _, fun _ (a b : Fin 1) => by simp [Subsingleton.elim a b]⟩
  | d + 1 =>
    have ⟨S', e, h⟩ := exists_power S d
    have ⟨T, f, t⟩ := (Calculus.links S).exists_tensor S'
    ⟨T, f.symm.trans (((Equiv.refl _).prodCongr e).trans (Fin.consEquiv fun _ => _)), by simp [t, h, Fin.prod_univ_succ]⟩

theorem OneWeight.twist_iff (W : OneWeight S ι w) (f : IsForm (core S ι w) (mats H)) {V : Type} [AddCommGroup V] [Module ℂ V] {F G : Mat S.r → V}
    (p : IsPoly F) (q : IsPoly G) (d m : ℕ) (a : ∀ (t : ℂ) x, F (t • x) = t ^ d • F x) (b : ∀ (t : ℂ) x, G (t • x) = t ^ m • G x) :
    (∀ h : H, F h.1 = G h.1) ↔ ∃ j : ℤ, ∀ σ, F (S.hom ι σ) = cyclo ι σ ^ j • G (S.hom ι σ) := by
  refine ⟨fun h => ?_, fun ⟨j, e⟩ h => ?_⟩
  · have key (σ : k.fixingSubgroup) (t : ℂ) (n : t ≠ 0) (e : cyclo ι σ * t ^ 2 = 1) : F (S.hom ι σ) = t ^ (w * m - w * d) • G (S.hom ι σ) := by
      have := zariski.eq (f.mem_zariski (subset_zariski (normal_mem e))) F G (forall_mem_range.2 h) p q
      rw [zpow_sub₀ n, div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ (zpow_ne_zero _ n)]
      simpa [a, b, zpow_mul] using this
    obtain ⟨j, i | i⟩ := Int.even_or_odd' (w * m - w * d)
    all_goals
      refine ⟨-j, fun σ => ?_⟩
      obtain ⟨t, n, e⟩ := exists_root (cyclo_ne_zero (ι := ι) (σ := σ))
    · rw [key σ t n e, i, eq_inv_of_mul_eq_one_left e]; simp [zpow_mul]
    have := (key σ t n e).symm.trans (key σ (-t) (by simpa) (by simpa))
    rw [Odd.neg_zpow ⟨j, i⟩, ← sub_eq_zero, ← sub_smul] at this
    simp [key σ t n e, (smul_eq_zero.1 this).resolve_left (by simp [zpow_ne_zero _ n])]
  obtain ⟨u, v, rfl⟩ : ∃ u v : ℕ, j = u - v := ⟨j.toNat, (-j).toNat, by omega⟩
  simpa using zariski.eq (W.mem_core.1 (f.mem h)) (fun x => x.2 ^ v • F x.1) (fun x => x.2 ^ u • G x.1)
    (a := (IsPoly.id.snd.pow v).smul (p.comp IsPoly.id.fst))
    (b := (IsPoly.id.snd.pow u).smul (q.comp IsPoly.id.fst)) <| forall_mem_range.2 fun σ =>
    show cyclo ι σ ^ v • F (S.hom ι σ) = cyclo ι σ ^ u • G (S.hom ι σ) by simp [e, smul_smul, zpow_sub₀, cyclo_ne_zero, mul_div_cancel₀]

theorem hasWeight_of [Weights] (U : Motive S ι) (g : S.GoodAt 𝔭) (f : IsFrobAt 𝔭 σ) (h : ∀ z ∈ spectrum ℂ (U.ρ σ), ‖z‖ = size w 𝔭) : U.HasWeight w := by
  obtain ⟨v, e, -⟩ := Weights.purity k ℓ S ι U
  have := Fin.pos_iff_nonempty.1 U.irreducible.1
  obtain ⟨z, m⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ (U.ρ σ)
  rwa [(size_inj (w' := v)).1 ((h z m).symm.trans (congr_arg _ (e 𝔭 σ g f z (mem_roots_iff.2 m))))]

theorem OneWeight.of_prime [Weights] (g : S.GoodAt 𝔭) (f : IsFrobAt 𝔭 σ) (h : ∀ z ∈ ((S.ρ σ).charpoly.map ι).roots, ‖z‖ = size w 𝔭) :
    OneWeight S ι w := fun U => hasWeight_of U g f fun z i => h z <| by
  rw [← S.eigen_char, (S.isChar ι).eigen_eq_bind σ.2]
  exact Multiset.mem_bind.2 ⟨_, U.char_mem, eigen_char U.ρ σ ▸ mem_roots_iff.2 i⟩

theorem OneWeight.power [Weights] (W : OneWeight S ι w) (p : IsTensorPower S d S') : OneWeight S' ι (d * w) := fun U => by
  obtain ⟨R, e⟩ := p.exists_extends U
  obtain ⟨𝔭, g⟩ := exists_goodAt S
  have := (IsChevalleyReplica.scalar (φ := fun z => ‖z‖) fun _ => W.norm_eq g (frob 𝔭)).map (by simp) (by simp) e.poly (by simp [← map_pow, e.eq])
  rw [e.smul, e.one, e.eq] at this
  exact hasWeight_of U (p.good g) (frob 𝔭) fun z m => (this.of_scalar m).trans (by simp [size_eq, zpow_mul'])

namespace Extends
variable (e : Extends S ι d ρ R) (f : IsForm (core S ι w) (mats H))
include e

omit [Calculus] in
theorem irreducible_iff : IsIrreducible (e.rep f) ↔ IsIrreducible ρ := by
  refine and_congr_right' (forall_congr' fun V => imp_congr_left ?_)
  have p (v) : IsPoly fun x => R x *ᵥ v := (IsPoly.linear ((mulVecBilin ℂ ℂ).flip v)).comp e.poly
  refine ⟨fun s σ v m => ?_, fun s h v m => zariski.mem (f.mem h) _ (forall_normal fun σ t _ _ => ?_) (p v)⟩
  · obtain ⟨t, n, r⟩ := exists_root (cyclo_ne_zero (ι := ι) (σ := σ))
    simpa [e.smul, e.eq, smul_mulVec, V.smul_mem_iff (pow_ne_zero d (zpow_ne_zero w n))] using
      zariski.mem (f.mem_zariski (subset_zariski (normal_mem r))) _ (U := V) (forall_mem_range.2 fun h => by exact s h v m) (p v)
  · simpa only [e.smul, e.eq, smul_mulVec] using V.smul_mem _ (s σ v m)

variable (W : OneWeight S ι w)
include W

theorem eq_one_iff : (∀ h, e.rep f h = 1) ↔ ∃ j : ℤ, ∀ σ, ρ σ = cyclo ι σ ^ j • 1 :=
  (W.twist_iff f e.poly (.const 1) d 0 e.smul (by simp)).trans (by simp [e.eq])

theorem trace {h : H} (i : IsFrobAt 𝔭 σ) (c : IsClass S ι w 𝔭 h) : (e.rep f h).trace = (ρ σ).trace / size (d * w) 𝔭 := by
  obtain ⟨g, m, s⟩ := c σ i
  rw [W.mem_kernel] at m
  have := (s.replica.map rfl (fun _ _ => rfl) e.poly fun n => show R (S.hom ι σ ^ n) = R (S.hom ι σ) ^ n by simp [← map_pow, e.eq]).charpoly
  rw [eq_div_iff size_ne_zero, ← e.eq, trace_eq_neg_charpoly_nextCoeff (R _), show S.hom ι σ = (S.ρ σ).map ι from rfl, this,
    ← trace_eq_neg_charpoly_nextCoeff, e.smul, Units.val_mul, Units.val_mul, e.mul (mul_mem m (f.mem h)) (envelope.inv_mem m), e.mul m (f.mem h),
    trace_smul, trace_mul_cycle, ← e.mul (envelope.inv_mem m) m, g.inv_mul, e.one, one_mul, mul_comm, size_eq, size_eq, zpow_mul', zpow_natCast]
  rfl

end Extends

omit [Calculus] in
theorem exists_motive (f : IsForm (core S ι w) (mats H)) {π : H →ₜ* Mat m} (i : IsIrreducible π) : ∃ d ρ R, ∃ e : Extends S ι d ρ R, e.rep f = π ∧
    ∀ S', IsTensorPower S d S' → ∃ A : Matrix (Fin S'.r) (Fin m) ℂ, A ≠ 0 ∧ ∀ σ, (S'.ρ σ).map ι * A = A * ρ σ := by
  obtain ⟨d, A, a, n⟩ := f.exists_tensor π ⟨0, i.1⟩
  obtain ⟨B, b⟩ := exists_left_inv i n a
  let R (x : Mat S.r) := B * (tensor d x * A)
  have q : IsPoly fun x : Mat S.r => tensor d x * A := isPoly_tensor.matMul (.const A)
  have p : IsPoly R := .matMul (.const B) q
  have r (h : H) : R h.1 = π h := by simp only [R, a]; rw [← Matrix.mul_assoc, b, one_mul]
  have s (σ) : tensor d (S.hom ι σ) * A = A * R (S.hom ι σ) := by
    obtain ⟨t, n, e⟩ := exists_root (cyclo_ne_zero (ι := ι) (σ := σ))
    simpa [R, tensor_smul, zpow_ne_zero w n] using zariski.eq (f.mem_zariski (subset_zariski (normal_mem e))) (tensor d · * A) (A * R ·)
      (forall_mem_range.2 fun h => by rw [r, a]) q (.matMul (.const A) p)
  refine ⟨d, ⟨⟨fun σ => R (S.hom ι σ), by simp [R, b]⟩, fun σ τ => ?_⟩, R, ⟨p, by simp [R, tensor_smul], fun _ => rfl⟩, DFunLike.ext _ _ r, fun S' p => ?_⟩
  · change B * _ = B * _ * _
    rw [map_mul, map_mul, Matrix.mul_assoc, s τ]; simp only [Matrix.mul_assoc]
  obtain ⟨e, h⟩ := p.hom ι
  refine ⟨A.submatrix e id, fun z => n (by ext i j; simpa using congr($z (e.symm i) j)), fun σ => ?_⟩
  rw [h, submatrix_mul_equiv, s]; rfl

theorem OneWeight.dictionary (W : OneWeight S ι w) (f : IsForm (core S ι w) (mats H)) : AutomorphicFormDictionary S ι w H := by
  have iff {S' : GaloisData k ℓ} {U : Motive S' ι} {d R π} (e : Extends S ι d U.ρ R) : Restricts U π ↔ e.rep f = π := by
    have p (a b) : IsPoly fun x : Mat S.r × ℂ => R x.1 a b := (e.poly.comp IsPoly.id.fst).entry a b
    refine ⟨fun r => ?_, fun h a b => ⟨_, (p a b).mem, fun σ => (let hCongr1 := e.eq σ; congr(($hCongr1) a b)), fun x => congr($h x a b)⟩⟩
    ext h a b
    obtain ⟨g, m, u, v⟩ := r a b
    exact (zariski.eq (W.mem_core.1 (f.mem h)) _ g (forall_mem_range.2 fun σ => by rw [u, ← e.eq]; rfl) (p a b) (.of_mem m)).trans (v h)
  refine ⟨fun p U => ?_, fun π i => ?_, fun {d₁ d₂} _ _ p₁ p₂ U₁ U₂ π₁ π₂ r₁ r₂ => ?_⟩
  · obtain ⟨R, e⟩ := p.exists_extends U
    exact ⟨_, (iff e).2 rfl, (e.irreducible_iff f).2 U.irreducible, fun _ _ _ _ => e.trace f W⟩
  · obtain ⟨d, ρ, R, e, rfl, h⟩ := exists_motive f i
    obtain ⟨S', p⟩ := exists_power S d
    have := Fin.pos_iff_nonempty.1 i.1
    exact ⟨d, S', p, ⟨_, ρ, (e.irreducible_iff f).1 i, h S' p⟩, e.rep f, (iff (by exact e)).2 rfl, 1, one_ne_zero, by simp⟩
  obtain ⟨R₁, e₁⟩ := p₁.exists_extends U₁
  obtain ⟨R₂, e₂⟩ := p₂.exists_extends U₂
  rw [← (iff e₁).1 r₁, ← (iff e₂).1 r₂, Motive.IsTwist, exists_comm]
  refine exists_congr fun A => (and_congr_right' ?_).trans exists_and_left.symm
  exact (W.twist_iff f (e₂.poly.matMul (.const A)) (.matMul (.const A) e₁.poly) d₂ d₁ (by simp [e₂.smul]) (by simp [e₁.smul])).trans (by simp [e₁.eq, e₂.eq])

end GaussianFoundations.SlidingFunctions.SatoTate
end
end

-- SlidingFunctions/SatoTate/Equidistribution.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module NumberField Filter Topology MeasureTheory
open Matrix hiding inv_zpow mul_inv_rev
open Systems hiding kernel classes

namespace IsSemisimplePart
variable {n : ℕ} {s t g : Mat n} (h : IsSemisimplePart s g)
include h

theorem smul (c : ℂ) : IsSemisimplePart (c • s) (c • g) :=
  ⟨by simpa using End.IsSemisimple_smul c h.1, (h.2.1.smul_left c).smul_right c, smul_sub c g s ▸ h.2.2.smul c⟩

theorem map (e : Mat n ≃ₐ[ℂ] Mat n) : IsSemisimplePart (e s) (e g) :=
  ⟨End.isSemisimple_of_squarefree_aeval_eq_zero (by simpa using h.1.minpoly_squarefree) (minpoly.aeval ..), h.2.1.map e, map_sub e g s ▸ h.2.2.map e⟩

theorem unique (k : IsSemisimplePart t g) : s = t := by
  suffices ∀ x, s * x = t * x by simpa using this 1
  exact fun x => Eigen.induction g x (fun _ _ e => (h.replica e).trans (k.replica e).symm) fun _ _ a b => by simp only [mul_add, a, b]

end IsSemisimplePart

theorem continuous_esymm {n} : Continuous fun x : Mat n => x.charpoly.roots.esymm := continuous_pi fun j => by
  have card (x : Mat n) : x.charpoly.roots.card = n := by simp [IsAlgClosed.card_roots_eq_natDegree]
  obtain l | l := lt_or_ge n j
  · simp [Multiset.esymm, Multiset.powersetCard_eq_empty, card, l, continuous_const]
  have : Continuous fun x : Mat n => MvPolynomial.eval (fun i => x i.1 i.2) ((charpoly.univ ℂ (Fin n)).coeff (n - j)) :=
    (MvPolynomial.continuous_eval _).comp (continuous_pi fun _ => continuous_id.matrix_elem ..)
  refine (this.div_const ((-1) ^ j)).congr fun x => (div_eq_iff (by simp)).2 ((charpoly.univ_coeff_eval₂Hom _ (.id ℂ) _ _).trans ?_)
  change x.charpoly.coeff _ = _
  simp [Polynomial.coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits x.charpoly), Nat.sub_sub_self l, x.charpoly_monic.leadingCoeff, mul_comm]

variable [Calculus] {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {w : ℤ} {𝔭 : PrimeIndex k}
  {σ : k.fixingSubgroup} {H : Subgroup (GL (Fin S.r) ℂ)}

theorem IsClass.angles_eq {h} (c : IsClass S ι w 𝔭 h) (i : IsFrobAt 𝔭 σ) : angles S ι w 𝔭 σ = h.1.charpoly.roots := by
  obtain ⟨g, -, s⟩ := c σ i
  have (x : Mat S.r) : (size w 𝔭 • x).charpoly.comp (.C (size w 𝔭) * .X + .C 0) = .C (size w 𝔭 ^ S.r) * x.charpoly := Polynomial.funext fun z => by
    have := det_smul (scalar _ z - x) (size w 𝔭)
    rw [smul_sub] at this
    simpa [eval_charpoly, ← diagonal_smul, Pi.smul_def] using this
  replace := (let hCongr1 := this (g * h * g⁻¹).1; congr(($hCongr1).roots))
  rw [Polynomial.roots_comp_C_mul_X_add_C _ _ _ size_ne_zero.isUnit, Polynomial.roots_C_mul _ (pow_ne_zero _ size_ne_zero), ← s.replica.charpoly,
    Units.val_mul, charpoly_mul_comm] at this
  simpa [angles, div_eq_inv_mul] using this

namespace OneWeight
variable (W : OneWeight S ι w) (f : IsForm (core S ι w) (mats H))
include W f

theorem exists_class (I : IntegerTraces) (g : S.GoodAt 𝔭) : ∃ h : H, ∀ h' : H, IsClass S ι w 𝔭 h' ↔ IsConj h h' := by
  have a := W.algebraic I
  obtain ⟨s, e⟩ := exists_semisimplePart ((size w 𝔭)⁻¹ • S.hom ι (frobAt 𝔭))
  obtain ⟨c, h, m, rfl⟩ := f.exists_conj a (subset_zariski (by
    rw [size_eq, ← inv_zpow]; exact normal_mem (by rw [cyclo_eq g (frob 𝔭), ← mul_pow, mul_inv_cancel₀ (sqrt_ne_zero 𝔭), one_pow]))) e.replica fun z m => by
      have := W.norm_eq (z := size w 𝔭 * z) g (frob 𝔭) (by simpa [size_ne_zero] using (spectrum.smul_mem_smul_iff (r := .mk0 (size w 𝔭) size_ne_zero)).2 m)
      simpa [norm_size, size_ne_zero] using this
  replace e := e.smul (size w 𝔭)
  rw [smul_inv_smul₀ size_ne_zero] at e
  refine ⟨h, fun h' => ⟨fun k => ?_, fun k σ i => ?_⟩⟩
  · obtain ⟨c', m', e'⟩ := k _ (frob 𝔭)
    have := Units.ext (smul_right_injective _ size_ne_zero (e.unique e'))
    obtain ⟨_, ⟨u, m, rfl⟩, e⟩ := f.conjugate (mul_mem (a.inv_mem (W.mem_kernel.1 m')) m) (val_mem_mats.2 h.2) (val_mem_mats.2 h'.2)
      (by simp only [← Units.val_mul]; exact congr_arg _ (by simpa [mul_assoc] using congr(c'⁻¹ * $this * c)))
    exact ⟨toUnits ⟨u, m⟩, Subtype.ext (Units.ext e)⟩
  obtain ⟨u, rfl⟩ := isConj_iff.1 k.symm
  obtain ⟨γ, q⟩ := exists_conj_frob (ι := ι) g (frob 𝔭) i
  obtain ⟨t, -, r⟩ := exists_root (cyclo_ne_zero (ι := ι) (σ := γ))
  have n : _ ∈ core S ι w := subset_zariski (normal_mem r)
  obtain ⟨x, v⟩ := a.isUnit n
  refine ⟨x * c * u, W.mem_kernel.2 (mul_mem (mul_mem (v ▸ n) m) (f.mem u)), ?_⟩
  convert e.map (inner x) using 1
  · rw [map_smul]; simp only [inner_apply, mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, mul_assoc]
  · rw [inner_apply, Units.eq_mul_inv_iff_mul_eq, v, smul_mul_assoc, ← q, mul_smul_comm]; rfl

variable [Weights]

theorem mean [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] {h : PrimeIndex k → H}
    (c : ∀ᶠ 𝔭 in cofinite, IsClass S ι w 𝔭 (h 𝔭)) (φ : C(H, ℂ)) (i : ∀ g x, φ (g * x * g⁻¹) = φ x) : IdealMean (φ <| h ·) (∫ x, φ x ∂μ) := by
  have := f.compactSpace
  have := counts (k := k) ι
  have : TopologicalSpace.MetrizableSpace (Mat S.r) := inferInstanceAs (TopologicalSpace.MetrizableSpace (Fin S.r → Fin S.r → ℂ))
  have : TopologicalSpace.MetrizableSpace H :=
    (Continuous.isClosedEmbedding (f := fun h : H => h.1.1) (by fun_prop) (Units.val_injective.comp Subtype.val_injective)).metrizableSpace
  let V : Submodule ℂ C(H, ℂ) :=
    { carrier := {φ | IdealMean (φ <| h ·) (integralMap μ φ)}
      zero_mem' := by simpa using IdealMean.const (k := k) (0 : ℂ), add_mem' := fun a b => by rw [mem_ofPred_eq, map_add]; exact a.add b
      smul_mem' := fun c _ a => by rw [mem_ofPred_eq, map_smul]; exact a.map (.mul ℝ ℂ c) }
  rw [← integralMap_apply]
  refine class_mem (V := V) (isClosed_of_closure_subset fun φ m => IdealMean.close fun ε e => ?_) (fun n π φ i t => ?_) φ i
  · obtain ⟨ψ, m, a, b⟩ := ((mem_closure_iff_frequently.1 m).and_eventually
      ((((integralMap μ).continuous.tendsto φ).eventually (Metric.closedBall_mem_nhds _ e)).and (Metric.closedBall_mem_nhds _ e))).exists
    exact ⟨_, _, m, a, fun _ => (ContinuousMap.dist_apply_le_dist _).trans (dist_comm φ ψ ▸ b)⟩
  change IdealMean _ _
  simp only [integralMap_apply, t]
  by_cases one : ∀ g, π g = 1
  · simpa [one] using IdealMean.const (k := k) (n : ℂ)
  have : ∫ g, (π g).trace ∂μ = 0 := by
    have (j : Fin n) : Integrable (fun g => π g j j) μ := ((map_continuous π).matrix_elem j j).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine (integral_finsetSum _ fun j _ => this j).trans (Finset.sum_eq_zero fun j _ => ?_)
    simpa using integral_eq_zero (n := 1) μ π 1 (fun A e => by
      obtain k | k := i.2 (⨅ g, (π g).toLin'.eqLocus .id) fun g x m => by simp at m; simp [m g, m]
      · ext a b
        exact (let hCongr1 := (Submodule.eq_bot_iff _).1 k (A · b) (Submodule.mem_iInf _ |>.2 fun g => funext fun a => (let hCongr1 := (e g).trans A.mul_one; congr(($hCongr1) a b))); congr(($hCongr1) a))
      · exact (one fun g => ext_iff_mulVec.2 fun x => by simpa using (Submodule.mem_iInf _).1 (k.ge (Submodule.mem_top (x := x))) g).elim) j j 0 0
  obtain ⟨d, ρ, R, e, rfl, piece⟩ := exists_motive f i
  obtain ⟨S', p⟩ := exists_power S d
  exact this ▸ (mean_motive (W.power p ⟨_, ρ, (e.irreducible_iff f).1 i, piece S' p⟩) (mt (e.eq_one_iff f W).2 one)).congr
    (c.mono fun 𝔭 c => (e.trace f W (frob 𝔭) c).symm)

omit [Weights] in
theorem exists_classes (I : IntegerTraces) : ∃ h : PrimeIndex k → H, ∀ 𝔭, S.GoodAt 𝔭 → IsClass S ι w 𝔭 (h 𝔭) := by
  choose! h e using fun 𝔭 => W.exists_class (𝔭 := 𝔭) f I
  exact ⟨h, fun 𝔭 g => (e 𝔭 g _).2 (.refl _)⟩

theorem distribution (I : IntegerTraces) : Distribution S ι w H := by
  have := f.compactSpace
  have := counts (k := k) ι
  refine ⟨W.exists_class f I, fun i c => c.angles_eq i, fun μ _ _ h φ c k i =>
    (W.mean f μ c ⟨φ, k⟩ i).hasMean (.of_forall fun _ => ContinuousMap.norm_coe_le_norm ..), fun μ _ _ F φ i k => ?_⟩
  obtain ⟨h, c⟩ := W.exists_classes f I
  replace c := S.eventually_goodAt.mono c
  let ψ : C(H, ℂ) := ⟨fun x => φ x.1.1.charpoly.roots.esymm, k.comp (continuous_esymm.comp (by fun_prop))⟩
  have e : ∀ᶠ 𝔭 in cofinite, ψ (h 𝔭) = φ (angles S ι w 𝔭 (F 𝔭)).esymm := by filter_upwards [i, c] with 𝔭 i c; rw [c.angles_eq i]; rfl
  refine ((W.mean f μ c ψ fun g x => ?_).congr e).hasMean (e.mono fun _ e => e ▸ ψ.norm_coe_le_norm _)
  change φ (g.1.1 * x.1.1 * g.1⁻¹.1).charpoly.roots.esymm = _
  rw [charpoly_mul_comm, Units.inv_mul_cancel_left]; rfl

end GaussianFoundations.SlidingFunctions.SatoTate.OneWeight
end
end

-- SlidingFunctions/SatoTate/Connected.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module NumberField Filter Topology
open Matrix hiding zpow_mul zpow_mul'
open Systems hiding kernel classes

theorem finite_squares (E : Type) [Field E] [NumberField E] : {p : Nat.Primes | ∃ x : E, x ^ 2 = p}.Finite := by
  choose x e using fun p : {p : Nat.Primes | ∃ x : E, x ^ 2 = p} => p.2
  have σ : E →ₐ[ℚ] ℂ := IsAlgClosed.lift
  refine finite_coe_iff.1 (.of_injective (fun p (τ : E →ₐ[ℚ] ℂ) => τ (x p) = σ (x p)) fun p q h => ?_)
  have s (p) (τ : E →ₐ[ℚ] ℂ) : τ (x p) = σ (x p) ∨ τ (x p) = -σ (x p) := sq_eq_sq_iff_eq_or_eq_neg.1 (by simp [← map_pow, e])
  have (τ : E →ₐ[ℚ] ℂ) : τ (x p * x q) = σ (x p) * σ (x q) := by have := congr($h τ); have := s p τ; have := s q τ; rw [map_mul]; grind
  obtain ⟨r, i⟩ : IsSquare (p.1.1 * q.1.1) := Rat.isSquare_natCast_iff.1 ⟨Algebra.trace ℚ E (x p * x q) / finrank ℚ E, (algebraMap ℚ ℂ).injective (by
    simp only [← sq, map_pow, map_div₀, trace_eq_sum_embeddings, this]
    simp [finrank_pos.ne', mul_pow, ← map_pow, e])⟩
  obtain ⟨r, rfl⟩ : p.1.1 ∣ r := or_self_iff.1 (p.1.2.dvd_mul.1 ⟨_, i.symm⟩)
  exact Subtype.ext (Subtype.ext ((Nat.prime_dvd_prime_iff_eq p.1.2 q.1.2).1 ⟨r * r, mul_left_cancel₀ p.1.2.ne_zero (i.trans (by ring))⟩))

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {w : ℤ} {H : Subgroup (GL (Fin S.r) ℂ)}

variable (S ι) in
def Whole : Prop := ∀ (N : OpenSubgroup GalQ) (σ), point S ι σ ∈ zariski (point S ι '' {σ | σ.1 ∈ N})

variable [Calculus]

theorem Whole.const (h : Whole S ι) {F : Mat S.r → ℂ} (p : IsPoly F) (j : ℤ) {V : Set ℂ} (f : V.Finite)
    (m : ∀ σ, F (S.hom ι σ) / cyclo ι σ ^ j ∈ V) (σ) : F (S.hom ι σ) = cyclo ι σ ^ j * F 1 := by
  obtain ⟨a, b, e⟩ : ∃ a b : ℕ, j = a - b := ⟨j.toNat, (-j).toNat, by omega⟩
  have iff (σ v) : F (S.hom ι σ) / cyclo ι σ ^ j = v ↔ F (point S ι σ).1 * (point S ι σ).2 ^ b = v * (point S ι σ).2 ^ a := by
    rw [e, zpow_sub₀ cyclo_ne_zero, div_div_eq_mul_div, div_eq_iff (zpow_ne_zero _ cyclo_ne_zero), zpow_natCast, zpow_natCast]; rfl
  have : ∀ᶠ σ in 𝓝 1, ∀ v ∈ V \ {F 1}, F (S.hom ι σ) / cyclo ι σ ^ j ≠ v := f.sdiff.eventually_all.2 fun v n =>
    IsOpen.mem_nhds (by simp only [ne_eq, iff]; exact (isClosed_point (f := fun x => F x.1 * x.2 ^ b) (g := (v * ·.2 ^ a)) ((p.comp IsPoly.id.fst).mul (IsPoly.id.snd.pow b)) ((IsPoly.const v).mul (IsPoly.id.snd.pow a))).not)
      (by simpa [show cyclo ι 1 = 1 from (chi (k := k) ι).map_one] using Ne.symm n.2)
  obtain ⟨U, u, l⟩ := (mem_nhds_subtype ..).1 this
  obtain ⟨E, _, -, s⟩ := Motives.GalQ.exists_field u
  rw [mul_comm, ← div_eq_iff (zpow_ne_zero _ cyclo_ne_zero), iff]
  exact zariski.eq (h ⟨_, E.fixingSubgroup_isOpen⟩ σ) (fun x => F x.1 * x.2 ^ b) (F 1 * ·.2 ^ a)
    (a := (p.comp IsPoly.id.fst).mul (IsPoly.id.snd.pow b)) (b := (IsPoly.const (F 1)).mul (IsPoly.id.snd.pow a))
    (forall_mem_image.2 fun τ i => (iff ..).1 (by_contra fun n => l (s i) _ ⟨m τ, n⟩ rfl))

variable [Weights] (W : OneWeight S ι w) (h : Whole S ι)
include W h

theorem OneWeight.connectedSpace (f : IsForm (core S ι w) (mats H)) : ConnectedSpace H := by
  have := f.compactSpace
  refine connected_of_characters fun n π i fin => ?_
  obtain ⟨d, ρ, R, e, rfl, piece⟩ := exists_motive f i
  have p (L : Dual ℂ (Mat n)) := (IsPoly.linear L).comp e.poly
  have key (L : Dual ℂ (Mat n)) (σ : k.fixingSubgroup) : ∃ t : ℂ, cyclo ι σ = t ^ 2 ∧ L (R (S.hom ι σ)) / t ^ (w * d) ∈ L '' range (e.rep f) := by
    obtain ⟨t, -, r⟩ := exists_root (cyclo_ne_zero (ι := ι) (σ := σ))
    obtain ⟨v, m, z⟩ := Finset.prod_eq_zero_iff.1 <| zariski.eq (f.mem_zariski (subset_zariski (normal_mem r))) (fun x => ∏ v ∈ fin.toFinset, (L v - L (R x)))
      (fun _ => 0) (forall_mem_range.2 fun h => Finset.prod_eq_zero (fin.mem_toFinset.2 ⟨h, rfl⟩) (sub_self _)) (.prod _ fun _ => .sub (.const _) (p L)) (.const 0)
    exact ⟨t⁻¹, by simp [eq_inv_of_mul_eq_one_left r], v, fin.mem_toFinset.1 m, by simp [sub_eq_zero.1 z, e.smul, zpow_mul, mul_comm (L _)]⟩
  obtain ⟨j, o | o⟩ := Int.even_or_odd' (w * d)
  · refine (e.eq_one_iff f W).2 ⟨j, fun σ => Matrix.ext fun a b => ?_⟩
    simpa [e.eq, e.one] using h.const (p (entryLinearMap ℂ ℂ a b)) j (fin.image (entryLinearMap ℂ ℂ a b)) (fun σ => by
      obtain ⟨t, c, m⟩ := key (entryLinearMap ℂ ℂ a b) σ
      rwa [o, zpow_mul, zpow_ofNat, ← c] at m) σ
  have sq := h.const (e.poly.trace.pow 2) (w * d) ((fin.image trace).image (· ^ 2)) fun σ =>
    have ⟨t, c, m⟩ := key (traceLinearMap ..) σ
    ⟨_, m, by simp [c, sq, mul_zpow, div_mul_div_comm]⟩
  obtain ⟨S', p⟩ := exists_power S d
  obtain ⟨E, _, m, -⟩ := Weights.traceFields k ℓ S' ι ⟨_, ρ, (e.irreducible_iff f).1 i, piece S' p⟩
  have := counts (k := k) ι
  obtain ⟨q, ⟨𝔭, N⟩, g, no⟩ := ((IdealMean.frequently (k := k)).and_eventually
    ((eventually_ofNorm S'.eventually_goodAt).and (finite_squares E).eventually_cofinite_notMem)).exists
  refine (no ⟨⟨_, m 𝔭 _ (g 𝔭 N) (frob 𝔭)⟩ / (n * q ^ j), E.subtype.injective ?_⟩).elim
  specialize sq (frobAt 𝔭)
  have z : (q : ℂ) ≠ 0 := mod_cast q.2.ne_zero
  have : (n : ℂ) ≠ 0 := mod_cast i.1.ne'
  rw [e.eq, e.one, cyclo_eq (g 𝔭 N) (frob 𝔭), ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), mem_ofNorm.1 N, Complex.ofReal_natCast, o,
    zpow_add_one₀ z, zpow_mul'] at sq
  simp only [map_pow, map_div₀, map_mul, map_zpow₀, map_natCast]
  simp [div_pow, sq]; field_simp

theorem OneWeight.connected (I : IntegerTraces) : Connected S ι := by
  have a := W.algebraic I
  obtain ⟨H, f⟩ := exists_form semisimple_normal a
  have := W.connectedSpace h f
  have c : IsPreconnected (core S ι w : Set (Mat S.r)) := isPreconnected_of_forall 1 fun g m => by
    obtain ⟨_, ⟨x, m, rfl⟩, γ, j⟩ := f.joined m
    exact ⟨range (fun h : H => h.1.1) ∪ range γ, union_subset (range_subset_iff.2 f.mem) (range_subset_iff.2 j), .inl ⟨1, rfl⟩, .inr ⟨0, γ.source⟩,
      .union x.1 ⟨⟨x, m⟩, rfl⟩ ⟨1, γ.target⟩ (isPreconnected_range (by fun_prop)) (isPreconnected_range γ.continuous)⟩
  let Φ (x : Mat S.r × ℂ) := ((w * x.2).exp • x.1, (2 * x.2).exp)
  have mem : MapsTo Φ (core S ι w ×ˢ univ) (group S ι) := fun x m => by
    simpa [Φ, Complex.exp_int_mul, ← Complex.exp_nat_mul] using
      group_mul ⟨W.mem_core.1 m.1, Prod.isUnit_iff.2 ⟨a.isUnit m.1, isUnit_one⟩⟩ (W.scalars x.2.exp_ne_zero)
  have cont : Continuous Φ := by fun_prop
  refine ⟨⟨⟨_, point_mem 1⟩, ?_⟩, fun n ψ k e => ?_, ⟨⟨1, W.mem_kernel.2 (one_mem _)⟩, ?_⟩, fun H g => W.connectedSpace h (W.isForm I g)⟩
  · refine (mem.image_subset.antisymm fun x m => ?_) ▸ (c.prod isPreconnected_univ).image Φ cont.continuousOn
    obtain ⟨t, n, e⟩ := exists_root (Prod.isUnit_iff.1 m.2).2.ne_zero
    refine ⟨(t ^ w • x.1, -t.log), ⟨W.mem_core.2 (by simpa [Prod.mul_def, e] using (group_mul m (W.scalars n)).1), trivial⟩, Prod.ext ?_ ?_⟩
    · simp [Φ, Complex.exp_neg, Complex.exp_int_mul, Complex.exp_log n, zpow_ne_zero w n]
    · simp [Φ, two_mul, Complex.exp_add, Complex.exp_neg, Complex.exp_log n, eq_inv_of_mul_eq_one_left e, sq]
  · have z : n ≠ 0 := by rintro rfl; have := e _ (W.scalars two_ne_zero); norm_num at this
    have := (c.prod isPreconnected_univ).constant_of_mapsTo (f := fun x => ψ (Φ x) / (2 * x.2 / n).exp) (Polynomial.nthRootsFinset n (1 : ℂ)).finite_toSet.isDiscrete
      ((k.comp cont.continuousOn mem).div (by fun_prop) (by simp)) (fun x m => by
        rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset z.bot_lt, div_pow, e _ (mem m)]; simp [Φ, ← Complex.exp_nat_mul, mul_div_cancel₀, z])
      (x := ((-1 : ℂ) ^ w • 1, Real.pi * Complex.I)) (y := (1, 0)) ⟨W.mem_core.2 (by simpa using (W.scalars (t := -1) (by simp)).1), trivial⟩ ⟨one_mem _, trivial⟩
    have u : ψ (1, 1) ≠ 0 := fun o => by simpa [o, z] using e _ (W.scalars one_ne_zero)
    simp [Φ, Complex.exp_int_mul, smul_smul, ← mul_zpow, ← mul_assoc] at this
    exact (Complex.isPrimitiveRoot_exp n z).unique (by simpa [u, div_eq_iff] using this)
  refine open scoped Matrix.Norms.Operator in (Units.isOpenEmbedding_val (R := Mat S.r)).isPreconnected_image.1 ?_
  convert! c
  exact Subset.antisymm (image_subset_iff.2 fun _ => W.mem_kernel.1) fun x m => ⟨(a.isUnit m).unit, W.mem_kernel.2 m, rfl⟩

end GaussianFoundations.SlidingFunctions.SatoTate
end
end

-- SlidingFunctions/SatoTate/Main.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix NumberField Filter Topology MeasureTheory
open Systems hiding kernel classes
open Motives (IsFrobenius inertia eventually_primes_iff)
variable [Calculus] {k k' : IntermediateField ℚ Qbar} [NumberField k] [NumberField k'] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {w : ℤ}

theorem card_ofNorm (p) : (ofNorm k p).card ≤ finrank ℚ k := (Finset.card_filter_le ..).trans <| by
  grw [← (Calculus.ideals k).sum_degOf_le p, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun _ _ => (Calculus.ideals k).degOf_pos _

theorem splits {p : Nat.Primes} {σ} (f : IsFrobenius p σ) (i : inertia p ≤ k.fixingSubgroup) (m : ∀ g, g⁻¹ * σ * g ∈ k.fixingSubgroup) : Splits k p := by
  obtain ⟨𝔭, a, b, c⟩ := (Calculus.ideals k).exists_selects p.2 f i
  have d (g) := Nat.dvd_one.1 ((b g).pow_mem.1 (by rw [pow_one]; exact m g))
  have : {𝔮 : PrimeIndex k | normOf 𝔮 = p} = range 𝔭 := by
    ext 𝔮; rw [mem_ofPred_eq, (Calculus.ideals k).normOf_eq, p.2.pow_eq_iff, a]
    exact and_iff_left_of_imp fun ⟨g, e⟩ => e ▸ d g
  rw [Splits, this, k.finrank_eq_fixingSubgroup_index]
  refine Nat.card_congr ((Setoid.quotientKerEquivRange 𝔭).symm.trans (Quotient.congrRight fun g g' => (c g g').trans ?_))
  rw [QuotientGroup.leftRel_apply]
  refine ⟨fun ⟨j, h⟩ => (mul_mem_cancel_left (pow_mem (m g) j)).1 ?_, fun h => ⟨0, by rwa [pow_zero, mul_one]⟩⟩
  rwa [← inv_inv g, inv_inv g⁻¹, conj_pow, ← mul_assoc, inv_mul_cancel_right]

variable [Weights]

namespace OneWeight
variable (W : OneWeight S ι w)
include W

theorem restrict (l : k'.fixingSubgroup ≤ k.fixingSubgroup) : ∃ (S' : GaloisData k' ℓ) (e : Fin S.r ≃ Fin S'.r),
    (∀ σ, S'.ρ σ = (S.ρ (Subgroup.inclusion l σ)).reindex e e) ∧ OneWeight S' ι w := by
  obtain ⟨S', e, h⟩ := (Calculus.links S).exists_restrict l
  obtain ⟨σ, ⟨p, -, g, f⟩, m⟩ := (Calculus.densities.chebotarev ((usual_of_eventually (Calculus.links S).eventually_good).and
    (usual_of_eventually (Calculus.links S').eventually_good))).exists_mem_open k'.fixingSubgroup_isOpen ⟨1, one_mem _⟩
  obtain ⟨𝔮, n', g', f'⟩ := exists_frobAt (σ := ⟨σ, m⟩) g.2 f
  obtain ⟨𝔭, n, g, f⟩ := exists_frobAt (σ := ⟨σ, l m⟩) g.1 f
  refine ⟨S', e, h, of_prime g' f' fun z i => (W.norm_eq g f (mem_roots_iff.1 ?_)).trans (by simp [size, n, n'])⟩
  rwa [h, charpoly_reindex, ← charpoly_map] at i

variable (I : IntegerTraces)
include I

theorem near {ε : ℝ} (pos : 0 < ε) : ∃ φ : PrimeIndex k → ℝ, ∃ m > 0, IdealMean φ m ∧
    ∀ 𝔭, φ 𝔭 ≤ 1 ∧ (S.GoodAt 𝔭 → 0 < φ 𝔭 → ∀ z ∈ angles S ι w 𝔭 (frobAt 𝔭), ‖z - 1‖ < ε) := by
  obtain ⟨H, f⟩ := exists_form semisimple_normal (W.algebraic I)
  obtain ⟨h, c⟩ := W.exists_classes f I
  have := f.compactSpace
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  obtain ⟨μ, _, _⟩ := Galois.exists_haar H
  let φ (x : H) := min 1 (max 0 (x.1.1.trace.re - S.r + ε ^ 2 / 2))
  have k : Continuous φ := by fun_prop
  refine ⟨(φ <| h ·), ∫ x, φ x ∂μ, k.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (.of_compactSpace _) (fun _ => by simp [φ])
    (ne_of_gt (by simp [φ, pos])), ?_, fun 𝔭 => ⟨min_le_left .., fun g p z m => ?_⟩⟩
  · have : IdealMean (fun 𝔭 => (φ (h 𝔭) : ℂ)) (∫ x, (φ x : ℂ) ∂μ) := W.mean f μ (S.eventually_goodAt.mono c) ⟨(φ ·), by fun_prop⟩ fun g x =>
      (let hCongr1 := trace_units_conj g.1 x.1.1; congr(((min 1 (max 0 (($hCongr1).re - S.r + ε ^ 2 / 2)) : ℝ) : ℂ)))
    simpa [integral_complex_ofReal] using this.map Complex.reCLM
  have one : ∀ z ∈ angles S ι w 𝔭 (frobAt 𝔭), ‖z - 1‖ ^ 2 = 2 - 2 * z.re := Multiset.forall_mem_map_iff.2 fun z m => by
    have : ‖z / size w 𝔭‖ = 1 := Complex.ofReal_injective (by simp [W.norm_eq g (frob 𝔭) (mem_roots_iff.1 m), norm_size, size_ne_zero])
    rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one this]; ring
  have := Multiset.single_le_sum (Multiset.forall_mem_map_iff.2 fun z _ => sq_nonneg ‖z - 1‖) _ (Multiset.mem_map_of_mem (‖· - 1‖ ^ 2) m)
  rw [Multiset.map_congr rfl one, (c 𝔭 g).angles_eq (frob 𝔭)] at this
  have t := map_multiset_sum Complex.reAddGroupHom (h 𝔭).1.1.charpoly.roots
  simp [φ, trace_eq_sum_roots_charpoly, Multiset.sum_map_mul_left, IsAlgClosed.card_roots_eq_natDegree] at p this t
  exact lt_of_pow_lt_pow_left₀ 2 pos.le (by linarith)

theorem satoTate_first_consequence (E : IntermediateField ℚ Qbar) [NumberField E] (ε : ℝ) (pos : 0 < ε) : ∃ c > 0, ∀ L > 0, ∀ᶠ P in atTop, c * L ≤
    ∑ᶠ 𝔭 ∈ {𝔭 ∈ window k L P | Splits E (normOf 𝔭) ∧ ∀ σ, IsFrobAt 𝔭 σ → ∀ z ∈ angles S ι w 𝔭 σ, ‖z - 1‖ < ε}, weight 𝔭 := by
  obtain ⟨K, _, G, l⟩ := Motives.GalQ.exists_field ((k.fixingSubgroup_isOpen.inter E.fixingSubgroup_isOpen).mem_nhds ⟨one_mem _, one_mem _⟩)
  obtain ⟨S', e, r, W'⟩ := W.restrict (k' := K) fun _ m => (l m).1
  obtain ⟨φ, m, p, mean, h⟩ := W'.near I pos
  have a : (0 : ℝ) < finrank ℚ k := mod_cast finrank_pos
  have b : (0 : ℝ) < finrank ℚ K := mod_cast finrank_pos
  let Q : Set (PrimeIndex k) := {𝔭 | Splits E (normOf 𝔭) ∧ ∀ σ, IsFrobAt 𝔭 σ → ∀ z ∈ angles S ι w 𝔭 σ, ‖z - 1‖ < ε}
  have nn (𝔭) : (0 : ℝ) ≤ Q.indicator 1 𝔭 := indicator_nonneg (by simp) _
  have key : ∀ᶠ p in cofinite, ∑ 𝔮 ∈ ofNorm K p, φ 𝔮 ≤ finrank ℚ K * ∑ 𝔭 ∈ ofNorm k p, Q.indicator 1 𝔭 := by
    filter_upwards [eventually_ofNorm S'.eventually_goodAt, eventually_primes_iff.2 (Calculus.links S).eventually_good,
      eventually_primes_iff.2 (inertia_le_of_isOpen E.fixingSubgroup_isOpen)] with p g' g i
    have z := Finset.sum_nonneg (s := ofNorm k p) fun 𝔭 _ => nn 𝔭
    grw [← card_ofNorm (k := K) p, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun 𝔮 m => (le_or_gt (φ 𝔮) 0).elim (·.trans z) fun q => (h 𝔮).1.trans ?_
    have f : IsFrobenius p (frobAt 𝔮) := mem_ofNorm.1 m ▸ (frob 𝔮).imp fun 𝔓 ⟨a, _, c⟩ =>
      ⟨a, by simpa using! (𝔓.mem_of_liesOver 𝔮.asIdeal _).1 𝔮.asIdeal.absNorm_mem, c⟩
    obtain ⟨𝔭, n, g, f'⟩ := exists_frobAt (σ := ⟨_, (l (frobAt 𝔮).2).1⟩) g f
    refine (indicator_of_mem (s := Q) ⟨n ▸ splits f i fun g => (l (((InfiniteGalois.normal_iff_isGalois K).2 G).conj_mem' _ (frobAt 𝔮).2 g)).2,
      fun σ s => ?_⟩ (1 : PrimeIndex k → ℝ)).ge.trans (Finset.single_le_sum (fun 𝔭 _ => nn 𝔭) (mem_ofNorm.2 n))
    obtain ⟨H, F⟩ := exists_form semisimple_normal (W.algebraic I)
    obtain ⟨_, c⟩ := W.exists_classes F I
    convert (h 𝔮).2 (g' 𝔮 m) q using 3
    rw [(c 𝔭 g).angles_eq s, ← (c 𝔭 g).angles_eq f']
    simp only [angles, size, n, mem_ofNorm.1 m, charpoly_map, r, charpoly_reindex]; rfl
  refine ⟨m / 2 / finrank ℚ K / finrank ℚ k, by positivity, fun L l => ?_⟩
  filter_upwards [(mean L l.le).eventually_const_le (half_lt_self (mul_pos l p)), Integers.eventually_primesIn key L] with P u v
  calc _ = (finrank ℚ k : ℝ)⁻¹ * (L * m / 2 / finrank ℚ K) := by ring
    _ ≤ ∑ᶠ 𝔭 ∈ window k L P, weight 𝔭 • Q.indicator (1 : PrimeIndex k → ℝ) 𝔭 := by
      grw [sum_window, smul_eq_mul, u, Finset.sum_div]
      gcongr with p m
      grw [v p m, smul_eq_mul, mul_div_assoc, mul_div_cancel_left₀ _ b.ne']; rfl
    _ = _ := by
      rw [finsum_mem_def]
      refine .trans ?_ (finsum_mem_def (window k L P ∩ Q) weight).symm
      exact finsum_congr fun 𝔭 => .trans (by by_cases m : 𝔭 ∈ Q <;> simp [indicator, m]) (let hCongr1 := indicator_indicator (window k L P) Q weight; congr(($hCongr1) 𝔭))

theorem holds : Holds S ι w := by
  have a := W.algebraic I
  obtain ⟨H, f⟩ := exists_form semisimple_normal a
  refine ⟨S.eventually_goodAt.mono fun 𝔭 g => ⟨g, _, frob 𝔭⟩, ⟨_, group_eq⟩, fun d => ⟨exists_power S d, fun _ => W.power⟩, fun _ => W.scalars,
    ⟨H, W.isGroup_iff.2 (f.maximal a)⟩, fun g g' => ?_, fun g => W.dictionary (W.isForm I g), fun g => W.distribution (W.isForm I g) I, W.satoTate_first_consequence I, ?_⟩
  · obtain ⟨g, m, rfl⟩ := (W.isForm I g).exists_eq a (W.isGroup_iff.1 g')
    exact ⟨g, W.mem_kernel.2 m, by simp⟩
  obtain ⟨N, min⟩ := exists_minimal fun N : OpenSubgroup GalQ => point S ι '' {σ | σ.1 ∈ N}
  obtain ⟨E, _, -, s⟩ := Motives.GalQ.exists_field N.mem_nhds_one
  refine ⟨k ⊔ E, le_sup_left, { to_finiteDimensional := k.finiteDimensional_sup E }, fun k' l _ => ?_⟩
  have u := IntermediateField.fixingSubgroup_antitone (le_sup_left.trans l)
  have v : k'.fixingSubgroup ≤ N := fun _ m => s (IntermediateField.fixingSubgroup_antitone (le_sup_right.trans l) m)
  obtain ⟨S', e, r, W'⟩ := W.restrict u
  refine ⟨S', e.symm, fun σ' σ q => by rw [r, show Subgroup.inclusion u σ' = σ from Subtype.ext q]; rfl, W', W'.connected (fun M σ => ?_) I⟩
  let L := (reindexLinearEquiv ℂ ℂ e e).toLinearMap.prodMap (.id (M := ℂ))
  have this (σ) : point S' ι σ = L (point S ι (Subgroup.inclusion u σ)) := by rw [point, r]; rfl
  exact this σ ▸ zariski.map (min (M ⊓ ⟨_, k'.fixingSubgroup_isOpen⟩) (image_mono fun _ m => v m.2) ⟨Subgroup.inclusion u σ, v σ.2, rfl⟩) L
    (forall_mem_image.2 fun τ m => subset_zariski ⟨⟨τ, m.2⟩, m.1, this _⟩) (.linear L)

end OneWeight

theorem law (I : IntegerTraces) : SatoTateLawOneWeight := fun _ _ _ _ _ _ _ W => W.holds I

end GaussianFoundations.SlidingFunctions.SatoTate
end
end

-- SlidingFunctions/SatoTate/Examples.lean
section
namespace GaussianFoundations.SlidingFunctions.SatoTate
open Set Module Matrix NumberField Filter Topology
open Systems hiding kernel classes
variable [Calculus] [Weights] (k : IntermediateField ℚ Qbar) [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] (ι : ℚ_[ℓ] →+* ℂ)

theorem tendsto_weight {L : ℝ} (l : 0 ≤ L) : Tendsto (fun P => ∑ᶠ 𝔭 ∈ window k L P, weight 𝔭) atTop (𝓝 (L / finrank ℚ k)) := by
  simpa using (counts (k := k) (ℓ := 2) (Classical.arbitrary _)).out.window l

theorem exists_oneWeight {S : GaloisData k ℓ} (U : Motive S ι) :
    ∃ (S' : GaloisData k ℓ) (w : ℤ) (U' : Motive S' ι), OneWeight S' ι w ∧ ∀ σ, (U'.ρ σ).trace = (U.ρ σ).trace := by
  obtain ⟨w, -, h⟩ := (Weights.motives ι).exists_weight U.isMotive
  obtain ⟨S', e⟩ := ((Weights.motives ι).isSystem_part (S.isSystem ι) w).exists_system rfl
  have p (u) : u ∈ pieces k.fixingSubgroup (S'.char ι) ↔ u ∈ pieces k.fixingSubgroup (S.char ι) ∧ OfWeight u w := by simp [e, pieces_weightPart]
  obtain ⟨U', t⟩ := (Calculus.links S').mem_pieces.1 ((p _).2 ⟨U.char_mem, h⟩)
  exact ⟨S', w, U', fun V => (Weights.system S' ι).hasWeight_iff.2 ((p _).1 V.char_mem).2, fun σ => by simpa using congr($t σ)⟩

theorem cyclotomic (j : ℕ) : ∃ S : GaloisData k ℓ, S.r = 1 ∧ (∀ σ, (S.ρ σ).map ι = cyclo ι σ ^ j • 1) ∧ OneWeight S ι (2 * j) ∧ ∀ H, IsGroup S ι H → H = ⊥ := by
  obtain ⟨S, e⟩ := ((IsSystem.unit (ι := ι) k.fixingSubgroup_isOpen).twist j).exists_system rfl
  have r : S.r = 1 := by rw [← S.dim_char ι, e, dim, Pi.mul_apply, map_one]; simp
  have : Subsingleton (Fin S.r) := r ▸ inferInstance
  have t (σ) : (S.ρ σ).map ι = cyclo ι σ ^ j • 1 := by
    ext a b; rw [Subsingleton.elim b a]
    simpa [GaloisData.char, GaloisData.f, trace, Fintype.sum_subsingleton _ a] using congr($e σ)
  refine ⟨S, r, t, fun U => (Weights.system S ι).hasWeight_iff.2 (.of_mem (e ▸ OfWeight.unit.twist ι j) (S.isChar ι) U.char_mem), fun H g => ?_⟩
  exact H.eq_bot_iff_forall.2 fun h m => by simpa using zariski.eq (g.1.2 m).1 (·.1) (·.2 ^ j • 1) (forall_mem_range.2 t) IsPoly.id.fst ((IsPoly.id.snd.pow j).smul (.const 1))

end GaussianFoundations.SlidingFunctions.SatoTate
end

-- SlidingFunctions/RationalRelations/Conjugates.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Motives Systems Filter Topology Matrix Function Set

theorem mem_bot_of_fixed {z : ℂ} (i : IsIntegral ℚ z) (h : ∀ τ : ℂ ≃+* ℂ, τ z = z) : z ∈ (⊥ : IntermediateField ℚ ℂ) := by
  by_contra n
  obtain ⟨y, ne, c⟩ := (notMem_iff_exists_ne_and_isConjRoot (minpoly.irreducible i).separable (IsAlgClosed.splits _)).1 n
  obtain ⟨τ, e⟩ := exists_automorphism_root ((isConjRoot_iff_mem_minpoly_aroots i).1 c)
  exact ne (h τ ▸ e)

theorem fixed_of_mem_bot {z : ℂ} (h : z ∈ (⊥ : IntermediateField ℚ ℂ)) (τ : ℂ ≃+* ℂ) : τ z = z := by obtain ⟨q, rfl⟩ := h; exact map_ratCast τ q

variable {k : IntermediateField ℚ Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : GaloisData k ℓ} {ι : ℚ_[ℓ] →+* ℂ} {M : Coefs ℓ} {τ τ' : ℂ ≃+* ℂ}
  {u v w : MotiveIndex S ι}

theorem conjugates_iff : S.Conjugates ι τ u v ↔ ∀ σ, S.FrobPow σ → τ (tr S ι σ u) = tr S ι σ v := by
  simp only [tr, map_mul, map_natCast]; exact ⟨fun h _ => h.2, fun h => ⟨v.mem, h _⟩⟩

theorem conjugates_refl (u : MotiveIndex S ι) : S.Conjugates ι 1 u u := conjugates_iff.2 fun _ _ => rfl

theorem conjugates_symm (h : S.Conjugates ι τ u v) : S.Conjugates ι τ.symm v u :=
  conjugates_iff.2 fun σ f => by simp [← conjugates_iff.1 h σ f]

theorem conjugates_trans (h : S.Conjugates ι τ u v) (h' : S.Conjugates ι τ' v w) : S.Conjugates ι (τ.trans τ') u w :=
  conjugates_iff.2 fun σ f => by simp [conjugates_iff.1 h σ f, conjugates_iff.1 h' σ f]

def idem (u : MotiveIndex S ι) : MotiveIndex S ι → ℂ := indicator {v | ∃ τ, S.Conjugates ι τ u v.1} 1

theorem isIntegral_idem (u v : MotiveIndex S ι) : IsIntegral ℤ (idem u v) := by
  classical
  rw [idem, indicator_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]

variable [Calculus]

theorem eq_of_proportional {z : ℂ} (h : ∀ p σ, S.Good p → IsFrobMod p σ → tr S ι σ u = z * tr S ι σ v) : u = v := by
  classical
  by_contra n
  simpa [n] using congrFun (ext_tr (a := Pi.single u 1) (a' := Pi.single v z) (by simpa)) u

variable [IntegerFacts] [Rationality ℓ]

variable (S ι) in
theorem exists_perm (τ : ℂ ≃+* ℂ) : ∃ π : Equiv.Perm (MotiveIndex S ι), ∀ u : MotiveIndex S ι, S.Conjugates ι τ u (π u) := by
  have (u : MotiveIndex S ι) : ∃ v, ∀ a ∈ rat S ι, a v = τ (a u) := by
    let ψ := (basis S ι).constr ℂ fun j => τ (basis S ι j u)
    have e {a} (h : a ∈ rat S ι) : ψ a = τ (a u) := by
      conv_rhs => rw [← (basis S ι).sum_repr a, Finset.sum_apply, map_sum]
      simp [ψ, fixed_of_mem_bot (repr_mem h _)]
    obtain ⟨v, h⟩ := (AlgHom.ofLinearMap ψ ((e one_mem_rat).trans τ.map_one) ((LinearMap.map_mul_iff ψ).2 (LinearMap.ext_basis (basis S ι) (basis S ι)
      fun i j => by simp [e (basis_mem _), e (mul_mem_rat (basis_mem i) (basis_mem j))]))).eq_piEvalAlgHom
    exact ⟨v, fun a m => congr($h a).symm.trans (e m)⟩
  choose π h using this
  classical
  have inj : Injective π := fun u v e => by
    have := (basis S ι).ext (f₁ := .proj (R := ℂ) u) (f₂ := .proj v) fun j => τ.injective (by simp [← h _ _ (basis_mem j), e])
    by_contra n
    simpa [n] using congr($this (Pi.single v 1))
  refine ⟨.ofBijective π inj.bijective_of_finite, fun u => conjugates_iff.2 fun σ f => ?_⟩
  have := (basis S ι).ext (f₁ := ∑ u, τ (tr S ι σ u) • LinearMap.proj (R := ℂ) (π u)) (f₂ := (dotProductBilin ℂ ℂ).flip (tr S ι σ)) fun j =>
    .trans (by simp [dotProduct, h _ _ (basis_mem j), mul_comm]) (fixed_of_mem_bot (basis_mem j σ f) τ)
  have := congr($this (Pi.single (π u) 1))
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_apply, inj.eq_iff] at this
  simpa using this

theorem idem_mem (u : MotiveIndex S ι) : idem u ∈ rat S ι := fun σ f =>
  mem_bot_of_fixed (.sum _ fun v _ => ((isIntegral_idem u v).mul (isIntegral_tr f v)).tower_top) fun τ => by
    classical
    obtain ⟨π, h⟩ := exists_perm S ι τ
    refine (map_sum ..).trans (Fintype.sum_equiv π _ _ fun v => ?_)
    have : (∃ τ, S.Conjugates ι τ u (π v)) ↔ ∃ τ, S.Conjugates ι τ u v :=
      ⟨fun ⟨_, c⟩ => ⟨_, conjugates_trans c (conjugates_symm (h v))⟩, fun ⟨_, c⟩ => ⟨_, conjugates_trans c (h v)⟩⟩
    rw [map_mul, conjugates_iff.1 (h v) σ f]
    simp [idem, indicator_apply, this]

theorem Typed.spans {𝔠 : M.TypeIndex → (GalQ → ℂ) → ℂ} (t : Typed M fun i (u : MotiveIndex S ι) => 𝔠 i u)
    (h : ∀ i, (𝔠 i ·.1) ∈ rat S ι ∧ ∀ u : MotiveIndex S ι, IsIntegral ℤ (𝔠 i u)) (u : MotiveIndex S ι) : S.Spans ι M 𝔠 u := by
  classical
  have (j : MotiveIndex S ι) : ∃ (n : ℕ) (x : Fin M.s → ℤ_[ℓ]), n ≠ 0 ∧ BelongsToCentralElement₂ 0 (x ·) (n • (idem u * basis S ι j)) ∧ M.IntClass S x := by
    have r := mul_mem_rat (idem_mem u) (basis_mem j)
    obtain ⟨d, d0, int⟩ := exists_denominator r
    obtain ⟨y, is⟩ := exists_is t.of (repr_mem (nsmul_mem r d))
    obtain ⟨n, x, n0, e⟩ := exists_multiple y
    replace is := e ▸ is.nsmul n
    exact ⟨n * d, x, mul_ne_zero n0 d0, by rwa [mul_smul], intClass t.of (t.acts is) (fun i => mul_mem_rat (h i).1 (nsmul_mem (nsmul_mem r d) n))
      fun i u => ((h i).2 u).mul ((int u).nsmul n)⟩
  choose n x n0 is int using this
  let e := (Fintype.equivFin (MotiveIndex S ι)).symm
  let a := (basis S ι).repr (Pi.single u (mult k.fixingSubgroup (S.char ι) u : ℂ)⁻¹)
  refine ⟨_, x ∘ e, fun j => a (e j) / n (e j), fun i σ => ?_, fun j => ⟨int _,
    Subtype.val.extend (fun v : MotiveIndex S ι => (n (e j) • (idem u * basis S ι (e j))) v * mult k.fixingSubgroup (S.char ι) v) 0, fun v z => ?_, fun i σ => ?_⟩⟩
  · calc _ = ((𝔠 i ·.1) * idem u * ∑ j, a j • basis S ι j) ⬝ᵥ tr S ι σ := by
          rw [(basis S ι).sum_repr, ← Pi.single_mul_right, single_dotProduct, Pi.mul_apply, idem, indicator_of_mem (by exact ⟨_, conjugates_refl u⟩)]
          simp only [tr, mul_assoc, inv_mul_cancel_left₀ u.mult_ne, Pi.one_apply, mul_one]
      _ = _ := by
          rw [Finset.mul_sum, sum_dotProduct, ← e.sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Function.comp, ← fn_coe, t.acts (is _), mul_smul_comm, mul_smul_comm, smul_dotProduct, smul_dotProduct, mul_assoc]
          simp [← mul_assoc, n0]
  · contrapose! z
    rw [extend_def]; split_ifs with m; swap; rfl
    simp only [Pi.smul_apply, Pi.mul_apply, idem]
    rw [indicator_of_notMem (by simpa only [mem_ofPred, m.choose_spec, not_exists] using z), zero_mul, smul_zero, zero_mul]
  · rw [Function.comp, ← fn_coe, t.acts (is _), ← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun v _ => by rw [Subtype.val_injective.extend_apply, tr, Pi.mul_apply]; ring

theorem exists_orbit (u : MotiveIndex S ι) : ∃ S' : GaloisData k ℓ, (∀ p, S.Good p → S'.Good p) ∧
    ∀ v, v ∈ pieces k.fixingSubgroup (S'.char ι) ↔ ∃ τ, S.Conjugates ι τ u v := by
  classical
  obtain ⟨C, h⟩ := exists_int (idem_mem u) (isIntegral_idem u)
  let P := {v ∈ parts k.fixingSubgroup (S.char ι) | ∃ τ, S.Conjugates ι τ u v}
  have e (σ) : ∑ v ∈ P, mult k.fixingSubgroup (S.char ι) v * v σ = idem u ⬝ᵥ tr S ι σ := by
    rw [Finset.sum_filter, ← Finset.sum_coe_sort]; simp [idem, indicator_apply, dotProduct, tr]
  obtain ⟨S', c⟩ := (Operations.part (S.isSystem ι) P C <| (usual_of_eventually (Links.eventually_good (S := S))).mono fun p g σ f =>
    (h g f.mod 1).imp fun n ⟨a, b⟩ => ⟨by rw [e, ← a, pow_one], mod_cast (b one_pos).trans_eq (pow_one _)⟩).exists_system rfl
  refine ⟨S', fun p g => Links.good_iff.2 ⟨g.inertia_le, g.prime, g.ne, ?_⟩, fun v => ?_⟩
  · rw [← S'.kernel_char ι, show S'.char ι = (idem u ⬝ᵥ tr S ι ·) by ext; simp [c, ← e]]
    exact ((g.isGood ι).of_mem_translates (mem_inf _).1).le
  · rw [c, pieces_part, Multiset.mem_filter, Finset.mem_filter, mem_parts]
    exact ⟨(·.2.2), fun ⟨τ, c⟩ => ⟨c.1, c.1, τ, c⟩⟩

theorem exists_conjugate (τ) {u} (m : u ∈ pieces k.fixingSubgroup (S.char ι)) : ∃ v, S.Conjugates ι τ u v :=
  ⟨_, (exists_perm S ι τ).choose_spec ⟨u, mem_parts.2 m⟩⟩

instance : CanLift (GalQ → ℂ) (MotiveIndex S ι) (↑) (· ∈ pieces k.fixingSubgroup (S.char ι)) := ⟨fun u m => ⟨⟨u, mem_parts.2 m⟩, rfl⟩⟩

variable (S ι) in
set_option maxHeartbeats 1800000 in
theorem hasRelations : S.HasRelations ι where
  frobPow g f := have g := GaloisData.goodAt_iff.1 g
    have ⟨τ, s, m⟩ := Ideals.isFrobAt_exists_pow f g.inertia_le
    ⟨_, τ, _, g, s.1.mod, m⟩
  spans o t u m := Typed.spans (typed_one o t) (fun _ => ⟨one_mem_rat, fun _ => isIntegral_one⟩) ⟨u, mem_parts.2 m⟩
  field := by
    classical
    choose p F g f r using basis_spec (S := S) (ι := ι)
    let E := IntermediateField.adjoin ℚ (range fun i : MotiveIndex S ι × MotiveIndex S ι => tr S ι (F i.1) i.2)
    have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (forall_mem_range.2 fun _ => (isIntegral_tr ((g _).frobPow (f _)) _).tower_top)
    refine ⟨E.toSubfield, ({} : NumberField E), fun u m σ h => ?_⟩
    obtain ⟨a, e⟩ := mem_span_parts.1 (Submodule.subset_span (mem_parts.2 m))
    rw [e, ← (basis S ι).sum_repr a, sum_dotProduct]
    refine sum_mem fun j _ => ?_
    rw [smul_dotProduct, r]
    refine E.mul_mem ?_ (bot_le (a := E) (basis_mem j σ h))
    lift u to MotiveIndex S ι using m
    rw [← e, ← inv_mul_cancel_left₀ u.mult_ne (u.1 _)]
    exact mul_mem (inv_mem (natCast_mem ..)) (IntermediateField.subset_adjoin _ _ ⟨(j, u), rfl⟩)
  conjugates τ _ := exists_conjugate τ
  eigen {τ u v σ} z m c f h := by
    have : mult k.fixingSubgroup (S.char ι) v • Systems.eigen v σ = mult k.fixingSubgroup (S.char ι) u • (Systems.eigen u σ).map τ :=
      Arithmetic.eq_of_power_sums fun j => by
        simpa [(isIrr_of_mem m).isChar.apply_pow h, (isIrr_of_mem c.1).isChar.apply_pow h, map_multiset_sum, Multiset.map_nsmul, Multiset.sum_nsmul]
          using (c.2 (f.pow j)).symm
    simpa [(mult_pos.2 m).ne', (mult_pos.2 c.1).ne'] using congr(τ z ∈ $this)
  power {τ u} j m c := by
    lift u to MotiveIndex S ι using m
    let v : MotiveIndex S ι := ⟨_, mem_parts.2 c.1⟩
    refine congrArg Subtype.val (eq_of_proportional (v := v) (z := 1) fun p σ g f => τ.injective ?_)
    rw [(conjugates_iff (v := v)).1 c σ (g.frobPow f)]
    by_cases h : σ ∈ k.fixingSubgroup <;> simp [-IntermediateField.mem_fixingSubgroup_iff, tr, v, h, Operations.cyclo_frob g.prime g.ne f]
  orbit u m := by
    lift u to MotiveIndex S ι using m
    obtain ⟨S', good, mem⟩ := exists_orbit u
    refine ⟨S', good, (mem _).2 ⟨_, conjugates_refl u⟩, mem, fun v m v' m' => ?_⟩
    obtain ⟨τ, c⟩ := (mem v).1 m
    obtain ⟨τ', c'⟩ := (mem v').1 m'
    obtain ⟨w, d⟩ := exists_conjugate (τ.symm.trans τ') m
    lift v to MotiveIndex S ι using c.1
    lift v' to MotiveIndex S ι using c'.1
    lift w to MotiveIndex S ι using ((mem w).1 d.1).choose_spec.1
    suffices v' = w from ⟨_, this ▸ d⟩
    let n (S : GaloisData k ℓ) (u) : ℂ := mult k.fixingSubgroup (S.char ι) u
    refine eq_of_proportional (z := n S v * n S' w / (n S' v * n S w)) fun p σ g f => ?_
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.2 (mult_pos.2 m).ne') w.mult_ne), tr, tr,
      ← (conjugates_trans (conjugates_symm c) c').2 (g.frobPow f)]
    linear_combination n S v * n S w * d.2 ((good p g).frobPow f)
  separate o := by
    classical
    obtain ⟨⟨a, r⟩, inj⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun i : {i : MotiveIndex S ι × MotiveIndex S ι // i.1 ≠ i.2} =>
      (LinearMap.eqLocus (.proj (R := ℚ) (φ := fun _ => ℂ) i.1.1) (.proj i.1.2)).comap (rat S ι).subtype) fun ⟨⟨u, v⟩, n⟩ e => by
        have := (basis S ι).ext (f₁ := .proj (R := ℂ) u) (f₂ := .proj v) fun j => e.ge (x := ⟨_, basis_mem j⟩) trivial
        simpa [show u ≠ v from n] using congr($this (Pi.single v 1))
    obtain ⟨M, 𝔠, t, s, le, one, h, i, q, rfl⟩ := exists_typed o r
    refine ⟨M, t.of, t.integral, s, le, fun i => Subtype.val.extend (𝔠 i) 1, by simp [one, Function.extend_one], fun u m =>
      Typed.spans (by simpa only [Subtype.val_injective.extend_apply]) (by simpa only [Subtype.val_injective.extend_apply]) ⟨u, mem_parts.2 m⟩,
      i, fun u m v m' e => ?_⟩
    lift u to MotiveIndex S ι using m
    lift v to MotiveIndex S ι using m'
    simp only [Subtype.val_injective.extend_apply] at e
    exact congrArg _ (by_contra fun n => inj ⟨(u, v), n⟩ (congrArg (q • ·) e))

end GaussianFoundations.SlidingFunctions.Relations
end
end

-- SlidingFunctions/Recurrence/RecurrentFamily.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open GaussianFoundations.Integers (PrimePlace placesOver most locDist Acts weight_pos)
open Arms (lowOrder HasPositiveWindowDensity most_liesOver Line)
variable {L : Lin} [World L] {E : L.Sub Unit} {y z : L.SubspaceFlag} {ε h H : ℝ}

theorem integral_steps (f : z.IsFinite) (F : L.Sub Unit → ℝ) {a} (i : Integrates (fun t => F (z t)) a) :
    ∑ X ∈ Set.Finite.toFinset f, volume.real (z ⁻¹' {X}) * F X = a := by
  have m X : MeasurableSet (z ⁻¹' {X}) := .of_compl (measurableSet_step z isOpen_compl_singleton)
  rw [← i.2, ← setIntegral_univ, show univ = ⋃ X ∈ Set.Finite.toFinset f, z ⁻¹' {X} from
    (eq_univ_of_forall fun t => mem_iUnion₂.2 ⟨z t, (Set.Finite.mem_toFinset f).2 ⟨t, rfl⟩, rfl⟩).symm,
    integral_biUnion_finset _ (fun X _ => m X) (pairwiseDisjoint_fiber ..) fun _ _ => i.1.integrableOn]
  exact Finset.sum_congr rfl fun X _ => by rw [setIntegral_congr_fun (g := fun _ => F X) (m X) fun _ e => congrArg F e]; simp

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {v : L.Place} {a : ℝ}

def loss (E : L.Sub Unit) (y : L.SubspaceFlag) (v : L.Place) (a : ℝ) : ℝ := (y.map (redMap v a)).meanOn (redAt v a E) - y.meanOn E

theorem integrates_loss (E : L.Sub Unit) (y : L.SubspaceFlag) (v a) :
    Integrates (fun t => rk (y t ⊔ E) - rk (redAt v a (y t) ⊔ redAt v a E)) (loss E y v a) :=
  (((y.map (redMap v a)).integrates_meanOn (redAt v a E)).sub (y.integrates_meanOn E)).congr (by simp [← rk_redAt_inf_sub]) rfl

theorem cost_liouville_inequality_loss (n : Neutral E) (e : 0 < ε) (p : 0 ≤ H) (l : y.height ≤ .ofReal H) : HasTotalLengthLeCost H fun v a => loss E y v a - ε := by
  obtain ⟨z, s, d, -, le⟩ := exists_simple y (half_pos e)
  have b X (m : X ∈ Set.Finite.toFinset s.isFinite) : Bdl X := let ⟨t, e⟩ := (Set.Finite.mem_toFinset _).1 m; e ▸ s.bdl t
  refine (HasTotalLengthLeCost.sum fun X m => (((cost_lengthBound_sup (b X m) n.1).le (K := ht X) (by
    linarith [n.2, ht_nonneg (Bdl.inf (b X m) n.1), ht_nonneg (Bdl.sup (b X m) n.1)])).const_mul
      (measureReal_nonneg (μ := volume) (s := z ⁻¹' {X})))).mono ?_ fun v _ a _ => ?_
  · exact (integral_steps _ _ (integrates_ht s.height_ne_top)).trans_le (ENNReal.toReal_le_of_le_ofReal p (le.trans l))
  rw [integral_steps s.isFinite _ (integrates_loss E z v a)]
  have := (integrates_loss E y v a).le ((integrates_loss E z v a).add ((integrates_dist z y).mul 2)) fun t => by
    have u := (abs_rk_sub_le _ _).trans (dist_sup_sup (z t) E (y t) E)
    have w := (abs_rk_sub_le _ _).trans (dist_sup_sup (redAt v a (z t)) (redAt v a E) (redAt v a (y t)) (redAt v a E))
    rw [dist_self, abs_le] at u w; linarith [(redAt v a).dist_le (z t) (y t)]
  have := dist_le_d2 z y
  simp at this; linarith

theorem flagDist_grade_le {E'} (h : IsCompl E E') (n : Neutral E) (n' : Neutral E') (r : RegularPlace v) (p : 0 < a) (y z : L.SubspaceFlag) :
    flagDist v a (y.map (grade h)) (z.map (grade h)) ≤ flagDist v a y z + 2 * (loss E y v a + loss E z v a) := by
  have k : IsCompl (redAt v a E) (redAt v a E') := .of_eq (by simp [← redAt_inf n n', h.inf_eq_bot]) (by simp [← redAt_sup n n', h.sup_eq_top])
  have near (y : L.SubspaceFlag) := (integrates_dist ((y.map (redMap v a)).map (grade k)) ((y.map (grade h)).map (redMap v a))).le
    ((integrates_loss E y v a).mul 2) fun t => by
      simp only [Flag.map_apply, redMap_apply, grade_apply]
      grw [dist_sup_redAt, dist_inf_redAt, dist_inf_redAt, dist_sup_redAt]
      rw [← rk_redAt_inf_sub (y t ⊓ E), (k.disjoint.mono ((redAt v a).mono inf_le_right) ((redAt v a).mono inf_le_right)).eq_bot,
        (h.disjoint.mono inf_le_right inf_le_right).eq_bot, (k.codisjoint.mono_left ((redAt v a).mono le_sup_right)).eq_top]
      simp [sup_assoc, h.sup_eq_top, two_mul]
  simp only [r.flagDist_eq p]
  grw [dist_triangle4 _ ((y.map (redMap v a)).map (grade k)) ((z.map (redMap v a)).map (grade k)), near z, dist_comm, near y, (isSpec_grade k).dist_le]
  linarith

theorem IsGrading.most {G : L.SubspaceFlag → L.SubspaceFlag} (g : IsGrading G) (e : 0 < ε) (p : 0 < h) (q : 0 ≤ H) {Y : ℝ → L.SubspaceFlag}
    (f : ∀ ξ, (Y ξ).height ≤ .ofReal (H * exp ξ)) (ξ : ℝ) : ∀ᶠ ω in most D,
      flagDist ω.2 (lowOrder D h ω) (G (Y ξ)) (G (Y (ξ - log ω.1))) ≤ flagDist ω.2 (lowOrder D h ω) (Y ξ) (Y (ξ - log ω.1)) + ε := by
  induction g generalizing ε Y with
  | id => simp [e.le]
  | comp _ g a b =>
    filter_upwards [a (half_pos e) fun ξ => (g.height_le _).trans (f ξ), b (half_pos e) f] with ω a b
    simp only [Function.comp]; linarith
  | @step E E' c n n' =>
    replace e : 0 < ε / 8 := by positivity
    have low : ∀ᶠ ω in GaussianFoundations.Integers.most D, loss E (Y (ξ - log ω.1)) ω.2 (lowOrder D h ω) - ε / 8 ≤ ε / 8 := by
      refine Integers.most_le_likely (Integers.likely_iff.2 (tendsto_nhds_bot_mono' (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
        (tendsto_const_nhds (x := H * exp ξ / (ε / 8)).div_atTop (Integers.tendsto_log_prime.const_mul_atTop p)) :) fun r => ?_))
      have a := Integers.prime_pos r; have b := Integers.log_prime_pos r
      have l := (cost_liouville_inequality_loss n e (by positivity) (f (ξ - log r))).measure_le D e r (mul_pos p (weight_pos r))
      rw [exp_sub, exp_log a] at l
      refine (ofReal_measureReal (by finiteness)).ge.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (l.trans_eq (by field_simp))))
      exact measureReal_mono fun v k => ⟨_, le_rfl, not_le.1 k⟩
    filter_upwards [low, (cost_liouville_inequality_loss n e (by positivity) (f ξ)).typical.most D e p, most_liesOver] with ω l u o
    have u := u (lowOrder D h ω) (mul_assoc ..).ge
    grw [flagDist_grade_le c n n' o.regular (mul_pos (mul_pos p (weight_pos _)) o.pos)]; linarith

variable (D) in
structure Levels (A : ℕ → ℝ → L.SubspaceFlag) (e : ℕ → ℝ) : Prop where
  height_le : ∃ H ≥ 0, ∀ a ξ, (A a ξ).height ≤ .ofReal (H * exp ξ)
  continuous (a : ℕ) : UniformContinuous fun ξ => Sq.mk (A a ξ)
  small : Tendsto e atTop (𝓝 0)
  graded (a : ℕ) : ∃ G, IsGrading G ∧ ∀ ξ, d2 (G (A (a + 1) ξ)) (A a ξ) + e (a + 1) ≤ e a
  eventuallyRecurrent (Ξ : Finset ℝ) : ∀ ε > 0, ∀ᶠ a in atTop, ∃ h > 0,
    HasPositiveWindowDensity D fun ω => ∀ ξ ∈ Ξ, rampDist ω.2 (lowOrder D h ω) (A a ξ) (A a (ξ - log ω.1)) ≤ ε

theorem Levels.exists_recurrent {A : ℕ → ℝ → L.SubspaceFlag} {e} (f : Levels D A e) : ∃ (C : ℝ → L.SubspaceFlag) (X : ℝ → L.Sub Unit), (∀ ξ, d2 (A 0 ξ) (C ξ) ≤ e 0) ∧
    Recurrent D X ∧ ∀ {Z : Flow} {N : Galois.SubField L} {ρ : Acts Z N}, LiesAlong ρ X → ∃ l : Line Z, l.Holds ρ C := by
  obtain ⟨C, G, zero, g, near⟩ := exists_corrected f.small f.graded
  obtain ⟨H, q, le⟩ := f.height_le
  have t : TendstoUniformly (fun a ξ => Sq.mk (G a (A a ξ))) (fun ξ => ⟨C ξ⟩) atTop := Metric.tendstoUniformly_iff.2 fun ε p =>
    (f.small.eventually_lt_const p).mono fun a l ξ => (d2_comm ..).trans_lt ((near a ξ).trans_lt l)
  have u := t.uniformContinuous (.of_forall fun a =>
    (LipschitzWith.mk_one (f := fun y : Sq _ => Sq.mk (G a y.1)) fun _ _ => (g a).d2_le ..).uniformContinuous.comp (f.continuous a))
  obtain ⟨S, c, on⟩ : ∃ S : Set Site, S.Countable ∧ ∀ ξ, (C ξ).In (On S ·) := by
    choose S _ c o using fun ξ : ℚ => In.exists_countable (y := C ξ) (S := univ) fun t => let ⟨_, _, o⟩ := exists_on (C ξ t); On.mono o (subset_univ _)
    exact ⟨_, countable_iUnion c, fun ξ => Rat.denseRange_cast.induction_on ξ ((isClosed_in (On.closed _ _)).preimage (Sq.continuous_val.comp u.continuous))
      fun ξ t => On.mono (o ξ t) (subset_iUnion S ξ)⟩
  obtain ⟨K⟩ := IndependentSpectators.nonempty L c Unit
  refine ⟨C, fun ξ => stack K.gauss (C ξ), by simpa [zero] using near 0, ⟨Metric.uniformContinuous_iff.2 fun ε p => ?_, fun ε p => ⟨H, fun ξ => ?_⟩,
    fun Ξ ε p ι i => ?_⟩, fun {Z N ρ} ⟨n, z, c, add, k⟩ => ?_⟩
  · exact (Metric.uniformContinuous_iff.1 u ε p).imp fun δ h => ⟨h.1, fun a b l =>
      ((K.dist_stack_le (on a) (on b)).trans (by simpa using dist_le_d2 (C a) (C b))).trans_lt (h.2 l)⟩
  · have := (eheight_le_iff (by positivity)).1 ((K.eheight_stack_le (on ξ)).trans (height_le_of_tendsto (converges_iff.2 (t.tendsto_at ξ)).tendsto
      (.of_forall fun a => ((g a).height_le _).trans (le a ξ))))
    exact ⟨_, this.1, by simpa using p.le, this.2⟩
  · replace p : 0 < ε / 5 := by positivity
    obtain ⟨a, ⟨h, h₀, r⟩, l⟩ := ((f.eventuallyRecurrent Ξ _ p).and (f.small.eventually_le_const p)).exists
    refine ⟨_, mul_pos p h₀, r.mp ?_ ι i⟩
    filter_upwards [most_liesOver, Ξ.eventually_all.2 fun ξ _ => (g a).most (D := D) p (mul_pos p h₀) q (le a) ξ] with ω o k r ξ m
    have pos {h} (p : 0 < h) : 0 < lowOrder D h ω := mul_pos (mul_pos p (weight_pos _)) o.pos
    have d ξ : dist (C ξ) (G a (A a ξ)) ≤ ε / 5 := le_trans (by simpa [dist_comm] using dist_le_d2 (G a (A a ξ)) (C ξ)) ((near a ξ).trans l)
    rw [Integers.thickDist, ← mul_assoc]
    grw [K.locDist_stack_le o.regular (pos (mul_pos p h₀)) (on _) (on _), flagDist_le_add _ _ _ (pos (mul_pos p h₀)) (G a (A a ξ)) (G a (A a (ξ - log ω.1))),
      k ξ m, d, d, flagDist, reduced_le_rampDist₁ o.regular _ _ (pos h₀) (pos (mul_pos p h₀)), rampDist₁_le, r ξ m]
    rw [show lowOrder D (ε / 5 * h) ω = ε / 5 * lowOrder D h ω by simp only [lowOrder, mul_assoc], mul_div_cancel_right₀ _ (pos h₀).ne']
    linarith
  · have r ξ := K.recover_stack (ρ (z ξ)) (on 0) (on ξ) n (k ξ).2.symm
    exact ⟨⟨z, c, add, fun ξ => (k ξ).1⟩, fun t => (r 0 t).1, fun ξ => Flag.ext fun t => (Arms.move_apply (fun t => (r 0 t).1) t).trans (r ξ t).2⟩

end GaussianFoundations.SlidingFunctions.RecurrentFamily
end
end

-- SlidingFunctions/Recurrence/Traces.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily
open GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Polynomial Matrix
open GaussianFoundations.Integers (PrimePlace placesOver)
variable {ℓ r p : ℕ} [hℓ : Fact ℓ.Prime] {M : Coefs ℓ} {β ε : ℝ} {Q : ℕ → ℤ[X]} {Z : Flow}

def level (ξ : ℝ) : ℕ := ⌈ξ ^ 2⌉₊

theorem tendsto_level : Tendsto level atTop atTop := tendsto_nat_ceil_atTop.comp (tendsto_pow_atTop two_ne_zero)

theorem high_level_sub : ∀ᶠ ξ in atTop, High (level ξ) (ξ - 1) := (eventually_ge_atTop 4).mono fun ξ l => by
  rw [High, one_div, rpow_inv_le_iff_of_pos (by simp) (by linarith) four_pos, rpow_ofNat]
  exact (Nat.ceil_lt_add_one (sq_nonneg ξ)).le.trans (by nlinarith [show 2 * ξ ≤ (ξ - 1) ^ 2 by nlinarith])

theorem high_level : ∀ᶠ ξ in atTop, High (level ξ) ξ := high_level_sub.mono fun _ h => le_trans h (by simp)

variable (ℓ) in
theorem tendsto_exp_div_pow_level (β : ℝ) : Tendsto (fun ξ => exp (β * ξ) / ℓ ^ level ξ) atTop (𝓝 0) := by
  have one : (1 : ℝ) < ℓ := mod_cast hℓ.out.one_lt
  have := log_pos one
  refine squeeze_zero (fun _ => by positivity) (fun ξ => ?_) (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-β) (tendsto_id.atTop_mul_const this))))
  rw [← exp_log (pow_pos (one_pos.trans one) _), log_pow, ← exp_sub]
  exact exp_le_exp.2 (by simp only [id, level]; nlinarith [Nat.le_ceil (ξ ^ 2)])

def angleSum (β : ℝ) (Q : ℕ → ℤ[X]) (p k : ℕ) : ℝ := (((Q p).aroots ℂ).map fun z => ((z / ((p : ℝ) ^ β : ℝ)) ^ k : ℂ).re).sum

theorem measurable_trace (M : Coefs ℓ) (γ : Z →ₜ* GalQ) : Measurable fun ζ => (M.int M.f 0 (γ ζ) : ℝ) := by
  classical
  borelize ℤ_[ℓ]
  refine Measurable.comp (g := fun x : ℤ_[ℓ] => ((if h : ∃ a : ℤ, x = a then h.choose else 0 : ℤ) : ℝ)) (f := fun ζ => M.form 0 (γ ζ) ⬝ᵥ M.f)
    ((measurable_const (a := 0)).measurable_of_countable_ne ((countable_range Int.cast).mono fun x n => ?_)) (Continuous.measurable (by unfold Coefs.form; fun_prop))
  by_contra k; simp [eq_comm] at k; simp [k] at n

theorem trace_eq {σ} {a : ℤ} (h : M.form 0 σ ⬝ᵥ M.f = a) : M.int M.f 0 σ = a := by simp [Coefs.int, h]

theorem eventually_good (M : Coefs ℓ) : ∀ᶠ p : Nat.Primes in cofinite, M.Good p :=
  (Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ M.unramified.and (eventually_ne_atTop ℓ))).mono fun p h => ⟨p.2, h.2, h.1 p.2⟩

def translate (M : Coefs ℓ) (γ : Z →ₜ* GalQ) (z : Z) : Fin M.s → ℤ_[ℓ] := M.act (γ z) *ᵥ M.f

theorem form_translate (γ : Z →ₜ* GalQ) (ζ z) : M.form 0 (γ ζ) ⬝ᵥ translate M γ z = M.form 0 (γ (ζ * z)) ⬝ᵥ M.f := by
  simp [translate, Coefs.form, dotProduct_mulVec]

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

theorem ae_frobenius (T : Frobenius D Z) {p : Nat.Primes} (g : M.Good p) :
    ∀ᵐ v ∂placesOver D p, ∃ σ, IsFrobenius p σ ∧ M.act (T.galois (T.θ (p, v))) = M.act σ :=
  (T.isFrobenius p).mono fun _ ⟨σ, f, m⟩ => ⟨σ, f, by rw [← mul_inv_cancel_left σ (T.galois _), map_mul, g.unramified _ m, mul_one]⟩

variable (S : M.RecurrenceHypothesis r β Q)
include S

theorem card_roots (g : M.Good p) : ((Q p).aroots ℂ).card = r := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, (S.monic g).natDegree_map, S.natDegree g]

theorem norm_angle (g : M.Good p) {z} (m : z ∈ (Q p).aroots ℂ) : ‖z / ((p : ℝ) ^ β : ℝ)‖ = 1 := by
  have := rpow_pos_of_pos (Nat.cast_pos.2 g.prime.pos) β
  simp [S.norm_root g z m, abs_of_pos this, this.ne']

theorem angleSum_zero (g : M.Good p) : angleSum β Q p 0 = r := by simpa [angleSum] using card_roots S g

theorem abs_sum_le (g : M.Good p) {f : ℂ → ℝ} (h : ∀ z ∈ (Q p).aroots ℂ, |f z| ≤ ε) : |(((Q p).aroots ℂ).map f).sum| ≤ r * ε := by
  grw [Multiset.abs_sum_le_sum_abs, Multiset.map_map, Function.comp_def, Multiset.sum_le_card_nsmul _ ε (Multiset.forall_mem_map_iff.2 h), Multiset.card_map, card_roots S g, nsmul_eq_mul]

theorem abs_angleSum_le (g : M.Good p) (k) : |angleSum β Q p k| ≤ r :=
  (abs_sum_le S g fun z m => (Complex.abs_re_le_norm _).trans_eq (by rw [norm_pow, norm_angle S g m, one_pow])).trans_eq (mul_one _)

theorem exists_dense (g : M.Good p) (e : 0 < ε) : ∃ G, ∀ m, ∃ k ∈ Icc m (m + G), ∀ i, |angleSum β Q p (k + i) - angleSum β Q p i| ≤ ε := by
  have := S.pos
  let f (k : ℕ) (z : ((Q p).aroots ℂ).toFinset) : ℂ := (z / ((p : ℝ) ^ β : ℝ)) ^ k
  obtain ⟨_, sub, fin, net⟩ := Metric.finite_approx_of_totallyBounded ((isCompact_closedBall 0 1).totallyBounded.subset (s₁ := range f)
    (range_subset_iff.2 fun k => mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun z => by
      rw [norm_pow, norm_angle S g (Multiset.mem_toFinset.1 z.2), one_pow]))) (ε / r) (by positivity)
  obtain ⟨G, h⟩ := (fin.eventually_all.2 fun x m => (sub m).elim fun i e => (eventually_ge_atTop i).mono fun G l => (⟨i, l, e⟩ : ∃ i ≤ G, f i = x)).exists
  refine ⟨G, fun m => ?_⟩
  obtain ⟨_, k, near⟩ := mem_iUnion₂.1 (net ⟨m + G, rfl⟩)
  obtain ⟨j, l, rfl⟩ := h _ k
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
  refine ⟨m + k, by simp, fun i => ?_⟩
  rw [angleSum, angleSum, ← Multiset.sum_map_sub]
  refine (abs_sum_le S g (ε := ε / r) fun z mem => ?_).trans_eq (by field_simp)
  have n := norm_angle S g mem
  have d := (dist_le_pi_dist _ _ ⟨z, Multiset.mem_toFinset.2 mem⟩).trans (Metric.mem_ball.1 near).le
  simp only [f] at d
  generalize z / ((p : ℝ) ^ β : ℝ) = a at n d
  rw [dist_eq_norm, add_left_comm, pow_add, ← mul_sub_one] at d
  grw [← Complex.sub_re, Complex.abs_re_le_norm, pow_add, ← sub_one_mul]
  simpa [n] using d

theorem trace_pow (g : M.Good p) {σ} (f : IsFrobenius p σ) (k : ℕ) :
    M.form 0 (σ ^ k) ⬝ᵥ M.f = M.int M.f 0 (σ ^ k) ∧ M.int M.f 0 (σ ^ k) = exp (β * (k * log p)) * angleSum β Q p k := by
  obtain ⟨a, e, s⟩ := S.trace k g f
  rw [trace_eq e, ← Complex.intCast_re a, ← s, angleSum, ← Multiset.sum_map_mul_left]
  refine ⟨e, (map_multiset_sum Complex.reAddGroupHom _).trans ?_⟩
  rw [Multiset.map_map]; congr 2; ext z
  rw [div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_re, rpow_def_of_pos (Nat.cast_pos.2 g.prime.pos), ← exp_nat_mul, mul_rotate', mul_div_cancel₀ _ (exp_ne_zero _)]; rfl

variable (T : Frobenius D Z)

theorem ae_trace {p : Nat.Primes} (g : M.Good p) : ∀ᵐ v ∂placesOver D p, ∀ k : ℕ,
    M.form 0 (T.galois (T.θ (p, v) ^ k)) ⬝ᵥ M.f = M.int M.f 0 (T.galois (T.θ (p, v) ^ k)) ∧
      M.int M.f 0 (T.galois (T.θ (p, v) ^ k)) = exp (β * (k * log p)) * angleSum β Q p k :=
  (ae_frobenius T g).mono fun v ⟨σ, f, e⟩ k => by
    have : M.form 0 (T.galois (T.θ (p, v) ^ k)) = M.form 0 (σ ^ k) := by simp [Coefs.form, e]
    rw [trace_eq (this ▸ (trace_pow S g f k).1), this]; exact trace_pow S g f k

theorem ae_small : ∀ᶠ ξ in atTop, ∀ᵐ ω ∂weights D, log ω.1 - ξ ∈ Ioo 0 (1 / 2) →
    M.form 0 (T.galois (T.θ ω)) ⬝ᵥ M.f = M.int M.f 0 (T.galois (T.θ ω)) ∧ |(M.int M.f 0 (T.galois (T.θ ω)) : ℝ)| ≤ exp (β * ξ) * (exp |β| * r) := by
  filter_upwards [(eventually_good M).eventually_all.2 fun p _ => eventually_ge_atTop (log p)] with ξ h
  refine ae_weights.2 fun p => eventually_imp_distrib_left (p := log p - ξ ∈ Ioo 0 (1 / 2)).2 fun m => ?_
  have g : M.Good p := by_contra fun n => by linarith [h p n, m.1]
  filter_upwards [ae_trace S T g] with v t
  have t := t 1
  rw [pow_one, Nat.cast_one, one_mul] at t
  refine ⟨t.1, ?_⟩
  grw [t.2, abs_mul, abs_exp, abs_angleSum_le S g, ← mul_assoc, ← exp_add]
  gcongr; nlinarith [le_abs_self β, abs_nonneg β, m.1, m.2]

theorem ae_relation {p : Nat.Primes} (g : M.Good p) : ∀ᵐ v ∂placesOver D p, ∀ (z) (w₀ w₁ : ℤ) (a : ℕ → ℤ) (s : Finset ℕ),
    Q p ∣ monomial 1 w₁ - monomial 0 w₀ - ∑ m ∈ s, monomial m (a m) →
      w₁ • translate M T.galois (z * T.θ (p, v)) - w₀ • translate M T.galois z = ∑ m ∈ s, a m • translate M T.galois (z * T.θ (p, v) ^ m) := by
  filter_upwards [ae_frobenius T g] with v ⟨σ, f, e⟩ z w₀ w₁ a s d
  have := congrArg (fun A => (M.act (T.galois z) * A) *ᵥ M.f) (aeval_eq_zero_of_dvd_aeval_eq_zero d (S.kills g f))
  simp only [map_sub, map_sum, aeval_monomial, ← Algebra.smul_def] at this
  simpa only [translate, map_mul, map_pow, e, mul_sub, Finset.mul_sum, mul_smul_comm, sub_mulVec,
    sum_mulVec, smul_mulVec, pow_one, pow_zero, mul_one, mul_zero, zero_mulVec, sub_eq_zero] using this

end GaussianFoundations.SlidingFunctions.RecurrentFamily
end
end

-- SlidingFunctions/Recurrence/Shifts.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily
open GaussianFoundations.Flag hiding round
open GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Polynomial Matrix
open GaussianFoundations.Integers (PrimePlace placesOver)
variable {L : Lin} [World L] {ℓ r n : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  {T : Tower D Z} {c : Lead R} {M : Coefs ℓ} {β ε : ℝ} {Q : ℕ → ℤ[X]} {a : Controls ℓ → ℝ} {e e' : Controls ℓ → Fin M.s → ℤ_[ℓ]}

section
variable (R) (n : ℕ) (v : L.Place) (d : ℝ) (Y : L.SubspaceFlag)

def moved (e : Controls ℓ → Fin M.s → ℤ_[ℓ]) : ℝ := rampDist v d (R.gate (push 0 n e) • Y) Y

theorem moved_sub (f : Finitary e) (f' : Finitary e') : moved R n v d Y (e - e') = rampDist v d (R.gate (push 0 n e) • Y) (R.gate (push 0 n e') • Y) := by
  rw [moved, ← rampDist_aut v d (R.gate (push 0 n e')), ← mul_smul, ← map_mul, ← push_add (e' := e - e') f' ((f.pair f').map fun x => x.1 - x.2), add_sub_cancel]

theorem moved_sum {e : ℕ → Controls ℓ → Fin M.s → ℤ_[ℓ]} (f : Finitary fun x m => e m x) (s : Finset ℕ) :
    moved R n v d Y (fun x => ∑ m ∈ s, e m x) ≤ ∑ m ∈ s, moved R n v d Y (e m) := by
  induction s using Finset.cons_induction with
  | empty => simp [moved, ← Pi.zero_def]
  | cons m s o i =>
    have := moved_sub R n v d Y (f.map (∑ i ∈ s.cons m o, · i)) (f.map (∑ i ∈ s, · i))
    exact (rampDist_triangle ..).trans ((add_le_add this.ge i).trans_eq (by simp only [Finset.sum_cons, Pi.sub_def (_ : Controls ℓ → _), add_sub_cancel_right]))

end

variable (T M) in
def shift (a : Controls ℓ → ℝ) (z ζ : Z) (x : Controls ℓ) : ℝ := a x * M.int M.f 0 (T.galois (ζ * z))

theorem realShift (f : Finitary a) (z) : RealShift (shift T M a z) := .mul f ((measurable_trace M T.galois).comp (measurable_mul_const z))

@[simp] theorem shift_zero (z) : shift T M 0 z = 0 := by ext; simp [shift]
theorem shift_real (ξ) : shift T M a (Z.real ξ) = shift T M a 1 := by ext; simp [shift, Box.map_real]

structure Family (T : Tower D Z) (c : Lead R) (M : Coefs ℓ) where
  B : Frame M
  N : ℕ
  pos : 0 < N
  u : Controls ℓ → ℝ
  finitary : Finitary u
  le_one (x) : |u x| ≤ 1
  crosses : ∀ ε > 0, ∃ h > 0, ∀ᶠ n in atTop, ∀ t z, High n (Z.pos z) → ∀ p : Nat.Primes, M.Good p → ∀ k : ℕ,
    ∫ v, rampDist v (D.thick h (Z.pos z - t) (p, v)) (T.box c B N n 0 t z) (T.box c B N n 0 t (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ ε

namespace Family
variable (F : Family T c M)

abbrev X (n : ℕ) (t : ℝ) (z : Z) : L.SubspaceFlag := T.box c F.B F.N n 0 t z

abbrev A (β : ℝ) (n : ℕ) (t : ℝ) (z : Z) : L.SubspaceFlag := T.box c F.B F.N n (shift T M (F.u · / exp (β * Z.pos z)) z) t z

theorem real (a : ℝ) (z) : RealShift (shift T M (F.u · / a) z) := realShift (F.finitary.map (· / a)) z

def elt (β : ℝ) (n : ℕ) (z : Z) (x : Controls ℓ) : Fin M.s → ℤ_[ℓ] := round (ℓ ^ n * F.u x / exp (β * Z.pos z)) • translate M T.galois z

theorem elt_finitary (β n z) : Finitary (F.elt β n z) := F.finitary.of_factors fun _ _ e => by simp [elt, e]

theorem ample : ∀ᶠ ξ in atTop, F.N + M.slack ≤ level ξ := tendsto_level.eventually_ge_atTop _

variable [Averaging L]

theorem on_box (l : F.N + M.slack ≤ n) {δ S} (h : RealShift δ) (t z) (d : ∀ ζ, DependsOn (δ ζ) S) :
    (T.box c F.B F.N n δ t z).In (On (R.site '' (block 0 M.s 0 n ∪ .inr '' S)) ·) :=
  T.on_avg (T.marked_main c F.B F.pos l h) t z fun ζ => (c.on_mark _ _ _ (dependsOn_map (d ζ) _)).smul (isLat_class _) _

theorem exists_shift (l : F.N + M.slack ≤ n) (f : Finitary e) : ∃ δ, RealShift δ ∧ ∀ t z, R.gate (push 0 n e) • F.X n t z = T.box c F.B F.N n δ t z := by
  refine ⟨fun ζ x => (residue n (M.form 0 (T.galois ζ)) ⬝ᵥ residue n (e x)).val / (ℓ ^ n : ℕ), .of_finitary (fun x => ?_) (f.of_factors fun _ _ e => by simp [e]),
    fun t z => (T.push_box c F.B F.pos l .zero f t z).trans ?_⟩
  · exact ((continuous_of_discreteTopology (f := fun b => ((b ⬝ᵥ residue n (e x)).val / (ℓ ^ n : ℕ) : ℝ))).comp
      ((M.continuous_residue_form n 0).comp T.galois.continuous)).measurable
  simp only [residue_dot, fracPow_apply, ZMod.toAddCircle_apply, Pi.zero_apply, QuotientAddGroup.mk_zero, zero_add]; rfl

theorem A_mul (l : F.B.a ≤ n) {u : Z} (m : T.galois u ∈ M.level n) (t ξ) : F.A β n t (Z.real ξ * u) = F.A β n t (Z.real (ξ + Z.pos u)) := by
  simp only [A, Tower.box, Frobenius.avg, Z.pos_mul, Z.pos_real, Tower.main, Tower.natural, shift, inv_mul_cancel_right]
  congr! 3 with ω
  · rw [Frame.strength, Frame.strength]; congr 1; simp [Box.map_real, ← mul_assoc, Subgroup.mul_mem_cancel_right _ (inv_mem (M.antitone_level l m))]; grind
  · exact c.mark_congr (by simpa [Box.map_real] using M.residue_form_mul (inv_mem m) 0 _)

variable (S : M.RecurrenceHypothesis r β Q)
include S

theorem near_push : ∃ K ≥ 0, ∀ᶠ ξ in atTop, ∀ n ≥ F.N + M.slack, ∀ t z, Z.pos z = ξ → ∀ {a a' : Controls ℓ → ℝ} {w : Controls ℓ → ℤ} {η : ℝ},
    Finitary a → Finitary a' → Finitary w → (∀ x, |a x + w x / ℓ ^ n - a' x| * exp (β * ξ) ≤ η) →
      d2 (R.gate (push 0 n (w · • translate M T.galois z)) • T.box c F.B F.N n (shift T M a z) t z) (T.box c F.B F.N n (shift T M a' z) t z) ≤
        K * η ^ (3⁻¹ : ℝ) := by
  have := F.B.top_pos; have := c.C_pos
  refine ⟨8 * F.B.top * (c.C * (ℓ ^ F.N * (exp |β| * r)) ^ (3⁻¹ : ℝ)), by positivity,
    (ae_small S T.toFrobenius).mono fun ξ small n l t z pos a a' w η f f' g h => ?_⟩
  have p : 0 ≤ η := le_trans (by positivity) (h 0)
  refine (T.d2_push_box_le c F.B F.pos l (realShift f z) (realShift f' z) (g.map (· • translate M T.galois z)) t z (η := (exp |β| * r) * η) (by positivity) ?_).trans_eq
    (by rw [← mul_assoc _ _ η, mul_rpow (by positivity) p]; ring)
  filter_upwards [small] with ω s ζ m x
  obtain ⟨e, s⟩ := s (by simpa only [ζ, T.pos_θ_mul_inv, pos] using m)
  simp only [ζ, shift, dotProduct_smul, form_translate, inv_mul_cancel_right, e]
  rw [zsmul_eq_mul, ← Int.cast_mul, fracPow_intCast, ← AddCircle.coe_add, dist_eq_norm, ← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  grw [← h x, mul_comm (exp |β| * r), mul_assoc, ← s, ← abs_mul, norm_eq_abs]
  push_cast; ring_nf; rfl

theorem near_A (P : ℝ) (e : 0 < ε) : ∀ᶠ ξ in atTop, ∀ t z, Z.pos z = ξ + P →
    d2 (R.gate (push 0 (level ξ) (F.elt β (level ξ) z)) • F.X (level ξ) t z) (F.A β (level ξ) t z) ≤ ε := by
  obtain ⟨K, -, h⟩ := F.near_push S
  filter_upwards [(tendsto_atTop_add_const_right _ P tendsto_id).eventually h, F.ample,
    ((((tendsto_exp_div_pow_level ℓ β).mul_const (exp (β * P))).rpow_const (p := 3⁻¹) (by simp)).const_mul K).eventually_le_const (u := ε) (by simpa)] with ξ h l s t z pos
  have := hℓ.out.pos
  refine le_trans ?_ s
  rw [X, ← shift_zero (T := T) (M := M) z]
  refine h _ l t z pos (.const 0) (F.finitary.map (· / _)) (F.finitary.of_factors fun _ _ e => by simp [e]) fun x => ?_
  calc _ = |ℓ ^ level ξ * F.u x / exp (β * Z.pos z) - round (ℓ ^ level ξ * F.u x / exp (β * Z.pos z))| / |(ℓ : ℝ) ^ level ξ| * exp (β * (ξ + P)) := by
        rw [← abs_div, abs_sub_comm]; congr 2; rw [Pi.zero_apply, zero_add]; field_simp
    _ ≤ _ := by grw [(abs_sub_round _).trans (half_le_self zero_le_one), abs_of_pos (by positivity), mul_add, exp_add]; apply le_of_eq; ring

theorem continuous_A (e : 0 < ε) : ∃ δ > 0, ∃ ξ₀, ∀ n ≥ F.N + M.slack, ∀ t, ∀ ξ ≥ ξ₀, ∀ ξ' ≥ ξ₀, dist ξ ξ' < δ → d2 (F.A β n t (Z.real ξ)) (F.A β n t (Z.real ξ')) ≤ ε := by
  obtain ⟨K, -, h⟩ := F.near_push S
  obtain ⟨C, -, lip⟩ := T.lipschitz_avg
  obtain ⟨δ, d, small⟩ := Metric.eventually_nhds_iff.1 ((Continuous.tendsto' (f := fun x => 20 * F.B.top * x + K * |exp (β * x) - 1| ^ (3⁻¹ : ℝ))
    (by fun_prop (disch := simp)) 0 0 (by simp)).eventually_le_const (half_pos e))
  obtain ⟨ξ₀, h⟩ := eventually_atTop.1 (h.and (((tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_div_const four_pos)).const_mul
    (4 * F.B.top * C)).eventually_le_const (u := ε / 2) (by simpa)))
  refine ⟨δ, d, ξ₀, fun n l t ξ k ξ' k' near => ?_⟩
  wlog le : ξ ≤ ξ' generalizing ξ ξ'
  · exact (d2_comm ..).trans_le (this _ k' _ k (dist_comm ξ _ ▸ near) (le_of_not_ge le))
  obtain ⟨x, p, rfl⟩ := exists_nonneg_add_of_le le
  have a := lip _ F.B.top 0 {0, 1 / 2} (T.marked_main c F.B F.pos l (F.real (exp (β * ξ)) 1)) (fun ζ => (T.norm_main_le ..).trans (F.B.strength_le ..)) (by simp)
    (fun ζ x p k => by
      rw [Tower.main, F.B.strength_mul _ (by rw [Box.map_real]; exact one_mem _) (by clear * - k p; simp [Z.pos_mul] at k ⊢; grind)]
      simp [Tower.main, Tower.natural, shift, Box.map_real]) t (Z.real ξ) x p
  have b := (h _ k').1 n l t _ (Z.pos_real _) (η := |exp (β * x) - 1|) (F.finitary.map (· / exp (β * ξ))) (F.finitary.map (· / exp (β * (ξ + x)))) (.const 0) fun y => by
    grw [← mul_one |exp (β * x) - 1|, ← abs_exp (β * (ξ + x)), ← abs_mul, abs_exp]
    exact le_of_eq_of_le (by rw [← abs_mul, mul_add, exp_add, Int.cast_zero, zero_div]; congr 1; field_simp; ring) (mul_le_mul_of_nonneg_left (F.le_one y) (abs_nonneg _))
  have s := @small x (by simpa using near)
  have s' := (h _ k).2
  grw [T.total_main_le c F.B F.pos l (F.real ..), ← Z.real_add, Finset.card_pair (by simp)] at a
  simp only [A, shift_real, Z.pos_real, zero_smul, ← Pi.zero_def, push_zero, map_one, one_smul, Function.comp, add_zero, Nat.cast_ofNat] at a b s' ⊢
  exact (d2_triangle _ _ _).trans ((add_le_add a b).trans (by linarith))

end Family
end GaussianFoundations.SlidingFunctions.RecurrentFamily
end
end

-- SlidingFunctions/Recurrence/ApproximateReturns.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily.Family
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Real Polynomial Finset
open GaussianFoundations.Integers (PrimePlace placesOver prime_pos)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  {T : Tower D Z} {c : Lead R} {M : Coefs ℓ} {β ε : ℝ} {Q : ℕ → ℤ[X]} (F : Family T c M)

theorem ladder [Ladder T c M] (e : 0 < ε) {h : ℝ} (q : 0 < h) : ∀ᶠ j in atTop, ∀ p : Nat.Primes, M.Good p → ∀ᶠ ξ in atTop, ∀ t,
    WithError D p ε fun v η => 0 ≤ η ∧ ∀ a ≥ exp (ξ - t) * h * D.ord p v, ∀ {δ δ'}, RealShift δ → RealShift δ' → ∀ z z', Z.pos z = ξ →
      Z.pos z' = ξ ∨ Z.pos z' = ξ + log p →
        let d (n) := rampDist v a (T.box c F.B F.N n δ t z) (T.box c F.B F.N n δ' t z')
        d j ≤ d (level ξ) + η ∧ (z = z' → d (level ξ) ≤ d j + η) := by
  obtain ⟨τ, tiny, k⟩ := Ladder.prime (T := T) (c := c) (M := M) F.B.top 1
  filter_upwards [k, tiny.eventually_le e, eventually_ge_atTop (10 * F.N), eventually_gt_atTop 0,
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const q] with j k small l pos inv p g
  filter_upwards [tendsto_level.eventually_ge_atTop j, high_level, eventually_ge_atTop (2 * log p)] with ξ le high two t
  refine Boxes.withError_mono (k F.N F.pos l _ le t ξ p g high two) small (.of_forall fun v η k => ⟨?_, fun a deep δ δ' s s' z z' e e' => ?_⟩)
  · simpa using (k _ le_rfl _ _ (F.B.fits_style T.galois pos) (F.B.fits_style T.galois pos) (Z.real ξ) (Z.real ξ) (by simp) (by simp)).1
  have := Places.order_nonneg (D.div p) v
  simpa only [Tower.narrow, T.marks_shifted] using k a (by grw [deep, div_eq_mul_inv, pow_one, inv]) _ _ (F.B.fits_shifted T.galois s pos)
    (F.B.fits_shifted T.galois s' pos) z z' (.inl e) e'

variable [Averaging L] (S : M.RecurrenceHypothesis r β Q)

theorem integrable_dist {n} (l : F.N + M.slack ≤ n) (h ξ t z) (p : Nat.Primes) (k : ℕ) :
    Integrable (fun v => rampDist v (D.thick h ξ (p, v)) (F.X n t z) (F.X n t (z * T.θ (p, v) ^ k))) (placesOver D p) :=
  have := T.marked_main c F.B F.pos l .zero
  ((BddFlags.const (F.X n t z)).rampDist
    (T.bddFlags_avg this (measurable_const (a := t)) ((measurable_const (a := z)).mul ((T.measurable_θ.comp (measurable_prodMk_left (x := p))).pow_const k)))
    measurable_id' (measurable_thick_comp (D := D) (measurable_const (a := h)) (measurable_const (a := ξ)) (measurable_prodMk_left (x := p)))).integrable

include S

theorem rampDist_A_le (P : ℝ) (e : 0 < ε) : ∀ᶠ ξ in atTop, ∀ t z z' v d, Z.pos z' = ξ + P →
    rampDist v d (R.gate (push 0 (level ξ) (F.elt β (level ξ) z')) • F.X (level ξ) t z) (F.A β (level ξ) t z') ≤
      rampDist v d (F.X (level ξ) t z) (F.X (level ξ) t z') + ε :=
  (F.near_A S P e).mono fun _ h t _ z' _ _ p => (rampDist_triangle ..).trans (add_le_add (rampDist_aut ..).le ((rampDist_le_l2Dist ..).trans (h t z' p)))

theorem moved_le : ∃ K ≥ 0, ∀ᶠ ξ in atTop, ∀ n ≥ F.N + M.slack, ∀ t z z' v d, Z.pos z' = ξ → ∀ {w : Controls ℓ → ℤ} {η : ℝ}, Finitary w →
    (∀ x, |(w x : ℝ)| / ℓ ^ n * exp (β * ξ) ≤ η) →
      moved R n v d (F.X n t z) (w · • translate M T.galois z') ≤ 2 * rampDist v d (F.X n t z) (F.X n t z') + K * η ^ (3⁻¹ : ℝ) := by
  refine (F.near_push S).imp fun K h => ⟨h.1, h.2.mono fun ξ h n l t z z' v d p w η f k => ?_⟩
  have := (rampDist_le_l2Dist v d ..).trans (h n l t z' p (a := 0) (a' := 0) (η := η) (.const 0) (.const 0) f (by simpa [abs_div]))
  rw [shift_zero] at this
  exact (rampDist_triangle ..).trans ((add_le_add (rampDist_aut ..).le ((rampDist_triangle ..).trans (add_le_add this (rampDist_comm ..).le))).trans_eq (by ring))

theorem exists_near_recurrence_high (e : 0 < ε) : ∃ h > 0, ∃ δ > 0, ∀ p : Nat.Primes, M.Good p → (∀ z ∈ (Q p).aroots ℂ, dist (z / ((p : ℝ) ^ β : ℝ)) 1 < δ) →
    ∀ᶠ ξ in atTop, ∀ t z, Z.pos z = ξ → WithError D p ε fun v η =>
      rampDist v (D.thick h (ξ - t) (p, v)) (F.A β (level ξ) t z) (F.A β (level ξ) t (z * T.θ (p, v))) ≤ η := by
  replace e : 0 < ε / 4 := by positivity
  obtain ⟨C, C₀, mov⟩ := F.moved_le S
  obtain ⟨ε', e', small⟩ := exists_pos_mul_lt e C
  obtain ⟨K, δ, d, poly⟩ := exists_return r e'
  obtain ⟨τ, τ₀, few⟩ := exists_pos_mul_lt e (1 + 2 * K)
  obtain ⟨h, h₀, cross⟩ := F.crosses τ τ₀
  refine ⟨h, h₀, δ, d, fun p g near => ?_⟩
  obtain ⟨b, B, sum, H⟩ := poly (Q p) _ (S.monic g) (S.natDegree g) (rpow_pos_of_pos (prime_pos p) β) near
  choose a le dvd using H
  have lim := tendsto_finsetSum (range K) fun m _ =>
    (((tendsto_exp_div_pow_level ℓ β).mul_const (B m * exp (β * (m * log p)))).const_add |b m|).rpow_const (p := 3⁻¹) (by simp)
  filter_upwards [lim.eventually_le_const (u := ε') (by simpa), tendsto_level.eventually cross, high_level, F.ample, F.near_A S 0 e, F.rampDist_A_le S (log p) e,
    (range K).eventually_all.2 fun m _ => (tendsto_atTop_add_const_right _ (m * log p) tendsto_id).eventually mov] with ξ lim cross high l zero one mov t z pos
  subst pos
  have i := F.integrable_dist l h (Z.pos z - t) t z p
  have j := (integrable_finsetSum (range K) fun m _ => i m).const_mul 2
  refine ⟨_, ((i 1).add j).add (integrable_const (3 * (ε / 4))), ?_, (ae_relation S T.toFrobenius g).mono fun v rel => ?_⟩
  · rw [integral_add' ((i 1).add j) (integrable_const _), integral_add' (i 1) j, integral_const_mul, integral_finsetSum _ fun m _ => i m]
    grw [cross t z high p g 1, sum_le_sum fun m _ => cross t z high p g m]; simp; linarith
  set n := level (Z.pos z)
  let x (y) := ℓ ^ n * F.u y / exp (β * Z.pos z)
  have eq : F.elt β n (z * T.θ (p, v)) - F.elt β n z = fun y => ∑ m ∈ range K, a (x y) m • translate M T.galois (z * T.θ (p, v) ^ m) := funext fun y => by
    rw [← rel z _ _ _ _ (dvd (x y))]
    simp only [Pi.sub_apply, elt, x, Z.pos_mul, T.pos_θ, add_mul, exp_add, div_div, rpow_def_of_pos (prime_pos p), mul_comm β]
  have key := (moved_sum R n v (D.thick h (Z.pos z - t) (p, v)) (F.X n t z) (F.finitary.of_factors fun _ _ e => by simp only [x, e]) (range K)
    (e := fun m y => a (x y) m • translate M T.galois (z * T.θ (p, v) ^ m))).trans <| sum_le_sum fun m k =>
      mov m k n l t z _ v _ (by simp [T.pos_θ]) (η := |b m| + exp (β * Z.pos z) / ℓ ^ n * (B m * exp (β * (m * log p))))
        (F.finitary.of_factors fun _ _ e => by simp only [x, e]) fun y => by
          have := hℓ.out.pos
          grw [sub_le_iff_le_add'.1 ((abs_sub_abs_le_abs_sub ..).trans (le (x y) m)), rpow_def_of_pos (prime_pos p), ← exp_nat_mul, ← mul_rotate' β]
          simp only [x, abs_div, abs_mul, abs_exp, abs_pow, Nat.abs_cast, id, mul_add, exp_add]
          grw [F.le_one]; apply le_of_eq; field_simp
  grw [← eq, moved_sub _ _ _ _ _ (F.elt_finitary ..) (F.elt_finitary ..), sum_add_distrib, ← mul_sum, ← mul_sum, lim, rampDist_comm] at key
  refine (rampDist_triangle ..).trans ((add_le_add ((rampDist_le_l2Dist ..).trans ((d2_comm ..).trans_le (zero t z (by simp))))
    ((rampDist_triangle ..).trans (add_le_add key (one t z _ v _ (by simp [T.pos_θ]))))).trans ?_)
  simp only [Pi.add_apply, pow_one]; linarith

theorem exists_near_recurrence [Ladder T c M] (e : 0 < ε) : ∃ h > 0, ∃ δ > 0, ∀ᶠ j in atTop, ∀ p : Nat.Primes, M.Good p →
    (∀ z ∈ (Q p).aroots ℂ, dist (z / ((p : ℝ) ^ β : ℝ)) 1 < δ) → ∀ᶠ ξ in atTop, ∀ t z, Z.pos z = ξ → WithError D p ε fun v η =>
      rampDist v (D.thick h (ξ - t) (p, v)) (F.A β j t z) (F.A β j t (z * T.θ (p, v))) ≤ η := by
  obtain ⟨h, h₀, δ, d, H⟩ := F.exists_near_recurrence_high S (half_pos e)
  refine ⟨h, h₀, δ, d, (F.ladder (half_pos e) (mul_pos h₀ (log_pos one_lt_two))).mono fun j k p g near => ?_⟩
  filter_upwards [H p g near, k p g] with ξ H k t z pos
  refine Boxes.withError_add (H t z pos) (k t) (add_halves ε).le fun v x y a b => ?_
  have := Places.order_nonneg (D.div p) v
  have : (2 : ℝ) ≤ p := mod_cast p.2.two_le
  exact (b.2 _ (by rw [PrimeDivisors.thick, mul_comm (exp _)]; gcongr) (F.real ..) (F.real ..) z _ pos (by simp [pos, T.pos_θ])).1.trans (add_le_add a le_rfl)

end GaussianFoundations.SlidingFunctions.RecurrentFamily.Family
end
end

-- SlidingFunctions/Recurrence/ReturnsAndTraces.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.RecurrentFamily.Family
end GaussianFoundations.SlidingFunctions.RecurrentFamily.Family
section
open GaussianFoundations GaussianFoundations.SlidingFunctions GaussianFoundations.SlidingFunctions.RecurrentFamily GaussianFoundations.SlidingFunctions.RecurrentFamily.Family
open GaussianFoundations.Flag hiding round
open GaussianFoundations.Motives Filter Topology MeasureTheory Real Polynomial Set Matrix
open GaussianFoundations.Integers (PrimePlace placesOver log_prime_pos tendsto_log_prime)
variable {L : Lin} [World L] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  {T : Tower D Z} {c : Lead R} {M : Coefs ℓ} {β ε : ℝ} {Q : ℕ → ℤ[X]} (F : Family T c M)

structure GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.Sees (a₀ a₁ : ℝ) : Prop where
  contains : ∀ᶠ n in atTop, ∀ (t) (p : Nat.Primes) (k : ℕ), M.Good p → High n (k * log p - 2) → ∀ᵐ v ∂placesOver D p, ∀ᶠ a in 𝓝[>] 0,
    3 / 4 ≤ response v a (F.X n t (Z.real (k * log p - 1))) (T.natural c M F.N n 0 0 (T.θ (p, v) ^ k))
  hides : ∀ n ≥ F.N + M.slack, ∀ t z v d σ a, |a| ∈ Icc a₀ a₁ → response v d (F.X n t z) (c.mark F.N n (M.form 0 σ) fun x => ↑(a * F.u x)) < 1 / 4

def GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.Fixes (β t ξ : ℝ) (ω : PrimePlace L) (d : ℝ) : Prop :=
  moved R (level ξ) ω.2 d (F.X (level ξ) t (Z.real ξ)) (F.elt β (level ξ) (Z.real ξ * T.θ ω) - F.elt β (level ξ) (Z.real ξ)) ≤ 1 / 4

theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.tendsto_power (p : Nat.Primes) : Tendsto (fun k : ℕ => k * log p - 1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (log_prime_pos p))

variable [Averaging L] (S : M.RecurrenceHypothesis r β Q)
include S

theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.small_of_fixes (s : F.Sees (exp β * ε) (exp β * (r + r))) {p : Nat.Primes} (g : M.Good p) : ∀ᶠ k : ℕ in atTop, ∀ t, ∀ᵐ v ∂placesOver D p,
    ∀ d > 0, F.Fixes β t (k * log p - 1) (p, v) d → |angleSum β Q p (k + 1) - angleSum β Q p k| < ε := by
  have := F.B.top_pos; have := hℓ.out.pos
  obtain ⟨η, q, near⟩ := c.exists_d2_mark_le F.N (ε := 1 / 4 / (8 * F.B.top)) (by positivity)
  filter_upwards [(tendsto_power p).eventually ((tendsto_level.eventually s.contains).and (high_level_sub.and (F.ample.and
    (((tendsto_exp_div_pow_level ℓ β).mul_const (exp β * (exp (β * log p) + 1) * r)).eventually_le_const (u := η) (by simpa)))))] with k ⟨max, high, l, fine⟩ t
  filter_upwards [max t p k g (le_of_le_of_eq high (by ring)), ae_trace S T.toFrobenius g] with v max tr d pos fix
  have hk : k * log p = k * log p - 1 + 1 := by ring
  generalize k * log p - 1 = ξ at *
  unfold Fixes at fix
  generalize level ξ = n at *
  obtain ⟨a, max, m⟩ := (max.and (Ioo_mem_nhdsGT pos)).exists
  by_contra! big
  have hide := s.hides n l t (Z.real ξ) v a (T.galois (T.θ (p, v) ^ k)) (exp β * (angleSum β Q p (k + 1) - angleSum β Q p k)) (by
    rw [abs_mul, abs_exp]; exact ⟨by gcongr, by grw [abs_sub, abs_angleSum_le S g, abs_angleSum_le S g]⟩)
  refine max.not_gt ((BesselInequality.response_le_moved v a (R.gate (push 0 n (F.elt β n (Z.real ξ * T.θ (p, v)) - F.elt β n (Z.real ξ)))) ..).trans_lt ?_)
  grw [mul_le_mul ((rampDist_mono v _ _ m.1 m.2.le).trans fix) (T.norm_natural_le ..) (Flag.norm_nonneg _) (by simp),
    T.push_natural c (F.finitary.of_factors fun _ _ e => by simp [elt, e])]
  refine (add_lt_add_left ((sub_le_iff_le_add.1 (le_of_abs_le (abs_rampPairing_sub_right ..))).trans_lt (add_lt_add_of_le_of_lt
    (mul_le_mul (T.norm_box_le c F.B F.pos l .zero ..) (near (M.ample F.pos l ..) (F.finitary.of_factors fun _ _ e => by simp [elt, e])
      (F.finitary.of_factors fun _ _ e => by simp [e]) fun x => ?_) (d2_nonneg ..) (by positivity)) hide)) _).trans_eq (by field_simp; norm_num)
  simp only [Pi.sub_apply, elt, dotProduct_sub, dotProduct_smul, form_translate, map_mul, Box.map_real, one_mul, mul_one, Pi.zero_apply]
  rw [← map_mul, ← pow_succ, (tr _).1, (tr _).1, zsmul_eq_mul, zsmul_eq_mul, ← Int.cast_mul, ← Int.cast_mul, ← Int.cast_sub, fracPow_intCast, ← AddCircle.coe_add,
    dist_eq_norm, ← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans (le_trans ?_ fine)
  have round (y : ℝ) : ∃ e, |e| ≤ 1 ∧ round y = y - e := ⟨_, (abs_sub_round y).trans (half_le_self zero_le_one), by simp⟩
  choose e le round using round
  simp only [Int.cast_sub, Int.cast_mul, fun k => (tr k).2, round, Nat.cast_succ, add_one_mul, hk, Z.pos_mul, Z.pos_real, T.pos_θ, mul_add β, exp_add, mul_one]
  calc _ = |exp (β * ξ) / ℓ ^ n * exp β * (e (ℓ ^ n * F.u x / exp (β * ξ)) * angleSum β Q p k -
        exp (β * log p) * e (ℓ ^ n * F.u x / (exp (β * ξ) * exp (β * log p))) * angleSum β Q p (k + 1))| := by rw [norm_eq_abs]; congr 1; field_simp; ring
    _ ≤ _ := by
      grw [abs_mul, abs_of_pos (by positivity), abs_sub, abs_mul, abs_mul, abs_mul, le, le, abs_angleSum_le S g, abs_angleSum_le S g, abs_exp]; apply le_of_eq; ring

variable [Ladder T c M]

theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.fixes_of_close : ∀ᶠ j in atTop, ∀ᶠ p : Nat.Primes in cofinite, ∀ᶠ ξ in atTop, ∀ t, placesOver D p {v | ¬(
    rampDist v (exp (ξ - t) * 2⁻¹ * D.ord p v) (F.A β j t (Z.real ξ)) (F.A β j t (Z.real ξ * T.θ (p, v))) < 1 / 8 →
      F.Fixes β t ξ (p, v) (exp (ξ - t) * 2⁻¹ * D.ord p v))} ≤ .ofReal 2⁻¹ := by
  obtain ⟨h, q, cross⟩ := F.crosses (1 / 64) (by simp)
  filter_upwards [F.ladder (ε := 1 / 128) (by simp) (h := 2⁻¹) (by simp)] with j lad
  filter_upwards [eventually_good M, (tendsto_log_prime.const_mul_atTop q).eventually_ge_atTop 2⁻¹] with p g deep
  filter_upwards [lad p g, tendsto_level.eventually cross, high_level, F.ample, F.near_A S 0 (ε := 1 / 32) (by simp),
    F.rampDist_A_le S (log p) (ε := 1 / 32) (by simp)] with ξ lad cross high l zero one t
  obtain ⟨η, i, mean, lad⟩ := lad t
  have i' := F.integrable_dist l h (ξ - t) t (Z.real ξ) p 1
  have cross := cross t (Z.real ξ) (by simpa) p g 1
  rw [Z.pos_real] at cross
  refine Arms.markov (ε := 1 / 16) (i'.add (i.const_mul 2)) (by simp) (by rw [integral_add' i' (i.const_mul 2), integral_const_mul]; linarith) ?_
  filter_upwards [lad, ae_ord_pos D p] with v ⟨nonneg, lad⟩ o
  refine ⟨add_nonneg (rampDist_nonneg ..) (by positivity), fun small close => ?_⟩
  obtain ⟨δ, s, e⟩ := F.exists_shift l (F.elt_finitary β (level ξ) (Z.real ξ * T.θ (p, v)))
  have one := (one t (Z.real ξ) (Z.real ξ * T.θ (p, v)) v (exp (ξ - t) * 2⁻¹ * D.ord p v) (by simp [T.pos_θ])).trans
    (add_le_add_left (rampDist_mono v (b := D.thick h (ξ - t) (p, v)) _ _ (by positivity) (by grw [PrimeDivisors.thick, deep, mul_comm (exp _)])) _)
  have down := (lad _ le_rfl s (F.real (exp (β * Z.pos (Z.real ξ * T.θ (p, v)))) (Z.real ξ * T.θ (p, v))) (Z.real ξ) (Z.real ξ * T.θ (p, v)) (by simp) (by simp [T.pos_θ])).1
  have up := (lad _ le_rfl s (F.real (exp (β * Z.pos (Z.real ξ))) (Z.real ξ)) (Z.real ξ) (Z.real ξ) (by simp) (by simp)).2 rfl
  simp only [← e, Pi.add_apply, pow_one] at up down small
  rw [Fixes, moved_sub _ _ _ _ _ (F.elt_finitary ..) (F.elt_finitary ..)]
  rw [rampDist_comm] at close
  refine (rampDist_triangle ..).trans ((add_le_add up ((rampDist_le_l2Dist ..).trans ((d2_comm ..).trans_le (zero t _ (by simp))))).trans ?_)
  linarith [(rampDist_triangle ..).trans (add_le_add down close.le)]

theorem GaussianFoundations.SlidingFunctions.RecurrentFamily.Family.visible (s : F.Sees (exp β * ε) (exp β * (r + r))) : ∀ᶠ j in atTop, ∀ᶠ p : Nat.Primes in cofinite,
    (∀ᵐ v ∂placesOver D p, T.galois (T.θ (p, v)) ∈ M.level j) → ∀ᶠ k : ℕ in atTop, ∀ t, ∀ Δ ≥ exp (k * log p - 1 - t) * 2⁻¹,
      2⁻¹ < (placesOver D p).real {v | rampDist v (Δ * D.ord p v) (F.A β j t (Z.real (k * log p - 1))) (F.A β j t (Z.real (k * log p - 1 + log p))) < 1 / 8} →
        |angleSum β Q p (k + 1) - angleSum β Q p k| < ε := by
  filter_upwards [F.fixes_of_close S, eventually_ge_atTop F.B.a] with j h l
  filter_upwards [h, eventually_good M] with p h g split
  filter_upwards [(tendsto_power p).eventually h, F.small_of_fixes S s g] with k h small t Δ deep often
  refine by_contra fun n => often.not_ge (ENNReal.toReal_le_of_le_ofReal (by simp) (le_trans (measure_mono_ae ?_) (h t)))
  filter_upwards [split, small t, ae_ord_pos D p] with v m small o (close : _ < _) fix
  rw [F.A_mul l m, T.pos_θ] at fix
  exact n (small _ (by positivity) (fix ((rampDist_mono v _ _ (by positivity) (by grw [deep])).trans_lt close)))

end
end
end

-- SlidingFunctions/Values/BackgroundMarking/Averages.lean
section
noncomputable section
namespace GaussianFoundations.SlidingFunctions.Cells.Build.BackgroundData
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window weight_pos)
open Rules (IsOpenProfile mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z Y : Flow} {C : FullCurve D Y} {w : ℕ} (T : Tower D Z)
  (q : Onto Z Y) (P : BackgroundData C.toCurve w)

def marking (ζ : Z) : L.SubspaceFlag := P.m (q ζ)⁻¹

theorem norm_marking (ζ) : ‖P.marking q ζ‖ ≤ P.β := sqrt_le_iff.2 ⟨P.β_pos.le, (integral_mono_ae (Flag.integrable_sq _) (integrable_const (P.β ^ 2))
  (Eventually.mono (P.isMark_m _).1 fun _ k => sq_le_sq' k.1 k.2)).trans (by simp)⟩

theorem support_marking {ζ} (h : P.marking q ζ ≠ 0) : |Z.pos ζ| ≤ P.ρ := by
  simpa [q.pos_hom] using abs_le.2 (region_subset (by linarith [P.scales.1]) (P.pos_of_ne h))

theorem marked : Marked (P.marking q) :=
  ⟨⟨(P.m.map Sq.mk).stronglyMeasurable.comp_measurable q.measurePreserving.measurable.inv, _, P.norm_marking q⟩, _, fun _ => P.support_marking q⟩

theorem total_le (z) : T.total (‖P.marking q ·‖) z ≤ P.β * (8 * P.ρ + 4) :=
  T.total_le (fun ζ => (abs_of_nonneg (by simp)).trans_le (P.norm_marking q ζ)) P.ρ_nonneg (fun _ n => P.support_marking q (by simpa using n)) z

def lost (ζ : Z) : ℝ := P.bad.indicator 1 (q ζ)⁻¹

theorem lost_nonneg (ζ) : 0 ≤ P.lost q ζ := indicator_nonneg (by simp) _

theorem integral_lost : Measurable (P.lost q) ∧ Integrable (P.lost q) ∧ ∫ ζ, P.lost q ζ ≤ P.δ ^ 3 / 4 := by
  have m := (Measure.measurePreserving_inv volume).comp q.measurePreserving
  have k := (measurable_one (α := ℝ)).indicator P.measurableSet_bad
  refine ⟨k.comp m.1, m.integrable_comp_of_integrable P.integrable_bad, (integral_map m.aemeasurable k.aestronglyMeasurable).ge.trans ?_⟩
  rw [m.map_eq, integral_indicator_one P.measurableSet_bad]; exact P.real_bad

variable {T q} (fr : ∀ ω, C.frob ω = q (T.θ ω))
include fr

theorem nearly_good (ξ) : Nearly (onBand Y ξ) P.δ P.Good := by
  obtain ⟨m, i, l⟩ := P.integral_lost q
  have c : Confined (P.lost q) := ⟨⟨m, 1, fun ζ => (norm_indicator_le_norm_self (1 : Y → ℝ) _).trans (by simp)⟩, P.ρ + P.M⁻¹, fun ζ n => by
    obtain ⟨a, b⟩ := (mem_of_indicator_ne_zero n).1.1
    rw [Y.pos_inv, q.pos_hom] at a b; exact abs_le.2 ⟨by linarith, by linarith⟩⟩
  let f z := (weights D).real {ω | z * (C.frob ω)⁻¹ ∈ P.bad}
  have e z : f (q z) = T.total (P.lost q) z := (integral_indicator_one (P.measurableSet_bad.preimage (C.measurable_frob.inv.const_mul _))).symm.trans <|
    integral_congr_ae (.of_forall fun ω => by classical simp [lost, indicator_apply, fr])
  obtain ⟨a, B, b⟩ := T.bddReal_total c measurable_id
  have k : BddReal f := ⟨(q.measurePreserving.1.measurable_comp_iff_of_surjective q.surjective).1 (by simpa [Function.comp_def, e] using a), B,
    q.surjective.forall.2 (by simpa [e] using b)⟩
  refine .of_integral k.integrable (.of_forall fun _ => measureReal_nonneg) (pow_pos P.δ_pos 2) ?_
  rw [← (preserving_onto q ξ).map_eq, integral_map (preserving_onto q ξ).aemeasurable k.1.aestronglyMeasurable]
  simp only [e]; linarith [T.mean_total_le i m (P.lost_nonneg q) ξ]

theorem isMarks (z) : IsMarks D fun ω => P.m (z * (C.frob ω)⁻¹) := ⟨fun _ => P.m.finite_range.subset (range_comp_subset_range _ P.m), fun p U => by
  simpa [fr] using T.isPart p ((P.m.measurableSet_preimage U).preimage (q.measurePreserving.1.inv.const_mul z))⟩

variable [Averaging L] [C.Sharp]

theorem exists_stage (tr : Translates C.toCurve) {S : Set Site} {ε b : ℝ} {R : ℕ} (cS : S.Countable) (dS : Disjoint S C.sites) (on : ∀ i, (P.mark i).In (On S ·))
    (hR : P.M ^ 10 ≤ R) (hℓ : P.ℓ ≤ ((R : ℝ) ^ 3)⁻¹) (hε : ε ∈ Ioc 0 (1 / 10000)) (hν : P.ν ≤ ε) (hδ : P.δ ≤ (ε / w) ^ 20) (hb : P.β * (8 * P.ρ + 4) ≤ b)
    (hw : 4 * b ≤ w) (wM : w ≤ P.M) (weighs : Marks.Weighs P.M) : ∃ κ, ∀ t, ∃ A : Stage D Y, Nonempty (Probed A κ) ∧ A.C = C ∧ A.t = t ∧ A.S = S ∧
      (A.b = b ∧ A.w = w ∧ A.ε = ε ∧ A.R = R ∧ Icc P.x P.y ⊆ A.free) ∧ A.ι = P.ℓ ^ 2 ∧ A.outer = Y.shift (Y.real (-t)) P.shape.outer ∧
      ∀ z, A.Y (q z) = T.avg (P.marking q) t z := by
  refine (exists_counts tr P.base P.neutral).imp fun κ counts t => ?_
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := P.scales
  have pM := P.M_pos; have pβ := P.β_pos; have pρ := P.ρ_nonneg; have pi := P.shape.mass_pos; have mk := P.marked q; have ⟨ε0, ε1⟩ := hε
  have one : 1 ≤ P.M := (one_le_exp pρ).trans P.exp_le
  have MR : P.M ≤ R := (le_self_pow₀ one (by norm_num)).trans hR
  have pR := pM.trans_le MR
  have w1 : (1 : ℝ) ≤ w := by linarith [P.le_w]
  have δε : P.δ ≤ ε := have h := div_le_self ε0.le w1; hδ.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans h)
  have inv : (R : ℝ)⁻¹ ≤ ε := by grw [← MR]; linarith
  have io := Rules.mass_mono P.shape.open_inner.profile P.shape.open_outer.profile P.shape.inner_le
  obtain ⟨F, e⟩ : ∃ F : Y → L.SubspaceFlag, ∀ z, F (q z) = T.avg (P.marking q) t z :=
    ⟨fun z => weighted D (exp (Y.pos z - t)) fun ω => P.m (z * (C.frob ω)⁻¹), by simp [Frobenius.avg, marking, fr, q.pos_hom]⟩
  have eq {ξ z} (h : Z.pos z ∈ Icc ξ (ξ + P.M⁻¹)) (t) :
      T.avg (P.marking q) t z = average D (P.load ξ) (exp (Z.pos z - t)) fun ω => P.m (q z * (C.frob ω)⁻¹) := by
    refine (T.avg_eq mk t z (P.load_nonneg ξ) fun ω n => (P.load_apply ..).trans (ite_eq_left (region_near (P.pos_of_ne n) ?_))).trans (by simp [marking, fr])
    rw [Y.pos_inv, q.pos_hom, T.pos_θ_mul_inv, abs_le]; constructor <;> linarith [h.1, h.2]
  have en {ψ} (o : IsOpenProfile ψ) (l : mass P.shape.inner ≤ mass ψ) (h : C.energy ψ ≤ .ofReal (P.M * mass P.shape.inner)) :
      C.energy (Y.shift (Y.real (-t)) ψ) ≤ .ofReal (R * mass (Y.shift (Y.real (-t)) ψ) * exp (-t)) := by
    grw [C.energy_shift o, h, Y.exp_real, ← ENNReal.ofReal_mul (exp_pos _).le, l, MR, Rules.mass_shift, mul_comm]; linarith
  have top : (P.B t).top ≤ b := by rw [top_eq]; nlinarith only [P.sum_mass_le, hb, pβ, pρ]
  refine ⟨{
    C, w, t, ε, R, b, ι := P.ℓ ^ 2, whole := ⟨R, rfl⟩, big := by simpa using le_inv_of_le_inv₀ (a := (R : ℝ)⁻¹) (b := 10000) (inv_pos.2 (by linarith)) (by linarith)
    small := ε1, inv_le := inv, one_le_b := by nlinarith [P.one_le], wide := hw, w_le := wM.trans MR
    ι_le := (pow_le_of_le_one P.ℓ_pos.le (by linarith [P.ℓ_le]) two_ne_zero).trans hℓ, good p l := P.good p (MR.trans l), weight {ξ} f := ?_
    outer := Y.shift (Y.real (-t)) P.shape.outer, inner := Y.shift (Y.real (-t)) P.shape.inner
    open_outer := P.shape.open_outer.shift _, open_inner := P.shape.open_inner.shift _, outer_le _ := P.shape.outer_le _, inner_le _ := P.shape.inner_le _
    outer_eq := P.shape.outer_eq, pos_mem p := by simpa using P.shape.pos_mem p, mass_pos := by simpa
    mass_le := by simp only [Rules.mass_shift]; grw [P.shape.mass_le]; exact mul_le_mul_of_nonneg_right (by linarith) pi.le
    energy_outer := en P.shape.open_outer io P.shape.energy_outer, energy_inner := en P.shape.open_inner le_rfl P.shape.energy_inner
    S, countable := cS, disjoint := dS, Y := F, measurable_Y := ?_, cellLawSupportedInIcc := q.surjective.forall.2 fun z => ?_
    mean_Y := q.surjective.forall.2 fun z => by simp [e, T.mean_avg mk, marking, (P.isMark_m _).2]
    on_Y := q.surjective.forall.2 fun z => e z ▸ T.on_avg mk t z fun ζ => ?_, cellSubbundle := q.surjective.forall.2 fun z => e z ▸ T.bundle_avg mk t z
    ht_Y := q.surjective.forall.2 fun z τ => ?_, free := Icc P.x P.y ∪ Ici P.ρ, mem_free f := .inr (exp_le_exp.1 (P.exp_le.trans (MR.trans f))) },
    ⟨{ B := P.B t, δ := P.δ, M := P.M, δ_pos := P.δ_pos, δ_le := hδ, inv_le := inv_le_of_inv_le₀ pM (by linarith), le_R := hR, counts := counts _
       top_le := top, cost_le := P.cost_farCell_bound_le_exp_neg t, on, free {i x ξ} p f n := ?_
       bddBelow := bddBelow_Icc.union bddBelow_Ici, doubling := ?_, Good := P.Good, nearly _ := P.nearly_good fr _, sees {ξ u s} f hu ne ap h := ?_ }⟩,
    rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, subset_union_left⟩, rfl, rfl, e⟩
  · rw [Marks.real_window]
    refine (weighs zero_le_one le_rfl).trans (le_trans (le_of_pow_le_pow_left₀ four_ne_zero s1.le ?_) (by linarith))
    rw [mul_pow, ← exp_nat_mul, show (4 : ℕ) * (-ξ / 4) = -ξ by push_cast; ring, exp_neg]; grw [← f, ← hR]; field_simp; exact one_le_pow₀ one
  · borelize ↑(Sq (L.Sub Unit))
    have := stronglyMeasurable_iff_measurable_separable.1 (T.sqMeasurable_avg_comp mk (measurable_const (a := t)) measurable_id)
    rw [SqMeasurable, stronglyMeasurable_iff_measurable_separable, ← q.surjective.range_comp]
    simp only [id, ← e] at this
    exact ⟨fun U m => (q.measurePreserving.1.measurableSet_preimage_iff_of_surjective q.surjective).1 (this.1 m), this.2⟩
  · have c : Confined ({ζ : Z | |Z.pos ζ| ≤ P.ρ}.indicator fun _ => P.β) :=
      ⟨(BddReal.const _).indicator (measurableSet_le Z.measurable_pos.abs measurable_const), _, fun _ => mem_of_indicator_ne_zero⟩
    have l := T.total_le (f := {ζ : Z | |Z.pos ζ| ≤ P.ρ}.indicator fun _ => P.β) (fun ζ => (norm_indicator_le_norm_self (fun _ => P.β) ζ).trans (abs_of_pos pβ).le)
      pρ (fun _ => mem_of_indicator_ne_zero) z
    refine e z ▸ (T.avg_levels_mem_Icc mk c t z fun ζ => ?_).mono (Icc_subset_Icc (by linarith) (by linarith))
    by_cases k : ζ ∈ {ζ : Z | |Z.pos ζ| ≤ P.ρ}
    · rw [indicator_of_mem k]; exact (P.isMark_m _).1
    · rw [indicator_of_notMem k, not_not.1 (mt (P.support_marking q) k), lawSupportedIn_Icc_iff]; simp +contextual [Flag.zero_apply, not_le_of_gt]
  · unfold marking; obtain ⟨i, -, k⟩ | ⟨-, k⟩ := P.m_eq (q ζ)⁻¹ <;> rw [k]; exacts [on i, (isLat_class _).zero]
  · have a : Avg D (P.load (Z.pos z)) (exp (Z.pos z - t)) _ := ⟨P.load_nonneg _, exp_pos _, P.isMarks fr (q z)⟩
    have d : (P.load (Z.pos z)).degree ≤ 4 * (Z.pos z + P.ρ - (Z.pos z - P.ρ)) + 4 := by
      rw [← loads_real_univ (D := D) a.1, loads_load, measureReal_restrict_apply_univ]
      exact ENNReal.toReal_le_of_le_ofReal (by linarith) ((weights_Icc_le ..).trans' (measure_mono fun ω m => ⟨by linarith [m.1.2], by linarith [m.1.1]⟩))
    grw [e, eq (ξ := Z.pos z) ⟨le_rfl, by linarith⟩, a.ht_step_le, a.integral_le (C := P.β) (fun _ => by simp)
      (.of_forall fun ω => by simpa [marking, fr] using P.norm_marking q (T.θ ω * z⁻¹)), d, q.pos_hom, mul_right_comm]
    gcongr; nlinarith
  · have := P.pos_mem p
    simp only [Y.pos_mul, Y.pos_inv, Y.pos_real, neg_neg, region] at this f n; clear * - this f n s1 s2; grind
  · refine le_trans (measure_mono ?_) (P.shape.doubling.trans (by simp))
    rintro _ ⟨x, a, y, b, rfl⟩
    exact ⟨(x⁻¹ * (Y.real (-t))⁻¹)⁻¹, by rwa [Set.inv_mem_inv], _, b, by
      simp only [mul_inv_rev, inv_inv]; rw [← mul_assoc, mul_assoc _ x, Y.real_comm, mul_inv_cancel_right]⟩
  · refine ⟨_, _, P.sees t (hR.trans f) ⟨hu.1, hu.2.trans ?_⟩ ne ap h (P.isMarks fr), fun p m => ?_, fun g => ?_⟩
    · dsimp only; rw [inv_pow]; exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ one (by norm_num)).trans hR)
    · grw [abs_sub_comm, abs_le.2 (region_subset le_rfl (P.mem_of_load (Finsupp.mem_support_iff.1 m)))]; linarith [add_one_le_exp P.ρ, P.exp_le]
    obtain ⟨z, k⟩ := q.surjective g
    have m := (h _ g.2).2
    rw [← k, q.pos_hom] at m
    have := T.d2_avg_unit mk (Z.pos z - (ξ - t)) t z
    rw [eq m, sub_sub_cancel] at this
    have n := T.total_nonneg (fun ζ => (P.marking q ζ).norm_nonneg) z
    dsimp only; grw [← k, e, Averages.dist_le_d2, this, show |_| ≤ P.δ ^ 2 from abs_le.2 (by constructor <;> linarith [m.1, m.2]), P.total_le, hb]
    have : P.δ * w ≤ ε := (le_div_iff₀ (by linarith)).1 (hδ.trans (pow_le_of_le_one (by positivity) (by linarith [div_le_self ε0.le w1]) (by norm_num)))
    nlinarith [mul_le_mul_of_nonneg_left this P.δ_pos.le, mul_le_mul_of_nonneg_left ε1 P.δ_pos.le, mul_le_mul_of_nonneg_left hw (sq_nonneg P.δ)]

end GaussianFoundations.SlidingFunctions.Cells.Build.BackgroundData
end
end

