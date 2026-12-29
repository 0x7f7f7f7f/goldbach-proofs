import Mathlib

namespace Chevalley
open Module
noncomputable section
variable {Γ V W : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

abbrev Op (V : Type) [AddCommGroup V] [Module ℂ V] := Module.End ℂ V

def gs (ρ : Representation ℂ Γ V) : Prop :=
  ∀ U : Submodule ℂ V, (∀ g : Γ, ∀ v ∈ U, ρ g v ∈ U) →
    ∃ P : Op V, (∀ v, P v ∈ U) ∧ (∀ v ∈ U, P v = v) ∧ ∀ g, P * ρ g = ρ g * P

def adj (ρ : Representation ℂ Γ V) : Representation ℂ Γ (Op V) :=
  ρ.linHom ρ

def diff (x : Op V) : Op (Op V) where
  toFun y := x * y - y * x
  map_add' y z := by simp only [mul_add, add_mul]; abel
  map_smul' a y := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub]

def dd (x : Op V) := diff (diff x)

def admiss (Y K : Submodule ℂ (Op (Op V))) (x : Op V) : Prop :=
  ∀ y ∈ Y, dd x y ∈ K

end
end Chevalley



namespace Chevalley
namespace Orbit
noncomputable section
open Filter Module Polynomial

theorem smooth {L : Type} [Field L] [CharZero L] [Algebra ℂ[X] L]
    (h : Function.Injective (algebraMap ℂ[X] L)) : Algebra.FormallySmooth ℂ[X] L := by
  let F := FractionRing ℂ[X]
  let ψ : F →+* L := IsFractionRing.lift h
  let _ : Algebra F L := ψ.toAlgebra
  let _ : IsScalarTower ℂ[X] F L := IsScalarTower.of_algebraMap_eq
    fun q => (IsFractionRing.lift_algebraMap (K := F) h q).symm
  let _ : Algebra.FormallySmooth ℂ[X] F :=
    Algebra.FormallySmooth.of_isLocalization (nonZeroDivisors ℂ[X])
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F L
  have := hs.isAlgebraic_field
  let _ : Algebra.FormallySmooth F L :=
    Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable hs.1
  exact Algebra.FormallySmooth.comp ℂ[X] F L

open TrivSqZeroExt in
theorem derivExists {L : Type} [Field L] [CharZero L] [Algebra ℂ L] (t : L)
    (h : Function.Injective (aeval t : ℂ[X] →ₐ[ℂ] L)) :
    ∃ D : L →+ L, D t = 1 ∧ (∀ c : ℂ, D (algebraMap ℂ L c) = 0) ∧
      ∀ x y, D (x * y) = D x * y + x * D y := by
  let R := ℂ[X]
  let _ : Algebra R L := (aeval t : ℂ[X] →ₐ[ℂ] L).toRingHom.toAlgebra
  let _ : Algebra.FormallySmooth R L := smooth h
  let z : (TrivSqZeroExt L L) := (t, 1)
  let _ : Algebra R (TrivSqZeroExt L L) := (aeval z : ℂ[X] →ₐ[ℂ] (TrivSqZeroExt L L)).toRingHom.toAlgebra
  let π : (TrivSqZeroExt L L) →+* L := (fstHom L L L).toRingHom
  have hπ : π.comp (algebraMap R (TrivSqZeroExt L L)) = algebraMap R L := by
    apply Polynomial.ringHom_ext
    · intro c
      change (aeval z (C c)).fst = aeval t (C c)
      rw [aeval_C, aeval_C]
      rfl
    · change (aeval z X).fst = aeval t X
      rw [aeval_X, aeval_X]
      rfl
  let f : (TrivSqZeroExt L L) →ₐ[R] L := { π with commutes' := fun a => DFunLike.congr_fun hπ a }
  have hf : Function.Surjective f := fun x => ⟨(x,0), rfl⟩
  have hn : IsNilpotent (RingHom.ker f) := by
    refine ⟨2, (pow_two (RingHom.ker f)).trans ?_⟩
    apply eq_bot_iff.mpr
    apply Ideal.mul_le.mpr
    intro x hx y hy
    have hx' : x.fst = 0 := RingHom.mem_ker.mp hx
    have hy' : y.fst = 0 := RingHom.mem_ker.mp hy
    apply Ideal.mem_bot.mpr
    apply TrivSqZeroExt.ext <;> simp [fst_mul, snd_mul, hx',hy']
  let g := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id R L) f hf hn
  have hg (x : L) : (g x).fst = x :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id R L) f hf hn x
  let D : L →+ L := {
    toFun := fun x => (g x).snd
    map_zero' := by simp
    map_add' := by intros; simp }
  refine ⟨D, ?_, ?_, ?_⟩
  · have e : g (aeval t (X : ℂ[X])) = aeval z (X : ℂ[X]) := g.commutes X
    rw [aeval_X, aeval_X] at e
    change (g t).snd = 1
    rw [e]
    rfl
  · intro c
    have e : g (aeval t (C c)) = aeval z (C c) := g.commutes (C c)
    rw [aeval_C, aeval_C] at e
    change (g (algebraMap ℂ L c)).snd = 0
    rw [e]
    rfl
  · intro x y
    change (g (x * y)).snd = (g x).snd * y + x * (g y).snd
    rw [map_mul, snd_mul, hg x, hg y, add_comm]
    rfl

abbrev U : Filter ℕ := ↑(hyperfilter ℕ)
abbrev L' := Germ U ℂ
def F : (ℕ → ℂ) →+* L' := Germ.coeRingHom U
theorem feq {f g : ℕ → ℂ} : F f = F g ↔ f =ᶠ[U] g := Germ.coe_eq
theorem fsurj : Function.Surjective F := fun x => Germ.inductionOn x (fun f => ⟨f,rfl⟩)

structure Delta where
  D : L' →+ L'
  const : ∀ c : ℂ, D (F fun _ => c) = 0
  mul : ∀ x y, D (x*y) = D x * y + x * D y

theorem detect {v : ℕ → ℂ} (hv : Function.Injective v) :
    ∃ δ : Delta, δ.D (F v) = 1 := by
  let φ : ℂ →+* L' := F.comp (Pi.constRingHom ℕ ℂ)
  let _ : Algebra ℂ L' := φ.toAlgebra
  let _ : CharZero L' := ⟨fun m n e =>
    Nat.cast_injective (R:=ℂ) <| φ.injective (by rw [map_natCast, map_natCast]; exact e)⟩
  let π : ℂ[X] →+* (ℕ → ℂ) := RingHom.pi (fun n => evalRingHom (v n))
  have hp : (aeval (F v) : ℂ[X] →ₐ[ℂ] L').toRingHom = F.comp π := by
    apply Polynomial.ringHom_ext
    · intro c
      change aeval (F v) (C c) = F (π (C c))
      rw [aeval_C]
      change F (fun _ => c) = _
      apply congrArg F
      funext n
      change c = eval (v n) (C c)
      rw [eval_C]
    · change aeval (F v) (X : ℂ[X]) = F (π X)
      rw [aeval_X]
      apply congrArg F
      funext n
      change v n = eval (v n) X
      rw [eval_X]
  have ht : Function.Injective (aeval (F v) : ℂ[X] →ₐ[ℂ] L') := by
    rw [injective_iff_map_eq_zero]
    intro p hp0
    change (aeval (F v) : ℂ[X] →ₐ[ℂ] L').toRingHom p = 0 at hp0
    rw [hp,RingHom.comp_apply,← map_zero F] at hp0
    by_contra hn
    have hc : ∀ᶠ n in cofinite, ¬p.IsRoot (v n) :=
      eventually_cofinite.mpr (by
        simp only [not_not]
        exact (finite_setOfPred_isRoot hn).preimage hv.injOn)
    obtain ⟨n,h1,h2⟩ := ((hc.filter_mono hyperfilter_le_cofinite).and (feq.mp hp0)).exists
    exact h1 h2
  obtain ⟨D,ht',hc,hm⟩ := derivExists (F v) ht
  exact ⟨⟨D,hc,hm⟩,ht'⟩

variable {V W Z : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [AddCommGroup Z] [Module ℂ Z]

def Der (δ : Delta) (v w : ℕ → V) : Prop :=
  ∀ f : V →ₗ[ℂ] ℂ, δ.D (F fun n => f (v n)) = F fun n => f (w n)

variable {δ : Delta} {a da : ℕ → V} {b db : ℕ → W}

theorem Fsum {ι : Type} [Fintype ι] (g : ι → ℕ → ℂ) :
    (F fun n => ∑ i, g i n) = ∑ i, F (g i) := by
  rw [← map_sum]
  apply congrArg F
  funext n
  rw [Finset.sum_apply]

theorem Fmul (g h : ℕ → ℂ) : (F fun n => g n * h n) = F g * F h :=
  map_mul F g h

theorem Fadd (g h : ℕ → ℂ) : (F fun n => g n + h n) = F g + F h :=
  map_add F g h

theorem Fsub (g h : ℕ → ℂ) : (F fun n => g n - h n) = F g - F h :=
  map_sub F g h

theorem decomp {ι : Type} [Fintype ι] (e : Basis ι ℂ V) (f : V →ₗ[ℂ] ℂ) (v : V) :
    f v = ∑ i, e.coord i v * f (e i) := by
  simpa only [map_sum, map_smul, smul_eq_mul, Basis.coord_apply] using
    (congrArg f (e.sum_repr v)).symm

theorem derive [FiniteDimensional ℂ V] (δ : Delta) (v : ℕ → V) :
    ∃ w, Der δ v w := by
  let e := Module.finBasis ℂ V
  choose d hd using fun i => fsurj (δ.D (F fun n => e.coord i (v n)))
  refine ⟨fun n => ∑ i, d i n • e i, ?_⟩
  intro f
  have he : (fun n => f (v n)) = fun n => ∑ i, e.coord i (v n) * f (e i) :=
    funext fun n => decomp e f (v n)
  rw [he]
  simp only [map_sum, map_smul, smul_eq_mul, Fsum, Fmul, δ.mul, δ.const, hd, mul_zero, add_zero]

theorem Der.map (h : Der δ a da) (f : V →ₗ[ℂ] W) :
    Der δ (fun n => f (a n)) (fun n => f (da n)) :=
  fun l => h (l.comp f)

theorem Der.sub {a' da' : ℕ → V} (h : Der δ a da) (h' : Der δ a' da') :
    Der δ (fun n => a n - a' n) (fun n => da n - da' n) := by
  intro f
  simp only [map_sub, Fsub, h f, h' f]

theorem Der.fixed (δ : Delta) (v : V) : Der δ (fun _ => v) (fun _ => 0) := by
  intro f
  simp only [δ.const, map_zero]
  exact (map_zero F).symm

theorem Der.unique [FiniteDimensional ℂ V] {a' da' : ℕ → V}
    (h : Der δ a da) (h' : Der δ a' da') (he : ∀ n, a n = a' n) : da =ᶠ[U] da' := by
  have hh (f : V →ₗ[ℂ] ℂ) : ∀ᶠ n in U, f (da n) = f (da' n) := by
    apply feq.mp
    rw [← h, ← h', funext he]
  let e := Module.finBasis ℂ V
  have hp : ∀ᶠ n in U, ∀ i, e.coord i (da n) = e.coord i (da' n) :=
    eventually_all.mpr (fun i => hh (e.coord i))
  exact hp.mono fun n hn => e.ext_elem (fun i => hn i)

theorem Der.mem [FiniteDimensional ℂ V] (h : Der δ a da)
    (K : Submodule ℂ V) (ha : ∀ n, a n ∈ K) : ∀ᶠ n in U, da n ∈ K := by
  have h0 := (h.map K.mkQ).unique (Der.fixed δ 0) (fun n => (Submodule.Quotient.mk_eq_zero K).mpr (ha n))
  exact h0.mono fun n hn => (Submodule.Quotient.mk_eq_zero K).mp hn

theorem Der.bilin [FiniteDimensional ℂ V] (h : Der δ a da) (h' : Der δ b db)
    (T : V →ₗ[ℂ] W →ₗ[ℂ] Z) :
    Der δ (fun n => T (a n) (b n)) (fun n => T (da n) (b n) + T (a n) (db n)) := by
  intro f
  let e := Module.finBasis ℂ V
  have he (v : V) (w : W) : f (T v w) = ∑ i, e.coord i v * f (T (e i) w) :=
    decomp e (f.comp ((LinearMap.applyₗ w).comp T)) v
  have h1 (i) : δ.D (F fun n => f (T (e i) (b n))) = F fun n => f (T (e i) (db n)) :=
    h' (f.comp (T (e i)))

  have eh (u : ℕ → V) (v : ℕ → W) :
      (F fun n => f (T (u n) (v n))) =
        ∑ i, (F fun n => e.coord i (u n)) * (F fun n => f (T (e i) (v n))) := by
    rw [funext (fun n => he (u n) (v n))]
    simp only [Fsum,Fmul]
  simp only [map_add, Fadd]
  rw [eh a b, eh da b, eh a db]
  have h2 (i) : δ.D (F fun n => e.coord i (a n)) = F fun n => e.coord i (da n) :=
    h (e.coord i)
  simp only [map_sum, δ.mul, h2, h1, Finset.sum_add_distrib]

variable {Γ : Type} [Group Γ]

theorem adjEq (ρ : Representation ℂ Γ V) (g : Γ) (x : Op V) :
    adj ρ g x = ρ g * x * ρ g⁻¹ := by
  ext v
  rfl

theorem adjLin (ρ : Representation ℂ Γ V) (g : Γ) (x : Op V) :
    adj ρ g x * ρ g = ρ g * x := by
  rw [adjEq, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

theorem adjDerPoint (ρ : Representation ℂ Γ V) (g : Γ)
    (d : Op V) (D : Op (Op V)) (x : Op V)
    (h : D x * ρ g + adj ρ g x * d = d * x) :
    D x = (adj ρ g * diff (ρ g⁻¹ * d)) x := by
  change D x = adj ρ g (ρ g⁻¹ * d * x - x * (ρ g⁻¹ * d))
  rw [adjEq, mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one,
    one_mul, ← mul_assoc, ← mul_assoc, ← adjEq, ← eq_sub_iff_add_eq.mpr h, mul_assoc,
    ← map_mul, mul_inv_cancel, map_one, mul_one]

theorem adjDer [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V) (g : ℕ → Γ)
    {d : ℕ → Op V} {D : ℕ → Op (Op V)}
    (h : Der δ (fun n => ρ (g n)) d) (h' : Der δ (fun n => adj ρ (g n)) D) :
    ∀ᶠ n in U, D n = adj ρ (g n) * diff (ρ (g n)⁻¹ * d n) := by
  have hall (x : Op V) : ∀ᶠ n in U, D n x = (adj ρ (g n) * diff (ρ (g n)⁻¹ * d n)) x := by
    let T := LinearMap.mul ℂ (Op V)
    have lhs := (h'.map (LinearMap.applyₗ x)).bilin h T
    have rhs := h.bilin (Der.fixed δ x) T
    have hp := lhs.unique rhs (fun n => adjLin ρ (g n) x)
    refine hp.mono fun n hn => adjDerPoint ρ (g n) (d n) (D n) x ?_
    change D n x * ρ (g n) + adj ρ (g n) x * d n = d n * x + ρ (g n) * 0 at hn
    rwa [mul_zero,add_zero] at hn
  let e := Module.finBasis ℂ (Op V)
  have hp : ∀ᶠ n in U, ∀ i, D n (e i) = (adj ρ (g n) * diff (ρ (g n)⁻¹ * d n)) (e i) :=
    eventually_all.mpr (fun i => hall (e i))
  exact hp.mono fun n hn => e.ext hn

theorem acting [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V) (g : ℕ → Γ)
    (Y K : Submodule ℂ V) (hg : ∀ γ, ∀ y ∈ Y, ρ γ y - y ∈ K)
    {D : ℕ → Op V} (h : Der δ (fun n => ρ (g n)) D) :
    ∀ᶠ n in U, ∀ y ∈ Y, D n y ∈ K := by
  let e := Module.finBasis ℂ Y
  have ha (v : Y) : ∀ᶠ n in U, D n v ∈ K := by
    have hp := ((h.map (LinearMap.applyₗ v.val)).sub (Der.fixed δ v.val)).mem K
      (fun n => hg (g n) v.val v.property)
    exact hp.mono fun n hn => by
      change D n v - 0 ∈ K at hn
      rwa [sub_zero] at hn
  have hm : ∀ᶠ n in U, ∀ i, D n (e i) ∈ K :=
    eventually_all.mpr fun i => ha (e i)
  refine hm.mono fun n hn => ?_
  let T := K.mkQ.comp ((D n).comp Y.subtype)
  have hz : T = 0 := e.ext fun i => (Submodule.Quotient.mk_eq_zero K).mpr (hn i)
  intro y hy
  apply (Submodule.Quotient.mk_eq_zero K).mp
  exact DFunLike.congr_fun hz ⟨y,hy⟩

theorem scalar [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V)
    (Y K : Submodule ℂ (Op (Op V))) (hk : K ≤ Y)
    (h : ∀ g : Γ, ∀ y ∈ Y, adj (adj ρ) g y - y ∈ K)
    (hz : ∀ x : Op V, x ∈ Algebra.adjoin ℂ (Set.range ρ) →
      admiss Y K x → ∀ y ∈ Y, dd x y = 0)
    (y : Op (Op V)) (hy : y ∈ Y) (f : Op (Op V) →ₗ[ℂ] ℂ) :
    (Set.range (fun g : Γ => f (adj (adj ρ) g y))).Finite := by
  by_contra hinf
  let T := fun g : Γ => f (adj (adj ρ) g y)
  let e := Set.Infinite.natEmbedding (Set.range T) hinf
  choose g hg using fun n => (e n).property
  have hgi : Function.Injective (fun n => T (g n)) := by
    intro i j hij
    apply e.injective
    apply Subtype.ext
    rw [← hg i, ← hg j]
    exact hij
  obtain ⟨δ,hδ⟩ := detect hgi
  obtain ⟨d,hd⟩ := derive δ (fun n => ρ (g n))
  obtain ⟨D,hD⟩ := derive δ (fun n => adj ρ (g n))
  obtain ⟨E,hE⟩ := derive δ (fun n => adj (adj ρ) (g n))
  let A := Algebra.adjoin ℂ (Set.range ρ)
  have ha : ∀ᶠ n in U, d n ∈ A :=
    hd.mem A.toSubmodule (fun n => Algebra.subset_adjoin ⟨g n,rfl⟩)
  have hb := adjDer ρ g hd hD
  have hc := adjDer (adj ρ) g hD hE
  have hd' := acting (adj (adj ρ)) g Y K h hE

  have he : ∀ᶠ n in U, E n y = 0 := by
    refine (ha.and (hb.and (hc.and hd'))).mono ?_
    rintro n ⟨hna,hnb,hnc,hnd⟩
    let x := ρ (g n)⁻¹ * d n
    have hx : x ∈ A := A.mul_mem (Algebra.subset_adjoin ⟨(g n)⁻¹,rfl⟩) hna
    have hn : E n = adj (adj ρ) (g n) * dd x := by
      rw [hnc,hnb,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
      rfl
    have hx' : admiss Y K x := by
      intro z hz'
      have hr := h (g n)⁻¹ (E n z) (hk (hnd z hz'))
      have ht := K.add_mem hr (hnd z hz')
      rw [sub_add_cancel,hn] at ht
      change ((adj (adj ρ) (g n)⁻¹ * (adj (adj ρ) (g n) * dd x)) z) ∈ K at ht
      rwa [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul] at ht
    rw [hn]
    change adj (adj ρ) (g n) (dd x y) = 0
    rw [hz x hx hx' y hy, map_zero]
  have ht : δ.D (F fun n => T (g n)) = F fun n => f (E n y) :=
    (hE.map (LinearMap.applyₗ y)) f
  have he0 : (F fun n => f (E n y)) = F 0 :=
    feq.mpr (he.mono fun n hn => by change f (E n y) = 0; rw [hn,map_zero])
  rw [hδ,he0,map_zero] at ht
  exact one_ne_zero ht

end
end Orbit

theorem finiteOrbit {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V)
    (Y K : Submodule ℂ (Op (Op V))) (hk : K ≤ Y)
    (h : ∀ g : Γ, ∀ y ∈ Y, adj (adj ρ) g y - y ∈ K)
    (hz : ∀ x : Op V, x ∈ Algebra.adjoin ℂ (Set.range ρ) →
      admiss Y K x → ∀ y ∈ Y, dd x y = 0)
    (y : Op (Op V)) (hy : y ∈ Y) :
    (Set.range (fun g : Γ => adj (adj ρ) g y)).Finite := by
  let e := Module.finBasis ℂ (Op (Op V))
  let f (z : Op (Op V)) := fun i => e.coord i z
  have hf : Function.Injective f :=
    fun _ _ he => e.ext_elem fun i => congrFun he i
  refine Set.Finite.of_finite_image (f := f) ?_ hf.injOn
  refine (Set.Finite.pi' fun i => Orbit.scalar ρ Y K hk h hz y hy (e.coord i)).subset ?_
  rintro _ ⟨_,⟨g,rfl⟩,rfl⟩ i
  exact ⟨g,rfl⟩

end Chevalley


namespace Chevalley
def closedSpace {M : Type} [AddCommGroup M] [Module ℂ M] (C : Set M)
    (z : 0 ∈ C) (a : ∀ {x y}, x ∈ C → y ∈ C → x+y ∈ C)
    (s : ∀ t : ℂ, ∀ {x}, x ∈ C → t • x ∈ C) : Submodule ℂ M :=
  Submodule.ofLinearComb C ⟨0,z⟩ (fun _ hx _ hy c d => a (s c hx) (s d hy))
end Chevalley


namespace Chevalley
open Module
noncomputable section

theorem normalNil {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V) (hρ : gs ρ)
    (L : Submodule ℂ (Op V))
    (hA : ∀ x ∈ L, x ∈ Algebra.adjoin ℂ (Set.range ρ))
    (hG : ∀ g : Γ, ∀ x ∈ L, ρ g * x * ρ g⁻¹ ∈ L)
    (hL : ∀ x ∈ L, ∀ y ∈ L, x * y - y * x ∈ L)
    (hN : ∀ x ∈ L, IsNilpotent x) : ∀ x ∈ L, x = 0 := by
  let _ := LieRing.ofAssociativeRing (A := Op V)
  let S : LieSubalgebra ℂ (Op V) := ⟨L, fun {x y} hx hy => hL x hx y hy⟩
  have hn : LieModule.IsNilpotent S V :=
    (LieModule.isNilpotent_iff_forall' (R := ℂ)).mpr (fun x => hN x x.property)
  let Z := LieModule.maxTrivSubmodule ℂ S V
  have hZ : ∀ g : Γ, ∀ v ∈ Z.toSubmodule, ρ g v ∈ Z.toSubmodule := by
    intro g v hv
    have hz := (LieModule.mem_maxTrivSubmodule ℂ S V v).mp hv
    apply (LieModule.mem_maxTrivSubmodule ℂ S V _).mpr
    intro x
    have h0 : (ρ g⁻¹ * (x : Op V) * ρ (g⁻¹)⁻¹) v = 0 :=
      hz ⟨_, hG g⁻¹ x x.property⟩
    have he : ρ g * (ρ g⁻¹ * (x : Op V) * ρ (g⁻¹)⁻¹) = (x : Op V) * ρ g := by
      rw [inv_inv, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    change ((x : Op V) * ρ g) v = 0
    rw [← he, mul_apply_eq_comp, h0, map_zero]
  obtain ⟨P, hp, hfix, heq⟩ := hρ Z.toSubmodule hZ
  have hcomm (x : Op V) (hx : x ∈ L) : Commute P x := by
    refine Algebra.adjoin_induction (p := fun y _ => Commute P y) ?_
      (fun a => Algebra.commute_algebraMap_right a P)
      (fun _ _ _ _ ha hb => ha.add_right hb)
      (fun _ _ _ _ ha hb => ha.mul_right hb) (hA x hx)
    rintro _ ⟨g, rfl⟩
    exact heq g
  have hk : (LieModule.lowerCentralSeries ℂ S V 1).toSubmodule ≤ LinearMap.ker P := by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero,
      LieSubmodule.lieIdeal_oper_eq_linear_span']
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, v, _, rfl⟩
    change (P * (x : Op V)) v = 0
    rw [(hcomm x x.property).eq, mul_apply_eq_comp]
    exact (LieModule.mem_maxTrivSubmodule ℂ S V (P v)).mp (hp v) x
  have ht : LieModule.IsTrivial S V := by
    apply (LieModule.disjoint_lowerCentralSeries_maxTrivSubmodule_iff ℂ S V).mp
    apply disjoint_iff_inf_le.mpr
    intro v hv
    have h0 : P v = 0 := hk hv.1
    rw [hfix v hv.2] at h0
    exact h0
  intro x hx
  exact LinearMap.ext (fun v => LieModule.IsTrivial.trivial (⟨x, hx⟩ : S) v)

end
end Chevalley


namespace Chevalley
open Module Representation
open scoped Classical TensorProduct
noncomputable section

variable {Γ V W : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

theorem gsIff (ρ : Representation ℂ Γ V) :
    gs ρ ↔ IsSemisimpleModule (MonoidAlgebra ℂ Γ) ρ.asModule := by
  rw [← Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
  constructor
  · intro h
    constructor
    intro U
    obtain ⟨P, hp, hfix, heq⟩ := h U.toSubmodule (fun g _ hv => U.apply_mem_toSubmodule g hv)
    let T : Subrepresentation ρ :=
      ⟨LinearMap.ker P, by
        intro g v hv
        change P v = 0 at hv
        change (P * ρ g) v = 0
        rw [heq g, mul_apply_eq_comp, hv, map_zero]⟩
    have hc : IsCompl U.toSubmodule (LinearMap.ker P) := by
      have hker := LinearMap.isCompl_of_proj (p := U.toSubmodule)
        (f := P.codRestrict U.toSubmodule hp)
        (fun x => Subtype.ext (hfix x x.property))
      rwa [LinearMap.ker_codRestrict] at hker
    exact ⟨T, disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.inf_eq_bot),
      codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.sup_eq_top)⟩
  · intro h U hU
    let S : Subrepresentation ρ := ⟨U, fun g v hv => hU g v hv⟩
    obtain ⟨T, hc⟩ := exists_isCompl S
    have ht : IsCompl U T.toSubmodule :=
      ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hc.inf_eq_bot),
        codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hc.sup_eq_top)⟩
    refine ⟨U.projection T.toSubmodule ht, Submodule.projection_apply_mem ht,
      fun _ hv => Submodule.projection_apply_of_mem_left ht hv, ?_⟩
    intro g
    apply LinearMap.ext
    intro v
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp
      (show v ∈ U ⊔ T.toSubmodule by rw [ht.sup_eq_top]; exact Submodule.mem_top)
    simp only [mul_apply_eq_comp, map_add, Submodule.projection_apply_of_mem_left ht hx,
      Submodule.projection_apply_of_mem_right ht hy,
      Submodule.projection_apply_of_mem_left ht (hU g x hx),
      Submodule.projection_apply_of_mem_right ht (T.apply_mem_toSubmodule g hy),
      map_zero, add_zero]

theorem gsEmbed {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}
    (F : V →ₗ[ℂ] W) (hi : Function.Injective F)
    (he : ∀ g v, F (ρ g v) = σ g (F v))
    (hs : IsSemisimpleModule (MonoidAlgebra ℂ Γ) σ.asModule) :
    IsSemisimpleModule (MonoidAlgebra ℂ Γ) ρ.asModule := by
  let T : IntertwiningMap ρ σ := ⟨F, fun g => LinearMap.ext (he g)⟩
  exact IsSemisimpleModule.of_injective (IntertwiningMap.equivLinearMapAsModule ρ σ T)
    (fun _ _ h => hi h)

theorem gsProd {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}
    (hr : IsSemisimpleModule (MonoidAlgebra ℂ Γ) ρ.asModule)
    (hs : IsSemisimpleModule (MonoidAlgebra ℂ Γ) σ.asModule) :
    IsSemisimpleModule (MonoidAlgebra ℂ Γ) (ρ.prod σ).asModule := by
  let f := IntertwiningMap.equivLinearMapAsModule ρ (ρ.prod σ) (IntertwiningMap.inl ℂ ρ σ)
  let g := IntertwiningMap.equivLinearMapAsModule σ (ρ.prod σ) (IntertwiningMap.inr ℂ ρ σ)
  have hfg : f.range ⊔ g.range = ⊤ := by
    apply top_unique
    intro x _
    let y : V × W := x
    refine Submodule.mem_sup.mpr ⟨f y.1, ⟨_, rfl⟩, g y.2, ⟨_, rfl⟩, ?_⟩
    change (y.1, (0 : W)) + ((0 : V), y.2) = y
    simp
  have ht := IsSemisimpleModule.sup (IsSemisimpleModule.range f) (IsSemisimpleModule.range g)
  rw [hfg] at ht
  exact IsSemisimpleModule.congr (M := ↥(⊤ : Submodule (MonoidAlgebra ℂ Γ) (ρ.prod σ).asModule))
    Submodule.topEquiv.symm

theorem gsHom (ρ : Representation ℂ Γ V) (σ : Representation ℂ Γ W)
    (h : gs (adj (ρ.prod σ))) :
    IsSemisimpleModule (MonoidAlgebra ℂ Γ) (ρ.linHom σ).asModule := by
  let F : (V →ₗ[ℂ] W) →ₗ[ℂ] Op (V × W) :=
    { toFun := fun f => (LinearMap.inr ℂ V W).comp (f.comp (LinearMap.fst ℂ V W))
      map_add' := by intro f g; ext x <;> simp
      map_smul' := by intro a f; ext x <;> simp }
  refine gsEmbed (ρ := ρ.linHom σ) (σ := adj (ρ.prod σ)) F ?_ ?_ ((gsIff _).mp h)
  · intro f g he
    apply LinearMap.ext
    intro x
    exact congrArg (fun T : Op (V × W) => (T (x, 0)).2) he
  · intro g f
    apply LinearMap.ext
    intro x
    exact Prod.ext (map_zero (ρ g)).symm rfl

theorem gsTriv (Γ : Type) [Group Γ] :
    IsSemisimpleModule (MonoidAlgebra ℂ Γ) (Representation.trivial ℂ Γ ℂ).asModule := by
  apply (gsIff _).mp
  intro U _
  obtain ⟨T, ht⟩ := U.exists_isCompl
  exact ⟨U.projection T ht, Submodule.projection_apply_mem ht,
    fun _ hv => Submodule.projection_apply_of_mem_left ht hv, fun _ => rfl⟩

theorem gsTensor [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V)
    (σ : Representation ℂ Γ W)
    (h : IsSemisimpleModule (MonoidAlgebra ℂ Γ) (ρ.dual.linHom σ).asModule) :
    IsSemisimpleModule (MonoidAlgebra ℂ Γ) (ρ.tprod σ).asModule := by
  let e := (TensorProduct.congr (Module.evalEquiv ℂ V) (LinearEquiv.refl ℂ W)).trans
    (dualTensorHomEquiv ℂ (Module.Dual ℂ V) W)
  have he (x : V) (y : W) (f : Module.Dual ℂ V) : e (x ⊗ₜ[ℂ] y) f = f x • y := rfl
  refine gsEmbed (ρ := ρ.tprod σ) (σ := ρ.dual.linHom σ) e.toLinearMap e.injective ?_ h
  intro g z
  induction z using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul, Representation.linHom_apply]
    apply LinearMap.ext
    intro f
    simp only [LinearEquiv.coe_coe, he, LinearMap.comp_apply, map_smul,
      Representation.dual_apply, inv_inv]
    rfl

theorem finish (h : ∀ (Γ V : Type) [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V), gs ρ → gs (adj ρ)) : (∀ (Γ V W : Type) [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Γ V) (σ : Representation ℂ Γ W),
  IsSemisimpleModule (MonoidAlgebra ℂ Γ) ρ.asModule →
  IsSemisimpleModule (MonoidAlgebra ℂ Γ) σ.asModule →
  IsSemisimpleModule (MonoidAlgebra ℂ Γ) (ρ.tprod σ).asModule ∧
  IsSemisimpleModule (MonoidAlgebra ℂ Γ) ρ.dual.asModule ∧
  IsSemisimpleModule (MonoidAlgebra ℂ Γ) (ρ.linHom σ).asModule) := by
  intro Γ V W _ _ _ _ _ _ _ ρ σ hr hs
  have hom {A B : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
      [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
      (r : Representation ℂ Γ A) (s : Representation ℂ Γ B)
      (ha : IsSemisimpleModule (MonoidAlgebra ℂ Γ) r.asModule)
      (hb : IsSemisimpleModule (MonoidAlgebra ℂ Γ) s.asModule) :
      IsSemisimpleModule (MonoidAlgebra ℂ Γ) (r.linHom s).asModule :=
    gsHom r s (h Γ (A × B) (r.prod s) ((gsIff _).mpr (gsProd ha hb)))
  have hd : IsSemisimpleModule (MonoidAlgebra ℂ Γ) ρ.dual.asModule :=
    gsEmbed (ρ := ρ.dual) (σ := ρ.linHom (Representation.trivial ℂ Γ ℂ))
      LinearMap.id (fun _ _ e => e) (fun _ _ => rfl) (hom ρ _ hr (gsTriv Γ))
  exact ⟨gsTensor ρ σ (hom _ _ hd hs), hd, hom ρ σ hr hs⟩

end
end Chevalley


namespace Chevalley
open Module
noncomputable section
variable {Γ V : Type} [Group Γ] [AddCommGroup V] [Module ℂ V]

-- Maps into U whose restriction to U is scalar.
private def projHull (U : Submodule ℂ V) : Submodule ℂ (Op V) :=
  closedSpace {x | (∀ v, x v ∈ U) ∧ ∃ c : ℂ, ∀ u ∈ U, x u = c • u} (⟨fun _ => U.zero_mem, 0, fun u _ => (zero_smul ℂ u).symm⟩) (by
    rintro x y ⟨hx, a, ha⟩ ⟨hy, b, hb⟩
    refine ⟨fun v => U.add_mem (hx v) (hy v), a+b, ?_⟩
    intro u hu
    rw [LinearMap.add_apply, ha u hu, hb u hu, add_smul]) (by
    rintro c x ⟨hx, a, ha⟩
    refine ⟨fun v => U.smul_mem c (hx v), c*a, ?_⟩
    intro u hu
    rw [LinearMap.smul_apply, ha u hu, mul_smul])

private theorem projConj (σ : Representation ℂ Γ V)
    (U : Submodule ℂ V) (hu : ∀ g : Γ, ∀ v ∈ U, σ g v ∈ U)
    (g : Γ) (x : Op V) (c : ℂ) (hx : ∀ v ∈ U, x v = c • v)
    (v : V) (hv : v ∈ U) : adj σ g x v = c • v := by
  change σ g (x (σ g⁻¹ v)) = c • v
  rw [hx _ (hu g⁻¹ v hv), map_smul, ← mul_apply_eq_comp, ← map_mul,
    mul_inv_cancel, map_one, one_apply_eq_self]

private theorem projStable (σ : Representation ℂ Γ V)
    (U : Submodule ℂ V) (hu : ∀ g : Γ, ∀ v ∈ U, σ g v ∈ U) :
    ∀ g : Γ, ∀ x ∈ projHull U, adj σ g x ∈ projHull U := by
  rintro g x ⟨hx,c,hc⟩
  exact ⟨fun v => hu g _ (hx (σ g⁻¹ v)), c, projConj σ U hu g x c hc⟩

private def projZero (U : Submodule ℂ V) : Submodule ℂ (Op V) :=
  LinearMap.ker (LinearMap.lcomp ℂ V U.subtype)

private theorem projDefect (σ : Representation ℂ Γ V)
    (U : Submodule ℂ V) (hu : ∀ g : Γ, ∀ v ∈ U, σ g v ∈ U)
    (Y : Submodule ℂ (Op V)) (hY : Y ≤ projHull U)
    (hy : ∀ g : Γ, ∀ x ∈ Y, adj σ g x ∈ Y) :
    ∀ g : Γ, ∀ x ∈ Y, adj σ g x - x ∈ Y ⊓ projZero U := by
  intro g x hx
  obtain ⟨_,c,hc⟩ := hY hx
  refine ⟨Y.sub_mem (hy g x hx) hx, ?_⟩
  change (adj σ g x - x).comp U.subtype = 0
  ext v
  change adj σ g x v.val - x v.val = 0
  rw [projConj σ U hu g x c hc _ v.property, hc _ v.property, sub_self]

private theorem projMin [FiniteDimensional ℂ V] (σ : Representation ℂ Γ V)
    (U : Submodule ℂ V) (hu : ∀ g : Γ, ∀ v ∈ U, σ g v ∈ U) :
    ∃ Y : Submodule ℂ (Op V), Y ≤ projHull U ∧
      (∀ g : Γ, ∀ x ∈ Y, adj σ g x ∈ Y) ∧
      (∃ P ∈ Y, ∀ v ∈ U, P v = v) ∧
      ¬ ∃ Z : Submodule ℂ (Op V), Z < Y ∧
        (∀ g : Γ, ∀ x ∈ Z, adj σ g x ∈ Z) ∧ Z ⊔ (Y ⊓ projZero U) = Y := by
  classical
  let pr : ℕ → Prop := fun n => ∃ Y : Submodule ℂ (Op V), finrank ℂ Y = n ∧
    Y ≤ projHull U ∧ (∀ g : Γ, ∀ x ∈ Y, adj σ g x ∈ Y) ∧ ∃ P ∈ Y, ∀ v ∈ U, P v = v
  have hp : ∃ n, pr n := by
    obtain ⟨p, he⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
    let P := U.subtype.comp p
    have hP (v : V) (hv : v ∈ U) : P v = v :=
      congrArg U.subtype (LinearMap.congr_fun he ⟨v, hv⟩)
    exact ⟨_, projHull U, rfl, le_rfl, projStable σ U hu,
      P, ⟨fun v => (p v).property, 1, fun v hv => (hP v hv).trans (one_smul ℂ v).symm⟩, hP⟩
  obtain ⟨Y, hd, hY, hy, P, hP, he⟩ := Nat.find_spec hp
  refine ⟨Y, hY, hy, ⟨P, hP, he⟩, ?_⟩
  rintro ⟨Z, hZ, hz, hsup⟩
  have hm : P ∈ Z ⊔ (Y ⊓ projZero U) := hsup.symm ▸ hP
  obtain ⟨Q, hQ, R, hR, hsum⟩ := Submodule.mem_sup.mp hm
  have heQ (v : V) (hv : v ∈ U) : Q v = v := by
    have hr : R.comp U.subtype = 0 := hR.2
    have hr' : R v = 0 := LinearMap.congr_fun hr ⟨v,hv⟩
    have he' := (LinearMap.congr_fun hsum v).trans (he v hv)
    rwa [LinearMap.add_apply, hr', add_zero] at he'
  have hlo := Nat.find_min' hp (show pr (finrank ℂ Z) from
    ⟨Z, rfl, hZ.le.trans hY, hz, Q, hQ, heQ⟩)
  rw [← hd] at hlo
  exact (Submodule.finrank_lt_finrank_of_lt hZ).not_ge hlo

private theorem projOrbitSum (σ : Representation ℂ Γ V)
    (P : Op V) (hf : (Set.range (fun g : Γ => adj σ g P)).Finite) (g : Γ) :
    adj σ g (∑ x ∈ hf.toFinset, x) = ∑ x ∈ hf.toFinset, x := by
  have hs (t : Γ) (x : Op V) (hx : x ∈ hf.toFinset) : adj σ t x ∈ hf.toFinset := by
    obtain ⟨s, rfl⟩ := hf.mem_toFinset.mp hx
    exact hf.mem_toFinset.mpr ⟨t * s, by simp only [map_mul, mul_apply_eq_comp]⟩
  rw [map_sum]
  refine Finset.sum_bij' (fun x _ => adj σ g x) (fun y _ => adj σ g⁻¹ y)
    (hs g) (hs g⁻¹) ?_ ?_ (fun _ _ => rfl)
  · intro x _
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  · intro x _
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

private theorem projAverage (σ : Representation ℂ Γ V)
    (U : Submodule ℂ V) (hu : ∀ g : Γ, ∀ v ∈ U, σ g v ∈ U) (P : Op V)
    (hP : ∀ v, P v ∈ U) (he : ∀ v ∈ U, P v = v)
    (hf : (Set.range (fun g : Γ => adj σ g P)).Finite) :
    ∃ Q : Op V, (∀ v, Q v ∈ U) ∧ (∀ v ∈ U, Q v = v) ∧ ∀ g, Q * σ g = σ g * Q := by
  let F := hf.toFinset
  have hc : (F.card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr
      (show F.Nonempty from ⟨adj σ 1 P, hf.mem_toFinset.mpr ⟨1,rfl⟩⟩)).ne'
  let Q : Op V := (F.card : ℂ)⁻¹ • ∑ x ∈ F, x
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro v
    unfold Q
    rw [LinearMap.smul_apply, LinearMap.sum_apply]
    apply U.smul_mem
    apply U.sum_mem
    intro x hx
    obtain ⟨g, rfl⟩ := hf.mem_toFinset.mp hx
    exact hu g _ (hP (σ g⁻¹ v))
  · intro v hv
    have hv' : (∑ x ∈ F, x v) = ∑ _x ∈ F, v := by
      apply Finset.sum_congr rfl
      intro x hx
      obtain ⟨g, rfl⟩ := hf.mem_toFinset.mp hx
      exact (projConj σ U hu g P 1
        (fun w hw => (he w hw).trans (one_smul ℂ w).symm) v hv).trans (one_smul ℂ v)
    unfold Q
    rw [LinearMap.smul_apply, LinearMap.sum_apply, hv', Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, inv_smul_smul₀ hc]
  · intro g
    have hfix : adj σ g Q = Q := by
      unfold Q F
      rw [map_smul, projOrbitSum σ P hf g]
    change σ g * (Q * σ g⁻¹) = Q at hfix
    calc
      Q * σ g = (σ g * (Q * σ g⁻¹)) * σ g := congrArg (· * σ g) hfix.symm
      _ = _ := by rw [mul_assoc, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

theorem minimalFinish [FiniteDimensional ℂ V] (ρ : Representation ℂ Γ V)
    (h : ∀ (Y K : Submodule ℂ (Op (Op V))) (_hk : K ≤ Y)
      (_h0 : ∀ g : Γ, ∀ y ∈ Y, adj (adj ρ) g y - y ∈ K)
      (_hy : ∀ g : Γ, ∀ y ∈ Y, adj (adj ρ) g y ∈ Y),
      (∀ y ∈ Y, (Set.range (fun g : Γ => adj (adj ρ) g y)).Finite) ∨
      ∃ Z : Submodule ℂ (Op (Op V)), Z < Y ∧
        (∀ g : Γ, ∀ y ∈ Z, adj (adj ρ) g y ∈ Z) ∧ Z ⊔ K = Y) : gs (adj ρ) := by
  intro U hu
  obtain ⟨Y, hY, hy, ⟨P, hP, he⟩, hm⟩ := projMin (adj ρ) U hu
  have hf := (h Y (Y ⊓ projZero U) inf_le_left
    (projDefect (adj ρ) U hu Y hY hy) hy).resolve_right hm
  exact projAverage (adj ρ) U hu P (hY hP).1 he (hf P hP)

end
end Chevalley


namespace Chevalley

-- Fitting's lemma supplies the stable kernel. Nonzero trace rules out nilpotence.
theorem shrink {Γ W : Type} [Group Γ] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ Γ W) (Y K : Submodule ℂ W)
    (hk : K ≤ Y) (τ : Representation ℂ Γ Y) (ht : ∀ g (y : Y), (τ g y : W) = σ g y)
    (C : Op Y) (hc : ∀ g, C * τ g = τ g * C) (htr : LinearMap.trace ℂ Y C ≠ 0)
    (hm : ∀ y, (C y : W) ∈ K) :
    ∃ Z : Submodule ℂ W, Z < Y ∧ (∀ g : Γ, ∀ y ∈ Z, σ g y ∈ Z) ∧ Z ⊔ K = Y := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    (LinearMap.eventually_codisjoint_ker_pow_range_pow C)
  let D := C ^ (n + 1)
  have he : LinearMap.ker D ⊔ LinearMap.range D = ⊤ := (hn _ (Nat.le_succ n)).eq_top
  let Z := (LinearMap.ker D).map Y.subtype
  have hz : Z ≤ Y := Y.map_subtype_le _
  refine ⟨Z, lt_of_le_not_ge hz ?_, ?_, le_antisymm (sup_le hz hk) ?_⟩
  · intro h
    have hD : D = 0 := by
      apply LinearMap.ext
      intro y
      obtain ⟨w, hw, hw'⟩ := Submodule.mem_map.mp (h y.property)
      have hy : w = y := Y.subtype_injective hw'
      exact LinearMap.mem_ker.mp (hy ▸ hw : y ∈ LinearMap.ker D)
    exact htr (LinearMap.isNilpotent_trace_of_isNilpotent
      (show IsNilpotent C from ⟨n+1,hD⟩)).eq_zero
  · intro g y hy
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hy
    refine Submodule.mem_map.mpr ⟨τ g w, LinearMap.mem_ker.mpr ?_, ht g w⟩
    have hct : Commute D (τ g) := (show Commute C (τ g) from hc g).pow_left (n+1)
    rw [← mul_apply_eq_comp, hct.eq, mul_apply_eq_comp, LinearMap.mem_ker.mp hw, map_zero]
  · intro y hy
    have hy' : (⟨y, hy⟩ : Y) ∈ LinearMap.ker D ⊔ LinearMap.range D := by
      rw [he]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hy'
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hb
    refine Submodule.mem_sup.mpr ⟨a.val, Submodule.mem_map.mpr ⟨a, ha, rfl⟩,
      (D v).val, ?_, congrArg Y.subtype hab⟩
    change ((C ^ (n + 1)) v : W) ∈ K
    rw [pow_succ', mul_apply_eq_comp]
    exact hm _

end Chevalley


namespace Chevalley
open Module
noncomputable section
variable {Γ W : Type} [Group Γ] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

private def casPair (L : Submodule ℂ (Op W)) : L →ₗ[ℂ] Module.Dual ℂ L :=
  LinearMap.mk₂ ℂ (fun x y : L => LinearMap.trace ℂ W (x.val * y.val))
    (by intro x y z; simp only [Submodule.coe_add, add_mul, map_add])
    (by intro c x y; simp only [Submodule.coe_smul_of_tower, smul_mul_assoc, map_smul])
    (by intro x y z; simp only [Submodule.coe_add, mul_add, map_add])
    (by intro c x y; simp only [Submodule.coe_smul_of_tower, mul_smul_comm, map_smul])

private theorem casPairBijective (L : Submodule ℂ (Op W))
    (ht : ∀ x ∈ L, (∀ y ∈ L, LinearMap.trace ℂ W (x * y) = 0) → x = 0) :
    Function.Bijective (casPair L) := by
  have hi : Function.Injective (casPair L) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    apply Subtype.ext
    exact ht x x.property (fun y hy => LinearMap.congr_fun hx ⟨y, hy⟩)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℂ) (V := L)).symm).mp hi⟩

private theorem casDual {ι : Type} [Fintype ι] (L : Submodule ℂ (Op W))
    (ht : ∀ x ∈ L, (∀ y ∈ L, LinearMap.trace ℂ W (x * y) = 0) → x = 0)
    (b : Basis ι ℂ L) :
    ∃ X Y : ι → Op W, (∀ i, X i ∈ L) ∧ (∀ i, Y i ∈ L) ∧
      (∀ i, LinearMap.trace ℂ W (X i * Y i) = 1) ∧
      (∀ z ∈ L, ∑ i, LinearMap.trace ℂ W (Y i * z) • X i = z) ∧
      (∀ z ∈ L, ∑ i, LinearMap.trace ℂ W (z * X i) • Y i = z) := by
  classical
  obtain ⟨hi, hs⟩ := casPairBijective L ht
  choose y hy using fun i => hs (b.coord i)
  refine ⟨fun i => (b i).val, fun i => (y i).val,
    fun i => (b i).property, fun i => (y i).property, ?_, ?_, ?_⟩
  · intro i
    rw [LinearMap.trace_mul_comm]
    change casPair L (y i) (b i) = 1
    rw [hy, Basis.coord_apply, Basis.repr_self_apply, ite_eq_left rfl]
  · intro z hz
    let x : L := ⟨z,hz⟩
    have he : (∑ i, casPair L (y i) x • b i) = x := by
      simp only [hy, Basis.coord_apply, Basis.sum_repr]
    have hc := congrArg (fun t : L => t.val) he
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hc
    exact hc
  · intro z hz
    let x : L := ⟨z,hz⟩
    have he : (∑ i, casPair L x (b i) • y i) = x := by
      apply hi
      rw [map_sum]
      apply b.ext
      intro j
      simp [map_smul, hy]
    have hc := congrArg (fun t : L => t.val) he
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hc
    exact hc

omit [FiniteDimensional ℂ W] in
private theorem casCycle (A B X Y : Op W) :
    LinearMap.trace ℂ W (Y * (A * X * B)) =
      LinearMap.trace ℂ W (B * Y * A * X) := by
  rw [← mul_assoc Y (A * X) B, LinearMap.trace_mul_comm ℂ _ B]
  simp only [mul_assoc]

-- Expanding the conjugated basis in the original one transfers the inverse
-- conjugation to the trace-dual basis, by cyclicity of trace.
omit [FiniteDimensional ℂ W] in
private theorem casComm {ι : Type} [Fintype ι] (X Y : ι → Op W)
    (A B : Op W) (hAB : A * B = 1) (hBA : B * A = 1)
    (hx : ∀ i, ∑ j, LinearMap.trace ℂ W (Y j * (A * X i * B)) • X j = A * X i * B)
    (hy : ∀ j, ∑ i, LinearMap.trace ℂ W (B * Y j * A * X i) • Y i = B * Y j * A) :
    (∑ i, X i * Y i) * A = A * (∑ i, X i * Y i) := by
  symm
  calc
    _ = ∑ i, (A * X i * B) * (A * Y i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc (A * X i), ← mul_assoc B, hBA, one_mul, mul_assoc]
    _ = ∑ i, ∑ j, LinearMap.trace ℂ W (B * Y j * A * X i) •
          (X j * (A * Y i)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hx i, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_mul_assoc, casCycle]
    _ = ∑ j, X j * (A * (B * Y j * A)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      conv_rhs => rw [← hy j]
      simp only [Finset.mul_sum, mul_smul_comm]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc A, ← mul_assoc A, hAB, one_mul, mul_assoc]

theorem casimir (ρ : Representation ℂ Γ W) (L : Submodule ℂ (Op W))
    (h : ∀ g : Γ, ∀ x ∈ L, ρ g * x * ρ g⁻¹ ∈ L)
    (ht : ∀ x ∈ L, (∀ y ∈ L, LinearMap.trace ℂ W (x * y) = 0) → x = 0)
    (hn : L ≠ ⊥) :
    ∃ C : Op W, (∀ g, C * ρ g = ρ g * C) ∧ LinearMap.trace ℂ W C ≠ 0 ∧
      ∀ K : Submodule ℂ W, (∀ x ∈ L, ∀ w, x w ∈ K) → ∀ w, C w ∈ K := by
  let : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hn
  obtain ⟨X, Y, hX, hY, htr, hx, hy⟩ := casDual L ht (finBasis ℂ L)
  refine ⟨∑ i, X i * Y i, ?_, ?_, ?_⟩
  · intro g
    apply casComm X Y (ρ g) (ρ g⁻¹)
    · rw [← map_mul, mul_inv_cancel, map_one]
    · rw [← map_mul, inv_mul_cancel, map_one]
    · exact fun i => hx _ (h g _ (hX i))
    · intro j
      apply hy
      simpa only [inv_inv] using h g⁻¹ _ (hY j)
  · rw [map_sum]
    simp only [htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := L)).ne'
  · intro K hK w
    rw [LinearMap.sum_apply]
    exact K.sum_mem fun i _ => hK _ (hX i) (Y i w)

end
end Chevalley


namespace Chevalley
open Module Module.End LinearMap
open scoped Classical
noncomputable section
variable {Γ V W : Type} [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]


open Algebra in
theorem diagBasis {s : Op V} (hs : s.IsSemisimple) :
    ∃ (I : Type) (_ : Fintype I) (b : Basis I ℂ V) (μ : I → ℂ),
      ∀ i, s (b i) = μ i • b i := by
  let D := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    s.eigenspaces_iSupIndep hs.iSup_eigenspace_eq_top
  let I := (z : ℂ) × Fin (finrank ℂ (s.eigenspace z))
  let b : Basis I ℂ V := D.collectedBasis fun z => finBasis ℂ (s.eigenspace z)
  exact ⟨I, FiniteDimensional.fintypeBasisIndex b, b, Sigma.fst, fun i =>
    mem_eigenspace_iff.mp (D.collectedBasis_mem _ i)⟩

def mate (s c : Op V) : Prop :=
  ∀ (z : ℂ) (v : V), s v = z • v → c v = starRingEnd ℂ z • v

omit [FiniteDimensional ℂ V] in
theorem mate_base {I : Type} [Fintype I] (b : Basis I ℂ V) (μ : I → ℂ) (s c : Op V)
    (hs : ∀ i, s (b i) = μ i • b i)
    (hc : ∀ i, c (b i) = starRingEnd ℂ (μ i) • b i) : mate s c := by
  intro z v he
  obtain ⟨q, hq⟩ : ∃ q : Polynomial ℂ, ∀ i, q.eval (μ i) = starRingEnd ℂ (μ i) :=
    (Polynomial.exists_eval_eq_iff μ (fun i => starRingEnd ℂ (μ i))).mpr
      (by intro i j hij; rw [hij])
  have eq : Polynomial.aeval s q = c := by
    apply b.ext
    intro i
    rw [aeval_apply_of_mem_apply_eq_smul (hs i), hq, hc]
  by_cases h : ∃ i, μ i = z
  · obtain ⟨i,rfl⟩ := h
    rw [← eq, aeval_apply_of_mem_apply_eq_smul he, hq]
  have hs' (i : I) : b.repr (s v) i = μ i * b.repr v i := by
    have f : (b.coord i).comp s = (μ i) • b.coord i := by
      apply b.ext
      intro j
      by_cases hij : j = i <;> simp [hs, hij]
    exact DFunLike.congr_fun f v
  have hv : v = 0 := by
    apply b.repr.injective
    rw [map_zero]
    ext i
    have ee := hs' i
    rw [he, map_smul, Finsupp.smul_apply, smul_eq_mul] at ee
    have hi : μ i ≠ z := fun e => h ⟨i,e⟩
    exact (mul_eq_zero.mp (show (μ i - z) * b.repr v i = 0 by
      rw [sub_mul, ee, sub_self])).resolve_left (sub_ne_zero.mpr hi)
  rw [hv, map_zero, smul_zero]

theorem mate_exists {s : Op V} (hs : s.IsSemisimple) : ∃ c, mate s c := by
  obtain ⟨I, fi, b, μ, h⟩ := diagBasis hs
  let ν := fun i => starRingEnd ℂ (μ i)
  refine ⟨(Matrix.diagonal ν).toLin b b, mate_base b μ _ _ h ?_⟩
  intro i
  exact mem_eigenspace_iff.mp (hasEigenvector_toLin_diagonal ν i b).1

theorem mate_diff {s c : Op V} (hs : s.IsSemisimple) (hc : mate s c) :
    mate (diff s) (diff c) := by
  obtain ⟨I, fi, b, μ, h⟩ := diagBasis hs
  refine mate_base b.end (fun ij => μ ij.1 - μ ij.2) _ _ ?_ ?_
  · rintro ⟨i,j⟩
    exact b.lie_end_of_apply_eq_smul μ s h i j
  · rintro ⟨i,j⟩
    simp only [map_sub]
    exact b.lie_end_of_apply_eq_smul (fun i => starRingEnd ℂ (μ i)) c
      (fun i => hc _ _ (h i)) i j



theorem mate_poly {s c : Op V} (hs : s.IsSemisimple) (hc : mate s c) :
    c ∈ Algebra.adjoin ℂ ({s} : Set (Op V)) := by
  obtain ⟨I, fi, b, μ, h⟩ := diagBasis hs
  obtain ⟨q, hq⟩ : ∃ q : Polynomial ℂ, ∀ i, q.eval (μ i) = starRingEnd ℂ (μ i) :=
    (Polynomial.exists_eval_eq_iff μ (fun i => starRingEnd ℂ (μ i))).mpr
      (by intro i j hij; rw [hij])
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  refine ⟨q, b.ext fun i => ?_⟩
  change Polynomial.aeval s q (b i) = c (b i)
  rw [aeval_apply_of_mem_apply_eq_smul (h i), hq, hc _ _ (h i)]

structure Twin (x c : Op V) : Prop where
  dec : ∃ n s : Op V, Commute n s ∧ IsNilpotent n ∧ s.IsSemisimple ∧ x = n + s ∧ mate s c

theorem twin_exists (x : Op V) : ∃ c, Twin x c := by
  obtain ⟨n,hn,s,hs,hnil,hss,e⟩ := x.exists_isNilpotent_isSemisimple
  obtain ⟨c,hc⟩ := mate_exists hss
  exact ⟨c, ⟨n, s, Algebra.commute_of_mem_adjoin_singleton_of_commute hs
    (Algebra.commute_of_mem_adjoin_self hn).symm, hnil, hss, e, hc⟩⟩

theorem Twin.adLift {x c : Op V} (ht : Twin x c) : Twin (diff x) (diff c) := by
  obtain ⟨n,s,hns,hn,hs,e,hc⟩ := ht.dec
  refine ⟨⟨diff n, diff s, LieAlgebra.commute_ad_of_commute (R := ℂ) hns,
    LieAlgebra.ad_nilpotent_of_nilpotent (R := ℂ) hn,
    LieAlgebra.ad_isSemisimple_of_isSemisimple hs, ?_, mate_diff hs hc⟩⟩
  rw [e]
  apply LinearMap.ext
  intro v
  change (n + s)*v - v*(n + s) = (n*v - v*n) + (s*v - v*s)
  rw [add_mul, mul_add]
  abel

theorem Twin.traceZero {x c : Op V} (ht : Twin x c)
    (h : LinearMap.trace ℂ V (x * c) = 0) : c = 0 ∧ IsNilpotent x := by
  obtain ⟨n,s,hns,hn,hs,e,hc⟩ := ht.dec
  have hnc : Commute n c := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (mate_poly hs hc) hns
  have hn0 : LinearMap.trace ℂ V (n * c) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent (hnc.isNilpotent_mul_right hn)).eq_zero
  obtain ⟨I, fi, b, μ, hμ⟩ := diagBasis hs
  have he : LinearMap.trace ℂ V (s * c) = ∑ i, (Complex.normSq (μ i) : ℂ) := by
    rw [trace_eq_matrix_trace _ b, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [toMatrix_apply, hc _ _ (hμ i), hμ, ← Complex.mul_conj, mul_comm]
  rw [e, add_mul, map_add, hn0, zero_add, he, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h
  have hz (i : I) : μ i = 0 := Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (μ j))).mp h i
      (Finset.mem_univ i))
  have hs0 : s = 0 := b.ext fun i => by rw [hμ i, hz i, zero_smul, LinearMap.zero_apply]
  refine ⟨b.ext fun i => ?_, ?_⟩
  · rw [hc _ _ (hμ i), hz i, map_zero, zero_smul, LinearMap.zero_apply]
  · rwa [e, hs0, add_zero]



theorem jcPoly {n s x : Op V} (hn : IsNilpotent n) (hs : s.IsSemisimple)
    (hc : Commute n s) (he : x = n + s) : s ∈ Algebra.adjoin ℂ ({x} : Set (Op V)) := by
  obtain ⟨n',hn',s',hs',hnil,hss,e⟩ := x.exists_isNilpotent_isSemisimple
  have hc' : Commute n' s' := Algebra.commute_of_mem_adjoin_singleton_of_commute hs'
    (Algebra.commute_of_mem_adjoin_self hn').symm
  rw [(Module.End.isNilpotent_isSemisimple_unique hn hs hnil hss hc hc' (he.symm.trans e)).2]
  exact hs'

omit [FiniteDimensional ℂ V] in
theorem stablePoly {s x : Op V} {P : Submodule ℂ V} (hp : P ≤ P.comap x)
    (hs : s ∈ Algebra.adjoin ℂ ({x} : Set (Op V))) : P ≤ P.comap s := by
  obtain ⟨q,hq⟩ := Algebra.adjoin_mem_exists_aeval ℂ x hs
  rw [← hq]
  intro a ha
  exact Polynomial.aeval_apply_smul_mem_of_le_comap ha q x hp

theorem Twin.cut {x c : Op V} (ht : Twin x c)
    (P : Submodule ℂ V) (hp : P ≤ P.comap x) :
    ∃ h : P ≤ P.comap c, Twin (x.restrict hp) (c.restrict h) := by
  obtain ⟨n,s,hns,hn,hs,e,hc⟩ := ht.dec
  have hsp := stablePoly hp (jcPoly hn hs hns e)
  have hnp : P ≤ P.comap n := by
    intro a ha
    have en : n = x - s := by rw [e, add_sub_cancel_right]
    change n a ∈ P
    rw [en]
    exact P.sub_mem (hp ha) (hsp ha)
  have hcp := stablePoly hsp (mate_poly hs hc)
  refine ⟨hcp, ⟨n.restrict hnp, s.restrict hsp, ?_,
    Module.End.isNilpotent.restrict (p := P) hnp hn,
    hs.restrict ((s.mem_invtSubmodule).mpr hsp), ?_, ?_⟩⟩
  · show n.restrict hnp * s.restrict hsp = s.restrict hsp * n.restrict hnp
    ext a
    exact DFunLike.congr_fun hns.eq (a : V)
  · ext a
    exact DFunLike.congr_fun e (a : V)
  · intro z a ha
    apply Subtype.ext
    exact hc z a.val (congrArg Subtype.val ha)

theorem Twin.range_le {x c : Op V} (ht : Twin x c)
    (K : Submodule ℂ V) (h : ∀ a, x a ∈ K) : ∀ a, c a ∈ K := by
  obtain ⟨n,s,hns,hn,hs,e,hc⟩ := ht.dec
  have aux (j : ℕ) (a : V) (z : ℂ) (hz : z ≠ 0) (ha : s a = z • a)
      (he : (n^j) a = 0) : a ∈ K := by
    induction j generalizing a with
    | zero =>
      have ea : a = 0 := by simpa using he
      rw [ea]
      exact K.zero_mem
    | succ j ih =>
      have hs' : s (n a) = z • n a := by
        calc
          _ = n (s a) := DFunLike.congr_fun hns.eq.symm a
          _ = _ := by rw [ha, map_smul]
      rw [pow_succ] at he
      have hna := ih (n a) hs' he
      have hx := h a
      rw [e, LinearMap.add_apply, ha] at hx
      exact (K.smul_mem_iff hz).mp ((K.add_mem_iff_right hna).mp hx)
  obtain ⟨I, fi, b, μ, hμ⟩ := diagBasis hs
  obtain ⟨j, hj⟩ := hn
  have hle : ⊤ ≤ K.comap c := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change c (b i) ∈ K
    rw [hc _ _ (hμ i)]
    by_cases hz : μ i = 0
    · simp [hz]
    exact K.smul_mem _ (aux j (b i) (μ i) hz (hμ i) (by rw [hj]; rfl))
  exact fun a => hle (Submodule.mem_top (R := ℂ) (x := a))



structure Compatible (ρ : Representation ℂ Γ V) (σ : Representation ℂ Γ W)
    (H : Submodule ℂ (Op V)) (f : Op V →ₗ[ℂ] Op W) : Prop where
  alg : ∀ x ∈ H, x ∈ Algebra.adjoin ℂ (Set.range ρ)
  stab : ∀ g, ∀ x ∈ H, ρ g * x * ρ g⁻¹ ∈ H
  eqv : ∀ g, ∀ x ∈ H, f (ρ g * x * ρ g⁻¹) = σ g * f x * σ g⁻¹
  closed : ∀ x ∈ H, ∀ y ∈ H, x * y - y * x ∈ H
  bracket : ∀ x ∈ H, ∀ y ∈ H, f (x * y - y * x) = f x * f y - f y * f x
  paired : ∀ x ∈ H, ∃ c ∈ H, Twin x c ∧ Twin (f x) (f c)

def dark (H : Submodule ℂ (Op V)) (f : Op V →ₗ[ℂ] Op W) :
    Submodule ℂ (Op V) :=
  closedSpace {x | x ∈ H ∧
    (∀ y ∈ H, f y = 0 → LinearMap.trace ℂ V (x*y) = 0) ∧
    ∀ y ∈ H, LinearMap.trace ℂ W (f x * f y) = 0} (⟨H.zero_mem, by simp, by simp⟩) (by
    rintro x y ⟨hx,hx',hx''⟩ ⟨hy,hy',hy''⟩
    refine ⟨H.add_mem hx hy, ?_, ?_⟩
    · intro a ha hfa
      rw [add_mul, map_add, hx' a ha hfa, hy' a ha hfa, add_zero]
    · intro a ha
      rw [map_add, add_mul, map_add, hx'' a ha, hy'' a ha, add_zero]) (by
    rintro a x ⟨hx,hx',hx''⟩
    refine ⟨H.smul_mem a hx, ?_, ?_⟩
    · intro z hz hfz
      rw [smul_mul_assoc, map_smul, hx' z hz hfz, smul_zero]
    · intro z hz
      rw [map_smul, smul_mul_assoc, map_smul, hx'' z hz, smul_zero])

omit [FiniteDimensional ℂ V] in
theorem trCon (ρ : Representation ℂ Γ V) (g : Γ) (x y : Op V) :
    LinearMap.trace ℂ V (ρ g * x * ρ g⁻¹ * y) =
    LinearMap.trace ℂ V (x * (ρ g⁻¹ * y * ρ g⁻¹⁻¹)) := by
  rw [inv_inv, mul_assoc (ρ g) x, mul_assoc (ρ g), trace_mul_comm ℂ (ρ g)]
  simp only [mul_assoc]

omit [FiniteDimensional ℂ V] in
theorem trBra (x y z : Op V) :
    LinearMap.trace ℂ V ((x*y-y*x)*z) = LinearMap.trace ℂ V (x*(y*z-z*y)) := by
  rw [sub_mul, mul_sub, map_sub, map_sub, mul_assoc, mul_assoc,
    LinearMap.trace_mul_comm ℂ y (x*z), mul_assoc]

variable {ρ : Representation ℂ Γ V} {σ : Representation ℂ Γ W}
  {H : Submodule ℂ (Op V)} {f : Op V →ₗ[ℂ] Op W}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem darkStable (d : Compatible ρ σ H f) (g : Γ) (x : Op V)
    (hx : x ∈ dark H f) : ρ g * x * ρ g⁻¹ ∈ dark H f := by
  refine ⟨d.stab g x hx.1, ?_, ?_⟩
  · intro y hy hf
    rw [trCon]
    apply hx.2.1 _ (d.stab g⁻¹ y hy)
    rw [d.eqv g⁻¹ y hy, hf, mul_zero, zero_mul]
  · intro y hy
    rw [d.eqv g x hx.1, trCon, ← d.eqv g⁻¹ y hy]
    exact hx.2.2 _ (d.stab g⁻¹ y hy)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem darkLie (d : Compatible ρ σ H f) (x : Op V)
    (hx : x ∈ dark H f) (y : Op V) (hy : y ∈ dark H f) : x*y-y*x ∈ dark H f := by
  refine ⟨d.closed x hx.1 y hy.1, ?_, ?_⟩
  · intro z hz he
    rw [trBra]
    apply hx.2.1 _ (d.closed y hy.1 z hz)
    rw [d.bracket y hy.1 z hz, he, zero_mul, mul_zero, sub_zero]
  · intro z hz
    rw [d.bracket x hx.1 y hy.1, trBra, ← d.bracket y hy.1 z hz]
    exact hx.2.2 _ (d.closed y hy.1 z hz)

theorem darkNil (d : Compatible ρ σ H f) (x : Op V) (hx : x ∈ dark H f) :
    IsNilpotent x := by
  obtain ⟨c,hc,ht,hu⟩ := d.paired x hx.1
  have hz := (hu.traceZero (hx.2.2 c hc)).1
  exact (ht.traceZero (hx.2.1 c hc hz)).2



omit [FiniteDimensional ℂ W] in
theorem imageNondeg (hz : ∀ x ∈ dark H f, x = 0) :
    ∀ x ∈ H.map f, (∀ y ∈ H.map f, LinearMap.trace ℂ W (x*y) = 0) → x = 0 := by
  let N := H ⊓ LinearMap.ker f
  have hN : ∀ x ∈ N, (∀ y ∈ N, LinearMap.trace ℂ V (x*y) = 0) → x = 0 := by
    intro x hx he
    refine hz x ⟨hx.1, fun y hy e => he y ⟨hy,e⟩, ?_⟩
    intro y _
    rw [show f x = 0 from hx.2, zero_mul, map_zero]
  rintro _ ⟨x,hx,rfl⟩ he
  let φ : Module.Dual ℂ N := {
    toFun := fun y => LinearMap.trace ℂ V (x * (y : Op V))
    map_add' := fun a b => by rw [Submodule.coe_add, mul_add, map_add]
    map_smul' := fun a b => by
      simp only [Submodule.coe_smul_of_tower, mul_smul_comm, map_smul, RingHom.id_apply] }
  obtain ⟨k,hk⟩ := (casPairBijective N hN).2 φ
  have h' : x - k.val = 0 := by
    refine hz _ ⟨H.sub_mem hx k.property.1, ?_, ?_⟩
    · intro y hy ey
      have hxy : LinearMap.trace ℂ V (k.val * y) = LinearMap.trace ℂ V (x * y) :=
        LinearMap.congr_fun hk ⟨y,hy,ey⟩
      rw [sub_mul, map_sub, hxy, sub_self]
    · intro y hy
      rw [map_sub, show f k.val = 0 from k.property.2, sub_zero]
      exact he (f y) ⟨y,hy,rfl⟩
  rw [sub_eq_zero.mp h']
  exact k.property.2

theorem gain (d : Compatible ρ σ H f) (hz : ∀ x ∈ dark H f, x = 0)
    (hn : ¬∀ x ∈ H, f x = 0) (K : Submodule ℂ W)
    (hK : ∀ x ∈ H, ∀ w, f x w ∈ K) :
    ∃ C : Op W, (∀ g, C * σ g = σ g * C) ∧
      LinearMap.trace ℂ W C ≠ 0 ∧ ∀ w, C w ∈ K := by
  have h : ∀ g : Γ, ∀ x ∈ H.map f, σ g * x * σ g⁻¹ ∈ H.map f := by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,d.stab g x hx,d.eqv g x hx⟩
  have hne : H.map f ≠ ⊥ := by
    intro he
    apply hn
    intro x hx
    have hx' : f x ∈ H.map f := ⟨x,hx,rfl⟩
    rw [he] at hx'
    exact hx'
  obtain ⟨C, hC, ht, hm⟩ := casimir σ (H.map f) h (imageNondeg hz) hne
  refine ⟨C,hC,ht,hm K ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hK _ hx



section
omit [FiniteDimensional ℂ V]

theorem adj_val (r : Representation ℂ Γ V) (g : Γ) (x : Op V) :
    adj r g x = r g * x * r g⁻¹ := rfl

theorem adj_mul (r : Representation ℂ Γ V) (g : Γ) (x y : Op V) :
    adj r g (x * y) = adj r g x * adj r g y := by
  rw [adj_val, adj_val, adj_val, mul_assoc (r g * x) (r g⁻¹),
    ← mul_assoc (r g⁻¹), ← mul_assoc (r g⁻¹), ← map_mul, inv_mul_cancel,
    map_one, one_mul]
  simp only [mul_assoc]

theorem diff_adj (r : Representation ℂ Γ V) (g : Γ) (x : Op V) :
    diff (adj r g x) = adj (adj r) g (diff x) := by
  apply LinearMap.ext
  intro y
  change adj r g x * y - y * adj r g x =
    adj r g (x * adj r g⁻¹ y - adj r g⁻¹ y * x)
  have he : adj r g (adj r g⁻¹ y) = y := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  rw [map_sub, adj_mul, adj_mul, he]

theorem dd_adj (r : Representation ℂ Γ V) (g : Γ) (x : Op V) :
    dd (r g * x * r g⁻¹) = adj (adj r) g * dd x * adj (adj r) g⁻¹ := by
  unfold dd
  rw [← adj_val, diff_adj, diff_adj, adj_val]

theorem diff_br (x y : Op V) :
    diff (x*y-y*x) = diff x * diff y - diff y * diff x := by
  apply LinearMap.ext
  intro z
  change (x*y-y*x)*z-z*(x*y-y*x) =
    x*(y*z-z*y)-(y*z-z*y)*x-(y*(x*z-z*x)-(x*z-z*x)*y)
  noncomm_ring

theorem dd_br (x y : Op V) : dd (x*y-y*x) = dd x * dd y - dd y * dd x := by
  unfold dd
  rw [diff_br, diff_br]

def deriv2 (V : Type) [AddCommGroup V] [Module ℂ V] :
    Op V →ₗ[ℂ] Op (Op (Op V)) :=
  let D (M : Type) [AddCommGroup M] [Module ℂ M] : Op M →ₗ[ℂ] Op (Op M) :=
    { toFun := diff
      map_add' := fun x y => by
        apply LinearMap.ext
        intro z
        change (x+y)*z-z*(x+y) = (x*z-z*x) + (y*z-z*y)
        rw [add_mul, mul_add]
        abel
      map_smul' := fun a x => by
        apply LinearMap.ext
        intro z
        change (a • x)*z-z*(a • x) = a • (x*z-z*x)
        rw [smul_mul_assoc, mul_smul_comm, smul_sub] }
  (D (Op V)).comp (D V)

end


def tangent (ρ : Representation ℂ Γ V) (Y K : Submodule ℂ (Op (Op V))) :
    Submodule ℂ (Op V) :=
  closedSpace {x | x ∈ Algebra.adjoin ℂ (Set.range ρ) ∧ admiss Y K x} (by
    refine ⟨zero_mem _, ?_⟩
    intro y _
    change deriv2 V 0 y ∈ K
    rw [map_zero, LinearMap.zero_apply]
    exact K.zero_mem) (by
    rintro x z ⟨hx,hx'⟩ ⟨hz,hz'⟩
    refine ⟨add_mem hx hz, ?_⟩
    intro y hy
    change deriv2 V (x + z) y ∈ K
    rw [map_add]
    exact K.add_mem (hx' y hy) (hz' y hy)) (by
    rintro a x ⟨hx,hx'⟩
    refine ⟨(Algebra.adjoin ℂ (Set.range ρ)).smul_mem hx a, ?_⟩
    intro y hy
    change deriv2 V (a • x) y ∈ K
    rw [map_smul]
    exact K.smul_mem a (hx' y hy))

theorem Twin.closed {x c : Op V} (ht : Twin x c)
    (A : Subalgebra ℂ (Op V)) (hx : x ∈ A) : c ∈ A := by
  obtain ⟨n,s,hns,hn,hs,e,hc⟩ := ht.dec
  have he : s ∈ A := Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx) (jcPoly hn hs hns e)
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr he) (mate_poly hs hc)

variable {Y K : Submodule ℂ (Op (Op V))}

omit [FiniteDimensional ℂ V] in
theorem tangentLie (hk : K ≤ Y) (x : Op V) (hx : x ∈ tangent ρ Y K)
    (y : Op V) (hy : y ∈ tangent ρ Y K) : x*y-y*x ∈ tangent ρ Y K := by
  refine ⟨sub_mem (mul_mem hx.1 hy.1) (mul_mem hy.1 hx.1), ?_⟩
  intro z hz
  rw [dd_br]
  exact K.sub_mem (hx.2 _ (hk (hy.2 z hz))) (hy.2 _ (hk (hx.2 z hz)))

omit [FiniteDimensional ℂ V] in
theorem tangentCon (hk : K ≤ Y) (h0 : ∀ g, ∀ y ∈ Y, adj (adj ρ) g y - y ∈ K)
    (hy : ∀ g, ∀ y ∈ Y, adj (adj ρ) g y ∈ Y)
    (g : Γ) (x : Op V) (hx : x ∈ tangent ρ Y K) :
    ρ g * x * ρ g⁻¹ ∈ tangent ρ Y K := by
  have hm (a : Γ) : ρ a ∈ Algebra.adjoin ℂ (Set.range ρ) := Algebra.subset_adjoin ⟨a,rfl⟩
  refine ⟨mul_mem (mul_mem (hm g) hx.1) (hm g⁻¹),?_⟩
  intro y hey
  rw [dd_adj, mul_apply_eq_comp, mul_apply_eq_comp]
  have e := hx.2 _ (hy g⁻¹ y hey)
  exact (K.sub_mem_iff_left e).mp (h0 g _ (hk e))



omit [FiniteDimensional ℂ V] in
theorem makeAction (r : Representation ℂ Γ V) (P : Submodule ℂ V)
    (h : ∀ g, ∀ y ∈ P, r g y ∈ P) :
    ∃ τ : Representation ℂ Γ P, ∀ g (y : P), (τ g y : V) = r g y := by
  let τ : Representation ℂ Γ P := {
    toFun := fun g => (r g).restrict (p := P) (fun {y} hy => h g y hy)
    map_one' := by
      apply LinearMap.ext
      intro y
      apply Subtype.ext
      change r 1 y.val = y.val
      rw [map_one, one_apply_eq_self]
    map_mul' := fun g k => by
      apply LinearMap.ext
      intro y
      apply Subtype.ext
      change r (g*k) y.val = (r g * r k) y.val
      rw [map_mul] }
  exact ⟨τ,fun _ _ => rfl⟩

theorem retraction {T : Type} [AddCommGroup T] [Module ℂ T] (U : Submodule ℂ T) :
    ∃ p : T →ₗ[ℂ] U, p.comp U.subtype = LinearMap.id :=
  U.subtype.exists_leftInverse_of_injective U.ker_subtype

omit [FiniteDimensional ℂ V] in
theorem makeD (ρ : Representation ℂ Γ V) (hk : K ≤ Y) :
    ∃ F : Op V →ₗ[ℂ] Op Y, ∀ x ∈ tangent ρ Y K, ∀ y : Y, (F x y : Op (Op V)) = dd x y := by
  obtain ⟨p,hp⟩ := retraction (T := Op (Op V)) Y
  let F : Op V →ₗ[ℂ] Op Y := {
    toFun := fun x => p.comp ((deriv2 V x).comp Y.subtype)
    map_add' := fun a b => by
      apply LinearMap.ext
      intro y
      simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply]
    map_smul' := fun a b => by
      apply LinearMap.ext
      intro y
      simp only [map_smul, LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply] }
  refine ⟨F,?_⟩
  intro x hx y
  let w : Y := ⟨dd x y,hk (hx.2 y y.property)⟩
  exact congrArg Subtype.val (LinearMap.congr_fun hp w)

theorem makePair (hk : K ≤ Y)
    (F : Op V →ₗ[ℂ] Op Y)
    (hF : ∀ x ∈ tangent ρ Y K, ∀ y : Y, (F x y : Op (Op V)) = dd x y)
    (x : Op V) (hx : x ∈ tangent ρ Y K) :
    ∃ c ∈ tangent ρ Y K, Twin x c ∧ Twin (F x) (F c) := by
  obtain ⟨c,hc⟩ := twin_exists x
  have hu : Y ≤ Y.comap (dd x) := fun _ hy => hk (hx.2 _ hy)
  obtain ⟨hv,het⟩ := hc.adLift.adLift.cut Y (show Y ≤ Y.comap (dd x) from hu)
  have hm : c ∈ tangent ρ Y K := by
    refine ⟨hc.closed _ hx.1,?_⟩
    have e := het.range_le (K.comap Y.subtype) (fun y => hx.2 y y.property)
    intro y hy
    exact e ⟨y,hy⟩
  refine ⟨c, hm, hc, ?_⟩
  have ex : F x = (dd x).restrict hu :=
    LinearMap.ext fun y => Subtype.ext (hF x hx y)
  have ec : F c = (dd c).restrict hv :=
    LinearMap.ext fun y => Subtype.ext (hF c hm y)
  rw [ex, ec]
  exact het



theorem assembleCompatible (hk : K ≤ Y) (h0 : ∀ g, ∀ y ∈ Y, adj (adj ρ) g y - y ∈ K)
    (hy : ∀ g, ∀ y ∈ Y, adj (adj ρ) g y ∈ Y)
    (τ : Representation ℂ Γ Y) (ht : ∀ g (y : Y), (τ g y : Op (Op V)) = adj (adj ρ) g y)
    (F : Op V →ₗ[ℂ] Op Y)
    (hF : ∀ x ∈ tangent ρ Y K, ∀ y : Y, (F x y : Op (Op V)) = dd x y) :
    Compatible ρ τ (tangent ρ Y K) F := by
  refine ⟨fun x hx => hx.1, tangentCon hk h0 hy, ?_, tangentLie hk, ?_, makePair hk F hF⟩
  · intro g x hx
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    rw [hF _ (tangentCon hk h0 hy g x hx) y, dd_adj]
    simp only [mul_apply_eq_comp, ht, hF x hx]
  · intro x hx z hz
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    rw [hF _ (tangentLie hk x hx z hz) y, dd_br]
    change dd x (dd z y) - dd z (dd x y) =
      ((F x (F z y) : Y) : Op (Op V)) - ((F z (F x y) : Y) : Op (Op V))
    rw [hF x hx, hF z hz, hF z hz, hF x hx]

theorem adjointSS (ρ : Representation ℂ Γ V) (hρ : gs ρ)
    (hf : ∀ (Y K : Submodule ℂ (Op (Op V))), K ≤ Y →
      (∀ g : Γ, ∀ y ∈ Y, adj (adj ρ) g y - y ∈ K) →
      (∀ x : Op V, x ∈ Algebra.adjoin ℂ (Set.range ρ) → admiss Y K x → ∀ y ∈ Y, dd x y = 0) →
      ∀ y ∈ Y, (Set.range (fun g : Γ => adj (adj ρ) g y)).Finite) :
    gs (adj ρ) := by
  apply minimalFinish
  intro Y K hk h0 hy
  obtain ⟨τ,ht⟩ := makeAction (adj (adj ρ)) Y hy
  obtain ⟨F,hF⟩ := makeD ρ hk
  have d := assembleCompatible hk h0 hy τ ht F hF
  by_cases ho : ∀ x ∈ tangent ρ Y K, F x = 0
  · left
    apply hf Y K hk h0
    intro x hx ha y hey
    have hx' : x ∈ tangent ρ Y K := ⟨hx,ha⟩
    have he := hF x hx' ⟨y,hey⟩
    rw [ho x hx', LinearMap.zero_apply] at he
    exact he.symm
  · right
    have hz := normalNil ρ hρ (dark (tangent ρ Y K) F)
      (fun x hx => hx.1.1) (darkStable d) (darkLie d) (darkNil d)
    have hm : ∀ x ∈ tangent ρ Y K, ∀ w, F x w ∈ K.comap Y.subtype := by
      intro x hx w
      change (F x w : Op (Op V)) ∈ K
      rw [hF x hx]
      exact hx.2 w w.property
    obtain ⟨C,hC,htr,hr⟩ := gain d hz ho (K.comap Y.subtype) hm
    exact shrink (adj (adj ρ)) Y K hk τ ht C hC htr hr

end
end Chevalley

theorem Conjectures.Liuxiv.ChevalleyChar0TensorSs : (∀ (Γ V W : Type) [Group Γ] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Γ V) (σ : Representation ℂ Γ W),
  IsSemisimpleModule (MonoidAlgebra ℂ Γ) ρ.asModule →
  IsSemisimpleModule (MonoidAlgebra ℂ Γ) σ.asModule →
  IsSemisimpleModule (MonoidAlgebra ℂ Γ) (ρ.tprod σ).asModule ∧
  IsSemisimpleModule (MonoidAlgebra ℂ Γ) ρ.dual.asModule ∧
  IsSemisimpleModule (MonoidAlgebra ℂ Γ) (ρ.linHom σ).asModule) := by
  apply Chevalley.finish
  intro Γ V _ _ _ _ ρ hρ
  exact Chevalley.adjointSS ρ hρ (Chevalley.finiteOrbit ρ)

