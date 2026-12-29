import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.CoefficientRings
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.ConstantDescent
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.FixedFields
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.GeometricLine
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.RationalLifting

section WLOnePlace

noncomputable section
open scoped Classical
namespace WL

/-! The remaining one-place assertion is uniform in all larger finite
realizations of a finite set of constants. This quantifier order is
essential for a single common ramified extension. -/

open IntermediateField

def OnePlace (p : ℕ) (W : Type) [CommRing W] : Prop :=
  ∀ {B k E H : Type} [CommRing B] [Algebra W B] [IsNoetherianRing B]
    [IsAdicComplete (Ideal.span {(p : B)}) B] [Field k] [Finite k] [CharP k p]
    [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    [Group H] [Finite H]
    (r : B →+* k), Function.Surjective r → RingHom.ker r = Ideal.span {(p : B)} →
    ∀ θ : AG E →* H, Function.Surjective θ →
      (∃ S : Finset (AlgebraicClosure E), ∀ g : AG E, (∀ x ∈ S, g x = x) → θ g = 1) →
    ∀ (M : Type) [NontriviallyNormedField M] [CharZero M] [Algebra W M]
      [Algebra.IsAlgebraic W M], Function.Injective (algebraMap W M) →
    ∀ (red : M → k), ResidueLaws red → ∀ (ι : B →+* M),
      (∀ b, ‖ι b‖ ≤ 1 ∧ red (ι b) = r b) →
    ∀ (J C Γ κ : Type) [Field J] [Field C] [Algebra J C] [Algebra.IsAlgebraic J C]
      [IsAlgClosed C] [Algebra M C] [Algebra.IsAlgebraic M C]
      [LinearOrderedCommGroupWithZero Γ] [Field κ] [CharP κ p]
      (σ : Gal(C/J)) (v : Valuation C Γ) (q m : ℕ), FullCycles σ →
      0 < m → q^m = Nat.card k → Scale p q σ v κ →
      (∀ b : C, σ b = b → v b ≤ 1 → ∃ a : M, algebraMap M C a = b ∧
        ‖a‖ ≤ 1 ∧ (v b < 1 → ‖a‖ < 1)) →
      (∀ d : ℕ, 0 < d → ∃ η : C, IsPrimitiveRoot η (Nat.card k ^ d - 1) ∧
        ∀ a : C, a ∈ M⟮η⟯ ↔ (σ^(m*d)) a = a) →
      ∃ S : Finset M, ∀ (R : Type) [CommRing R] [Algebra W R]
        (A : TensorRealization W R r red S),
        ∃ d : PowerSeries (TensorProduct W B R), PowerSeries.X ∣ d ∧
          PowerSeries.map A.s d ≠ 0 ∧ LiftAt p A.s d θ

end WL

end

end WLOnePlace

section WLSeriesRoot

/-! A primitive root of unity whose reduction distinguishes every step
in a prescribed orbit, including the case of a trivial period. -/

namespace WL.Constants
open IsLocalRing

variable {W k₀ F C : Type} [CommRing W] [Field k₀] [Field F] [Field C]
    [Algebra F C] [Algebra W C] [IsLocalRing (O W C)] [Algebra k₀ (Res W C)]
    {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)

theorem tower_unit [Finite k₀] [IsAlgClosed C] [CharZero C] {m d : ℕ}
    (hm : 0 < m) (hd : 0 < d) :
    ∃ z : O W C, IsPrimitiveRoot z (Nat.card k₀ ^ (m*d) - 1) ∧
      IsPrimitiveRoot (residue (O W C) z) (Nat.card k₀ ^ (m*d) - 1) ∧
      (c.Φ^(m*d)) z = z ∧
      Function.Injective (fun i : Fin d => residue (O W C) (((c.Φ^m)^i.val) z)) := by
  obtain ⟨z,hz,hr,he,hi⟩ := c.periodic_root (Nat.mul_pos hm hd)
  refine ⟨z,hz,hr,he,?_⟩
  let f (i : Fin d) : Fin (m*d) := ⟨m*i.val,Nat.mul_lt_mul_of_pos_left i.isLt hm⟩
  have hf : Function.Injective f := fun i j h => Fin.ext (Nat.eq_of_mul_eq_mul_left hm (congrArg Fin.val h))
  intro i j h
  apply hf
  apply hi
  change residue (O W C) ((c.Φ^(m*i.val)) z) = residue (O W C) ((c.Φ^(m*j.val)) z)
  rw [pow_mul,pow_mul]
  exact h

end WL.Constants

end WLSeriesRoot

section WLSeriesTower

/-! Adjoining one element of a given orbit length generates precisely
the corresponding fixed field. Its first powers form a basis. -/

namespace WL
open IntermediateField

variable {F C : Type} [Field F] [Field C] [Algebra F C]

theorem fixed_adjoin (σ : Gal(C/F)) {m d : ℕ} (hd : 0 < d) (η : C)
    (hη : (σ^(m*d)) η = η)
    (hi : Function.Injective (fun i : Fin d => ((σ^m)^i.val) η)) :
    ∀ x : C, x ∈ adjoin (frobField σ m) {η} ↔ (σ^(m*d)) x = x := by
  intro x
  have hη' : ((σ^m)^d) η = η := by rwa [← pow_mul]
  rw [pow_mul]
  constructor
  · intro hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact (Set.mem_singleton_iff.mp hx).symm ▸ hη'
    | algebraMap x => exact fixed_pow ((mem_frobField σ m x).mp x.2) d
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | inv x _ hx => rw [map_inv₀,hx]
    | mul x y _ _ hx hy => rw [map_mul,hx,hy]
  · intro hx
    obtain ⟨w,hw,he⟩ := orbit_interpolate (σ^m) η hd hη' hi x hx
    let M := frobField σ m
    let E := adjoin M {η}
    rw [← he]
    apply E.sum_mem
    intro i _
    exact E.mul_mem (pow_mem (mem_adjoin_simple_self _ _) i.val) (E.algebraMap_mem ⟨w i,hw i⟩)

theorem fixed_degree (σ : Gal(C/F)) {m d : ℕ} (hd : 0 < d) (η : C)
    (hη : (σ^(m*d)) η = η)
    (hi : Function.Injective (fun i : Fin d => ((σ^m)^i.val) η)) :
    Module.finrank (frobField σ m) (adjoin (frobField σ m) {η}) = d := by
  let M := frobField σ m
  let E := adjoin M {η}
  let b : E := ⟨η,mem_adjoin_simple_self _ _⟩
  let P := Fintype.linearCombination M (fun i : Fin d => b^i.val)
  have hp (w : Fin d → M) : (P w : C) = ∑ i, η^i.val * (w i : C) := by
    unfold P
    rw [Fintype.linearCombination_apply,IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def,IntermediateField.coe_mul,IntermediateField.coe_pow,mul_comm]
    rfl
  have hsur : Function.Surjective P := by
    intro x
    have hx := (fixed_adjoin σ hd η hη hi x).mp x.2
    have hη' : ((σ^m)^d) η = η := by rwa [← pow_mul]
    rw [pow_mul] at hx
    obtain ⟨w,hw,he⟩ := orbit_interpolate (σ^m) η hd hη' hi x hx
    exact ⟨fun i => ⟨w i,hw i⟩,Subtype.ext ((hp _).trans he)⟩
  have hinj : Function.Injective P := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hz := hp w
    rw [hw,IntermediateField.coe_zero] at hz
    have h (i : Fin d) : ∑ j, (((σ^m)^i.val) η)^j.val * (w j : C) = 0 := by
      have hh := congrArg ((σ^m)^i.val) hz.symm
      have hf (j : Fin d) : (σ^m) (w j : C) = w j := (w j).2
      simp only [map_sum,map_mul,map_pow,fixed_pow (hf _),map_zero] at hh
      exact hh
    have he := Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
      (v := fun i => (w i : C)) hi h
    exact funext fun i => Subtype.ext (congrFun he i)
  rw [← (LinearEquiv.ofBijective P ⟨hinj,hsur⟩).finrank_eq,Module.finrank_pi,Fintype.card_fin]

end WL

end WLSeriesTower

section WLSeriesGenerator

/-! The finite layers of the Frobenius tower are cyclotomic and have
the prescribed degree. -/

namespace WL.Constants
open IsLocalRing IntermediateField

variable {W k₀ F C : Type} [CommRing W] [Field k₀] [Field F] [Field C]
    [Algebra F C] [Algebra W C] [IsLocalRing (O W C)] [Algebra k₀ (Res W C)]
    {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)

theorem tower_generator_full [Finite k₀] [IsAlgClosed C] [CharZero C] {m d : ℕ}
    (hm : 0 < m) (hd : 0 < d) :
    ∃ z : O W C, IsPrimitiveRoot (z : C) (Nat.card k₀ ^ (m*d) - 1) ∧
      IsPrimitiveRoot (residue (O W C) z) (Nat.card k₀ ^ (m*d) - 1) ∧
      (∀ i j : ℕ, residue (O W C) (((c.Φ^m)^i) z) =
        residue (O W C) (((c.Φ^m)^j) z) ↔ Nat.ModEq d i j) ∧
      (∀ x : C, x ∈ adjoin (frobField c.φ m) {(z : C)} ↔ (c.φ^(m*d)) x = x) ∧
      Module.finrank (frobField c.φ m) (adjoin (frobField c.φ m) {(z : C)}) = d := by
  obtain ⟨z,hz,hr,he,hi⟩ := c.tower_unit hm hd
  have he' : (c.φ^(m*d)) (z : C) = z := by rw [← c.Φ_pow,he]
  have hi' : Function.Injective (fun i : Fin d => ((c.φ^m)^i.val) (z : C)) := by
    intro i j h
    apply hi
    apply congrArg (residue (O W C))
    apply Subtype.ext
    rw [← pow_mul,← pow_mul,c.Φ_pow,c.Φ_pow,pow_mul,pow_mul]
    exact h
  refine ⟨z,hz.map_of_injective (f := algebraMap (O W C) C) Subtype.coe_injective,hr,?_,
    fixed_adjoin c.φ hd z he' hi',fixed_degree c.φ hd z he' hi'⟩
  have h (k : ℕ) : ((c.Φ^m)^k) z = ((c.Φ^m)^(k % d)) z := by
    have h₀ : ((c.Φ^m)^d) z = z := by rw [← pow_mul,he]
    have hf (n : ℕ) : (((c.Φ^m)^d)^n) z = z := by
      induction n with
      | zero => rw [pow_zero,AlgEquiv.one_apply]
      | succ n ih => rw [pow_succ',AlgEquiv.mul_apply,ih,h₀]
    conv_lhs => rw [← Nat.mod_add_div k d,pow_add,pow_mul,AlgEquiv.mul_apply,hf]
  intro i j
  rw [h i,h j]
  exact ⟨fun e => congrArg Fin.val
    (hi (a₁ := ⟨i % d,Nat.mod_lt _ hd⟩) (a₂ := ⟨j % d,Nat.mod_lt _ hd⟩) e),
    fun e => congrArg (fun t : ℕ => residue (O W C) (((c.Φ^m)^t) z)) e⟩

theorem tower_generator [Finite k₀] [IsAlgClosed C] [CharZero C] {m d : ℕ}
    (hm : 0 < m) (hd : 0 < d) :
    ∃ η : C, IsPrimitiveRoot η (Nat.card k₀ ^ (m*d) - 1) ∧
      (∀ x : C, x ∈ adjoin (frobField c.φ m) {η} ↔ (c.φ^(m*d)) x = x) ∧
      Module.finrank (frobField c.φ m) (adjoin (frobField c.φ m) {η}) = d := by
  obtain ⟨z,hz,_,_,hm',hd'⟩ := c.tower_generator_full hm hd
  exact ⟨z,hz,hm',hd'⟩

end WL.Constants

end WLSeriesGenerator

section WLSeriesPlace

/-! Apply the one-place statement to a Frobenius fixed field. Its
reduction and the valuations come from the same constant field. -/

namespace WL.Constants
open IsLocalRing

variable {p : ℕ} {W k₀ F C : Type}
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [CharZero W] [IsAdicComplete (Ideal.span {(p : W)}) W] [Field k₀] [Finite k₀] [CharP k₀ p]
    [Field F] [Algebra W F] [IsFractionRing W F] [Field C] [Algebra F C] [Algebra W C]
    [IsScalarTower W F C] [Algebra.IsAlgebraic F C] [CharZero C] [IsAlgClosed C]
    [ValuationRing (O W C)] [IsFractionRing (O W C) C] [Algebra k₀ (Res W C)]
    {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)
    (hr₀ : Function.Surjective r₀) (hk₀ : RingHom.ker r₀ = Ideal.span {(p : W)})

theorem place (one : OnePlace p W)
    {B k E H : Type} [CommRing B] [Algebra W B] [IsNoetherianRing B]
    [IsAdicComplete (Ideal.span {(p : B)}) B] [Field k] [Finite k] [Algebra k₀ k]
    [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    [Group H] [Finite H] {r : B →+* k}
    (hr : Function.Surjective r) (hk : RingHom.ker r = Ideal.span {(p : B)})
    (θ : AG E →* H) (hθ : Function.Surjective θ)
    (hf : ∃ S : Finset (AlgebraicClosure E), ∀ g : AG E, (∀ x ∈ S, g x = x) → θ g = 1)
    (ι : B →ₐ[W] C) (κ : k →ₐ[k₀] Res W C)
    (hικ : ∀ b : B, ∃ h : ι b ∈ integralClosure W C, residue (O W C) ⟨ι b,h⟩ = κ (r b))
    (hιφ : ∀ b, (c.φ ^ Module.finrank k₀ k) (ι b) = ι b) :
    let M := frobField c.φ (Module.finrank k₀ k)
    let := subfieldNorm F C hr₀ hk₀ M
    ∃ S : Finset M, ∀ (R : Type) [CommRing R] [Algebra W R]
      (A : TensorRealization W R r (subred M κ) S),
      ∃ d : PowerSeries (TensorProduct W B R), PowerSeries.X ∣ d ∧
        PowerSeries.map A.s d ≠ 0 ∧ LiftAt p A.s d θ := by
  let m := Module.finrank k₀ k
  let M := frobField c.φ m
  let := subfieldNorm F C hr₀ hk₀ M
  have hm : 0 < m := Module.finrank_pos
  have hM (x : C) : x ∈ M ↔ (c.φ ^ m) x = x := Iff.rfl
  have hW := field_injective W F M
  have : CharZero M := charZero_of_injective_algebraMap hW
  have : Algebra.IsAlgebraic W M :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic F M)
  have : Algebra.IsAlgebraic M C := Algebra.IsAlgebraic.tower_top (K := F) M
  have : CharP k p := charP_of_injective_algebraMap (algebraMap k₀ k).injective p
  have : CharP (Res W C) p := charP_of_injective_algebraMap (algebraMap k₀ (Res W C)).injective p
  have hl := c.subfield_laws hr₀ hk₀ hr M hM ι κ hικ hιφ
  let f : B →+* M := RingHom.codRestrict ι.toRingHom M fun b => (hM _).mpr (hιφ b)
  have he (b : B) : ‖f b‖ ≤ 1 ∧ subred M κ (f b) = r b :=
    c.reduced_fixed hr₀ hk₀ M hM κ (f b) rfl (hικ b)
  have hc : Nat.card k₀ ^ m = Nat.card k := (Module.natCard_eq_pow_finrank (K := k₀)).symm
  apply one r hr hk θ hθ hf M hW (subred M κ) hl f he F C _ (Res W C) c.φ
    (constantVal W C) (Nat.card k₀) m c.exact_period hm hc c.scale
  · intro b hb hv
    exact ⟨⟨b,fixed_pow hb m⟩,rfl,(constantNorm_le_one F C hr₀ hk₀ b).mpr
      ((constantVal_le_one b).mp hv),(constantNorm_lt_one F C hr₀ hk₀ b).mpr⟩
  · intro d hd
    obtain ⟨η,hη,hm',_⟩ := c.tower_generator hm hd
    rw [pow_mul,hc] at hη
    exact ⟨η,hη,hm'⟩

end WL.Constants

end WLSeriesPlace

section WLSeriesSimultaneous

/-! Choose all finite sets before descending any of them. The resulting
ramified coefficient ring therefore works for the whole family. -/

namespace WL

theorem simultaneous (p : ℕ) [Fact p.Prime] (I k₀ W : Type)
    [Finite I] [Field k₀] [Finite k₀] [CharP k₀ p]
    [CommRing W] [IsDomain W] [CharZero W] [IsDiscreteValuationRing W]
    [IsAdicComplete (Ideal.span {(p : W)}) W]
    (r₀ : W →+* k₀) (k B E : I → Type)
    [∀ i, Field (k i)] [∀ i, Finite (k i)] [∀ i, Algebra k₀ (k i)]
    [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)] [∀ i, CharZero (B i)]
    [∀ i, IsDiscreteValuationRing (B i)] [∀ i, Algebra W (B i)]
    [∀ i, IsAdicComplete (Ideal.span {(p : B i)}) (B i)]
    [∀ i, Field (E i)] [∀ i, Algebra (PowerSeries (k i)) (E i)]
    [∀ i, IsFractionRing (PowerSeries (k i)) (E i)]
    (r : ∀ i, B i →+* k i) (hr₀ : Function.Surjective r₀)
    (hk₀ : RingHom.ker r₀ = Ideal.span {(p : W)})
    (hr : ∀ i, Function.Surjective (r i) ∧ RingHom.ker (r i) = Ideal.span {(p : B i)} ∧
      ∀ w, r i (algebraMap W (B i) w) = algebraMap k₀ (k i) (r₀ w))
    (one : OnePlace p W) : Family p W r E := by
  intro H _ _ θ hθ hf
  let F := FractionRing W
  let C := AlgebraicClosure F
  have : CharZero F := charZero_of_injective_algebraMap (IsFractionRing.injective W F)
  obtain ⟨hv,hc,ha,_,⟨c⟩⟩ := constants r₀ hr₀ hk₀ F C
  choose ι κ h using fun i => c.unramified hr₀ hk₀ (hr i)
  choose S hS using fun i =>
    c.place hr₀ hk₀ one (hr i).1 (hr i).2.1 (θ i) (hθ i) (hf i)
      (ι i) (κ i) (h i).2.1 (h i).2.2
  obtain ⟨R,cR,dR,aR,hR,hA⟩ :=
    c.realize_family hr₀ hk₀ hr ι κ (fun i => (h i).2.1) (fun i => (h i).2.2) S
  refine ⟨R,cR,dR,aR,hR,fun i => ?_⟩
  let := subfieldNorm F C hr₀ hk₀ (frobField c.φ (Module.finrank k₀ (k i)))
  obtain ⟨A⟩ := hA i
  obtain ⟨d,hx,hd,hl⟩ := hS i R A
  exact ⟨A.s,d,A.left,A.onto,A.complete,A.localRing,hx,hd,hl⟩

end WL

end WLSeriesSimultaneous

section WLConclusion

noncomputable section
open scoped Classical
namespace WL

/-! Specialize the finite-family assertion to the one finite quotient
chosen at each index, and recover precisely the requested conclusion. -/

theorem conclude (p : ℕ) [Fact p.Prime] {I W : Type} [CommRing W]
    {k B E Q : I → Type} [∀ i, Field (k i)] [∀ i, CharP (k i) p]
    [∀ i, CommRing (B i)] [∀ i, Algebra W (B i)]
    [∀ i, Field (E i)] [∀ i, Algebra (PowerSeries (k i)) (E i)]
    [∀ i, IsFractionRing (PowerSeries (k i)) (E i)]
    [∀ i, Group (Q i)] [∀ i, TopologicalSpace (Q i)] [∀ i, T2Space (Q i)]
    [∀ i, CompactSpace (Q i)] [∀ i, IsTopologicalGroup (Q i)]
    [∀ i, TotallyDisconnectedSpace (Q i)]
    (r : ∀ i, B i →+* k i) (σ : ∀ i, AG (E i) →* Q i)
    (hσ : ∀ i, Function.Surjective (σ i) ∧
      (∀ N : Subgroup (Q i), IsOpen (N : Set (Q i)) →
        ∃ S : Finset (AlgebraicClosure (E i)), ∀ g : AG (E i),
          (∀ x ∈ S, g x = x) → σ i g ∈ N) ∧
      Set.Finite {a : Q i | ∃ g : AG (E i), σ i g = a ∧
        ∀ x, SpecialRoot p (inc (par (k i) (E i))) x → g x = x})
    (h : Family p W r E) :
      ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra W R),
        IsDiscreteValuationRing R ∧ Module.Finite W R ∧
        IsAdicComplete (Ideal.span {(p : R)}) R ∧
        Function.Injective (algebraMap W R) ∧
        (∀ x : R, ∃ w : W, ¬ IsUnit (x - algebraMap W R w)) ∧
        ∀ i : I,
          let T := TensorProduct W (B i) R
          let A := PowerSeries T
          ∃ (s : T →+* k i) (d : A),
            (∀ x : B i, s (algebraMap (B i) T x) = r i x) ∧
            PowerSeries.X ∣ d ∧ PowerSeries.map s d ≠ 0 ∧
            Module.Finite T (A ⧸ Ideal.span {d}) ∧
            Module.Free T (A ⧸ Ideal.span {d}) ∧
            let D := Localization.Away d
            ∀ (K V Ω : Type) [Field K] [Algebra A K] [IsFractionRing A K]
              [Algebra D K] [IsScalarTower A D K]
              [NontriviallyNormedField V] [CompleteSpace V]
              [NontriviallyNormedField Ω] [Algebra V Ω] [IsAlgClosure V Ω]
              (b : K →+* V) (j : AlgebraicClosure K →+* Ω)
              (res : Ω → AlgebraicClosure (E i)),
              DenseRange b →
              (∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖) →
              (∀ x : K, j (algebraMap K (AlgebraicClosure K) x) =
                algebraMap V Ω (b x)) →
              (∀ x y : Ω, ‖x+y‖ ≤ max ‖x‖ ‖y‖) →
              (∀ x : Ω, (‖x‖ ≤ 1 → (res x = 0 ↔ ‖x‖ < 1))) →
              (∀ x y : Ω, (‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
                res (x+y) = res x + res y ∧ res (x*y) = res x * res y)) →
              (∀ a : AlgebraicClosure (E i), ∃ x : Ω, ‖x‖ ≤ 1 ∧ res x = a) →
              (∀ x : A,
                let y := algebraMap V Ω (b (algebraMap A K x))
                ‖y‖ ≤ 1 ∧ res y = algebraMap (E i) (AlgebraicClosure (E i))
                  (algebraMap (PowerSeries (k i)) (E i) (PowerSeries.map s x))) →
              ∃ τ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* Q i,
                (∀ N : Subgroup (Q i), (IsOpen (N : Set (Q i)) →
                  ∃ (C : Type) (_ : CommRing C) (_ : Algebra D C)
                    (e : C →+* AlgebraicClosure K),
                    Module.Finite D C ∧ Algebra.Etale D C ∧
                    (∀ x : D, e (algebraMap D C x) =
                      algebraMap K (AlgebraicClosure K) (algebraMap D K x)) ∧
                    ∀ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
                      ((∀ x, g (e x) = e x) → τ g ∈ N))) ∧
                ∀ t : Ω ≃ₐ[V] Ω,
                  ∃ (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)
                    (u : AlgebraicClosure (E i) ≃ₐ[E i] AlgebraicClosure (E i)),
                    (∀ x, j (g x) = t (j x)) ∧
                    (∀ x : Ω, (‖x‖ ≤ 1 → res (t x) = u (res x))) ∧
                    τ g = σ i u := by
  choose N hN hn havoid using
    fun i => choose_quotient (p := p) (par (k i) (E i)) (σ i) (hσ i).2.2
  let : ∀ i, (N i).Normal := hN
  let : ∀ i, Finite (Q i ⧸ N i) := fun i => finite_quotient (N i) (hn i)
  let θ := fun i => (QuotientGroup.mk' (N i)).comp (σ i)
  have hsur (i) : Function.Surjective (θ i) :=
    (QuotientGroup.mk'_surjective (N i)).comp (hσ i).1
  have hker := fun i => finite_kernel (σ i) (hσ i).2.1 (N i) (hn i)
  obtain ⟨R,cR,dR,aR,⟨hR,hf,hc,hi,hr⟩,hall⟩ := h _ θ hsur hker
  refine ⟨R,cR,dR,aR,hR,hf,hc,hi,hr,fun i => ?_⟩
  obtain ⟨s,d,hsB,hs,had,hl,hx,hd,hu⟩ := hall i
  obtain ⟨hdf,hdfree⟩ := series_quotient s hs d hd
  refine ⟨s,d,hsB,hx,hd,hdf,hdfree,?_⟩
  intro D K V Ω _ _ _ _ _ _ _ _ _ _ b j res hden hnV hj hna hz hop honto hps
  have v : Vertical s b j res := ⟨⟨hna,hz,hop,honto⟩,hden,hnV,hj,hps⟩
  obtain ⟨τ,ht,hcomp⟩ := extend_finite s hs d hx (σ i) (hσ i).2.1
    (N i) (hn i) (havoid i) hu K V Ω b j res v
  exact ⟨τ,fun M hm => (ht M hm).ring_form,hcomp⟩

end WL

end

end WLConclusion

section WLComplete

noncomputable section
open scoped Classical
namespace WL

/-! Descend the rational solution and then use one common finite
ramified base. No restriction is made on the finite wild images apart
from the hypothesis on their cardinality in the statement. -/

theorem one_place (p : ℕ) [Fact p.Prime] (W : Type) [CommRing W] [IsDomain W] :
    OnePlace p W := by
  intro B k E H _ _ _ _ _ _ _ _ _ _ _ _ r hr hk θ hθ htest
    M _ _ _ _ hW red hred ι hι J C Γ κ _ _ _ _ _ _ _ _ _ _ σ v q m cycles hm
    hmq sc hrep htower
  obtain ⟨V,Ω,nV,cV,nΩ,aΩ,hΩ,⟨D⟩⟩ := gauss_data red hred
  obtain ⟨R⟩ := rational_system p k θ hθ htest
  obtain ⟨Z,gZ,t,⟨G⟩⟩ := D.arithmetic_lift hred r hr hk ι hι hθ R cycles hm hmq sc hrep htower
  exact G.realize hW hred r hr hk

end WL

end

end WLComplete
