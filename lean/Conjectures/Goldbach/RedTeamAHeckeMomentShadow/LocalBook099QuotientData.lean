import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalBook098AdjointSpan
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include Book099QuotientData.
The imports, selections and namespaces are specialized to the discriminant. -/
namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime

-- QuotientData.Congruence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open New GLPrime.PlaceTheory
variable {q k N r s : ℕ} [NeZero q] {g : GQ} {ρ : GQ →* M₂ ℚ_[p]}
open scoped Matrix.Norms.Elementwise
variable {V : Submodule ℤ_[p] W} {φ : Mat m ℚ_[p] →ₗ[ℚ_[p]] W} {f : Fin (k+1) → W}
variable {γ : GQ}
open GLPrime.GalChar
variable {h : GQ}
structure Agree (ρ : GQ →* M₂ ℚ_[p]) (n : ℕ) (g h : GQ) : Prop where
  mat : ∀ i j, ‖ρ g i j - ρ h i j‖ ≤ ‖((p : ℚ_[p]))‖^n
  power : ‖eps p g - eps p h‖ ≤ ‖((p : ℚ_[p]))‖^n
lemma Agree.act (ha : Agree ρ n g h) (hr : rich ρ B) (i j : Fin (m+1)) :
    Paired (‖((p : ℚ_[p]))‖^n) (Harmonic.act m (ρ g) i j) (Harmonic.act m (ρ h) i j) :=
  act_pair (fun i j => ⟨entry_bound (hr.2.2 _) _ _,entry_bound (hr.2.2 _) _ _,ha.mat i j⟩) i j
lemma Agree.rows (ha : Agree ρ n g h) (hr : rich ρ B) (m : ℕ) (i : Ix m) :
    ‖Fiber.rows m ρ g i - Fiber.rows m ρ h i‖ ≤ ‖((p : ℚ_[p]))‖^n :=
  (ha.act hr i.2 i.1).diff
lemma Agree.cols (ha : Agree ρ n g h) (hr : rich ρ B) (m k : ℕ) (i : Ext m k) :
    ‖Fiber.cols m k ρ g i - Fiber.cols m k ρ h i‖ ≤ ‖((p : ℚ_[p]))‖^n := by
  rcases i with ⟨i,j⟩ | j
  · exact (ha.act hr i j).diff
  exact (Paired.pow ⟨eps_unit p g,eps_unit p h,ha.power⟩ j.val).diff
lemma Agree.lower (ha : Agree ρ n g h) (hj : s ≤ n) : Agree ρ s g h :=
  let he := pow_le_pow_of_le_one (norm_nonneg ((p : ℚ_[p]))) Padic.norm_p_lt_one.le hj
  ⟨fun i j => (ha.mat i j).trans he,ha.power.trans he⟩
lemma ultrametric_sum {α : Type*} {S : Finset α} {f : α → ℚ_[p]} {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ S, ‖f i‖ ≤ t) : ‖∑ i ∈ S, f i‖ ≤ t := by
  induction S using Finset.induction_on with
  | empty => simpa using ht
  | @insert a S ha ih =>
    rw [sum_insert ha]
    exact (Padic.nonarchimedean _ _).trans (max_le (h a (mem_insert_self _ _))
      (ih (fun _ hw => h _ (mem_insert_of_mem hw))))
lemma Agree.trace (ha : Agree ρ n g h) (hr : rich ρ B) (m : ℕ) :
    ‖character ρ m g - character ρ m h‖ ≤ ‖((p : ℚ_[p]))‖^n := by
  rw [character,character,← Harmonic.trace,← Harmonic.trace,Matrix.trace,Matrix.trace,
    ← sum_sub_distrib]
  exact ultrametric_sum (by positivity) (fun i _ => (ha.act hr i i).diff)
end GLPrime.Fiber
end
end

-- QuotientData.Reduction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open New GLPrime.PlaceTheory
variable {q k N r s : ℕ} [NeZero q] {g : GQ} {ρ : GQ →* M₂ ℚ_[p]}
open scoped Matrix.Norms.Elementwise
variable {V : Submodule ℤ_[p] W} {φ : Mat m ℚ_[p] →ₗ[ℚ_[p]] W} {f : Fin (k+1) → W}
variable {γ : GQ}
open GLPrime.GalChar
variable {h : GQ}
def whole (hr : rich ρ B) (g : GQ) : M₂ ℤ_[p] :=
  fun i j => ⟨ρ g i j,entry_bound (hr.2.2 g) i j⟩
lemma whole_map (hr : rich ρ B) (g : GQ) :
    (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (whole hr g) = ρ g := rfl
lemma whole_inj {A A' : M₂ ℤ_[p]}
    (h : (algebraMap ℤ_[p] ℚ_[p]).mapMatrix A = (algebraMap ℤ_[p] ℚ_[p]).mapMatrix A') :
    A = A' := by
  ext i j
  exact congrArg (fun M => M i j) h
def fullRep (hr : rich ρ B) : GQ →* M₂ ℤ_[p] where
  toFun := whole hr
  map_one' := whole_inj (by rw [whole_map,map_one,map_one])
  map_mul' g h := whole_inj (by rw [whole_map,map_mul,map_mul,whole_map,whole_map])
def reduce (hr : rich ρ B) (n : ℕ) : GQ →* M₂ (ZMod (p^n)) :=
  (PadicInt.toZModPow n).mapMatrix.toMonoidHom.comp (fullRep hr)
lemma reduce_trivial (hr : rich ρ B) (hg : ρ g = 1) (n : ℕ) :
    reduce hr n g = 1 := by
  have he : fullRep hr g = 1 := whole_inj (by
    change (algebraMap ℤ_[p] ℚ_[p]).mapMatrix (whole hr g) = _
    rw [whole_map,hg,map_one])
  exact (congrArg (PadicInt.toZModPow n).mapMatrix he).trans (map_one _)
lemma reduce_quiet (hr : rich ρ B) (n : ℕ) : Quiet (reduce hr n) := by
  have he (i j : Fin 2) : Continuous fun g => whole hr g i j :=
    Continuous.subtype_mk (hr.1.matrix_elem i j) _
  have h (i j : Fin 2) : ∀ᶠ g in 𝓝 (1 : GQ), reduce hr n g i j = reduce hr n 1 i j :=
    ((he i j).tendsto _).eventually (precision_near n _)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (h i))] with a ha
  exact (Matrix.ext ha).trans (map_one _)
lemma truncate {x y : ℤ_[p]} (h : PadicInt.toZModPow n x = PadicInt.toZModPow n y) :
    ‖(x:ℚ_[p])-y‖ ≤ ‖((p : ℚ_[p]))‖^n := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow] at h
  rw [← PadicInt.coe_sub,← PadicInt.norm_def,← norm_pow,Padic.norm_p_pow]
  exact h
lemma congruent (hr : rich ρ B) (n : ℕ) (he : reduce hr n g = reduce hr n h)
    (hc : Eich.cycl (p^n) g = Eich.cycl (p^n) h) : Agree ρ n g h := by
  constructor
  · intro i j
    exact truncate (x:=whole hr g i j) (y:=whole hr h i j) (n:=n)
      (congrArg (fun a : M₂ (ZMod (p^n)) => a i j) he)
  unfold Eich.cycl at hc
  rw [cyclotomicCharMod_prime_pow_eq] at hc
  exact truncate (x:=(cyclotomicChar Ω p g).val) (y:=(cyclotomicChar Ω p h).val)
    (n:=n) (congrArg Units.val hc)
end GLPrime.Fiber
end
end

-- QuotientData.Group
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open New GLPrime.PlaceTheory
variable {q k N r s : ℕ} [NeZero q] {g : GQ} {ρ : GQ →* M₂ ℚ_[p]}
open scoped Matrix.Norms.Elementwise
variable {V : Submodule ℤ_[p] W} {φ : Mat m ℚ_[p] →ₗ[ℚ_[p]] W} {f : Fin (k+1) → W}
variable {γ : GQ}
open GLPrime.GalChar
variable {h : GQ}
abbrev Ambient (p q n : ℕ) :=
  (M₂ (ZMod (p^n)))ˣ × (ZMod (p^n))ˣ × (ZMod q)ˣ
def record (hr : rich ρ B) (q n : ℕ) [NeZero q] : GQ →* Ambient p q n :=
  (reduce hr n).toHomUnits.prod ((Eich.cycl (p^n)).prod (Eich.cycl q))
lemma record_iff (hr : rich ρ B) (q n : ℕ) [NeZero q] :
    record hr q n g = record hr q n h ↔
      reduce hr n g = reduce hr n h ∧ Eich.cycl (p^n) g = Eich.cycl (p^n) h ∧
        Eich.cycl q g = Eich.cycl q h := by
  simp only [record,MonoidHom.prod_apply,Prod.mk.injEq]
  exact and_congr ⟨fun e => congrArg Units.val e,fun e => Units.ext e⟩ Iff.rfl
abbrev GroupAt (hr : rich ρ B) (q n : ℕ) [NeZero q] := (record hr q n).range
def label (hr : rich ρ B) (q n : ℕ) [NeZero q] : GQ →* GroupAt hr q n :=
  (record hr q n).rangeRestrict
lemma agree_iff (hr : rich ρ B) (q n : ℕ) [NeZero q] :
    label hr q n g = label hr q n h ↔
      reduce hr n g = reduce hr n h ∧ Eich.cycl (p^n) g = Eich.cycl (p^n) h ∧
        Eich.cycl q g = Eich.cycl q h := by
  rw [← record_iff]
  exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
lemma label_agree {hr : rich ρ B} (he : label hr q n g = label hr q n h) :
    Agree ρ n g h ∧ Eich.cycl q g = Eich.cycl q h := by
  obtain ⟨h₁,h₂,h₃⟩ := (agree_iff _ _ _).mp he
  exact ⟨congruent hr n h₁ h₂,h₃⟩
lemma label_quiet (hr : rich ρ B) (q n : ℕ) [NeZero q] :
    Quiet (label hr q n) := by
  filter_upwards [reduce_quiet hr n,Eich.cycl_quiet (p^n),Eich.cycl_quiet q] with g h₁ h₂ h₃
  rw [← map_one (label hr q n),agree_iff,map_one,map_one,map_one]
  exact ⟨h₁,h₂,h₃⟩
lemma label_card (hr : rich ρ B) (q n : ℕ) [NeZero q] :
    Nat.card (GroupAt hr q n) ≤ p^(5*n)*q := by
  let T := M₂ (ZMod (p^n)) × ZMod (p^n) × ZMod q
  let f : GroupAt hr q n → T :=
    fun x => (x.val.1.val,x.val.2.1.val,x.val.2.2.val)
  have hi : Function.Injective f := by
    intro x y h
    have e := Prod.mk.inj h
    have e' := Prod.mk.inj e.2
    exact Subtype.ext (Prod.ext (Units.ext e.1) (Prod.ext (Units.ext e'.1) (Units.ext e'.2)))
  apply (Nat.card_le_card_of_injective f hi).trans
  change Nat.card ((Fin 2 → Fin 2 → ZMod (p^n)) × ZMod (p^n) × ZMod q) ≤ _
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  rw [Nat.mul_comm 5,pow_mul]
  exact le_of_eq (by ring)
end GLPrime.Fiber
end
end

-- QuotientData.Ramification
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open New GLPrime.PlaceTheory
variable {q k N r s : ℕ} [NeZero q] {g : GQ} {ρ : GQ →* M₂ ℚ_[p]}
open scoped Matrix.Norms.Elementwise
variable {V : Submodule ℤ_[p] W} {φ : Mat m ℚ_[p] →ₗ[ℚ_[p]] W} {f : Fin (k+1) → W}
variable {γ : GQ}
open GLPrime.GalChar
variable {h : GQ}
open IsLocalRing
variable {A : ClosurePlace} [hrp : Fact r.Prime]
lemma tame (hv : A.valuation (r:Ω) < 1) (hc : r.Coprime q)
    (hg : g ∈ inertiaGroup GQ A) : Eich.cycl q g = 1 := by
  have : CharP (ResidueField A) r := by
    rw [CharP.charP_iff_prime_eq_zero hrp.out,← map_natCast (residue A),
      residue_eq_zero_iff,ValuationSubring.valuation_lt_one_iff]
    simpa using hv
  apply cyclotomicCharMod_eq_one_of_mem_inertiaGroup hg
  refine ((A.valuation_le_one_iff _).mpr (natCast_mem A q)).eq_or_lt.resolve_right ?_
  intro h
  have he : residue A (q:A) = 0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    simpa using h
  rw [map_natCast,CharP.cast_eq_zero_iff _ r] at he
  exact hrp.out.not_dvd_one (by simpa [hc.gcd_eq_one] using Nat.dvd_gcd (dvd_refl r) he)
lemma unramified (hr : rich ρ B) (hv : A.valuation (r:Ω) < 1) (hrp' : r ≠ p)
    (hc : r.Coprime q) (hg : g ∈ inertiaGroup GQ A) (ht : ρ g = 1) (n : ℕ) :
    label hr q n g = 1 := by
  rw [← map_one (label hr q n),agree_iff,map_one,map_one,map_one]
  exact ⟨reduce_trivial hr ht _,
    tame hv (((Nat.coprime_primes hrp.out hp.out).mpr hrp').pow_right _) hg,tame hv hc hg⟩
end GLPrime.Fiber
end
end

-- QuotientData.Witness
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open New GLPrime.PlaceTheory
variable {q k N r s : ℕ} [NeZero q] {g : GQ} {ρ : GQ →* M₂ ℚ_[p]}
open scoped Matrix.Norms.Elementwise
variable {V : Submodule ℤ_[p] W} {φ : Mat m ℚ_[p] →ₗ[ℚ_[p]] W} {f : Fin (k+1) → W}
variable {γ : GQ}
open GLPrime.GalChar
variable {h : GQ}
structure Witness (ρ : GQ →* M₂ ℚ_[p]) (B C m k q : ℕ) [NeZero q] where
  source : Ext m k → Kernel q
  sink : Ix m → GQ
  src : Frame (Set.range (sources m k q ρ)) (loss B C m k * dim m k)
    (Matrix.of fun i => sources m k q ρ (source i))
  snk : Frame (Set.range (rows m ρ)) (precision B m * (m+1)^2)
    (Matrix.of fun i => rows m ρ (sink i))
theorem witness (hr : rich ρ B) (hm : 0 < m) (hq : q ≤ p^C) (k : ℕ) :
    Nonempty (Witness ρ B C m k q) := by
  obtain ⟨u,hu⟩ := source_basis hr hm hq k
  obtain ⟨v,hv⟩ := sink_basis hr hm
  exact ⟨⟨u,v,hu,hv⟩⟩
def Witness.left (T : Witness ρ B C m k q) : Matrix (Ext m k) (Ext m k) ℚ_[p] :=
  Matrix.of fun i => sources m k q ρ (T.source i)
def Witness.right (T : Witness ρ B C m k q) : Matrix (Ix m) (Ix m) ℚ_[p] :=
  Matrix.of fun i => rows m ρ (T.sink i)
end GLPrime.Fiber
end
end

-- QuotientData.Model
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Fiber
open GLPrime.Lie GLPrime.Harmonic
open scoped Matrix
variable {p : ℕ} [hp : Fact p.Prime] {n m B C : ℕ} {x y : ℚ_[p]}
  {W : Type*} [AddCommGroup W] [Module ℤ_[p] W] [Module ℚ_[p] W] [IsScalarTower ℤ_[p] ℚ_[p] W]
open New GLPrime.PlaceTheory
variable {q k N r s : ℕ} [NeZero q] {g : GQ} {ρ : GQ →* M₂ ℚ_[p]}
open scoped Matrix.Norms.Elementwise
variable {V : Submodule ℤ_[p] W} {φ : Mat m ℚ_[p] →ₗ[ℚ_[p]] W} {f : Fin (k+1) → W}
variable {γ : GQ}
open GLPrime.GalChar
variable {h : GQ}
open GLPrime.Local
structure Model (k : ℕ) (a : ℕ → ℂ) where
  ℓ : ℕ
  [prime : Fact ℓ.Prime]
  odd : 2 < ℓ
  c : GQ
  conjugation : IsComplexConj c
  T : Table ℓ c k a
  B : ℕ
  openImage : rich T.ρ B
  P : ℕ
  good : ℓ < P
  primes : ∀ r : ℕ, P ≤ r → ∀ [Fact r.Prime],
    (∀ A : ClosurePlace, A.valuation (r:Ω) < 1 →
      ∀ i ∈ inertiaGroup GQ A, T.ρ i = 1) ∧
    ∀ m : ℕ, ∃ u : T.E, IsIntegral ℤ u ∧ T.arch u = a (r^m) ∧
      (∀ g : GQ, Arithmetic r g → character T.ρ m g = T.localMap u) ∧
      (∀ j : T.E →+* ℂ, ‖j u‖ ≤ (m+1:ℝ) * root k r ^ m)
variable {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
theorem model (hf : OGP.Form N k χ a) (hn : ¬HolShift.HasCM a) :
    ∃ M : Model k a, N < M.P := by
  obtain ⟨c,hc⟩ := Eich.exists_conj
  obtain ⟨ℓ,hℓ,hi,⟨T⟩⟩ := table hf hc 2
  obtain ⟨T',B,hu,hb⟩ := integral_table hℓ.ne' hf T hc hn
  obtain ⟨P,hP⟩ := eventually_atTop.mp T'.primes
  let R := P+N+ℓ+1
  have hR : P ≤ R := by unfold R;omega
  exact ⟨⟨ℓ,hℓ,c,hc,T',B,⟨T'.cont,hb,hu⟩,R,by unfold R;omega,
    fun r hr _ => hP r (hR.trans hr)⟩,by change N < R;unfold R;omega⟩
end GLPrime.Fiber
end
end

end DeltaShadowAngles
