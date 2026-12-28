import Mathlib
import Conjectures.Goldbach.RedTeamAHeckeMomentShadow.LocalBook080SplitRep
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from goldbach-proofs (Apache-2.0), Ogp01AnglesFixed.
Source modules include Book081SplitRep.
The imports, selections and namespaces are specialized to the discriminant. -/
namespace DeltaShadowAngles
open Ogp01AnglesFixedProof Ogp01AnglesFixedProof.GLPrime

-- SplitRep.Field
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Pseudo
open New GLPrime.PlaceTheory GLPrime.GalChar GLPrime.Eich GLPrime.CubicTrace 
open scoped Matrix
variable {ℓ P N k : ℕ} [Fact ℓ.Prime] {c g : GQ}
  {u v : ℕ → ℤ_[ℓ]} {a b : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
abbrev Mat (K : Type*) := Matrix (Fin 2) (Fin 2) K
theorem realize (hc : IsComplexConj c) (h : AdicTrace ℓ c P u v) :
    ∃ ρ : GQ →* Mat ℚ_[ℓ], Continuous ρ ∧ (ρ c).det = -1 ∧
      (∀ x, (ρ x).trace = h.t x) ∧ (∀ x, (ρ x).det = h.δ x) ∧
      ∀ p : ℕ, P ≤ p → ∀ [Fact p.Prime], Agrees ρ p := by
  let i := algebraMap ℤ_[ℓ] ℚ_[ℓ]
  let t (x : GQ) := i (h.t x)
  let d := i.toMonoidHom.comp h.δ
  have hd : d c = -1 := by change i (h.δ c) = _;rw [h.odd,map_neg,map_one]
  have hl : OddLaw t d c := by
    refine ⟨⟨isUnit_iff_ne_zero.mpr (by norm_num),?_,?_,?_⟩,
      by rw [sq,hc.mul_self (K:=ℚ)],hd⟩
    · rw [show t 1 = i (h.t 1) from rfl,h.law.one,map_ofNat]
    · exact fun x y => congrArg i (h.law.central _ _)
    · intro x y
      have he := congrArg i (h.law.product x y)
      rw [map_mul,map_add,map_mul] at he
      exact he
  have ht : Continuous t := continuous_subtype_val.comp h.cont
  obtain ⟨ρ,hρ,ha,hb,hm⟩ := hl.matrix ht
  refine ⟨ρ,hρ,(hb c).trans hd,ha,hb,?_⟩
  intro p hp _ A hA g y hg hy
  apply hm
  exact fun x z => congrArg i (h.unramified p hp x z A hA g y hg hy)
def Realized (ℓ : ℕ) [Fact ℓ.Prime] (c : GQ) (a b : ℕ → ℂ) :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (ι : E →+* ℂ) (j : E →+* ℚ_[ℓ])
    (ρ : GQ →* Mat ℚ_[ℓ]), Continuous ρ ∧ (ρ c).det = -1 ∧
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Agrees ρ p ∧
      ∃ x y : E, IsIntegral ℤ x ∧ IsIntegral ℤ y ∧ ι x = a p ∧ ι y = b p ∧
        ∀ g : GQ, Arithmetic p g → (ρ g).trace = j x ∧ (ρ g).det = j y
theorem realization (hf : OGP.Form N k χ a) (hc : IsComplexConj c) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ ∃ hp : Fact p.Prime,
      Realized p c a (fun q => χ q * (q:ℂ)^(k-1)) := by
  obtain ⟨p,hp,hp',⟨t⟩⟩ := all_weights hf hc B
  obtain ⟨ρ,hρ,hd,ha,hb,hu⟩ := realize hc t.ρ
  letI := t.field
  letI := t.nf
  refine ⟨p,hp,hp',t.E,t.field,t.nf,t.arch,t.localMap,ρ,hρ,hd,?_⟩
  filter_upwards [eventually_ge_atTop t.P] with q hq hq'
  refine ⟨hu q hq,?_⟩
  obtain ⟨h₁,h₂⟩ := t.match_arch q hq hq'.out
  refine ⟨t.A q,t.B q,(t.integral q).1,(t.integral q).2,h₁,h₂,fun g hg => ?_⟩
  obtain ⟨ht,hδ⟩ := t.ρ.primes q hq g hg
  rw [ha,hb,ht,hδ,(t.match_local q).1,(t.match_local q).2]
  exact ⟨rfl,rfl⟩
end GLPrime.Pseudo
end
end

-- Unramified.Inertia
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.GalChar
open New GLPrime.PlaceTheory GLPrime.ModularField GLPrime.CubicTrace
open CongruenceSubgroup
variable {N M n p d ℓ : ℕ} {k : Ω →+* ℂ} {g y c : GQ}
  {A : ClosurePlace} {S : Type} [CommRing S] {a b : ℕ → S}
variable {T : Type*} [Monoid T] {ρ : GQ →* T}
theorem Agrees.inertia [Fact p.Prime] (h : Agrees ρ p) (ha : A.valuation (p:Ω) < 1)
    (hy : y ∈ inertiaGroup GQ A) : ρ y = 1 := by
  obtain ⟨g,hg⟩ := (isPlaceOver_ratPlace_of_valuation_lt_one (Fact.out : p.Prime) ha).exists_isFrob GQ
  rw [q_ratPlace] at hg
  have he : IsFrob A 1 y := hy
  have ht : IsFrob A p (g*y) := by simpa only [mul_one] using hg.mul_iff.mpr he
  have hm := h A ha (g*y) g ht hg
  apply ((Group.isUnit g).map ρ).mul_left_cancel
  rw [mul_one,← map_mul]
  exact hm
end GLPrime.GalChar
end
end

-- Growth.Complex
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Growth
open Cardinal IsAlgClosed
open scoped Cardinal
variable {E K L : Type} [Field E] [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
  [Algebra E K] [Algebra E L]
lemma move_base [Countable E] [Uncountable K] [Uncountable L] (h : #K = #L) :
    ∃ e : K ≃+* L, ∀ x : E, e (algebraMap E K x) = algebraMap E L x := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis E K
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis E L
  have he : #s = #t := by
    rw [← cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs mk_le_aleph0
        (aleph0_lt_mk_iff.mpr inferInstance),
      ← cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht mk_le_aleph0
        (aleph0_lt_mk_iff.mpr inferInstance),h]
  obtain ⟨e⟩ := Cardinal.eq.mp he
  letI := isAlgClosure_of_transcendence_basis _ hs
  letI := isAlgClosure_of_transcendence_basis _ ht
  let f : Algebra.adjoin E (Set.range ((↑) : s → K)) ≃ₐ[E]
      Algebra.adjoin E (Set.range ((↑) : t → L)) := by
    refine hs.1.aevalEquiv.symm.trans ?_
    refine (AlgEquiv.ofAlgHom (MvPolynomial.rename e)
      (MvPolynomial.rename e.symm) ?_ ?_).trans ?_
    · ext; simp
    · ext; simp
    exact ht.1.aevalEquiv
  refine ⟨IsAlgClosure.equivOfEquiv K L f.toRingEquiv,fun x => ?_⟩
  have q := IsAlgClosure.equivOfEquiv_algebraMap K L f.toRingEquiv
    (algebraMap E (Algebra.adjoin E (Set.range ((↑) : s → K))) x)
  rw [AlgEquiv.coe_toRingEquiv,f.commutes] at q
  exact q
lemma move [NumberField E] (i j : E →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (i x) = j x := by
  haveI : Countable E := Countable.of_moduleFinite (R:=ℚ)
  haveI : Uncountable ℂ := Cardinal.aleph0_lt_mk_iff.mp (by
    rw [Cardinal.mk_complex];exact Cardinal.aleph0_lt_continuum)
  exact @move_base E ℂ ℂ _ _ _ _ _ i.toAlgebra j.toAlgebra _ _ _ rfl
end GLPrime.Growth
end
end

-- Growth.Trace
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Growth
open OGP OGP.Spec RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
variable {N k M p w : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
variable [NeZero N] [hp : Fact p.Prime] (σ : ℂ ≃+* ℂ)
omit hp in
lemma rational_nonell (hN : 5 ≤ N) (w s m : ℕ) (hm : 1 ≤ m) (hs : (s*m).Coprime N) :
    σ (nonEllParity N w s m) = nonEllParity N w s m := by
  rw [nonEllParity_formula N hN w s m hm ((ZMod.isUnit_iff_coprime _ _).mpr hs)]
  simp only [scalNParity,muNParity,fixNParity,centralScalar,apply_ite σ,map_sum,
    map_mul,map_neg,map_add,map_sub,map_div₀,map_pow,map_one,map_zero,map_natCast,
    map_intCast,map_ofNat]
lemma rational_bdry (hN : 5 ≤ N) (ht : ¬ p ∣ N) (w n : ℕ) :
    σ (bdryComboParity N w p n) = bdryComboParity N w p n := by
  have h := hp.out.coprime_iff_not_dvd.mpr ht
  have hu (s j : ℕ) (hs : s.Coprime N) :
      σ (nonEllParity N w s (p^j)) = nonEllParity N w s (p^j) :=
    rational_nonell σ hN w _ _ (one_le_pow₀ hp.out.one_le)
      (hs.mul_left (h.pow_left _))
  simp only [bdryComboParity,apply_ite σ,map_sub,map_mul,map_natCast,map_zero,
    hu 1 _ (Nat.coprime_one_left _),hu p _ h]
def elliptic (N : ℕ) [NeZero N] (w p n : ℕ) : ℂ :=
  ∑ t ∈ Finset.Icc (-(2*p^n:ℤ)) (2*p^n),
    (symTr ((w:ℤ)+2) (p^n) t:ℂ) * ellNParity N w p n t
omit hp in
lemma rational_ell (N : ℕ) [NeZero N] (w p n : ℕ) :
    σ (elliptic N w p n) = elliptic N w p n := by
  simp only [elliptic,← cast_ellNParityRat,map_sum,map_mul,map_intCast,map_ratCast]
lemma rational_sum {A : Multiset ℂ} (hN : 5 ≤ N) (ht : ¬ p ∣ N) {n : ℕ}
    (he : ps A n = -elliptic N w p n + bdryComboParity N w p n) :
    ps (A.map σ) n = -elliptic N w p n + bdryComboParity N w p n := by
  have hh : σ (ps A n) = ps (A.map σ) n := by
    clear he
    induction A using Multiset.induction_on with
    | empty => simp [ps]
    | @cons x xs ih =>
      unfold ps at *
      simp only [Multiset.map_cons,Multiset.sum_cons,map_add,map_pow,ih]
  rw [← hh,he,map_add,map_neg,rational_ell,rational_bdry σ hN ht]
end GLPrime.Growth
end
end

-- Growth.Fit
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Growth
open OGP OGP.Spec RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
variable {N k M p w : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
variable [hp : Fact p.Prime] {A : Multiset ℂ}
open OGP.Spec
lemma small_any {u : ℕ → ℂ} {d : ℕ} {C : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → ‖u n‖ ≤ C*(n+1)^d * ramanujanRadius p ((w:ℤ)+2)^n) :
    Small (radius p w) u := by
  refine Small.poly (rad_pos w).le |C| (abs_nonneg _) d fun n hn => ?_
  have ht := h n hn
  rw [ram_radius] at ht
  refine ht.trans ?_
  have := rad_pos (p:=p) w
  gcongr
  exact le_abs_self _
lemma identity_main (p w : ℕ) : ∃ c : ℂ, ∀ n : ℕ,
    (if w = 0 then 2 * (p:ℂ)^n else 0) = c * pole p w ^ n := by
  by_cases h : w = 0
  · subst w
    have e : pole p 0 = (p:ℂ) := by
      change (Real.sqrt p:ℂ)^2 = _
      rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
    exact ⟨2,fun n => by simp [e]⟩
  exact ⟨0,fun n => by simp [h]⟩
lemma fits (m : 0 < M) (t : 5*M < p) [NeZero (5*M)]
    (h : ∀ n : ℕ, 1 ≤ n → ps A n = -elliptic (5*M) w p n + bdryComboParity (5*M) w p n) :
    Fits p w (moment p M 0 w) A := by
  have ht := nodiv m t
  obtain ⟨C,d,h₁⟩ := bdryComboParity_bound (5*M) (by omega) w p ht
  obtain ⟨D,e,h₂⟩ := sum_symTr_ellNParity (5*M) (by omega)
    (Or.inl (dvd_mul_right _ _)) w p ht
  have ha : Small (radius p w) (fun n =>
      bdryComboParity (5*M) w p n - if w = 0 then 2*(p:ℂ)^n else 0) :=
    small_any h₁
  have hb : Small (radius p w) (fun n =>
      elliptic (5*M) w p n - 2 * moment p M 0 w n) := by
    refine small_any (C:=D) (d:=e) fun n hn => ?_
    rw [← moment_eq m (by omega : M < p) w n hn]
    exact h₂ n hn
  obtain ⟨c,hc⟩ := identity_main p w
  refine ⟨c,(ha.add (hb.mul (-1))).congr fun n hn => ?_⟩
  rw [h n hn,hc]
  ring
lemma conjugate_pair (m : 0 < M) (t : 5*M < p)
    {ψ : DirichletCharacter ℂ (5*M)}
    (f : NebentypusCuspForm (5*M) (w+2) ψ) (b : f.toCuspForm ≠ 0)
    (z : ℂ) (hz : IsHeckeEigenformAtχ f p z) :
    ∃ x y : ℂ, x+y = (ψ p)⁻¹*z ∧ x*y = (p:ℂ)^(w+1:ℕ)*(ψ p)⁻¹ ∧
      ∀ σ : ℂ ≃+* ℂ, ∃ A : Multiset ℂ, Fits p w (raw p M w) A ∧ σ x ∈ A ∧ σ y ∈ A := by
  haveI : NeZero (5*M) := ⟨by omega⟩
  obtain ⟨V,i1,i2,i3,T,D,k,a,r⟩ :=
    exists_heckeModule_parity_raw (5*M) (by omega) w p (nodiv m t)
  obtain ⟨v,n,h₁,h₂⟩ := a ψ (character_neg_one_eq_centralScalar w f b) f z b hz
  obtain ⟨A,hA,x,y,j,l,q⟩ := RamanujanPeterssonNebentypus.exists_multiset_trace_heckeSeq
    T D k p (w+2) _ _ v n h₁ h₂
  rw [show (w:ℤ)+2-1 = (↑(w+1:ℕ):ℤ) by omega,zpow_natCast] at l
  refine ⟨x,y,j,l,fun σ => ?_⟩
  have h : Fits p w (moment p M 0 w) (A.map σ) := by
    refine fits m t fun n hn => rational_sum σ (by omega) (nodiv m t) ?_
    exact (hA n).symm.trans (r n hn)
  obtain ⟨B,u,hB⟩ := (rows m t).raw_sum h
  exact ⟨B,hB,Multiset.mem_of_le u (Multiset.mem_map_of_mem _ (Multiset.mem_of_le q (by simp))),
    Multiset.mem_of_le u (Multiset.mem_map_of_mem _ (Multiset.mem_of_le q (by simp)))⟩
end GLPrime.Growth
end
end

-- Growth.Pure
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Growth
open OGP OGP.Spec RamanujanPetersson RamanujanPeterssonGeneral RamanujanPeterssonNebentypus
variable {N k M p w : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
lemma away {x : ℂ} (σ : ℂ ≃+* ℂ) (h : ‖x‖^2 ≠ (p:ℝ)^(w+2)) :
    σ x ≠ pole p w := by
  intro hx
  have hs : x^2 = (p:ℂ)^(w+2) := by
    apply σ.injective
    rw [map_pow,map_pow,map_natCast,hx,pole,← pow_mul,mul_comm (w+2),pow_mul,
      ← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  apply h
  rw [← norm_pow,hs,norm_pow,Complex.norm_natCast]
lemma unit_norm [NeZero N] (χ : DirichletCharacter ℂ N) (h : p.Coprime N) (σ : ℂ ≃+* ℂ) :
    ‖σ (χ p)‖ = 1 := by
  have hu := (ZMod.isUnit_iff_coprime p N).mpr h
  have he : (p:ZMod N)^Nat.card (ZMod N)ˣ = 1 :=
    congrArg Units.val (pow_card_eq_one' (x:=hu.unit))
  apply Complex.norm_eq_one_of_pow_eq_one _ (Nat.card_pos (α:=(ZMod N)ˣ)).ne'
  rw [← map_pow,← map_pow,he,map_one,map_one]
def Pure (p k : ℕ) (z : ℂ) := ∀ σ : ℂ ≃+* ℂ, ‖σ z‖^2 = (p:ℝ)^(k-1)
def Pair (p k : ℕ) (t d : ℂ) :=
  ∃ x y : ℂ, x+y=t ∧ x*y=d ∧ Pure p k x ∧ Pure p k y
lemma both {A B r : ℝ} (hr : 0 < r) (hm : A*B = r^2) (ha : A ≤ r) (hb : B ≤ r) (hn : 0 ≤ A) :
    A = r ∧ B = r := by
  have he : A = r := by
    apply le_antisymm ha
    apply le_of_mul_le_mul_right _ hr
    rw [← sq,← hm]
    exact mul_le_mul_of_nonneg_left hb hn
  rw [he,sq] at hm
  exact ⟨he,mul_left_cancel₀ hr.ne' hm⟩
variable [hp : Fact p.Prime]
lemma pure_at {Z : Dw.Pencil} {j : ℤ}
    (g : Geo.Models Z j (Geo.cover N) (Geo.exclude N) Geo.fibre Geo.disc)
    (hf : OGP.Form N k χ a) (l : k = w+2) (t : 5*N < p) (d : Z.threshold w ≤ p) :
    Pair p k (a p) (χ p*(p:ℂ)^(k-1)) := by
  obtain ⟨ψ,G,n,h,v⟩ := hf.raise l hp.out t
  obtain ⟨x,y,e₁,e₂,b⟩ := conjugate_pair hf.level t G n (a p) h
  rw [v] at e₁ e₂
  obtain ⟨s,m,c,r⟩ := hf.unscale l t e₁ e₂
  haveI : NeZero N := ⟨hf.level.ne'⟩
  have hq := hf.level
  have hc : p.Coprime N := hp.out.coprime_iff_not_dvd.mpr
    (fun h => (show N < p by omega).not_ge (Nat.le_of_dvd hq h))
  have h₁ : ‖x‖^2 ≠ (p:ℝ)^(w+2) := by
    rw [← c,← l]
    exact hf.off_pole hp.out s m
  have h₂ : ‖y‖^2 ≠ (p:ℝ)^(w+2) := by
    rw [← r,← l]
    exact hf.off_pole hp.out ((add_comm _ _).trans s) ((mul_comm _ _).trans m)
  have he (σ : ℂ ≃+* ℂ) :
      ‖σ (χ p*x)‖ = radius p w ∧ ‖σ (χ p*y)‖ = radius p w := by
    obtain ⟨A,hA,ax,ay⟩ := b σ
    have hm : ‖σ (χ p*x)‖ * ‖σ (χ p*y)‖ = radius p w ^ 2 := by
      rw [← norm_mul,← map_mul,m,map_mul,map_pow,map_natCast σ,norm_mul,unit_norm _ hc,
        one_mul,norm_pow,Complex.norm_natCast,rad_sq,show k-1=w+1 by omega]
    refine both (rad_pos _) hm ?_ ?_ (norm_nonneg _)
    · rw [map_mul,norm_mul,unit_norm _ hc,one_mul]
      exact geom_bound g (by omega) d hA _ ax (away σ h₁)
    · rw [map_mul,norm_mul,unit_norm _ hc,one_mul]
      exact geom_bound g (by omega) d hA _ ay (away σ h₂)
  refine ⟨_,_,s,m,fun σ => ?_,fun σ => ?_⟩
  · rw [(he σ).1,rad_sq,show k-1=w+1 by omega]
  · rw [(he σ).2,rad_sq,show k-1=w+1 by omega]
omit hp in
theorem pure_pairs (hf : OGP.Form N k χ a) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime], Pair p k (a p) (χ p*(p:ℂ)^(k-1)) := by
  let w := k-2
  have l : k = w+2 := (Nat.sub_add_cancel hf.weight).symm
  obtain ⟨Z,j,g⟩ := Geo.labelled_exists hf.level
  filter_upwards [eventually_gt_atTop (5*N),eventually_ge_atTop (Z.threshold w)] with p hp hd _
  exact pure_at g hf l hp hd
end GLPrime.Growth
end
end

end DeltaShadowAngles
