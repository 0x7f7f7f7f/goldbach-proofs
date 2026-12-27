import Conjectures.GeneralizedRamanujan.UniformJetAction

/- EDGE volume II, Appendix A, lines 152 and 202. Uniform action of truncated positive loops. -/
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

def latticeBase (f : R →ₐ[k] S) :
    Loop k R H ⧸ integralLoops k R H → Loop k S H ⧸ integralLoops k S H :=
  Quotient.lift (fun x => QuotientGroup.mk (changeBase f H x)) (by
    intro x y h
    apply QuotientGroup.eq.mpr
    rw [← map_inv,← map_mul]
    exact integral_change f _ (QuotientGroup.leftRel_apply.mp h))

def positiveBase (f : R →ₐ[k] S) : Positive k R H →* Positive k S H := extend H (discMap f)

theorem positive_base (f : R →ₐ[k] S) (u : Positive k R H) :
    changeBase f H (toLoop k R H u) = toLoop k S H (positiveBase f u) := by
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  exact punct_inc f (u.ofConv a)

theorem jet_base (f : R →ₐ[k] S) {m : ℕ} {u v : Positive k R H}
    (h : jetReduction k H R m u = jetReduction k H R m v) :
    jetReduction k H S m (positiveBase f u) = jetReduction k H S m (positiveBase f v) := by
  rw [jet_eq_coeff] at h ⊢
  intro a i hi
  change coeff i (PowerSeries.map f.toRingHom (u.ofConv a)) =
    coeff i (PowerSeries.map f.toRingHom (v.ofConv a))
  rw [coeff_map,coeff_map,h a i hi]

namespace FramedChain
variable [Fintype k] {d : ℕ} (A : FramedChain (τ k R H) d)

theorem move_base (f : R →ₐ[k] S) (u : Positive k R H) (i : Fin (d+1)) :
    latticeBase f (A.moveLattices u i) = (A.baseChange f).moveLattices (positiveBase f u) i := by
  change QuotientGroup.mk (changeBase f H (toLoop k R H u * A.relative i)) =
    (QuotientGroup.mk _ : Loop k S H ⧸ integralLoops k S H)
  rw [map_mul,positive_base,relative,map_mul,map_inv]
  rfl



end FramedChain
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

abbrev LiftableJet (k H R : Type) [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] (m : ℕ) := ↥(jetReduction k H R m).range

variable {m : ℕ}
def jetOf (m : ℕ) (u : Positive k R H) : LiftableJet k H R m := ⟨_,u,rfl⟩

def liftJet (z : LiftableJet k H R m) : Positive k R H := z.property.choose

theorem jet_lift (z : LiftableJet k H R m) : jetOf m (liftJet z) = z :=
  Subtype.ext z.property.choose_spec

def changeJet (f : R →ₐ[k] S) (z : LiftableJet k H R m) : LiftableJet k H S m :=
  jetOf m (positiveBase f (liftJet z))

theorem change_jetOf (f : R →ₐ[k] S) (u : Positive k R H) :
    changeJet f (jetOf m u) = jetOf m (positiveBase f u) :=
  Subtype.ext (jet_base f (jetOf m u).property.choose_spec)

namespace FramedChain
variable {d : ℕ} {σ : Loop k R H →* Loop k R H} (A : FramedChain σ d)
def factor (z : LiftableJet k H R m) := A.moveLattices (liftJet z)

def Factors (m : ℕ) : Prop := ∀ u : Positive k R H, A.factor (jetOf m u) = A.moveLattices u

theorem factor_unique (h : A.Factors m)
    (g : LiftableJet k H R m → Fin (d+1) → Loop k R H ⧸ integralLoops k R H)
    (hg : ∀ u, g (jetOf m u) = A.moveLattices u) : g = A.factor := by
  funext z
  rw [← jet_lift z,hg,h]

theorem factor_base [Fintype k] (B : FramedChain (τ k R H) d) (f : R →ₐ[k] S)
    (h : (B.baseChange f).Factors m) (z : LiftableJet k H R m) (i : Fin (d+1)) :
    latticeBase f (B.factor z i) = (B.baseChange f).factor (changeJet f z) i := by
  unfold changeJet
  rw [h]
  exact B.move_base f _ i



end FramedChain
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace DiscRepresentation
variable {l d : ℕ} (ρ : DiscRepresentation k H l) (μ : Fin d → DiscCocharacter k H)

theorem common_factor (e : ρ.ClosedEmbedding) :
    ∃ m : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (σ : Loop k R H →* Loop k R H)
      (A : FramedChain σ d), A.bounded μ → A.Factors m := by
  obtain ⟨m,h⟩ := ρ.equal_jets μ e
  refine ⟨m,?_⟩
  intro R _ _ σ A hA u
  exact h R σ A hA (liftJet (jetOf m u)) u (jetOf m u).property.choose_spec

theorem natural_factor [Fintype k] (e : ρ.ClosedEmbedding) :
    ∃ m : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (A : FramedChain (τ k R H) d),
      A.bounded μ → A.Factors m ∧
      ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
        (z : LiftableJet k H R m) (i : Fin (d+1)),
        latticeBase f (A.factor z i) = (A.baseChange f).factor (changeJet f z) i := by
  obtain ⟨m,h⟩ := ρ.common_factor μ e
  refine ⟨m,?_⟩
  intro R _ _ A ha
  refine ⟨h R _ A ha,?_⟩
  intro S _ _ f
  have hb := (A.bounded_change_iff μ f).mpr (ha.le.trans bot_le)
  exact FramedChain.factor_base A f (h S _ _ hb)


end DiscRepresentation
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

open Submodule

theorem complete_power {A : Type} [CommRing A] (I : Ideal A) [IsAdicComplete I A]
    {m : ℕ} (hm : 0 < m) : IsAdicComplete (I^m) A where
  haus' x hx := by
    apply IsHausdorff.haus' (I := I)
    intro n
    have t := hx n
    rw [← pow_mul] at t
    exact SModEq.mono (smul_mono (Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left n hm)) le_rfl) t
  prec' f hf := by
    have h (i j : ℕ) (e : i ≤ j) := hf e
    have h' : ∀ {i j : ℕ}, i ≤ j → f i ≡ f j [SMOD (I ^ i • ⊤ : Submodule A A)] := by
      intro i j e
      have t := h i j e
      rw [← pow_mul] at t
      exact SModEq.mono (smul_mono (Ideal.pow_le_pow_right (Nat.le_mul_of_pos_left i hm)) le_rfl) t
    obtain ⟨a,ha⟩ := IsPrecomplete.prec' (I := I) f h'
    refine ⟨a,fun i => ?_⟩
    apply (h i (m*i) (Nat.le_mul_of_pos_left i hm)).trans
    rw [← pow_mul]
    exact ha (m*i)

theorem jet_surjective [Algebra.FormallySmooth k⟦X⟧ H] {m : ℕ} (hm : 0 < m) :
    Function.Surjective (jetReduction k H R m) := by
  have : IsAdicComplete (jetIdeal R m) R⟦X⟧ := by
    unfold jetIdeal
    rw [← Ideal.span_singleton_pow]
    exact complete_power _ hm
  intro z
  obtain ⟨x,hx⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := jetIdeal R m) z.ofConv
  exact ⟨WithConv.toConv x,WithConv.ext hx⟩


end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]


abbrev JetPoint (k H R : Type) [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] (m : ℕ) := Points k⟦X⟧ H (JetRing R m)

def jetMap (f : R →ₐ[k] S) (m : ℕ) : JetRing R m →ₐ[k⟦X⟧] JetRing S m :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ _ (jetIdeal S m)).comp (discMap f)) (by
    intro a ha
    apply (Ideal.Quotient.eq_zero_iff_mem (I := jetIdeal S m)).mpr
    change PowerSeries.map f.toRingHom a ∈ jetIdeal S m
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,map_pow,PowerSeries.map_X]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

def jetPointBase (f : R →ₐ[k] S) (m : ℕ) : JetPoint k H R m →* JetPoint k H S m :=
  extend H (jetMap f m)

theorem jetPointBase_reduce (f : R →ₐ[k] S) (m : ℕ) (u : Positive k R H) :
    jetPointBase f m (jetReduction k H R m u) = jetReduction k H S m (positiveBase f u) := rfl

variable [Algebra.FormallySmooth k⟦X⟧ H] {m : ℕ}

def smoothLift (hm : 0 < m) (z : JetPoint k H R m) : Positive k R H :=
  (jet_surjective hm z).choose

theorem reduce_smoothLift (hm : 0 < m) (z : JetPoint k H R m) :
    jetReduction k H R m (smoothLift hm z) = z := (jet_surjective hm z).choose_spec



end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]


namespace FramedChain
variable {d m : ℕ} {σ : Loop k R H →* Loop k R H} (A : FramedChain σ d)

theorem factors_mono {n : ℕ} (h : A.Factors m) (e : m ≤ n) : A.Factors n := by
  intro u
  let v := liftJet (jetOf n u)
  have t : jetReduction k H R n v = jetReduction k H R n u := (jetOf n u).property.choose_spec
  have s : jetOf m v = jetOf m u := by
    apply Subtype.ext
    exact (jet_eq_coeff v u).mpr fun a i hi => (jet_eq_coeff v u).mp t a i (lt_of_lt_of_le hi e)
  change A.moveLattices v = A.moveLattices u
  rw [← h v,← h u,s]

variable [Algebra.FormallySmooth k⟦X⟧ H]

def fullFactor (hm : 0 < m) (z : JetPoint k H R m) := A.moveLattices (smoothLift hm z)

theorem fullFactor_reduce (hm : 0 < m) (h : A.Factors m) (u : Positive k R H) :
    A.fullFactor hm (jetReduction k H R m u) = A.moveLattices u := by
  let v := smoothLift hm (jetReduction k H R m u)
  have s : jetOf m v = jetOf m u := Subtype.ext (reduce_smoothLift hm _)
  change A.moveLattices v = A.moveLattices u
  rw [← h v,← h u,s]

theorem fullFactor_unique (hm : 0 < m) (h : A.Factors m)
    (g : JetPoint k H R m → Fin (d+1) → Loop k R H ⧸ integralLoops k R H)
    (hg : ∀ u, g (jetReduction k H R m u) = A.moveLattices u) : g = A.fullFactor hm := by
  funext z
  obtain ⟨u,rfl⟩ := jet_surjective hm z
  rw [hg,A.fullFactor_reduce hm h]

theorem fullFactor_base [Fintype k] (B : FramedChain (τ k R H) d) (f : R →ₐ[k] S)
    (hm : 0 < m) (h : (B.baseChange f).Factors m) (z : JetPoint k H R m) (i : Fin (d+1)) :
    latticeBase f (B.fullFactor hm z i) = (B.baseChange f).fullFactor hm (jetPointBase f m z) i := by
  have hz := jetPointBase_reduce f m (smoothLift hm z)
  rw [reduce_smoothLift] at hz
  rw [hz,fullFactor_reduce _ hm h]
  exact B.move_base f _ i




end FramedChain
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace FramedChain
variable {d m : ℕ} {σ : Loop k R H →* Loop k R H} (A : FramedChain σ d)

abbrev LatticeOrbit := ↥(Set.range A.moveLattices)

def orbitMove (u : Positive k R H) (x : A.LatticeOrbit) : A.LatticeOrbit :=
  ⟨fun i => toLoop k R H u • x.val i,by
    obtain ⟨v,hv⟩ := x.property
    refine ⟨u*v,?_⟩
    rw [← hv]
    funext i
    unfold moveLattices
    rw [map_mul,mul_assoc]
    rfl⟩

theorem orbitMove_mk (u v : Positive k R H) :
    A.orbitMove u ⟨A.moveLattices v,v,rfl⟩ = ⟨A.moveLattices (u*v),u*v,rfl⟩ := by
  apply Subtype.ext
  funext i
  simp only [orbitMove,moveLattices,map_mul,mul_assoc]
  rfl

variable [Algebra.FormallySmooth k⟦X⟧ H]

def jetMove (hm : 0 < m) (z : JetPoint k H R m) := A.orbitMove (smoothLift hm z)

theorem jetMove_reduce (hm : 0 < m) (h : A.Factors m) (u : Positive k R H) :
    A.jetMove hm (jetReduction k H R m u) = A.orbitMove u := by
  funext x
  obtain ⟨_,v,rfl⟩ := x
  unfold jetMove
  rw [orbitMove_mk,orbitMove_mk]
  apply Subtype.ext
  change A.moveLattices (_ * v) = A.moveLattices (u * v)
  rw [← A.fullFactor_reduce hm h,← A.fullFactor_reduce hm h (u*v),map_mul,map_mul,
    reduce_smoothLift]

abbrev jetAction (hm : 0 < m) (h : A.Factors m) : MulAction (JetPoint k H R m) A.LatticeOrbit where
  smul := A.jetMove hm
  one_smul x := by
    change A.jetMove hm 1 x = x
    rw [← map_one (jetReduction k H R m),A.jetMove_reduce hm h]
    obtain ⟨_,v,rfl⟩ := x
    rw [orbitMove_mk]
    simp
  mul_smul z w x := by
    obtain ⟨u,rfl⟩ := jet_surjective hm z
    obtain ⟨v,rfl⟩ := jet_surjective hm w
    change A.jetMove hm (_ * _) x = A.jetMove hm _ (A.jetMove hm _ x)
    rw [← map_mul,A.jetMove_reduce hm h,A.jetMove_reduce hm h,A.jetMove_reduce hm h]
    obtain ⟨_,t,rfl⟩ := x
    rw [orbitMove_mk,orbitMove_mk,orbitMove_mk]
    simp [mul_assoc]


end FramedChain
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace FramedChain
variable [Fintype k] {d m : ℕ} (A : FramedChain (τ k R H) d)

def orbitBase (f : R →ₐ[k] S) (x : A.LatticeOrbit) : (A.baseChange f).LatticeOrbit :=
  ⟨fun i => latticeBase f (x.val i),by
    obtain ⟨v,hv⟩ := x.property
    refine ⟨positiveBase f v,?_⟩
    rw [← hv]
    exact funext fun i => (A.move_base f v i).symm⟩

theorem orbitBase_mk (f : R →ₐ[k] S) (v : Positive k R H) :
    A.orbitBase f ⟨A.moveLattices v,v,rfl⟩ =
      ⟨(A.baseChange f).moveLattices (positiveBase f v),positiveBase f v,rfl⟩ :=
  Subtype.ext (funext fun i => A.move_base f v i)

theorem jetMove_base [Algebra.FormallySmooth k⟦X⟧ H] (hm : 0 < m) (f : R →ₐ[k] S)
    (h : A.Factors m) (h' : (A.baseChange f).Factors m) (z : JetPoint k H R m)
    (x : A.LatticeOrbit) :
    A.orbitBase f (A.jetMove hm z x) =
      (A.baseChange f).jetMove hm (jetPointBase f m z) (A.orbitBase f x) := by
  obtain ⟨u,rfl⟩ := jet_surjective hm z
  obtain ⟨_,v,rfl⟩ := x
  rw [jetPointBase_reduce,A.jetMove_reduce hm h,jetMove_reduce _ hm h',
    orbitMove_mk,orbitBase_mk,orbitBase_mk,orbitMove_mk]
  simp only [map_mul]


end FramedChain
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]


namespace DiscRepresentation
variable [Fintype k] [Algebra.FormallySmooth k⟦X⟧ H]
    {l d : ℕ} (ρ : DiscRepresentation k H l) (μ : Fin d → DiscCocharacter k H)

theorem smooth_jet_action (e : ρ.ClosedEmbedding) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → ∃ hn : 0 < n,
      ∀ (R : Type) [CommRing R] [Algebra k R] (A : FramedChain (τ k R H) d), A.bounded μ →
      (∃! α : MulAction (JetPoint k H R n) A.LatticeOrbit,
        ∀ u : Positive k R H, α.smul (jetReduction k H R n u) = A.orbitMove u) ∧
      ∀ (S : Type) [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
        (z : JetPoint k H R n) (x : A.LatticeOrbit),
        A.orbitBase f (A.jetMove hn z x) =
          (A.baseChange f).jetMove hn (jetPointBase f n z) (A.orbitBase f x) := by
  obtain ⟨m,h⟩ := ρ.common_factor μ e
  refine ⟨m+1,fun n en => ⟨Nat.lt_of_succ_le (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le m)) en),?_⟩⟩
  intro R _ _ A ha
  have hn : 0 < n := Nat.lt_of_succ_le (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le m)) en)
  have hA := A.factors_mono (h R _ A ha) (Nat.le_of_succ_le en)
  constructor
  · refine ⟨A.jetAction hn hA,A.jetMove_reduce hn hA,?_⟩
    intro β hb
    have eq_act {U T : Type} [Monoid U] (a b : MulAction U T)
        (hab : a.smul = b.smul) : a = b := by
      cases a with | @mk a ha =>
        cases b with | @mk b hb =>
          cases a with | @mk a ha' =>
            cases b with | @mk b hb' =>
              cases a with | @mk a =>
                cases b with | @mk b =>
                  change a = b at hab
                  subst b
                  rfl
    apply eq_act
    funext z
    obtain ⟨u,rfl⟩ := jet_surjective hn z
    exact (hb u).trans (A.jetMove_reduce hn hA u).symm
  · intro S _ _ f
    have hb := (A.bounded_change_iff μ f).mpr (ha.le.trans bot_le)
    exact A.jetMove_base hn f hA ((A.baseChange f).factors_mono (h S _ _ hb) (Nat.le_of_succ_le en))


end DiscRepresentation
end
end ResearchSupport.Defs.Ramanujan.C3.Disc

open ResearchSupport.Defs.Ramanujan.C3.Disc

theorem Conjectures.GeneralizedRamanujan.SmoothJetOrbit :
  (by
  classical
  exact ∀ (k H : Type) [Field k] [Fintype k] [CommRing H] [HopfAlgebra (PowerSeries k) H] [Algebra.FormallySmooth (PowerSeries k) H] (l d : ℕ) (ρ : ResearchSupport.Defs.Ramanujan.C3.Disc.DiscRepresentation k H l) (μ : Fin d → ResearchSupport.Defs.Ramanujan.C3.Disc.DiscCocharacter k H), ρ.ClosedEmbedding → ∃ m : ℕ, ∀ n : ℕ, m ≤ n → 0 < n ∧ ∀ (R : Type) [CommRing R] [Algebra k R], Function.Surjective (ResearchSupport.Defs.Ramanujan.C3.Disc.jetReduction k H R n) ∧ ∀ (A : ResearchSupport.Defs.Ramanujan.C3.Disc.FramedChain (ResearchSupport.Defs.Ramanujan.C3.Disc.τ k R H) d), A.bounded μ → ∃! α : MulAction (ResearchSupport.Defs.Ramanujan.C3.Disc.Points (PowerSeries k) H (ResearchSupport.Defs.Ramanujan.C3.Disc.JetRing R n)) ↥(Set.range A.moveLattices), ∀ (u : ResearchSupport.Defs.Ramanujan.C3.Disc.Positive k R H) (x : ↥(Set.range A.moveLattices)) (i : Fin (d+1)), (α.smul (ResearchSupport.Defs.Ramanujan.C3.Disc.jetReduction k H R n u) x).val i = ResearchSupport.Defs.Ramanujan.C3.Disc.toLoop k R H u • x.val i) := by
  classical
  intro k H _ _ _ _ _ l d ρ μ he
  obtain ⟨m,h⟩ := ρ.smooth_jet_action μ he
  refine ⟨m,?_⟩
  intro n en
  obtain ⟨hn,h'⟩ := h n en
  refine ⟨hn,?_⟩
  intro R _ _
  refine ⟨jet_surjective hn,?_⟩
  intro A ha
  obtain ⟨α,hα,hu⟩ := (h' R A ha).1
  refine ⟨α,?_,?_⟩
  · intro u x i
    exact congrFun (congrArg Subtype.val (congrFun (hα u) x)) i
  · intro β hβ
    apply hu
    intro u
    funext x
    exact Subtype.ext (funext fun i => hβ u x i)
