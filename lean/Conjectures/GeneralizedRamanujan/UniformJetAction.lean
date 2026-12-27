import Conjectures.GeneralizedRamanujan.CentralPositionIdeal

/- EDGE volume II, Appendix A, lines 152 and 202. Uniform action of truncated positive loops. -/
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace DiscRepresentation
variable {l : ℕ} (ρ : DiscRepresentation k H l)

def matrix (x : Loop k R H) : LoopMatrix R l := (ρ.act _ x).val

theorem matrix_change (f : R →ₐ[k] S) (x : Loop k R H) (i j : Fin l) :
    ρ.matrix (changeBase f H x) i j = punctMap f (ρ.matrix x i j) := by
  unfold matrix changeBase
  rw [ρ.natural]
  rfl

theorem matrix_integral (a : integralLoops k R H) : MatrixPole 0 (ρ.matrix a.val) := by
  obtain ⟨a,y,rfl⟩ := a
  intro i j
  refine ⟨(ρ.act _ y).val i j,?_⟩
  rw [pow_zero,map_one,one_mul]
  unfold matrix toLoop
  rw [ρ.natural]
  rfl

theorem matrix_translate {n : ℕ} (a b : integralLoops k R H) (x : Loop k R H)
    (hx : MatrixPole n (ρ.matrix x)) : MatrixPole n (ρ.matrix (a.val * x * b.val)) := by
  have h := ((ρ.matrix_integral a).mul hx).mul (ρ.matrix_integral b)
  rw [zero_add,add_zero] at h
  unfold matrix
  rw [map_mul,map_mul]
  exact h

def poleIdeal (n : ℕ) (x : Loop k R H) : Ideal R :=
  Ideal.span (Set.range fun p : Fin l × Fin l × ℕ =>
    negative (p.2.2+1) (inc R (X^n) * ρ.matrix x p.1 p.2.1))

theorem poleIdeal_bot (n : ℕ) (x : Loop k R H) :
    ρ.poleIdeal n x = ⊥ ↔ MatrixPole n (ρ.matrix x) := by
  rw [poleIdeal,← le_bot_iff,Ideal.span_le]
  constructor
  · intro h i j
    have t : ∀ d, negative (d+1) (inc R (X^n) * ρ.matrix x i j) = 0 :=
      fun d => h ⟨(i,j,d),rfl⟩
    obtain ⟨a,ha⟩ := (integral_iff_negative _).mpr t
    exact ⟨a,ha.symm⟩
  · rintro h _ ⟨⟨i,j,d⟩,rfl⟩
    obtain ⟨a,ha⟩ := h i j
    exact (integral_iff_negative _).mp ⟨a,ha.symm⟩ d



end DiscRepresentation
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace DiscRepresentation
variable {l : ℕ} (ρ : DiscRepresentation k H l) (n : ℕ)

theorem poleIdeal_change (f : R →ₐ[k] S) (x : Loop k R H) :
    Ideal.map f.toRingHom (ρ.poleIdeal n x) = ρ.poleIdeal n (changeBase f H x) := by
  unfold poleIdeal
  rw [Ideal.map_span,← Set.range_comp]
  congr 2
  funext p
  have t := negative_change f (inc R (X^n) * ρ.matrix x p.1 p.2.1) (p.2.2+1)
  change negative _ (punctMap f (inclusion k R _ * _)) = _ at t
  rw [map_mul,punct_inc,map_pow,show discMap f X = X from PowerSeries.map_X _,
    ← ρ.matrix_change] at t
  exact t.symm

theorem poleIdeal_le (x : Loop k R H) (J : Ideal R) :
    ρ.poleIdeal n x ≤ J ↔ MatrixPole n (ρ.matrix (changeBase (Ideal.Quotient.mkₐ k J) H x)) := by
  rw [← ρ.poleIdeal_bot,← ρ.poleIdeal_change,← le_bot_iff,Ideal.map_le_iff_le_comap]
  change _ ↔ ρ.poleIdeal n x ≤ RingHom.ker (Ideal.Quotient.mk J)
  rw [Ideal.mk_ker]

theorem translate_le (a b : integralLoops k R H) (x : Loop k R H) :
    ρ.poleIdeal n (a.val * x * b.val) ≤ ρ.poleIdeal n x := by
  let f := Ideal.Quotient.mkₐ k (ρ.poleIdeal n x)
  rw [ρ.poleIdeal_le,map_mul,map_mul]
  exact ρ.matrix_translate ⟨_,integral_change f _ a.property⟩
    ⟨_,integral_change f _ b.property⟩ _ ((ρ.poleIdeal_le n x _).mp le_rfl)

def poleEquations : LoopEquations k H where
  ideal := ρ.poleIdeal n
  change := ρ.poleIdeal_change n
  invariant a b x := by
    apply le_antisymm (ρ.translate_le n a b x)
    have e := ρ.translate_le n a⁻¹ b⁻¹ (a.val * x * b.val)
    rwa [Subgroup.coe_inv,Subgroup.coe_inv,← mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right] at e

theorem bound_pole (μ : DiscCocharacter k H) (h : MatrixPole n (ρ.matrix (μ.atParameter k)))
    (x : Loop k R H) (hx : μ.bounded x) : MatrixPole n (ρ.matrix x) := by
  have a : μ.ContainsOrbit (ρ.poleEquations n) :=
    (μ.contains_iff _).mpr ((ρ.poleIdeal_bot n _).mpr h)
  exact (ρ.poleIdeal_bot n x).mp (bot_unique ((μ.least a x).trans hx.le))



end DiscRepresentation
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace DiscRepresentation
variable {l d : ℕ} (ρ : DiscRepresentation k H l) (μ : Fin d → DiscCocharacter k H)

theorem position_both {n : ℕ} (ν : DiscCocharacter k H)
    (h : Both n (ρ.act _ (ν.atParameter k))) (x : Loop k R H) (hx : ν.bounded x) :
    Both n (ρ.act _ x) := by
  refine ⟨ρ.bound_pole n ν h.1 x hx,?_⟩
  rw [← map_inv]
  have t : ν.opposite.bounded x⁻¹ := (ν.swapped x).trans hx
  apply ρ.bound_pole n ν.opposite _ _ t
  rw [ν.opposite_parameter,matrix,map_inv]
  exact h.2

theorem uniform_positions :
    ∃ n : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (σ : Loop k R H →* Loop k R H)
      (A : FramedChain σ d), A.bounded μ → ∀ i, Both n (ρ.act _ (A.arrow i)) := by
  have kbound : ∃ n, ∀ i, Both n (ρ.act _ ((μ i).atParameter k)) := by
    apply finite_bound (fun i n => Both n (ρ.act _ ((μ i).atParameter k)))
      (fun _ _ _ e h => h.mono e)
    intro i
    obtain ⟨a,ha⟩ := matrix_bound (ρ.matrix ((μ i).atParameter k))
    obtain ⟨b,hb⟩ := matrix_bound (ρ.matrix ((μ i).atParameter k)⁻¹)
    refine ⟨max a b,fun s t => (ha s t).mono (le_max_left _ _),?_⟩
    rw [← map_inv]
    exact fun s t => (hb s t).mono (le_max_right _ _)
  obtain ⟨n,hn⟩ := kbound
  refine ⟨n,?_⟩
  intro R _ _ σ A h i
  have t := (ρ.position_both (μ i) (hn i) _ ((A.bounded_iff μ).mp h i)).inv
  rwa [FramedChain.position,map_inv,inv_inv] at t


end DiscRepresentation
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

variable {l n m : ℕ}

def JetCongruent (n : ℕ) (a b : LoopMatrix R l) : Prop :=
  ∃ c : LoopMatrix R l, MatrixPole 0 c ∧ a - b = inc R (X^n) • c

theorem clear_matrix {a : LoopMatrix R l} (ha : MatrixPole n a) :
    MatrixPole 0 (inc R (X^n) • a) := by
  intro i j
  obtain ⟨u,hu⟩ := ha i j
  refine ⟨u,?_⟩
  rw [pow_zero,map_one,one_mul]
  exact hu

theorem JetCongruent.sandwich {a b c d : LoopMatrix R l}
    (h : JetCongruent (m + (n+n)) a b) (hc : MatrixPole n c) (hd : MatrixPole n d) :
    JetCongruent m (c * a * d) (c * b * d) := by
  obtain ⟨x,hx,e⟩ := h
  refine ⟨inc R (X^(n+n)) • (c*x*d),?_,?_⟩
  · apply clear_matrix
    simpa only [Nat.add_zero] using (hc.mul hx).mul hd
  · rw [← sub_mul,← mul_sub,e,mul_smul_comm,smul_mul_assoc,smul_smul,pow_add,map_mul]

theorem JetCongruent.conjugate {a : LoopMatrix R l} {g : (LoopMatrix R l)ˣ}
    (h : JetCongruent (m + (n+n)) a 1) (hg : Both n g) :
    JetCongruent m ((g⁻¹).val * a * g.val) 1 := by
  simpa only [mul_one,Units.inv_mul] using h.sandwich hg.2 hg.1


end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

open WithConv
namespace DiscRepresentation
variable {l : ℕ} (ρ : DiscRepresentation k H l)

def universal : Points k⟦X⟧ H H := toConv (AlgHom.id _ _)

def coordinates (ρ : DiscRepresentation k H l) : Set H :=
  Set.range (fun ij : Fin l × Fin l => (ρ.act H (universal (k := k))).val ij.1 ij.2) ∪
  Set.range (fun ij : Fin l × Fin l => ((ρ.act H (universal (k := k)))⁻¹).val ij.1 ij.2)

def ClosedEmbedding : Prop := Algebra.adjoin k⟦X⟧ ρ.coordinates = ⊤

theorem detect_integral (e : ρ.ClosedEmbedding) (x : Loop k R H) (h : Both 0 (ρ.act _ x)) :
    x ∈ integralLoops k R H := by
  have t : ρ.act _ x = Matrix.GeneralLinearGroup.map x.ofConv.toRingHom
      (ρ.act H (universal (k := k))) := ρ.natural x.ofConv (universal (k := k))
  rw [t] at h
  let B := (inclusion k R).range.comap x.ofConv
  have hB : ρ.coordinates ⊆ B := by
    rintro _ (⟨⟨i,j⟩,rfl⟩|⟨⟨i,j⟩,rfl⟩)
    · obtain ⟨u,hu⟩ := h.1 i j
      rw [pow_zero,map_one,one_mul] at hu
      exact ⟨u,hu.symm⟩
    · have g := h.2
      rw [← map_inv] at g
      obtain ⟨u,hu⟩ := g i j
      rw [pow_zero,map_one,one_mul] at hu
      exact ⟨u,hu.symm⟩
  have all : ⊤ ≤ B := e ▸ Algebra.adjoin_le hB
  rw [integral_iff_values]
  intro a
  exact (integral_iff_negative _).mp (all (show a ∈ (⊤ : Subalgebra k⟦X⟧ H) from Algebra.mem_top))


end DiscRepresentation
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

variable {l n : ℕ}

theorem JetCongruent.integral {a : LoopMatrix R l} (h : JetCongruent 0 a 1) :
    MatrixPole 0 a := by
  obtain ⟨c,hc,e⟩ := h
  rw [pow_zero,map_one,one_smul] at e
  rw [sub_eq_iff_eq_add.mp e]
  intro i j
  rw [Matrix.add_apply]
  apply (hc i j).add
  refine ⟨(1 : Matrix (Fin l) (Fin l) R⟦X⟧) i j,?_⟩
  by_cases e : i = j <;> simp [Matrix.one_apply,e]

namespace DiscRepresentation
variable (ρ : DiscRepresentation k H l)

def principal (m : ℕ) (u : Loop k R H) : Prop :=
  JetCongruent m (ρ.matrix u) 1 ∧ JetCongruent m (ρ.matrix u⁻¹) 1

theorem jet_fixes (e : ρ.ClosedEmbedding) {u x : Loop k R H} (h : ρ.principal (n+n) u)
    (hx : Both n (ρ.act _ x)) :
    x⁻¹ * u * x ∈ integralLoops k R H := by
  have part (y : Loop k R H) (hy : JetCongruent (n+n) (ρ.matrix y) 1) :
      MatrixPole 0 (ρ.matrix (x⁻¹ * y * x)) := by
    have t : JetCongruent (0 + (n+n)) (ρ.matrix y) 1 := by rwa [zero_add]
    have z := (t.conjugate hx).integral
    unfold matrix
    rw [map_mul,map_mul,map_inv]
    exact z
  apply ρ.detect_integral e
  refine ⟨part u h.1,?_⟩
  rw [← map_inv,mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
  exact part u⁻¹ h.2


end DiscRepresentation
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace FramedChain
variable {l n d : ℕ} {σ : Loop k R H →* Loop k R H} (A : FramedChain σ d)

def relative (i : Fin (d+1)) := (A.frame 0)⁻¹ * A.frame i

theorem step_relative (i : Fin d) :
    A.relative i.succ = A.relative i.castSucc * A.position i := by
  rw [relative,relative,position_eq,mul_assoc,mul_inv_cancel_left]

theorem relative_bound (ρ : DiscRepresentation k H l) (h : ∀ i, Both n (ρ.act _ (A.arrow i)))
    (i : Fin (d+1)) : Both (i.val*n) (ρ.act _ (A.relative i)) := by
  induction i using Fin.induction with
  | zero =>
    rw [relative,inv_mul_cancel,map_one,Fin.val_zero,zero_mul]
    have h1 := ρ.matrix_integral (R := R) 1
    unfold DiscRepresentation.matrix at h1
    rw [Subgroup.coe_one,map_one] at h1
    exact ⟨h1,by rw [inv_one]; exact h1⟩
  | succ i hi =>
    rw [step_relative,position,map_mul,map_inv,Fin.val_succ,add_mul,one_mul]
    exact hi.mul (h i).inv

end FramedChain

namespace DiscRepresentation
variable {l d : ℕ} (ρ : DiscRepresentation k H l) (μ : Fin d → DiscCocharacter k H)

theorem uniform_jet (e : ρ.ClosedEmbedding) :
    ∃ m : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (σ : Loop k R H →* Loop k R H)
      (A : FramedChain σ d), A.bounded μ → ∀ u : Loop k R H, ρ.principal m u →
      ∀ i : Fin (d+1), (QuotientGroup.mk (u * A.relative i) : Loop k R H ⧸ integralLoops k R H) =
        QuotientGroup.mk (A.relative i) := by
  obtain ⟨n,h⟩ := ρ.uniform_positions μ
  refine ⟨d*n+d*n,?_⟩
  intro R _ _ σ A ha u hu i
  symm
  apply QuotientGroup.eq.mpr
  rw [← mul_assoc]
  exact ρ.jet_fixes e hu ((A.relative_bound ρ (h R σ A ha) i).mono
    (Nat.mul_le_mul_right n (Nat.le_of_lt_succ i.isLt)))


end DiscRepresentation
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

open WithConv

def jetIdeal (R : Type) [CommRing R] (m : ℕ) : Ideal R⟦X⟧ :=
  Ideal.span {(X : R⟦X⟧)^m}

abbrev JetRing (R : Type) [CommRing R] (m : ℕ) := R⟦X⟧ ⧸ jetIdeal R m

def jetReduction (k H R : Type) [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] (m : ℕ) :
    Positive k R H →* Points k⟦X⟧ H (JetRing R m) :=
  extend H (Ideal.Quotient.mkₐ k⟦X⟧ (jetIdeal R m))

theorem jet_eq_iff {m : ℕ} (u v : Positive k R H) :
    jetReduction k H R m u = jetReduction k H R m v ↔
      ∀ a : H, (X : R⟦X⟧)^m ∣ u.ofConv a - v.ofConv a := by
  constructor
  · intro h a
    have t := congrArg (fun x : Points k⟦X⟧ H (JetRing R m) => x.ofConv a) h
    exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq (I := jetIdeal R m)).mp t)
  · intro h
    apply WithConv.ext
    apply AlgHom.ext
    intro a
    exact (Ideal.Quotient.eq (I := jetIdeal R m)).mpr (Ideal.mem_span_singleton.mpr (h a))

theorem jet_eq_coeff {m : ℕ} (u v : Positive k R H) :
    jetReduction k H R m u = jetReduction k H R m v ↔
    ∀ a : H, ∀ i : ℕ, i < m → coeff i (u.ofConv a) = coeff i (v.ofConv a) := by
  simp only [jet_eq_iff,X_pow_dvd_iff,map_sub,sub_eq_zero]


end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace DiscRepresentation
variable {l m : ℕ} (ρ : DiscRepresentation k H l) {u v : Positive k R H}

theorem jet_matrix (h : jetReduction k H R m u = jetReduction k H R m v) :
    JetCongruent m (ρ.matrix (toLoop k R H u)) (ρ.matrix (toLoop k R H v)) := by
  let f := Ideal.Quotient.mkₐ k⟦X⟧ (jetIdeal R m)
  have t := congrArg (ρ.act (JetRing R m)) h
  unfold jetReduction at t
  rw [ρ.natural,ρ.natural] at t
  have div (i j : Fin l) : (X : R⟦X⟧)^m ∣ (ρ.act _ u).val i j - (ρ.act _ v).val i j := by
    have he : f ((ρ.act _ u).val i j) = f ((ρ.act _ v).val i j) :=
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin l) (JetRing R m) => g.val i j) t
    exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq (I := jetIdeal R m)).mp he)
  choose c hc using div
  refine ⟨Matrix.of fun i j => inc R (c i j),?_,?_⟩
  · intro i j
    exact ⟨c i j,by rw [pow_zero,map_one,one_mul];rfl⟩
  · unfold matrix toLoop
    rw [ρ.natural,ρ.natural]
    ext i j
    change inc R ((ρ.act _ u).val i j) - inc R ((ρ.act _ v).val i j) =
      inc R (X^m) * inc R (c i j)
    rw [← map_sub,hc,map_mul]

theorem principal_of_jet (h : jetReduction k H R m u = 1) :
    ρ.principal m (toLoop k R H u) := by
  have step (x : Positive k R H) (e : jetReduction k H R m x = 1) :
      JetCongruent m (ρ.matrix (toLoop k R H x)) 1 := by
    have t := ρ.jet_matrix (e.trans (map_one (jetReduction k H R m)).symm)
    rw [map_one,matrix,matrix,map_one] at t
    exact t
  refine ⟨step u h,?_⟩
  rw [← map_inv]
  exact step _ (by rw [map_inv,h,inv_one])


end DiscRepresentation
end
end ResearchSupport.Defs.Ramanujan.C3.Disc
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {k H R S : Type} [Field k] [CommRing H] [HopfAlgebra k⟦X⟧ H]
    [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

namespace FramedChain
variable {d : ℕ} {σ : Loop k R H →* Loop k R H} (A : FramedChain σ d)

def moveLattices (u : Positive k R H) (i : Fin (d+1)) : Loop k R H ⧸ integralLoops k R H :=
  QuotientGroup.mk (toLoop k R H u * A.relative i)

theorem move_eq (u v : Positive k R H) (i : Fin (d+1))
    (h : A.moveLattices (v⁻¹ * u) i = QuotientGroup.mk (A.relative i)) :
    A.moveLattices u i = A.moveLattices v i := by
  unfold moveLattices at *
  rw [map_mul,map_inv,mul_assoc] at h
  symm
  apply QuotientGroup.eq.mpr
  rw [mul_inv_rev,mul_assoc]
  exact QuotientGroup.eq.mp h.symm

end FramedChain

namespace DiscRepresentation
variable {l d : ℕ} (ρ : DiscRepresentation k H l) (μ : Fin d → DiscCocharacter k H)

theorem equal_jets (e : ρ.ClosedEmbedding) :
    ∃ m : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (σ : Loop k R H →* Loop k R H)
      (A : FramedChain σ d), A.bounded μ → ∀ u v : Positive k R H,
      jetReduction k H R m u = jetReduction k H R m v → A.moveLattices u = A.moveLattices v := by
  obtain ⟨m,h⟩ := ρ.uniform_jet μ e
  refine ⟨m,?_⟩
  intro R _ _ σ A hA u v huv
  have t : jetReduction k H R m (v⁻¹ * u) = 1 := by
    rw [map_mul,map_inv,huv,inv_mul_cancel]
  exact funext fun i => A.move_eq u v i (h R σ A hA _ (ρ.principal_of_jet t) i)


end DiscRepresentation
end
end ResearchSupport.Defs.Ramanujan.C3.Disc

open ResearchSupport.Defs.Ramanujan.C3.Disc

theorem Conjectures.GeneralizedRamanujan.UniformJetAction :
  (by
  classical
  exact ∀ (k H : Type) [Field k] [Fintype k] [CommRing H] [HopfAlgebra (PowerSeries k) H] (l d : ℕ) (ρ : ResearchSupport.Defs.Ramanujan.C3.Disc.DiscRepresentation k H l) (μ : Fin d → ResearchSupport.Defs.Ramanujan.C3.Disc.DiscCocharacter k H), let g := ρ.act H (WithConv.toConv (AlgHom.id (PowerSeries k) H)); Algebra.adjoin (PowerSeries k) (Set.range (fun ij : Fin l × Fin l => g.val ij.1 ij.2) ∪ Set.range (fun ij : Fin l × Fin l => (g⁻¹).val ij.1 ij.2)) = ⊤ → ∃ m : ℕ, ∀ (R : Type) [CommRing R] [Algebra k R] (A : ResearchSupport.Defs.Ramanujan.C3.Disc.FramedChain (ResearchSupport.Defs.Ramanujan.C3.Disc.τ k R H) d), A.bounded μ → ∀ u v : ResearchSupport.Defs.Ramanujan.C3.Disc.Positive k R H, (∀ a : H, ∀ j : ℕ, j < m → PowerSeries.coeff j (WithConv.ofConv u a) = PowerSeries.coeff j (WithConv.ofConv v a)) → ∀ i : Fin (d+1), (QuotientGroup.mk (ResearchSupport.Defs.Ramanujan.C3.Disc.toLoop k R H u * ((A.frame 0)⁻¹ * A.frame i)) : ResearchSupport.Defs.Ramanujan.C3.Disc.Loop k R H ⧸ ResearchSupport.Defs.Ramanujan.C3.Disc.integralLoops k R H) = QuotientGroup.mk (ResearchSupport.Defs.Ramanujan.C3.Disc.toLoop k R H v * ((A.frame 0)⁻¹ * A.frame i))) := by
  classical
  intro k H _ _ _ _ l d ρ μ g he
  obtain ⟨m,hm⟩ := ρ.equal_jets μ he
  refine ⟨m,?_⟩
  intro R _ _ A ha u v h i
  exact congrFun (hm R (τ k R H) A ha u v ((jet_eq_coeff u v).mpr h)) i
