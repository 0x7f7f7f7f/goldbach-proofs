import Conjectures.GeneralizedRamanujan.LeviParameterTransport.LocalInductionSteps

/- EDGE II V1, line 46. The real twist centralizes the dual Levi. -/
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S : StandardLevi (G.group.localPoints v) r}

def LeviReflections (S : StandardLevi (G.group.localPoints v) r) : Prop :=
  ∀ a b, SimpleWeight S.torus S.G.borel.geom a → Positive S.torus S.L.geom a →
    CorootOf S.torus a b → ∃ g ∈ S.L.geom, ∀ t, g * S.torus.t t * g⁻¹ =
      S.torus.t (t * coEval b (wtEval a t)⁻¹)

theorem reflection_pair (o : NormalizedOrders F) (e : RealExponent S)
    (a b : Weight r) (hab : pairing a b = 2) (g : S.L.geom)
    (hg : ∀ t, g.val * S.torus.t t * g.val⁻¹ =
      S.torus.t (t * coEval b (wtEval a t)⁻¹)) (i : Fin e.count) :
    pairing (e.weight i) b = 0 := by
  obtain ⟨z,hz⟩ := o.onto v (Multiplicative.ofAdd 1)
  let K := LocalField v
  let j : Kˣ →* (AlgebraicClosure K)ˣ := Units.map (algebraMap K (AlgebraicClosure K)).toMonoidHom
  let t := coEval b (j z)
  have et : t * coEval b (wtEval a t)⁻¹ = coEval b (j z)⁻¹ := by
    unfold t
    rw [eval_pair,hab]
    funext k
    simp only [Pi.mul_apply,coEval,← mul_zpow]
    congr 1
    group
  let l : S.L.geom := ⟨S.torus.t t,S.contained ⟨_,rfl⟩⟩
  let y : S.L.geom := ⟨S.torus.t (coEval b (j z)⁻¹),S.contained ⟨_,rfl⟩⟩
  have ey : g * l * g⁻¹ = y := Subtype.ext ((hg t).trans (congrArg S.torus.t et))
  let χ := (e.char i).χ (AlgebraicClosure K)
  have eq : χ y = χ l := by rw [← ey,map_mul,map_mul,map_inv,mul_comm (χ g),mul_inv_cancel_right]
  have ep : (j z)⁻¹ ^ (pairing (e.weight i) b) = j z ^ (pairing (e.weight i) b) := by
    rw [← eval_pair,← eval_pair,← e.restrict,← e.restrict]
    exact eq
  have inj : Function.Injective j := by
    intro x y h
    exact Units.ext ((algebraMap K (AlgebraicClosure K)).injective (congrArg Units.val h))
  rw [← map_inv,← map_zpow,← map_zpow] at ep
  have h := congrArg (fun x => (o.ord v x).toAdd) (inj ep)
  simp [map_zpow,hz] at h
  omega


end
end ResearchSupport.Defs.Ramanujan.C3
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {S : StandardLevi (G.group.localPoints v) r}


def CentralExponent (L : DualLeviAt C p S) (e : RealExponent S) : Prop :=
  ∀ g ∈ L.frame.J, Commute (exponentElement e D p) g

theorem reflected_central (o : NormalizedOrders F) (h : LeviReflections S)
    (L : DualLeviAt C p S) (e : RealExponent S) : CentralExponent L e := by
  let t := ∏ i, coEval (e.weight i) (normPower p.frame.q p.frame.q_gt (e.power i))
  have comm (g : GLPoints m ℂ) (hg : g ∈ DualLeviGenerators S D) :
      Commute (D.target.t t) g := by
    rcases hg with ⟨y,rfl⟩ | ⟨a,b,u,z,ha,hb,hab,hu,rfl⟩
    · exact (Commute.all t y).map D.target.t
    obtain ⟨g,hg,hr⟩ := h a b ha hb hab
    have he (i : Fin e.count) : pairing b (e.weight i) = 0 :=
      (pairing_comm _ _).trans (reflection_pair o e a b hab.1 ⟨g,hg⟩ hr i)
    have ht : wtEval b t = 1 := by
      let w : SplitPoints r ℂ →* ℂˣ := {
        toFun := wtEval b
        map_one' := by simp [wtEval]
        map_mul' := by intro x y; simp [wtEval,mul_zpow,Finset.prod_mul_distrib] }
      change w (∏ i, _) = 1
      rw [map_prod]
      apply Finset.prod_eq_one
      intro i _
      change wtEval b (coEval (e.weight i) _) = 1
      rw [eval_pair,he,zpow_zero]
    apply mul_inv_eq_iff_eq_mul.mp
    rcases hu with hu | hu
    · rw [hu.2.2.2.2.2.2,ht,Units.val_one,one_mul]
    · have hneg : wtEval (-b) t = 1 := by
        simpa [wtEval,Finset.prod_inv_distrib] using congrArg Inv.inv ht
      rw [hu.2.2.2.2.2.2,hneg,Units.val_one,one_mul]
  intro x hx
  rw [L.generated] at hx
  obtain ⟨g,hg,rfl⟩ := hx
  have hle : Subgroup.closure (DualLeviGenerators S D) ≤ Subgroup.centralizer {D.target.t t} := by
    rw [Subgroup.closure_le]
    intro y hy
    apply Subgroup.mem_centralizer_iff.mpr
    intro z hz
    rw [show z = D.target.t t from hz]
    exact (comm y hy).eq
  exact (show Commute (D.target.t t) g from Subgroup.mem_centralizer_iff.mp (hle hg) _ rfl).map (asGL m)


end
end ResearchSupport.Defs.Ramanujan.C3

open ResearchSupport.Defs.Ramanujan.C3

theorem Conjectures.GeneralizedRamanujan.RealExponentCentral :
  (by
  classical
  exact ∀ (F : Type) [Field F] (n m r : ℕ) (v : ResearchSupport.Defs.Ramanujan.Place F) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (D : ResearchSupport.Defs.Ramanujan.C3.BasedDual G B r) (C : ResearchSupport.Defs.Ramanujan.C3.PinnedAction D) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v) (S : ResearchSupport.Defs.Ramanujan.C3.StandardLevi (G.group.localPoints v) r) (L : ResearchSupport.Defs.Ramanujan.C3.DualLeviAt C p S) (o : ResearchSupport.Defs.Ramanujan.C3.NormalizedOrders F) (e : ResearchSupport.Defs.Ramanujan.C3.RealExponent S), (∀ a b, ResearchSupport.Defs.Ramanujan.C3.SimpleWeight S.torus S.G.borel.geom a → ResearchSupport.Defs.Ramanujan.C3.Positive S.torus S.L.geom a → ResearchSupport.Defs.Ramanujan.C3.CorootOf S.torus a b → ∃ g ∈ S.L.geom, ∀ t, g * S.torus.t t * g⁻¹ = S.torus.t (t * ResearchSupport.Defs.Ramanujan.C3.coEval b (ResearchSupport.Defs.Ramanujan.C3.wtEval a t)⁻¹)) → ∀ x ∈ L.frame.J, Commute (ResearchSupport.Defs.Ramanujan.C3.exponentElement e D p) x) := by
  classical
  intro F _ n m r v G B D C p S L o e h
  exact reflected_central o h L e
