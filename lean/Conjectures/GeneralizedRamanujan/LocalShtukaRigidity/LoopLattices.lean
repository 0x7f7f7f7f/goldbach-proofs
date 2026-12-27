import Mathlib

/-! EDGE II Appendix A, lines 266-278. Positive and punctured loops of
an affine group scheme over the local disc, on equal characteristic test rings. -/
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries WithConv
variable {O A B C : Type} [CommRing O] [CommRing A] [CommRing B] [CommRing C]
  [HopfAlgebra O A] [Algebra O B] [Algebra O C]

abbrev Points (O A B : Type) [CommRing O] [CommRing A] [CommRing B]
    [HopfAlgebra O A] [Algebra O B] := WithConv (A →ₐ[O] B)

def extend (A : Type) [CommRing A] [HopfAlgebra O A] (f : B →ₐ[O] C) :
    Points O A B →* Points O A C where
  toFun g := toConv (f.comp g.ofConv)
  map_one' := by
    apply WithConv.ext
    apply AlgHom.ext
    intro x
    exact f.commutes _
  map_mul' x y := WithConv.ext (AlgHom.comp_convMul_distrib f x y)

variable (k R : Type) [Field k] [CommRing R] [Algebra k R]
abbrev Punctured (R : Type) [CommRing R] := Localization.Away (X : R⟦X⟧)

def inclusion : R⟦X⟧ →ₐ[k⟦X⟧] Punctured R :=
  IsScalarTower.toAlgHom _ _ _

variable [Fintype k]
def discFrob : R⟦X⟧ →ₐ[k⟦X⟧] R⟦X⟧ where
  __ := PowerSeries.map (FiniteField.frobeniusAlgHom k R).toRingHom
  commutes' f := by
    change PowerSeries.map (FiniteField.frobeniusAlgHom k R).toRingHom _ = _
    rw [algebraMap_apply'']
    ext n
    rw [coeff_map,coeff_map]
    exact (FiniteField.frobeniusAlgHom k R).commutes _

theorem frob_X : discFrob k R X = X := PowerSeries.map_X _

def loopFrob : Punctured R →ₐ[k⟦X⟧] Punctured R :=
  IsLocalization.Away.liftAlgHom (X : R⟦X⟧) (f := (inclusion k R).comp (discFrob k R))
    (by rw [AlgHom.comp_apply,frob_X]; exact IsLocalization.Away.algebraMap_isUnit _)

theorem frob_inclusion (f : R⟦X⟧) :
    loopFrob k R (inclusion k R f) = inclusion k R (discFrob k R f) := by
  unfold loopFrob
  rw [IsLocalization.Away.liftAlgHom_apply]
  exact IsLocalization.Away.lift_eq _ _ _

variable (H : Type) [CommRing H] [HopfAlgebra k⟦X⟧ H]

abbrev Positive := Points k⟦X⟧ H R⟦X⟧
abbrev Loop := Points k⟦X⟧ H (Punctured R)
def toLoop : Positive k R H →* Loop k R H := extend H (inclusion k R)
def τ : Loop k R H →* Loop k R H := extend H (loopFrob k R)
def τplus : Positive k R H →* Positive k R H := extend H (discFrob k R)

theorem τ_compatible (g : Positive k R H) :
    τ k R H (toLoop k R H g) = toLoop k R H (τplus k R H g) := by
  apply WithConv.ext
  apply AlgHom.ext
  intro x
  exact frob_inclusion k R (g.ofConv x)

end
end ResearchSupport.Defs.Ramanujan.C3.Disc


namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open WithConv
variable {O A B : Type} [CommRing O] [CommRing A] [CommRing B]
  [HopfAlgebra O A] [Algebra O B]

/-- Points with values in an arbitrary algebra. Only the coordinate
algebra of the group needs a coproduct. -/
instance (priority := 80) pointGroup : Group (Points O A B) where
  inv f := toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom O A))
  inv_mul_cancel f := by
    have e := congrArg (extend A f.ofConv) (AlgHom.antipode_id_cancel (R := O) (A := A))
    rw [map_mul,map_one] at e
    exact e

end
end ResearchSupport.Defs.Ramanujan.C3.Disc


namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries WithConv
variable {k R S T : Type} [Field k] [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra k T] (f : R →ₐ[k] S) (g : S →ₐ[k] T)

def discMap : R⟦X⟧ →ₐ[k⟦X⟧] S⟦X⟧ where
  __ := PowerSeries.map f.toRingHom
  commutes' p := by
    change PowerSeries.map f.toRingHom _ = _
    rw [algebraMap_apply'']
    ext n
    rw [coeff_map,coeff_map]
    exact f.commutes _

def punctMap : Punctured R →ₐ[k⟦X⟧] Punctured S :=
  IsLocalization.Away.liftAlgHom (X : R⟦X⟧) (f := (inclusion k S).comp (discMap f))
    (by rw [AlgHom.comp_apply,show discMap f X = X from PowerSeries.map_X _]
        exact IsLocalization.Away.algebraMap_isUnit _)

theorem punct_inc (a : R⟦X⟧) :
    punctMap f (inclusion k R a) = inclusion k S (discMap f a) := by
  unfold punctMap
  rw [IsLocalization.Away.liftAlgHom_apply]
  exact IsLocalization.Away.lift_eq _ _ _

theorem punct_comp : (punctMap g).comp (punctMap f) = punctMap (g.comp f) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : R⟦X⟧))
  apply RingHom.ext
  intro a
  change punctMap g (punctMap f (inclusion k R a)) = punctMap (g.comp f) (inclusion k R a)
  rw [punct_inc,punct_inc,punct_inc]
  congr 1


variable (H : Type) [CommRing H] [HopfAlgebra k⟦X⟧ H]
def changeBase : Loop k R H →* Loop k S H := extend H (punctMap f)

theorem change_comp (x : Loop k R H) :
    changeBase g H (changeBase f H x) = changeBase (g.comp f) H x := by
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  exact DFunLike.congr_fun (punct_comp f g) (x.ofConv a)

variable [Fintype k]
theorem frob_base (x : Loop k R H) :
    changeBase (FiniteField.frobeniusAlgHom k R) H x = τ k R H x := rfl

theorem τ_natural (x : Loop k R H) :
    changeBase f H (τ k R H x) = τ k S H (changeBase f H x) := by
  rw [← frob_base,← frob_base,change_comp,change_comp]
  have h : f.comp (FiniteField.frobeniusAlgHom k R) =
      (FiniteField.frobeniusAlgHom k S).comp f := by
    apply AlgHom.ext
    intro a
    exact map_pow f a (Fintype.card k)
  rw [h]

end
end ResearchSupport.Defs.Ramanujan.C3.Disc


/-! Twisted conjugacy over a nilpotent thickening. No surjectivity of
the reduction homomorphism on group points is needed. -/
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
section
variable {G D : Type} [Group G] [Group D] (σ : G →* G) (τ : D →* D)
  (r : G →* D) (a b : G)

def step (x : G) := b⁻¹ * σ x * a

def IsQuasi (x : G) : Prop := b * x = σ x * a

theorem quasi_fixed (x : G) : IsQuasi σ a b x ↔ step σ a b x = x := by
  rw [IsQuasi,step,mul_assoc,inv_mul_eq_iff_eq_mul,eq_comm]

variable (h : ∀ x, r (σ x) = τ (r x))
include h in
theorem reduce_iterate (x : G) (n : ℕ) :
    r ((step σ a b)^[n] x) = (step τ (r a) (r b))^[n] (r x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    rw [step,map_mul,map_mul,map_inv,h,ih];rfl

theorem contract_iterate (x y : G) (n : ℕ) (e : σ^[n] x = σ^[n] y) :
    (step σ a b)^[n] x = (step σ a b)^[n] y := by
  induction n generalizing x y with
  | zero => exact e
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    apply ih
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply] at e
    have mul (k : ℕ) (u v : G) : σ^[k] (u*v) = σ^[k] u * σ^[k] v := by
      induction k with
      | zero => rfl
      | succ k hk => simp only [Function.iterate_succ_apply',hk,map_mul]
    simp only [step,mul,e]

include h in
theorem lifted_iterate (y : D) (n : ℕ) (e : ∃ x, r x = τ^[n] y) :
    ∃ x, r x = (step τ (r a) (r b))^[n] y := by
  have aux (k : ℕ) (u v : G) (z : D) :
      τ^[k] (r u * z * r v) = r (σ^[k] u) * τ^[k] z * r (σ^[k] v) := by
    induction k with
    | zero => rfl
    | succ k hk => simp only [Function.iterate_succ_apply',hk,map_mul,h]
  induction n generalizing y with
  | zero => exact e
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    obtain ⟨x,hx⟩ := e
    refine ⟨σ^[n] b⁻¹ * x * σ^[n] a,?_⟩
    rw [step,← map_inv,aux,map_mul,map_mul,hx,Function.iterate_succ_apply]

include h in
theorem quasi_unique_lift (n : ℕ) (c : ∀ x y, r x = r y → σ^[n] x = σ^[n] y)
    (l : ∀ y, ∃ x, r x = τ^[n] y) (y : D) (hy : IsQuasi τ (r a) (r b) y) :
    ∃! x : G, IsQuasi σ a b x ∧ r x = y := by
  rw [quasi_fixed] at hy
  obtain ⟨x,hx⟩ := lifted_iterate σ τ r a b h y n (l y)
  rw [Function.iterate_fixed hy] at hx
  have he : r (step σ a b x) = r x := by
    rw [step,map_mul,map_mul,map_inv,h,hx]
    exact hy
  refine ⟨(step σ a b)^[n] x,⟨?_,?_⟩,?_⟩
  · rw [quasi_fixed,← Function.iterate_succ_apply' (step σ a b) n x,Function.iterate_succ_apply]
    exact contract_iterate σ a b _ _ n (c _ _ he)
  · rw [reduce_iterate σ τ r a b h,hx,Function.iterate_fixed hy]
  · rintro z ⟨hz,hz'⟩
    rw [quasi_fixed] at hz
    exact (Function.iterate_fixed hz n).symm.trans
      (contract_iterate σ a b z x n (c _ _ (hz'.trans hx.symm)))

end
end ResearchSupport.Defs.Ramanujan.C3.Disc




namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries WithConv
variable (k R : Type) [Field k] [CommRing R] [Algebra k R]
  (H : Type) [CommRing H] [HopfAlgebra k⟦X⟧ H]

theorem punct_id : punctMap (AlgHom.id k R) = AlgHom.id k⟦X⟧ (Punctured R) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : R⟦X⟧))
  apply RingHom.ext
  intro a
  change punctMap (AlgHom.id k R) (inclusion k R a) = inclusion k R a
  rw [punct_inc]
  congr 1

theorem change_id (x : Loop k R H) : changeBase (AlgHom.id k R) H x = x := by
  unfold changeBase
  rw [punct_id]
  rfl

variable [Fintype k]
def coeffPower : ℕ → R →ₐ[k] R
  | 0 => AlgHom.id k R
  | n+1 => (FiniteField.frobeniusAlgHom k R).comp (coeffPower n)

theorem power_apply (n : ℕ) (x : R) : coeffPower k R n x = x ^ (Fintype.card k ^ n) := by
  induction n with
  | zero => simp [coeffPower]
  | succ n ih =>
    rw [coeffPower,AlgHom.comp_apply,ih,pow_succ,pow_mul]
    rfl

theorem power_base (n : ℕ) (x : Loop k R H) :
    changeBase (coeffPower k R n) H x = (τ k R H)^[n] x := by
  induction n with
  | zero => exact change_id k R H x
  | succ n ih =>
    rw [coeffPower,← change_comp,ih,frob_base,Function.iterate_succ_apply']

variable {R} (I : Ideal R) (n : ℕ) (h : I ^ (Fintype.card k ^ n) = ⊥)
def throughQuotient (h : I ^ (Fintype.card k ^ n) = ⊥) : (R ⧸ I) →ₐ[k] R :=
  Ideal.Quotient.liftₐ I (coeffPower k R n) (by
    intro x hx
    rw [power_apply]
    have hx' := Ideal.pow_mem_pow hx (Fintype.card k ^ n)
    rw [h] at hx'
    exact hx')

theorem before_reduction :
    (throughQuotient k I n h).comp (Ideal.Quotient.mkₐ k I) = coeffPower k R n := by
  apply AlgHom.ext
  intro x
  rfl

theorem after_reduction :
    (Ideal.Quotient.mkₐ k I).comp (throughQuotient k I n h) = coeffPower k (R ⧸ I) n := by
  apply AlgHom.ext
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective k I x
  change Ideal.Quotient.mkₐ k I (coeffPower k R n y) = _
  rw [power_apply,power_apply,map_pow]

include h in
theorem loop_rigidity (a b : Loop k R H) (y : Loop k (R ⧸ I) H)
    (hy : IsQuasi (τ k (R ⧸ I) H) (changeBase (Ideal.Quotient.mkₐ k I) H a)
      (changeBase (Ideal.Quotient.mkₐ k I) H b) y) :
    ∃! x : Loop k R H, IsQuasi (τ k R H) a b x ∧ changeBase (Ideal.Quotient.mkₐ k I) H x = y := by
  apply quasi_unique_lift _ _ _ a b (τ_natural (Ideal.Quotient.mkₐ k I) H) n _ _ y hy
  · intro x z hx
    have e := congrArg (changeBase (throughQuotient k I n h) H) hx
    rw [change_comp,change_comp,before_reduction,power_base,power_base] at e
    exact e
  · intro u
    refine ⟨changeBase (throughQuotient k I n h) H u,?_⟩
    rw [change_comp,after_reduction,power_base]

end
end ResearchSupport.Defs.Ramanujan.C3.Disc


namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries WithConv
variable {R S : Type} [CommRing R] [CommRing S]

theorem invert_leg (f : R⟦X⟧ →+* S) (ζ : R) (h : IsNilpotent ζ) :
    IsUnit (f (X - C ζ)) ↔ IsUnit (f X) := by
  have hn := (h.map (C : R →+* R⟦X⟧)).map f
  rw [map_sub]
  constructor
  · intro hu
    simpa using hn.isUnit_add_left_of_commute hu (Commute.all _ _)
  · intro hu
    rw [sub_eq_add_neg]
    exact hn.neg.isUnit_add_left_of_commute hu (Commute.all _ _)

theorem punctured_injective :
    Function.Injective (algebraMap R⟦X⟧ (Punctured R)) := by
  apply (IsLocalization.injective_iff_isRegular (Submonoid.powers (X : R⟦X⟧))).mpr
  rintro ⟨x,n,rfl⟩
  change IsRegular ((X : R⟦X⟧)^n)
  exact ⟨X_pow_mul_injective,fun a b e => X_pow_mul_injective (by simpa only [mul_comm] using e)⟩

theorem positive_injective (k R H : Type) [Field k] [CommRing R] [Algebra k R]
    [CommRing H] [HopfAlgebra k⟦X⟧ H] : Function.Injective (toLoop k R H) := by
  intro u v he
  apply WithConv.ext
  apply AlgHom.ext
  intro a
  exact punctured_injective (congrArg (fun x : Loop k R H => x.ofConv a) he)

end
end ResearchSupport.Defs.Ramanujan.C3.Disc


namespace ResearchSupport.Defs.Ramanujan.C3.Disc
variable {G D : Type} [Group G] [Group D] {n : ℕ}

def travel (a : Fin n → G) : Fin (n+1) → G :=
  Fin.induction 1 (fun i v => a i * v)

@[simp] theorem travel_zero (a : Fin n → G) : travel a 0 = 1 := rfl
@[simp] theorem travel_succ (a : Fin n → G) (i : Fin n) :
    travel a i.succ = a i * travel a i.castSucc := by simp [travel]

theorem travel_map (r : G →* D) (a : Fin n → G) (i : Fin (n+1)) :
    travel (r ∘ a) i = r (travel a i) := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => simp only [travel_succ,map_mul,Function.comp_apply,ih]

def CommutesAlong (a b : Fin n → G) (x : Fin (n+1) → G) : Prop :=
  ∀ i, b i * x i.castSucc = x i.succ * a i

def IsChainQuasi (σ : G →* G) (a b : Fin n → G) (x : Fin (n+1) → G) : Prop :=
  CommutesAlong a b x ∧ x (Fin.last n) = σ (x 0)

def propagate (a b : Fin n → G) (g : G) (i : Fin (n+1)) :=
  travel b i * g * (travel a i)⁻¹

@[simp] theorem propagate_zero (a b : Fin n → G) (g : G) :
    propagate a b g 0 = g := by simp [propagate]

theorem propagate_commutes (a b : Fin n → G) (g : G) :
    CommutesAlong a b (propagate a b g) := by
  intro i
  simp only [propagate,travel_succ,mul_inv_rev]
  group

theorem chain_formula {a b : Fin n → G} {x : Fin (n+1) → G}
    (h : CommutesAlong a b x) : x = propagate a b (x 0) := by
  funext i
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    apply mul_right_cancel (b := a i)
    rw [← h,ih,propagate_commutes]

theorem chain_total (σ : G →* G) (a b : Fin n → G) (x : Fin (n+1) → G) :
    IsChainQuasi σ a b x ↔ CommutesAlong a b x ∧
      IsQuasi σ (travel a (Fin.last n)) (travel b (Fin.last n)) (x 0) := by
  apply and_congr_right
  intro h
  have he := congrFun (chain_formula h) (Fin.last n)
  rw [he,propagate,mul_inv_eq_iff_eq_mul,IsQuasi]

end ResearchSupport.Defs.Ramanujan.C3.Disc




/-! Rigidity for trivialized local shtuka chains over nilpotent legs. -/
namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable (k : Type) [Field k] [Fintype k] {R : Type} [CommRing R] [Algebra k R]
  (H : Type) [CommRing H] [HopfAlgebra k⟦X⟧ H] (I : Ideal R)
  {d : ℕ}

theorem chain_rigidity (n : ℕ) (h : I ^ (Fintype.card k ^ n) = ⊥)
    (a b : Fin d → Loop k R H)
    (y : Fin (d+1) → Loop k (R ⧸ I) H)
    (hy : IsChainQuasi (τ k (R ⧸ I) H)
      (changeBase (Ideal.Quotient.mkₐ k I) H ∘ a)
      (changeBase (Ideal.Quotient.mkₐ k I) H ∘ b) y) :
    ∃! x, IsChainQuasi (τ k R H) a b x ∧ changeBase (Ideal.Quotient.mkₐ k I) H ∘ x = y := by
  let r := changeBase (Ideal.Quotient.mkₐ k I) H
  rw [chain_total,travel_map,travel_map] at hy
  obtain ⟨g,⟨hg,hr⟩,hu⟩ := loop_rigidity k H I n h _ _ _ hy.2
  refine ⟨propagate a b g,⟨?_,?_⟩,?_⟩
  · rw [chain_total,propagate_zero]
    exact ⟨propagate_commutes _ _ _,hg⟩
  · funext i
    change r (propagate a b g i) = y i
    rw [congrFun (chain_formula hy.1) i]
    unfold propagate
    rw [travel_map,travel_map,map_mul,map_mul,map_inv]
    rw [show r g = y 0 from hr]
  · rintro x ⟨hx,hxy⟩
    rw [chain_total] at hx
    have e := hu (x 0) ⟨hx.2,congrFun hxy 0⟩
    rw [chain_formula hx.1,e]

theorem nilpotent_chain_rigidity (h : IsNilpotent I)
    (a b : Fin d → Loop k R H)
    (y : Fin (d+1) → Loop k (R ⧸ I) H)
    (hy : IsChainQuasi (τ k (R ⧸ I) H)
      (changeBase (Ideal.Quotient.mkₐ k I) H ∘ a)
      (changeBase (Ideal.Quotient.mkₐ k I) H ∘ b) y) :
    ∃! x, IsChainQuasi (τ k R H) a b x ∧ changeBase (Ideal.Quotient.mkₐ k I) H ∘ x = y := by
  obtain ⟨m,hm⟩ := h
  have hq : 1 < Fintype.card k := Fintype.one_lt_card
  have he : m ≤ Fintype.card k ^ m := (Nat.lt_pow_self hq).le
  apply chain_rigidity k H I m _ a b y hy
  exact pow_eq_zero_of_le he hm

end
end ResearchSupport.Defs.Ramanujan.C3.Disc


namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {G : Type} [Group G] {σ : G →* G} {d : ℕ}

structure FramedChain (σ : G →* G) (d : ℕ) where
  arrow : Fin d → G
  frame : Fin (d+1) → G
  quasi : IsChainQuasi σ arrow (fun _ => 1) frame

namespace FramedChain
variable (A B : FramedChain σ d)
theorem recover (i : Fin d) :
    A.arrow i = (A.frame i.succ)⁻¹ * A.frame i.castSucc := by
  rw [eq_inv_mul_iff_mul_eq]
  simpa using (A.quasi.1 i).symm

def fromFrame (x : Fin (d+1) → G) (hx : x (Fin.last d) = σ (x 0)) : FramedChain σ d where
  arrow i := (x i.succ)⁻¹ * x i.castSucc
  frame := x
  quasi := ⟨fun i => by simp,hx⟩

theorem frame_ext (h : A.frame = B.frame) : A = B := by
  have he : A.arrow = B.arrow := by
    funext i
    rw [A.recover,B.recover,h]
  cases A
  cases B
  congr

def Gauge (K : Subgroup G) : Prop :=
  ∃ u : Fin (d+1) → K, IsChainQuasi σ A.arrow B.arrow (fun i => (u i).val) ∧
    ∀ i, B.frame i * (u i).val = A.frame i

def lattice (K : Subgroup G) (i : Fin (d+1)) : G ⧸ K :=
  QuotientGroup.mk (A.frame i)

theorem gauge_iff (K : Subgroup G) :
    Gauge A B K ↔ lattice A K = lattice B K := by
  constructor
  · rintro ⟨u,_,hu⟩
    funext i
    symm
    apply QuotientGroup.eq.mpr
    rw [← hu i,inv_mul_cancel_left]
    exact (u i).property
  · intro h
    let u : Fin (d+1) → K := fun i =>
      ⟨(B.frame i)⁻¹ * A.frame i,QuotientGroup.eq.mp (congrFun h.symm i)⟩
    refine ⟨u,⟨?_,?_⟩,?_⟩
    · intro i
      rw [A.recover,B.recover]
      dsimp only [u]
      group
    · dsimp only [u]
      rw [B.quasi.2,A.quasi.2,map_mul,map_inv]
    · intro i
      exact mul_inv_cancel_left _ _

end FramedChain
end
end ResearchSupport.Defs.Ramanujan.C3.Disc


namespace ResearchSupport.Defs.Ramanujan.C3.Disc
noncomputable section
open PowerSeries
variable {G : Type} [Group G] {σ : G →* G} {d : ℕ}

namespace FramedChain
variable (K : Subgroup G) (A B : FramedChain σ (d+1))
def layers (i : Fin (d+1)) : G ⧸ K := lattice A K i.castSucc

theorem layers_gauge (hk : ∀ g ∈ K, σ g ∈ K) :
    Gauge A B K ↔ layers K A = layers K B := by
  rw [gauge_iff]
  constructor
  · intro e
    exact funext fun i => congrFun e i.castSucc
  · intro e
    funext i
    refine Fin.lastCases ?_ (fun j => congrFun e j) i
    have hz : (A.frame 0)⁻¹ * B.frame 0 ∈ K := QuotientGroup.eq.mp (congrFun e 0)
    apply QuotientGroup.eq.mpr
    rw [A.quasi.2,B.quasi.2,← map_inv,← map_mul]
    exact hk _ hz

def representatives (σ : G →* G) (x : Fin (d+1) → G ⧸ K) :
    FramedChain σ (d+1) :=
  let u := fun i => (x i).out
  fromFrame (Fin.lastCases (motive := fun _ => G) (σ (u 0)) u)
    (by rw [Fin.lastCases_last]; change σ (u 0) = σ (Fin.lastCases _ u (Fin.castSucc 0))
        rw [Fin.lastCases_castSucc])

theorem layers_surjective (σ : G →* G) :
    Function.Surjective (layers (σ := σ) (d := d) K) := by
  intro x
  refine ⟨representatives K σ x,?_⟩
  funext i
  simp only [layers,lattice,representatives,fromFrame,Fin.lastCases_castSucc]
  exact Quotient.out_eq _

def gaugeSetoid (σ : G →* G) (d : ℕ) : Setoid (FramedChain σ (d+1)) :=
  Setoid.ker (layers K)

def classify (σ : G →* G) (d : ℕ) :
    Quotient (gaugeSetoid K σ d) ≃ (Fin (d+1) → G ⧸ K) where
  toFun := Quotient.lift (layers K) (fun _ _ h => h)
  invFun x := Quotient.mk _ ((layers_surjective K σ x).choose)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ a => exact Quotient.sound ((layers_surjective K σ (layers K a)).choose_spec)
  right_inv x := (layers_surjective K σ x).choose_spec

end FramedChain

variable (k R H : Type) [Field k] [Fintype k] [CommRing R] [Algebra k R]
  [CommRing H] [HopfAlgebra k⟦X⟧ H]
def integralLoops : Subgroup (Loop k R H) := (toLoop k R H).range

theorem integral_frob (g : Loop k R H) (h : g ∈ integralLoops k R H) :
    τ k R H g ∈ integralLoops k R H := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨τplus k R H x,(τ_compatible k R H x).symm⟩

end
end ResearchSupport.Defs.Ramanujan.C3.Disc
