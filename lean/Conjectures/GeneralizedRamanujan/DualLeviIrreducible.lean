import Mathlib
import Conjectures.GeneralizedRamanujan.LeviParameterTransport.LocalInductionSteps
section SourceWeightSpan
namespace ResearchSupport.Defs.Ramanujan.C3.LeviConnected
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

def weightCharacter (K : Type) [Field K] (a : Weight r) : SplitPoints r K →* K where
  toFun t := (wtEval a t : K)
  map_one' := by simp [wtEval]
  map_mul' := by intro x y; simp [wtEval,mul_zpow,Finset.prod_mul_distrib]

def weightSpan (K : Type) [Field K] (r : ℕ) : Submodule K (SplitPoints r K → K) :=
  span K (Set.range (fun a : Weight r => ⇑(weightCharacter K a)))

theorem weightSpan.one : (1 : SplitPoints r K → K) ∈ weightSpan K r := by
  apply subset_span
  refine ⟨0,?_⟩
  funext t
  simp [weightCharacter,wtEval]

theorem weightSpan.mul {f g : SplitPoints r K → K}
    (hf : f ∈ weightSpan K r) (hg : g ∈ weightSpan K r) : f * g ∈ weightSpan K r := by
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    refine subset_span ⟨a+b,?_⟩
    funext t
    simp [weightCharacter,wtEval,zpow_add,Finset.prod_mul_distrib]
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | add_right _ _ _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul_left a _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h
  | smul_right a _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

end
end ResearchSupport.Defs.Ramanujan.C3.LeviConnected
end SourceWeightSpan


section SourceWeightCharacter
namespace ResearchSupport.Defs.Ramanujan.C3.LeviConnected
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

theorem weightSpan.character (χ : SplitPoints r K →* K)
    (h : ⇑χ ∈ weightSpan K r) : ∃ a : Weight r, weightCharacter K a = χ := by
  let f : (SplitPoints r K →* K) → (SplitPoints r K → K) := fun u => ⇑u
  let S := Set.range (weightCharacter (r := r) K)
  have hi : LinearIndependent K f := linearIndependent_monoidHom _ _
  have hm : f χ ∈ span K (f '' S) := by
    unfold S
    rw [← Set.range_comp]
    exact h
  exact ((hi.linearIndepOn S).mem_span_iff.mp hm) (hi.linearIndepOn _)

theorem LaurentCoord.span_mem {f : SplitPoints r K → K} (h : LaurentCoord f) :
    f ∈ weightSpan K r := by
  obtain ⟨s,c,hc⟩ := h
  have he : f = ∑ a ∈ s, c a • ⇑(weightCharacter K a) := by
    funext t
    rw [hc,Finset.sum_apply]
    rfl
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (subset_span ⟨a,rfl⟩)

theorem LaurentCoord.inv_mem {f : SplitPoints r K → K} (h : LaurentCoord f) :
    (fun t => f t⁻¹) ∈ weightSpan K r := by
  obtain ⟨s,c,hc⟩ := h
  have he : (fun t => f t⁻¹) = ∑ a ∈ s, c a • ⇑(weightCharacter K (-a)) := by
    funext t
    rw [Finset.sum_apply,hc]
    simp [weightCharacter,wtEval]
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (subset_span ⟨-a,rfl⟩)

end
end ResearchSupport.Defs.Ramanujan.C3.LeviConnected
end SourceWeightCharacter


section SourceTorusRegularSpan
namespace ResearchSupport.Defs.Ramanujan.C3.LeviConnected
noncomputable section
open Submodule
variable {K : Type} [Field K] {r : ℕ}

open MvPolynomial
variable {n : ℕ} {H : Subgroup (GLPoints n K)} (T : TorusChart r H)

theorem TorusChart.entries_span (i : MatrixSlot n) :
    (fun t => entriesInv (T.t t) i) ∈ weightSpan K r := by
  rcases i with ⟨b,j,l⟩
  cases b
  · simpa only [entriesInv,Bool.false_eq_true,ite_false,map_inv] using LaurentCoord.inv_mem (T.regular j l)
  · exact LaurentCoord.span_mem (T.regular j l)

theorem TorusChart.regular_span {F : Type} [Field F] (φ : F →+* K) (p : Reg n F) :
    (fun t => eval₂ φ (entriesInv (T.t t)) p) ∈ weightSpan K r := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval₂_C]
    have he : (fun _ : SplitPoints r K => φ a) = φ a • (1 : SplitPoints r K → K) := by
      ext; simp
    rw [he]
    exact Submodule.smul_mem _ _ weightSpan.one
  | add p q hp hq =>
    simp only [eval₂_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    simp only [eval₂_mul,eval₂_X]
    exact weightSpan.mul hp (TorusChart.entries_span T i)

end
end ResearchSupport.Defs.Ramanujan.C3.LeviConnected
end SourceTorusRegularSpan
namespace ResearchSupport.Defs.Ramanujan.C3.LeviConnected
noncomputable section
open MvPolynomial
variable {m : ℕ} {K : Type} [Field K]
def leftSlots (a : MatGroup m K) (i : MatrixSlot m) : Reg m K :=
  if i.1 then ∑ j, C (a.val i.2.1 j) * X (true,j,i.2.2)
  else ∑ j, X (false,i.2.1,j) * C ((a⁻¹).val j i.2.2)

theorem eval_leftSlots (a x : MatGroup m K) (i : MatrixSlot m) :
    eval (entriesInv x) (leftSlots a i) = entriesInv (a*x) i := by
  rcases i with ⟨b,i,j⟩
  cases b <;> simp [entriesInv,leftSlots,Matrix.mul_apply]

theorem eval_leftShift (a x : MatGroup m K) (p : Reg m K) :
    eval (entriesInv x) (bind₁ (leftSlots a) p) = eval (entriesInv (a*x)) p := by
  have h := aeval_bind₁ (entriesInv x) (leftSlots a) p
  simpa only [aeval_eq_eval,eval_leftSlots] using h
def reverseSlots (i : MatrixSlot m) : Reg m ℂ := X (!i.1,i.2)

theorem reverse_eval (p : Reg m ℂ) (x : GLPoints m ℂ) :
    eval (entriesInv x) (bind₁ reverseSlots p) = eval (entriesInv x⁻¹) p := by
  have e (i : MatrixSlot m) : eval (entriesInv x) (reverseSlots i) = entriesInv x⁻¹ i := by
    rcases i with ⟨b,j,k⟩
    cases b <;> simp [reverseSlots,entriesInv]
  simpa only [aeval_eq_eval,e] using aeval_bind₁ (entriesInv x) reverseSlots p

def rightShift (p : Reg m ℂ) (y : GLPoints m ℂ) :=
  bind₁ reverseSlots (bind₁ (leftSlots y⁻¹) (bind₁ reverseSlots p))

theorem eval_rightShift (p : Reg m ℂ) (x y : GLPoints m ℂ) :
    eval (entriesInv x) (rightShift p y) = eval (entriesInv (x*y)) p := by
  rw [rightShift,reverse_eval,eval_leftShift,reverse_eval,mul_inv_rev,inv_inv,inv_inv]
end
end ResearchSupport.Defs.Ramanujan.C3.LeviConnected
section SourceGeneratedIrreducible
namespace ResearchSupport.Defs.Ramanujan.C3.LeviConnected.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open MvPolynomial
variable {L K : Subgroup (GLPoints m ℂ)}

def openShift (L : Subgroup (GLPoints m ℂ)) (a : GLPoints m ℂ) :=
  ∀ p q : Reg m ℂ, eval (entriesInv a) p ≠ 0 → eval (entriesInv (1 : GLPoints m ℂ)) q ≠ 0 →
    ∃ g ∈ L, eval (entriesInv g) p ≠ 0 ∧ eval (entriesInv g) q ≠ 0

theorem openShift.mul {a b : GLPoints m ℂ} (ha : openShift L a) (hb : openShift L b) :
    openShift L (a*b) := by
  intro p q hp hq
  obtain ⟨y,hy,he,hf⟩ := hb (bind₁ (leftSlots a) p) q (by rwa [eval_leftShift]) hq
  rw [eval_leftShift] at he
  obtain ⟨x,hx,hu,hv⟩ := ha (rightShift p y) (rightShift q y)
    (by rwa [eval_rightShift]) (by rwa [eval_rightShift,one_mul])
  rw [eval_rightShift] at hu hv
  exact ⟨x*y,L.mul_mem hx hy,hu,hv⟩

theorem openShift.inv {a : GLPoints m ℂ} (ha : openShift L a) : openShift L a⁻¹ := by
  intro p q hp hq
  obtain ⟨x,hx,he,hf⟩ := ha (bind₁ reverseSlots p) (bind₁ reverseSlots q)
    (by rwa [reverse_eval]) (by rwa [reverse_eval,inv_one])
  rw [reverse_eval] at he hf
  exact ⟨x⁻¹,L.inv_mem hx,he,hf⟩

theorem generated_irreducible {s : Set (GLPoints m ℂ)}
    (h : ∀ a ∈ s, openShift (Subgroup.closure s) a) :
    ZIrreducible (Subgroup.closure s) := by
  let L := Subgroup.closure s
  have hs (x) (hx : x ∈ L) : openShift L x := by
    induction hx using Subgroup.closure_induction with
    | mem a ha => exact h a ha
    | one => exact fun _ _ p q => ⟨1,L.one_mem,p,q⟩
    | mul _ _ _ _ a b => exact a.mul b
    | inv _ _ a => exact a.inv
  rintro p q ⟨x,hx,hp⟩ ⟨y,hy,hq⟩
  obtain ⟨z,hz,he,hf⟩ := hs (x*y⁻¹) (L.mul_mem hx (L.inv_mem hy)) (rightShift p y)
    (rightShift q y) (by rwa [eval_rightShift,inv_mul_cancel_right]) (by rwa [eval_rightShift,one_mul])
  rw [eval_rightShift] at he hf
  exact ⟨z*y,L.mul_mem hz hy,he,hf⟩

end
end ResearchSupport.Defs.Ramanujan.C3.LeviConnected.Reynolds
end SourceGeneratedIrreducible


section SourceRootOpenShift
namespace ResearchSupport.Defs.Ramanujan.C3.LeviConnected.Reynolds
noncomputable section
open Matrix
open scoped ComplexOrder
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}

variable {S : Type} [CommRing S] [Algebra ℂ S]

open MvPolynomial
variable {L K : Subgroup (GLPoints m ℂ)}

variable {T : TorusChart r K} {b : Weight r} {u : ℂ → GLPoints m ℂ}

theorem root_reg_poly (hu : RootMap T K b u) (p : Reg m ℂ) :
    ∃ P : Polynomial ℂ, ∀ z, eval (entriesInv (u z)) p = P.eval z := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a,by simp⟩
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q,by simp [hP,hQ]⟩
  | mul_X p i hp =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hu.2.2.2.2.1 i.2.1 i.2.2
    have einv (z) : (u z)⁻¹ = u (-z) := inv_eq_of_mul_eq_one_right
      (by rw [← hu.2.2.1,add_neg_cancel,hu.2.1])
    cases h : i.1
    · exact ⟨P * Q.comp (-Polynomial.X),by simp [hP,entriesInv,h,einv,hQ,Polynomial.eval_comp]⟩
    exact ⟨P * Q,by simp [hP,entriesInv,h,hQ]⟩

theorem root_openShift (hu : RootMap T K b u) (h : ∀ z, u z ∈ L) (z : ℂ) :
    openShift L (u z) := by
  intro p q hp hq
  obtain ⟨P,hP⟩ := root_reg_poly hu p
  obtain ⟨Q,hQ⟩ := root_reg_poly hu q
  rw [hP] at hp
  rw [← hu.2.1,hQ] at hq
  have hn : P*Q ≠ 0 := mul_ne_zero (by rintro rfl; simp at hp) (by rintro rfl; simp at hq)
  by_contra! he
  apply hn
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_zero,Polynomial.eval_mul,← hP,← hQ]
  by_cases ha : eval (entriesInv (u t)) p = 0
  · rw [ha,zero_mul]
  rw [he _ (h t) ha,mul_zero]

end
end ResearchSupport.Defs.Ramanujan.C3.LeviConnected.Reynolds
end SourceRootOpenShift
namespace ResearchSupport.Defs.Ramanujan.C3.LeviConnected
open GroupModel Field Module MvPolynomial
noncomputable section
variable {m r : ℕ}

def joinTorus (x : SplitPoints r ℂ) (z : ℂ) : SplitPoints r ℂ :=
  fun i => Units.mk0 (Complex.exp (z * Complex.log (x i))) (Complex.exp_ne_zero _)

theorem joinTorus_zero (x : SplitPoints r ℂ) : joinTorus x 0 = 1 := by
  funext i
  apply Units.ext
  simp [joinTorus]

theorem joinTorus_one (x : SplitPoints r ℂ) : joinTorus x 1 = x := by
  funext i
  apply Units.ext
  simp [joinTorus,Complex.exp_log]

theorem joinTorus_diff (x : SplitPoints r ℂ) {f : SplitPoints r ℂ → ℂ}
    (h : f ∈ weightSpan ℂ r) : Differentiable ℂ (fun z => f (joinTorus x z)) := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    change Differentiable ℂ (fun z => ((∏ i, joinTorus x z i ^ a i : ℂˣ) : ℂ))
    simp only [Units.coe_prod,Units.val_zpow_eq_zpow_val]
    apply Differentiable.fun_finsetProd
    intro i _
    exact (differentiable_id.mul_const (Complex.log (x i))).cexp.zpow
      (Or.inl fun _ => Complex.exp_ne_zero _)
  | zero => exact differentiable_const _
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul a _ _ ha => exact ha.const_smul a

end
end ResearchSupport.Defs.Ramanujan.C3.LeviConnected
namespace ResearchSupport.Defs.Ramanujan.C3.LeviConnected
open GroupModel Field Module MvPolynomial
noncomputable section
variable {m r : ℕ}

theorem curve_intersect (f g : ℂ → ℂ) (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (hf : f 1 ≠ 0) (hg : g 0 ≠ 0) : ∃ z, f z ≠ 0 ∧ g z ≠ 0 := by
  by_contra! he
  have hz : ∀ᶠ z in nhds (0 : ℂ), g z ≠ 0 :=
    dg.continuous.continuousAt.eventually_ne hg
  have h : Filter.EventuallyEq (nhds (0 : ℂ)) f (fun _ => 0) :=
    hz.mono fun z h => by_contra fun hn => h (he z hn)
  have a : AnalyticOnNhd ℂ f Set.univ := fun z _ => df.analyticAt z
  exact hf (congrFun (a.eq_of_eventuallyEq (fun _ _ => analyticAt_const) h) 1)

open Reynolds
theorem torus_shift {H L : Subgroup (GLPoints m ℂ)} (T : TorusChart r H)
    (h : T.t.range ≤ L) (x : SplitPoints r ℂ) : openShift L (T.t x) := by
  intro p q hp hq
  let e := fun (f : Reg m ℂ) (z : ℂ) => eval (entriesInv (T.t (joinTorus x z))) f
  have hd (f : Reg m ℂ) : Differentiable ℂ (e f) := by
    exact joinTorus_diff x (TorusChart.regular_span T (RingHom.id ℂ) f)
  obtain ⟨z,a,b⟩ := curve_intersect (e p) (e q) (hd p) (hd q)
    (by simpa only [e,joinTorus_one] using hp)
    (by simpa only [e,joinTorus_zero,map_one] using hq)
  exact ⟨_,h ⟨joinTorus x z,rfl⟩,a,b⟩

end
end ResearchSupport.Defs.Ramanujan.C3.LeviConnected
namespace ResearchSupport.Defs.Ramanujan.C3.LeviConnected
open GroupModel Field Module
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

open Reynolds
variable {C p} {S : StandardLevi (G.group.localPoints v) r}
    (K : DualLeviAt C p S)

theorem levi_generators_irreducible (D : BasedDual G B r)
    (S : StandardLevi (G.group.localPoints v) r) :
    ZIrreducible (Subgroup.closure (DualLeviGenerators S D)) := by
  let L := Subgroup.closure (DualLeviGenerators S D)
  apply generated_irreducible
  rintro g (⟨x,rfl⟩|⟨a,b,u,z,h₁,h₂,h₃,hu,rfl⟩)
  · have h : D.target.t.range ≤ L := fun _ h => Subgroup.subset_closure (Or.inl h)
    exact torus_shift D.target h x
  have h (t : ℂ) : u t ∈ L :=
    Subgroup.subset_closure (Or.inr ⟨a,b,u,t,h₁,h₂,h₃,hu,rfl⟩)
  rcases hu with ha|ha <;> exact root_openShift ha h z

theorem levi_irreducible :
    ZIrreducible (K.frame.J.comap (asGL m).toMonoidHom) := by
  have e : K.frame.J.comap (asGL m).toMonoidHom =
      Subgroup.closure (DualLeviGenerators S D) := by
    rw [K.generated]
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact (show y = x from (asGL m).injective he) ▸ hy
    exact fun hx => ⟨x,hx,rfl⟩
  rw [e]
  exact levi_generators_irreducible D S

end
end ResearchSupport.Defs.Ramanujan.C3.LeviConnected
theorem Conjectures.GeneralizedRamanujan.DualLeviIrreducible : (by
  classical
  exact ∀ (F : Type) [Field F] (n m r : ℕ) (v : ResearchSupport.Defs.Ramanujan.Place F)
 (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (B : ResearchSupport.Defs.Ramanujan.C3.MatrixFrame F m) (D : ResearchSupport.Defs.Ramanujan.C3.BasedDual G B r)
 (C : ResearchSupport.Defs.Ramanujan.C3.PinnedAction D) (p : ResearchSupport.Defs.Ramanujan.C3.PlaceLift v)
 (S : ResearchSupport.Defs.Ramanujan.C3.StandardLevi (G.group.localPoints v) r) (K : ResearchSupport.Defs.Ramanujan.C3.DualLeviAt C p S),
 ResearchSupport.Defs.Ramanujan.C3.ZIrreducible (K.frame.J.comap (ResearchSupport.Defs.Ramanujan.C3.asGL m).toMonoidHom)) := by
  intro F _ n m r v G B D C p S K
  exact ResearchSupport.Defs.Ramanujan.C3.LeviConnected.levi_irreducible K
