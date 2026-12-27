import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup108BdMild
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup106LdNarrow

section zEpValues

/-! Specializing a base polynomial at either end of a path. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
open MvPolynomial
variable {R S₀ : Type} [CommRing R] [CommRing S₀]
variable {T : Type} [Fintype T]
variable {i₀ : G} {p p' : SubPol G}
variable {V : A → Index (Var G)}
open DSWBlock.Phase.Dense
variable {s t : Radii Unit I} {B : ℝ} {D : ℤ}
variable {e : Order (Var G)} {r₀ : Radii Unit (Var G)}
variable {z : Bool → BasePol} {g : G → BasePol}
variable {Z : ℝ} {a₀ a₁ : FQ d} {g₀ g₁ : G → FQ d}

def atB (t : R) : MvPolynomial Bool R →+* R := MvPolynomial.eval (fun _ => t)

lemma atB_C (t a : R) : atB t (C a)=a := by simp [atB]
lemma atB_X (t : R) (b : Bool) : atB t (X b)=t := by simp [atB]
lemma atB_map (π : R →+* S₀) (t : R) (p : MvPolynomial Bool R) :
    atB (π t) (MvPolynomial.map π p)=π (atB t p) := by
  have he : (atB (π t)).comp (MvPolynomial.map π)=π.comp (atB t) := by
    ext b <;>simp [atB]
  exact DFunLike.congr_fun he p

def endow (x y : R) : MvPolynomial Bool R := C x + X false * C (y-x)
lemma start_endow (x y : R) : atB 0 (endow x y)=x := by simp [endow,atB_C,atB_X]
lemma stop_endow (x y : R) : atB 1 (endow x y)=y := by simp [endow,atB_C,atB_X]
lemma map_endow (π : R →+* S₀) (x y : R) :
    MvPolynomial.map π (endow x y)=endow (π x) (π y) := by simp [endow]

def finiteLift (p : MvPolynomial Bool (FQ d)) : BasePol :=
  ∑ m ∈ p.support, monomial m (ott (p.coeff m))

lemma finiteLift_red (p : MvPolynomial Bool (FQ d)) :
    reducePol Bool (finiteLift p)=MvPolynomial.map (incl d) p := by
  conv_rhs => rw [p.as_sum]
  simp only [finiteLift,reducePol,map_sum,map_monomial,red_ott]

end DSWBlock.Phase.Design

end

end zEpValues

section zEpAdjust

/-! Interpolating two prescribed Teichmüller values without changing the reduction. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
open MvPolynomial
variable {R S₀ : Type} [CommRing R] [CommRing S₀]
variable {T : Type} [Fintype T]
variable {i₀ : G} {p p' : SubPol G}
variable {V : A → Index (Var G)}
open DSWBlock.Phase.Dense
variable {s t : Radii Unit I} {B : ℝ} {D : ℤ}
variable {e : Order (Var G)} {r₀ : Radii Unit (Var G)}
variable {z : Bool → BasePol} {g : G → BasePol}
variable {Z : ℝ} {a₀ a₁ : FQ d} {g₀ g₁ : G → FQ d}

abbrev FP (d : ℕ) := MvPolynomial Bool (FQ d)

def adjust (p : FP d) : BasePol :=
  finiteLift p + endow (ott (atB 0 p) - atB 0 (finiteLift p)) (ott (atB 1 p) - atB 1 (finiteLift p))

lemma adjust_zero (p : FP d) : atB 0 (adjust p)=ott (atB 0 p) := by
  rw [adjust,map_add,start_endow];ring

lemma adjust_one (p : FP d) : atB 1 (adjust p)=ott (atB 1 p) := by
  rw [adjust,map_add,stop_endow];ring

lemma adjust_red (p : FP d) :
    reducePol Bool (adjust p)=MvPolynomial.map (incl d) p := by
  have he := finiteLift_red p
  unfold reducePol at he
  have h₀ := atB_map (padicRed pz) (0:O) (finiteLift p)
  have h₁ := atB_map (padicRed pz) (1:O) (finiteLift p)
  rw [he,map_zero] at h₀
  rw [he,map_one] at h₁
  have e₀ := atB_map (incl d) (0:FQ d) p
  have e₁ := atB_map (incl d) (1:FQ d) p
  rw [map_zero] at e₀
  rw [map_one] at e₁
  rw [adjust,reducePol,map_add,he,map_endow,map_sub,map_sub,red_ott,red_ott,←h₀,←h₁,e₀,e₁]
  simp [endow]

def castF (L₀ : Coeff G (FQ d)) : Coeff G (FP d) := change C L₀

def Solution (L₀ : Coeff G (FQ d)) (z : Bool → FP d) (g : G → FP d) :=
  equation (castF L₀) (pz^d) z g=0

lemma Solution.center {z : Bool → FP d} {g : G → FP d} (h : Solution L₀ z g) :
    Center L₀ (adjust ∘ z) (adjust ∘ g) := by
  have hM : change (MvPolynomial.map (incl d)) (castF L₀)=baseM L₀ := by
    funext p i j;simp [castF,change,baseM]
  have he := equation_map (castF L₀) (MvPolynomial.map (incl d)) (pz^d) z g
  rw [hM,show equation _ _ _ _=0 from h] at he
  unfold Center
  funext i
  simpa only [Function.comp_def,adjust_red,Pi.zero_apply,map_zero] using congrFun he.symm i

end DSWBlock.Phase.Design

end

end zEpAdjust

section zEpRational

/-! The fiber over t equal to zero has the full finite grid. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
open MvPolynomial
variable {R S₀ : Type} [CommRing R] [CommRing S₀]
variable {T : Type} [Fintype T]
variable {i₀ : G} {p p' : SubPol G}
variable {V : A → Index (Var G)}
open DSWBlock.Phase.Dense
variable {s t : Radii Unit I} {B : ℝ} {D : ℤ}
variable {e : Order (Var G)} {r₀ : Radii Unit (Var G)}
variable {z : Bool → BasePol} {g : G → BasePol}
variable {Z : ℝ} {a₀ a₁ : FQ d} {g₀ g₁ : G → FQ d}

def foot (a : FQ d) (b : Bool) : FQ d := if b then 0 else a

lemma base_fixed (hd : 0<d) (x : FQ d) : x^(pz^d)=x := by
  have he : Fintype.card (FQ d)=pz^d := by rw [field_count hd one_pos,pow_one]
  rw [←he,FiniteField.pow_card]

lemma const_fixed (hd : 0<d) (x : FQ d) :
    (C x : FP d)^(pz^d)=C x := by rw [←map_pow,base_fixed hd]

lemma rational_center (L₀ : Coeff G (FQ d)) (hd : 0<d) (a : FQ d) (y : G → FQ d) :
    Center L₀ (fun b => C (ott (foot a b))) (fun i => C (ott (y i))) := by
  have he (x : FQ d) : (C (incl d x) : MvPolynomial Bool residue)^(pz^d) = C (incl d x) := by
    rw [←map_pow,←map_pow,base_fixed hd]
  simp only [Center,equation,Function.comp_apply,reducePol,map_C,red_ott,he,sub_self,action_zero]
  simp [foot,action_zero,Function.comp_def,red_ott]

end DSWBlock.Phase.Design

end

end zEpRational

section zEpShear

/-! Frobenius and endpoint evaluation commute with the two actions. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
open MvPolynomial
variable {R S₀ : Type} [CommRing R] [CommRing S₀]
variable {T : Type} [Fintype T]
variable {i₀ : G} {p p' : SubPol G}
variable {V : A → Index (Var G)}
open DSWBlock.Phase.Dense
variable {s t : Radii Unit I} {B : ℝ} {D : ℤ}
variable {e : Order (Var G)} {r₀ : Radii Unit (Var G)}
variable {z : Bool → BasePol} {g : G → BasePol}
variable {Z : ℝ} {a₀ a₁ : FQ d} {g₀ g₁ : G → FQ d}

lemma power_action (L₀ : Coeff G (FQ d)) (hd : 0<d) (b : Bool) (f : FP d)
    (y : G → FQ d) :
    (fun j => (action (castF L₀) b f (C ∘ y) j)^(pz^d)) =
      action (castF L₀) b (f^(pz^d)) (C ∘ y) := by
  let F := iterateFrobenius (FP d) pz d
  have hu : change F (castF L₀)=castF L₀ := by
    funext p i j
    exact const_fixed hd _
  have hv : F ∘ (C ∘ y)=C ∘ y := by funext i;exact const_fixed hd _
  have h := action_map F (castF L₀) b f (C ∘ y)
  rw [hu,hv] at h
  exact h

lemma at_action (L₀ : Coeff G (FQ d)) (b : Bool) (t : FQ d) (f : FP d) (y : G → FQ d) :
    atB t ∘ action (castF L₀) b f (C ∘ y)=action L₀ b (atB t f) y := by
  have hu : change (atB t) (castF L₀)=L₀ := by funext p i j;exact atB_C t _
  have hv : atB t ∘ (C ∘ y)=y := by funext i;exact atB_C t _
  rw [action_map,hu,hv]

lemma inverse_action (hs : Cover.Coords.Shape L₀ w) (a t : FQ d) (y : G → FQ d) :
    action L₀ true (-a) (step L₀ a t y) =
      action L₀ false t (action L₀ true (-a) y) := by
  have h : Law L₀ := hs.law (FQ d) (RingHom.id _)
  rw [step,h,neg_add_cancel,action_zero]

end DSWBlock.Phase.Design

end

end zEpShear

section zEpTracks

/-! Polynomial solutions for an upper shear and a lower shear over the finite field. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
open MvPolynomial
variable {R S₀ : Type} [CommRing R] [CommRing S₀]
variable {T : Type} [Fintype T]
variable {i₀ : G} {p p' : SubPol G}
variable {V : A → Index (Var G)}
open DSWBlock.Phase.Dense
variable {s t : Radii Unit I} {B : ℝ} {D : ℤ}
variable {e : Order (Var G)} {r₀ : Radii Unit (Var G)}
variable {z : Bool → BasePol} {g : G → BasePol}
variable {Z : ℝ} {a₀ a₁ : FQ d} {g₀ g₁ : G → FQ d}

def upperCoordinates (f : FP d) (b : Bool) : FP d := if b then 0 else f

def lowerCoordinates (a : FQ d) (f : FP d) (b : Bool) : FP d :=
  if b then f^(pz^d)-f else C a

lemma upper_solution (hs : Cover.Coords.Shape L₀ w) (hd : 0<d) (f : FP d) (y : G → FQ d) :
    Solution L₀ (upperCoordinates f) (action (castF L₀) true (-f) (C ∘ y)) := by
  have h : Law (castF L₀) := hs.law (FP d) C
  have hn : (-f)^(pz^d)= -(f^(pz^d)) := map_neg (iterateFrobenius (FP d) pz d) f
  rw [Solution,equation,sub_eq_zero,power_action _ hd,hn,h]
  simp only [upperCoordinates,Bool.false_eq_true,↓reduceIte,action_zero]
  rw [show f^(pz^d)-f + -(f^(pz^d))= -f by ring]

lemma lower_solution (hs : Cover.Coords.Shape L₀ w) (hd : 0<d)
    (a : FQ d) (f : FP d) (y : G → FQ d) :
    Solution L₀ (lowerCoordinates a f) (action (castF L₀) false f (C ∘ y)) := by
  have h : Law (castF L₀) := hs.law (FP d) C
  rw [Solution,equation,sub_eq_zero,power_action _ hd,h]
  simp only [lowerCoordinates,Bool.false_eq_true,↓reduceIte,const_fixed hd,sub_self,
    action_zero,sub_add_cancel]

lemma upper_at (t : FQ d) (f : FP d) (b : Bool) :
    atB t (upperCoordinates f b)=foot (atB t f) b := by
  cases b <;> simp [upperCoordinates,foot]

lemma lower_at (hd : 0<d) (a t : FQ d) (f : FP d) (b : Bool) :
    atB t (lowerCoordinates a f b)=foot a b := by
  cases b <;> simp [lowerCoordinates,foot,atB_C,base_fixed hd]

end DSWBlock.Phase.Design

end

end zEpTracks

section zEpEndpoint

/-! A path may be evaluated at zero and one inside any sufficiently small branch. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
open MvPolynomial
variable {R S₀ : Type} [CommRing R] [CommRing S₀]
variable {T : Type} [Fintype T]
variable {i₀ : G} {p p' : SubPol G}
variable {V : A → Index (Var G)}
open DSWBlock.Phase.Dense
variable {s t : Radii Unit I} {B : ℝ} {D : ℤ}
variable {e : Order (Var G)} {r₀ : Radii Unit (Var G)}
variable {z : Bool → BasePol} {g : G → BasePol}
variable {Z : ℝ} {a₀ a₁ : FQ d} {g₀ g₁ : G → FQ d}

def plug (G : Type) (t : K) : Var G → Pol (Var G) :=
  fill (fun _ => C t) (X ∘ src) (X ∘ dst)

lemma plug_base (G : Type) (t : K) (b : Bool) : plug G t (base b)=C t := rfl
lemma plug_src (t : K) (i : G) : plug G t (src i)=X (src i) := rfl
lemma plug_dst (t : K) (i : G) : plug G t (dst i)=X (dst i) := rfl

lemma plug_trans (G : Type) (t : K) : Translation (ground G) (plug G t) := by
  intro i hi j
  rcases j with b|u|u <;>simp only [plug,fill,Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
  · have hn : i≠Sum.inl b := fun h => hi (h ▸ grounds G b)
    rw [pderiv_C,if_neg hn]
  · rw [pderiv_X]
    by_cases he : i=Sum.inr (Sum.inl u)
    · subst i;simp [src]
    simp [src,Pi.single_apply,he,Ne.symm he]
  rw [pderiv_X]
  by_cases he : i=Sum.inr (Sum.inr u)
  · subst i;simp [dst]
  simp [dst,Pi.single_apply,he,Ne.symm he]

lemma plug_near (w : G → ℕ) (hZ : γ⁻¹ < Z) {t : K} (ht : ‖t‖ ≤ 1)
    (hr : Narrow G Z r₀) : Near w hZ (fun s => FitsInside s r₀ (plug G t)) := by
  intro D hD
  unfold FitsInside
  refine eventually_all.mpr ?_
  rintro (b|i|i)
  · exact bigger.mono fun x hx => inside_C (ht.trans_lt (tune_base w D hZ hx b))
  · have hb := (tune_limit w D hZ (src i)).eventually (lt_mem_nhds (hr.1 i))
    exact hb.mono fun _ hh => inside_X hh
  have hb := (tune_limit w D hZ (dst i)).eventually (lt_mem_nhds (hr.2 i))
  exact hb.mono fun _ hh => inside_X hh

end DSWBlock.Phase.Design

end

end zEpEndpoint

section zEpMatch

/-! The substitution at an endpoint is the translation by the exact lifted coordinates. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
open MvPolynomial
variable {R S₀ : Type} [CommRing R] [CommRing S₀]
variable {T : Type} [Fintype T]
variable {i₀ : G} {p p' : SubPol G}
variable {V : A → Index (Var G)}
open DSWBlock.Phase.Dense
variable {s t : Radii Unit I} {B : ℝ} {D : ℤ}
variable {e : Order (Var G)} {r₀ : Radii Unit (Var G)}
variable {z : Bool → BasePol} {g : G → BasePol}
variable {Z : ℝ} {a₀ a₁ : FQ d} {g₀ g₁ : G → FQ d}

def anchor (x : Bool → FQ d) (y : G → FQ d) :=
  translation (fun b => C (ott (x b))) (fun i => C (ott (y i)))

lemma include_C (x : O) : includeAt (base (G:=G)) (C x)=C (forgetO x) := by
  simp [includeAt]

lemma eval_base (G : Type) [Fintype G] (t : O) (p : BasePol) :
    aeval (plug G (forgetO t)) (includeAt base p)=C (forgetO (atB t p)) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [include_C,aeval_C,atB_C];rfl
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,map_add]
  | mul_X p b hp =>
    have he : includeAt (base (G:=G)) (X b)=X (base b) := by simp [includeAt]
    rw [map_mul,map_mul,hp,he,aeval_X,plug_base,map_mul,atB_X,map_mul,map_mul]

lemma endpoint_match {x : Bool → FQ d} {y : G → FQ d} {t : O}
    (hz : ∀ b, atB t (z b)=ott (x b)) (hg : ∀ i, atB t (g i)=ott (y i)) (u : Var G) :
    aeval (plug G (forgetO t)) (translation z g u)=anchor x y u := by
  rcases u with b|i|i <;>
    simp only [anchor,translation,fill,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,
      Pi.add_apply,map_add,eval_base,hz,hg,include_C,aeval_X,plug_src,plug_dst]

end DSWBlock.Phase.Design

end

end zEpMatch

section zEpStation

/-! Endpoint probes at rational points are chosen once, independently of the path. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
open MvPolynomial
variable {R S₀ : Type} [CommRing R] [CommRing S₀]
variable {T : Type} [Fintype T]
variable {i₀ : G} {p p' : SubPol G}
variable {V : A → Index (Var G)}
open DSWBlock.Phase.Dense
variable {s t : Radii Unit I} {B : ℝ} {D : ℤ}
variable {e : Order (Var G)} {r₀ : Radii Unit (Var G)}
variable {z : Bool → BasePol} {g : G → BasePol}
variable {Z : ℝ} {a₀ a₁ : FQ d} {g₀ g₁ : G → FQ d}

structure Station (L₀ : Coeff G (FQ d)) (e : Order (Var G))
    (r : Radii Unit (Var G)) (Z : ℝ) (a : FQ d) (y : G → FQ d) where
  P : Probe e (ground G) r (original L₀)
  point : P.σ=anchor (foot a) y
  disk : Narrow G Z P.s

lemma station_exists (hs : Cover.Coords.Shape L₀ w) (hd : 0<d) (hq : 3<pz^d)
    (e : Order (Var G)) (hy : Global r₀ Y) (hYZ : Y<Z) (a : FQ d) (y : G → FQ d) :
    Nonempty (Station L₀ e r₀ Z a y) := by
  obtain ⟨P,hp,hu⟩ := probe_on hs hq (rational_center L₀ hd a y) e hy
    (near_narrow w hy.above hYZ)
  exact ⟨P,hp,hu⟩

def Station.grid (A : Station L₀ e r₀ Z 0 g₀) :
    GridPoint (original L₀) e (ground G) r₀ src (teich d) g₀ := by
  refine ⟨A.P,?_,?_,A.disk.1⟩
  · intro i hi
    rw [A.point]
    have ho : ott (0:FQ d)=0 := Subtype.ext (map_zero (teich d))
    simp only [ground,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;>
      simp [anchor,foot,translation,fill,base,ho,include_C]
  intro j
  rw [A.point]
  change X (src j)+includeAt base (C (ott (g₀ j)))=_
  rw [include_C]
  rfl

end DSWBlock.Phase.Design

end

end zEpStation

section zEpBridge

/-! A solution over the finite polynomial ring joins any compatible pair of endpoint probes. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
open MvPolynomial
variable {R S₀ : Type} [CommRing R] [CommRing S₀]
variable {T : Type} [Fintype T]
variable {i₀ : G} {p p' : SubPol G}
variable {V : A → Index (Var G)}
open DSWBlock.Phase.Dense
variable {s t : Radii Unit I} {B : ℝ} {D : ℤ}
variable {e : Order (Var G)} {r₀ : Radii Unit (Var G)}
variable {z : Bool → BasePol} {g : G → BasePol}
variable {Z : ℝ} {a₀ a₁ : FQ d} {g₀ g₁ : G → FQ d}

lemma bridge (hs : Cover.Coords.Shape L₀ w) (hq : 3<pz^d) (hZ : Global r₀ Z)
    (A : Station L₀ e r₀ Z a₀ g₀) (B₁ : Station L₀ e r₀ Z a₁ g₁)
    {z : Bool → FP d} {g : G → FP d} (sol : Solution L₀ z g)
    (hz₀ : ∀ b, atB 0 (z b)=foot a₀ b) (hg₀ : ∀ i, atB 0 (g i)=g₀ i)
    (hz₁ : ∀ b, atB 1 (z b)=foot a₁ b) (hg₁ : ∀ i, atB 1 (g i)=g₁ i) :
    Journey A.P B₁.P := by
  obtain ⟨P,hp,hA,hB⟩ := probe_on hs hq sol.center e hZ
    ((plug_near w hZ.above (forget_le 0) A.disk).pair
      (plug_near w hZ.above (forget_le 1) B₁.disk))
  obtain ⟨d₀⟩ := hA.make
  obtain ⟨d₁⟩ := hB.make
  let E₀ : Endpoint P A.P := ⟨plug G (forgetO 0),d₀,plug_trans G _,by
    intro i
    rw [hp,A.point]
    exact endpoint_match (fun b => by rw [Function.comp_apply,adjust_zero,hz₀])
      (fun j => by rw [Function.comp_apply,adjust_zero,hg₀]) i⟩
  let E₁ : Endpoint P B₁.P := ⟨plug G (forgetO 1),d₁,plug_trans G _,by
    intro i
    rw [hp,B₁.point]
    exact endpoint_match (fun b => by rw [Function.comp_apply,adjust_one,hz₁])
      (fun j => by rw [Function.comp_apply,adjust_one,hg₁]) i⟩
  apply Journey.path E₀ _ E₁
  intro i hi
  change plug G (forgetO 0) i=0
  simp only [ground,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl <;>rw [plug_base,map_zero,map_zero]

end DSWBlock.Phase.Design

end

end zEpBridge

section zEpJoin

/-! Each polynomial shear yields continuation between the two fixed local probes. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
open MvPolynomial
variable {R S₀ : Type} [CommRing R] [CommRing S₀]
variable {T : Type} [Fintype T]
variable {i₀ : G} {p p' : SubPol G}
variable {V : A → Index (Var G)}
open DSWBlock.Phase.Dense
variable {s t : Radii Unit I} {B : ℝ} {D : ℤ}
variable {e : Order (Var G)} {r₀ : Radii Unit (Var G)}
variable {z : Bool → BasePol} {g : G → BasePol}
variable {Z : ℝ} {a₀ a₁ : FQ d} {g₀ g₁ : G → FQ d}

variable (A₀ : ∀ a y, Station L₀ e r₀ Z a y)

lemma upper_path (hs : Cover.Coords.Shape L₀ w) (hd : 0<d) (hq : 3<pz^d)
    (hZ : Global r₀ Z) (a b : FQ d) (y : G → FQ d) :
    Journey (A₀ a (action L₀ true (-a) y)).P (A₀ b (action L₀ true (-b) y)).P := by
  refine bridge hs hq hZ _ _ (upper_solution hs hd (endow a b) y) ?_ ?_ ?_ ?_
  · intro c; rw [upper_at,start_endow]
  · have H := at_action L₀ true 0 (-(endow a b)) y
    rw [map_neg,start_endow] at H
    exact congrFun H
  · intro c; rw [upper_at,stop_endow]
  have H := at_action L₀ true 1 (-(endow a b)) y
  rw [map_neg,stop_endow] at H
  exact congrFun H

lemma lower_path (hs : Cover.Coords.Shape L₀ w) (hd : 0<d) (hq : 3<pz^d)
    (hZ : Global r₀ Z) (a t : FQ d) (y : G → FQ d) :
    Journey (A₀ a y).P (A₀ a (action L₀ false t y)).P := by
  refine bridge hs hq hZ _ _ (lower_solution hs hd a (endow 0 t) y)
    (lower_at hd a _ _) ?_ (lower_at hd a _ _) ?_
  · have H := at_action L₀ false 0 (endow 0 t) y
    rw [start_endow,action_zero] at H
    exact congrFun H
  have H := at_action L₀ false 1 (endow 0 t) y
  rw [stop_endow] at H
  exact congrFun H

end DSWBlock.Phase.Design

end

end zEpJoin

section zEpFinal

/-! The upper, lower, upper sequence realizes the generators of the grid action. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms
open DSWBlock.Phase.Count hiding lifted
open Grid hiding powers part
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}
open MvPolynomial
variable {R S₀ : Type} [CommRing R] [CommRing S₀]
variable {T : Type} [Fintype T]
variable {i₀ : G} {p p' : SubPol G}
variable {V : A → Index (Var G)}
open DSWBlock.Phase.Dense
variable {s t : Radii Unit I} {B : ℝ} {D : ℤ}
variable {e : Order (Var G)} {r₀ : Radii Unit (Var G)}
variable {z : Bool → BasePol} {g : G → BasePol}
variable {Z : ℝ} {a₀ a₁ : FQ d} {g₀ g₁ : G → FQ d}

theorem routes (hs : Cover.Coords.Shape L₀ w) (hd : 0<d) (hq : 3<pz^d) :
    Routes L₀ := by
  intro e r₀ ho he
  obtain ⟨Y,Z,hy,hZ,hYZ⟩ := global_pair r₀ ho he
  let A₀ : ∀ a y, Station L₀ e r₀ Z a y :=
    fun a y => Classical.choice (station_exists hs hd hq e hy hYZ a y)
  refine ⟨fun y => (A₀ 0 y).grid,?_⟩
  intro a t y
  have h₁ := upper_path A₀ hs hd hq hZ 0 a y
  have h₂ := lower_path A₀ hs hd hq hZ a t (action L₀ true (-a) y)
  have h₃ := upper_path A₀ hs hd hq hZ a 0 (step L₀ a t y)
  rw [neg_zero,action_zero] at h₁
  rw [neg_zero,action_zero,inverse_action hs] at h₃
  exact h₁.trans (h₂.trans h₃)

omit [BasePrime] in
theorem allRoutes : AllRoutes := by
  intro p d hd hq G _ L w hs
  exact routes hs hd hq

end DSWBlock.Phase.Design

end

end zEpFinal
