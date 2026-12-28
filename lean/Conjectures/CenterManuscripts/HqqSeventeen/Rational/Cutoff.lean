import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Layout1
import Conjectures.CenterManuscripts.HqqSeventeen.Rational.Poles
import Conjectures.CenterManuscripts.HqqDenominatorGuard.Congruences
import Mathlib
import Conjectures.CenterManuscripts.HqqEnumeration

-- Rational.Monomial
section

/-!
Polynomial substitution for input-dependent exponents. Adapted from
HqqFixedQuartic.Specialization and Coefficients. A parameter may contribute
an entire word of indices, so the shear exponent can depend on the input.
-/
namespace Hqq17.Words
open HqqSpecialization MvPolynomial
noncomputable section

abbrev Word := ℤ × List ℕ

def value {n : ℕ} (x : Fin n → ℚ) (a : Word) : ℚ :=
  (a.1 : ℚ) * aeval x (a.2.map (variableAt n)).prod

def joinWord (a b : Word) : Word := (a.1*b.1,a.2 ++ b.2)

theorem value_join {n : ℕ} (x : Fin n → ℚ) (a b : Word) :
    value x (joinWord a b) = value x a * value x b := by
  simp only [value,joinWord,Int.cast_mul,List.map_append,List.prod_append,map_mul]
  ring

theorem prim_join : Primrec₂ joinWord :=
  (hqqE_prim_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

variable {σ : Type} {n : ℕ}

def word (a : σ → Word) : List σ → Word
  | [] => (1,[])
  | i :: r => joinWord (a i) (word a r)

theorem value_word (x : Fin n → ℚ) (a : σ → Word) (r : List σ) :
    value x (word a r) = (r.map (fun i => value x (a i))).prod := by
  induction r with
  | nil => simp [word,value]
  | cons i r ih => rw [word,value_join,ih,List.map_cons,List.prod_cons]

theorem prim_word (a : ℕ → σ → Word) (h : ∀ i, Primrec fun e => a e i)
    (r : List σ) : Primrec (fun e => word (a e) r) := by
  induction r with
  | nil => exact Primrec.const _
  | cons i r ih => exact prim_join.comp (h i) ih

def compile (P : MvPolynomial σ ℤ) (a : σ → Word) : Code :=
  P.support.toList.map fun d => joinWord (P.coeff d,[]) (word a d.toMultiset.toList)

theorem prim_compile (P : MvPolynomial σ ℤ) (a : ℕ → σ → Word)
    (h : ∀ i, Primrec fun e => a e i) : Primrec (fun e => compile P (a e)) :=
  mapped _ _ fun d => prim_join.comp (Primrec.const (P.coeff d,[])) (prim_word a h _)

theorem eval_compile (P : MvPolynomial σ ℤ) (a : σ → Word) (x : Fin n → ℚ) :
    aeval x (decode n (compile P a)) = aeval (fun i => value x (a i)) P := by
  classical
  rw [decode, compile, map_list_sum, List.map_map, List.map_map, Finset.sum_map_toList,
    aeval_def (fun i => value x (a i)) P, eval₂_eq]
  refine Finset.sum_congr rfl ?_
  intro d _
  simp only [Function.comp_apply,map_mul,eq_intCast,map_intCast]
  change value x (joinWord (P.coeff d,[]) (word a d.toMultiset.toList)) = _
  rw [value_join,value_word]
  simp only [value,List.map_nil,List.prod_nil,map_one,mul_one,Multiset.prod_map_toList,
    Finset.prod_multiset_map_count,Finsupp.toFinset_toMultiset,Finsupp.count_toMultiset,
    eq_intCast]

def power (i : Fin n) (k : ℕ) : Word := (1,List.replicate k i.val)

theorem value_power (x : Fin n → ℚ) (i : Fin n) (k : ℕ) :
    value x (power i k) = x i ^ k := by
  simp [value,power,List.prod_replicate,variableAt]

theorem prim_power (i : Fin n) : Primrec (power i) := by
  have h : Primrec (fun k => (List.range k).map (fun _ => i.val)) :=
    Primrec.list_map Primrec.list_range (Primrec.const i.val)
  exact ((Primrec.const (1 : ℤ)).pair h).of_eq (by intro k; simp [power,List.map_const'])

theorem value_coeff (x : Fin n → ℚ) (c : ℤ) : value x (c,[]) = c := by
  simp [value]

/-- A fixed polynomial in named coordinates, each being a coefficient or a
coded monomial of input-dependent degree. The variable budget is exact. -/
theorem query (P : MvPolynomial σ ℤ) (a : ℕ × ℕ → σ → Word)
    (h : ∀ i, Primrec fun b => a b i)
    (spec : ∀ e, Halts e ↔ ∀ c, ∃ x : Fin n → ℚ, aeval (fun i => value x (a (e,c) i)) P = 0) :
    ¬ ComputablePred (Soluble n) := by
  have hm : Primrec (fun b : ℕ × ℕ => compile P (a b)) := by
    have he := prim_compile P (fun e => a (Nat.unpair e)) fun i => (h i).comp Primrec.unpair
    exact (he.comp Primrec₂.natPair).of_eq (by intro b; simp)
  refine cutoff halts_re halts_not_computable _ hm.to_comp fun e => ?_
  simpa only [Soluble, eval_compile] using spec e

end
end Hqq17.Words

end

-- Rational.Packing.Projection
section

/-! Project a polynomial system with algebraic witnesses using one extra
rational coordinate. Algebraicity is needed only on a sufficient family
of witnesses: other solutions may have larger fibers. -/

namespace Hqq17.Packing
open MvPolynomial
noncomputable section

variable {σ ι T : Type}

def substitute (p : MvPolynomial (σ ⊕ ι) ℤ) (F : ι → MvPolynomial (Option σ) ℤ) :
    MvPolynomial (Option σ) ℤ :=
  bind₁ (Sum.elim (fun j => X (some j)) F) p

theorem substitute_spec (p : MvPolynomial (σ ⊕ ι) ℤ) (F : ι → MvPolynomial (Option σ) ℤ)
    (x : σ → ℚ) (z : ℚ) :
    aeval (extra x z) (substitute p F) =
      aeval (Sum.elim x (fun i => aeval (extra x z) (F i))) p := by
  rw [substitute, aeval_bind₁]
  congr 2
  funext i
  cases i <;> simp [extra]

theorem projection [Finite ι] (p : MvPolynomial (σ ⊕ ι) ℤ)
    (x : T → σ → ℚ) (y : T → ι → ℚ)
    (ha : ∀ i, Algebraic x (fun t => y t i))
    (hp : ∀ t, aeval (Sum.elim (x t) (y t)) p = 0) :
    ∃ P : MvPolynomial (Option σ) ℤ, (∀ t, ∃ z : ℚ, aeval (extra (x t) z) P = 0) ∧
      ∀ (u : σ → ℚ) (z : ℚ), aeval (extra u z) P = 0 →
        ∃ w : ι → ℚ, aeval (Sum.elim u w) p = 0 := by
  classical
  obtain ⟨S,hS⟩ := uniform x y ha
  refine ⟨∏ F ∈ S, substitute p F,?_,?_⟩
  · intro t
    obtain ⟨F,hF,z,hz⟩ := hS t
    refine ⟨z,?_⟩
    rw [map_prod, Finset.prod_eq_zero_iff]
    exact ⟨F,hF,by rw [substitute_spec, funext hz]; exact hp t⟩
  · intro u z he
    rw [map_prod, Finset.prod_eq_zero_iff] at he
    obtain ⟨F,_,he⟩ := he
    rw [substitute_spec] at he
    exact ⟨_,he⟩

end
end Hqq17.Packing

end

-- Rational.ChartCutoff
section

/-!
A cutoff criterion with input-dependent powers and a product of charts.
Slot zero is the primitive element. The remaining sixteen slots can be
used repeatedly in the words feeding the base chart.
-/

namespace Hqq17
open HqqDSL (Chart)
open HqqDSL.Chart Formula Packing MvPolynomial

variable {X Y T : Type} [Chart X] [Chart Y]

theorem project_chart (p : X → Y → Prop) (h : AP (fun t : X × Y => p t.1 t.2))
    (x : T → X) (y : T → Y) (halg : Over (fun t => rep (x t)) y)
    (hp : ∀ t, p (x t) (y t)) :
    ∃ P : MvPolynomial (Option (Idx X)) ℤ,
      (∀ t, ∃ z : ℚ, aeval (extra (rep (x t)) z) P = 0) ∧
      ∀ (a : X) (z : ℚ), aeval (extra (rep a) z) P = 0 → ∃ b : Y, p a b := by
  obtain ⟨β,hβ,Q,w,hw,hQ,hs⟩ := h
  let i : (Idx X ⊕ Idx Y) ⊕ β → Idx X ⊕ (Idx Y ⊕ β) := Equiv.sumAssoc _ _ _
  have he (a : X) (r : Idx Y ⊕ β → ℚ) :
      Sum.elim (rep a) r ∘ i =
        Sum.elim (rep (a,(rep.symm (r ∘ Sum.inl) : Y))) (r ∘ Sum.inr) := by
    funext j
    rcases j with (j|j)|j
    · rfl
    · exact (congrFun ((rep (X := Y)).apply_symm_apply (r ∘ Sum.inl)) j).symm
    · rfl
  let rwit := fun t => Sum.elim (rep (y t)) (w (x t, y t))
  have ha : ∀ j, Algebraic (fun t => rep (x t)) (fun t => rwit t j) := by
    have hx : Over (fun t => rep (x t)) x := fun j => Algebraic.var _ j
    rintro (j|j)
    · exact halg j
    · exact hw _ (fun t => (x t,y t)) (hx.pair halg) j
  have hv (t : T) : aeval (Sum.elim (rep (x t)) (rwit t)) (rename i Q) = 0 := by
    rw [aeval_rename, he]
    change aeval (Sum.elim (rep (x t,rep.symm (rep (y t)))) (w (x t,y t))) Q = 0
    rw [Equiv.symm_apply_apply]
    exact hQ _ (hp t)
  obtain ⟨P,hP,ht⟩ := projection (rename i Q) _ rwit ha hv
  refine ⟨P,hP,?_⟩
  intro a z hz
  obtain ⟨r,hr⟩ := ht _ z hz
  rw [aeval_rename,he] at hr
  exact ⟨_,hs _ _ hr⟩

/-- Positive samples may choose the same free parameters for every value
of the last algebraic coordinate. On negative samples only the existence
of a failed cutoff is needed. -/
theorem chart_cutoff (p : X → Y → Prop) (h : AP (fun t : X × Y => p t.1 t.2))
    (G : ℕ × ℕ → (Fin 17 → ℚ) → X) (a : ℕ × ℕ → Idx X → Words.Word)
    (ha : ∀ j, Primrec fun b => a b j)
    (he : ∀ b v j, Words.value v (a b j) = rep (G b v) j)
    (b : T → ℕ × ℕ) (x : T → X) (y : T → Y)
    (halg : Over (fun t => rep (x t)) y)
    (hp : ∀ t, p (x t) (y t))
    (free : ∀ t, ∀ z : ℚ, ∃ v : Fin 17 → ℚ, v 0 = z ∧ G (b t) v = x t)
    (positive : ∀ e, Halts e → ∀ c : ℕ, ∃ t, b t = (e,c))
    (negative : ∀ e, (∀ c : ℕ, ∃ v w, p (G (e,c) v) w) → Halts e) :
    ¬ ComputablePred (Soluble 17) := by
  obtain ⟨P,hP,ht⟩ := project_chart p h x y halg hp
  let F (d : ℕ × ℕ) : Option (Idx X) → Words.Word :=
    fun i => Option.elim i (Words.power (0 : Fin 17) 1) (a d)
  have hf : ∀ i, Primrec fun d => F d i := by
    rintro (_|i)
    · exact Primrec.const _
    · exact ha i
  have ev (d : ℕ × ℕ) (v : Fin 17 → ℚ) :
      (fun i => Words.value v (F d i)) = extra (rep (G d v)) (v 0) := by
    funext i
    cases i with
    | none => exact (Words.value_power _ _ _).trans (pow_one _)
    | some i => exact he d v i
  apply Words.query P F hf
  intro e
  simp only [ev]
  constructor
  · intro h c
    obtain ⟨t,hb⟩ := positive e h c
    obtain ⟨z,hz⟩ := hP t
    obtain ⟨v,hv,hx⟩ := free t z
    exact ⟨v,by rw [← hb,hv,hx]; exact hz⟩
  · intro h
    apply negative e
    intro c
    obtain ⟨v,hv⟩ := h c
    exact ⟨v,ht _ _ hv⟩

end Hqq17

end

-- Rational.Menu
section

/-!
A finite menu of residue classes may be chosen before the unbounded
queries. The menu size is allowed to depend effectively on the input.
The unbounded search searches for a failed query for each entry. The
sizes of the failed queries can be arbitrarily large.
-/

namespace Hqq17
open MvPolynomial HqqSpecialization

private theorem re_bounded_all {α : Type} [Primcodable α]
    {R : α × ℕ → Prop} (h : REPred R) {B : α → ℕ} (hb : Computable B) :
    REPred (fun a => ∀ i < B a, R (a,i)) := by
  let f := fun a : α × ℕ => Part.assert (R a) (fun _ => Part.some ())
  have hf : Partrec f := h
  have hs : Partrec₂ (fun a : α => fun p : ℕ × Unit => f (a,p.1)) :=
    hf.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))
  refine (Partrec.nat_rec hb (Partrec.const' (Part.some ())) hs).dom_re.of_eq fun a => ?_
  induction B a with
  | zero => simp
  | succ k ih =>
    rw [Nat.forall_lt_succ_right,← ih]
    simp [f, Part.bind, Part.assert]

abbrev Ticket := (ℕ × ℕ) × ℕ

theorem menu_cutoff {n : ℕ} (B : ℕ → ℕ) (hb : Primrec B) (f : Ticket → Code)
    (hf : Computable f)
    (correct : ∀ e, Halts e ↔ ∃ r < B e, ∀ c, Soluble n (f ((e,r),c))) :
    ¬ ComputablePred (Soluble n) := by
  intro h
  have test : ComputablePred (fun p => Soluble n (f p)) :=
    ComputablePred.computable_of_manyOneReducible ⟨f, hf, fun _ => Iff.rfl⟩ h
  have hno := re_bounded_all (search test) hb.to_comp
  apply halts_not_computable
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨halts_re,hno.of_eq ?_⟩
  intro e
  simp only [correct e,not_exists,not_and]

def ticket (i : ℕ) : Ticket :=
  ((i.unpair.1.unpair.1, i.unpair.1.unpair.2), i.unpair.2)

theorem menu_query {σ : Type} (B : ℕ → ℕ) (hb : Primrec B)
    (P : MvPolynomial σ ℤ) (a : Ticket → σ → Words.Word)
    (h : ∀ i, Primrec fun b => a b i)
    (spec : ∀ e, Halts e ↔ ∃ r < B e, ∀ c, ∃ x : Fin 17 → ℚ,
      aeval (fun i => Words.value x (a ((e,r),c) i)) P = 0) :
    ¬ ComputablePred (Soluble 17) := by
  have ht : Primrec ticket :=
    (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)).pair (Primrec.snd.comp Primrec.unpair)
  have hm : Primrec (fun b => Words.compile P (a b)) := by
    have he := Words.prim_compile P (fun e => a (ticket e)) fun i => (h i).comp ht
    have hu : Primrec (fun b : Ticket => Nat.pair (Nat.pair b.1.1 b.1.2) b.2) :=
      Primrec₂.natPair.comp (Primrec₂.natPair.comp
        (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)) Primrec.snd
    exact (he.comp hu).of_eq (by intro b; simp [ticket])
  refine menu_cutoff B hb _ hm.to_comp fun e => ?_
  simpa only [Soluble, Words.eval_compile] using spec e

end Hqq17

end

-- Rational.Packing.Fields
section

/-!
Adapted from Conjectures.CenterManuscripts.HqqDenominatorGuard.ExistentialPredicates.
The underlying charts are the original ones. Regularity and the explicit
choice of graph witnesses ensure algebraicity after substituting parameters.
-/
namespace Hqq17.Formula
open HqqDSL (Chart)
open HqqDSL.Chart

/-- Arithmetic on definable functions, with a common input of any charted type.
The derived operations use the field laws, including total division at zero. -/
class AField (F : Type) [Field F] [Chart F] : Prop where
  add : ∀ {X : Type} [Chart X] {f g : X → F},
    AF f → AF g → AF (fun x => f x + g x)
  neg : ∀ {X : Type} [Chart X] {f : X → F},
    AF f → AF (fun x => -f x)
  mul : ∀ {X : Type} [Chart X] {f g : X → F},
    AF f → AF g → AF (fun x => f x * g x)
  inv : ∀ {X : Type} [Chart X] {f : X → F},
    AF f → AF (fun x => (f x)⁻¹)
  sub : ∀ {X : Type} [Chart X] {f g : X → F},
    AF f → AF g → AF (fun x => f x - g x) := fun hf hg => by
      simpa only [sub_eq_add_neg] using add hf (neg hg)
  div : ∀ {X : Type} [Chart X] {f g : X → F},
    AF f → AF g → AF (fun x => f x / g x) := fun hf hg => by
      simpa only [div_eq_mul_inv] using mul hf (inv hg)
  pow : ∀ {X : Type} [Chart X] {f : X → F},
    AF f → ∀ n : ℕ, AF (fun x => f x ^ n) := fun hf n => by
      induction n with
      | zero =>
        simp only [pow_zero]
        exact AF.const 1
      | succ n ih => simpa only [pow_succ] using mul ih hf

instance AField.rat : AField ℚ where
  add := AF.add
  neg := AF.neg
  mul := AF.mul
  inv := AF.inv
  sub := AF.sub
  div := AF.div
  pow := AF.pow

variable {X F : Type} [Chart X]

namespace AF

variable [Field F] [Chart F] [AField F] {f g : X → F}

theorem fadd (hf : AF f) (hg : AF g) : AF (fun x => f x + g x) :=
  AField.add hf hg

theorem fsub (hf : AF f) (hg : AF g) : AF (fun x => f x - g x) :=
  AField.sub hf hg

theorem fmul (hf : AF f) (hg : AF g) : AF (fun x => f x * g x) :=
  AField.mul hf hg

theorem fneg (hf : AF f) : AF (fun x => -f x) :=
  AField.neg hf

theorem fdiv (hf : AF f) (hg : AF g) : AF (fun x => f x / g x) :=
  AField.div hf hg

theorem finv (hf : AF f) : AF (fun x => (f x)⁻¹) :=
  AField.inv hf

theorem fpow (hf : AF f) (n : ℕ) : AF (fun x => f x ^ n) :=
  AField.pow hf n

end AF

namespace AF

section Coordinates

variable [Chart F] {a b : F} {f : X → QuadraticAlgebra F a b}

theorem re (hf : AF f) : AF (fun x => (f x).re) :=
  (AF.reindex (QuadraticAlgebra.re : QuadraticAlgebra F a b → F)
    Sum.inl (fun _ _ => rfl)).comp hf

theorem im (hf : AF f) : AF (fun x => (f x).im) :=
  (AF.reindex (QuadraticAlgebra.im : QuadraticAlgebra F a b → F)
    Sum.inr (fun _ _ => rfl)).comp hf

theorem mk {u v : X → F} (hu : AF u) (hv : AF v) :
    AF (fun x => (⟨u x, v x⟩ : QuadraticAlgebra F a b)) := by
  have e : (fun x => (⟨u x, v x⟩ : QuadraticAlgebra F a b)) =
      (fun x => (QuadraticAlgebra.equivProd a b).symm (u x, v x)) := rfl
  rw [e]
  exact (AF.transport (QuadraticAlgebra.equivProd a b).symm
    (Equiv.refl _) (fun _ _ => rfl)).comp (hu.pair hv)

end Coordinates

section Quadratic

variable [Field F] [Chart F] [AField F] {a b : F} {f : X → QuadraticAlgebra F a b}

theorem star (hf : AF f) : AF (fun x => star (f x)) :=
  (hf.re.fadd ((AF.const b).fmul hf.im)).mk hf.im.fneg

theorem norm (hf : AF f) : AF (fun x => QuadraticAlgebra.norm (f x)) :=
  ((hf.re.fmul hf.re).fadd (((AF.const b).fmul hf.re).fmul hf.im)).fsub
    (((AF.const a).fmul hf.im).fmul hf.im)

end Quadratic

end AF

/-- Mathlib supplies the no-root hypothesis in particular from a nonsquare
discriminant when two is nonzero. Inversion is conjugation scaled by the
inverse norm, which also gives the prescribed value at zero. -/
instance AField.quadratic [Field F] [Chart F] [AField F] {a b : F}
    [Fact (∀ r : F, r ^ 2 ≠ a + b * r)] : AField (QuadraticAlgebra F a b) where
  add hf hg := (hf.re.fadd hg.re).mk (hf.im.fadd hg.im)
  neg hf := hf.re.fneg.mk hf.im.fneg
  mul hf hg := by
    have h₁ := (hf.re.fmul hg.re).fadd (((AF.const a).fmul hf.im).fmul hg.im)
    have h₂ := ((hf.re.fmul hg.im).fadd (hf.im.fmul hg.re)).fadd
      (((AF.const b).fmul hf.im).fmul hg.im)
    exact h₁.mk h₂
  inv hf := by
    have hs := hf.star
    have hd := hf.norm.finv
    exact (hd.fmul hs.re).mk (hd.fmul hs.im)

namespace AF

open HqqField HqqExtension

theorem incl {f : X → K} (hf : AF f) :
    AF (fun x => HqqExtension.incl (f x)) :=
  hf.mk (AF.const 0)

theorem sigma {f : X → L} (hf : AF f) :
    AF (fun x => HqqExtension.sigma (f x)) :=
  hf.re.star.mk hf.im.star

theorem normQ {f : X → L} (hf : AF f) :
    AF (fun x => HqqExtension.normQ (f x)) :=
  hf.norm.norm

theorem ratK {f : X → ℚ} (hf : AF f) : AF (fun x => (f x : K)) := by
  have h : AF (fun x => algebraMap ℚ K (f x)) := hf.mk (AF.const 0)
  have he (q : ℚ) : algebraMap ℚ K q = (q : K) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ K) q
  simpa only [he] using h

theorem ratL {f : X → ℚ} (hf : AF f) : AF (fun x => (f x : L)) := by
  simpa only [map_ratCast] using hf.ratK.incl

end AF

end Hqq17.Formula

end

-- Rational.Packing.Points
section

/-!
Adapted from Conjectures.CenterManuscripts.HqqDenominatorGuard.ExistentialPredicates.
The underlying charts are the original ones. Regularity and the explicit
choice of graph witnesses ensure algebraicity after substituting parameters.
-/
namespace Hqq17.Formula
open HqqDSL (Chart)
open HqqDSL.Chart

noncomputable section
open HqqShort WeierstrassCurve Affine
open HqqDSL (ordinate ordinate_zero ordinate_some ordinate_neg decode_some decode_of_not_nonsingular decode_zero_one)

variable {F X Y : Type} [Field F] {d : F}

variable [Chart F] [Chart X] [Chart Y]

def PointMap (f : X → (C d).Point) : Prop :=
  AF (fun x => (f x).xRep 0) ∧ AF (fun x => (f x).xRep 1) ∧ AF (fun x => ordinate (f x))

namespace PointMap

variable {f g : X → (C d).Point}

theorem congr (hf : PointMap f) (h : ∀ x, f x = g x) : PointMap g :=
  funext h ▸ hf

theorem const (P : (C d).Point) : PointMap (fun _ : X => P) :=
  ⟨AF.const _, AF.const _, AF.const _⟩

theorem comp {u : Y → X} (hf : PointMap f) (hu : AF u) : PointMap (fun y => f (u y)) :=
  ⟨hf.1.comp hu, hf.2.1.comp hu, hf.2.2.comp hu⟩

theorem ite {c : X → Prop} [DecidablePred c] (hc : AP c) (hnc : AP (fun x => ¬ c x))
    (hf : PointMap f) (hg : PointMap g) : PointMap (fun x => if c x then f x else g x) := by
  have branch (k : (C d).Point → F)
      (h₁ : AF (fun x => k (f x))) (h₂ : AF (fun x => k (g x))) :
      AF (fun x => k (if c x then f x else g x)) := by
    simp only [apply_ite]
    exact AF.ite hc hnc h₁ h₂
  exact ⟨branch (fun P => P.xRep 0) hf.1 hg.1,
    branch (fun P => P.xRep 1) hf.2.1 hg.2.1, branch ordinate hf.2.2 hg.2.2⟩

variable [AField F]

theorem neg (hf : PointMap f) : PointMap (fun x => -f x) := by
  unfold PointMap
  simp only [Point.xRep_neg, ordinate_neg]
  exact ⟨hf.1, hf.2.1, hf.2.2.fneg⟩

/-- On an elliptic short model the equation is an exact test for nonsingularity. -/
theorem decode (d : F) [(C d).IsElliptic] : PointMap (HqqDSL.decode d) := by
  classical
  let test (t : F × F) := t.2 ^ 2 = t.1 * (t.1 ^ 2 - d ^ 2)
  have hx := (AF.id (X := F × F)).fst
  have hy := (AF.id (X := F × F)).snd
  have hr := hx.fmul ((hx.fpow 2).fsub (AF.const (d ^ 2)))
  have hit : AP test := (hy.fpow 2).eq hr
  have miss : AP (fun t => ¬ test t) := (hy.fpow 2).ne hr
  let coords (P : (C d).Point) := (P.xRep 0, P.xRep 1, ordinate P)
  have he (t : F × F) : coords (HqqDSL.decode d t) =
      if test t then (t.1, 1, t.2) else (1, 0, 0) := by
    rcases t with ⟨x, y⟩
    by_cases h : test (x, y)
    · rw [ite_eq_left h, decode_some (mk_curve (d := d) h)]
      rfl
    · have hn : ¬ (C d).Nonsingular x y := fun hxy => h (on_curve hxy)
      rw [ite_eq_right h, decode_of_not_nonsingular hn]
      rfl
  have hc : AF (fun t => coords (HqqDSL.decode d t)) := by
    simp_rw [he]
    exact AF.ite hit miss (hx.pair ((AF.const 1).pair hy)) (AF.const (1, 0, 0))
  exact ⟨hc.fst, hc.snd.fst, hc.snd.snd⟩

variable [DecidableEq F]

/-- The slope is total, including the vertical case. -/
private theorem slopeAF (d : F) {x u y v : X → F}
    (hx : AF x) (hu : AF u) (hy : AF y) (hv : AF v) :
    AF (fun t => (C d).slope (x t) (u t) (y t) (v t)) := by
  have he (x u y v : F) : (C d).slope x u y v =
      if x = u then (if y = -v then 0 else (3 * x ^ 2 - d ^ 2) / (2 * y))
      else (y - v) / (x - u) := by
    by_cases h : x = u
    · rw [ite_eq_left h]
      by_cases k : y = -v
      · rw [ite_eq_left k, slope_of_Y_eq h (by rwa [ny])]
      · rw [ite_eq_right k, tangent h k]
    · rw [ite_eq_right h, secant h]
  simp_rw [he]
  have ht := (((AF.const 3).fmul (hx.fpow 2)).fsub (AF.const (d ^ 2))).fdiv
    ((AF.const 2).fmul hy)
  exact AF.ite (hx.eq hu) (hx.ne hu)
    (AF.ite (hy.eq hv.fneg) (hy.ne hv.fneg) (AF.const 0) ht)
    ((hy.fsub hv).fdiv (hx.fsub hu))

/-- This branch is used only for two finite points on a nonvertical line. -/
private def affineSum (d x u y v : F) : (C d).Point :=
  let l := (C d).slope x u y v
  HqqDSL.decode d ((C d).addX x u l, (C d).addY x u y l)

private theorem affineSumPointMap (d : F) [(C d).IsElliptic] {x u y v : X → F}
    (hx : AF x) (hu : AF u) (hy : AF y) (hv : AF v) :
    PointMap (fun t => affineSum d (x t) (u t) (y t) (v t)) := by
  have hl := slopeAF d hx hu hy hv
  have hX := ((hl.fpow 2).fsub hx).fsub hu
  have hY := ((hl.fmul (hX.fsub hx)).fadd hy).fneg
  simp only [affineSum, ax, ay]
  exact (PointMap.decode d).comp (hX.pair hY)

omit [Chart F] [AField F] in
private theorem add_cases (P Q : (C d).Point) :
    (if P.xRep 1 = 0 then Q else
     if Q.xRep 1 = 0 then P else
     if (P.xRep 0, ordinate P) = (Q.xRep 0, -ordinate Q) then 0 else
     affineSum d (P.xRep 0) (Q.xRep 0) (ordinate P) (ordinate Q)) = P + Q := by
  cases P with
  | zero => simp [← Point.zero_def]
  | some x y hp =>
    rw [ite_eq_right (show (Point.some x y hp).xRep 1 ≠ 0 from one_ne_zero)]
    cases Q with
    | zero => simp [← Point.zero_def]
    | some u v hq =>
      rw [ite_eq_right (show (Point.some u v hq).xRep 1 ≠ 0 from one_ne_zero)]
      change (if (x, y) = (u, -v) then 0 else affineSum d x u y v) = _
      have hv : (x, y) = (u, -v) ↔ x = u ∧ y = (C d).negY u v := by
        simp only [Prod.mk.injEq, ny]
      by_cases h : x = u ∧ y = (C d).negY u v
      · rw [ite_eq_left (hv.mpr h), Point.add_of_Y_eq h.1 h.2]
      · rw [ite_eq_right (mt hv.mp h), Point.add_some h]
        exact decode_some (nonsingular_add hp hq h)

variable [(C d).IsElliptic]

theorem add (hf : PointMap f) (hg : PointMap g) : PointMap (fun x => f x + g x) := by
  have hp := hf.1.pair hf.2.2
  have hq := hg.1.pair hg.2.2.fneg
  have hs := affineSumPointMap d hf.1 hg.1 hf.2.2 hg.2.2
  have hfinite := PointMap.ite (hp.eq hq) (hp.ne hq) (PointMap.const 0) hs
  have hleft := PointMap.ite (hg.2.1.eq (AF.const 0)) (hg.2.1.ne (AF.const 0)) hf hfinite
  exact (PointMap.ite (hf.2.1.eq (AF.const 0)) (hf.2.1.ne (AF.const 0)) hg hleft).congr
    (fun x => add_cases (f x) (g x))

theorem sub (hf : PointMap f) (hg : PointMap g) : PointMap (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem zsmul (hf : PointMap f) (n : ℤ) : PointMap (fun x => n • f x) := by
  have h (m : ℕ) : PointMap (fun x => m • f x) := by
    induction m with
    | zero =>
      simp only [zero_smul]
      exact PointMap.const 0
    | succ m ih => simpa only [succ_nsmul] using ih.add hf
  cases n with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using h m
  | negSucc m => simpa only [negSucc_zsmul] using (h (m + 1)).neg

theorem spin (hf : PointMap f) {i : F} (hi : i ^ 2 = -1) :
    PointMap (fun x => HqqShort.spin d i hi (f x)) := by
  have ha := (PointMap.decode d).comp (hf.1.fneg.pair ((AF.const i).fmul hf.2.2))
  apply (PointMap.ite (hf.2.1.eq (AF.const 0)) (hf.2.1.ne (AF.const 0)) (PointMap.const 0) ha).congr
  intro t
  cases f t with
  | zero => simp [← Point.zero_def]
  | some x y h =>
    obtain ⟨h', he⟩ := spin_some i hi h
    rw [ite_eq_right (show (Point.some x y h).xRep 1 ≠ 0 from one_ne_zero), he]
    exact decode_some h'

open HqqField HqqExtension

theorem incl {d : K} [(C (HqqExtension.incl d)).IsElliptic]
    {f : X → (C d).Point} (hf : PointMap f) :
    PointMap (fun x => HqqShort.base d HqqExtension.incl (f x)) := by
  have ha := (PointMap.decode (HqqExtension.incl d)).comp (hf.1.incl.pair hf.2.2.incl)
  apply (PointMap.ite (hf.2.1.eq (AF.const 0)) (hf.2.1.ne (AF.const 0)) (PointMap.const 0) ha).congr
  intro t
  cases f t with
  | zero => simp [← Point.zero_def]
  | some x y h =>
    obtain ⟨h', he⟩ := base_some HqqExtension.incl h
    rw [ite_eq_right (show (Point.some x y h).xRep 1 ≠ 0 from one_ne_zero), he]
    exact decode_some h'

end PointMap
end

end Hqq17.Formula

end

-- Rational.Packing.Curve
section

/-!
An elliptic point on the fixed quadratic-field model costs two free
rational coordinates. Its two remaining coordinates are algebraic even
when the input ranges through an arbitrary family, including infinity.
-/

namespace Hqq17.Formula
open HqqDSL HqqField HqqGlobal HqqShort Hqq17.Packing
open QuadraticAlgebra (norm)
noncomputable section

variable {σ T : Type} {b : T → σ → ℚ}

private theorem im_square (y : K) :
    y.im ^ 2 = (2*(y^2).re + (y^2).im - 2*norm y) / 13 := by
  norm_num [sq,QuadraticAlgebra.norm_def]
  ring

private theorem re_square (y : K) :
    y.re ^ 2 = (y^2).re - 3*y.im^2 := by
  norm_num [sq]
  ring

theorem Over.sqrtK {y : T → K} (hy : Over b (fun t => y t ^ 2)) : Over b y := by
  have ha : Algebraic b (fun t => (y t ^ 2).re) := hy (.inl ())
  have hb : Algebraic b (fun t => (y t ^ 2).im) := hy (.inr ())
  have hn : Algebraic b (fun t => norm (y t)) := by
    apply Algebraic.root (show 0 < 2 by decide)
    simp only [← map_pow]
    exact (AF.id (X := K)).norm.1 b _ hy ()
  have hi : Algebraic b (fun t => (y t).im) := by
    apply Algebraic.root (show 0 < 2 by decide)
    simp_rw [im_square]
    have h : Algebraic b (fun _ => 2) := Algebraic.const 2
    exact (((h.mul ha).add hb).sub (h.mul hn)).div (Algebraic.const 13)
  have hr : Algebraic b (fun t => (y t).re) := by
    apply Algebraic.root (show 0 < 2 by decide)
    simp_rw [re_square]
    exact ha.sub ((Algebraic.const 3).mul (hi.pow 2))
  rintro (i|i)
  · exact hr
  · exact hi

def pointX : G → K
  | 0 => 0
  | .some x _ _ => x

def pointY : G → K
  | 0 => 1
  | .some _ y _ => y

theorem decode_point (P : G) : decode D (pointX P,pointY P) = P := by
  cases P with
  | zero => exact decode_zero_one D
  | some x y h => exact decode_some h

theorem pointY_sq (P : G) : pointY P ^ 2 = 1 ∨
    pointY P ^ 2 = pointX P * (pointX P ^ 2 - D^2) := by
  cases P with
  | zero => exact Or.inl (one_pow 2)
  | some x y h => exact Or.inr (HqqShort.on_curve h)

theorem Over.ordinate {P : T → G} (h : Over b (fun t => pointX (P t))) :
    Over b (fun t => pointY (P t)) := by
  refine Over.sqrtK ?_
  have hx := AF.id (X := K)
  have hf := (hx.fmul ((hx.fpow 2).fsub (AF.const (D^2)))).1 b _ h
  have hz := Regular.const (X := K) (1 : K) b _ h
  intro i
  apply (hz i).cases (hf i)
  intro t
  exact (pointY_sq (P t)).imp (congrArg (fun z : K => HqqDSL.Chart.rep z i))
    (congrArg (fun z : K => HqqDSL.Chart.rep z i))

end
end Hqq17.Formula

end

-- Rational.Packing.Family
section

/-! Finite products and substitution of fixed polynomials in a chart. -/

namespace Hqq17.Formula

open HqqDSL (Chart)
open HqqDSL.Chart MvPolynomial

variable {X Y ι : Type} [Chart X] [Chart Y]

noncomputable instance family [Finite ι] : Chart (ι → Y) where
  Idx := ι × Idx Y
  rep := (Equiv.piCongrRight fun _ : ι => rep (X := Y)).trans
    (Equiv.curry ι (Idx Y) ℚ).symm

theorem Over.family {T σ : Type} [Finite ι] {b : T → σ → ℚ} {u : T → ι → Y}
    (h : ∀ i, Over b (fun t => u t i)) : Over b u :=
  fun i => h i.1 i.2

theorem Over.atIndex {T σ : Type} [Finite ι] {b : T → σ → ℚ} {u : T → ι → Y}
    (h : Over b u) (i : ι) : Over b (fun t => u t i) :=
  fun j => h (i,j)

theorem AF.atIndex [Finite ι] {u : X → ι → Y} (h : AF u) (i : ι) :
    AF (fun x => u x i) :=
  (AF.reindex (fun y : ι → Y => y i) (fun j => (i,j)) (fun _ _ => rfl)).comp h

theorem AF.family [Finite ι] {u : X → ι → Y} (h : ∀ i, AF (fun x => u x i)) : AF u := by
  refine ⟨fun b x hx => Over.family fun i => (h i).1 b x hx, ?_⟩
  refine (AP.all (fun a : X × (ι → Y) => fun i => u a.1 i = a.2 i) ?_).congr
    (fun a => funext_iff.symm)
  intro i
  have hf := AF.id (X := X × (ι → Y))
  exact ((h i).comp hf.fst).eq (hf.snd.atIndex i)

theorem AF.aeval_int {u : X → ι → ℚ} (h : ∀ i, AF (fun x => u x i)) (P : MvPolynomial ι ℤ) :
    AF (fun x => aeval (u x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact AF.const _
  | add a b ha hb => simpa only [map_add] using ha.add hb
  | mul_X a i ha => simpa only [map_mul,aeval_X] using ha.mul (h i)

theorem AF.eval_rat {u : X → ι → ℚ} (h : ∀ i, AF (fun x => u x i)) (P : MvPolynomial ι ℚ) :
    AF (fun x => eval (u x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    exact AF.const _
  | add a b ha hb => simpa only [map_add] using ha.add hb
  | mul_X a i ha => simpa only [map_mul,eval_X] using ha.mul (h i)

end Hqq17.Formula

end

-- Rational.Inputs
section

/-!
Interfaces of the two arithmetic inputs. The first is over three integers
and the root of one polynomial. The second checks integrality and the sign
using five points and three more rational parameters. Its chart has a
specified decoder, also at infinity.
-/

namespace Hqq17

open HqqGlobal HqqField HqqDSL Formula Packing MvPolynomial
noncomputable section

abbrev Triple := Fin 3 → ℚ
abbrev Params := ℚ × ℚ × ℚ
abbrev EPoints := Fin 5 → G
abbrev Xs := Fin 5 → K
abbrev Free := Triple × Params × Xs
abbrev Args := (Triple × ℚ) × Params × Xs × Xs

def integerTriple (n : Fin 3 → ℤ) : Triple := fun i => n i

def readPoints (a b : Xs) : EPoints := fun i => decode D (a i,b i)

def readTest (f : Triple → ℚ → Params → EPoints → Prop) (p : Args) : Prop :=
  f p.1.1 p.1.2 p.2.1 (readPoints p.2.2.1 p.2.2.2)

structure Guard where
  test : Triple → ℚ → Params → EPoints → Prop
  formula : AP (readTest test)
  full : ∀ (n : Fin 3 → ℤ) (l : ℕ), ∃ r P, test (integerTriple n) l r P
  sound : ∀ u t r P, test u t r P → (∃ n, u = integerTriple n) ∧ -1 < t

abbrev RootPoly (ι : Type) := MvPolynomial (Option (ι ⊕ Fin 3)) ℤ

def atRoot {ι : Type} (P : RootPoly ι) (a : ι → ℚ) (u : Triple) (w : ℚ) :=
  aeval (extra (Sum.elim a u) w) P

def HasRoot {ι : Type} (P : RootPoly ι) (a : ι → ℚ) (u : Triple) (w : ℚ) : Prop :=
  atRoot P a u w = 0 ∧ (w ≠ 0 → ∃ z, atRoot P a u z ≠ 0)

def rational {ι : Type} (a : ι → ℤ) : ι → ℚ := fun j => a j

structure Source (ι : Type) where
  menu : ℕ → ℕ
  effective : Primrec menu
  coeff : Ticket → ι → ℤ
  prim : ∀ j, Primrec fun d => coeff d j
  P : RootPoly ι
  sign : RootPoly ι
  positive : ∀ e, Halts e → ∃ r < menu e, ∀ c : ℕ,
    let a := rational (coeff ((e,r),c))
    ∃ (n : Fin 3 → ℤ) (w : ℚ) (l : ℕ),
      HasRoot P a (integerTriple n) w ∧ atRoot sign a (integerTriple n) w = l
  negative : ∀ e, (∃ r < menu e, ∀ c : ℕ,
    let a := rational (coeff ((e,r),c))
    ∃ (n : Fin 3 → ℤ) (w : ℚ),
      atRoot P a (integerTriple n) w = 0 ∧ -1 < atRoot sign a (integerTriple n) w) → Halts e

/-- Three proposed integers, three rational parameters, and five
quadratic-field abscissae account for all sixteen free coordinates. -/
theorem slots : Nonempty (Chart.Idx Free ≃ Fin 16) := by
  change Nonempty (((Fin 3 × Unit) ⊕ ((Unit ⊕ Unit ⊕ Unit) ⊕
    (Fin 5 × (Unit ⊕ Unit)))) ≃ Fin 16)
  exact ⟨Fintype.equivOfCardEq (by simp)⟩

end
end Hqq17

end

-- Rational.Shear.Defs
section

namespace Hqq17

/-- Integer shearing direction and the linear change t = w - s * x₀. -/
def shear (v : Fin 3 → ℤ) (s : ℤ) (u : Fin 3 → ℚ) (w z : ℚ) : Fin 4 → ℚ :=
  let x := fun i : Fin 3 => u i + (v i : ℚ)*z
  ![x 0,x 1,x 2,w-s*x 0]

end Hqq17

end

-- Rational.Shear.Denominator
section

/-!
The scaling and congruence argument below adapts the verified proof
Conjectures.CenterManuscripts.HqqShearIntegrality. We separate it from
the choice of direction and allow any integer slope. A fixed direction
with nonzero leading value A works with the explicit exponent |A| + 2.
-/

namespace Hqq17.Shear

open MvPolynomial

def direction (v : Fin 3 → ℤ) (s : ℤ) : Fin 4 → ℤ :=
  ![v 0, v 1, v 2, -s * v 0]

noncomputable def test (P : MvPolynomial (Fin 4) ℤ) (n : ℕ) (v : Fin 3 → ℤ) (s : ℤ) : ℤ :=
  aeval (direction v s) (homogeneousComponent n P)

/-- Certificate for the chosen direction and exponent at a nonzero specialization. -/
def Good (P : MvPolynomial (Fin 4) ℤ) (v : Fin 3 → ℤ) (s : ℤ) (B : ℕ) : Prop :=
  test P P.totalDegree v s ≠ 0 ∧ B = (test P P.totalDegree v s).natAbs + 2

/-- Clearing a common denominator b forces b to divide the leading value. -/
theorem scale (P : MvPolynomial (Fin 4) ℤ)
    (y : Fin 4 → ℤ) (x : Fin 4 → ℚ) (b : ℤ)
    (hy : ∀ i, (y i : ℚ) = (b : ℚ) * x i) (hx : aeval x P = 0) :
    b ∣ aeval y (homogeneousComponent P.totalDegree P) := by
  have liftEval (T : MvPolynomial (Fin 4) ℤ) :
      (aeval y T : ℚ) = aeval (fun i => (y i : ℚ)) T := by
    apply induction_on T
    · intro a
      simp
    · intro p q hp' hq'
      rw [map_add, Int.cast_add, hp', hq', map_add]
    · intro p i hp'
      rw [map_mul, map_mul, Int.cast_mul, hp', aeval_X, aeval_X]
  have hy' : (fun i => (y i : ℚ)) = b • x := by
    funext i
    simpa only [Pi.smul_apply, zsmul_eq_mul] using hy i
  let E (i : ℕ) := aeval y (homogeneousComponent i P)
  have hE (i : ℕ) :
      (E i : ℚ) = (b : ℚ)^i * aeval x (homogeneousComponent i P) := by
    unfold E
    rw [liftEval, hy', (homogeneousComponent_isHomogeneous i P).aeval_smul b x,
      zsmul_eq_mul, Int.cast_pow]
  have hz : (∑ i ∈ Finset.range (P.totalDegree + 1), b^(P.totalDegree-i) * E i) = 0 := by
    apply (Int.cast_injective (α := ℚ))
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_zero]
    calc
      _ = (b : ℚ)^P.totalDegree * aeval x
          (∑ i ∈ Finset.range (P.totalDegree + 1), homogeneousComponent i P) := by
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hle : i ≤ P.totalDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        rw [hE, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      _ = 0 := by rw [sum_homogeneousComponent, hx, mul_zero]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul] at hz
  have hd : b ∣ ∑ i ∈ Finset.range P.totalDegree, b^(P.totalDegree-i) * E i := by
    apply Finset.dvd_sum
    intro i hi
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne') _
  obtain ⟨k, hk⟩ := hd
  change b ∣ E P.totalDegree
  refine ⟨-k, ?_⟩
  rw [mul_neg, ← hk]
  linarith only [hz]

/-- In lowest terms w = a/d, the leading form gives d^(B-1) ∣ A after
cancelling a power of a.  This forces d = 1. -/
theorem integral {P : MvPolynomial (Fin 4) ℤ} {v : Fin 3 → ℤ} {s : ℤ} {B : ℕ}
    (hg : Good P v s B) (u : Fin 3 → ℤ) (w : ℚ)
    (hx : aeval (shear v s (fun i => (u i : ℚ)) w (w ^ B)) P = 0) :
    ∃ z : ℤ, (z : ℚ) = w := by
  obtain ⟨hA, rfl⟩ := hg
  let H := homogeneousComponent P.totalDegree P
  let W := direction v s
  let A : ℤ := aeval W H
  change A ≠ 0 at hA
  let k := A.natAbs + 1
  let d : ℤ := w.den
  let a : ℤ := w.num
  have hw : (w.num:ℚ) = (w.den:ℚ)*w := by
    have e := (div_eq_iff (by exact_mod_cast w.den_ne_zero : (w.den:ℚ) ≠ 0)).mp (Rat.num_div_den w)
    rw [mul_comm]
    exact e
  let U : Fin 4 → ℤ := ![d*u 0,d*u 1,d*u 2,a-s*d*u 0]
  let Y : Fin 4 → ℤ := fun i => d^k * U i + a^(k+1)*W i
  have hy (i : Fin 4) : (Y i:ℚ) = ((d^(k+1):ℤ):ℚ) *
      shear v s (fun i => (u i : ℚ)) w (w ^ (k+1)) i := by
    fin_cases i <;> simp [Y, U, W, direction, shear, d, a] <;> simp only [hw] <;> ring
  have hyH : d^(k+1) ∣ aeval Y H := scale P Y _ _ hy hx
  have hcong (F : MvPolynomial (Fin 4) ℤ) :
      Int.ModEq (d^k) (aeval Y F) (aeval (a^(k+1) • W) F) := by
    induction F using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg =>
      rw [map_add,map_add]
      exact hf.add hg
    | mul_X f i hf =>
      rw [map_mul,map_mul,aeval_X,aeval_X]
      apply hf.mul
      rw [Int.modEq_iff_dvd]
      refine ⟨-U i, ?_⟩
      simp only [Y, Pi.smul_apply, smul_eq_mul]
      ring
  have hdv : d^k ∣ aeval (a^(k+1) • W) H := by
    have he := (hcong H).dvd
    have h' := dvd_trans (pow_dvd_pow d (Nat.le_succ k)) hyH
    exact (dvd_sub_left h').mp he
  rw [(homogeneousComponent_isHomogeneous P.totalDegree P).aeval_smul] at hdv
  change d^k ∣ (a^(k+1))^P.totalDegree * A at hdv
  have hNat : w.den^k ∣ (w.num.natAbs^(k+1))^P.totalDegree * A.natAbs := by
    obtain ⟨l,hl⟩ := hdv
    have hh := congrArg Int.natAbs hl
    simp only [Int.natAbs_mul,Int.natAbs_pow, d, a, Int.natAbs_natCast] at hh
    exact ⟨l.natAbs,hh⟩
  have hc : (w.den^k).Coprime ((w.num.natAbs^(k+1))^P.totalDegree) :=
    ((w.reduced.symm.pow_left k).pow_right (k+1)).pow_right P.totalDegree
  have hpow := Nat.le_of_dvd (Int.natAbs_pos.mpr hA) (hc.dvd_of_dvd_mul_left hNat)
  have hd1 : w.den = 1 := by
    by_contra hn
    have hn2 : 2 ≤ w.den := by have := w.den_ne_zero; omega
    have hh := Nat.lt_two_pow_self (n := k)
    have hpw := Nat.pow_le_pow_left hn2 k
    omega
  exact ⟨w.num, by simpa [hd1] using Rat.num_div_den w⟩

end Hqq17.Shear

end

-- Rational.Shear.Charts
section

/-!
Fixed exponent charts for the effective shear.  The residue in coordinate
three is the residue of t + s x₀. All four residues use the same modulus
a⁴, while the free integer coordinates use stride a².
-/

namespace Hqq17.Shear

open MvPolynomial

def chart (v : Fin 3 → ℤ) (s : ℤ) (a B : ℕ) (r : Fin 4 → ℕ) (ℓ : ℕ)
    (u : Fin 3 → ℤ) (w : ℚ) : Fin 4 → ℚ :=
  let x := fun i : Fin 3 => (r i.castSucc : ℚ) + (a : ℚ)^2 * u i +
    (v i : ℚ) * ((a : ℚ)^2 * ℓ * w^B)
  ![x 0, x 1, x 2, (r 3 : ℚ) + (a : ℚ)^4 * w - s * x 0]

def center (r : Fin 4 → ℕ) (s : ℤ) : Fin 4 → ℤ :=
  ![(r 0 : ℤ), r 1, r 2, (r 3 : ℤ) - s * r 0]

def linePoint (v : Fin 3 → ℤ) (s : ℤ) (r : Fin 4 → ℕ) (z : ℚ) : Fin 4 → ℚ :=
  fun i => (center r s i : ℚ) + (direction v s i : ℚ) * z

/-- The same four residues work simultaneously for every multiplier. -/
theorem chart_forward {a : ℕ} (ha : 0 < a) (B : ℕ) (v : Fin 3 → ℤ) (s : ℤ)
    (X : Fin 4 → ℤ) :
    ∃ r : Fin 4 → ℕ, (∀ i, r i < a^4) ∧
      ∀ ℓ : ℕ, ∃ (u : Fin 3 → ℤ) (w : ℤ),
        chart v s a B r ℓ u w = fun i => (X i : ℚ) := by
  let Y : Fin 4 → ℤ := ![X 0, X 1, X 2, X 3 + s * X 0]
  let C := (a : ℤ)^4
  have hC : 0 < C := by unfold C; positivity
  let r := fun i => (Y i % C).toNat
  let f := fun i => Y i / C
  have rem (i) : (r i : ℤ) = Y i % C := Int.toNat_of_nonneg (Int.emod_nonneg _ hC.ne')
  have hY (i) : (r i : ℚ) + (a : ℚ)^4 * f i = (Y i : ℚ) := by
    have he : (r i : ℤ) + (a : ℤ)^4 * f i = Y i := by
      rw [rem]
      exact Int.emod_add_mul_ediv _ _
    exact_mod_cast he
  refine ⟨r, fun i => ?_, fun ℓ => ?_⟩
  · have h : (r i : ℤ) < (a : ℤ)^4 := by rw [rem]; exact Int.emod_lt_of_pos _ hC
    exact_mod_cast h
  · let w := f 3
    let u := fun i : Fin 3 => (a : ℤ)^2 * f i.castSucc - v i * ℓ * w^B
    have eq (i : Fin 3) :
        (r i.castSucc : ℚ) + (a : ℚ)^2 * u i +
          (v i : ℚ) * ((a : ℚ)^2 * ℓ * (w : ℚ)^B) = (Y i.castSucc : ℚ) := by
      rw [← hY]
      unfold u
      push_cast
      ring
    have eq3 : (r 3 : ℚ) + (a : ℚ)^4 * w - (s : ℚ) * X 0 = (X 3 : ℚ) := by
      rw [show w = f 3 from rfl, hY]
      simp [Y]
    refine ⟨u, w, ?_⟩
    funext i
    fin_cases i
    · exact eq 0
    · exact eq 1
    · exact eq 2
    · change (r 3 : ℚ) + (a : ℚ)^4 * w - (s : ℚ) *
        ((r (0 : Fin 3).castSucc : ℚ) + (a : ℚ)^2 * u 0 +
          (v 0 : ℚ) * ((a : ℚ)^2 * ℓ * (w : ℚ)^B)) = (X 3 : ℚ)
      rw [eq]
      exact eq3

end Hqq17.Shear

end

-- Rational.Shear.Specialization
section

/-!
Specialize only the parameter variables. A single bound on the degrees
exists by induction on the original polynomial before specialization.
For effectivity it suffices to apply fixed linear functionals to the
specializations, so the parameter type needs no coding or finiteness.
-/

namespace Hqq17.Shear

open MvPolynomial

abbrev Poly := MvPolynomial (Fin 4) ℤ

variable {ι : Type}

noncomputable def plug (b : ι → ℤ) : MvPolynomial (ι ⊕ Fin 4) ℤ →ₐ[ℤ] Poly :=
  bind₁ (Sum.elim (fun i => C (b i)) X)

theorem plug_eval (P : MvPolynomial (ι ⊕ Fin 4) ℤ) (b : ι → ℤ) (x : Fin 4 → ℤ) :
    eval x (plug b P) = eval (Sum.elim b x) P := by
  change aeval x (plug b P) = aeval (Sum.elim b x) P
  rw [plug, aeval_bind₁]
  congr 2
  funext i
  cases i <;> simp

theorem plug_aeval (P : MvPolynomial (ι ⊕ Fin 4) ℤ) (b : ι → ℤ) (x : Fin 4 → ℚ) :
    aeval x (plug b P) = aeval (Sum.elim (fun i => (b i : ℚ)) x) P := by
  rw [plug, aeval_bind₁]
  congr 2
  funext i
  cases i <;> simp

theorem uniform_degree (P : MvPolynomial (ι ⊕ Fin 4) ℤ) :
    ∃ D : ℕ, ∀ b : ι → ℤ, (plug b P).totalDegree ≤ D := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, fun b => ?_⟩
    rw [plug, bind₁_C_right, totalDegree_C]
  | add f g hf hg =>
    obtain ⟨m, hm⟩ := hf
    obtain ⟨n, hn⟩ := hg
    refine ⟨max m n, fun b => ?_⟩
    rw [map_add]
    exact (totalDegree_add _ _).trans (max_le_max (hm b) (hn b))
  | mul_X f i hf =>
    obtain ⟨m, hm⟩ := hf
    refine ⟨m + 1, fun b => ?_⟩
    rw [map_mul]
    apply (totalDegree_mul _ _).trans
    refine Nat.add_le_add (hm b) ?_
    cases i <;> simp only [plug, bind₁_X_right, Sum.elim_inl, Sum.elim_inr, totalDegree_C,
      totalDegree_X] <;> decide

/-- Parameter variables act by scalar multiplication. A remaining variable
can be absorbed into the fixed linear functional. -/
private theorem linear_primrec (P : MvPolynomial (ι ⊕ Fin 4) ℤ)
    (a : ℕ → ι → ℤ) (ha : ∀ i, Primrec (fun e => a e i)) :
    ∀ L : Poly →ₗ[ℤ] ℤ, Primrec (fun e => L (plug (a e) P)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    intro L
    simpa only [plug, bind₁_C_right] using
      (Primrec.const (L (C c)) : Primrec fun _ : ℕ => L (C c))
  | add f g hf hg =>
    intro L
    simp only [map_add]
    exact hqqE_prim_add.comp (hf L) (hg L)
  | mul_X f i hf =>
    intro L
    cases i with
    | inl i =>
      refine (hqqE_prim_mul.comp (ha i) (hf L)).of_eq fun e => ?_
      rw [map_mul, show plug (a e) (X (Sum.inl i)) = C (a e i) by
        rw [plug, bind₁_X_right]; rfl, mul_comm (plug (a e) f), ← smul_eq_C_mul, map_smul]
      rfl
    | inr i =>
      refine (hf (L.comp (LinearMap.mul ℤ Poly (X i)))).of_eq fun e => ?_
      rw [map_mul, show plug (a e) (X (Sum.inr i)) = X i by
        rw [plug, bind₁_X_right]; rfl, mul_comm (plug (a e) f)]
      rfl

theorem test_primrec (P : MvPolynomial (ι ⊕ Fin 4) ℤ)
    (a : ℕ → ι → ℤ) (ha : ∀ i, Primrec (fun e => a e i))
    (n : ℕ) (v : Fin 3 → ℤ) (s : ℤ) :
    Primrec (fun e => test (plug (a e) P) n v s) :=
  linear_primrec P a ha
    ((aeval (R := ℤ) (direction v s)).toLinearMap.comp (homogeneousComponent n))

theorem abs_primrec : Primrec (fun z : ℤ => z.natAbs) := by
  refine (Primrec.nat_add.comp hqqE_prim_pos hqqE_prim_neg).of_eq fun z => ?_
  omega

end Hqq17.Shear

end

-- Rational.Compilation.Table
section

/-! Encode an input, a menu choice, and a multiplier by specializing the
coefficients of one fixed family of polynomials. -/

namespace Hqq17.Compilation
open MvPolynomial Packing
noncomputable section

def digits (k : ℕ) : Fin 4 → ℕ :=
  ![k.unpair.1.unpair.1,k.unpair.1.unpair.2,k.unpair.2.unpair.1,k.unpair.2.unpair.2]

def bound (a : ℕ) : ℕ := Nat.pair (Nat.pair (a^4) (a^4)) (Nat.pair (a^4) (a^4))

theorem digits_complete {r : Fin 4 → ℕ} {a : ℕ} (hr : ∀ i, r i < a^4) :
    ∃ k < bound a, digits k = r := by
  have lt {x y u v : ℕ} (h : x < u) (h' : y < v) :
      Nat.pair x y < Nat.pair u v :=
    (Nat.pair_lt_pair_left _ h).trans (Nat.pair_lt_pair_right _ h')
  refine ⟨_,lt (lt (hr 0) (hr 1)) (lt (hr 2) (hr 3)),?_⟩
  funext i
  fin_cases i <;> simp [digits]

theorem digits_prim (i : Fin 4) : Primrec (fun k => digits k i) := by
  have hl := Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  have hr := Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)
  fin_cases i
  · exact Primrec.fst.comp hl
  · exact Primrec.snd.comp hl
  · exact Primrec.fst.comp hr
  · exact Primrec.snd.comp hr

theorem bound_prim : Primrec bound := by
  have hpow : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hp := hpow.comp (Primrec.id : Primrec (@id ℕ)) (Primrec.const 4)
  have hh := Primrec₂.natPair.comp hp hp
  exact Primrec₂.natPair.comp hh hh

variable {ι : Type}

abbrev Tag (ι : Type) := ι ⊕ Fin 4 ⊕ Fin 3 ⊕ Fin 3

def table (f : ι → ℤ) (v : Fin 3 → ℤ) (s : ℤ) (a : ℕ) (r : Fin 4 → ℕ) (ℓ : ℕ) :
    Tag ι → ℤ :=
  Sum.elim f (Sum.elim (fun i => r i) (Sum.elim v ![s,(a : ℤ),(ℓ : ℤ)]))

def input (f : ℕ → ι → ℤ) (v : ℕ → Fin 3 → ℤ) (s : ℕ → ℤ) (a : ℕ → ℕ) (d : Ticket) :
    Tag ι → ℤ :=
  table (f d.1.1) (v d.1.1) (s d.1.1) (a d.1.1) (digits d.1.2) (d.2+1)

theorem input_prim {f : ℕ → ι → ℤ} {v : ℕ → Fin 3 → ℤ} {s : ℕ → ℤ} {a : ℕ → ℕ}
    (hf : ∀ i, Primrec fun e => f e i) (hv : ∀ i, Primrec fun e => v e i)
    (hs : Primrec s) (ha : Primrec a) (i : Tag ι) :
    Primrec (fun d => input f v s a d i) := by
  have e : Primrec (fun d : Ticket => d.1.1) := Primrec.fst.comp Primrec.fst
  rcases i with i|i|i|i
  · exact (hf i).comp e
  · exact hqqE_prim_cast.comp ((digits_prim i).comp (Primrec.snd.comp Primrec.fst))
  · exact (hv i).comp e
  · fin_cases i
    · exact hs.comp e
    · exact hqqE_prim_cast.comp (ha.comp e)
    · exact hqqE_prim_cast.comp (Primrec.succ.comp Primrec.snd)

def tag (i : Tag ι) : RootPoly (Tag ι) := X (some (.inl i))

def row (B : ℕ) (i : Fin 3) : RootPoly (Tag ι) :=
  let a := tag (.inr (.inr (.inr 1)))
  let ℓ := tag (.inr (.inr (.inr 2)))
  let r := tag (.inr (.inl i.castSucc))
  let v := tag (.inr (.inr (.inl i)))
  r + a^2 * X (some (.inr i)) + v * (a^2 * ℓ * X none ^ B)

def last (B : ℕ) : RootPoly (Tag ι) :=
  tag (.inr (.inl 3)) + tag (.inr (.inr (.inr 1)))^4 * X none -
    tag (.inr (.inr (.inr 0))) * row B 0

def coords (B : ℕ) : Fin 4 → RootPoly (Tag ι) := ![row B 0,row B 1,row B 2,last B]

def relation (B : ℕ) (P : MvPolynomial (ι ⊕ Fin 4) ℤ) : RootPoly (Tag ι) :=
  bind₁ (Sum.elim (fun i => tag (.inl i)) (coords B)) P

variable (f : ι → ℤ) (v : Fin 3 → ℤ) (s : ℤ) (a B : ℕ) (r : Fin 4 → ℕ)
  (ℓ : ℕ) (u : Fin 3 → ℤ) (w : ℚ)

theorem coords_spec (i : Fin 4) :
    atRoot (coords B i) (rational (table f v s a r ℓ)) (integerTriple u) w =
      Shear.chart v s a B r ℓ u w i := by
  fin_cases i <;> simp [atRoot,coords,last,row,tag,extra,rational,table,integerTriple,Shear.chart]

theorem last_spec :
    atRoot (last B) (rational (table f v s a r ℓ)) (integerTriple u) w =
      Shear.chart v s a B r ℓ u w 3 :=
  coords_spec f v s a B r ℓ u w 3

theorem relation_spec (P : MvPolynomial (ι ⊕ Fin 4) ℤ) :
    atRoot (relation B P) (rational (table f v s a r ℓ)) (integerTriple u) w =
      aeval (Shear.chart v s a B r ℓ u w) (Shear.plug f P) := by
  rw [atRoot,relation,aeval_bind₁,Shear.plug_aeval]
  congr 2
  funext j
  rcases j with j|j
  · simp [tag,extra,rational,table]
  · exact coords_spec _ _ _ _ _ _ _ _ _ _

end
end Hqq17.Compilation

end

-- Rational.Shear.Nonzero
section

/-!
For every chart the specialized polynomial in w is nonzero. We evaluate
at the reciprocal of an integer greater than the absolute leading value,
using the same scaling lemma as HqqShearIntegrality.
-/

namespace Hqq17.Shear

open MvPolynomial

theorem chart_nonzero {P : MvPolynomial (Fin 4) ℤ} {v : Fin 3 → ℤ} {s : ℤ}
    {a B ℓ : ℕ} (ht : test P P.totalDegree v s ≠ 0) (ha : 0 < a)
    (hl : 0 < ℓ) (hB : 1 < B) (r : Fin 4 → ℕ) (u : Fin 3 → ℤ) :
    ∃ w : ℚ, aeval (chart v s a B r ℓ u w) P ≠ 0 := by
  let H := homogeneousComponent P.totalDegree P
  let L := (a : ℤ)^2 * ℓ
  let W := L • direction v s
  let A : ℤ := aeval W H
  have hA : A ≠ 0 := by
    unfold A W H
    rw [(homogeneousComponent_isHomogeneous _ P).aeval_smul, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ (show L ≠ 0 by unfold L; positivity)) ht
  let d : ℤ := (A.natAbs : ℤ) + 1
  have hd : 0 < d := by unfold d; positivity
  have hdq : (d : ℚ) ≠ 0 := by positivity
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ B from hB)
  rw [show B = k + 1 + 1 by omega]
  let U : Fin 4 → ℤ := fun i => center r s i + (a : ℤ)^2 * direction u s i
  let T : Fin 4 → ℤ := ![0, 0, 0, (a : ℤ)^4]
  let V := fun i => d^k * (d * U i + T i)
  let Y := fun i => d * V i + W i
  refine ⟨(d : ℚ)⁻¹, ?_⟩
  intro hz
  have hy (i : Fin 4) : (Y i : ℚ) = ((d^(k+1+1) : ℤ) : ℚ) *
      chart v s a (k+1+1) r ℓ u (d : ℚ)⁻¹ i := by
    fin_cases i <;>
      simp [Y, V, U, T, W, L, chart, center, direction, pow_succ] <;>
      field_simp <;> ring
  have hdY : d ∣ aeval Y H :=
    dvd_trans (dvd_pow_self d (Nat.succ_ne_zero _)) (scale P Y _ _ hy hz)
  have hc (F : MvPolynomial (Fin 4) ℤ) :
      Int.ModEq d (aeval Y F) (aeval W F) := by
    induction F using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg =>
      rw [map_add, map_add]
      exact hf.add hg
    | mul_X f i hf =>
      rw [map_mul, map_mul, aeval_X, aeval_X]
      apply hf.mul
      rw [Int.modEq_iff_dvd]
      exact ⟨-V i, by unfold Y; ring⟩
  have hdA : d ∣ A := (dvd_sub_left hdY).mp (hc H).dvd
  obtain ⟨m, hm⟩ := hdA
  have hdabs : d.natAbs ∣ A.natAbs := ⟨m.natAbs, by rw [hm, Int.natAbs_mul]⟩
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hA) hdabs
  unfold d at hle
  omega

end Hqq17.Shear

end

-- Rational.Shear.Grid
section

/-!
A single finite grid detects all nonzero leading forms of degree at most D.
The fourth coordinate is a multiple of (D+1)!, so it is divisible by every
possible first coordinate. Thus every grid point has the required form
(v₀, v₁, v₂, -s v₀) with an integer slope.
-/

namespace Hqq17.Shear

open MvPolynomial

def vector (x : Fin 4 → ℤ) : Fin 3 → ℤ := ![x 0, x 1, x 2]

def slope (x : Fin 4 → ℤ) : ℤ := -(x 3 / x 0)

private def axis (D : ℕ) (i : Fin 4) (k : ℕ) : ℤ :=
  if i = 3 then ((D + 1).factorial : ℤ) * k else (k : ℤ) + 1

private def box (D : ℕ) (i : Fin 4) : Finset ℤ :=
  (Finset.range (D + 1)).image (axis D i)

def grid (D : ℕ) : Finset (Fin 4 → ℤ) := Fintype.piFinset (box D)

private theorem card_box (D : ℕ) (i : Fin 4) : (box D i).card = D + 1 := by
  have hi : Function.Injective (axis D i) := by
    intro k l h
    unfold axis at h
    by_cases e : i = 3
    · rw [ite_eq_left e, ite_eq_left e] at h
      have hfac : ((D + 1).factorial : ℤ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
      exact_mod_cast mul_left_cancel₀ hfac h
    · simp [e] at h
      exact h
  rw [box, Finset.card_image_of_injective _ hi, Finset.card_range]

private theorem recover {D : ℕ} {x : Fin 4 → ℤ} (hx : ∀ i, x i ∈ box D i) :
    direction (vector x) (slope x) = x := by
  obtain ⟨k, hk, h0⟩ := Finset.mem_image.mp (hx 0)
  obtain ⟨l, _, h3⟩ := Finset.mem_image.mp (hx 3)
  have hd : k + 1 ∣ (D + 1).factorial :=
    Nat.dvd_factorial (Nat.succ_pos _) (Finset.mem_range.mp hk)
  have hd' : x 0 ∣ x 3 := by
    rw [← h0, ← h3]
    simp only [axis, show (0 : Fin 4) ≠ 3 by decide, ite_false, ite_true]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hd) _
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change - -(x 3 / x 0) * x 0 = x 3
    rw [neg_neg, Int.ediv_mul_cancel hd']

/-- This also detects nonzero constant polynomials (degree zero). -/
theorem grid_hits {P : MvPolynomial (Fin 4) ℤ} {D : ℕ}
    (hne : P ≠ 0) (hle : P.totalDegree ≤ D) :
    ∃ x ∈ grid D, test P P.totalDegree (vector x) (slope x) ≠ 0 := by
  let H := homogeneousComponent P.totalDegree P
  have hH : H ≠ 0 := by
    obtain ⟨d, hd, he⟩ := Finset.exists_mem_eq_sup P.support
      (MvPolynomial.support_nonempty.mpr hne) (fun d => d.sum fun _ e => e)
    apply MvPolynomial.support_nonempty.mp
    rw [show H = homogeneousComponent P.totalDegree P from rfl, support_homogeneousComponent]
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, he.symm⟩⟩
  by_contra! hz
  apply hH
  apply eq_zero_of_eval_zero_at_prod_finset H (box D)
  · intro i
    rw [card_box]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree H i).trans
      ((homogeneousComponent_isHomogeneous _ P).totalDegree_le.trans hle))
  · intro x hx
    have he := hz x (Fintype.mem_piFinset.mpr hx)
    rw [test, recover hx] at he
    exact he

end Hqq17.Shear

end

-- Rational.Shear.Select
section

/-!
Search by layers of homogeneous degree. At degree n only the fixed finite
grid is inspected. Each nonzero test overwrites the previous choice, so the
last nonempty layer is exactly the highest surviving degree. No computation
of the support of a variable polynomial is required.
-/

namespace Hqq17.Shear

open MvPolynomial

private def Effective (s : ℕ → ℤ) (v : ℕ → Fin 3 → ℤ) (B : ℕ → ℕ) : Prop :=
  Primrec s ∧ (∀ i, Primrec fun e => v e i) ∧ Primrec B

private theorem initial :
    Effective (fun _ => 0) (fun _ _ => 0) (fun _ => 2) :=
  ⟨Primrec.const _, fun _ => Primrec.const _, Primrec.const _⟩

variable {F : ℕ → Poly}

/-- The default is used if the current degree exceeds the actual degree.
A hit in the current top degree supplies a new certificate. -/
private theorem layer (n : ℕ) (T : Finset (Fin 4 → ℤ))
    (ht : ∀ x : Fin 4 → ℤ, Primrec fun e => test (F e) n (vector x) (slope x))
    {s : ℕ → ℤ} {v : ℕ → Fin 3 → ℤ} {B : ℕ → ℕ}
    (he : Effective s v B) :
    ∃ s' v' B', Effective s' v' B' ∧
      (∀ e, (F e).totalDegree < n → Good (F e) (v e) (s e) (B e) →
        Good (F e) (v' e) (s' e) (B' e)) ∧
      (∀ e, (F e).totalDegree = n →
        (∃ x ∈ T, test (F e) n (vector x) (slope x) ≠ 0) →
        Good (F e) (v' e) (s' e) (B' e)) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨s, v, B, he, fun _ _ h => h, ?_⟩
    simp
  | @insert x T _ ih =>
    obtain ⟨s₀, v₀, B₀, ⟨hs, hv, hB⟩, hlow, htop⟩ := ih
    let A := fun e => test (F e) n (vector x) (slope x)
    have hA : Primrec A := ht x
    have hz : PrimrecPred (fun e => A e = 0) :=
      Primrec.eq.comp hA (Primrec.const 0)
    refine ⟨fun e => if A e = 0 then s₀ e else slope x,
      fun e i => if A e = 0 then v₀ e i else vector x i,
      fun e => if A e = 0 then B₀ e else (A e).natAbs + 2,
      ⟨Primrec.ite hz hs (Primrec.const _), fun i => Primrec.ite hz (hv i) (Primrec.const _),
        Primrec.ite hz hB (Primrec.nat_add.comp (abs_primrec.comp hA) (Primrec.const 2))⟩,
      ?_, ?_⟩
    · intro e hd hg
      have hz' : A e = 0 := by
        unfold A test
        rw [homogeneousComponent_eq_zero n (F e) hd, map_zero]
      simpa only [hz', ite_true] using hlow e hd hg
    · intro e hd hh
      by_cases h : A e = 0
      · have hh' : ∃ y ∈ T, test (F e) n (vector y) (slope y) ≠ 0 := by
          obtain ⟨y, hy, hn⟩ := hh
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact (hn h).elim
          · exact ⟨y, hy, hn⟩
        simpa only [h, ite_true] using htop e hd hh'
      · simp only [h, ite_false, Good, hd]
        exact ⟨h, rfl⟩

private theorem layers (D : ℕ)
    (ht : ∀ n (x : Fin 4 → ℤ), Primrec fun e => test (F e) n (vector x) (slope x))
    (n : ℕ) :
    ∃ s v B, Effective s v B ∧ ∀ e, F e ≠ 0 → (F e).totalDegree ≤ D →
      (F e).totalDegree < n → Good (F e) (v e) (s e) (B e) := by
  induction n with
  | zero => exact ⟨_, _, _, initial, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨s, v, B, he, hg⟩ := ih
    obtain ⟨s', v', B', he', hlow, htop⟩ := layer n (grid D) (ht n) he
    refine ⟨s', v', B', he', ?_⟩
    intro e hn hD h
    rcases (Nat.le_of_lt_succ h).lt_or_eq with hd | hd
    · exact hlow e hd (hg e hn hD hd)
    · exact htop e hd (hd ▸ grid_hits hn hD)

theorem effective_choices {ι : Type} (P : MvPolynomial (ι ⊕ Fin 4) ℤ)
    (a : ℕ → ι → ℤ) (ha : ∀ i, Primrec (fun e => a e i)) :
    ∃ (s : ℕ → ℤ) (v : ℕ → Fin 3 → ℤ) (B : ℕ → ℕ),
      Primrec s ∧ (∀ i, Primrec fun e => v e i) ∧ Primrec B ∧
      ∀ e, plug (a e) P ≠ 0 → Good (plug (a e) P) (v e) (s e) (B e) := by
  obtain ⟨D, hD⟩ := uniform_degree P
  obtain ⟨s, v, B, ⟨hs, hv, hB⟩, h⟩ :=
    layers (F := fun e => plug (a e) P) D
      (fun n x => test_primrec P a ha n (vector x) (slope x)) (D + 1)
  exact ⟨s, v, B, hs, hv, hB, fun e hn => h e hn (hD _) (Nat.lt_succ_of_le (hD _))⟩

end Hqq17.Shear

end

-- Rational.Compilation.Source
section

/-!
Only one good multiplier per residue choice is needed for soundness.
In the forward direction the same menu choice must work for every
multiplier, even those that have undesired denominators.
-/

namespace Hqq17.Compilation
open MvPolynomial Shear
noncomputable section

def Reverse (D B : ℕ) : Prop :=
  ∀ (P : Poly) (v : Fin 3 → ℤ) (s : ℤ),
    P.totalDegree ≤ D → test P P.totalDegree v s ≠ 0 →
    ∀ r : Fin 4 → ℕ, ∃ ℓ : ℕ, 0 < ℓ ∧
      ∀ (u : Fin 3 → ℤ) (w : ℚ),
        let Y := chart v s (test P P.totalDegree v s).natAbs B r ℓ u w
        aeval Y P = 0 → ∃ Z : Fin 4 → ℤ, Y = fun i => (Z i : ℚ)

def mixedRoot (P : Poly) : Prop :=
  ∃ h x l : ℤ, ∃ t : ℕ, eval ![h,x,l,(t:ℤ)] P = 0

private theorem cast_eval (Q : Poly) (x : Fin 4 → ℤ) :
    aeval (fun i => (x i : ℚ)) Q = (eval x Q : ℚ) :=
  (eval₂_comp (algebraMap ℤ ℚ) x Q).symm

private theorem mixed_of_point {P : Poly} {Y : Fin 4 → ℚ}
    (he : aeval Y P = 0) (ht : -1 < Y 3)
    (hi : ∃ Z : Fin 4 → ℤ, Y = fun i => (Z i : ℚ)) : mixedRoot P := by
  obtain ⟨Z,rfl⟩ := hi
  change (-1 : ℚ) < (Z 3 : ℚ) at ht
  have hp : -1 < Z 3 := by exact_mod_cast ht
  have hz : ![Z 0,Z 1,Z 2,((Z 3).toNat : ℤ)] = Z := by
    funext i
    fin_cases i <;> simp [Int.toNat_of_nonneg (show 0 ≤ Z 3 by omega)]
  rw [cast_eval] at he
  refine ⟨Z 0,Z 1,Z 2,(Z 3).toNat,?_⟩
  rw [hz]
  exact_mod_cast he

private theorem zero_mixed {P : Poly} (h : P = 0) : mixedRoot P :=
  ⟨0,0,0,0,by rw [h,map_zero]⟩

variable {ι : Type} (P : MvPolynomial (ι ⊕ Fin 4) ℤ)
    (f : ι → ℤ) (v : Fin 3 → ℤ) (s : ℤ) {a B D : ℕ}

private theorem forward (hB : 1 < B) (ha : 0 < a)
    (ht : plug f P ≠ 0 → test (plug f P) (plug f P).totalDegree v s ≠ 0)
    (h : mixedRoot (plug f P)) :
    ∃ k < bound a, ∀ c : ℕ,
      let b := rational (table f v s a (digits k) (c+1))
      ∃ (u : Fin 3 → ℤ) (w : ℚ) (l : ℕ),
        HasRoot (relation B P) b (integerTriple u) w ∧
        atRoot (last B) b (integerTriple u) w = l := by
  by_cases hz : plug f P = 0
  · obtain ⟨k,hk,he⟩ := digits_complete (r := 0) (a := a) (fun _ => pow_pos ha 4)
    refine ⟨k,hk,fun c => ⟨0,0,0,⟨?_,fun hn => (hn rfl).elim⟩,?_⟩⟩
    · rw [relation_spec,hz,map_zero]
    · rw [last_spec,he]
      simp [chart,zero_pow (show B ≠ 0 by omega)]
  obtain ⟨h₀,h₁,h₂,l,he⟩ := h
  let X := ![h₀,h₁,h₂,(l:ℤ)]
  obtain ⟨r,hr,hf⟩ := chart_forward ha B v s X
  obtain ⟨k,hk,hkr⟩ := digits_complete hr
  refine ⟨k,hk,fun c => ?_⟩
  obtain ⟨u,w,hw⟩ := hf (c+1)
  refine ⟨u,w,l,⟨?_,fun _ => ?_⟩,?_⟩
  · rw [relation_spec,hkr,hw,cast_eval,show eval X (plug f P) = 0 from he,Int.cast_zero]
  · obtain ⟨z,hz'⟩ := chart_nonzero (ht hz) ha (Nat.succ_pos c) hB r u
    exact ⟨z,by rw [relation_spec,hkr]; exact hz'⟩
  · rw [last_spec,hkr,hw]
    simp [X]

private theorem backward (hr : Reverse D B) (hd : (plug f P).totalDegree ≤ D)
    (ht : plug f P ≠ 0 → test (plug f P) (plug f P).totalDegree v s ≠ 0 ∧
      a = (test (plug f P) (plug f P).totalDegree v s).natAbs)
    (k : ℕ) (h : ∀ c : ℕ,
      let b := rational (table f v s a (digits k) (c+1))
      ∃ (u : Fin 3 → ℤ) (w : ℚ), atRoot (relation B P) b (integerTriple u) w = 0 ∧
        -1 < atRoot (last B) b (integerTriple u) w) : mixedRoot (plug f P) := by
  by_cases hz : plug f P = 0
  · exact zero_mixed hz
  obtain ⟨hne,ha⟩ := ht hz
  subst a
  obtain ⟨ℓ,hℓ,hint⟩ := hr _ v s hd hne (digits k)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne'
  obtain ⟨u,w,he,hpos⟩ := h c
  rw [relation_spec] at he
  rw [last_spec] at hpos
  exact mixed_of_point he hpos (hint u w he)

theorem source (hrev : ∀ m, ∃ b, 1 < b ∧ Reverse m b)
    (g : ℕ → ι → ℤ) (hg : ∀ i, Primrec (fun e => g e i))
    (spec : ∀ e, Halts e ↔ ∃ h x l : ℤ, ∃ t : ℕ,
      eval (Sum.elim (g e) ![h,x,l,(t:ℤ)]) P = 0) : Nonempty (Source (Tag ι)) := by
  obtain ⟨D,hd⟩ := uniform_degree P
  obtain ⟨B,hB,hr⟩ := hrev D
  obtain ⟨s,v,c,hs,hv,hc,hgood⟩ := effective_choices P g hg
  let a := fun e => c e - 3 + 1
  have ha : Primrec a := Primrec.succ.comp (Primrec.nat_sub.comp hc (Primrec.const 3))
  have eq (e : ℕ) : Halts e ↔ mixedRoot (plug (g e) P) := by
    simp only [spec e,mixedRoot,plug_eval]
  refine ⟨⟨fun e => bound (a e),bound_prim.comp ha,input g v s a,
    input_prim hg hv hs ha,relation B P,last B,?_,?_⟩⟩
  · intro e he
    exact forward P (g e) (v e) (s e) hB (Nat.succ_pos (c e - 3))
      (fun hz => (hgood e hz).1) ((eq e).mp he)
  · rintro e ⟨k,_,h⟩
    apply (eq e).mpr
    refine backward P (g e) (v e) (s e) (a := a e) hr (hd _) ?_ k h
    intro hz
    obtain ⟨ht,hc'⟩ := hgood e hz
    have hp := Int.natAbs_pos.mpr ht
    exact ⟨ht,by dsimp only [a]; omega⟩

end
end Hqq17.Compilation

end

-- Rational.Shear.Perturb
section

/-!
If all coordinates have p-adic norm at most R and their changes have
norm strictly below εR, the change of a degree d integral polynomial
has norm strictly below εR^d. Bounding each monomial separately keeps
the actual total degree, even if the input polynomial has cancellations.
-/

namespace Hqq17.Shear

open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

theorem norm_pow (p : ℕ) [Fact p.Prime] (x : ℚ) (n : ℕ) :
    padicNorm p (x^n) = padicNorm p x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

private structure Close (p : ℕ) (ε R x y : ℚ) : Prop where
  pos : 0 < R
  left : padicNorm p x ≤ R
  right : padicNorm p y ≤ R
  diff : padicNorm p (x - y) < ε * R

namespace Close

variable {ε R T x y a b : ℚ}

private theorem mul (h : Close p ε R x y) (g : Close p ε T a b) :
    Close p ε (R*T) (x*a) (y*b) := by
  refine ⟨mul_pos h.pos g.pos, ?_, ?_, ?_⟩
  · rw [padicNorm.mul]
    exact mul_le_mul h.left g.left (padicNorm.nonneg _) h.pos.le
  · rw [padicNorm.mul]
    exact mul_le_mul h.right g.right (padicNorm.nonneg _) h.pos.le
  · rw [show x*a - y*b = (x-y)*a + (a-b)*y by ring]
    apply lt_of_le_of_lt padicNorm.nonarchimedean
    rw [padicNorm.mul, padicNorm.mul]
    apply max_lt
    · rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left g.left (padicNorm.nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right h.diff g.pos)
    · rw [mul_comm R, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_left h.right (padicNorm.nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right g.diff h.pos)

private theorem one (p : ℕ) (hε : 0 < ε) : Close p ε 1 1 1 := by
  constructor <;> simp [hε]

private theorem pow (h : Close p ε R x y) (hε : 0 < ε) (n : ℕ) :
    Close p ε (R^n) (x^n) (y^n) := by
  induction n with
  | zero => simpa only [pow_zero] using one p hε
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul h

private theorem prod {α : Type} {f g t : α → ℚ} (hε : 0 < ε)
    (h : ∀ i, Close p ε (t i) (f i) (g i)) (S : Finset α) :
    Close p ε (∏ i ∈ S, t i) (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one p hε
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

end Close

theorem perturb (P : MvPolynomial (Fin 4) ℤ) {ε R : ℚ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hR : 1 ≤ R) {x y : Fin 4 → ℚ}
    (hy : ∀ i, padicNorm p (y i) ≤ R)
    (hxy : ∀ i, padicNorm p (x i - y i) < ε * R) :
    padicNorm p (aeval x P - aeval y P) < ε * R ^ P.totalDegree := by
  have hpos : 0 < R := zero_lt_one.trans_le hR
  have h (i) : Close p ε R (x i) (y i) := by
    refine ⟨hpos, ?_, hy i, hxy i⟩
    rw [← sub_add_cancel (x i) (y i)]
    apply padicNorm.nonarchimedean.trans
    exact max_le ((hxy i).le.trans (mul_le_of_le_one_left hpos.le hε1)) (hy i)
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, ← Finset.sum_sub_distrib]
  refine padicNorm.sum_lt' ?_ (by positivity)
  intro d hd
  have hc := Close.prod hε (fun i => (h i).pow hε (d i)) d.support
  rw [Finset.prod_pow_eq_pow_sum] at hc
  have hdeg : (∑ i ∈ d.support, d i) ≤ P.totalDegree := le_totalDegree hd
  rw [← mul_sub, padicNorm.mul]
  have hu : padicNorm p ((algebraMap ℤ ℚ) (P.coeff d)) ≤ 1 := padicNorm.of_int _
  exact (mul_le_of_le_one_left (padicNorm.nonneg _) hu).trans_lt
    (hc.diff.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hdeg) hε.le))

end Hqq17.Shear

end

-- Rational.Shear.Avoid
section

/-!
For each prime of a, two distinct powers of the restriction polynomial can
tie in valuation at only one integer value of vₚ(Z). Exclude its residue
modulo B after subtracting 2vₚ(a). Fewer than B ordered pairs occur.
The product of the resulting prime powers realizes all choices at once.
-/

namespace Hqq17.Shear

private theorem avoid_residues (q : Polynomial ℤ) {B : ℕ}
    (hB : q.support.card ^ 2 < B) (p a : ℕ) :
    ∃ b : ℕ, b < B ∧ ∀ m : ℤ, ∀ i ∈ q.support, ∀ j ∈ q.support, i ≠ j →
      let z := 2 * padicValRat p a + b + (B : ℤ) * m
      padicValRat p (q.coeff i) + i * z ≠ padicValRat p (q.coeff j) + j * z := by
  let h := 2 * padicValRat p a
  let t := fun i => padicValRat p (q.coeff i)
  let bad := fun ij : ℕ × ℕ =>
    ((((t ij.2 - t ij.1) / ((ij.1 : ℤ) - ij.2)) - h) % (B : ℤ)).toNat
  have hcard : ((q.support ×ˢ q.support).image bad).card < (Finset.range B).card := by
    apply lt_of_le_of_lt Finset.card_image_le
    rw [Finset.card_product, Finset.card_range, ← sq]
    exact hB
  obtain ⟨b, hb, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hb' := Finset.mem_range.mp hb
  refine ⟨b, hb', ?_⟩
  intro m i hi j hj hne z he
  have hij : (i : ℤ) - j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have ee : t j - t i = ((i : ℤ) - j) * z := by
    unfold t
    linear_combination -he
  apply hn
  refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, ?_⟩
  change (((t j - t i) / ((i : ℤ) - j) - h) % (B : ℤ)).toNat = b
  rw [ee, Int.mul_ediv_cancel_left _ hij, show z - h = b + (B : ℤ) * m by
    unfold z h; ring, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega),
    Int.toNat_natCast]

/-- The multiplier is supported on the primes of a. Its valuation at
every prime lies in [0,B), and its residue separates all terms at p ∣ a. -/
theorem multiplier (q : Polynomial ℤ) {B a : ℕ}
    (hB : q.support.card ^ 2 < B) (ha : 0 < a) :
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ p : ℕ, p.Prime →
      padicValRat p ℓ < (B : ℤ) ∧
      (¬ p ∣ a → padicValRat p ℓ = 0) ∧
      (p ∣ a → ∀ m : ℤ, ∀ i ∈ q.support, ∀ j ∈ q.support, i ≠ j →
        let z := 2 * padicValRat p a + padicValRat p ℓ + (B : ℤ) * m
        padicValRat p (q.coeff i) + i * z ≠ padicValRat p (q.coeff j) + j * z) := by
  choose b hb havoid using fun p => avoid_residues q hB p a
  let ℓ := ∏ p ∈ a.primeFactors, p ^ b p
  have hpw (p) (hp : p ∈ a.primeFactors) : 0 < p ^ b p :=
    pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
  refine ⟨ℓ, Finset.prod_pos hpw, ?_⟩
  intro p hp
  have hval : padicValRat p ℓ = if p ∣ a then (b p : ℤ) else 0 := by
    rw [padicValRat.of_nat, ← Nat.factorization_def ℓ hp]
    unfold ℓ
    rw [Nat.factorization_prod_apply (fun x hx => (hpw x hx).ne')]
    have outside (x) (hx : x ∈ a.primeFactors) (hne : x ≠ p) :
        (x ^ b x).factorization p = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hd
      exact hne ((Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp hx).1).mp
        (hp.dvd_of_dvd_pow hd)).symm
    split_ifs with hd
    · rw [Finset.sum_eq_single_of_mem p (Nat.mem_primeFactors.mpr ⟨hp, hd, ha.ne'⟩) outside,
        Nat.factorization_pow_self hp]
    · rw [Finset.sum_eq_zero (fun x hx => outside x hx (by
        intro e
        subst x
        exact hd (Nat.mem_primeFactors.mp hx).2.1)), Nat.cast_zero]
  rw [hval]
  have hbp := hb p
  by_cases hd : p ∣ a
  · rw [ite_eq_left hd]
    exact ⟨by omega, fun h => (h hd).elim, fun _ => havoid p⟩
  · rw [ite_eq_right hd]
    exact ⟨by omega, fun _ => rfl, fun h => (hd h).elim⟩

end Hqq17.Shear

end

-- Rational.Shear.Dominant
section

/-!
Evaluate the restriction polynomial at Z = a² ℓ w^B. When |Z|ₚ > 1,
the leading term dominates at primes away from a. At primes dividing a,
the multiplier chosen by the residue argument gives a unique largest
term, which need not be the leading term.
-/

namespace Hqq17.Shear

variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_abs (p : ℕ) (z : ℤ) :
    padicNorm p z = padicNorm p z.natAbs := by
  rcases Int.natAbs_eq z with h | h
  · have he := congrArg (Int.cast : ℤ → ℚ) h
    rw [Int.cast_natCast] at he
    exact congrArg (padicNorm p) he
  · have he := congrArg (Int.cast : ℤ → ℚ) h
    rw [Int.cast_neg, Int.cast_natCast] at he
    rw [he, padicNorm.neg]

private theorem norm_sum_of_max {I : Finset ℕ} {f : ℕ → ℚ} {i : ℕ} (hi : i ∈ I)
    (hpos : 0 < padicNorm p (f i))
    (h : ∀ j ∈ I, j ≠ i → padicNorm p (f j) < padicNorm p (f i)) :
    padicNorm p (∑ j ∈ I, f j) = padicNorm p (f i) := by
  have hlt : padicNorm p (∑ j ∈ I.erase i, f j) < padicNorm p (f i) := by
    refine padicNorm.sum_lt' ?_ hpos
    intro j hj
    obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
    exact h j hj' hne
  rw [← Finset.sum_erase_add _ f hi, padicNorm.add_eq_max_of_ne hlt.ne, max_eq_right hlt.le]

private theorem norm_lower {q : Polynomial ℤ} (hq : q ≠ 0) {z : ℚ}
    (hz : 1 < padicNorm p z)
    (hsep : p ∣ q.leadingCoeff.natAbs →
      ∀ i ∈ q.support, ∀ j ∈ q.support, i ≠ j →
        padicValRat p (q.coeff i) + i * padicValRat p z ≠
        padicValRat p (q.coeff j) + j * padicValRat p z) :
    padicNorm p q.leadingCoeff.natAbs * padicNorm p z ^ q.natDegree ≤
      padicNorm p (Polynomial.aeval z q) := by
  let f := fun i => (q.coeff i : ℚ) * z^i
  have hz0 : z ≠ 0 := by intro e; norm_num [e] at hz
  have hc (i) (hi : i ∈ q.support) : (q.coeff i : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Polynomial.mem_support_iff.mp hi)
  have hf (i) (hi : i ∈ q.support) : f i ≠ 0 := mul_ne_zero (hc i hi) (pow_ne_zero _ hz0)
  have hn (i) (hi : i ∈ q.support) : 0 < padicNorm p (f i) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.ne_zero (hf i hi)).symm
  have hd := Polynomial.natDegree_mem_support_of_ne_zero hq
  have ht : padicNorm p (f q.natDegree) =
      padicNorm p q.leadingCoeff.natAbs * padicNorm p z ^ q.natDegree := by
    unfold f
    rw [padicNorm.mul, norm_pow, norm_abs]
    rfl
  rw [← ht]
  change padicNorm p (f q.natDegree) ≤ padicNorm p (∑ j ∈ q.support, f j)
  by_cases hpa : p ∣ q.leadingCoeff.natAbs
  · obtain ⟨i, hi, hmax⟩ := q.support.exists_max_image (fun i => padicNorm p (f i)) ⟨_, hd⟩
    suffices ∀ j ∈ q.support, j ≠ i → padicNorm p (f j) < padicNorm p (f i) by
      rw [norm_sum_of_max hi (hn i hi) this]
      exact hmax _ hd
    intro j hj hne
    refine lt_of_le_of_ne (hmax j hj) ?_
    intro he
    rw [padicNorm.eq_zpow_of_ne_zero (hf j hj), padicNorm.eq_zpow_of_ne_zero (hf i hi)] at he
    have hp1 : 1 < (p : ℚ) := by exact_mod_cast hp.out.one_lt
    have he' := neg_inj.mp ((zpow_right_inj₀ (zero_lt_one.trans hp1) hp1.ne').mp he)
    unfold f at he'
    rw [padicValRat.mul (hc j hj) (pow_ne_zero _ hz0), padicValRat.pow,
      padicValRat.mul (hc i hi) (pow_ne_zero _ hz0), padicValRat.pow] at he'
    exact hsep hpa j hj i hi hne he'
  · apply le_of_eq
    symm
    apply norm_sum_of_max hd (hn _ hd)
    intro j hj hne
    have hj' : j < q.natDegree :=
      lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.mp
        (Polynomial.supp_subset_range_natDegree_succ hj))) hne
    rw [ht, (padicNorm.nat_eq_one_iff _).mpr hpa, one_mul]
    unfold f
    rw [padicNorm.mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (padicNorm.nonneg _) _)
      (padicNorm.of_int _)).trans_lt (pow_lt_pow_right₀ hz hj')

theorem dominant (q : Polynomial ℤ) (hq : q ≠ 0) {B : ℕ}
    (hB : q.support.card ^ 2 < B) :
    let a := q.leadingCoeff.natAbs
    ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ p : ℕ, p.Prime →
      padicValRat p ℓ < (B : ℤ) ∧ (¬ p ∣ a → padicValRat p ℓ = 0) ∧
      ∀ w : ℚ, let z := (a : ℚ)^2 * ℓ * w^B
               1 < padicNorm p z →
               padicNorm p a * padicNorm p z ^ q.natDegree ≤
                 padicNorm p (Polynomial.aeval z q) := by
  intro a
  have ha : 0 < a := Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hq)
  obtain ⟨ℓ, hℓ, h⟩ := multiplier q hB ha
  refine ⟨ℓ, hℓ, ?_⟩
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hval, hunit, hsep⟩ := h p hp
  refine ⟨hval, hunit, ?_⟩
  intro w z hz
  apply norm_lower hq hz
  intro hpa
  have hw : w ^ B ≠ 0 := by
    intro e
    norm_num [z, e] at hz
  have he : padicValRat p z =
      2 * padicValRat p a + padicValRat p ℓ + (B : ℤ) * padicValRat p w := by
    unfold z
    rw [padicValRat.mul (by positivity) hw, padicValRat.mul (by positivity) (by positivity),
      padicValRat.pow, padicValRat.pow, Nat.cast_ofNat]
  rw [he]
  exact hsep hpa (padicValRat p w)

end Hqq17.Shear

end

-- Rational.Shear.Local
section

/-!
Local chart estimates. The variable Z denotes a² ℓ w^B.  For |Z|ₚ ≤ 1,
a⁴w is integral.  For |Z|ₚ > 1 it has norm strictly less than |a|ₚ |Z|ₚ.
The additional stride a² in the first three coordinates then makes every
perturbation strictly smaller than this threshold.
-/

namespace Hqq17.Shear

open MvPolynomial

variable {p : ℕ} [hp : Fact p.Prime]

private theorem norm_le_one {x : ℚ} :
    padicNorm p x ≤ 1 ↔ 0 ≤ padicValRat p x := by
  by_cases hx : x = 0
  · simp [hx]
  have hp1 : 1 < (p : ℚ) := by exact_mod_cast hp.out.one_lt
  rw [padicNorm.eq_zpow_of_ne_zero hx, ← zpow_zero (p : ℚ),
    zpow_le_zpow_iff_right₀ hp1, neg_nonpos]

/-- The key integer estimate. At a unit prime we use b = 0. With h > 0,
m ≤ 3h is immediate in the second implication, and if m > 3h then
(B-1)m ≥ m + B - 2 absorbs the possible loss b. -/
private theorem exponents {B b h m : ℤ} (hB : 2 ≤ B) (hb : b < B)
    (hh : 0 ≤ h) (hu : h = 0 → b = 0) :
    (0 ≤ 2*h + b - B*m → 0 ≤ 4*h - m) ∧
    (2*h + b - B*m < 0 → h + (2*h + b - B*m) < 4*h - m) := by
  have large : 3*h < m → b < h + (B - 1)*m := by
    intro hm
    have he := mul_nonneg (show 0 ≤ B - 2 by omega) (show 0 ≤ m - 1 by omega)
    by_cases hz : h = 0
    · have := hu hz
      nlinarith
    · have hh1 : 1 ≤ h := by omega
      nlinarith
  constructor
  · intro he
    by_contra! hn
    have h := large (by omega)
    linarith
  · intro he
    rcases le_or_gt m (3*h) with hm | hm
    · omega
    · have h := large hm
      linarith

private theorem size {a B ℓ : ℕ} (ha : 0 < a) (hl : 0 < ℓ) (hB : 1 < B)
    (hb : padicValRat p ℓ < (B : ℤ)) (hu : ¬ p ∣ a → padicValRat p ℓ = 0)
    (w : ℚ) :
    let z := (a : ℚ)^2 * ℓ * w^B
    (padicNorm p z ≤ 1 → padicNorm p ((a : ℚ)^4*w) ≤ 1) ∧
    (1 < padicNorm p z → padicNorm p ((a : ℚ)^4*w) < padicNorm p a * padicNorm p z) := by
  intro z
  by_cases hw : w = 0
  · norm_num [z, hw, zero_pow (show B ≠ 0 by omega)]
  have hz : z ≠ 0 := by unfold z; positivity
  have hap : (a : ℚ) ≠ 0 := by positivity
  have hp1 : 1 < (p : ℚ) := by exact_mod_cast hp.out.one_lt
  have unit (e : padicValRat p a = 0) : padicValRat p ℓ = 0 := by
    apply hu
    intro hd
    have hd' := one_le_multiplicity_of_dvd ha.ne' hd
    rw [padicValRat.of_nat] at e
    omega
  have he := exponents (m := -padicValRat p w) (by omega : (2 : ℤ) ≤ B)
    hb (zero_le_padicValRat_of_nat a) unit
  have val : padicValRat p z = 2 * padicValRat p a + padicValRat p ℓ -
      (B : ℤ) * (-padicValRat p w) := by
    unfold z
    rw [padicValRat.mul (by positivity) (by positivity), padicValRat.mul (by positivity)
      (by positivity), padicValRat.pow, padicValRat.pow, Nat.cast_ofNat]
    ring
  have corr : padicValRat p ((a : ℚ)^4*w) = 4 * padicValRat p a - -padicValRat p w := by
    rw [padicValRat.mul (by positivity) hw, padicValRat.pow, Nat.cast_ofNat, sub_neg_eq_add]
  constructor
  · rw [norm_le_one, norm_le_one, val, corr]
    exact he.1
  · intro h
    have hv : padicValRat p z < 0 := lt_of_not_ge (fun e => h.not_ge (norm_le_one.mpr e))
    rw [val] at hv
    rw [← padicNorm.mul, padicNorm.eq_zpow_of_ne_zero (by positivity : (a : ℚ)^4*w ≠ 0),
      padicNorm.eq_zpow_of_ne_zero (mul_ne_zero hap hz), zpow_lt_zpow_iff_right₀ hp1,
      neg_lt_neg_iff, padicValRat.mul hap hz, corr, val]
    exact he.2 hv

private theorem line_bound (v : Fin 3 → ℤ) (s : ℤ) (r : Fin 4 → ℕ) (z R : ℚ)
    (hR : 1 ≤ R) (hz : padicNorm p z ≤ R) (i : Fin 4) :
    padicNorm p (linePoint v s r z i) ≤ R := by
  apply padicNorm.nonarchimedean.trans
  rw [padicNorm.mul]
  exact max_le ((padicNorm.of_int _).trans hR)
    ((mul_le_of_le_one_left (padicNorm.nonneg _) (padicNorm.of_int _)).trans hz)

private theorem difference (v : Fin 3 → ℤ) (s : ℤ) (a B : ℕ) (r : Fin 4 → ℕ)
    (ℓ : ℕ) (u : Fin 3 → ℤ) (w : ℚ) (i : Fin 4) :
    let z := (a : ℚ)^2 * ℓ * w^B
    padicNorm p (chart v s a B r ℓ u w i - linePoint v s r z i) ≤
      max (padicNorm p a ^ 2) (padicNorm p ((a : ℚ)^4 * w)) := by
  intro z
  let E : Fin 4 → ℚ := ![0, 0, 0, (a : ℚ)^4*w]
  have he : chart v s a B r ℓ u w i - linePoint v s r z i =
      (direction u s i : ℚ) * (a : ℚ)^2 + E i := by
    fin_cases i <;> simp [z, chart, linePoint, center, direction, E] <;> ring
  rw [he]
  apply padicNorm.nonarchimedean.trans
  apply max_le_max
  · rw [padicNorm.mul, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg (padicNorm.nonneg _) _) (padicNorm.of_int _)
  · have h := padicNorm.nonneg (p := p) ((a : ℚ)^4*w)
    fin_cases i <;> simp [E, -padicNorm.mul, h]

theorem local_integral {P : MvPolynomial (Fin 4) ℤ} {v : Fin 3 → ℤ} {s : ℤ}
    {a B ℓ : ℕ} {r : Fin 4 → ℕ} {u : Fin 3 → ℤ} {w : ℚ}
    (ha : 0 < a) (hl : 0 < ℓ) (hB : 1 < B)
    (hb : padicValRat p ℓ < (B : ℤ)) (hu : ¬ p ∣ a → padicValRat p ℓ = 0)
    (hlower : let z := (a : ℚ)^2 * ℓ * w^B
              1 < padicNorm p z → padicNorm p a * padicNorm p z ^ P.totalDegree ≤
                padicNorm p (aeval (linePoint v s r z) P))
    (hz : aeval (chart v s a B r ℓ u w) P = 0) :
    ∀ i, padicNorm p (chart v s a B r ℓ u w i) ≤ 1 := by
  let z := (a : ℚ)^2 * ℓ * w^B
  have hsize := size ha hl hB hb hu w
  have han := padicNorm.nonneg (p := p) (a : ℚ)
  have hap : 0 < padicNorm p a :=
    lt_of_le_of_ne han (padicNorm.ne_zero (by positivity : (a : ℚ) ≠ 0)).symm
  have ha1 := padicNorm.of_nat (p := p) a
  have ha2 : padicNorm p a ^ 2 ≤ padicNorm p a := by
    rw [sq]
    exact mul_le_of_le_one_left han ha1
  rcases le_or_gt (padicNorm p z) 1 with he | he
  · intro i
    rw [← sub_add_cancel (chart v s a B r ℓ u w i) (linePoint v s r z i)]
    exact padicNorm.nonarchimedean.trans (max_le
      ((difference v s a B r ℓ u w i).trans (max_le (ha2.trans ha1) (hsize.1 he)))
      (line_bound v s r z 1 le_rfl he i))
  · have he' := perturb P hap ha1 he.le (x := chart v s a B r ℓ u w)
      (line_bound v s r z _ he.le le_rfl) (fun i =>
        (difference v s a B r ℓ u w i).trans_lt (max_lt
          (ha2.trans_lt (lt_mul_of_one_lt_right hap he)) (hsize.2 he)))
    rw [hz, zero_sub, padicNorm.neg] at he'
    exact ((hlower he).not_gt he').elim

end Hqq17.Shear

end

-- Rational.Shear.Restriction
section

/-!
Restrict P to an integral affine line. The top coefficient is the top
homogeneous part evaluated on the direction, independently of the center.
The degree estimates below allow zero coordinates of the direction.
-/

namespace Hqq17.Shear

open Polynomial

private theorem linear_power (c v : ℤ) (k : ℕ) :
    let f := C c + C v * X
    (f^k).natDegree ≤ k ∧ (f^k).coeff k = v^k := by
  let f := C c + C v * X
  have hd : f.natDegree ≤ 1 := by
    rw [show f = C c + C v * X from rfl, natDegree_C_add]
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hc : f.coeff 1 = v := by
    unfold f
    rw [coeff_add, coeff_C, coeff_C_mul, coeff_X]
    simp
  change (f^k).natDegree ≤ k ∧ (f^k).coeff k = v^k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add ih.1 hd),
      by rw [coeff_mul_add_eq_of_natDegree_le ih.1 hd, ih.2, hc]⟩

private theorem linear_product (c v : Fin 4 → ℤ) (m : Fin 4 →₀ ℕ) (S : Finset (Fin 4)) :
    let f := ∏ i ∈ S, (C (c i) + C (v i) * X) ^ m i
    f.natDegree ≤ ∑ i ∈ S, m i ∧ f.coeff (∑ i ∈ S, m i) = ∏ i ∈ S, v i ^ m i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have h := linear_power (c i) (v i) (m i)
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ⟨natDegree_mul_le.trans (Nat.add_le_add h.1 ih.1),
      by rw [coeff_mul_add_eq_of_natDegree_le h.1 ih.1, h.2, ih.2]⟩

private theorem line_top (P : MvPolynomial (Fin 4) ℤ) (c v : Fin 4 → ℤ) :
    let q := MvPolynomial.aeval (fun i => C (c i) + C (v i) * X) P
    q.natDegree ≤ P.totalDegree ∧ q.coeff P.totalDegree =
      MvPolynomial.aeval v (MvPolynomial.homogeneousComponent P.totalDegree P) := by
  let f := fun m : Fin 4 →₀ ℕ => ∏ i ∈ m.support, (C (c i) + C (v i) * X) ^ m i
  have h (m : Fin 4 →₀ ℕ) :
      (f m).natDegree ≤ m.degree ∧
      (f m).coeff m.degree = ∏ i ∈ m.support, v i ^ m i :=
    linear_product c v m m.support
  change (∑ m ∈ P.support, C (P.coeff m) * f m).natDegree ≤ P.totalDegree ∧
    (∑ m ∈ P.support, C (P.coeff m) * f m).coeff P.totalDegree =
      MvPolynomial.aeval v (MvPolynomial.homogeneousComponent P.totalDegree P)
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro m hm
    exact (natDegree_C_mul_le _ _).trans ((h m).1.trans (MvPolynomial.le_totalDegree hm))
  · rw [finsetSum_coeff, MvPolynomial.homogeneousComponent_apply, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro m hm
    rw [coeff_C_mul, MvPolynomial.aeval_monomial]
    split_ifs with he
    · rw [← he, (h m).2]
      rfl
    · have hl : m.degree < P.totalDegree := lt_of_le_of_ne (MvPolynomial.le_totalDegree hm) he
      rw [coeff_eq_zero_of_natDegree_lt ((h m).1.trans_lt hl), mul_zero]

theorem restrict_line {P : MvPolynomial (Fin 4) ℤ} {v : Fin 3 → ℤ} {s : ℤ}
    (ht : test P P.totalDegree v s ≠ 0) (r : Fin 4 → ℕ) :
    ∃ q : Polynomial ℤ, q.natDegree = P.totalDegree ∧
      q.leadingCoeff = test P P.totalDegree v s ∧
      ∀ z : ℚ, Polynomial.aeval z q = MvPolynomial.aeval (linePoint v s r z) P := by
  let f := fun i => C (center r s i) + C (direction v s i) * X
  let q := MvPolynomial.aeval f P
  obtain ⟨hd, hc⟩ := line_top P (center r s) (direction v s)
  change q.coeff P.totalDegree = test P P.totalDegree v s at hc
  have he : q.natDegree = P.totalDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero hd (hc.symm ▸ ht)
  refine ⟨q, he, by rw [leadingCoeff, he, hc], ?_⟩
  intro z
  unfold q
  rw [MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  simp [f, linePoint]

end Hqq17.Shear

end

-- Rational.Shear.Reverse
section

/-!
Fixed-exponent reverse implication. The exponent is independent of all
specialized coefficients. Once the residues are fixed, a single multiplier
works for every integer triple and rational value of w.
-/

namespace Hqq17.Shear

open MvPolynomial

private theorem integer_of_local (x : ℚ) (h : ∀ p : ℕ, p.Prime → padicNorm p x ≤ 1) :
    x = (x.num : ℚ) := by
  have hd : x.den = 1 := by
    by_contra hn
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
    let _ : Fact p.Prime := ⟨hp⟩
    have hnum : ¬ p ∣ x.num.natAbs := fun e =>
      (Nat.not_coprime_of_dvd_of_dvd hp.one_lt e hd) x.reduced
    have h1 : padicNorm p x.num = 1 := by
      rw [norm_abs, (padicNorm.nat_eq_one_iff _).mpr hnum]
    have hlt := (padicNorm.nat_lt_one_iff (p := p) _).mpr hd
    have hle := mul_le_of_le_one_left (padicNorm.nonneg (p := p) (x.den : ℚ)) (h p hp)
    rw [← padicNorm.mul, Rat.mul_den_eq_num, h1] at hle
    exact hlt.not_ge hle
  simpa [hd] using x.num_div_den.symm

/-- A uniform exponent suffices for all four-variable polynomials of
total degree at most D. The restriction has at most D + 1 monomials. -/
theorem chart_reverse :
    ∀ D : ℕ, ∃ B : ℕ, 1 < B ∧
      ∀ (P : Poly) (v : Fin 3 → ℤ) (s : ℤ),
        P.totalDegree ≤ D → test P P.totalDegree v s ≠ 0 →
        ∀ r : Fin 4 → ℕ, ∃ ℓ : ℕ, 0 < ℓ ∧
          ∀ (u : Fin 3 → ℤ) (w : ℚ),
            let Y := chart v s (test P P.totalDegree v s).natAbs B r ℓ u w
            aeval Y P = 0 → ∃ Z : Fin 4 → ℤ, Y = fun i => (Z i : ℚ) := by
  intro D
  let B := (D + 2)^2
  have hB : 1 < B := one_lt_pow₀ (by omega : 1 < D + 2) (by decide : (2 : ℕ) ≠ 0)
  refine ⟨B, hB, ?_⟩
  intro P v s hd ht r
  obtain ⟨q, hdeg, hlc, heval⟩ := restrict_line ht r
  have hq : q ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (hlc.symm ▸ ht)
  have hcard : q.support.card ^ 2 < B := by
    apply Nat.pow_lt_pow_left _ (by decide)
    exact (Polynomial.card_supp_le_succ_natDegree q).trans_lt (by omega)
  obtain ⟨ℓ, hl, hm⟩ := dominant q hq hcard
  rw [hlc, hdeg] at hm
  refine ⟨ℓ, hl, ?_⟩
  intro u w Y hz
  refine ⟨fun i => (Y i).num, ?_⟩
  funext i
  apply integer_of_local
  intro p hp
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨hb, hu, hn⟩ := hm p hp
  have hlow := hn w
  simp only [heval] at hlow
  exact local_integral (Int.natAbs_pos.mpr ht) hl hB hb hu hlow hz i

end Hqq17.Shear

end

-- Rational.Packing.Fiber
section

/-! A single root of a nonzero polynomial in one coordinate is algebraic
uniformly. It suffices that every individual nonzero root comes from a
nonzero specialization. No common choice of degree or coefficient is needed. -/

namespace Hqq17.Packing

open MvPolynomial Filter

variable {σ T E : Type} [Field E]

private theorem root_fiber (x : σ → E) (y z : E) (P : MvPolynomial (Option σ) ℤ)
    (hy : aeval (extra x y) P = 0) (hz : aeval (extra x z) P ≠ 0) :
    IsAlgebraic (base x) y := by
  let u : σ → base x := fun i => ⟨x i, X i, aeval_X _ _⟩
  let v := extra (fun i => Polynomial.C (u i)) Polynomial.X
  have he (t : E) : Polynomial.aeval t (aeval v P) = aeval (extra x t) P := by
    clear hy hz
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
    | mul_X p j hp =>
      rw [map_mul,map_mul,hp,map_mul,aeval_X,aeval_X]
      cases j with
      | none => rw [show v none = Polynomial.X from rfl,Polynomial.aeval_X]; rfl
      | some i =>
        rw [show v (some i) = Polynomial.C (u i) from rfl, Polynomial.aeval_C]
        rfl
  refine ⟨aeval v P,?_,(he y).trans hy⟩
  exact fun h => hz ((he z).symm.trans (by rw [h,map_zero]))

theorem Algebraic.fiber {x : T → σ → ℚ} {y : T → ℚ} (P : MvPolynomial (Option σ) ℤ)
    (hy : ∀ t, aeval (extra (x t) (y t)) P = 0)
    (hn : ∀ t, y t ≠ 0 → ∃ z : ℚ, aeval (extra (x t) z) P ≠ 0) :
    Algebraic x y := by
  classical
  choose! z hz using hn
  intro l
  by_cases h : (↑y : UQ l) = 0
  · rw [h]
    exact isAlgebraic_zero
  have he (u : T → ℚ) :
      (↑(fun t => aeval (extra (x t) (u t)) P) : UQ l) =
        aeval (extra (values l x) (↑u : UQ l)) P := by
    rw [transfer l (fun t => extra (x t) (u t))]
    congr 2
    funext i
    cases i <;> rfl
  refine root_fiber _ _ (↑z : UQ l) P ?_ ?_
  · rw [← he,show (fun t => aeval (extra (x t) (y t)) P) = 0 from funext hy]
    rfl
  · rw [← he]
    intro h0
    have hv : ∀ᶠ t in (l : Filter T), aeval (extra (x t) (z t)) P = 0 :=
      Germ.coe_eq.mp h0
    apply h
    exact Germ.coe_eq.mpr (hv.mono fun t ht => Classical.byContradiction fun hn' => hz t hn' ht)

end Hqq17.Packing

end

-- Rational.Criteria
section

/-!
Combine a fixed root polynomial, the guard, and the menu of cutoffs.
All algebraic coordinates are recovered from one primitive element.
-/

namespace Hqq17
open Formula Packing MvPolynomial
open HqqDSL.Chart

noncomputable section
variable {ι : Type} [Finite ι]

abbrev Block (ι : Type) := (ι → ℚ) × Free
abbrev Extras := ℚ × Xs

def criteria (S : Source ι) (D : Guard) (x : Block ι) (y : Extras) : Prop :=
  atRoot S.P x.1 x.2.1 y.1 = 0 ∧
    readTest D.test ((x.2.1, atRoot S.sign x.1 x.2.1 y.1), x.2.2.1, x.2.2.2, y.2)

theorem criteria_ap (S : Source ι) (D : Guard) :
    AP (fun a : Block ι × Extras => criteria S D a.1 a.2) := by
  have h := AF.id (X := Block ι × Extras)
  have he (P : RootPoly ι) :
      AF (fun a : Block ι × Extras => atRoot P a.1.1 a.1.2.1 a.2.1) := by
    unfold atRoot
    apply AF.aeval_int
    rintro (_|i|i)
    · exact h.snd.fst
    · exact h.fst.fst.atIndex i
    · exact h.fst.snd.fst.atIndex i
  refine ((he S.P).eq (AF.const 0)).and ?_
  exact D.formula.comp ((h.fst.snd.fst.pair (he S.sign)).pair
    (h.fst.snd.snd.fst.pair (h.fst.snd.snd.snd.pair h.snd.snd)))

def address : ι ⊕ Fin 3 → Idx (Block ι)
  | .inl j => Sum.inl (j,())
  | .inr i => Sum.inr (Sum.inl (i,()))

theorem lift_poly (P : RootPoly ι) (x : Block ι) (w : ℚ) :
    aeval (extra (rep x) w) (rename (Option.map address) P) = atRoot P x.1 x.2.1 w := by
  rw [aeval_rename,atRoot]
  congr 2
  funext i
  rcases i with _ | i | i <;> rfl

structure Sample (S : Source ι) (D : Guard) where
  tag : Ticket
  n : Fin 3 → ℤ
  w : ℚ
  root : HasRoot S.P (rational (S.coeff tag)) (integerTriple n) w
  r : Params
  points : EPoints
  good : D.test (integerTriple n) (atRoot S.sign (rational (S.coeff tag)) (integerTriple n) w)
    r points

namespace Sample
variable {S : Source ι} {D : Guard}

def x (t : Sample S D) : Block ι :=
  (rational (S.coeff t.tag),integerTriple t.n,t.r,fun i => pointX (t.points i))

def y (t : Sample S D) : Extras := (t.w,fun i => pointY (t.points i))

def coords (t : Sample S D) : Idx (Block ι) → ℚ := rep t.x

theorem root_alg (S : Source ι) (D : Guard) :
    Algebraic (coords (S := S) (D := D)) w := by
  refine Algebraic.fiber (rename (Option.map address) S.P) ?_ ?_
  · intro t
    rw [coords,lift_poly]
    exact t.root.1
  · intro t h
    obtain ⟨z,hz⟩ := t.root.2 h
    exact ⟨z,by rw [coords,lift_poly]; exact hz⟩

theorem free_x (S : Source ι) (D : Guard) (i : Fin 5) :
    Over (coords (S := S) (D := D)) (fun t => pointX (t.points i)) := by
  intro j
  exact Algebraic.var coords (Sum.inr (Sum.inr (Sum.inr (i,j))))

theorem ordinate_alg (S : Source ι) (D : Guard) :
    Over (coords (S := S) (D := D)) (fun t i => pointY (t.points i)) :=
  Over.family (u := fun (t : Sample S D) i => pointY (t.points i)) fun i =>
    Over.ordinate (P := fun t : Sample S D => t.points i) (free_x S D i)

theorem algebraic (S : Source ι) (D : Guard) :
    Over (coords (S := S) (D := D)) y :=
  Over.pair (u := fun t : Sample S D => t.w)
    (v := fun (t : Sample S D) i => pointY (t.points i))
    (fun _ => root_alg S D) (ordinate_alg S D)

omit [Finite ι] in
theorem test (t : Sample S D) : criteria S D t.x t.y := by
  refine ⟨t.root.1,?_⟩
  have hp : readPoints t.x.2.2.2 t.y.2 = t.points :=
    funext fun i => decode_point _
  unfold readTest
  dsimp only
  rw [hp]
  exact t.good

omit [Finite ι] in
theorem positive (S : Source ι) (D : Guard) (e : ℕ) (h : Halts e) :
    ∃ k < S.menu e, ∀ c, ∃ t : Sample S D, t.tag = ((e,k),c) := by
  obtain ⟨k,hk,hroot⟩ := S.positive e h
  refine ⟨k,hk,fun c => ?_⟩
  obtain ⟨n,w,l,hr,hl⟩ := hroot c
  obtain ⟨r,P,hp⟩ := D.full n l
  exact ⟨⟨((e,k),c),n,w,hr,r,P,by rw [hl]; exact hp⟩,rfl⟩

end Sample
end
end Hqq17

end

-- Rational.Endpoint
section

/-! Final count and reduction to the problem's list representation. -/

namespace Hqq17

open Formula Packing MvPolynomial
open HqqDSL.Chart

noncomputable section

variable {ι : Type} [Finite ι]

def feed (S : Source ι) (slot : Idx Free ≃ Fin 16) (d : Ticket) :
    Option (Idx (Block ι)) → Words.Word
  | none => Words.power (0 : Fin 17) 1
  | some (Sum.inl j) => (S.coeff d j.1,[])
  | some (Sum.inr j) => Words.power (slot j).succ 1

theorem feed_prim (S : Source ι) (slot : Idx Free ≃ Fin 16) :
    ∀ i, Primrec fun d => feed S slot d i := by
  rintro (_|j|j)
  · exact Primrec.const _
  · exact (S.prim j.1).pair (Primrec.const _)
  · exact Primrec.const _

def decodeFree (slot : Idx Free ≃ Fin 16) (v : Fin 17 → ℚ) : Free :=
  rep.symm (fun i => v (slot i).succ)

theorem feed_value (S : Source ι) (slot : Idx Free ≃ Fin 16) (d : Ticket) (v : Fin 17 → ℚ) :
    (fun i => Words.value v (feed S slot d i)) =
      extra (rep (rational (S.coeff d),decodeFree slot v)) (v 0) := by
  funext i
  rcases i with _|j|j
  · exact (Words.value_power _ _ _).trans (pow_one _)
  · exact Words.value_coeff _ _
  · rw [feed,Words.value_power,pow_one]
    change _ = rep (decodeFree slot v) j
    rw [decodeFree,Equiv.apply_symm_apply]

theorem fill (slot : Idx Free ≃ Fin 16) (x : Free) (z : ℚ) :
    ∃ v : Fin 17 → ℚ, v 0 = z ∧ decodeFree slot v = x := by
  refine ⟨Fin.cons z (fun i => rep x (slot.symm i)),rfl,?_⟩
  apply rep.injective
  rw [decodeFree,Equiv.apply_symm_apply]
  funext i
  simp

/-- The root, ten ordinate coordinates, and all witnesses internal to the
guard use slot zero together. Every other slot is a free rational input. -/
theorem seventeen (S : Source ι) (D : Guard) : ¬ ComputablePred (Soluble 17) := by
  obtain ⟨slot⟩ := slots
  obtain ⟨P,hpos,hneg⟩ := project_chart (criteria S D) (criteria_ap S D)
    Sample.x Sample.y (Sample.algebraic S D) Sample.test
  refine menu_query S.menu S.effective P (feed S slot) (feed_prim S slot) ?_
  intro e
  simp only [feed_value]
  constructor
  · intro h
    obtain ⟨k,hk,ht⟩ := Sample.positive S D e h
    refine ⟨k,hk,fun c => ?_⟩
    obtain ⟨t,he⟩ := ht c
    obtain ⟨z,hz⟩ := hpos t
    obtain ⟨v,hv,hd⟩ := fill slot t.x.2 z
    refine ⟨v,?_⟩
    rw [← he,hv,hd]
    exact hz
  · rintro ⟨k,hk,h⟩
    apply S.negative e
    refine ⟨k,hk,fun c => ?_⟩
    obtain ⟨v,hv⟩ := h c
    let a := rational (S.coeff ((e,k),c))
    let x := decodeFree slot v
    obtain ⟨y,hr,hg⟩ := hneg (a,x) (v 0) hv
    obtain ⟨⟨n,hn⟩,ht⟩ := D.sound _ _ _ _ hg
    exact ⟨n,y.1,by rw [← hn]; exact hr,by rw [← hn]; exact ht⟩

end
end Hqq17

end

-- Rational.Compilation.Reduction
section

namespace Hqq17
open MvPolynomial

/-- The mixed source has three unrestricted integer coordinates and one
nonnegative coordinate. All polynomials over rational variables generated
by this reduction have arity exactly seventeen. -/
theorem of_mixed_source (D : Guard)
    (h : ∃ (ι : Type), Finite ι ∧ ∃ (P : MvPolynomial (ι ⊕ Fin 4) ℤ) (a : ℕ → ι → ℤ),
      (∀ i, Primrec (fun e => a e i)) ∧ ∀ e, Halts e ↔
      ∃ h x l : ℤ, ∃ t : ℕ, eval (Sum.elim (a e) ![h,x,l,(t:ℤ)]) P = 0) :
    ¬ ComputablePred (Soluble 17) := by
  obtain ⟨ι,hι,P,a,ha,he⟩ := h
  obtain ⟨S⟩ := Compilation.source P Shear.chart_reverse a ha he
  exact seventeen S D

end Hqq17

end
