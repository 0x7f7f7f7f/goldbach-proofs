import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup106LdNarrow

section zBdIntegral

/-! Integral lifts and their common residue map. -/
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

abbrev O := ↥(padicValSubring pz)
abbrev residue := PadicResidueField pz
def forgetO : O →+* K := (padicValSubring pz).subtype
def ott (x : FQ d) : O := ⟨teich d x,lift_bound _⟩
def incl (d : ℕ) : FQ d →+* residue := (padicResidueLift pz).comp (FqSubfield pz d 1).subtype

lemma forget_le (x : O) : ‖forgetO x‖ ≤ 1 := x.property
lemma red_ott (x : FQ d) : padicRed pz (ott x) = incl d x := padicRed_teichLift x.val
lemma red_zero {x : O} (h : padicRed pz x=0) : ‖forgetO x‖<1 :=
  (padicRed_eq_zero_iff _ _).mp h

def extendO (v : I → S₀) (a : O →+* S₀) : MvPolynomial I O →+* S₀ :=
  eval₂Hom a v

lemma value_map (π : R →+* S₀) (x : I → R) (m : Index I) :
    π (value x m)=value (π ∘ x) m := by simp [value]

lemma eval_mono (φ : R →+* S₀) (v : I → S₀) (m : I →₀ ℕ) (c : R) :
    eval₂Hom φ v (monomial m c) = φ c * value v m := by
  rw [eval₂Hom_monomial,Finsupp.prod_fintype _ _ (by simp)]
  rfl

lemma expanded (p : MvPolynomial I R) :
    p=∑ m ∈ p.support, C (p.coeff m) * value X m := by
  conv_lhs => rw [p.as_sum]
  apply sum_congr rfl
  intro m _
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  rfl

end DSWBlock.Phase.Design

end

end zBdIntegral

section zBdRemainder

/-! A finite collection of monomials small relative to every leading bilinear derivative. -/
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

def grade (w : G → ℕ) : Var G → ℤ :=
  fill (fun _ => 0) (fun i => -(4+3*(w i:ℤ))) (fun i => 3*(w i:ℤ))

def harmless (w : G → ℕ) (b : K) (m : Index (Var G)) :=
  (∀ Y : ℝ, value (baseline G Y) m = Y) ∧ ‖b‖ ≤ 1 ∧
    (‖b‖ < 1 ∨ degreeZ (grade w) m < -4)

def word (b : K) (m : Index I) : Pol I := C b * value X m

def Tail (w : G → ℕ) (p : Pol (Var G)) :=
  ∃ (A : Type) (_ : Fintype A) (a : A → K) (W : A → Index (Var G)),
    p = ∑ t, word (a t) (W t) ∧ ∀ t, harmless w (a t) (W t)

variable {p p' : Pol (Var G)}

lemma tail_word {m : Index (Var G)} {b : K} (h : harmless w b m) :
    Tail w (word b m) := ⟨Unit,inferInstance,fun _ => b,fun _ => m,by simp,fun _ => h⟩

lemma tail_zero (w : G → ℕ) : Tail w 0 :=
  ⟨Empty,inferInstance,fun _ => 0,fun _ => 0,by simp,fun i => nomatch i⟩

lemma Tail.add (hp : Tail w p) (hp' : Tail w p') : Tail w (p+p') := by
  obtain ⟨A,_,a,W,rfl,h⟩ := hp
  obtain ⟨B,_,b,V,rfl,h'⟩ := hp'
  refine ⟨A ⊕ B,inferInstance,Sum.elim a b,Sum.elim W V,?_,?_⟩
  · rw [Fintype.sum_sum_type];rfl
  exact Sum.rec (fun t => h t) (fun t => h' t)

lemma tail_sum {B : Type} (T : Finset B) (f : B → Pol (Var G)) (h : ∀ b ∈ T, Tail w (f b)) :
    Tail w (∑ b ∈ T, f b) := by
  induction T using Finset.induction_on with
  | empty => simpa using tail_zero w
  | @insert b T hb ih =>
    rw [sum_insert hb]
    exact (h b (mem_insert_self ..)).add (ih fun t ht => h t (mem_insert_of_mem ht))

end DSWBlock.Phase.Design

end

end zBdRemainder

section zBdEmbed

/-! Embedding a polynomial on a subset of the coordinates and keeping track of weights. -/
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

def transfer (f : I → T) (m : Index I) := ∑ i, m i • coord (f i)

lemma value_sum (v : T → R) (f : I → Index T) (A : Finset I) :
    value v (∑ i ∈ A, f i) = ∏ i ∈ A, value v (f i) := by
  induction A using Finset.induction_on with
  | empty => simp [value]
  | @insert a A ha ih => rw [sum_insert ha,prod_insert ha,value_add,ih]

lemma value_transfer (f : I → T) (m : Index I) (v : T → R) :
    value v (transfer f m) = value (v ∘ f) m := by
  simp only [transfer,value_sum,value_smul,value_coord]
  rfl

lemma transfer_neutral (f : I → T) (m : Index I) (v : T → ℝ) (h : ∀ i, v (f i)=1) :
    value v (transfer f m)=1 := by rw [value_transfer];simp [value,h]

lemma transfer_flat (f : I → T) (m : Index I) (w : T → ℤ) (h : ∀ i, w (f i)=0) :
    degreeZ w (transfer f m)=0 := by
  have he (s : Finset I) : degreeZ w (∑ i ∈ s, m i • coord (f i))=0 := by
    induction s using Finset.induction_on with
    | empty => simp [degreeZ]
    | @insert a s ha ih => rw [sum_insert ha,degree_add,degree_mul,degree_coord,h,ih,mul_zero,add_zero]
  exact he _

def includeAt (f : I → T) : MvPolynomial I O →+* Pol T :=
  eval₂Hom (C.comp forgetO) (X ∘ f)

lemma include_sum (f : I → T) (p : MvPolynomial I O) :
    includeAt f p = ∑ m ∈ p.support, word (forgetO (p.coeff m)) (transfer f m) := by
  conv_lhs => rw [p.as_sum,map_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [word,value_transfer,includeAt,eval_mono]
  rfl

end DSWBlock.Phase.Design

end

end zBdEmbed

section zBdSub

/-! Residue-zero errors with a single Fourier variable are harmless. -/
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

abbrev Dom (G : Type) := Bool ⊕ G
abbrev BasePol := MvPolynomial Bool O
abbrev SubPol (G : Type) := MvPolynomial (Dom G) O
def mark : Dom G → Var G := Sum.elim base src
def inner (G : Type) : BasePol →+* SubPol G := (rename (Sum.inl : Bool → Dom G)).toRingHom
def project (G : Type) : SubPol G →+* Pol (Var G) := includeAt mark

lemma mark_one (G : Type) (Y : ℝ) (i : Dom G) : baseline G Y (mark i)=1 := by
  cases i <;>rfl

lemma project_X (u : G) :
    project G (X (Sum.inr u))=X (src u) := by
  simp [project,includeAt,mark]

lemma project_inner (G : Type) (p : BasePol) :
    project G (inner G p) = includeAt base p := by
  have he : (project G).comp (inner G) = includeAt (base (G:=G)) := by
    ext i <;>simp [inner,project,includeAt,mark]
  exact DFunLike.congr_fun he p

lemma red_small {p : MvPolynomial I O} (hp : MvPolynomial.map (padicRed pz) p=0)
    (m : I →₀ ℕ) : ‖forgetO (p.coeff m)‖ < 1 := by
  apply red_zero
  rw [← MvPolynomial.coeff_map,hp]
  simp

lemma constant_tail (i : G) (w : G → ℕ) (p : SubPol G)
    (hp : MvPolynomial.map (padicRed pz) p=0) :
    Tail w (X (dst i) * project G p) := by
  rw [project,include_sum,mul_sum]
  apply tail_sum
  intro m _
  have he (b : K) (n : Index (Var G)) :
      X (dst i)* word b n = word b (coord (dst i)+n) := by
    rw [word,word,value_add,value_coord,mul_left_comm]
  rw [he]
  apply tail_word
  refine ⟨fun Y => ?_,forget_le _,Or.inl (red_small hp m)⟩
  rw [value_add,value_coord,transfer_neutral _ _ _ (mark_one G Y),mul_one]
  rfl

end DSWBlock.Phase.Design

end

end zBdSub

section zBdLeading

/-! One distinguished bilinear term per coordinate, with a strictly smaller remainder. -/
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
variable {z : Bool → BasePol} {g : G → BasePol}

def pairIndex (i : G) := coord (dst i)+coord (src i)
def principal (G : Type) [Fintype G] := ∑ i : G, word (-1) (pairIndex i)

lemma pair_eq (i : G) :
    word (-1) (pairIndex i) = -(X (dst i)*X (src i) : Pol (Var G)) := by
  simp [word,pairIndex,value_add,value_coord]

lemma pair_value (Y : ℝ) (i : G) : value (baseline G Y) (pairIndex i)=Y := by
  rw [pairIndex,value_add,value_coord,value_coord]
  exact mul_one _

lemma pair_degree (w : G → ℕ) (i : G) : degreeZ (grade w) (pairIndex i)= -4 := by
  rw [pairIndex,degree_add,degree_coord,degree_coord]
  change 3*(w i:ℤ) + -(4+3*(w i:ℤ)) = -4
  ring

lemma pair_src (i j : G) : pairIndex i (src j)=if j=i then 1 else 0 := by
  simp [pairIndex,dst,src,coord]

lemma pair_dst (i j : G) : pairIndex i (dst j)=if j=i then 1 else 0 := by
  simp [pairIndex,dst,src,coord]

lemma pair_shift (i : G) :
    pairIndex i=coord (src i)+pivot 1 (src i) ∧
      pairIndex i=coord (dst i)+pivot 1 (dst i) := by
  simp [pairIndex,pivot,dst,src,add_comm]

end DSWBlock.Phase.Design

end

end zBdLeading

section zBdStrict

/-! All derivative costs of a harmless term lose to the bilinear terms. -/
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

def patchC (G : Type) (a : A → K) : G ⊕ A → K := Sum.elim (fun _ => -1) a
def patchI (V : A → Index (Var G)) : G ⊕ A → Index (Var G) := Sum.elim pairIndex V

lemma pair_cost (Y : ℝ) (i : G) (t : Var G) (ht : pairIndex i t=1) :
    sizeTerm (baseline G Y) (-1) (pairIndex i) t=Y := by
  simp [sizeTerm,pair_value,ht]

lemma harmless.cost {b : K} {m : Index (Var G)} (h : harmless w b m) (hY : γ⁻¹ < Y)
    (t : Var G) :
    sizeTerm (baseline G Y) b m t < Y ∨
      sizeTerm (baseline G Y) b m t ≤ Y ∧ degreeZ (grade w) m < -4 := by
  have hy := (zero_lt_one.trans gamma_one).trans hY
  have hh := norm_natCast_padicComplex_le_one pz (m t)
  rw [sizeTerm,h.1]
  rcases h.2.2 with h'|h'
  · exact Or.inl (mul_lt_of_lt_one_left hy
      ((mul_le_of_le_one_left (norm_nonneg _) hh).trans_lt h'))
  exact Or.inr ⟨mul_le_of_le_one_left hy.le
    ((mul_le_of_le_one_left (norm_nonneg _) hh).trans h.2.1),h'⟩

lemma patch_win (h : ∀ j, harmless w (a j) (V j)) (hY : γ⁻¹ < Y) (i : G) (t : Var G)
    (ht : ∀ j, pairIndex j t = if i=j then 1 else 0) :
    Wins (baseline G Y) (grade w) (patchC G a) (patchI V) t (.inl i) := by
  unfold Wins
  simp only [patchC,patchI,Sum.elim_inl,pair_cost Y i t (by simp [ht]),pair_degree]
  refine ⟨hY,?_⟩
  rintro (j|j) hj
  · left
    have hn : i≠j := fun e => hj (e ▸ rfl)
    simp [sizeTerm,ht,hn,(zero_lt_one.trans gamma_one).trans hY]
  exact (h j).cost hY t

end DSWBlock.Phase.Design

end

end zBdStrict

section zBdBoost

/-! Allowing a nonconstant base path while preserving strict fiber inequalities. -/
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

def baseDeg (G : Type) : Var G → ℤ := fill (fun _ => 1) (fun _ => 0) (fun _ => 0)
def tiltGrade (w : G → ℕ) (D : ℤ) (i : Var G) := D*grade w i + baseDeg G i

lemma tilt_value (w : G → ℕ) (D : ℤ) (m : Index (Var G)) :
    degreeZ (tiltGrade w D) m = D*degreeZ (grade w) m+degreeZ (baseDeg G) m := by
  simp only [degreeZ,tiltGrade,add_mul,mul_sum,mul_assoc,sum_add_distrib]

lemma tilt_pair (w : G → ℕ) (D : ℤ) (i : G) :
    degreeZ (tiltGrade w D) (pairIndex i) = D * -4 := by
  rw [tilt_value,pair_degree,pairIndex,degree_add,degree_coord,degree_coord]
  change D * -4 + (0+0) = D * -4
  ring

lemma boost (V : A → Index (Var G)) :
    ∃ D : ℤ, 0<D ∧ ∀ t, degreeZ (baseDeg G) (V t)<D := by
  have h : ∀ᶠ D : ℤ in atTop, ∀ t, degreeZ (baseDeg G) (V t)<D :=
    eventually_all.mpr fun t => eventually_gt_atTop _
  exact ((eventually_gt_atTop 0).and h).exists

lemma boosted_win (h : ∀ j, harmless w (a j) (V j)) (hY : γ⁻¹ < Y) (i : G) (t : Var G)
    (ht : ∀ j, pairIndex j t = if i=j then 1 else 0) {D : ℤ} (hD : 0<D)
    (hV : ∀ j, degreeZ (baseDeg G) (V j)<D) :
    Wins (baseline G Y) (tiltGrade w D) (patchC G a) (patchI V) t (.inl i) := by
  unfold Wins
  simp only [patchC,patchI,Sum.elim_inl,pair_cost Y i t (by simp [ht]),tilt_pair]
  refine ⟨hY,?_⟩
  rintro (j|j) hj
  · left
    have hn : i≠j := fun e => hj (e ▸ rfl)
    simp [sizeTerm,ht,hn,(zero_lt_one.trans gamma_one).trans hY]
  rcases (h j).cost hY t with he|⟨he,hl⟩
  · exact Or.inl he
  refine Or.inr ⟨he,?_⟩
  simp only [Sum.elim_inr,tilt_value]
  have hn : degreeZ (grade w) (V j) ≤ -5 := by omega
  nlinarith [hV j]

end DSWBlock.Phase.Design

end

end zBdBoost

section zBdTune

/-! Disk radii approaching the strictly interior Fourier radius from each branch. -/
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
open Dense
variable {s t : Radii Unit I} {B : ℝ} {D : ℤ}
variable {e : Order (Var G)} {r₀ : Radii Unit (Var G)}

lemma baseline_pos (hY : γ⁻¹ < Y) (i : Var G) : 0<baseline G Y i := by
  rcases i with b|j|j
  · exact one_pos
  · exact one_pos
  exact (zero_lt_one.trans gamma_one).trans hY

def tune (w : G → ℕ) (D : ℤ) (hY : γ⁻¹ < Y) (x : ℝ) : Radii Unit (Var G) :=
  fun _ i => ⟨stretchBy (baseline G Y) (tiltGrade w D) (max 1 x) i,
    mul_pos (baseline_pos hY i) (zpow_pos (lt_max_of_lt_left zero_lt_one) _)⟩

lemma tune_at (w : G → ℕ) (D : ℤ) (hY : γ⁻¹ < Y) {x : ℝ} (hx : 1 ≤ x) :
    (fun i => (tune w D hY x () i).val) = stretchBy (baseline G Y) (tiltGrade w D) x := by
  funext i
  simp only [tune,max_eq_right hx]

lemma tune_limit (w : G → ℕ) (D : ℤ) (hY : γ⁻¹ < Y) (i : Var G) :
    Tendsto (fun x => (tune w D hY x () i).val) (𝓝[>] (1:ℝ)) (𝓝 (baseline G Y i)) := by
  have h := (cont_stretch (baseline G Y) (tiltGrade w D) i).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi 1))
  rw [stretch_one] at h
  exact h.congr' (bigger.mono fun x hx => (congrFun (tune_at w D hY hx.le) i).symm)

lemma tune_base (w : G → ℕ) (D : ℤ) (hY : γ⁻¹ < Y) {x : ℝ} (hx : 1<x) (b : Bool) :
    1 < (tune w D hY x () (base b)).val := by
  simpa [tune,stretchBy,max_eq_right hx.le,baseline,grade,tiltGrade,baseDeg,fill,base] using hx

end DSWBlock.Phase.Design

end

end zBdTune

section zBdLocal

/-! The translated quotient retains only the base variables. -/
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

lemma tune_small (w : G → ℕ) (hD : 0<D) (hY : γ⁻¹ < Y) {x : ℝ} (hx : 1<x) (i : G) :
    (tune w D hY x () (src i)).val < 1 := by
  have he := congrFun (tune_at w D hY hx.le) (src i)
  rw [he]
  change 1*x^(D * (-(4+3*(w i:ℤ))) + 0) < 1
  rw [one_mul,add_zero]
  exact (zpow_lt_zpow_right₀ hx (mul_neg_of_pos_of_neg hD (by omega : -(4+3*(w i:ℤ))<0))).trans_eq
    (zpow_zero _)

lemma tuned_separation (h : ∀ j, harmless w (a j) (V j)) (hY : γ⁻¹ < Y)
    (hD : 0<D) (hV : ∀ j, degreeZ (baseDeg G) (V j)<D) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, Separated (patchC G a) (patchI V) (tune w D hY x)
      (ground G) (axes 1) := by
  have h₁ := eventually_all.mpr fun i => (boosted_win h hY i (src i)
    (fun j => pair_src j i) hD hV).leads
  have h₂ := eventually_all.mpr fun i => (boosted_win h hY i (dst i)
    (fun j => pair_dst j i) hD hV).leads
  filter_upwards [bigger,h₁,h₂] with x hx hs ht
  refine ⟨axes_disjoint G 1,?_⟩
  intro t ha
  have he : eps ∅ t=pos ∅ (coord t) := by simp [eps]
  rw [he]
  rcases t with b|i|i
  · exact (ha (grounds G b)).elim
  · refine ⟨.inl i,dominant_of_leads (by rintro ⟨⟩;rw [tune_at w D hY hx.le];exact hs i),?_⟩
    change pos ∅ (pairIndex i) = _
    rw [(pair_shift i).1]
    exact Subtype.ext (funext fun j => by simp [axes,src])
  refine ⟨.inl i,dominant_of_leads (by rintro ⟨⟩;rw [tune_at w D hY hx.le];exact ht i),?_⟩
  change pos ∅ (pairIndex i) = _
  rw [(pair_shift i).2]
  exact Subtype.ext (funext fun j => by simp [axes,dst])

end DSWBlock.Phase.Design

end

end zBdLocal

section zBdSimple

/-! Every qth-power term and every strictly triangular linear term lies in the remainder. -/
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

lemma tail_simple (w : G → ℕ) (i j : G) (n : ℕ)
    (h : 3*(w i:ℤ)+n * (-(4+3*(w j:ℤ))) < -4) (b : BasePol) :
    Tail w (X (dst i) * project G (inner G b * X (Sum.inr j)^n)) := by
  rw [map_mul,map_pow,project_X,project_inner,include_sum,sum_mul,mul_sum]
  apply tail_sum
  intro m _
  have he (a : K) (r : Index (Var G)) :
      X (dst i) * (word a r * X (src j)^n) =
        word a (coord (dst i)+r+n • coord (src j)) := by
    rw [word,word,value_add,value_add,value_coord,value_smul,value_coord]
    ring
  rw [he]
  apply tail_word
  refine ⟨fun Y => ?_,forget_le _,Or.inr ?_⟩
  · rw [value_add,value_add,value_coord,value_smul,value_coord,
      transfer_neutral (base (G:=G)) m (baseline G Y) (fun _ => rfl)]
    change Y*1*1^n=Y
    simp
  rw [degree_add,degree_add,degree_coord,degree_mul,degree_coord,
    transfer_flat (base (G:=G)) m (grade w) (fun _ => rfl),add_zero]
  exact h

lemma tail_high (hw : ∀ i, w i ≤ 2) (i j : G) (hq : 3<q) (b : BasePol) :
    Tail w (X (dst i) * project G (inner G b * X (Sum.inr j)^q)) := by
  apply tail_simple
  have hq' : 3 < (q:ℤ) := by omega
  have hi := hw i
  have hh : 0 ≤ (q:ℤ)*w j := by positivity
  linarith

lemma tail_low (i j : G) (hw : w i < w j) (b : BasePol) :
    Tail w (X (dst i) * project G (inner G b * X (Sum.inr j))) := by
  simpa only [pow_one] using tail_simple w i j 1 (by push_cast;omega) b

end DSWBlock.Phase.Design

end

end zBdSimple
