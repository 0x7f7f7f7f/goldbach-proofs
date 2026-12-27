import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup107BdIntegral

section zBdMild

/-! Remainders are closed under the polynomial linear combinations used by both shears. -/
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

def Mild (w : G → ℕ) (i : G) (p : SubPol G) := Tail w (X (dst i)*project G p)

lemma mild_zero (w : G → ℕ) (i : G) : Mild w i 0 := by
  simpa [Mild] using tail_zero w

lemma Mild.add (hp : Mild w i₀ p) (hp' : Mild w i₀ p') : Mild w i₀ (p+p') := by
  rw [Mild,map_add,mul_add]
  exact Tail.add hp hp'

lemma Mild.sum {B : Type} [Fintype B] (p : B → SubPol G) (h : ∀ j, Mild w i₀ (p j)) :
    Mild w i₀ (∑ j, p j) := by
  rw [Mild,map_sum,mul_sum]
  exact tail_sum _ _ (fun i _ => h i)

lemma Mild.error (w : G → ℕ) (i : G) (hp : MvPolynomial.map (padicRed pz) p=0) :
    Mild w i p := constant_tail i w p hp

def matrixO (L₀ : Coeff G (FQ d)) : Coeff G BasePol :=
  fun p i j => C (ott (L₀ p i j))

def matrixS (L₀ : Coeff G (FQ d)) := change (inner G) (matrixO L₀)

def shiftVar (j : G) : SubPol G := X (Sum.inr j)

lemma mild_high (hw : ∀ i, w i ≤ 2) (i : G) (hq : 3<q) (s : BasePol) (p : Part) :
    Mild w i (inner G s*sendVec (matrixS L₀) p (fun j => shiftVar j ^ q) i) := by
  simp only [sendVec,mul_sum]
  apply Mild.sum
  intro j
  rw [←mul_assoc]
  rw [show matrixS L₀ p i j=inner G (matrixO L₀ p i j) from rfl,←map_mul]
  exact tail_high hw i j hq _

end DSWBlock.Phase.Design

end

end zBdMild

section zBdLinear

/-! The translated field equation has only one leading linear term per row. -/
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

lemma mild_low (hs : Cover.Coords.Shape L₀ w) (i : G) (s : BasePol)
    (p : Part) (hp : Cover.Coords.rising p=false) :
    Mild w i (inner G s*sendVec (matrixS L₀) p shiftVar i) := by
  simp only [sendVec,mul_sum]
  apply Mild.sum
  intro j
  by_cases he : L₀ p i j=0
  · have hz : ott (0:FQ d)=0 := Subtype.ext (map_zero (teich d))
    simp only [matrixS,change,matrixO,he,hz,map_zero,zero_mul,mul_zero]
    exact mild_zero w _
  have hj := hs.direction p i j he
  simp only [hp,Bool.false_eq_true,↓reduceIte] at hj
  rw [←mul_assoc,show matrixS L₀ p i j=inner G (matrixO L₀ p i j) from rfl,←map_mul]
  exact tail_low i j hj _

def trial (L₀ : Coeff G (FQ d)) (q : ℕ) (z : Bool → BasePol) :=
  equation (matrixS L₀) q (inner G ∘ z) shiftVar

lemma trial_mild (hs : Cover.Coords.Shape L₀ w) (hq : 3<q) (z : Bool → BasePol) (i : G) :
    Mild w i (trial L₀ q z i + shiftVar i) := by
  let a := z false ^ q - z false
  let g := fun j : G => shiftVar j ^ q
  have h₁ : Mild w i (g i) := by
    have h := tail_high hs.bound i i hq 1
    rw [map_one,one_mul] at h
    exact h
  have ht := (h₁.add ((mild_high (L₀:=L₀) hs.bound i hq a (lin true)).add
    (mild_high (L₀:=L₀) hs.bound i hq (a^2) (quad true)))).add
      ((mild_low hs i (-z true) (lin false) rfl).add
      (mild_low hs i (-(z true)^2) (quad false) rfl))
  unfold trial equation
  simp only [Pi.sub_apply,action,Function.comp_apply]
  simp only [a,g,map_sub,map_pow,map_neg] at ht
  convert ht using 1
  ring

end DSWBlock.Phase.Design

end

end zBdLinear

section zBdField

/-! Functoriality and additivity in the residual characteristic. -/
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

lemma action_add (L₀ : Coeff G R) (b : Bool) (t : R) (g y : G → R) :
    action L₀ b t (g+y)=action L₀ b t g + action L₀ b t y := by
  funext i
  simp only [action,sendVec,Pi.add_apply,mul_add,sum_add_distrib]
  ring

lemma equation_map (L₀ : Coeff G R) (π : R →+* S₀) (q : ℕ) (z : Bool → R) (g : G → R) :
    π ∘ equation L₀ q z g=equation (change π L₀) q (π ∘ z) (π ∘ g) := by
  unfold equation
  have h (a b : G → R) : π ∘ (a-b)=π ∘ a-π ∘ b := by funext i;simp
  rw [h,action_map,action_map,map_sub,map_pow]
  simp only [Function.comp_def,map_pow]

lemma equation_add [CharP R pz] (L₀ : Coeff G R) (z : Bool → R) (g y : G → R) :
    equation L₀ (pz^d) z (g+y) =
      equation L₀ (pz^d) z g + equation L₀ (pz^d) z y := by
  have he : (fun j => (g+y) j ^ (pz^d)) =
      (fun j => g j ^ (pz^d)) + (fun j => y j ^ (pz^d)) := by
    funext i
    exact map_add (iterateFrobenius R pz d) (g i) (y i)
  unfold equation
  rw [he,action_add,action_add]
  abel

def reducePol (I : Type) := (MvPolynomial.map (σ:=I) (padicRed pz))
def modMatrix (G : Type) [Fintype G] (L₀ : Coeff G (FQ d)) :=
  change (C.comp (incl d) : FQ d →+* MvPolynomial (Dom G) residue) L₀

lemma matrix_red (L₀ : Coeff G (FQ d)) :
    change (reducePol (Dom G)) (matrixS L₀)=modMatrix G L₀ := by
  funext p i j
  simp [change,reducePol,matrixS,modMatrix,inner,matrixO,red_ott]

end DSWBlock.Phase.Design

end

end zBdField

section zBdOutput

/-! Splitting off the Fourier coordinate from every monomial. -/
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

def output : Label G → G
  | .inl (_,i) => i
  | .inr (_,i,_) => i

def oneRow (R : Type) [CommRing R] (i j : G) : R := if j=i then 1 else 0

lemma row_eq (x : Bool → R) (y b : G → R) (q : ℕ) (t : Label G) :
    value (fill x y b) (powers q t) =
      b (output t) * value (fill x y (fun _ => 1)) (powers q t) := by
  rcases t with ⟨a,i⟩|⟨a,i,j⟩ <;>simp only [powers,value_add,value_coord,value_smul] <;>
    simp [fill,src,dst,base,output]

lemma y_expand (x : Bool → R) (y b : G → R) (q : ℕ) (t : Label G) :
    ∑ i, b i * value (fill x y (oneRow R i)) (powers q t) =
      value (fill x y b) (powers q t) := by
  rw [row_eq x y b]
  simp_rw [row_eq x y (oneRow R _)]
  simp [oneRow]

lemma y_sum (x : Bool → R) (y b : G → R) (q : ℕ) (A : Label G → R) :
    ∑ i, b i * (∑ t, A t * value (fill x y (oneRow R i)) (powers q t)) =
      ∑ t, A t * value (fill x y b) (powers q t) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [←y_expand x y b q t,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm .. 

lemma oneRow_map (π : R →+* S₀) (i : G) :
    π ∘ oneRow R i=oneRow S₀ i := by
  funext j;simp [oneRow,apply_ite π]

lemma fill_map (π : R →+* S₀) (x : Bool → R) (y b : G → R) :
    π ∘ fill x y b=fill (π ∘ x) (π ∘ y) (π ∘ b) := by
  funext i;rcases i with j|j|j <;>rfl

end DSWBlock.Phase.Design

end

end zBdOutput

section zBdWord

/-! The exponential phase in ordinary polynomial form and its pullback. -/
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

lemma mono_word (u : Index I) (c : K) :
    monomial (Finsupp.equivFunOnFinite.symm u) c=word c u := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),word]
  have he : ⇑(Finsupp.equivFunOnFinite.symm u)=u :=
    Finsupp.equivFunOnFinite.apply_symm_apply _
  simp only [he,value]

lemma phase_words (a : A → K) (W : A → Index I) :
    mvPhase a W=C (dworkGamma pz) * ∑ t, word (a t) (W t) := by
  rw [mvPhase,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [mono_word,word,word,map_mul,mul_assoc]

lemma word_aeval (σ : I → Pol I) (b : K) (m : Index I) :
    aeval σ (word b m)=C b * value σ m := by
  simp [word,value]

def translation (z : Bool → BasePol) (g : G → BasePol) : Var G → Pol (Var G) :=
  fill (includeAt base ∘ z) ((X ∘ src) + (includeAt base ∘ g)) (X ∘ dst)

lemma phase_eval (L₀ : Coeff G (FQ d)) (z : Bool → BasePol) (g : G → BasePol) :
    aeval (translation z g) (mvPhase (lifted L₀) (powers (pz^d))) =
      C (dworkGamma pz) * ∑ t, C (lifted L₀ t)*value (translation z g) (powers (pz^d) t) := by
  simp only [phase_words,map_mul,map_sum,word_aeval,aeval_C]
  rfl

end DSWBlock.Phase.Design

end

end zBdWord

section zBdDraw

/-! Strict bounds on generators give analytic substitutions. -/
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

def Inside (s : Radii Unit I) (p : Pol I) (B : ℝ) := Shift.Strict (Grid.op s p) () B

lemma Inside.add {p p' : Pol I} (h : Inside s p B) (h' : Inside s p' B) :
    Inside s (p+p') B := by
  rw [Inside,map_add]
  exact strict_add h h'

lemma inside_word {b : K} {m : Index I} (hb : ‖b‖≤1)
    (h : value (fun i => (s () i).val) m < B) : Inside s (word b m) B := by
  rw [Inside,←mono_word,op_monomial]
  let u := pos (∅:Finset I) m
  have hv : ⇑(Finsupp.equivFunOnFinite.symm m)=m :=
    Finsupp.equivFunOnFinite.apply_symm_apply _
  rw [hv]
  refine ⟨_,mul_nonneg (norm_nonneg b) (Grid.weights s ∅ () u).2.le,?_,fun x => bill ..⟩
  exact (mul_le_of_le_one_left (Grid.weights s ∅ () u).2.le hb).trans_lt (by
    unfold u; rwa [weight_val])

lemma inside_X {i : I} (h : (s () i).val < B) : Inside s (X i) B := by
  rw [Inside,op_X]
  refine ⟨_,(Grid.weights s ∅ () (eps ∅ i)).2.le,?_,fun x => (move s _).up_le ..⟩
  simpa only [eps,notMem_empty,↓reduceIte,weight_val,value_coord] using h

lemma inside_C {b : K} (h : ‖b‖<B) : Inside s (C b) B := by
  refine ⟨_,norm_nonneg b,h,fun x => ?_⟩
  rw [op_C]
  exact size_smul ..

end DSWBlock.Phase.Design

end

end zBdDraw

section zBdInside

/-! Integral polynomials in the base coordinates converge on a sufficiently small enlargement. -/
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

lemma base_inside (w : G → ℕ) (D : ℤ) (hY : γ⁻¹ < Y) (p : BasePol) (hB : 1<B) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, Inside (tune w D hY x) (includeAt base p) B := by
  have he : ∀ᶠ x : ℝ in 𝓝[>] 1, ∀ m : p.support,
      value (stretchBy (baseline G Y) (tiltGrade w D) x) (transfer base m.val) < B := by
    refine eventually_all.mpr fun m => ?_
    refine (continuous_value (baseline G Y) (tiltGrade w D) (transfer base m.val)).continuousWithinAt.eventually (gt_mem_nhds ?_)
    dsimp only
    rw [stretch_one,transfer_neutral (base (G:=G)) m.val (baseline G Y) (fun _ => rfl)]
    exact hB
  filter_upwards [bigger,he] with x hx hh
  rw [Inside,include_sum,map_sum]
  apply bound_sum _ _ _ _ (zero_lt_one.trans hB)
  intro m hm
  apply inside_word (forget_le _)
  rw [tune_at _ _ _ hx.le]
  exact hh ⟨m,hm⟩

lemma fourier_inside (w : G → ℕ) (D : ℤ) (hY : γ⁻¹ < Y) (i : G) (hB : Y<B) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, (tune w D hY x () (dst i)).val < B :=
  (tune_limit w D hY (dst i)).eventually (gt_mem_nhds hB)

end DSWBlock.Phase.Design

end

end zBdInside

section zBdBuild

/-! From relative generator bounds to a bounded substitution with prescribed fiber derivatives. -/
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

def FitsInside (r s : Radii Unit I) (σ : I → Pol I) := ∀ i, Inside s (σ i) (r () i).val

lemma FitsInside.make {σ : I → Pol I} (h : FitsInside t s σ) :
    Nonempty (Draw t s σ) := by
  have ht (i : I) : ∃ b : PosReal, b.val < (t () i).val ∧
      ∀ x, size () (Grid.op s (σ i) x) ≤ b.val * size () x := by
    obtain ⟨c,hc,hl,hb⟩ := h i
    obtain ⟨b,h₁,h₂⟩ := exists_between hl
    exact ⟨⟨b,hc.trans_lt h₁⟩,h₂,fun x =>
      (hb x).trans (mul_le_mul_of_nonneg_right h₁.le (size_nonneg ..))⟩
  choose b hb he using ht
  exact ⟨fun _ => b,hb,he⟩

lemma derivative_base {i : Var G} (hi : i∉ground G) (p : BasePol) :
    pderiv i (includeAt base p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [includeAt]
  | add p q hp hq => rw [map_add,map_add,hp,hq,add_zero]
  | mul_X p b hp =>
    have hn : i≠base b := fun h => hi (h ▸ grounds G b)
    rw [map_mul,Derivation.leibniz,hp]
    simp [includeAt,pderiv_X,hn,Ne.symm hn]

lemma translation_vertical (z : Bool → BasePol) (g : G → BasePol) :
    Translation (ground G) (translation z g) := by
  intro i hi j
  rcases j with b|u|u <;>
    simp only [translation,fill,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,Pi.add_apply]
  · have hn : i≠Sum.inl b := fun h => hi (h ▸ grounds G b)
    rw [derivative_base hi,if_neg hn]
  · rw [map_add,derivative_base hi,add_zero,pderiv_X]
    by_cases he : i=Sum.inr (Sum.inl u)
    · subst i;simp [src]
    simp [src,Pi.single_apply,he,Ne.symm he]
  rw [pderiv_X]
  by_cases he : i=Sum.inr (Sum.inr u)
  · subst i;simp [dst]
  simp [dst,Pi.single_apply,he,Ne.symm he]
end DSWBlock.Phase.Design

end

end zBdBuild

section zBdOpen

/-! Admissible global radii allow translations on every sufficiently narrow branch. -/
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

structure Global (r : Radii Unit (Var G)) (Y : ℝ) : Prop where
  outer : ∀ i, 1 < (r () i).val
  above : γ⁻¹ < Y
  dual : ∀ i, Y < (r () (dst i)).val

lemma Global.draw (h : Global r₀ Y) (w : G → ℕ) (hD : 0<D)
    (z : Bool → BasePol) (g : G → BasePol) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, FitsInside r₀ (tune w D h.above x) (translation z g) := by
  unfold FitsInside
  refine eventually_all.mpr ?_
  rintro (b|i|i)
  · exact base_inside w D h.above (z b) (h.outer _)
  · have ht := base_inside w D h.above (g i) (h.outer (src i))
    filter_upwards [bigger,ht] with x hx hb
    have h₁ := (tune_small w hD h.above hx i).trans (h.outer (src i))
    exact (inside_X h₁).add hb
  exact (fourier_inside w D h.above i (h.dual i)).mono fun _ he => inside_X he

def Near (w : G → ℕ) (hY : γ⁻¹ < Y) (P : Radii Unit (Var G) → Prop) :=
  ∀ D : ℤ, 0<D → ∀ᶠ x : ℝ in 𝓝[>] 1, P (tune w D hY x)

lemma Near.pair {P Q : Radii Unit (Var G) → Prop} {hY : γ⁻¹ < Y}
    (p : Near w hY P) (q : Near w hY Q) : Near w hY (fun r => P r ∧ Q r) :=
  fun D hD => (p D hD).and (q D hD)

end DSWBlock.Phase.Design

end

end zBdOpen

section zBdCenter

/-! The branch equation after reduction in the two base variables. -/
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

def baseM (L₀ : Coeff G (FQ d)) :=
  change (C.comp (incl d) : FQ d →+* MvPolynomial Bool residue) L₀

def Center (L₀ : Coeff G (FQ d)) (z : Bool → BasePol) (g : G → BasePol) :=
  equation (baseM L₀) (pz^d) (reducePol Bool ∘ z) (reducePol Bool ∘ g)=0

def widen (G : Type) : MvPolynomial Bool residue →+* MvPolynomial (Dom G) residue :=
  (rename (Sum.inl : Bool → Dom G)).toRingHom

lemma widen_red (G : Type) (p : BasePol) : widen G (reducePol Bool p) =
    reducePol (Dom G) (inner G p) := by
  have he : (widen G).comp (reducePol Bool)=(reducePol (Dom G)).comp (inner G) := by
    ext i <;>simp [widen,inner,reducePol]
  exact DFunLike.congr_fun he p

lemma Center.expand (h : Center L₀ z g) :
    equation (modMatrix G L₀) (pz^d) (reducePol (Dom G) ∘ (inner G ∘ z))
      (reducePol (Dom G) ∘ (inner G ∘ g))=0 := by
  have hm : change (widen G) (baseM L₀)=modMatrix G L₀ := by
    funext p i j;simp [baseM,modMatrix,change,widen]
  have he := equation_map (baseM L₀) (widen G) (pz^d) (reducePol Bool ∘ z) (reducePol Bool ∘ g)
  rw [show equation _ _ _ _=0 from h,hm] at he
  funext i
  simpa only [Function.comp_def,widen_red,Pi.zero_apply,map_zero] using congrFun he.symm i

end DSWBlock.Phase.Design

end

end zBdCenter

section zBdRow

/-! Translation around an integral center removes the constant term modulo the maximal ideal. -/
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

def column (L₀ : Coeff G (FQ d)) (z : Bool → BasePol) (g : G → BasePol) (i : G) : SubPol G :=
  ∑ t, C (ott (Cover.Coords.coeff L₀ t)) * value
    (fill (inner G ∘ z) (shiftVar + (inner G ∘ g)) (oneRow _ i)) (powers (pz^d) t)

lemma column_reduce (L₀ : Coeff G (FQ d)) (z : Bool → BasePol) (g : G → BasePol) (i : G) :
    reducePol (Dom G) (column L₀ z g i)=
      equation (modMatrix G L₀) (pz^d) (reducePol (Dom G) ∘ (inner G ∘ z))
        (reducePol (Dom G) ∘ (shiftVar+(inner G ∘ g))) i := by
  have e (a : Label G) : reducePol (Dom G) (C (ott (Cover.Coords.coeff L₀ a)))=
      Cover.Coords.coeff (modMatrix G L₀) a := by
    rw [modMatrix,← Cover.Coords.coeff_map]
    simp [reducePol,red_ott]
  rw [column,map_sum]
  simp only [map_mul,e,value_map,fill_map,oneRow_map]
  rw [evaluate]
  simp [oneRow]

lemma column_error (hc : Center L₀ z g) (i : G) :
    reducePol (Dom G) (column L₀ z g i-trial L₀ (pz^d) z i)=0 := by
  have he := congrFun (equation_map (matrixS L₀) (reducePol (Dom G)) (pz^d)
    (inner G ∘ z) shiftVar) i
  rw [Function.comp_apply,matrix_red] at he
  have ha : reducePol (Dom G) ∘ (shiftVar+(inner G ∘ g)) =
      (reducePol (Dom G) ∘ shiftVar)+(reducePol (Dom G) ∘ (inner G ∘ g)) := by
    funext j;simp
  rw [map_sub,column_reduce,ha,equation_add,hc.expand,add_zero,trial,he,sub_self]

lemma column_mild (hc : Center L₀ z g) (hs : Cover.Coords.Shape L₀ w) (hq : 3<pz^d) (i : G) :
    Mild w i (column L₀ z g i+shiftVar i) := by
  have h := (Mild.error w i (column_error hc i)).add (trial_mild hs hq z i)
  rwa [← add_assoc,sub_add_cancel] at h

end DSWBlock.Phase.Design

end

end zBdRow

section zBdProject

/-! The pulled-back phase is the bilinear form plus a strictly smaller finite polynomial. -/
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

def translated (L₀ : Coeff G (FQ d)) (z : Bool → BasePol) (g : G → BasePol) :=
  ∑ i : G, X (dst i)*project G (column L₀ z g i)

lemma projection (L₀ : Coeff G (FQ d)) (z : Bool → BasePol) (g : G → BasePol) (i : G) :
    project G (column L₀ z g i)=
      ∑ t, C (lifted L₀ t)*value (fill (includeAt base ∘ z)
        ((X ∘ src)+(includeAt base ∘ g)) (oneRow _ i)) (powers (pz^d) t) := by
  have h₁ : project G ∘ (inner G ∘ z) = includeAt base ∘ z :=
    by funext j;simp only [Function.comp_apply,project_inner]
  have h₂ : project G ∘ (shiftVar + (inner G ∘ g)) = (X ∘ src) + (includeAt base ∘ g) := by
    funext j
    simp only [Function.comp_apply,Pi.add_apply,map_add,shiftVar,project_X,project_inner]
  rw [column,map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_mul,value_map,fill_map,oneRow_map,h₁,h₂]
  have hc (b : FQ d) : project G (C (ott b))=C (teich d b) := by
    simp [project,includeAt];rfl
  rw [hc];rfl

lemma translate_eq (L₀ : Coeff G (FQ d)) (z : Bool → BasePol) (g : G → BasePol) :
    aeval (translation z g) (mvPhase (lifted L₀) (powers (pz^d))) =
      C (dworkGamma pz) * translated L₀ z g := by
  rw [phase_eval,translated]
  simp only [projection]
  exact congrArg (C (dworkGamma pz) * ·) (y_sum (includeAt base ∘ z) ((X ∘ src)+(includeAt base ∘ g)) (X ∘ dst) (pz^d) (fun t => C (lifted L₀ t))).symm

lemma translated_tail (hc : Center L₀ z g) (hs : Cover.Coords.Shape L₀ w) (hq : 3<pz^d) :
    Tail w (translated L₀ z g - principal G) := by
  rw [translated,principal,←sum_sub_distrib]
  refine tail_sum _ _ (fun i _ => ?_)
  have ht := column_mild hc hs hq i
  rw [Mild,map_add,shiftVar,project_X,mul_add] at ht
  rw [pair_eq,sub_neg_eq_add]
  exact ht

end DSWBlock.Phase.Design

end

end zBdProject

section zBdPatch

/-! The local complex uses the translated phase exactly, including all small terms. -/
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

abbrev original (L₀ : Coeff G (FQ d)) := mvPhase (lifted L₀) (powers (pz^d))

lemma patch_eq (h : translated L₀ z g - principal G = ∑ j, word (a j) (V j)) :
    mvPhase (patchC G a) (patchI V) = aeval (translation z g) (original L₀) := by
  rw [original,translate_eq,phase_words,Fintype.sum_sum_type]
  simp only [patchC,patchI,Sum.elim_inl,Sum.elim_inr]
  rw [←h,← principal,add_sub_cancel]

lemma probe_exists (e : Order (Var G)) {t : Radii Unit (Var G)}
    (h : translated L₀ z g - principal G = ∑ j, word (a j) (V j))
    (hs : Separated (patchC G a) (patchI V) t (ground G) (axes 1))
    (hd : Draw r₀ t (translation z g)) :
    ∃ P : Probe e (ground G) r₀ (original L₀), P.s=t ∧ P.σ=translation z g := by
  obtain ⟨T,_⟩ := hs.top e (var_count G)
  exact ⟨⟨G ⊕ A,patchC G a,patchI V,axes 1,t,translation z g,hd,
    translation_vertical z g,patch_eq h,hs,axes_vertical G 1,axes_line G,T⟩,rfl,rfl⟩

end DSWBlock.Phase.Design

end

end zBdPatch

section zBdProbe

/-! The local functional exists for every integral polynomial center satisfying the reduced equation. -/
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

theorem probe_on (hs : Cover.Coords.Shape L₀ w) (hq : 3<pz^d) (hc : Center L₀ z g)
    (e : Order (Var G)) (h : Global r₀ Y) {U : Radii Unit (Var G) → Prop}
    (hU : Near w h.above U) :
    ∃ P : Probe e (ground G) r₀ (original L₀), P.σ=translation z g ∧ U P.s := by
  obtain ⟨A,_,a,V,he,ha⟩ := translated_tail hc hs hq
  obtain ⟨D,hD,hV⟩ := boost V
  have hv := tuned_separation ha h.above hD hV
  obtain ⟨x,⟨hx,hh⟩,hu⟩ := ((hv.and (h.draw w hD z g)).and (hU D hD)).exists
  obtain ⟨hd⟩ := hh.make
  obtain ⟨P,hr,hp⟩ := probe_exists e he hx hd
  exact ⟨P,hp,hr.symm ▸ hu⟩

def Narrow (G : Type) (Y : ℝ) (r : Radii Unit (Var G)) :=
  (∀ i, (r () (src i)).val < 1) ∧ ∀ i, (r () (dst i)).val < Y

lemma near_narrow (w : G → ℕ) (hY : γ⁻¹ < Y) {Z : ℝ} (hZ : Y<Z) :
    Near w hY (Narrow G Z) := by
  intro D hD
  have he := eventually_all.mpr fun i => fourier_inside w D hY i hZ
  filter_upwards [bigger,he] with x hx hh
  exact ⟨tune_small w hD hY hx,hh⟩

lemma global_pair (r : Radii Unit (Var G)) (ho : ∀ i, 1 < (r () i).val)
    (he : ∀ i, γ⁻¹ < (r () (dst i)).val) :
    ∃ Y Z, Global r Y ∧ Global r Z ∧ Y<Z := by
  have ht : ∀ᶠ z : ℝ in 𝓝[>] γ⁻¹, ∀ i, z < (r () (dst i)).val :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (he i))
  obtain ⟨Z,hZ,h⟩ := (ht.and (show ∀ᶠ z : ℝ in 𝓝[>] γ⁻¹, γ⁻¹ < z from self_mem_nhdsWithin)).exists
  obtain ⟨Y,ha,hb⟩ := exists_between h
  exact ⟨Y,Z,⟨ho,ha,fun i => hb.trans (hZ i)⟩,⟨ho,h,hZ⟩,hb⟩

end DSWBlock.Phase.Design

end

end zBdProbe
