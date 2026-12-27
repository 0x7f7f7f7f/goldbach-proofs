import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup103CoPower

section zRdSlope

/-! First-order tie breaking at a limiting radius using integral weights. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Grid Forms DSWBlock.Phase.Count
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}

def degreeZ (w : I → ℤ) (m : Index I) := ∑ i, w i * m i
def stretchBy (v : I → ℝ) (w : I → ℤ) (x : ℝ) (i : I) := v i * x ^ w i

lemma degree_add (w : I → ℤ) (m n : Index I) : degreeZ w (m+n)=degreeZ w m+degreeZ w n := by
  simp [degreeZ,mul_add,sum_add_distrib]

lemma degree_mul (w : I → ℤ) (c : ℕ) (m : Index I) : degreeZ w (c • m)=c * degreeZ w m := by
  simp [degreeZ,smul_eq_mul,mul_sum,mul_left_comm]

lemma degree_coord (w : I → ℤ) (i : I) : degreeZ w (coord i) = w i := by
  simp [degreeZ,coord]

lemma value_stretch (v : I → ℝ) (w : I → ℤ) {x : ℝ} (hx : 0<x) (m : Index I) :
    value (stretchBy v w x) m = value v m * x ^ degreeZ w m := by
  simp only [value,degreeZ,stretchBy,mul_pow,prod_mul_distrib]
  congr 1
  generalize (univ : Finset I) = T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih => rw [prod_insert hi,sum_insert hi,zpow_add₀ hx.ne',zpow_mul,zpow_natCast,ih]

lemma size_stretch (v : I → ℝ) (w : I → ℤ) {x : ℝ} (hx : 0<x) (a : K) (m : Index I) (i : I) :
    sizeTerm (stretchBy v w x) a m i = sizeTerm v a m i * x ^ degreeZ w m := by
  rw [sizeTerm,sizeTerm,value_stretch v w hx,←mul_assoc]

lemma cont_stretch (v : I → ℝ) (w : I → ℤ) (i : I) :
    ContinuousAt (fun x => stretchBy v w x i) 1 := by
  unfold stretchBy
  exact continuousAt_const.mul (continuousAt_id.zpow₀ _ (Or.inl one_ne_zero))

@[simp] lemma stretch_one (v : I → ℝ) (w : I → ℤ) : stretchBy v w 1=v := by
  funext i;simp [stretchBy]

end DSWBlock.Phase.Design

end

end zRdSlope

section zRdTie

/-! Breaking ties in all Euler derivatives with a common perturbation. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Grid Forms DSWBlock.Phase.Count
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}

def Wins (v : I → ℝ) (w : I → ℤ) (a : A → K) (W : A → Index I) (i : I) (l : A) :=
  γ⁻¹ < sizeTerm v (a l) (W l) i ∧ ∀ t, t≠l →
    sizeTerm v (a t) (W t) i < sizeTerm v (a l) (W l) i ∨
    (sizeTerm v (a t) (W t) i ≤ sizeTerm v (a l) (W l) i ∧ degreeZ w (W t)<degreeZ w (W l))

lemma bigger : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x := self_mem_nhdsWithin

lemma power_cont (s : ℤ) : ContinuousAt (fun x : ℝ => x^s) 1 :=
  continuousAt_id.zpow₀ s (Or.inl one_ne_zero)

lemma Wins.leads {v : I → ℝ} {w : I → ℤ} (h : Wins v w a W i l) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, Leads (stretchBy v w x) a W i l := by
  let c := fun t => sizeTerm v (a t) (W t) i
  let f := fun t (x : ℝ) => c t * x ^ degreeZ w (W t)
  have hc (t) : ContinuousAt (f t) 1 := continuousAt_const.mul (power_cont _)
  have hn : ∀ᶠ x : ℝ in 𝓝[>] 1, γ⁻¹ < f l x :=
    (hc l).continuousWithinAt.eventually (lt_mem_nhds (by simpa [f,c] using h.1))
  have ht : ∀ᶠ x : ℝ in 𝓝[>] 1, ∀ t, t≠l → f t x < f l x := by
    refine eventually_all.mpr fun t => ?_
    by_cases he : t=l
    · exact Eventually.of_forall fun _ h => (h he).elim
    rcases h.2 t he with hs|⟨hs,hd⟩
    · have h' := (hc t).eventually_lt (hc l) (by simpa [f,c] using hs)
      exact (h'.filter_mono nhdsWithin_le_nhds).mono fun _ hh _ => hh
    filter_upwards [bigger] with x hx _
    have hp : 0<c l := (zero_lt_one.trans gamma_one).trans h.1
    exact (mul_le_mul_of_nonneg_right hs (zpow_pos (zero_lt_one.trans hx) _).le).trans_lt
      (mul_lt_mul_of_pos_left (zpow_lt_zpow_right₀ hx hd) hp)
  filter_upwards [bigger,hn,ht] with x hx h₁ h₂
  unfold Leads
  simp only [size_stretch _ _ (zero_lt_one.trans hx)]
  exact ⟨h₁,h₂⟩

end DSWBlock.Phase.Design

end

end zRdTie

section zRdBalance

/-! Fiber radii and the two opposite triangular directions. -/
noncomputable section
open Finset Dwork TgfqtLongProof TgfqtLongProof.EvalSum FullMoment Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Design
open TgfqtLongProof.EvalSum.Action Forms DSWBlock.Phase.Count
open Grid hiding powers
open DSWBlock.Phase.Germ hiding value
open DSWBlock.Cover.Coords
variable [BasePrime] {I A J G : Type} [Fintype I] [Fintype A] [Fintype G]
  {d n q k M : ℕ} {S : Finset I} {r : Radii J I} {j : J} {i : I}
  {a : A → K} {W : A → Index I} {l : A}
variable {w : G → ℕ} {L₀ : Coeff G (FQ d)} {Y : ℝ} {u v : G}

def baseline (G : Type) (Y : ℝ) : Var G → ℝ := fill (fun _ => 1) (fun _ => 1) (fun _ => Y)
def inward (w : G → ℕ) : Var G → ℤ :=
  fill (fun _ => 1) (fun i => 4+3*(w i:ℤ)) (fun i => 3*(w i:ℤ))
def outward (w : G → ℕ) : Var G → ℤ :=
  fill (fun _ => 1) (fun i => -(4+3*(w i:ℤ))) (fun i => 3*(w i:ℤ))

def lifted (L₀ : Coeff G (FQ d)) (t : Label G) := teich d (coeff L₀ t)

lemma baseline_label (Y : ℝ) (q : ℕ) (t : Label G) :
    value (baseline G Y) (powers q t)=Y := by
  rcases t with ⟨b,i⟩|⟨a,i,j⟩ <;>
    simp only [powers,value_add,value_smul,value_coord] <;>
    simp [baseline,fill,dst,src,base]

lemma unit_label (L₀ : Coeff G (FQ d)) (b : Bool) (i : G) :
    ‖Design.lifted L₀ (.inl (b,i))‖=1 := by
  apply lifted_unit
  cases b <;>simp [Cover.Coords.coeff]

lemma base_coords (q : ℕ) (t : Label G) (i : Var G) :
    sizeTerm (baseline G Y) (Design.lifted L₀ t) (powers q t) i =
      ‖((powers q t i):K)‖ * ‖Design.lifted L₀ t‖ * Y := by
  rw [sizeTerm,baseline_label]

lemma up_height (hq : 3<q) (a : Off) : (height q a : ℤ) ≤ 2*(q:ℤ) := by
  cases a <;>simp [height] <;>omega

lemma down_height (a : Off) (h : Cover.Coords.rising (Cover.Coords.part a)=false) : (height q a : ℤ) ≤ 2 := by
  cases a <;>simp [Cover.Coords.part,Cover.Coords.rising,height] at *

end DSWBlock.Phase.Design

end

end zRdBalance

section zRdOrder

/-! Integer degrees in the original two triangular coordinate systems. -/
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

def upper (a : Off) := Cover.Coords.rising (part a)
def num (q : ℕ) (a : Off) := if upper a then q else 1

lemma diag_degree (w : G → ℕ) (q : ℕ) (b : Bool) (i : G) :
    degreeZ (inward w) (powers q (.inl (b,i))) =
      3*(w i:ℤ)+(if b then (q:ℤ) else 1)*(4+3*(w i:ℤ)) := by
  cases b <;>simp only [powers,degree_add,degree_mul,degree_coord] <;>
    simp [inward,fill,dst,src]

lemma off_degree (w : G → ℕ) (q : ℕ) (a : Off) (i j : G) :
    degreeZ (inward w) (powers q (.inr (a,i,j))) =
      3*(w i:ℤ)+((num q a:ℤ)*(4+3*(w j:ℤ))+height q a) := by
  simp only [powers,degree_add,degree_mul,degree_coord]
  simp [inward,fill,dst,src,base,num,upper] <;> split <;> simp_all

lemma diag_src (q : ℕ) (b : Bool) (i j : G) :
    powers q (.inl (b,i)) (src j)=if j=i then (if b then q else 1) else 0 := by
  simp only [powers,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp [src,dst,coord]

lemma diag_dst (q : ℕ) (b : Bool) (i j : G) :
    powers q (.inl (b,i)) (dst j)=if j=i then 1 else 0 := by
  simp only [powers,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp [src,dst,coord]

lemma off_src (q : ℕ) (a : Off) (i j k : G) :
    powers q (.inr (a,i,j)) (src k)=if k=j then num q a else 0 := by
  simp only [powers,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases he : k=j <;>simp [he,num,upper,src,dst,base,coord]
  cases a <;> simp [Cover.Coords.rising,part]

lemma off_dst (q : ℕ) (a : Off) (i j k : G) :
    powers q (.inr (a,i,j)) (dst k)=if k=i then 1 else 0 := by
  simp only [powers,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp [src,dst,base,coord]

end DSWBlock.Phase.Design

end

end zRdOrder

section zRdDirections

/-! Strict inequalities between the degrees of contributing terms. -/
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

lemma up_degree (hq : 3<q) (hw : ∀ i, w i ≤ 2) (a : Off) (i j : G)
    (h : if upper a then w j < w i else w i < w j) :
    degreeZ (inward w) (powers q (.inr (a,i,j))) <
      degreeZ (inward w) (powers q (.inl (true,i))) := by
  rw [off_degree,diag_degree]
  have hq' : 3<(q:ℤ) := by omega
  have hi := hw i
  have hj := hw j
  cases ha : upper a
  · have ht := down_height (q:=q) a ha
    simp only [num,ha,Bool.false_eq_true,↓reduceIte,Nat.cast_one,one_mul]
    nlinarith
  have ht := up_height hq a
  simp only [num,ha,↓reduceIte] at h ⊢
  have hi' : (w j:ℤ)+1≤w i := by omega
  nlinarith

lemma down_degree (q : ℕ) (a : Off) (i j : G)
    (ha : upper a=false) (h : w i < w j) :
    degreeZ (inward w) (powers q (.inr (a,i,j))) <
      degreeZ (inward w) (powers q (.inl (false,j))) := by
  rw [off_degree,diag_degree]
  have ht := down_height (q:=q) a ha
  simp only [num,ha,Bool.false_eq_true,↓reduceIte,Nat.cast_one,one_mul]
  omega

lemma source_degree (w : G → ℕ) (i : G) (hq : 3<q) :
    degreeZ (inward w) (powers q (.inl (false,i))) <
      degreeZ (inward w) (powers q (.inl (true,i))) := by
  rw [diag_degree,diag_degree]
  simp only [Bool.false_eq_true,↓reduceIte]
  have hq' : 3<(q:ℤ) := by omega
  nlinarith

end DSWBlock.Phase.Design

end

end zRdDirections

section zRdPivot

/-! Disjoint derivative pivots on the two matrix tuples. -/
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

def ground (G : Type) : Finset (Var G) := {base false,base true}
def pivot (q : ℕ) : Var G → Index (Var G)
  | .inl _ => 0
  | .inr (.inl i) => coord (dst i)
  | .inr (.inr i) => q • coord (src i)

lemma sources (i : G) : src i ∉ ground G := by simp [ground,src,base]
lemma targets (i : G) : dst i ∉ ground G := by simp [ground,dst,base]
lemma grounds (G : Type) (b : Bool) : base b ∈ ground G := by cases b <;>simp [ground]

lemma pivot_zero (q : ℕ) (i : Var G) (b : Bool) : pivot q i (base b)=0 := by
  rcases i with j|j|j <;>simp only [pivot,Pi.smul_apply,smul_eq_mul] <;>
    simp [src,dst,base,coord]

lemma pivot_unique {q : ℕ} {i j t : Var G} (h : pivot q i t ≠ 0) (h' : pivot q j t ≠ 0) :
    i=j := by
  rcases i with i|i|i <;>rcases j with j|j|j <;>
    simp only [pivot,Pi.smul_apply,smul_eq_mul,coord] at h h' <;>
    simp [src,dst] at h h' <;>grind

lemma pivot_eq (q : ℕ) (i : G) :
    powers q (.inl (false,i)) = coord (src i)+pivot q (src i) ∧
    powers q (.inl (true,i)) = coord (dst i)+pivot q (dst i) := by
  simp [powers,pivot,dst,src,add_comm]

end DSWBlock.Phase.Design

end

end zRdPivot

section zRdDivide

/-! Surviving exponents have individual degree below q and vanish on the Fourier variables. -/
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

def axes (q : ℕ) (i : Var G) := pos ∅ (pivot q i)

lemma axes_vertical (G : Type) [Fintype G] (q : ℕ) : Vertical (ground G) (axes q) := by
  intro i _ t ht
  simp only [ground,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl <;>simp [axes,pivot_zero]

lemma axes_disjoint (G : Type) [Fintype G] (q : ℕ) : DisjointAt ∅ (ground G) (axes q) := by
  intro i _ j _ hn t _
  simp only [axes,pos_at,Nat.cast_eq_zero]
  exact or_iff_not_imp_left.mpr fun h => Classical.byContradiction fun h' => hn (pivot_unique h h')

lemma misses {u : Grid.L (∅:Finset I)} {i : I}
    (h : ¬∃ x, pos ∅ (q • coord i)+x=u) : u.val i < q := by
  by_contra! he
  apply h
  rw [divides]
  intro j _
  simp only [pos_at,Pi.smul_apply,smul_eq_mul,coord]
  by_cases e : j=i
  · simpa [e] using he
  simpa [e] using u.property j (notMem_empty j)

lemma survivors (u : Grid.L (∅:Finset (Var G))) (h : u ∈ Dense.region (mask (axes q)) (ground G)) (i : G) :
    u.val (dst i)=0 ∧ u.val (src i)<q := by
  have he : ¬∃ x, pos ∅ (1 • coord (dst i))+x=u := by
    rw [one_smul]
    exact h _ (sources i)
  have h₁ := misses he
  have h₂ := u.property (dst i) (notMem_empty _)
  exact ⟨by omega,misses (i:=src i) (q:=q) (h _ (targets i))⟩

end DSWBlock.Phase.Design

end

end zRdDivide

section zRdCut

/-! The small power grid in the original quotient and the line cut on a branch. -/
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

lemma axes_small (G : Type) [Fintype G] (q : ℕ) :
    SmallGrid (ground G) (axes q) src q := by
  intro x hx he
  refine ⟨fun i => (x.val (src i)).toNat,fun i => ?_,?_⟩
  · have hp := x.property (src i) (notMem_empty _)
    have hs := (survivors x hx i).2
    change (x.val (src i)).toNat < q
    omega
  funext t
  simp only [Grid.powers,Grid.nat]
  rcases t with b|i|i
  · have hb := he _ (grounds G b)
    change x.val (.inl b)=0 at hb
    simp [src,hb]
  · simp [src,Finsupp.single_apply]
  have ht := (survivors x hx i).1
  change x.val (.inr (.inr i))=0 at ht
  simp [src,ht]

lemma axes_line (G : Type) [Fintype G] : LineCut (ground G) (axes 1) := by
  intro x
  constructor
  · intro h t ht
    rcases t with b|i|i
    · exact (ht (grounds G b)).elim
    · change x.val (src i)=0
      have hp := x.property (src i) (notMem_empty _)
      have hs := (survivors x h i).2
      omega
    exact (survivors x h i).1
  intro h t ht ha
  have he := divides.mp ha
  rcases t with b|i|i
  · exact (ht (grounds G b)).elim
  · have hd := he (dst i) (notMem_empty _)
    rw [h _ (targets i)] at hd
    simp [axes,pivot,coord,dst] at hd
  have hd := he (src i) (notMem_empty _)
  rw [h _ (sources i)] at hd
  simp [axes,pivot,coord,src] at hd

end DSWBlock.Phase.Design

end

end zRdCut

section zRdCore

/-! A leading term of unit coefficient beats nonunits or lower degree terms. -/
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

lemma original_win (hY : γ⁻¹ < Y) {i : Var G} {l : Label G}
    (hl : powers q l i=1) (he : ‖lifted L₀ l‖=1)
    (h : ∀ t, t≠l → Cover.Coords.coeff L₀ t≠0 → powers q t i≠0 →
      ‖(powers q t i:K)‖ < 1 ∨ degreeZ (inward w) (powers q t)<degreeZ (inward w) (powers q l)) :
    Wins (baseline G Y) (inward w) (lifted L₀) (powers q) i l := by
  have hy := (zero_lt_one.trans gamma_one).trans hY
  unfold Wins
  rw [base_coords,hl,Nat.cast_one,norm_one,he,one_mul,one_mul]
  refine ⟨hY,fun t ht => ?_⟩
  rw [base_coords]
  by_cases ha : Cover.Coords.coeff L₀ t=0
  · left;simp [lifted,ha,hy]
  by_cases hb : powers q t i=0
  · left;simp [hb,hy]
  have hn : ‖lifted L₀ t‖=1 := lifted_unit ha
  rw [hn,mul_one]
  rcases h t ht ha hb with h'|h'
  · exact Or.inl (mul_lt_of_lt_one_left hy h')
  exact Or.inr ⟨mul_le_of_le_one_left hy.le (norm_natCast_padicComplex_le_one _ _),h'⟩

lemma allowed (hs : Cover.Coords.Shape L₀ w) {a : Off} {i j : G}
    (h : Cover.Coords.coeff L₀ (.inr (a,i,j)) ≠ 0) :
    if Cover.Coords.rising (part a) then w j < w i else w i < w j := by
  exact hs.direction (part a) i j (fun e => h (by rw [Cover.Coords.coeff,e,mul_zero]))

end DSWBlock.Phase.Design

end

end zRdCore

section zRdOriginal

/-! Both derivative pivots of the global phase are strictly dominant near the limiting radius. -/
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

lemma primary_dst (hY : γ⁻¹ < Y) (hs : Cover.Coords.Shape L₀ w) (hq : 3<q) (i : G) :
    Wins (baseline G Y) (inward w) (lifted L₀) (powers q) (dst i) (.inl (true,i)) := by
  apply original_win hY (by simp [diag_dst]) (unit_label ..)
  rintro (⟨b,j⟩|⟨a,j,k⟩) hn ha hb
  · rw [diag_dst] at hb
    split at hb
    · subst j
      cases b
      · exact Or.inr (source_degree w i hq)
      exact (hn rfl).elim
    exact (hb rfl).elim
  rw [off_dst] at hb
  split at hb
  · subst j
    exact Or.inr (up_degree hq hs.bound a i k (allowed hs ha))
  exact (hb rfl).elim

lemma primary_src (hY : γ⁻¹ < Y) (hs : Cover.Coords.Shape L₀ w) (hq : ‖(q:K)‖ < 1) (j : G) :
    Wins (baseline G Y) (inward w) (lifted L₀) (powers q) (src j) (.inl (false,j)) := by
  apply original_win hY (by simp [diag_src]) (unit_label ..)
  rintro (⟨b,i⟩|⟨a,i,k⟩) hn ha hb
  · rw [diag_src] at hb ⊢
    by_cases h : j=i
    · subst i
      cases b
      · exact (hn rfl).elim
      left;simpa using hq
    simp [h] at hb
  rw [off_src] at hb ⊢
  by_cases h : j=k
  · subst k
    have he := allowed hs ha
    change (if upper a then w j < w i else w i < w j) at he
    cases hh : upper a
    · simp only [hh,Bool.false_eq_true,↓reduceIte] at he
      exact Or.inr (down_degree q a i j hh he)
    left;simpa [num,hh] using hq
  simp [h] at hb

end DSWBlock.Phase.Design

end

end zRdOriginal

section zRdSlice

/-! A common family of admissible radii for the affine fibers. -/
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

structure Slice (L₀ : Coeff G (FQ d)) (q : ℕ) (H : ℝ) (v : Var G → ℝ) : Prop where
  outer : ∀ i, 1 < v i
  small : ∀ t, value v (powers q t) < H
  sources : ∀ i, Leads v (lifted L₀) (powers q) (src i) (.inl (false,i))
  targets : ∀ i, Leads v (lifted L₀) (powers q) (dst i) (.inl (true,i))

def stretch (w : G → ℕ) (Y x : ℝ) := stretchBy (baseline G Y) (inward w) x

lemma stretch_base (w : G → ℕ) (Y x : ℝ) (b : Bool) : stretch w Y x (base b)=x := by
  simp [stretch,stretchBy,baseline,inward,base,fill]

lemma stretch_large (w : G → ℕ) (hY : 1<Y) {x : ℝ} (hx : 1<x) (i : Var G) :
    1 < stretch w Y x i := by
  rcases i with b|i|i
  · exact (stretch_base w Y x b).symm ▸ hx
  · change 1<1*x^(4+3*(w i:ℤ))
    rw [one_mul]
    exact one_lt_zpow₀ hx (by omega)
  change 1<Y*x^(3*(w i:ℤ))
  exact hY.trans_le (le_mul_of_one_le_right (by linarith) (one_le_zpow₀ hx.le (by omega)))

lemma continuous_value (v : I → ℝ) (w : I → ℤ) (m : Index I) :
    ContinuousAt (fun x => value (stretchBy v w x) m) 1 :=
  by
    unfold value
    generalize (univ : Finset I)=T
    induction T using Finset.induction_on with
    | empty => simp;exact continuousAt_const
    | @insert i T hi ih =>
      simp only [prod_insert hi]
      exact ((cont_stretch v w i).pow _).mul ih

end DSWBlock.Phase.Design

end

end zRdSlice

section zRdAdmit

/-! The admissible slices accumulate at the limiting radii. -/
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

lemma admissible (hY : γ⁻¹ < Y) {H : ℝ} (hH : Y < H)
    (hs : Cover.Coords.Shape L₀ w) (hd : 0<d) (hq : 3<pz^d) :
    ∀ᶠ x : ℝ in 𝓝[>] 1, Slice L₀ (pz^d) H (stretch w Y x) := by
  have h₁ : ∀ᶠ x : ℝ in 𝓝[>] 1, ∀ t : Label G, value (stretch w Y x) (powers (pz^d) t)<H := by
    refine eventually_all.mpr fun t => ?_
    exact (continuous_value _ _ _).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa only [stretch_one,baseline_label] using hH))
  have h₂ := eventually_all.mpr fun i => (primary_src hY hs (card_small hd) i).leads
  have h₃ := eventually_all.mpr fun i => (primary_dst hY hs hq i).leads
  filter_upwards [bigger,h₁,h₂,h₃] with x hx hh hl ht
  exact ⟨stretch_large w (gamma_one.trans hY) hx,hh,hl,ht⟩

lemma full_outer (v : I → PosReal) (h : ∀ i, 1<(v i).val) {j : J}
    (hv : ∀ i, r j i=v i) : Outer r := by
  have hh : ∀ᶠ x : ℝ in 𝓝[>] 1, ∀ i, x < (v i).val := by
    exact eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (h i))
  obtain ⟨b,hb,hb'⟩ := (bigger.and hh).exists
  exact ⟨j,b,hb,fun i => by rw [hv];exact (hb' i).le⟩

end DSWBlock.Phase.Design

end

end zRdAdmit

section zRdAffine

/-! The ordinary phase has the specified small grid and vanishes below its fiber dimension. -/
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

variable {H : ℝ} {v₀ : Var G → ℝ}

def singleR (h : Slice L₀ q H v₀) : Radii Unit (Var G) :=
  fun _ i => ⟨v₀ i,zero_lt_one.trans (h.outer i)⟩

lemma Slice.separate (h : Slice L₀ q H v₀) :
    Separated (lifted L₀) (powers q) (singleR h) (ground G) (axes q) := by
  refine ⟨axes_disjoint G q,?_⟩
  intro t ht
  have he : eps ∅ t=pos ∅ (coord t) := by simp [eps]
  rw [he]
  rcases t with b|i|i
  · exact (ht (grounds G b)).elim
  · refine ⟨.inl (false,i),dominant_of_leads (fun _ => h.sources i),?_⟩
    rw [(pivot_eq q i).1]
    exact Subtype.ext (funext fun j => by simp [axes,src,dst])
  refine ⟨.inl (true,i),dominant_of_leads (fun _ => h.targets i),?_⟩
  rw [(pivot_eq q i).2]
  exact Subtype.ext (funext fun j => by simp [axes,src,dst])

lemma good_teich (hd : 0<d) : GoodLift (teich d) := by
  refine ⟨lift_inj,lift_bound,?_⟩
  rw [field_count hd one_pos,pow_one,sub_eq_add_neg]
  have h := card_small hd
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simpa using h.ne),
      norm_neg,norm_one,max_eq_right h.le]

lemma var_count (G : Type) [Fintype G] :
    Fintype.card (Var G) = #(ground G)+2*Fintype.card G := by
  have he : #(ground G)=2 := by simp [ground,base]
  rw [he,Fintype.card_sum,Fintype.card_sum,Fintype.card_bool]
  omega

end DSWBlock.Phase.Design

end

end zRdAffine

section zRdRoutes

/-! The ordinary phase is reduced to constructing analytic continuations between grid points. -/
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

def Routes (L₀ : Coeff G (FQ d)) :=
  ∀ (e : Order (Var G)) (r : Radii Unit (Var G)), (∀ i, 1 < (r () i).val) →
    (∀ i, γ⁻¹ < (r () (dst i)).val) →
    ∃ P : ∀ x, GridPoint (mvPhase (lifted L₀) (powers (pz^d))) e (ground G) r src (teich d) x,
      ∀ z t x, Journey (P x).toProbe (P (step L₀ z t x)).toProbe

lemma affine_data (hY : γ⁻¹ < Y) {x : ℝ} (hx : 1<x)
    (h : Slice L₀ (pz^d) (maxDist pz) (stretch w Y x))
    (hd : 0<d) {c : ℕ} (ha : Access L₀ c) (hR : Routes L₀) :
    Nonempty (AffineData (Cover.Coords.coeff L₀) (powers (pz^d)) (2*Fintype.card G) c) := by
  let e := Fintype.equivFin (Var G)
  have ht : Outer (singleR h) := full_outer (j:=()) (singleR h ()) h.outer (fun _ => rfl)
  have ht' (i : G) : γ⁻¹ < (singleR h () (dst i)).val := by
    change γ⁻¹ < Y*x^(3*(w i:ℤ))
    exact hY.trans_le (le_mul_of_one_le_right ((zero_lt_one.trans gamma_one).trans hY).le
      (one_le_zpow₀ hx.le (by omega)))
  obtain ⟨P,hP⟩ := hR e (singleR h) h.outer ht'
  have hu := axes_small G (pz^d)
  have hg : Fintype.card (FQ d)=pz^d := by rw [field_count hd one_pos,pow_one]
  rw [←hg] at hu
  have hu' : SmallGrid (ground G) (axes (pz^d)) src (Fintype.card (FQ d)) := by rw [hg];rwa [hg] at hu
  refine ⟨lifted L₀,e,singleR h,by simp [lifted,teich],?_,even_two_mul _,?_,ht,
    affine_vanish h.separate ht (var_count G),?_⟩
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_bool];omega
  · exact speed_of_upper (fun _ => stretch w Y x) (fun _ i => (h.outer i).le)
      (fun _ _ => le_rfl) (fun _ => h.small)
  exact path_detection hu' (good_teich hd) h.separate (axes_vertical G _) P (ha P hP) (var_count G)

end DSWBlock.Phase.Design

end

end zRdRoutes
