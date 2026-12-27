import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup098PdPolynomialApprox
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup076GenerateRepeat

section zPdBranch

/-! One test suffices at a simple branch of the horizontal family. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {A' : Type} [Fintype A'] {a' : A' → K} {W' : A' → Index I}
    {σ : I → Pol I} {m' : I → L (∅:Finset I)}
    (P : Stage (conn a W r ∅) e B (region (mask m) B))
    (Q : Stage (conn a' W' t ∅) e B (region (mask m') B))

lemma red_line (h : LineCut B m) (x : Space r ∅) (u : L (∅:Finset I))
    (hu : (red P x).val u ≠ 0) : Along B u :=
  (h u).mp (by_contra fun hn => hu ((P.proj x).property.1 u hn))

lemma red_one (h : LineCut B m) : red P (oneRow r) = oneRow r := by
  apply P.recover
  intro u hu
  have h₀ : u ≠ 0 := fun he => hu ((h u).mpr fun i _ => by rw [he,zero_at])
  simp [oneRow,h₀]

def sample : Space r ∅ →ₗ[K] K where
  toFun x := (red P x).val 0
  map_add' x y := by rw [map_add,Submodule.coe_add,Pi.add_apply]
  map_smul' c x := by rw [map_smul];rfl

lemma sample_one (h : LineCut B m) : sample P (oneRow r)=1 := by
  change (red P _).val _=_
  rw [red_one P h]
  simp [oneRow]

lemma sample_only (H : Separated a W r B m) (hp : Vertical B m)
    (h : LineCut B m) (x : Space r ∅) (hx : P.proj x ∈ ZeroSpace P.op B)
    (hz : sample P x=0) : P.proj x=0 := by
  have hb : AtOrigin B (red P x) := by
    intro u hu
    by_contra hn
    have he : u=0 := by
      refine Subtype.ext (funext fun i => ?_)
      by_cases hi : i∈B
      · exact hu i hi
      exact red_line P h x u hn i hi
    rw [he] at hn
    exact hn hz
  exact congrArg Subtype.val (horizontal_zero P H hp ⟨_,hx⟩ hb)

lemma sample_factors (C : Draw r t σ) (ht : Translation B σ)
    (he : mvPhase a' W'=aeval σ (mvPhase a W)) (g : Separated a W r B m) (x : Space r ∅) :
    sample Q (C.T x) = sample Q (C.T (red P x)) := by
  exact congrArg (fun y => (enter _ _ y).val 0) (C.factors P Q ht he g x)

end DSWBlock.Phase.Grid

end

end zPdBranch

section zPdProbe

/-! A linear functional obtained by restricting to a simple branch. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {A' : Type} [Fintype A'] {a' : A' → K} {W' : A' → Index I}
    {σ : I → Pol I} {m' : I → L (∅:Finset I)}
    (P : Stage (conn a W r ∅) e B (region (mask m) B))
    (Q : Stage (conn a' W' t ∅) e B (region (mask m') B))

structure Probe (e : Order I) (B : Finset I) (r : Radii Unit I) (p : Pol I) where
  D : Type
  [finite : Fintype D]
  a : D → K
  W : D → Index I
  m : I → L (∅:Finset I)
  s : Radii Unit I
  σ : I → Pol I
  draw : Draw r s σ
  vert : Translation B σ
  phase : mvPhase a W=aeval σ p
  sep : Separated a W s B m
  base : Vertical B m
  line : LineCut B m
  proj : Stage (conn a W s ∅) e B (region (mask m) B)

instance {p : Pol I} (T : Probe e B r p) : Fintype T.D := T.finite

variable {p : Pol I}

def Probe.read (F : Probe e B r p) : Space r ∅ →ₗ[K] K :=
  (sample F.proj).comp F.draw.T

structure Endpoint (F G : Probe e B r p) where
  τ : I → Pol I
  draw : Draw F.s G.s τ
  vert : Translation B τ
  match₀ : ∀ i, aeval τ (F.σ i)=G.σ i

variable {F G : Probe e B r p}

lemma Endpoint.phase (E : Endpoint F G) : mvPhase G.a G.W=aeval E.τ (mvPhase F.a F.W) := by
  rw [F.phase,sub_relation E.match₀,G.phase]

lemma Endpoint.value (E : Endpoint F G) (x : Space r ∅) :
    G.read x = sample G.proj (E.draw.T (red F.proj (F.draw.T x))) := by
  rw [← sample_factors F.proj G.proj E.draw E.vert E.phase F.sep,Draw.comp _ _ G.draw E.match₀]
  rfl

lemma Endpoint.origin (E : Endpoint F G) (h : ∀ i ∈ B, E.τ i=0) (x : Space r ∅) :
    G.read x=F.read x := by
  rw [E.value,E.draw.evaluate h _ (red_line F.proj F.line _),map_smul,sample_one _ G.line,
    smul_eq_mul,mul_one]
  rfl

end DSWBlock.Phase.Grid

end

end zPdProbe

section zPdTravel

/-! Exact propagation of vanishing along polynomial paths and their concatenations. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {A' : Type} [Fintype A'] {a' : A' → K} {W' : A' → Index I}
    {σ : I → Pol I} {m' : I → L (∅:Finset I)}
    (P : Stage (conn a W r ∅) e B (region (mask m) B))
    (Q : Stage (conn a' W' t ∅) e B (region (mask m') B))

variable {p : Pol I} {G H : Probe e B r p}

def Segment (G H : Probe e B r p) : Prop :=
  ∃ (F : Probe e B r p) (E : Endpoint F G), (∀ i ∈ B, E.τ i=0) ∧ Nonempty (Endpoint F H)

abbrev Journey (G H : Probe e B r p) := Relation.ReflTransGen Segment G H

lemma Segment.travel {G H : Probe e B r (mvPhase a W)}
    (h : Segment G H) (g : Separated a W r B m) (x : ZeroSpace P.op B)
    (hx : G.read (enter _ _ x.val)=0) : H.read (enter _ _ x.val)=0 := by
  obtain ⟨F,E,hE,⟨D⟩⟩ := h
  rw [E.origin hE] at hx
  have he := F.draw.horizontal P F.proj F.vert F.phase g x
  have hz := sample_only F.proj F.sep F.base F.line _ he hx
  rw [D.value,red,LinearMap.comp_apply,hz,map_zero,map_zero,map_zero]

lemma Journey.travel {G H : Probe e B r (mvPhase a W)}
    (h : Journey G H) (g : Separated a W r B m) (x : ZeroSpace P.op B)
    (hx : G.read (enter _ _ x.val)=0) : H.read (enter _ _ x.val)=0 := by
  induction h with
  | refl => exact hx
  | tail _ hs ih => exact hs.travel P g x ih

lemma Journey.path {F : Probe e B r p} (E : Endpoint F G) (hE : ∀ i ∈ B, E.τ i=0)
    (D : Endpoint F H) : Journey G H :=
  Relation.ReflTransGen.single ⟨F,E,hE,⟨D⟩⟩

end DSWBlock.Phase.Grid

end

end zPdTravel

section zPdDualPower

/-! Coefficient extraction on the multiplicative lift of the affine line. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {F : Type} [Field F] [Fintype F] (u : F →*₀ K)
    {k n : ℕ} {G : Type} [Fintype G]

def dual (k : ℕ) (x : F) : K :=
  if k=0 then if x=0 then 1 else 0
  else (u x ^ (Fintype.card F-1-k) -
    if x=0 then ∑ z, u z ^ (Fintype.card F-1-k) else 0)/((Fintype.card F:K)-1)

lemma dual_origin (k : ℕ) :
    ∑ x, dual u k x * u x ^ 0 = if k=0 then 1 else 0 := by
  by_cases h : k=0
  · simp [dual,h]
  simp [dual,h,←sum_div,sum_sub_distrib]

lemma dual_pos (hk : k≠0) (hn : n≠0) :
    ∑ x, dual u k x * u x ^ n =
      (∑ x, u x ^ (Fintype.card F-1-k+n))/((Fintype.card F:K)-1) := by
  simp only [dual,ite_eq_right hk,div_mul_eq_mul_div,sub_mul,ite_mul,zero_mul,
    ←sum_div,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,map_zero,zero_pow hn,mul_zero,
    sub_zero,pow_add]

lemma dual_dvd {q : ℕ} (hk : k < q) (hn : n < q) (hk' : k≠0) (hn' : n≠0) :
    q-1 ∣ q-1-k+n ↔ k=n := by
  constructor
  · intro h
    have ha := Nat.le_of_dvd (by omega) h
    obtain ⟨b,hb⟩ := h
    by_cases he : b≤1
    · have hf := Nat.mul_le_mul_left (q-1) he
      omega
    have hf := Nat.mul_le_mul_left (q-1) (by omega : 2 ≤ b)
    omega
  · rintro rfl
    rw [Nat.sub_add_cancel (by omega : k ≤ q-1)]

end DSWBlock.Phase.Grid

end

end zPdDualPower

section zPdDualNorm

/-! The affine interpolation matrix has an integral inverse. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {F : Type} [Field F] [Fintype F] (u : F →*₀ K)
    {k n : ℕ} {G : Type} [Fintype G]

variable {u}
lemma dual_norm (hu : ∀ x, ‖u x‖ ≤ 1) (hq : ‖(Fintype.card F:K)-1‖=1)
    (k : ℕ) (x : F) : ‖dual u k x‖ ≤ 1 := by
  unfold dual
  split
  · split <;>simp
  rw [norm_div,hq,div_one,sub_eq_add_neg]
  apply (IsUltrametricDist.norm_add_le_max ..).trans
  refine max_le ?_ ?_
  · rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hu x)
  rw [norm_neg]
  split
  · exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun z _ => by
      rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) (hu z)
  simp

lemma dual_exact (hi : Function.Injective u) (hq : ‖(Fintype.card F:K)-1‖=1)
    (hk : k < Fintype.card F) (hn : n < Fintype.card F) :
    ∑ x, dual u k x * u x ^ n = if k=n then 1 else 0 := by
  by_cases hn' : n=0
  · subst n; exact dual_origin ..
  by_cases hk' : k=0
  · simp [dual,hk',hn',Ne.symm hn']
  have hne : (Fintype.card F:K)-1≠0 := norm_ne_zero_iff.mp (by rw [hq];exact one_ne_zero)
  rw [dual_pos u hk' hn',geo_sum u hi,ite_eq_right (by omega : Fintype.card F-1-k+n ≠ 0)]
  by_cases he : k=n
  · rw [ite_eq_left ((dual_dvd hk hn hk' hn').mpr he),div_self hne,ite_eq_left he]
  rw [ite_eq_right (mt (dual_dvd hk hn hk' hn').mp he),zero_div,ite_eq_right he]

end DSWBlock.Phase.Grid

end

end zPdDualNorm

section zPdDualMany

/-! Multivariate recovery of all small powers by integral linear combinations. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {F : Type} [Field F] [Fintype F] (u : F →*₀ K)
    {k n : ℕ} {G : Type} [Fintype G]

def dualMany (m : G → ℕ) (x : G → F) : K := ∏ i, dual u (m i) (x i)
def mvValue (m : G → ℕ) (x : G → F) : K := ∏ i, u (x i) ^ m i

structure GoodLift (u : F →*₀ K) : Prop where
  injective : Function.Injective u
  small : ∀ x, ‖u x‖ ≤ 1
  unit : ‖(Fintype.card F:K)-1‖=1

variable {u}
lemma dualMany_norm (h : GoodLift u) (m : G → ℕ) (x : G → F) :
    ‖dualMany u m x‖ ≤ 1 := by
  rw [dualMany,norm_prod]
  simpa using prod_le_prod₀ (s:=univ) (fun i _ => norm_nonneg _) (fun i _ =>
    dual_norm h.small h.unit (m i) (x i))

lemma dualMany_exact (h : GoodLift u) {b c : G → ℕ}
    (hb : ∀ i, b i < Fintype.card F) (hc : ∀ i, c i < Fintype.card F) :
    ∑ x, dualMany u b x * mvValue u c x = if b=c then 1 else 0 := by
  simp only [dualMany,mvValue,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i x => dual u (b i) x * u x ^ c i)]
  by_cases he : b=c
  · subst c
    simp [dual_exact h.injective h.unit (hb _) (hb _)]
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact prod_eq_zero (mem_univ i) (by rw [dual_exact h.injective h.unit (hb _) (hc _),ite_eq_right hi])

lemma finite_strict {C : Type} {s : Finset C} {f : C → K} {R : ℝ} (hR : 0<R)
    (hf : ∀ i ∈ s, ‖f i‖ < R) : ‖∑ i ∈ s, f i‖ < R := by
  induction s using Finset.induction_on with
  | empty => simpa using hR
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt
      (hf a (mem_insert_self ..)) (ih (fun i hi => hf i (mem_insert_of_mem hi))))

end DSWBlock.Phase.Grid

end

end zPdDualMany

section zPdDualStable

/-! A strict perturbation of a collection of distinct small powers remains independent. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {F : Type} [Field F] [Fintype F] (u : F →*₀ K)
    {k n : ℕ} {G : Type} [Fintype G]

variable {u} {D : Type} {S : Finset D} {n : D → G → ℕ}

lemma dualMany_sum (h : GoodLift u) (hn : ∀ i ∈ S, ∀ j, n i j < Fintype.card F)
    (he : Set.InjOn n S) (c : D → K) {i : D} (hi : i ∈ S) :
    ∑ x, dualMany u (n i) x * (∑ l ∈ S, c l * mvValue u (n l) x) = c i := by
  simp only [mul_sum]
  rw [sum_comm,sum_eq_single i]
  · simp_rw [mul_left_comm (dualMany u _ _) (c i),←mul_sum]
    rw [dualMany_exact h (hn i hi) (hn i hi),ite_eq_left rfl,mul_one]
  · intro l hl hli
    simp_rw [mul_left_comm (dualMany u _ _) (c l),←mul_sum]
    rw [dualMany_exact h (hn i hi) (hn l hl),ite_eq_right (fun hh => hli (he hl hi hh.symm)),mul_zero]
  exact fun hf => (hf hi).elim

lemma good_lift_test (h : GoodLift u) (hn : ∀ i ∈ S, ∀ j, n i j < Fintype.card F)
    (he : Set.InjOn n S) (c : D → K) (M : (G → F) → D → K)
    (hM : ∀ x, ∀ l ∈ S, ‖mvValue u (n l) x-M x l‖ < 1)
    (hz : ∀ x, ∑ l ∈ S, c l * M x l=0) : ∀ i ∈ S, c i=0 := by
  intro j hj
  by_contra hne
  obtain ⟨i,hi,hm⟩ := S.exists_max_image (fun l => ‖c l‖) ⟨j,hj⟩
  have hp := (norm_pos_iff.mpr hne).trans_le (hm j hj)
  refine lt_irrefl ‖c i‖ ?_
  conv => lhs;rw [←dualMany_sum h hn he c hi]
  apply finite_strict hp
  intro x _
  rw [norm_mul]
  apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (dualMany_norm h _ _))
  rw [←sub_zero (∑ l ∈ S, _),←hz x,←sum_sub_distrib]
  refine finite_strict hp fun l hl => ?_
  rw [←mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_right (hm l hl) (norm_nonneg _)).trans_lt
    (mul_lt_of_lt_one_right hp (hM x l hl))

end DSWBlock.Phase.Grid

end

end zPdDualStable

section zPdDisk

/-! Specialization of integral polynomial operators on a disk of radius less than one. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {F : Type} [Field F] [Fintype F] (u : F →*₀ K)
    {k n : ℕ} {G : Type} [Fintype G]

def Near (t : Radii Unit I) (p : Pol I) (c : K) :=
  ‖c‖ ≤ 1 ∧ ∀ x : Space t ∅, size () x ≤ 1 → size () (op t p x - c • x) < 1

variable {p q : Pol I} {c d : K}
lemma Near.cost (h : Near t p c) {x : Space t ∅} (hx : size () x ≤ 1) :
    size () (op t p x) ≤ 1 := by
  have hh := (size_add () (op t p x - c • x) (c • x)).trans
    (max_le (h.2 x hx).le ((size_smul ..).trans
      (mul_le_one₀ h.1 (size_nonneg ..) hx)))
  rwa [sub_add_cancel] at hh

lemma Near.mul (h : Near t p c) (g : Near t q d) : Near t (p*q) (c*d) := by
  refine ⟨(norm_mul c d).le.trans (mul_le_one₀ h.1 (norm_nonneg _) g.1),fun x hx => ?_⟩
  have he : op t (p*q) x - (c*d) • x =
      (op t p (op t q x) - c • op t q x) + c • (op t q x - d • x) := by
    rw [map_mul,Module.End.mul_apply,smul_sub,smul_smul,sub_add_sub_cancel]
  rw [he]
  apply (size_add ..).trans_lt
  refine max_lt (h.2 _ (g.cost hx)) ((size_smul ..).trans_lt ?_)
  exact (mul_le_of_le_one_left (size_nonneg ..) h.1).trans_lt (g.2 x hx)

lemma near_one : Near t 1 1 := by
  refine ⟨by simp,fun x _ => ?_⟩
  simp [size_zero]

lemma Near.pow (h : Near t p c) (n : ℕ) : Near t (p^n) (c^n) := by
  induction n with
  | zero => simpa using (near_one (t:=t))
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

lemma near_var (hi : (t () i).val < 1) (hc : ‖c‖ ≤ 1) :
    Near t (X i + C c) c := by
  refine ⟨hc, fun x hx => ?_⟩
  rw [map_add,LinearMap.add_apply,op_C,add_sub_cancel_right,op_X]
  have hv := (move t (eps ∅ i)).up_le () x
  change size () (Mult t (eps ∅ i) x) ≤ (weights t ∅ () (eps ∅ i)).val * size () x at hv
  rw [unitWeight] at hv
  exact hv.trans_lt ((mul_le_of_le_one_right (t () i).2.le hx).trans_lt hi)

end DSWBlock.Phase.Grid

end

end zPdDisk

section zPdDiskValue

/-! A branch test reduces to ordinary evaluation modulo the open unit ball. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {F : Type} [Field F] [Fintype F] (u : F →*₀ K)
    {k n : ℕ} {G : Type} [Fintype G]

lemma near_prod (f : G → Pol I) (c : G → K) (h : ∀ i, Near t (f i) (c i)) :
    Near t (∏ i, f i) (∏ i, c i) := by
  suffices ∀ S : Finset G, Near t (∏ i ∈ S, f i) (∏ i ∈ S, c i) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty];exact near_one
  | @insert i S hi ih => rw [prod_insert hi,prod_insert hi];exact (h i).mul ih

lemma oneRow_size (t : Radii Unit I) : size () (oneRow t) ≤ 1 := by
  have h := mon_size t () 0
  rw [mon,mult_zero] at h
  simpa [weights] using h

variable (P : Stage (conn a W r ∅) e B (region (mask m) B))
lemma sample_bound (x : Space r ∅) : ‖sample P x‖ ≤ size () x := by
  have h := (digit_le () (P.proj x) 0).trans (P.small () x)
  change ‖(P.proj x).val 0‖ ≤ _
  simpa [weights] using h

lemma sample_approx (h : LineCut B m) {p : Pol I} {c : K} (ha : Near r p c) :
    ‖c-sample P (realize r p)‖ < 1 := by
  have he := (sample_bound P _).trans_lt (ha.2 _ (oneRow_size r))
  rw [map_sub,map_smul,sample_one P h,smul_eq_mul,mul_one,norm_sub_rev] at he
  exact he

def mono (m : Index I) : Pol I := monomial (Finsupp.equivFunOnFinite.symm m) 1

lemma realize_mono (r : Radii Unit I) (u : Index I) :
    realize r (mono u)=mon r (pos ∅ u) := by
  have h : ⇑(Finsupp.equivFunOnFinite.symm u)=u :=
    Finsupp.equivFunOnFinite.apply_symm_apply _
  rw [mono,realize_monomial,h,one_smul]

lemma Probe.approx {p : Pol I} (F₀ : Probe e B r p) (u : Index I) {c : K}
    (h : Near F₀.s (aeval F₀.σ (mono u)) c) :
    ‖c-F₀.read (mon r (pos ∅ u))‖ < 1 := by
  rw [←realize_mono,Probe.read,LinearMap.comp_apply,F₀.draw.poly]
  exact sample_approx _ F₀.line h

end DSWBlock.Phase.Grid

end

end zPdDiskValue

section zPdGridColumns

/-! Small powers in any selected coordinates. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {F : Type} [Field F] [Fintype F] (u : F →*₀ K)
    {k n : ℕ} {G : Type} [Fintype G]

def powers (ι : G → I) (n : G → ℕ) : Index I :=
  ⇑(∑ j, Finsupp.single (ι j) (n j))

lemma powers_mono (ι : G → I) (n : G → ℕ) :
    mono (powers ι n) = ∏ j, X (ι j) ^ n j := by
  have ha (S : Finset G) :
      monomial (∑ j ∈ S, Finsupp.single (ι j) (n j)) (1:K) =
        ∏ j ∈ S, X (ι j) ^ n j := by
    induction S using Finset.induction_on with
    | empty => simp [←C_apply]
    | @insert j S hj ih =>
      rw [sum_insert hj,add_comm,monomial_add_single,ih,prod_insert hj,mul_comm]
  have he : Finsupp.equivFunOnFinite.symm (powers ι n) =
      ∑ j, Finsupp.single (ι j) (n j) := Finsupp.equivFunOnFinite.symm_apply_apply _
  rw [mono,he,ha]

variable {u}
structure GridPoint (p : Pol I) (e : Order I) (B : Finset I) (r : Radii Unit I)
    (ι : G → I) (u : F →*₀ K) (x : G → F) extends Probe e B r p where
  start : ∀ i ∈ B, σ i=0
  centered : ∀ j, σ (ι j)=X (ι j)+C (u (x j))
  disk : ∀ j, (s () (ι j)).val<1

lemma GridPoint.approx {p : Pol I} {x : G → F} {ι : G → I}
    (M : GridPoint p e B r ι u x) (h : GoodLift u) (n : G → ℕ) :
    ‖mvValue u n x - M.read (mon r (pos ∅ (powers ι n)))‖ < 1 := by
  apply M.toProbe.approx
  rw [powers_mono,map_prod]
  apply near_prod
  intro j
  rw [map_pow,aeval_X,M.centered]
  exact (near_var (M.disk j) (h.small _)).pow _

end DSWBlock.Phase.Grid

end

end zPdGridColumns

section zPdReadOrigin

/-! At a point of the origin grid only the polynomial with zero base exponent is seen. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {F : Type} [Field F] [Fintype F] (u : F →*₀ K)
    {k n : ℕ} {G : Type} [Fintype G]

lemma Draw.ignore {σ : I → Pol I} (C : Draw r t σ) (hσ : ∀ i ∈ B, σ i=0)
    {x : Space r ∅} (h : AtOrigin B x) : C.T x=0 := by
  refine Subtype.ext (funext fun v => ?_)
  change (∑' k, x.val (pos ∅ k) * (images t σ k).val v)=0
  refine (tsum_congr (g:=fun _ => (0:K)) ?_).trans tsum_zero
  intro k
  by_cases hc : ∀ i ∈ B, (pos ∅ k).val i=0
  · rw [h _ hc,zero_mul]
  push Not at hc
  obtain ⟨i,hi,hk⟩ := hc
  rw [image_zero (u:=k) (by simpa using hk : k i≠0) (hσ i hi),Submodule.coe_zero,
    Pi.zero_apply,mul_zero]

lemma truncate_sum (x : Space r ∅) (S : Finset (Index I)) :
    realize r (truncate x S)=∑ k ∈ S, x.val (pos ∅ k) • mon r (pos ∅ k) := by
  rw [truncate,map_sum]
  apply sum_congr rfl
  intro k _
  have he : ⇑(Finsupp.equivFunOnFinite.symm k)=k :=
    Finsupp.equivFunOnFinite.apply_symm_apply _
  rw [realize_monomial,he]

variable {u}
lemma GridPoint.read_sum {p : Pol I} {x : G → F} {ι : G → I}
    (M : GridPoint p e B r ι u x) (y : Space r ∅) (S : Finset (Index I))
    (h : ∀ w, (∀ i ∈ B, w.val i=0) → y.val w≠0 → nat w ∈ S) :
    M.read y=∑ k ∈ S, y.val (pos ∅ k) * M.read (mon r (pos ∅ k)) := by
  have he : AtOrigin B (y-realize r (truncate y S)) := by
    intro w hw
    rw [Submodule.coe_sub,Pi.sub_apply]
    have ht := truncated y S (nat w)
    rw [unpos] at ht
    rw [ht]
    split_ifs with hv
    · exact sub_self _
    rw [sub_zero]
    exact by_contra fun hn => hv (h w hw hn)
  have hz : M.read (y-realize r (truncate y S))=0 := by
    rw [Probe.read,LinearMap.comp_apply,M.draw.ignore M.start he,map_zero]
  rw [map_sub,truncate_sum,map_sum] at hz
  exact (sub_eq_zero.mp hz).trans (sum_congr rfl fun k _ => map_smul _ _ _)

end DSWBlock.Phase.Grid

end

end zPdReadOrigin

section zPdGridSupport

/-! The origin part of the global reduced module is supported on small powers. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {F : Type} [Field F] [Fintype F] (u : F →*₀ K)
    {k n : ℕ} {G : Type} [Fintype G]

def SmallGrid (B : Finset I) (m : I → L (∅:Finset I)) (ι : G → I) (q : ℕ) :=
  ∀ w ∈ region (mask m) B, (∀ i ∈ B, w.val i=0) →
    ∃ n : G → ℕ, (∀ j, n j < q) ∧ powers ι n=nat w

lemma grid_indices (q : ℕ) (ι : G → I) :
    ∃ (S : Finset (Index I)) (n : Index I → G → ℕ),
      (∀ k ∈ S, ∀ j, n k j<q) ∧ (∀ k ∈ S, powers ι (n k) = k) ∧ Set.InjOn n S ∧
      ∀ b : G → ℕ, (∀ i, b i < q) → powers ι b ∈ S := by
  let f : (G → Fin q) → Index I := fun b => powers ι (fun j => (b j).val)
  let S := univ.image f
  have h (k) (hk : k ∈ S) : ∃ n : G → ℕ, (∀ j, n j<q) ∧ powers ι n=k := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp hk
    exact ⟨fun j => (b j).val,fun j => (b j).isLt,rfl⟩
  choose! n hn he using h
  refine ⟨S,n,hn,he,fun b hb c hc hbc => ?_,fun b hb =>
    mem_image.mpr ⟨fun i => ⟨b i,hb i⟩,mem_univ _,rfl⟩⟩
  exact (he b hb).symm.trans ((congrArg (powers ι) hbc).trans (he c hc))

end DSWBlock.Phase.Grid

end

end zPdGridSupport

section zPdGridInject

/-! Joint detection of every origin coefficient by the local differential tests. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {F : Type} [Field F] [Fintype F] (u : F →*₀ K)
    {k n : ℕ} {G : Type} [Fintype G]

variable {u} {p : Pol I} {ι : G → I}

lemma SmallGrid.detect (H : SmallGrid B m ι (Fintype.card F)) (hu : GoodLift u)
    (M : ∀ x, GridPoint p e B r ι u x)
    (y : Rows (weights r ∅) (region (mask m) B))
    (hz : ∀ x, (M x).read (enter _ _ y)=0) : AtOrigin B (enter _ _ y) := by
  obtain ⟨S,n,hn,he,hi,hS⟩ := grid_indices (Fintype.card F) ι
  let z := enter _ _ y
  have hmem (w : L (∅:Finset I)) (hw : ∀ i ∈ B, w.val i=0)
      (h : z.val w≠0) : nat w ∈ S := by
    have hg : w ∈ region (mask m) B := by_contra fun he => h (y.property.1 w he)
    obtain ⟨b,hb,he⟩ := H w hg hw
    rw [←he]
    exact hS b hb
  have htest := good_lift_test hu hn hi (fun k => z.val (pos ∅ k))
    (fun x k => (M x).read (mon r (pos ∅ k)))
    (fun x l hl => by
      have h := (M x).approx hu (n l)
      rw [he l hl] at h
      exact h)
    (fun x => ((M x).read_sum z S hmem).symm.trans (hz x))
  intro w hw
  by_contra h
  have ha := htest (nat w) (hmem w hw h)
  rw [unpos] at ha
  exact h ha

end DSWBlock.Phase.Grid

end

end zPdGridInject

section zPdGridTravel

/-! One linear test per component of the path graph bounds the horizontal dimension. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)
open Forms Forms.Koszul
variable {e : Order I} {d : ℕ} {h : I}
open MvPolynomial
variable {a W} {J' : Type} {t : Radii J' I} {j : J} {j' : J'}
    {B : Finset I} {m : I → L (∅:Finset I)}
open Filter Topology
variable {r s t v : Radii Unit I}
variable {F : Type} [Field F] [Fintype F] (u : F →*₀ K)
    {k n : ℕ} {G : Type} [Fintype G]

variable {u} {ι : G → I} {c : ℕ} {p : Pol I}

def Reaches (M : ∀ x, GridPoint p e B r ι u x) (c : ℕ) :=
  ∃ R : Fin c → (G → F), ∀ x, ∃ i, Journey (M (R i)).toProbe (M x).toProbe

theorem path_bound (H : SmallGrid B m ι (Fintype.card F)) (hu : GoodLift u)
    (g : Separated a W r B m) (hp : Vertical B m)
    (M : ∀ x, GridPoint (mvPhase a W) e B r ι u x)
    (h : Reaches M c) : HorizontalBound (conn a W r ∅) B m e c := by
  obtain ⟨R,hR⟩ := h
  intro P
  let E := (enter _ _).comp (ZeroSpace P.op B).subtype
  let T := LinearMap.pi fun i => (M (R i)).read.comp E
  refine ⟨T,fun x y hxy => sub_eq_zero.mp ?_⟩
  apply horizontal_zero P g hp (x-y)
  refine H.detect hu M (x-y).val fun v => ?_
  obtain ⟨i,hi⟩ := hR v
  apply hi.travel P g (x-y)
  rw [Submodule.coe_sub,map_sub,map_sub]
  exact sub_eq_zero.mpr (congrFun hxy i)

theorem path_detection (H : SmallGrid B m ι (Fintype.card F)) (hu : GoodLift u)
    (g : Separated a W r B m) (hp : Vertical B m)
    (M : ∀ x, GridPoint (mvPhase a W) e B r ι u x)
    (h : Reaches M c) {n : ℕ} (hd : Fintype.card I = #B+n) :
    Detect e (conn a W r ∅) n c :=
  detection g hd (path_bound H hu g hp M h)

end DSWBlock.Phase.Grid

end

end zPdGridTravel

section zDirPairs

/-! At any nonzero root the upper constants and the first lower shears generate independently of one other root. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

structure ShearGroup (H : Subgroup (SL K[X])) : Prop where
  up : ∀ x : K, high (C x) ∈ H
  dn : ∀ x : K, low (C x*X) ∈ H

def UpAt (H : Subgroup (SL K[X])) (a c : K) (g : SL K) :=
  ∃ A ∈ H, send (evalRingHom a) A=g ∧ ∃ x, send (evalRingHom c) A=high x

lemma UpAt.mul {g h : SL K} (hg : UpAt H a c g) (hh : UpAt H a c h) : UpAt H a c (g*h) := by
  obtain ⟨A,ha,rfl,x,hx⟩ := hg
  obtain ⟨B,hb,rfl,y,hy⟩ := hh
  exact ⟨_,H.mul_mem ha hb,send_mul ..,x+y,by rw [send_mul,hx,hy,high_add]⟩

lemma upAt_up (hg : ShearGroup H) (x : K) : UpAt H a c (high x) := by
  refine ⟨_,hg.up x,?_,x,?_⟩ <;> rw [send_high] <;> exact congrArg high eval_C

lemma pair_eval (x y a : K) :
    send (evalRingHom a) (low (C x*X) * high (C y) * low (C x*X)) =
      low (x*a)*high y*low (x*a) := by
  simp only [send_mul,send_high,send_low]
  change low (eval a _) * high (eval a _) * low (eval a _) = _
  rw [eval_mul,eval_C,eval_X,eval_C]

lemma high_conj {g : SL R} (h : (mat g).a=0) (x : R) :
    g*high x*g⁻¹=low (-(mat g).c^2*x) := by
  have hd := mat_det g
  simp [Arr.det,h] at hd
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [adj,h] <;> first | ring1 | linear_combination hd

lemma high_conj' {g : SL R} (h : (mat g).c=0) (x : R) :
    g*high x*g⁻¹=high ((mat g).a^2*x) := by
  have hd := mat_det g
  simp [Arr.det,h] at hd
  apply mat_ext
  (first | apply DSWBlock.Arr.ext | (apply Subtype.ext; apply DSWBlock.Arr.ext) | ext) <;> simp [adj,h] <;> first | ring1 | linear_combination hd

end Generate
end DSWBlock.Cover

end

end zDirPairs

section zDirChoose

/-! A shear whose lower-left entry vanishes at just the prescribed roots. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane Congruence
namespace Generate
variable {R : Type} [CommRing R] {K : Type} [Field K]
  {U V W P : K[X]} {a b c : K}
  {H : Subgroup (SL K[X])} {A B : SL K[X]} {M N : Arr K}

lemma choose_pair (ha : a≠0) (he : a≠c) (ht : (2:K)≠0) :
    ∃ d, c*(2+d*c)=0 ∧ a*(2+d*a)≠0 := by
  by_cases hc : c=0
  · exact ⟨0,by simp [hc],by simpa using mul_ne_zero ha ht⟩
  refine ⟨-2/c,by rw [div_mul_cancel₀ _ hc,add_neg_cancel,mul_zero],mul_ne_zero ha ?_⟩
  intro h
  apply he
  apply mul_left_cancel₀ ht
  have hm : (2+-2/c*a)*c=2*c-2*a := by field_simp;ring
  rw [h,zero_mul] at hm
  exact (sub_eq_zero.mp hm.symm).symm

lemma pair_c (x d : K) :
    (mat (low (1*x)*high d*low (1*x))).c=x*(2+d*x) := by simp;ring

lemma pair_move (hg : ShearGroup H) (ha : a≠0) (he : a≠c) (ht : (2:K)≠0) :
    ∃ A ∈ H, (mat (send (evalRingHom a) A)).c ≠ 0 ∧
      (mat (send (evalRingHom a) A)).a=0 ∧ (mat (send (evalRingHom c) A)).c=0 := by
  obtain ⟨d,hd,hn⟩ := choose_pair ha he ht
  let P := low (C (1:K)*X)*high (C d)*low (C (1:K)*X)
  let g := send (evalRingHom a) P
  have hf : (mat g).c≠0 := by rw [show g=_ from pair_eval 1 d a,pair_c];exact hn
  have hj : (mat (send (evalRingHom c) P)).c=0 := by rw [pair_eval,pair_c,hd]
  let z := -(mat g).a/(mat g).c
  have hp : P ∈ H := H.mul_mem (H.mul_mem (hg.dn _) (hg.up _)) (hg.dn _)
  refine ⟨_,H.mul_mem (hg.up z) hp,?_⟩
  have hom (k : K) : evalRingHom k (C z)=z := eval_C
  simp only [send_mul (evalRingHom a) (high (C z)) P,send_mul (evalRingHom c) (high (C z)) P,
    send_high,hom,mat_mul,mat_high,Arr.mul_c,Arr.mul_a,zero_mul,one_mul,zero_add,
    hj]
  change (mat g).c≠0 ∧ (mat g).a+z*(mat g).c=0 ∧ _
  exact ⟨hf,by rw [show z = -(mat g).a/(mat g).c from rfl,div_mul_cancel₀ _ hf,add_neg_cancel],trivial⟩

end Generate
end DSWBlock.Cover

end

end zDirChoose
