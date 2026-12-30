import Conjectures.GeneralizedRamanujan.LeviPureClosure.Proof13

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

local instance (priority := 100) {A : Type} [Ring A] : LieRing A := LieRing.ofAssociativeRing

theorem cor_action (i j : SimpleIndex D) :
    ∃ d : ℂ, star d = d ∧ br (cor C i) (pos C j) = d • pos C j ∧
      br (cor C i) (neg C j) = (-d) • neg C j := by
  obtain ⟨t,ht⟩ := cor_torus C i
  have he (z) : asGL m (D.target.t (t z)) = exponentialUnit (lin (cor C i)) z := by
    rw [ht,expMatrix,MulEquiv.apply_symm_apply]
  obtain ⟨d,hd⟩ := torus_eigen_exists he (pinned_positive (C := C) j)
  obtain ⟨b,hb⟩ := torus_eigen_exists he ((lines C).root j)
  change br (cor C i) (pos C j) = d • pos C j at hd
  change br (cor C i) (neg C j) = b • neg C j at hb
  have e : d * (pos C j * neg C j).trace = (cor C i * cor C j).trace := by
    rw [← smul_eq_mul,← Matrix.trace_smul,← Matrix.smul_mul,← hd,trace_br]; rfl
  have f : b * (pos C j * neg C j).trace = -(cor C i * cor C j).trace := by
    rw [Matrix.trace_mul_comm (pos C j),← smul_eq_mul,← Matrix.trace_smul,
      ← Matrix.smul_mul,← hb,trace_br,show br (neg C j) (pos C j) = -cor C j from
        (neg_sub _ _).symm,Matrix.mul_neg,Matrix.trace_neg]
  have hn := (pos_trace C j).ne'
  obtain ⟨H,hp,ha⟩ := common_cartan D
  have hr := trace_reality (torus_transfer C i H ha) (torus_transfer C j H ha) hp
  have hs : star (pos C j * neg C j).trace = (pos C j * neg C j).trace :=
    Complex.conj_eq_iff_im.mpr (by have k := (Complex.pos_iff.mp (pos_trace C j)).2;simpa using k.symm)
  refine ⟨d,mul_right_cancel₀ hn ?_,hd,?_⟩
  · rw [← e,star_mul,hs,mul_comm] at hr
    exact hr
  · have eq : b = -d := mul_right_cancel₀ hn (by rw [f,neg_mul,e])
    rwa [eq] at hb

theorem cross (i j : SimpleIndex D) (h : i ≠ j) : br (pos C i) (neg C j) = 0 :=
  sub_eq_zero.mpr (distinct_commute (borel_signs D) h (pinned_positive (C := C) i)
    ((lines C).root j)).eq

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

abbrev DoubleMat (m : ℕ) := Square m × Square m
def up (i : SimpleIndex D) : DoubleMat m := (pos C i,(neg C i)ᴴ)
def dn (i : SimpleIndex D) : DoubleMat m := (neg C i,(pos C i)ᴴ)
def axis (i : SimpleIndex D) : DoubleMat m := (cor C i,(cor C i)ᴴ)
def rev (X : DoubleMat m) : DoubleMat m := (X.2ᴴ,X.1ᴴ)
def comm (X Y : DoubleMat m) := X*Y-Y*X

theorem rev_rev (X : DoubleMat m) : rev (rev X) = X := by simp [rev]
theorem rev_up (i : SimpleIndex D) : rev (up C i) = dn C i := by simp [rev,up,dn]
theorem rev_dn (i : SimpleIndex D) : rev (dn C i) = up C i := by simp [rev,up,dn]
theorem rev_axis (i : SimpleIndex D) : rev (axis C i) = axis C i := by simp [rev,axis]
theorem rev_smul (c : ℂ) (X : DoubleMat m) : rev (c • X) = star c • rev X := by
  simp [rev]
theorem rev_comm (X Y : DoubleMat m) : rev (comm X Y) = -comm (rev X) (rev Y) := by
  simp [rev,comm,neg_sub]
theorem comm_up_dn (i : SimpleIndex D) : comm (up C i) (dn C i) = axis C i := by
  simp [comm,up,dn,axis,cor,br]
theorem comm_cross (i j : SimpleIndex D) (h : i ≠ j) : comm (up C i) (dn C j) = 0 := by
  apply Prod.ext
  · exact cross C i j h
  · have k := congrArg Matrix.conjTranspose (cross C j i h.symm)
    simpa [comm,up,dn,br] using k
theorem comm_axis (i j : SimpleIndex D) :
    ∃ d : ℂ, star d = d ∧ comm (axis C i) (up C j) = d • up C j ∧
      comm (axis C i) (dn C j) = (-d) • dn C j := by
  obtain ⟨d,hd,he,hf⟩ := cor_action C i j
  have a : comm (axis C i) (up C j) = d • up C j := by
    apply Prod.ext
    · exact he
    · have k := congrArg Matrix.conjTranspose hf
      simpa [comm,axis,up,br,hd,neg_sub] using congrArg Neg.neg k
  refine ⟨d,hd,a,?_⟩
  have k := congrArg rev a
  simpa [hd,rev_smul,rev_comm,rev_axis,rev_up] using congrArg Neg.neg k

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

def compatible (H : Square m) : Submodule ℂ (DoubleMat m) :=
  { carrier := {X | adj H X.1 X.2ᴴ}, add_mem' := by
      intro X Y h k
      change X.1ᴴ * H = H * X.2ᴴ at h
      change Y.1ᴴ * H = H * Y.2ᴴ at k
      simp [adj,Matrix.add_mul,Matrix.mul_add,h,k]
    zero_mem' := by simp [adj]
    smul_mem' := by
      intro c X h
      change X.1ᴴ * H = H * X.2ᴴ at h
      simp [adj,h] }

def value (X : DoubleMat m) : ℂ := (X.1 * X.2ᴴ).trace

theorem positive_value {H : Square m} (hp : H.PosDef) {X : DoubleMat m}
    (h : X ∈ compatible H) (hn : X ≠ 0) : 0 < value X := by
  change adj H X.1 X.2ᴴ at h
  apply h.trace_pos hp
  intro he
  apply hn
  refine Prod.ext he ?_
  have k : X.2ᴴ = 0 := hp.isUnit.mul_right_inj.mp (by rw [← h,he];simp)
  simpa using congrArg Matrix.conjTranspose k

def axes := Submodule.span ℂ (Set.range (axis C))

theorem axes_positive {X : DoubleMat m} (h : X ∈ axes C) (hn : X ≠ 0) : 0 < value X := by
  obtain ⟨H,hp,ha⟩ := common_cartan D
  apply positive_value hp _ hn
  suffices axes C ≤ compatible H from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change adj H (cor C i) (cor C i)ᴴᴴ
  rw [Matrix.conjTranspose_conjTranspose]
  exact torus_transfer C i H ha

theorem rank_positive (i : SimpleIndex D) {X : DoubleMat m}
    (h : X ∈ Submodule.span ℂ ({up C i,dn C i,axis C i} : Set (DoubleMat m)))
    (hn : X ≠ 0) : 0 < value X := by
  obtain ⟨H,⟨hp,ha⟩,ht⟩ := rank_metric C i
  apply positive_value hp _ hn
  refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ _ ≤ compatible H) h
  rintro _ (rfl|rfl|rfl)
  · change adj H (up C i).1 (up C i).2ᴴ
    simpa [up] using ha
  · change adj H (dn C i).1 (dn C i).2ᴴ
    simpa [dn] using ha.swap hp
  · change adj H (axis C i).1 (axis C i).2ᴴ
    simpa [axis] using torus_transfer C i H ht

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

inductive Word : Weight r → DoubleMat m → Prop
  | single (i : SimpleIndex D) : Word i.val (up C i)
  | more (i : SimpleIndex D) {w X} : Word w X → X ≠ 0 →
      Word (i.val+w) (comm (up C i) X)

def plus := Submodule.span ℂ {X | ∃ w, Word C w X}

theorem word_mem {w X} (h : Word C w X) : X ∈ plus C :=
  Submodule.subset_span ⟨w,h⟩

theorem jac (X Y Z : DoubleMat m) :
    comm X (comm Y Z) = comm (comm X Y) Z + comm Y (comm X Z) := by
  unfold comm
  noncomm_ring

theorem skew (X Y : DoubleMat m) : comm X Y = -comm Y X := (neg_sub _ _).symm

theorem comm_scale (X Y : DoubleMat m) (d : ℂ) : comm X (d • Y) = d • comm X Y := by
  simp [comm,smul_sub]

theorem scale_comm (X Y : DoubleMat m) (d : ℂ) : comm (d • X) Y = d • comm X Y := by
  simp [comm,smul_sub]

theorem comm_span {S : Set (DoubleMat m)} {A : Submodule ℂ (DoubleMat m)} {X : DoubleMat m}
    (h : ∀ Y ∈ S, comm X Y ∈ A) {Y} (hy : Y ∈ Submodule.span ℂ S) : comm X Y ∈ A := by
  induction hy using Submodule.span_induction with
  | mem y k => exact h y k
  | zero => simp [comm]
  | add a b _ _ u v =>
    rw [show comm X (a+b) = comm X a + comm X b by unfold comm;noncomm_ring]
    exact A.add_mem u v
  | smul d y _ k => rw [comm_scale];exact A.smul_mem d k

theorem axis_word (i : SimpleIndex D) {w X} (h : Word C w X) :
    ∃ d : ℂ, comm (axis C i) X = d • X := by
  induction h with
  | single j =>
    obtain ⟨d,_,he,_⟩ := comm_axis C i j
    exact ⟨d,he⟩
  | more j _ _ ih =>
    obtain ⟨d,_,he,_⟩ := comm_axis C i j
    obtain ⟨b,hb⟩ := ih
    exact ⟨d+b,by rw [jac,he,hb,scale_comm,comm_scale,add_smul]⟩

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

def upper := plus C ⊔ axes C

theorem raise_upper (i : SimpleIndex D) {X} (h : X ∈ upper C) :
    comm (up C i) X ∈ plus C := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  rw [show comm (up C i) (a+b) = comm (up C i) a + comm (up C i) b by unfold comm;noncomm_ring]
  apply (plus C).add_mem
  · refine comm_span ?_ ha
    rintro Y ⟨w,k⟩
    by_cases he : Y = 0
    · simp [he,comm]
    exact word_mem C (Word.more i k he)
  · refine comm_span ?_ hb
    rintro _ ⟨j,rfl⟩
    obtain ⟨d,_,he,_⟩ := comm_axis C j i
    rw [skew,he]
    exact (plus C).neg_mem ((plus C).smul_mem d (word_mem C (Word.single i)))

theorem lower_word (i : SimpleIndex D) {w X} (h : Word C w X) :
    comm (dn C i) X ∈ upper C := by
  induction h with
  | single j =>
    rw [skew]
    by_cases he : j = i
    · subst j
      rw [comm_up_dn]
      exact Submodule.mem_sup_right ((axes C).neg_mem (Submodule.subset_span ⟨i,rfl⟩))
    rw [comm_cross C _ _ he,neg_zero]
    exact (upper C).zero_mem
  | more j h _ ih =>
    rw [jac]
    apply Submodule.mem_sup_left
    apply (plus C).add_mem _ (raise_upper C j ih)
    rw [skew (dn C i)]
    by_cases he : j = i
    · subst j
      obtain ⟨d,hd⟩ := axis_word C i h
      rw [comm_up_dn,← neg_one_smul ℂ (axis C i),scale_comm,hd]
      exact (plus C).smul_mem _ ((plus C).smul_mem _ (word_mem C h))
    rw [comm_cross C _ _ he]
    simp [comm]

theorem lower_plus (i : SimpleIndex D) {X} (h : X ∈ plus C) :
    comm (dn C i) X ∈ upper C := by
  refine comm_span ?_ h
  rintro _ ⟨w,k⟩
  exact lower_word C i k

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

def pieces : Set (DoubleMat m) :=
  {X | (∃ w, Word C w X) ∨ (∃ w, Word C w (rev X)) ∨ X ∈ Set.range (axis C)}

def tri := Submodule.span ℂ (pieces C)

theorem upper_tri : upper C ≤ tri C := by
  apply sup_le
  · exact Submodule.span_mono (fun _ h => Or.inl h)
  · exact Submodule.span_mono (fun _ h => Or.inr (Or.inr h))

theorem tri_rev {X} (h : X ∈ tri C) : rev X ∈ tri C := by
  unfold tri at *
  induction h using Submodule.span_induction with
  | mem y k =>
    apply Submodule.subset_span
    rcases k with a|b|⟨i,rfl⟩
    · exact Or.inr (Or.inl (by rw [rev_rev];exact a))
    · exact Or.inl b
    · rw [rev_axis];exact Or.inr (Or.inr ⟨i,rfl⟩)
  | zero => rw [show rev (0 : DoubleMat m) = 0 by ext <;> simp [rev]];exact (tri C).zero_mem
  | add a b _ _ u v =>
    rw [show rev (a+b) = rev a + rev b by simp [rev]]
    exact (tri C).add_mem u v
  | smul c y _ k => rw [rev_smul];exact (tri C).smul_mem _ k

theorem tri_up (i : SimpleIndex D) {X} (h : X ∈ tri C) :
    comm (up C i) X ∈ tri C := by
  refine comm_span ?_ h
  rintro Y (⟨w,k⟩|⟨w,k⟩|⟨j,rfl⟩)
  · exact upper_tri C (Submodule.mem_sup_left (raise_upper C i
      (Submodule.mem_sup_left (word_mem C k))))
  · have e := tri_rev C (upper_tri C (lower_word C i k))
    rw [rev_comm,rev_dn,rev_rev] at e
    exact (tri C).neg_mem_iff.mp e
  · exact upper_tri C (Submodule.mem_sup_left (raise_upper C i
      (Submodule.mem_sup_right (Submodule.subset_span ⟨j,rfl⟩))))

theorem tri_dn (i : SimpleIndex D) {X} (h : X ∈ tri C) :
    comm (dn C i) X ∈ tri C := by
  have e := tri_rev C (tri_up C i (tri_rev C h))
  rw [rev_comm,rev_up,rev_rev] at e
  exact (tri C).neg_mem_iff.mp e

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration  Filter Topology
open Matrix hiding zpow_add
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

open AmbientModels
def graded (D : BasedDual G B r) (w : Weight r) (X : Square m) :=
  X ∈ lieSpace (neutral B) ∧ ∀ t, actMatrix (D.target.t t) X = (wtEval w t : ℂ) • X

def homogeneous (D : BasedDual G B r) (w : Weight r) (X : DoubleMat m) :=
  graded D w X.1 ∧ graded D (-w) X.2ᴴ

theorem graded.bracket {x y X Y} (hx : graded D x X) (hy : graded D y Y) :
    graded D (x+y) (br X Y) := by
  refine ⟨stable.commutator hx.1 hy.1,fun t => ?_⟩
  have e : wtEval (x+y) t = wtEval x t * wtEval y t := by
    simp [wtEval,zpow_add,Finset.prod_mul_distrib]
  change coordChange (D.target.t t) (X*Y-Y*X) = _
  rw [map_sub,map_mul,map_mul,e,Units.val_mul]
  change actMatrix (D.target.t t) X * actMatrix (D.target.t t) Y -
    actMatrix (D.target.t t) Y * actMatrix (D.target.t t) X = _
  rw [hx.2,hy.2,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
    smul_smul,smul_smul,mul_comm (wtEval y t : ℂ),← smul_sub]
  rfl

theorem homogeneous.comm_mem {x y X Y} (hx : homogeneous D x X) (hy : homogeneous D y Y) :
    homogeneous D (x+y) (comm X Y) := by
  refine ⟨hx.1.bracket hy.1,?_⟩
  rw [neg_add_rev]
  simpa [comm,br] using hy.2.bracket hx.2

theorem up_weight (i : SimpleIndex D) : homogeneous D i.val (up C i) := by
  refine ⟨⟨pos_lie C i,velocity_weight (pinned_positive (C := C) i)⟩,?_⟩
  change graded D _ (neg C i)ᴴᴴ
  rw [Matrix.conjTranspose_conjTranspose]
  exact ⟨neg_lie C i,velocity_weight ((lines C).root i)⟩

theorem word_weight {w X} (h : Word C w X) : homogeneous D w X := by
  induction h with
  | single i => exact up_weight C i
  | more i _ _ ih => exact (up_weight C i).comm_mem ih

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

theorem homogeneous.root {w X} (h : homogeneous D w X) (hn : X ≠ 0) (hw : w ≠ 0) :
    w ∈ rootWeights D := by
  by_cases e : X.1 = 0
  · have k : X.2ᴴ ≠ 0 := by
      intro f
      exact hn (Prod.ext e (by simpa using congrArg Matrix.conjTranspose f))
    have a : -w ∈ rootWeights D :=
      ⟨_,nonzero_weight_root h.2.1 k _ (neg_ne_zero.mpr hw) h.2.2⟩
    simpa using root_negative a
  exact ⟨_,nonzero_weight_root h.1.1 e _ hw h.1.2⟩

theorem word_height {H : Weight r →+ ℤ} (hh : PositiveHeight D H)
    {w X} (h : Word C w X) : 0 < H w := by
  induction h with
  | single i => exact hh _ i.property.1
  | more i _ _ ih => rw [map_add]; exact add_pos (hh _ i.property.1) ih

theorem word_borel {w X} (h : Word C w X) (hn : X ≠ 0) : BorelWeight D w := by
  obtain ⟨H,hh⟩ := community_height D
  have hp := word_height C hh h
  have hw : w ≠ 0 := by intro e;rw [e,map_zero] at hp;omega
  rcases borel_signs D w ((word_weight C h).root hn hw) with k|k
  · exact k
  have a := hh _ k
  rw [map_neg] at a
  omega

theorem word_simple {w X} (h : Word C w X) (i : SimpleIndex D) (he : w = i.val) :
    X = up C i := by
  cases h with
  | single j => rw [show j = i from Subtype.ext he]
  | more j k hn => exact (i.property.2 ⟨_,_,j.property.1,word_borel C k hn,by rw [he]⟩).elim

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

def tagged (w : Weight r) (X : DoubleMat m) : Prop :=
  Word C w X ∨ Word C (-w) (rev X) ∨ (w = 0 ∧ X ∈ Set.range (axis C))

def component (w : Weight r) := Submodule.span ℂ {X | tagged C w X}

theorem zero_component : component C 0 ≤ axes C := by
  obtain ⟨H,hh⟩ := community_height D
  apply Submodule.span_le.mpr
  rintro X (a|b|⟨_,h⟩)
  · have k := word_height C hh a
    simp at k
  · have k := word_height C hh b
    simp at k
  · exact Submodule.subset_span h

theorem simple_component (i : SimpleIndex D) :
    component C i.val ≤ Submodule.span ℂ ({up C i,dn C i,axis C i} : Set (DoubleMat m)) := by
  obtain ⟨H,hh⟩ := community_height D
  have hp := hh _ i.property.1
  apply Submodule.span_le.mpr
  rintro X (a|b|⟨h,_⟩)
  · rw [word_simple C a i rfl]
    exact Submodule.subset_span (by simp)
  · have k := word_height C hh b
    rw [map_neg] at k
    omega
  · rw [h,map_zero] at hp
    omega

theorem component_rev {w X} (h : X ∈ component C w) : rev X ∈ component C (-w) := by
  unfold component at *
  induction h using Submodule.span_induction with
  | mem y k =>
    apply Submodule.subset_span
    rcases k with a|b|⟨rfl,i,rfl⟩
    · exact Or.inr (Or.inl (by rw [rev_rev,neg_neg];exact a))
    · exact Or.inl b
    · rw [rev_axis];exact Or.inr (Or.inr ⟨neg_zero, i,rfl⟩)
  | zero => rw [show rev (0 : DoubleMat m) = 0 by ext <;> simp [rev]];exact (component C _).zero_mem
  | add a b _ _ u v =>
    rw [show rev (a+b) = rev a + rev b by simp [rev]]
    exact (component C _).add_mem u v
  | smul c y _ k => rw [rev_smul];exact (component C _).smul_mem _ k

theorem base_positive {w X} (h : X ∈ component C w) (hn : X ≠ 0)
    (hs : w = 0 ∨ SimpleWeight D.target D.borel w ∨ SimpleWeight D.target D.borel (-w)) :
    0 < value X := by
  rcases hs with rfl|a|b
  · exact axes_positive C (zero_component C h) hn
  · exact rank_positive C ⟨w,a⟩ (simple_component C ⟨w,a⟩ h) hn
  · have k : rev X ≠ 0 := by
      intro e
      apply hn
      rw [← rev_rev X,e]
      ext <;> simp [rev]
    have hp := rank_positive C ⟨-w,b⟩ (simple_component C ⟨-w,b⟩ (component_rev C h)) k
    simpa [value,rev,Matrix.trace_mul_comm X.2ᴴ] using hp

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

open AmbientModels
theorem graded.add {x X Y} (h : graded D x X) (k : graded D x Y) : graded D x (X+Y) := by
  refine ⟨Submodule.add_mem _ h.1 k.1,fun t => ?_⟩
  change coordChange (D.target.t t) (X+Y) = _
  rw [map_add,smul_add]
  exact congrArg₂ (· + ·) (h.2 t) (k.2 t)

theorem graded.scale {x X} (h : graded D x X) (c : ℂ) : graded D x (c • X) := by
  refine ⟨Submodule.smul_mem _ _ h.1,fun t => ?_⟩
  change coordChange (D.target.t t) (c • X) = _
  rw [map_smul,smul_comm]
  exact congrArg (c • ·) (h.2 t)

theorem tag_grade {w X} (h : tagged C w X) : homogeneous D w X := by
  rcases h with a|b|⟨rfl,i,rfl⟩
  · exact word_weight C a
  · obtain ⟨l,k⟩ := word_weight C b
    exact ⟨by simpa [rev] using k,l⟩
  · have a : graded D 0 (cor C i) :=
      ⟨cor_lie C i,fun t => by simp [cor_fixed,wtEval]⟩
    exact ⟨a,by simpa [axis] using a⟩

theorem comp_grade {w X} (h : X ∈ component C w) : homogeneous D w X := by
  unfold component at h
  induction h using Submodule.span_induction with
  | mem y k => exact tag_grade C k
  | zero => simp [homogeneous,graded,actMatrix]
  | add a b _ _ u v =>
    exact ⟨u.1.add v.1,by simpa using u.2.add v.2⟩
  | smul c y _ k =>
    exact ⟨k.1.scale c,by simpa using k.2.scale (star c)⟩

theorem orthogonal {x y X Y} (a : homogeneous D x X) (b : homogeneous D y Y)
    (h : x ≠ y) : (X.1 * Y.2ᴴ).trace = 0 := by
  have e : rootTrace X.1 Y.2ᴴ = 0 := by
    by_contra k
    exact h (neg_injective (trace_weights a.1.2 b.2.2 k)).symm
  unfold rootTrace lin at e
  rw [← map_mul] at e
  exact (Matrix.trace_toLin'_eq _).symm.trans e

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration  Filter Topology
open Matrix hiding zpow_sub
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

open AmbientModels
theorem tri_eq : tri C = ⨆ w, component C w := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro X (⟨w,h⟩|⟨w,h⟩|a)
    · exact Submodule.mem_iSup_of_mem w (Submodule.subset_span (Or.inl h : tagged C w X))
    · exact Submodule.mem_iSup_of_mem (-w) (Submodule.subset_span
        (Or.inr (Or.inl (by rw [neg_neg];exact h)) : tagged C (-w) X))
    · exact Submodule.mem_iSup_of_mem 0 (Submodule.subset_span
        (Or.inr (Or.inr ⟨rfl,a⟩) : tagged C 0 X))
  · apply iSup_le
    intro w
    apply Submodule.span_mono
    rintro X (a|b|⟨_,h⟩)
    · exact Or.inl ⟨_,a⟩
    · exact Or.inr (Or.inl ⟨_,b⟩)
    · exact Or.inr (Or.inr h)

def turn (D : BasedDual G B r) (t : SplitPoints r ℂ) : DoubleMat m →ₗ[ℂ] DoubleMat m where
  toFun X := (coordChange (D.target.t t) X.1,
    (coordChange (D.target.t (barT t)⁻¹) X.2ᴴ)ᴴ)
  map_add' := by intros;simp
  map_smul' := by intros;simp

theorem turn_eigen {w X} (h : homogeneous D w X) (t : SplitPoints r ℂ) :
    turn D t X = (wtEval w t : ℂ) • X := by
  apply Prod.ext
  · exact h.1.2 t
  · change (actMatrix _ X.2ᴴ)ᴴ = (wtEval w t : ℂ) • X.2
    have e : wtEval (-w) (barT t)⁻¹ = wtEval w (barT t) := by
      simp [wtEval]
    rw [h.2.2,e,bar_weight,Matrix.conjTranspose_smul]
    change star (star (wtEval w t : ℂ)) • X.2ᴴᴴ = _
    simp

theorem different {x y : Weight r} (h : x ≠ y) :
    ∃ t : SplitPoints r ℂ, (wtEval x t : ℂ) ≠ (wtEval y t : ℂ) := by
  obtain ⟨t,ht⟩ := weight_onto (sub_ne_zero.mpr h) (Units.mk0 (2 : ℂ) (by norm_num))
  refine ⟨t,fun e => ?_⟩
  have k : wtEval (x-y) t = wtEval x t / wtEval y t := by
    simp [wtEval,zpow_sub,div_eq_mul_inv,Finset.prod_mul_distrib,Finset.prod_inv_distrib]
  rw [k,Units.ext e,div_self'] at ht
  have eq := congrArg Units.val ht
  norm_num at eq

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

def part (s : Finset (Weight r)) := ⨆ w ∈ s, component C w

theorem turn_part (s : Finset (Weight r)) (t : SplitPoints r ℂ) {X} (h : X ∈ part C s) :
    turn D t X ∈ part C s := by
  suffices part C s ≤ (part C s).comap (turn D t) from this h
  refine iSup₂_le fun w hw Y hy => ?_
  rw [Submodule.mem_comap,turn_eigen (comp_grade C hy)]
  exact (part C s).smul_mem _ (Submodule.mem_iSup_of_mem w
    (Submodule.mem_iSup_of_mem hw hy))

theorem extract_part (s : Finset (Weight r)) (w : Weight r) {X} (h : X ∈ part C s)
    (e : ∀ t, turn D t X = (wtEval w t : ℂ) • X) : X ∈ component C w := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty =>
    simp [part] at h
    rw [h];exact (component C w).zero_mem
  | @insert a s ha ih =>
    rw [part,Finset.iSup_insert] at h
    obtain ⟨Y,hy,Z,hz,rfl⟩ := Submodule.mem_sup.mp h
    have f (t) := turn_eigen (comp_grade C hy) t
    by_cases he : w = a
    · subst a
      refine (component C w).add_mem hy (ih hz ?_)
      intro t
      specialize e t
      rw [map_add,f,smul_add] at e
      exact add_left_cancel e
    · obtain ⟨t,ht⟩ := different he
      let d : ℂ := (wtEval w t : ℂ) - (wtEval a t : ℂ)
      have hd : d ≠ 0 := sub_ne_zero.mpr ht
      have k : d • (Y+Z) ∈ part C s := by
        unfold d
        rw [sub_smul,← e,map_add,f,smul_add,add_sub_add_left_eq_sub]
        exact (part C s).sub_mem (turn_part C s _ hz) ((part C s).smul_mem _ hz)
      have l := (part C s).smul_mem d⁻¹ k
      rw [inv_smul_smul₀ hd] at l
      exact ih l e

theorem extract_weight {w X} (h : X ∈ tri C) (e : homogeneous D w X) : X ∈ component C w := by
  rw [tri_eq,Submodule.mem_iSup_iff_exists_finset] at h
  obtain ⟨s,h⟩ := h
  exact extract_part C s w h (turn_eigen e)

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

theorem perpendicular (s : Finset (Weight r)) (w : Weight r) (hw : w ∉ s) {X Y}
    (hx : X ∈ component C w) (hy : Y ∈ part C s) :
    (X.1 * Y.2ᴴ).trace = 0 ∧ (Y.1 * X.2ᴴ).trace = 0 := by
  classical
  induction s using Finset.induction_on generalizing Y with
  | empty =>
    simp [part] at hy
    simp [hy]
  | @insert a s ha ih =>
    rw [part,Finset.iSup_insert] at hy
    obtain ⟨Z,hz,T,ht,rfl⟩ := Submodule.mem_sup.mp hy
    rw [Finset.mem_insert,not_or] at hw
    obtain ⟨l,k⟩ := ih hw.2 ht
    have f := comp_grade C hx
    have g := comp_grade C hz
    simp [Matrix.add_mul,Matrix.mul_add,l,k,orthogonal f g hw.1,orthogonal g f (Ne.symm hw.1)]

theorem value_add (s : Finset (Weight r)) (w : Weight r) (hw : w ∉ s) {X Y}
    (hx : X ∈ component C w) (hy : Y ∈ part C s) :
    value (X+Y) = value X + value Y := by
  obtain ⟨l,k⟩ := perpendicular C s w hw hx hy
  simp [value,Matrix.add_mul,Matrix.mul_add,l,k]

def AllPositive := ∀ w (X : DoubleMat m), X ∈ component C w → X ≠ 0 → 0 < value X

theorem tri_positive (h : AllPositive C) {X} (hx : X ∈ tri C) (hn : X ≠ 0) :
    0 < value X := by
  classical
  rw [tri_eq,Submodule.mem_iSup_iff_exists_finset] at hx
  obtain ⟨s,hs⟩ := hx
  induction s using Finset.induction_on generalizing X with
  | empty => simp at hs;exact (hn hs).elim
  | @insert a s ha ih =>
    rw [Finset.iSup_insert] at hs
    obtain ⟨Y,hy,Z,hz,rfl⟩ := Submodule.mem_sup.mp hs
    by_cases e : Y = 0
    · rw [e,zero_add] at hn ⊢
      exact ih hn hz
    by_cases f : Z = 0
    · rw [f,add_zero]
      exact h _ _ hy e
    rw [value_add C s a ha hy hz]
    exact add_pos (h _ _ hy e) (ih f hz)

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

theorem stays (S : Submodule ℂ (DoubleMat m)) (f g : ℝ → DoubleMat m)
    (hd : ∀ t, HasDerivAt f (g t) t) (h : f 0 ∈ S) (hg : ∀ t, g t ∈ S) (t : ℝ) :
    f t ∈ S := by
  by_contra hn
  obtain ⟨l,hl,hs⟩ := Submodule.exists_le_ker_of_notMem hn
  let p := l.toContinuousLinearMap.restrictScalars ℝ
  have k (x : ℝ) : HasDerivAt (fun y => p (f y)) 0 x := by
    have e : p (g x) = 0 := hs (hg x)
    rw [← e]
    exact p.hasFDerivAt.comp_hasDerivAt x (hd x)
  have a := is_const_of_deriv_eq_zero (fun x => (k x).differentiableAt) (fun x => (k x).deriv) t 0
  exact hl (a.trans (show p (f 0) = 0 from hs h))

theorem nil_flow (S : Submodule ℂ (DoubleMat m)) (A : End ℂ (DoubleMat m))
    (hn : IsNilpotent A) (hs : ∀ X ∈ S, A X ∈ S)
    (f : ℝ → DoubleMat m) (hd : ∀ t, HasDerivAt f (A (f t)) t) (h : f 0 ∈ S) :
    ∀ t, f t ∈ S := by
  obtain ⟨n,kn⟩ := hn
  have k : ∀ t, (A^n) (f t) ∈ S := by simp [kn]
  clear kn
  induction n with
  | zero => simpa using k
  | succ n ih =>
    apply ih
    have e (t : ℝ) : HasDerivAt (fun x => (A^n) (f x)) ((A^(n+1)) (f t)) t := by
      rw [pow_succ]
      exact ((LinearMap.toContinuousLinearMap (A^n : End ℂ _)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hd t)
    refine stays S _ _ e ?_ k
    clear ih k e
    induction n with
    | zero => exact h
    | succ n a => rw [pow_succ'];exact hs _ a

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

variable {b : Weight r} {u v : ℂ → GLPoints m ℂ} {T : TorusChart r (neutral B)}

theorem ray_right (hu : RootMap T (neutral B) b u) (z : ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => (u (z*x)).val) ((u (z*t)).val * (z • velocity u)) t := by
  have a := (show HasDerivAt (fun x : ℝ => (u (z*x)).val) (z • velocity u) (t-t) by
    simpa using ray_zero hu z).comp_sub_const t t
  have e (x : ℝ) : (u (z*t)).val * (u (z*(x-t : ℝ))).val = (u (z*x)).val := by
    rw [← Units.val_mul,← hu.2.2.1,Complex.ofReal_sub,mul_sub,add_sub_cancel]
  simpa only [e] using! a.const_mul (u (z*t)).val

theorem ray_act (hu : RootMap T (neutral B) b u) (z : ℂ) (X : Square m) (t : ℝ) :
    HasDerivAt (fun x : ℝ => actMatrix (u (z*x)) X)
      (br (z • velocity u) (actMatrix (u (z*t)) X)) t := by
  have k (x : ℝ) : (u (z*x))⁻¹ = u (-z*x) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hu.2.2.1,neg_mul,add_neg_cancel,hu.2.1]
  have a := ((ray_at hu z t).mul_const X).mul (ray_right hu (-z) t)
  simpa only [actMatrix,br,k,Pi.mul_def,neg_smul,Matrix.mul_neg,Matrix.mul_assoc,
    sub_eq_add_neg] using! a

theorem deriv_sharp {f : ℝ → Square m} {X : Square m} {t : ℝ} (e : HasDerivAt f X t) :
    HasDerivAt (fun s => (f s)ᴴ) Xᴴ t := by
  change HasDerivAt (fun s i j => star (f s j i)) (fun i j => star (X j i)) t
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    (hasDerivAt_pi.mp (hasDerivAt_pi.mp e j) i).star

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

def twins (g h : GLPoints m ℂ) (X : DoubleMat m) : DoubleMat m :=
  (actMatrix g X.1,(actMatrix h X.2ᴴ)ᴴ)

variable {b : Weight r} {u v : ℂ → GLPoints m ℂ} {T : TorusChart r (neutral B)}

theorem twin_deriv (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v)
    (z : ℂ) (X : DoubleMat m) (t : ℝ) :
    HasDerivAt (fun x : ℝ => twins (u (z*x)) (v (-star z*x)) X)
      (comm (z • (velocity u, (velocity v)ᴴ) : DoubleMat m)
        (twins (u (z*t)) (v (-star z*t)) X)) t := by
  have e := (ray_act hu z X.1 t).prodMk (deriv_sharp (ray_act hv (-star z) X.2ᴴ t))
  simpa only [twins,comm,Prod.fst_sub,Prod.snd_sub,Prod.fst_mul,Prod.snd_mul,
    Prod.smul_fst,Prod.smul_snd,br,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul,star_neg,star_star,neg_smul,Matrix.neg_mul,Matrix.mul_neg,
    neg_sub_neg] using! e

theorem twin_nil (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v) :
    IsNilpotent ((velocity u, (velocity v)ᴴ) : DoubleMat m) := by
  obtain ⟨a,ha⟩ := velocity_nilpotent hu
  obtain ⟨b,hb⟩ := velocity_nilpotent hv
  refine ⟨a+b,Prod.ext ?_ ?_⟩
  · change (velocity u)^(a+b) = 0
    rw [pow_add,ha,zero_mul]
  · change (velocity v)ᴴ^(a+b) = 0
    rw [← Matrix.conjTranspose_pow,pow_add,hb,mul_zero,Matrix.conjTranspose_zero]

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

variable {b : Weight r} {u v : ℂ → GLPoints m ℂ} {T : TorusChart r (neutral B)}

theorem root_move (hu : RootMap T (neutral B) b u) (hv : RootMap T (neutral B) (-b) v)
    (S : Submodule ℂ (DoubleMat m))
    (hs : ∀ X ∈ S, comm (velocity u,(velocity v)ᴴ) X ∈ S)
    (z : ℂ) (X : DoubleMat m) (hx : X ∈ S) :
    twins (u z) (v (star z))⁻¹ X ∈ S := by
  let A : DoubleMat m := z • (velocity u,(velocity v)ᴴ)
  let L := LinearMap.mulLeft ℂ A - LinearMap.mulRight ℂ A
  have ha : IsNilpotent A := (twin_nil hu hv).smul z
  have hl : IsNilpotent L := (LinearMap.commute_mulLeft_right A A).isNilpotent_sub
    (by rwa [LinearMap.isNilpotent_mulLeft_iff]) (by rwa [LinearMap.isNilpotent_mulRight_iff])
  have k (Y) (hy : Y ∈ S) : L Y ∈ S := by
    change comm (z • (velocity u,(velocity v)ᴴ)) Y ∈ S
    rw [scale_comm]
    exact S.smul_mem _ (hs Y hy)
  have e := nil_flow S L hl k _ (twin_deriv hu hv z X)
  have he : twins (u (z*(0:ℝ))) (v (-star z*(0:ℝ))) X ∈ S := by
    simpa [twins,hu.2.1,hv.2.1,actMatrix] using hx
  have hi : v (-star z) = (v (star z))⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [← hv.2.2.1,neg_add_cancel,hv.2.1])
  simpa only [Complex.ofReal_one,mul_one,hi] using e he 1

theorem twins_mul (g h a b : GLPoints m ℂ) (X : DoubleMat m) :
    twins (g*a) (h*b) X = twins g h (twins a b X) := by
  simp [twins,actMatrix,Matrix.mul_assoc]

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration  Filter Topology
open Matrix hiding mul_inv_rev
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

theorem rank_moves (i : SimpleIndex D) (s : RankOne) :
    ∀ X ∈ tri C, twins (rankLift C i s) (rankLift C i (dagger s))⁻¹ X ∈ tri C := by
  refine SL2.transvection_induction (fun a =>
    ∀ X ∈ tri C, twins (rankLift C i a) (rankLift C i (dagger a))⁻¹ X ∈ tri C) ?_ ?_ s
  · intro a b hab z X hx
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · change twins (rankLift C i (elementary z)) (rankLift C i (dagger (elementary z)))⁻¹ X ∈ tri C
      have e := rank_lower C i (star z)
      rw [star_star] at e
      rw [rank_upper,e]
      exact root_move (pinned_positive (C := C) i) ((lines C).root i) (tri C)
        (fun _ h => tri_up C i h) z X hx
    · rw [← dagger_elementary,dagger_twice,rank_lower,rank_upper]
      exact root_move ((lines C).root i) (by simpa using pinned_positive (C := C) i :
        RootMap D.target (neutral B) (- -i.val) (C.pin i.val)) (tri C)
        (fun _ h => tri_dn C i h) z X hx
    · exact (hab rfl).elim
  · intro a b ha hb X hx
    rw [dagger_mul,map_mul,map_mul,mul_inv_rev,twins_mul]
    exact ha _ (hb X hx)

def both (g : GLPoints m ℂ) := twins g g

theorem unitary_moves (i : SimpleIndex D) (s : RankOne)
    (hs : s.val ∈ Matrix.unitaryGroup (Fin 2) ℂ) {X} (h : X ∈ tri C) :
    both (rankLift C i s) X ∈ tri C := by
  have k := rank_moves C i s X h
  rwa [dagger_inv s hs,map_inv,inv_inv] at k

theorem both_value (g : GLPoints m ℂ) (X : DoubleMat m) : value (both g X) = value X := by
  unfold both twins value
  simp only [Matrix.conjTranspose_conjTranspose]
  exact trace_move g _ _

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

theorem act_product (g h : GLPoints m ℂ) (X : Square m) :
    actMatrix (g*h) X = actMatrix g (actMatrix h X) := by
  simp [actMatrix,Matrix.mul_assoc]

theorem reflect_grade {g : GLPoints m ℂ} (hg : g ∈ neutral B) {w y : Weight r}
    (k : ∀ t, ∃ s, g * D.target.t t * g⁻¹ = D.target.t s ∧ wtEval w s = wtEval y t)
    {X} (hx : graded D w X) : graded D y (actMatrix g⁻¹ X) := by
  refine ⟨stable _ ((neutral B).inv_mem hg) X hx.1,fun t => ?_⟩
  obtain ⟨s,h,e⟩ := k t
  rw [← act_product,show D.target.t t * g⁻¹ = g⁻¹ * D.target.t s by
    rw [← h,← mul_assoc,inv_mul_cancel_left],act_product,hx.2,e]
  simp [actMatrix]

theorem reflect_both {g : GLPoints m ℂ} (hg : g ∈ neutral B) {w y : Weight r}
    (k : ∀ t, ∃ s, g * D.target.t t * g⁻¹ = D.target.t s ∧ wtEval w s = wtEval y t)
    {X} (hx : homogeneous D w X) : homogeneous D y (both g⁻¹ X) := by
  refine ⟨reflect_grade hg k hx.1,?_⟩
  change graded D (-y) (actMatrix g⁻¹ X.2ᴴ)ᴴᴴ
  rw [Matrix.conjTranspose_conjTranspose]
  refine reflect_grade hg ?_ hx.2
  intro t
  obtain ⟨s,h,e⟩ := k t
  have a (b : Weight r) (x : SplitPoints r ℂ) : wtEval (-b) x = (wtEval b x)⁻¹ := by
    simp [wtEval,Finset.prod_inv_distrib]
  exact ⟨s,h,by rw [a,a,e]⟩

theorem reflection_unit : (reflection⁻¹).val ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have h : reflection.val ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Reynolds.reflection,Matrix.mul_apply,Fin.sum_univ_two]
  rw [← dagger_inv _ h]
  apply Matrix.mem_unitaryGroup_iff'.mpr
  change star (star (Reynolds.reflection.val)) * star (Reynolds.reflection.val) = 1
  rw [star_star]
  exact Matrix.mem_unitaryGroup_iff.mp h

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

theorem both_nonzero (g : GLPoints m ℂ) {X : DoubleMat m} (h : X ≠ 0) : both g X ≠ 0 := by
  intro e
  apply h
  have k := congrArg (both g⁻¹) e
  unfold both at k
  rw [← twins_mul,inv_mul_cancel] at k
  simp [twins,actMatrix] at k
  exact k

theorem rank_reflection (i : SimpleIndex D) {a : Weight r} (hc : CorootOf D.target i.val a)
    (w : Weight r) {X} (hx : X ∈ component C w) (hn : X ≠ 0) :
    ∃ Y ∈ component C (w - pairing w a • i.val), Y ≠ 0 ∧ value Y = value X := by
  let g := rankLift C i Reynolds.reflection
  have hp := pinned_positive (C := C) i
  have hf := (lines C).root i
  have hu := rank_upper C i
  have hv := (integrated C i).choose_spec.2
  have hg : g ∈ neutral B := pair_range (rankLift C i) hu hv (neutral B)
    hp.2.2.2.1 hf.2.2.2.1 ⟨_,rfl⟩
  have ht : X ∈ tri C := by rw [tri_eq];exact Submodule.mem_iSup_of_mem w hx
  have hk := unitary_moves C i _ reflection_unit ht
  rw [map_inv] at hk
  refine ⟨both g⁻¹ X,extract_weight C hk ?_,both_nonzero _ hn,both_value _ _⟩
  refine reflect_both hg ?_ (comp_grade C hx)
  exact fun t => ⟨_,pair_reflects (rankLift C i) hu hv hp hf hc t,
    reflected_character w i.val a t⟩

theorem positive_all : AllPositive C := by
  obtain ⟨H,hh⟩ := community_height D
  intro w
  induction w using (measure (fun x => (H x).natAbs)).wf.induction with
  | h w ih =>
    intro X hx hn
    by_cases k : w = 0 ∨ SimpleWeight D.target D.borel w ∨ SimpleWeight D.target D.borel (-w)
    · exact base_positive C hx hn k
    push Not at k
    obtain ⟨i,a,hc,hl⟩ := intrinsic_descent hh w ((comp_grade C hx).root hn k.1) k.2.1 k.2.2
    obtain ⟨Y,hy,hne,he⟩ := rank_reflection C i hc w hx hn
    rw [← he]
    refine ih _ ?_ Y hy hne
    change (H _).natAbs < (H w).natAbs
    unfold heightLt at hl
    rw [← Int.natCast_natAbs,← Int.natCast_natAbs] at hl
    exact_mod_cast hl

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration  Filter Topology
open Matrix hiding mul_inv_rev
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

def preservesTri (g : GLPoints m ℂ) := ∀ X ∈ tri C, both g X ∈ tri C

theorem move_product {g h : GLPoints m ℂ} (a : preservesTri C g) (b : preservesTri C h) :
    preservesTri C (g*h) := by
  intro X hx
  unfold both
  rw [twins_mul]
  exact a _ (b _ hx)

theorem mixed_moves (g : GLPoints m ℂ) (hg : g ∈ mixed C) : preservesTri C g := by
  suffices preservesTri C g ∧ preservesTri C g⁻¹ from this.1
  induction hg using Subgroup.closure_induction with
  | one =>
    rw [inv_one]
    have h : preservesTri C 1 := by intro X hx;simpa [both,twins,actMatrix] using hx
    exact ⟨h,h⟩
  | mul a b _ _ x y =>
    rw [mul_inv_rev]
    exact ⟨move_product C x.1 y.1,move_product C y.2 x.2⟩
  | inv a _ x => rw [inv_inv];exact x.symm
  | mem a ha =>
    obtain ⟨i,s,hs,rfl⟩ := ha
    have hu := Matrix.mem_unitaryGroup_iff'.mpr (three_ok s hs)
    have hv : (s⁻¹).val ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [← dagger_inv _ hu]
      apply Matrix.mem_unitaryGroup_iff'.mpr
      change star (star s.val) * star s.val = 1
      rw [star_star]
      exact Matrix.mem_unitaryGroup_iff.mp hu
    rw [← map_inv]
    exact ⟨fun _ h => unitary_moves C i _ hu h,fun _ h => unitary_moves C i _ hv h⟩

theorem value_nonzero {X} (hx : X ∈ tri C) (hn : X ≠ 0) : value X ≠ 0 :=
  (tri_positive C (positive_all C) hx hn).ne'

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

theorem value_cont : Continuous (fun X : DoubleMat m => ‖value X‖) := by
  unfold value
  fun_prop

theorem value_norm (z : ℂ) (X : DoubleMat m) :
    ‖value (z • X)‖ = ‖z‖ ^ 2 * ‖value X‖ := by
  simp [value,Matrix.trace_smul,pow_two,mul_assoc]

def shell : Set (DoubleMat m) := Metric.sphere (0 : DoubleMat m) 1 ∩ ↑(tri C)

theorem shell_compact : IsCompact (shell C) :=
  (isCompact_sphere _ _).inter_right (tri C).isClosed_of_finiteDimensional

theorem shell_mem {X} (h : X ∈ tri C) (hn : X ≠ 0) :
    ((‖X‖ : ℂ)⁻¹ • X) ∈ shell C := by
  refine ⟨?_,(tri C).smul_mem _ h⟩
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem coercive {X} (h : X ∈ tri C) (hn : X ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ Y ∈ tri C, Y ≠ 0 → c * ‖Y‖ ^ 2 ≤ ‖value Y‖ := by
  obtain ⟨Z,hz,k⟩ := (shell_compact C).exists_isMinOn ⟨_,shell_mem C h hn⟩ value_cont.continuousOn
  have he : Z ≠ 0 := by
    have a := hz.1
    rw [Metric.mem_sphere,dist_zero_right] at a
    exact norm_ne_zero_iff.mp (by rw [a];norm_num)
  refine ⟨_,norm_pos_iff.mpr (value_nonzero C hz.2 he),?_⟩
  intro Y hy hy'
  have e : ‖value Z‖ ≤ ‖value ((‖Y‖ : ℂ)⁻¹ • Y)‖ := k (shell_mem C hy hy')
  rw [value_norm,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    inv_pow,inv_mul_eq_div] at e
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hy') 2)).mp e

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Operator
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable {F : Type} [Field F] {n r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r} (C : PinnedAction D)

open scoped ComplexOrder
namespace CompactLie

theorem orbit_compact {X} (hx : X ∈ tri C) (hn : X ≠ 0) :
    CompactOrbit (mixed C) X.1 := by
  obtain ⟨c,hc,h⟩ := coercive C hx hn
  let R := Real.sqrt (‖value X‖ / c)
  refine ⟨_,(isCompact_closedBall (0 : DoubleMat m) R).image continuous_fst,?_⟩
  intro g hg
  refine ⟨both g X,?_,rfl⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  have e := h (both g X) (mixed_moves C g hg X hx) (both_nonzero g hn)
  rw [both_value,mul_comm] at e
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hc).mpr e)

theorem up_orbit (i : SimpleIndex D) : CompactOrbit (mixed C) (up C i).1 := by
  have h : up C i ∈ tri C := Submodule.subset_span (Or.inl ⟨_,Word.single i⟩ : up C i ∈ pieces C)
  apply orbit_compact C h
  intro e
  have a : (up C i).1 = 0 := congrArg Prod.fst e
  exact velocity_nonzero (pinned_positive (C := C) i) a

theorem dn_orbit (i : SimpleIndex D) : CompactOrbit (mixed C) (dn C i).1 := by
  have h : up C i ∈ tri C := Submodule.subset_span (Or.inl ⟨_,Word.single i⟩ : up C i ∈ pieces C)
  have k := tri_rev C h
  rw [rev_up] at k
  apply orbit_compact C k
  intro e
  have a : (dn C i).1 = 0 := congrArg Prod.fst e
  exact velocity_nonzero ((lines C).root i) a

theorem root_bounds : RootBounds C := fun i => ⟨up_orbit C i,dn_orbit C i⟩

theorem general_polar {v : Ramanujan.Place F} (p : PlaceLift v) : LeviPolar C p :=
  root_polar C (root_bounds C) p

end CompactLie
end
end ResearchSupport.Defs.Ramanujan.C3.PinForm

namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  {C : PinnedAction D} {p : PlaceLift v}
  {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)

theorem levi_models (C : PinnedAction D) (p : PlaceLift v) : LeviModels C p :=
  models_of_uniform (bound_of_polar (PinForm.CompactLie.general_polar C p))

theorem levi_pure_iff (P : LocalWD p.frame K.frame) :
    PureApprox P ↔ ∃ Z : LocalWD p.frame K.frame, Z.r = P.r ∧ PureZero Z := by
  constructor
  · intro h
    exact levi_compact_completion K P
      (pure_approx_compact P (uniform_models (levi_models C p R K)) h)
  · rintro ⟨Z,hz,hp⟩ s ε he
    refine ⟨⟨Z,hp⟩,fun i _ => ?_⟩
    simpa [hz] using he

end
end ResearchSupport.Defs.Ramanujan.C3
