import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Base0
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Base4
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Theory1
import Conjectures.Mathoverflow.HarmonicRectanglesPacking.Theory2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Data.List.Forall2
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.UnitInterval

section
section
/- Packings of the first n tiles give closed decreasing subsets of a product
of unit intervals.  Both orientations are retained in the closed constraints. -/
open ReciprocalStrips ReciprocalSeed

namespace HarmonicLimit

noncomputable section

abbrev Locations := ℕ → (unitInterval × unitInterval) × (unitInterval × unitInterval)

def atIndex (x : Locations) (i : ℕ) : Cell :=
  ⟨(x i).1.1, (x i).1.2, (x i).2.1, (x i).2.2⟩

private def encode (c : Cell) (h : c.inside 1 1) :
    (unitInterval × unitInterval) × (unitInterval × unitInterval) :=
  ((⟨c.l, h.1, h.2.1.trans h.2.2.1⟩, ⟨c.r, h.1.trans h.2.1, h.2.2.1⟩),
   (⟨c.b, h.2.2.2.1, h.2.2.2.2.1.trans h.2.2.2.2.2⟩,
    ⟨c.t, h.2.2.2.1.trans h.2.2.2.2.1, h.2.2.2.2.2⟩))

private def correct (i : ℕ) : Set Locations :=
  {x | Fits unitBoard (Shape.tile (i+1)) (atIndex x i)}

private def separate (i j : ℕ) : Set Locations :=
  {x | (atIndex x i).apart (atIndex x j)}

private theorem coords (i : ℕ) :
    Continuous (fun x => (atIndex x i).l) ∧ Continuous (fun x => (atIndex x i).r) ∧
    Continuous (fun x => (atIndex x i).b) ∧ Continuous (fun x => (atIndex x i).t) := by
  have h : Continuous (fun x : Locations => x i) := continuous_apply i
  exact ⟨continuous_subtype_val.comp h.fst.fst, continuous_subtype_val.comp h.fst.snd,
    continuous_subtype_val.comp h.snd.fst, continuous_subtype_val.comp h.snd.snd⟩

private theorem closed_correct (i : ℕ) : IsClosed (correct i) := by
  obtain ⟨hl,hr,hb,ht⟩ := coords i
  have eqclosed (d : Shape) : IsClosed {x : Locations | size (atIndex x i) = d} := by
    cases d with
    | mk w h =>
      simp only [size,Shape.mk.injEq,Set.ofPred_and]
      exact (isClosed_eq (hr.sub hl) continuous_const).inter
        (isClosed_eq (ht.sub hb) continuous_const)
  unfold correct Fits
  rw [Set.ofPred_and, Set.ofPred_or]
  refine IsClosed.inter ?_ ((eqclosed _).union (eqclosed _))
  simp only [Cell.inside,Set.ofPred_and]
  exact (isClosed_le continuous_const hl).inter ((isClosed_le hl hr).inter
    ((isClosed_le hr continuous_const).inter ((isClosed_le continuous_const hb).inter
      ((isClosed_le hb ht).inter (isClosed_le ht continuous_const)))))

private theorem closed_separate (i j : ℕ) : IsClosed (separate i j) := by
  obtain ⟨li,ri,bi,ti⟩ := coords i
  obtain ⟨lj,rj,bj,tj⟩ := coords j
  simp only [separate,Cell.apart,Set.ofPred_or]
  exact (isClosed_le ri lj).union ((isClosed_le rj li).union
    ((isClosed_le ti bj).union (isClosed_le tj bi)))

private def feasible (n : ℕ) : Set Locations :=
  ⋂ j : ℕ, ⋂ _ : j < n, (correct j ∩ ⋂ i : ℕ, ⋂ _ : i < j, separate i j)

private theorem feasible_closed (n : ℕ) : IsClosed (feasible n) :=
  isClosed_iInter fun j => isClosed_iInter fun _ => (closed_correct j).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ => closed_separate i j)

private theorem feasible_iff (x : Locations) (n : ℕ) :
    x ∈ feasible n ↔ ∀ j < n, Fits unitBoard (Shape.tile (j+1)) (atIndex x j) ∧
      ∀ i < j, (atIndex x i).apart (atIndex x j) := by
  simp only [feasible, correct, separate, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]

private theorem feasible_nonempty (n : ℕ)
    (h : Pack unitBoard ((List.range' 1 n).map Shape.tile)) : (feasible n).Nonempty := by
  obtain ⟨cs, hcs, hp⟩ := h
  have hlen : cs.length = n := by simpa using hcs.length_eq.symm
  have fit (i : ℕ) (hi : i < cs.length) : Fits unitBoard (Shape.tile (i+1)) cs[i] := by
    have hh := hcs.get (i:=i) (by simpa [hlen] using hi) hi
    simpa [List.get_eq_getElem, Nat.add_comm] using hh
  let x : Locations := fun i =>
    if hi : i < cs.length then encode cs[i] (fit i hi).1 else ((0,0),(0,0))
  have hx (i : ℕ) (hi : i < cs.length) : atIndex x i = cs[i] := by
    simp only [atIndex,x,dite_eq_left hi,encode]
  refine ⟨x,(feasible_iff x n).mpr ?_⟩
  intro j hj
  have hj' : j < cs.length := hlen.symm ▸ hj
  rw [hx j hj']
  refine ⟨fit j hj',?_⟩
  intro i hi
  rw [hx i (hi.trans hj')]
  exact List.pairwise_iff_getElem.mp hp i j (hi.trans hj') hj' hi

/-- The input permits a completely different placement at each length. -/
theorem from_prefixes
    (h : ∀ n : ℕ, Pack unitBoard ((List.range' 1 n).map Shape.tile)) :
    ∃ c : ℕ → Cell, (∀ i, Fits unitBoard (Shape.tile (i+1)) (c i)) ∧
      Pairwise (fun i j => (c i).apart (c j)) := by
  have hnext (n : ℕ) : feasible (n+1) ⊆ feasible n := by
    intro x hx
    exact (feasible_iff x n).mpr fun j hj =>
      (feasible_iff x (n+1)).mp hx j (Nat.lt_succ_of_lt hj)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    feasible hnext (fun n => feasible_nonempty n (h n))
    (feasible_closed 0).isCompact feasible_closed
  have hj (j : ℕ) := (feasible_iff x (j+1)).mp (Set.mem_iInter.mp hx (j+1)) j (Nat.lt_succ_self j)
  refine ⟨atIndex x, fun i => (hj i).1, ?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with lt|gt
  · exact (hj j).2 i lt
  · exact apart_symm ((hj i).2 j gt)

end
end HarmonicLimit
end

section
open ReciprocalStrips ReciprocalSeed

namespace HarmonicLimit
noncomputable section

def square : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

def region (n : ℕ) (z : ℝ × ℝ) (θ : Real.Angle) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ =>
    ( z.1 + p.1*θ.cos - p.2*θ.sin,
      z.2 + p.1*θ.sin + p.2*θ.cos )) ''
    ((fun p : ℝ × ℝ => ((1/((n:ℝ)+1))*p.1,(1/((n:ℝ)+2))*p.2)) '' square)

def rectangle (c : Cell) := Set.Icc c.l c.r ×ˢ Set.Icc c.b c.t

theorem rect_in_square {c : Cell} (hc : c.inside 1 1) : rectangle c ⊆ square := by
  rintro p ⟨⟨hl,hr⟩,hb,ht⟩
  exact ⟨hc.1.trans hl, hr.trans hc.2.2.1, hc.2.2.2.1.trans hb,
    ht.trans hc.2.2.2.2.2⟩

theorem region_inside {c : Cell} (n : ℕ) (h : Fits unitBoard (Shape.tile (n+1)) c) :
    ∃ z θ, region n z θ ⊆ rectangle c := by
  have hstep : (n:ℝ)+1+1 = n+2 := by ring
  have hw : 0 ≤ c.r-c.l := sub_nonneg.mpr h.1.2.1
  have hh : 0 ≤ c.t-c.b := sub_nonneg.mpr h.1.2.2.2.2.1
  rcases h.2 with h0|h1
  · simp only [size,Shape.tile,Shape.mk.injEq,Nat.cast_add,Nat.cast_one,hstep] at h0
    refine ⟨(c.l,c.b),0,?_⟩
    rintro _ ⟨_,⟨p,⟨hl,hr,hb,ht⟩,rfl⟩,rfl⟩
    simp only [rectangle, Set.mem_prod,Set.mem_Icc,Real.Angle.sin_zero,Real.Angle.cos_zero,
      mul_zero,mul_one,add_zero,sub_zero,← h0.1,← h0.2]
    have hxl := mul_nonneg hw hl
    have hxr := mul_le_of_le_one_right hw hr
    have hyb := mul_nonneg hh hb
    have hyt := mul_le_of_le_one_right hh ht
    constructor <;> constructor <;> linarith only [hxl,hxr,hyb,hyt]
  · simp only [size,Shape.flip,Shape.tile,Shape.mk.injEq,Nat.cast_add,Nat.cast_one,hstep] at h1
    refine ⟨(c.r,c.b),((Real.pi/2 : ℝ) : Real.Angle),?_⟩
    rintro _ ⟨_,⟨p,⟨hl,hr,hb,ht⟩,rfl⟩,rfl⟩
    simp only [rectangle,Set.mem_prod,Set.mem_Icc,Real.Angle.sin_coe,Real.Angle.cos_coe,
      Real.sin_pi_div_two,Real.cos_pi_div_two,mul_zero,mul_one,add_zero,← h1.1,← h1.2]
    have hxl := mul_nonneg hw hb
    have hxr := mul_le_of_le_one_right hw ht
    have hyb := mul_nonneg hh hl
    have hyt := mul_le_of_le_one_right hh hr
    constructor <;> constructor <;> linarith only [hxl,hxr,hyb,hyt]

theorem apart_regions {a b : Cell} {S T : Set (ℝ × ℝ)}
    (ha : S ⊆ rectangle a) (hb : T ⊆ rectangle b) (hab : a.apart b) :
    interior S ∩ interior T = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro p ⟨hp,hq⟩
  have hu := interior_mono ha hp
  have hv := interior_mono hb hq
  rw [rectangle,interior_prod_eq,interior_Icc,interior_Icc] at hu hv
  rcases hu with ⟨⟨al,ar⟩,ab,atop⟩
  rcases hv with ⟨⟨bl,br⟩,bb,btop⟩
  rcases hab with e|e|e|e
  · exact (not_lt.mpr e) (bl.trans ar)
  · exact (not_lt.mpr e) (al.trans br)
  · exact (not_lt.mpr e) (bb.trans atop)
  · exact (not_lt.mpr e) (ab.trans btop)

theorem rotation_of_prefixes
    (h : ∀ n : ℕ, Pack unitBoard ((List.range' 1 n).map Shape.tile)) : (by
  classical
  exact
    let Q : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}
    ∃ z : ℕ → ℝ × ℝ, ∃ θ : ℕ → Real.Angle,
      let R := fun n : ℕ =>
        (fun p : ℝ × ℝ =>
          ( (z n).1 + p.1*(θ n).cos - p.2*(θ n).sin,
            (z n).2 + p.1*(θ n).sin + p.2*(θ n).cos )) ''
        ((fun p : ℝ × ℝ => ((1/((n:ℝ)+1))*p.1,(1/((n:ℝ)+2))*p.2)) '' Q)
      (∀ n : ℕ, R n ⊆ Q) ∧ Pairwise (fun m n : ℕ => interior (R m) ∩ interior (R n) = ∅)) := by
  obtain ⟨c,hfit,hapart⟩ := from_prefixes h
  choose z θ hz using fun i => region_inside i (hfit i)
  exact ⟨z,θ, fun i => (hz i).trans (rect_in_square (hfit i).1),
    fun i j hij => apart_regions (hz i) (hz j) (hapart hij)⟩

end
end HarmonicLimit
end

section
namespace ReciprocalSeed.Reservoir
noncomputable section

open ReciprocalStrips ReciprocalStrips.Tail ReciprocalStrips.EndBound Finset


/-- One row is reserved before its final labels are chosen. The charge
covers the end for every later choice satisfying the filling rules. -/
structure RowBooking where
  rect : Shape
  fee : ℕ → ℝ
  reg : regular rect
  nonneg : ∀ j, 0 ≤ fee j
  pays : ∀ ns, Ordinary rect ns → ∀ j, base ≤ j → Tail.ends j (tip rect ns) ≤ fee j

def RowBooking.weight (j : ℕ) (r : RowBooking) :=
  Tail.rows j r.rect / width j + r.fee j

/-- A portion has width v·s and height s. Its share of the original
end is d. Orientation has been arranged with the long edge horizontal. -/
structure Portion (i : ℕ) where
  s : ℝ
  v : ℝ
  d : ℝ
  lo : 9/10*ceiling i ≤ s
  hi : s ≤ ceiling i
  ok : Budgeted v d

namespace Portion

variable {i : ℕ} (p : Portion i)

def box : Shape := ⟨p.v*p.s,p.s⟩

def purse (j : ℕ) : ℝ :=
  if p.s < lower j then 0 else
    p.s*(min (14/5) (price (lower j/p.s))*(p.v-p.d) + 14/5*p.d)

theorem spos : 0 < p.s := lt_of_lt_of_le (by linarith [ceiling_pos i]) p.lo
theorem vpos : 0 < p.v := lt_of_lt_of_le (by norm_num) p.ok.1
theorem dpos : 0 < p.d := p.ok.2.2.1
theorem dle : p.d ≤ 1 := by rcases p.ok.2.2.2 with h|h <;> linarith
theorem dv : p.d ≤ p.v := p.dle.trans p.ok.1

theorem purse_nonneg (j : ℕ) : 0 ≤ p.purse j := by
  unfold purse price
  have := lower_pos j
  have := p.spos
  have := p.dpos
  have := sub_nonneg.mpr p.dv
  split <;> positivity

theorem allowance_le {j : ℕ} {T : ℝ}
    (h : T ≤ lower j/p.s) (ht : T ≤ 9/10) (hs : lower j ≤ p.s) :
    p.s*EndBound.allowance T p.v p.d ≤ p.purse j := by
  unfold purse EndBound.allowance
  rw [ite_eq_right hs.not_gt]
  have hle : price T ≤ min (14/5) (price (lower j/p.s)) := by
    apply le_min <;> unfold price <;> linarith
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr p.dv)) le_rfl) p.spos.le

end Portion

theorem long_first (e : Shape) (he : usable e) :
    Cut [e] [⟨big e,small e⟩] := by
  unfold big small
  rcases le_total e.w e.h with h|h
  · rw [max_eq_right h,min_eq_left h]
    have h1 := (Pack.self (⟨e.h,e.w⟩ : Shape) he.2.le he.1.le).turn
    exact Cut.single h1 (by simp [mass,Shape.area,mul_comm])
  · rw [max_eq_left h,min_eq_right h]
    exact Cut.refl _

theorem portions {i : ℕ} {e : Shape} (he : usable e)
    (hl : ceiling (i+1) < small e) (hu : small e ≤ ceiling i) :
    ∃ ps : List (Portion i), Cut [e] (ps.map Portion.box) ∧
      ∀ j, (ps.map fun p => p.purse j).sum = Tail.ends j e := by
  have hs : 0 < small e := (ceiling_pos _).trans hl
  have hw : small e ≤ big e := min_le_max
  obtain ⟨n,hn,hb⟩ := divide hs hw
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let p : Portion i := ⟨small e,big e/n/small e,1/n,((ceiling_start i).trans hl).le,hu,hb⟩
  have pw : p.v*p.s = big e/n := div_mul_cancel₀ _ hs.ne'
  refine ⟨List.replicate n p,?_,?_⟩
  · rw [List.map_replicate,Portion.box,pw]
    have ha := Cut.initial (div_nonneg (hs.le.trans hw) hn'.le) hs.le n
    rw [mul_div_cancel₀ _ hn'.ne'] at ha
    exact (long_first e he).trans ha
  · intro j
    rw [List.map_replicate,List.sum_replicate,nsmul_eq_mul]
    unfold Tail.ends potential Portion.purse
    simp only [p]
    split
    · simp
    · field_simp

theorem prepare_ends {i : ℕ} (es : List Shape)
    (h : ∀ e ∈ es, usable e ∧ ceiling (i+1) < small e ∧ small e ≤ ceiling i) :
    ∃ ps : List (Portion i), Cut es (ps.map Portion.box) ∧
      ∀ j, (ps.map fun p => p.purse j).sum = (es.map (Tail.ends j)).sum := by
  induction es with
  | nil => exact ⟨[],Cut.refl _,fun _ => rfl⟩
  | cons e es ih =>
    obtain ⟨he,hl,hu⟩ := h e List.mem_cons_self
    obtain ⟨a,ha,hfa⟩ := portions he hl hu
    obtain ⟨b,hb,hfb⟩ := ih (fun x hx => h x (List.mem_cons_of_mem e hx))
    refine ⟨a ++ b,?_,?_⟩
    · rw [List.map_append]
      exact ha.append hb
    · intro j
      rw [List.map_append,List.sum_append,hfa,hfb,List.map_cons,List.sum_cons]


end
end ReciprocalSeed.Reservoir
end

section
namespace ReciprocalSeed.Reservoir
noncomputable section

open ReciprocalStrips ReciprocalStrips.Tail ReciprocalStrips.EndBound Finset


open Panels

/-- A common grid for all the portions split at this stage. -/
def mesh (i : ℕ) := 9/10000 * ceiling i

def mark (i j : ℕ) : Threshold :=
  ⟨min 1000 ⌊lower j / mesh i⌋₊,by omega⟩

theorem mesh_pos (i : ℕ) : 0 < mesh i := by
  have := ceiling_pos i
  unfold mesh
  positivity

theorem Ordinary.width_lower {r : Shape} {ns : List ℕ} (a : Ordinary r ns) :
    199/200 * ns.length * r.h ≤ long (ns.map Shape.tile) := by
  calc
    _ = (ns.map (fun _ => 199/200*r.h)).sum := by simp; ring
    _ ≤ _ := by
      unfold long
      rw [List.map_map]
      apply List.sum_le_sum
      exact fun n hn => (a.valid n hn).2.1

theorem Ordinary.width_upper {r : Shape} {ns : List ℕ} (a : Ordinary r ns) :
    long (ns.map Shape.tile) ≤ (ns.length:ℝ) * r.h := by
  calc
    _ ≤ (ns.map (fun _ => r.h)).sum := by
      unfold long
      rw [List.map_map]
      apply List.sum_le_sum
      exact fun n hn => (a.valid n hn).2.2.le
    _ = _ := by simp

theorem scale_cost (t u e : ℝ) {s : ℝ} (hs : 0 < s) :
    cost (t*s) (u*s) (e*s) = s*cost t u e := by
  simp only [cost,← max_mul_of_nonneg _ _ hs.le,← min_mul_of_nonneg _ _ hs.le,
    ← mul_assoc, mul_lt_mul_iff_left₀ hs, mul_le_mul_iff_left₀ hs]
  split
  · ring
  · split <;> ring

namespace Portion

variable {i : ℕ} (p : Portion i)

def grid (m : Threshold) := (m.val:ℝ)*mesh i/p.s

def row (u : ℝ) : Shape := ⟨p.v*p.s,u*p.s⟩

def fee (u : ℝ) (j : ℕ) := p.s*plan (p.grid (mark i j)) p.v u

theorem grid_mono : Monotone p.grid := by
  intro a b hab
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hab) (mesh_pos i).le) p.spos.le

theorem grid_nonneg (m : Threshold) : 0 ≤ p.grid m := by
  have := p.spos
  have := mesh_pos i
  unfold grid
  positivity

theorem grid_le (j : ℕ) : p.grid (mark i j) ≤ lower j/p.s := by
  have hb : ((mark i j).val:ℝ) ≤ lower j/mesh i :=
    (Nat.cast_le.mpr (min_le_right (1000:ℕ) _)).trans
      (Nat.floor_le (div_nonneg (lower_pos _).le (mesh_pos _).le))
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (mesh_pos i)).mp hb) p.spos.le

theorem grid_covers {j : ℕ} (h : p.grid (mark i j) < 9/10) :
    lower j/p.s ≤ p.grid (mark i j)+1/1000 := by
  have he : (mark i j).val = ⌊lower j/mesh i⌋₊ := by
    apply min_eq_right
    by_contra! ha
    have hm : (mark i j).val = 1000 := min_eq_left ha.le
    rw [grid,hm] at h
    have hu := (div_lt_iff₀ p.spos).mp h
    norm_num [mesh] at hu
    linarith [p.hi]
  have h1 := (div_lt_iff₀ (mesh_pos i)).mp (Nat.lt_floor_add_one (lower j/mesh i))
  have h2 := p.lo
  rw [grid,he]
  apply (div_le_iff₀ p.spos).mpr
  rw [add_mul,div_mul_cancel₀ _ p.spos.ne']
  unfold mesh at *
  linarith

theorem fee_nonneg {u : ℝ} (hu : 0 < u) (j : ℕ) : 0 ≤ p.fee u j :=
  mul_nonneg p.spos.le (plan_nonneg _ p.vpos.le hu)

theorem regular_row {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) : regular (p.row u) :=
  ⟨mul_pos hu p.spos,mul_le_mul_of_nonneg_right (hu'.trans p.ok.1) p.spos.le⟩

theorem fit_tip {u : ℝ} {ns : List ℕ} (a : Ordinary (p.row u) ns) :
    FitsEnd p.v u ((tip (p.row u) ns).w / p.s) ns.length := by
  have h₁ := a.floor
  have h₂ := a.next
  have h₃ := a.width_lower
  have h₄ := a.width_upper
  simp only [row] at h₁ h₂ h₃ h₄
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · apply le_of_mul_le_mul_right _ p.spos
    rwa [mul_assoc]
  · apply lt_of_mul_lt_mul_right _ p.spos.le
    rwa [mul_assoc]
  · apply (le_div_iff₀ p.spos).mpr
    simp only [tip,row]
    linarith only [h₄]
  · apply (div_le_iff₀ p.spos).mpr
    simp only [tip,row]
    linarith only [h₃]

theorem pays {u : ℝ} (hu : 0 < u) (hu' : u < 9/10)
    {ns : List ℕ} (a : Ordinary (p.row u) ns) (j : ℕ) :
    Tail.ends j (tip (p.row u) ns) ≤ p.fee u j := by
  let z := tip (p.row u) ns
  have hm : small z ≤ u*p.s := min_le_right _ _
  rcases lt_or_ge (p.grid (mark i j)) (9/10) with ht|ht
  · have ha := plan_ge p.vpos.le hu.le (p.grid_le j) (p.grid_covers ht) (p.fit_tip a)
    have hb := mul_le_mul_of_nonneg_left ha p.spos.le
    have hc : EndBound.potential (lower j) (big z) (small z) ≤ cost (lower j) (u*p.s) z.w := by
      unfold big small
      rw [max_comm,min_comm]
      exact potential_le (lower_pos _).le
    refine hc.trans (le_trans ?_ hb)
    rw [← scale_cost _ _ _ p.spos, div_mul_cancel₀ _ p.spos.ne',
      div_mul_cancel₀ _ p.spos.ne']
  · have hh := (lt_div_iff₀ p.spos).mp ((hu'.trans_le ht).trans_le (p.grid_le j))
    have h := hm.trans_lt hh
    change EndBound.potential (lower j) _ (small z) ≤ _
    rw [EndBound.potential,ite_eq_left h]
    exact p.fee_nonneg hu j

def book (u : ℝ) (hu : 0 < u) (hu' : u < 9/10) : RowBooking where
  rect := p.row u
  fee := p.fee u
  reg := p.regular_row hu (by linarith)
  nonneg := p.fee_nonneg hu
  pays := fun _ h j _ => p.pays hu hu' h j

end Portion

end
end ReciprocalSeed.Reservoir
end

section
namespace ReciprocalSeed.Reservoir
noncomputable section

open ReciprocalStrips ReciprocalStrips.Tail ReciprocalStrips.EndBound Finset


open Panels

abbrev Pick (n : ℕ) := ↥(choices n)

theorem fraction_range {n k : ℕ} (hn : 0 < n) (hk : k ∈ choices n) :
    1/10 < splitPoint n k ∧ splitPoint n k < 9/10 := by
  have h := split_mem (a:=1000) (b:=9000) hn hk
  norm_num at h
  constructor <;> linarith

theorem pick_card (n : ℕ) : Fintype.card (Pick n) = 8000*n := by
  rw [Fintype.card_coe,choices,Nat.card_Ico]
  omega

def allowed (i : ℕ) (b : RowBooking) :=
  9/100*ceiling i ≤ b.rect.h ∧ b.rect.h ≤ 9/10*ceiling i

namespace Portion

variable {i n : ℕ} (p : Portion i)

def direct (j : ℕ) (u : ℝ) := Tail.rows j (p.row u)

def twoRows (j n k : ℕ) := p.direct j (splitPoint n k) + p.direct j (splitPoint n (partner n k))

def twoFees (j n k : ℕ) := p.fee (splitPoint n k) j + p.fee (splitPoint n (partner n k)) j

def totalDue (j n k : ℕ) := p.twoRows j n k / width j + p.twoFees j n k

theorem height_bounds {u : ℝ} (hl : 1/10 < u) (hu : u < 9/10) :
    9/100*ceiling i ≤ (p.row u).h ∧ (p.row u).h ≤ 9/10*ceiling i := by
  change _ ≤ u*p.s ∧ u*p.s ≤ _
  constructor
  · linarith [mul_le_mul_of_nonneg_right hl.le p.spos.le,p.lo]
  · linarith [mul_le_mul_of_nonneg_right hu.le p.spos.le,p.hi]

theorem construct (hn : 0 < n) (k : Pick n) :
    ∃ bs : List RowBooking, Cut [p.box] (bs.map RowBooking.rect) ∧
      (∀ r ∈ bs, allowed i r) ∧
      ∀ j, (bs.map (RowBooking.weight j)).sum = p.totalDue j n k.val := by
  obtain ⟨ha,hb⟩ := fraction_range hn k.property
  obtain ⟨hc,hd⟩ := fraction_range hn (partner_mem k.property)
  let u := splitPoint n k.val
  let w := splitPoint n (partner n k.val)
  have hu : 0 < u := lt_trans (by norm_num) ha
  have hw : 0 < w := lt_trans (by norm_num) hc
  let a := p.book u hu hb
  let b := p.book w hw hd
  refine ⟨[a,b],?_,?_,?_⟩
  · have h := Cut.rows (mul_pos hu p.spos).le
      (mul_le_of_le_one_left p.spos.le (show u ≤ 1 by unfold u; linarith))
      (mul_pos p.vpos p.spos).le
    have he : p.s - u*p.s = w*p.s := by
      have ht : u+w=1 := split_pair hn k.property
      linarith [congrArg (fun x => x*p.s) ht]
    rw [he] at h
    exact h
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl
    · exact p.height_bounds ha hb
    · exact p.height_bounds hc hd
  · intro j
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    change p.direct j u / width j + p.fee u j +
      (p.direct j w / width j + p.fee w j) =
      (p.direct j u+p.direct j w) / width j + (p.fee u j+p.fee w j)
    ring

theorem price_steps {u : ℝ} (hu : 0 < u) (hu' : u < 9/10) :
    ∃ a : Steps, a.hi ≤ 133/50 ∧ ∀ j, ceiling i * a.bill (mark i j) = p.fee u j := by
  obtain ⟨_,m,hm⟩ := feasible_end p.vpos.le hu
  have h := ceiling_pos i
  obtain ⟨a,hh,hb⟩ := extent_steps hm.1 hu hu'.le p.ok.1
    (by linarith [p.ok.2.1]) (div_nonneg p.spos.le h.le)
    ((div_le_one h).mpr p.hi) p.grid p.grid_mono
  refine ⟨a,hh,fun j => ?_⟩
  rw [hb,fee]
  field_simp

theorem encode (hn : 0 < n) (k : Pick n) :
    ∃ a : Panels.Pair, ∀ j, ceiling i * a.bill (mark i j) = p.twoFees j n k.val := by
  obtain ⟨ha,hb⟩ := fraction_range hn k.property
  obtain ⟨hc,hd⟩ := fraction_range hn (partner_mem k.property)
  obtain ⟨a,ah,ae⟩ := p.price_steps (lt_trans (by norm_num) ha) hb
  obtain ⟨b,bh,be⟩ := p.price_steps (lt_trans (by norm_num) hc) hd
  refine ⟨⟨a,b,ah,bh⟩,fun j => ?_⟩
  change ceiling i * (a.bill (mark i j) + b.bill (mark i j)) = _
  rw [mul_add,ae,be,twoFees]

end Portion

end
end ReciprocalSeed.Reservoir
end

section
namespace ReciprocalSeed.Reservoir
noncomputable section

open ReciprocalStrips ReciprocalStrips.Tail ReciprocalStrips.EndBound Finset


/-- It suffices to round a finite family of bins. Above the horizon
all direct contributions vanish, even though the end fees can persist. -/
structure Horizon (i n : ℕ) : Prop where
  pos : 0 < n
  cutoff : level n < 9/100*ceiling i

theorem horizon_exists (i : ℕ) : ∃ n, Horizon i n := by
  have h : 0 < 9/100*ceiling i := by linarith [ceiling_pos i]
  obtain ⟨n,hn⟩ := level_decay (j:=1) (by decide) 1 h
  exact ⟨1+20*n,by omega,by simpa using hn⟩

theorem Horizon.lt {i n j : ℕ} (h : Horizon i n) (hj : 9/100*ceiling i ≤ level j) :
    j < n := by
  by_contra! hh
  exact h.cutoff.not_ge (hj.trans (level_down h.pos hh))

theorem Horizon.wide {i n j : ℕ} (h : Horizon i n) (hj : 9/100*ceiling i ≤ level j) :
    1 ≤ n*width j := by
  have h1 : (j:ℝ) < n := by exact_mod_cast h.lt hj
  have h2 : (1:ℝ) ≤ n := by exact_mod_cast h.pos
  unfold width
  field_simp
  linarith

namespace Portion
variable {i n : ℕ} (p : Portion i)

theorem direct_zero {j : ℕ} {u : ℝ} (h1 : 1/10 < u) (h2 : u < 9/10)
    (hz : level j < 9/100*ceiling i) : p.direct j u = 0 := by
  have h := hz.trans_le (p.height_bounds h1 h2).1
  unfold direct Tail.rows
  rw [ite_eq_right (fun h' => h.not_ge h'.2)]

theorem norm_direct (j : ℕ) (u : ℝ) :
    p.direct j u / width j = p.s * tag p.v (lower j/p.s) (level j/p.s) (width j) u := by
  unfold direct Tail.rows tag
  have ht : lower j < (p.row u).h ∧ (p.row u).h ≤ level j ↔
      lower j/p.s < u ∧ u ≤ level j/p.s :=
    and_congr (div_lt_iff₀ p.spos).symm (le_div_iff₀ p.spos).symm
  by_cases h : lower j < (p.row u).h ∧ (p.row u).h ≤ level j
  · rw [ite_eq_left h,ite_eq_left (ht.mp h)]
    simp only [row]
    ring
  · rw [ite_eq_right h,ite_eq_right (mt ht.mpr h),zero_div,mul_zero]

theorem no_charge {j : ℕ} {u : ℝ} (hu : 0 < u) (hu' : u < 9/10)
    (he : 9/10 ≤ p.grid (mark i j)) :
    p.direct j u / width j + p.fee u j ≤ 0 := by
  have h := hu'.trans_le he
  have hlo : ¬ (lower j/p.s < u ∧ u ≤ level j/p.s) :=
    fun q => q.1.not_ge (h.le.trans (p.grid_le j))
  rw [p.norm_direct,tag,ite_eq_right hlo,mul_zero,zero_add]
  exact mul_nonpos_of_nonneg_of_nonpos p.spos.le (plan_vanish p.vpos.le hu h)

theorem adjusted {j : ℕ} (h : Horizon i n) (hj : base ≤ j) :
    ∃ z L : ℝ, lower j/p.s ≤ z ∧ 0 < L ∧
    z-lower j/p.s ≤ 126/125*(lower j/p.s)*L ∧ 1 ≤ n*L ∧
    ∀ u : ℝ, 1/10 < u → u < 9/10 →
      p.direct j u / width j = p.s*tag p.v (lower j/p.s) z L u := by
  rcases lt_or_ge (level j) (9/100*ceiling i) with hz|hz
  · refine ⟨lower j/p.s,1,le_rfl,one_pos,?_,?_,?_⟩
    · rw [sub_self]
      have := lower_pos j
      have := p.spos
      positivity
    · rw [mul_one]
      exact_mod_cast h.pos
    · intro u hl hu
      rw [p.direct_zero hl hu hz,zero_div,tag,
        ite_eq_right (fun ht => ht.1.not_ge ht.2),mul_zero]
  · refine ⟨level j/p.s,width j,div_le_div_of_nonneg_right (lower_lt hj).le p.spos.le,
      width_pos j,?_,h.wide hz,fun u _ _ => p.norm_direct j u⟩
    have hh := split_range hj
    have hs := p.spos
    field_simp
    linarith

theorem mean (h : Horizon i n) {j : ℕ} (hj : base ≤ j) :
    ∑ k ∈ choices n, p.totalDue j n k ≤ 8000*n*p.purse j := by
  have hn := h.pos
  rcases lt_or_ge (p.grid (mark i j)) (9/10) with ht|ht
  · have hx := p.grid_covers ht
    have he : lower j ≤ p.s := by
      have hf : lower j/p.s ≤ 1 := by linarith
      exact (div_le_one p.spos).mp hf
    obtain ⟨z,L,hz,hL,hw,hnL,ha⟩ := p.adjusted h hj
    let F (u : ℝ) := raw (p.grid (mark i j)) p.v (lower j/p.s) z L u
    let f (k : ℕ) := F (splitPoint n k)
    have aux {k : ℕ} (hk : k ∈ choices n) :
        p.direct j (splitPoint n k) / width j + p.fee (splitPoint n k) j = p.s * f k := by
      obtain ⟨h1,h2⟩ := fraction_range hn hk
      rw [ha _ h1 h2,fee]
      unfold f F raw
      ring
    calc
      _ = p.s * ∑ k ∈ choices n, (f k + f (partner n k)) := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro k hk
        rw [totalDue,twoRows,twoFees,add_div,mul_add,← aux hk,← aux (partner_mem hk)]
        ring
      _ ≤ p.s * (8000*n*(EndBound.allowance (p.grid (mark i j)) p.v p.d-1/400)) := by
        apply mul_le_mul_of_nonneg_left _ p.spos.le
        exact weighted_average hn p.ok (p.grid_nonneg _) (p.grid_le j) hx ht.le hz hL hw hnL
      _ ≤ 8000*n*p.purse j := by
        have hp := p.allowance_le (p.grid_le j) ht.le he
        have ha := mul_le_mul_of_nonneg_left hp (show 0 ≤ (8000:ℝ)*n by positivity)
        linarith only [ha,mul_nonneg p.spos.le (Nat.cast_nonneg (α:=ℝ) n)]
  · have h0 {k : ℕ} (hk : k ∈ choices n) :
        p.direct j (splitPoint n k) / width j + p.fee (splitPoint n k) j ≤ 0 := by
      obtain ⟨h1,h2⟩ := fraction_range hn hk
      exact p.no_charge (lt_trans (by norm_num) h1) h2 ht
    have hle : ∀ k ∈ choices n, p.totalDue j n k ≤ 0 := by
      intro k hk
      rw [totalDue,twoRows,twoFees,add_div]
      linarith only [h0 hk,h0 (partner_mem hk)]
    exact (sum_nonpos hle).trans (mul_nonneg (by positivity) (p.purse_nonneg j))

end Portion

end
end ReciprocalSeed.Reservoir
end

section
namespace ReciprocalSeed.Reservoir
noncomputable section

open ReciprocalStrips ReciprocalStrips.Tail ReciprocalStrips.EndBound Finset


namespace Assignment
open Allocation
open scoped Classical

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]

theorem at_fiber (a : A) (x : A × B → ℝ) :
    eval (ind Prod.fst a) x = ∑ b, x (a,b) := by
  rw [eval,Fintype.sum_prod_type,sum_eq_single a]
  · simp [ind]
  · intro c _ hc
    simp [ind,hc]
  · simp

theorem select_one (y : B → ℝ) (hy : ∀ b, y b = 0 ∨ y b = 1) (hm : ∑ b, y b = 1) :
    ∃ b, ∀ w : B → ℝ, ∑ c, w c*y c = w b := by
  have hn (b : B) : 0 ≤ y b := by rcases hy b with h|h <;> simp [h]
  obtain ⟨b,hb⟩ : ∃ b, y b = 1 := by
    by_contra! h
    have hz : ∑ b, y b = 0 := sum_eq_zero fun b _ => (hy b).resolve_right (h b)
    linarith
  have hz : ∑ c ∈ univ.erase b, y c = 0 := by
    have he := sum_erase_add (s:=univ) y (mem_univ b)
    linarith
  have hc := (sum_eq_zero_iff_of_nonneg (s:=univ.erase b)
    (f:=y) (fun t _ => hn t)).mp hz
  refine ⟨b,fun w => ?_⟩
  rw [sum_eq_single b]
  · rw [hb,mul_one]
  · intro c h hne
    rw [hc c (mem_erase.mpr ⟨hne,h⟩),mul_zero]
  · simp

theorem from_integral (y : A × B → ℝ) (hy : ∀ i, y i = 0 ∨ y i = 1)
    (ho : ∀ a, eval (ind Prod.fst a) y = 1) :
    ∃ f : A → B, ∀ w : A × B → ℝ, eval w y = ∑ a, w (a,f a) := by
  choose f hf using fun a : A =>
    select_one (fun b => y (a,b)) (fun b => hy _) ((at_fiber a y).symm.trans (ho a))
  refine ⟨f,fun w => ?_⟩
  rw [eval,Fintype.sum_prod_type]
  exact sum_congr rfl (fun a _ => hf a (fun b => w (a,b)))

variable {n : ℕ}

def uniform (n : ℕ) (_x : A × Pick n) : ℝ := 1 / (8000*n)

theorem uniform_total (hn : 0 < n) (a : A) :
    eval (ind Prod.fst a) (uniform n) = 1 := by
  rw [at_fiber]
  simp only [uniform,sum_const,card_univ,pick_card,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem under_mean {w : A × Pick n → ℝ} (hn : 0 < n) (r : A → ℝ)
    (h : ∀ a : A, ∑ k : Pick n, w (a,k) ≤ 8000*n*r a) :
    eval w (uniform n) ≤ ∑ a, r a := by
  rw [eval,Fintype.sum_prod_type]
  apply sum_le_sum
  intro a _
  simp only [uniform]
  rw [← sum_mul,mul_one_div]
  rw [div_le_iff₀ (by positivity)]
  simpa only [mul_comm (r a)] using h a

theorem deviation_add (x y w v : I → ℝ) :
    eval (fun i => w i + v i) y - eval (fun i => w i + v i) x =
      (eval w y - eval w x) + (eval v y - eval v x) := by
  simp only [eval,add_mul,sum_add_distrib]
  ring

theorem eval_scale (x : I → ℝ) (c : ℝ) (w : I → ℝ) :
    eval (fun i => c*w i) x = c * eval w x := by
  simp only [eval,mul_assoc,mul_sum]

theorem eval_quotient (x : I → ℝ) (c : ℝ) (w : I → ℝ) :
    eval (fun i => w i/c) x = eval w x / c := by
  simp only [eval,div_eq_mul_inv,sum_mul,mul_right_comm _ c⁻¹]

theorem eval_total (x : I → ℝ) (s : Finset ℕ) (w : ℕ → I → ℝ) :
    eval (fun i => ∑ b ∈ s, w b i) x = ∑ b ∈ s, eval (w b) x := by
  simp only [eval,sum_mul]
  exact sum_comm

theorem eval_zero (x : I → ℝ) (w : I → ℝ) (h : ∀ i, w i = 0) : eval w x = 0 :=
  sum_eq_zero fun i _ => by rw [h,zero_mul]

end Assignment

end
end ReciprocalSeed.Reservoir
end

section
namespace ReciprocalSeed.Reservoir
noncomputable section

open ReciprocalStrips ReciprocalStrips.Tail ReciprocalStrips.EndBound Finset


/-- A direct row charge can appear in just one bin. -/
def pieceWidth (r : Shape) (b : ℕ) : ℝ :=
  if level (b+1) < r.h ∧ r.h ≤ level b then r.w else 0

theorem pieceWidth_nonneg {r : Shape} (hw : 0 ≤ r.w) (b : ℕ) :
    0 ≤ pieceWidth r b := by
  unfold pieceWidth
  split <;> simp [hw]

theorem bin_exclusive {r : Shape} {a b : ℕ} (ha : Bin a r.h) (hb : Bin b r.h) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (ha.1.not_ge (hb.2.trans (level_down (by omega) h))).elim
  · exact h
  · exact (hb.1.not_ge (ha.2.trans (level_down (by omega) h))).elim

theorem bin_sum {r : Shape} (hw : 0 ≤ r.w) (n : ℕ) :
    ∑ b : Fin n, pieceWidth r b.val ≤ r.w := by
  by_cases h : ∃ b : Fin n, Bin b.val r.h
  · obtain ⟨a,ha⟩ := h
    have he : pieceWidth r a.val = r.w := by unfold Bin at ha; rw [pieceWidth,ite_eq_left ha]
    rw [sum_eq_single a,he]
    · intro b _ hb
      exact ite_eq_right (fun h => hb (Fin.ext (bin_exclusive (r:=r) h ha)))
    · simp
  · have hz (b : Fin n) : pieceWidth r b.val = 0 :=
      ite_eq_right (fun hb => h ⟨b,hb⟩)
    simpa only [hz,sum_const_zero] using hw

theorem join_bins (r : Shape) {j : ℕ} (hj : 0 < j) (m : ℕ) :
    ∑ a ∈ range m, pieceWidth r (j+a) =
      if level (j+m) < r.h ∧ r.h ≤ level j then r.w else 0 := by
  induction m with
  | zero =>
    simp only [range_zero,sum_empty,Nat.add_zero]
    rw [ite_eq_right (fun h => h.1.not_ge h.2)]
  | succ m ih =>
    rw [sum_range_succ,ih,pieceWidth,← Nat.add_assoc]
    have ha : level (j+m) ≤ level j := level_down hj (by omega)
    have hb : level (j+m+1) ≤ level (j+m) := level_down (by omega) (by omega)
    split_ifs <;> grind

theorem row_bins (r : Shape) {j : ℕ} (hj : base ≤ j) :
    Tail.rows j r = ∑ a ∈ range 20, pieceWidth r (j+a) := by
  rw [join_bins r (base_pos hj)]
  rfl

theorem sum_quotients {α : Type} (s : Finset α) (f : α → ℝ) (d : ℝ) :
    (∑ x ∈ s, f x) / d = ∑ x ∈ s, f x / d := by simp only [div_eq_mul_inv,sum_mul]

namespace Portion

variable {i n : ℕ} (p : Portion i)

def slot (n k b : ℕ) : ℝ :=
  (pieceWidth (p.row (splitPoint n k)) b +
    pieceWidth (p.row (splitPoint n (partner n k))) b) / ceiling i

theorem box_nonneg {u : ℝ} : 0 ≤ (p.row u).w := (mul_pos p.vpos p.spos).le

theorem slot_nonneg (n k b : ℕ) : 0 ≤ p.slot n k b :=
  div_nonneg (add_nonneg (pieceWidth_nonneg p.box_nonneg _)
    (pieceWidth_nonneg p.box_nonneg _)) (ceiling_pos _).le

theorem slot_sum (n k : ℕ) :
    ∑ b : Fin n, p.slot n k b.val ≤ 13 := by
  simp only [slot,← sum_quotients,sum_add_distrib]
  apply (div_le_iff₀ (ceiling_pos i)).mpr
  refine (add_le_add (bin_sum p.box_nonneg _) (bin_sum p.box_nonneg _)).trans ?_
  change p.v*p.s+p.v*p.s ≤ _
  linarith [mul_le_mul_of_nonneg_right p.ok.2.1 p.spos.le,p.hi]

theorem slot_zero (h : Horizon i n) (k : Pick n) {b : ℕ} (hb : n ≤ b) :
    p.slot n k.val b = 0 := by
  have hlt := (level_down h.pos hb).trans_lt h.cutoff
  have hw {m : ℕ} (hm : m ∈ choices n) :
      pieceWidth (p.row (splitPoint n m)) b = 0 := by
    obtain ⟨h1,h2⟩ := fraction_range h.pos hm
    have ht := hlt.trans_le (p.height_bounds h1 h2).1
    exact ite_eq_right (fun ht' => ht.not_ge ht'.2)
  rw [slot,hw k.property,hw (partner_mem k.property),add_zero,zero_div]

theorem twoRows_bins {j : ℕ} (hj : base ≤ j) (n k : ℕ) :
    p.twoRows j n k = ceiling i * ∑ a ∈ range 20, p.slot n k (j+a) := by
  unfold twoRows direct slot
  rw [row_bins _ hj,row_bins _ hj,← sum_quotients,mul_div_cancel₀ _ (ceiling_pos i).ne',
    sum_add_distrib]

theorem twoRows_zero (h : Horizon i n) (k : Pick n) {j : ℕ}
    (hz : level j < 9/100*ceiling i) : p.twoRows j n k.val = 0 := by
  obtain ⟨ha,hb⟩ := fraction_range h.pos k.property
  obtain ⟨hc,hd⟩ := fraction_range h.pos (partner_mem k.property)
  rw [twoRows,p.direct_zero ha hb hz,p.direct_zero hc hd hz,add_zero]

end Portion

end
end ReciprocalSeed.Reservoir
end

section
namespace ReciprocalSeed.Reservoir
noncomputable section

open ReciprocalStrips ReciprocalStrips.Tail ReciprocalStrips.EndBound Finset


namespace Assignment
open Allocation Panels
open scoped Classical

variable {i n : ℕ} {A : Type} [Fintype A] (p : A → Portion i)

def slotVec (n b : ℕ) (u : A × Pick n) := (p u.1).slot n u.2.val b
def widthVec (n j : ℕ) (u : A × Pick n) := (p u.1).twoRows j n u.2.val
def feeVec (n j : ℕ) (u : A × Pick n) := (p u.1).twoFees j n u.2.val
def totalVec (n j : ℕ) (u : A × Pick n) := (p u.1).totalDue j n u.2.val

theorem width_eval {j : ℕ} (hj : base ≤ j) (x : A × Pick n → ℝ) :
    eval (widthVec p n j) x =
      ceiling i * ∑ b ∈ range 20, eval (slotVec p n (j+b)) x := by
  have he : widthVec p n j =
      fun u => ceiling i * ∑ b ∈ range 20, slotVec p n (j+b) u :=
    funext fun u => (p u.1).twoRows_bins hj _ _
  rw [he,eval_scale,eval_total x (range 20) (fun b => slotVec p n (j+b))]

theorem width_round {j : ℕ} (h : Horizon i n) (hj : base ≤ j) (x y : A × Pick n → ℝ)
    (hw : ∀ b : Fin n, eval (slotVec p n b.val) y ≤ eval (slotVec p n b.val) x + 389/25) :
    eval (widthVec p n j) y - eval (widthVec p n j) x ≤
      20*(389/25)*active i j := by
  unfold active
  split
  · have he (b : ℕ) : eval (slotVec p n b) y - eval (slotVec p n b) x ≤ 389/25 := by
      rcases lt_or_ge b n with hb|hb
      · linarith only [hw ⟨b,hb⟩]
      · have hz (u : A × Pick n) : slotVec p n b u = 0 := (p u.1).slot_zero h u.2 hb
        rw [eval_zero _ _ hz,eval_zero _ _ hz]
        norm_num
    rw [width_eval p hj,width_eval p hj,← mul_sub,← sum_sub_distrib,mul_comm _ (ceiling i)]
    apply mul_le_mul_of_nonneg_left _ (ceiling_pos _).le
    simpa using sum_le_sum (s:=range 20) (fun b _ => he (j+b))
  · rename_i hh
    have hz (u : A × Pick n) : widthVec p n j u = 0 :=
      (p u.1).twoRows_zero h u.2 (lt_of_not_ge hh)
    rw [eval_zero _ _ hz,eval_zero _ _ hz]
    simp

theorem fee_round (a : A × Pick n → Panels.Pair)
    (ha : ∀ u j, ceiling i * (a u).bill (mark i j) = feeVec p n j u)
    (x y : A × Pick n → ℝ)
    (he : ∀ m, eval (fun u => (a u).bill m) y ≤ eval (fun u => (a u).bill m) x + 6224)
    (j : ℕ) :
    eval (feeVec p n j) y - eval (feeVec p n j) x ≤ 6224 * ceiling i := by
  have hf : feeVec p n j = fun u => ceiling i * (a u).bill (mark i j) :=
    funext fun u => (ha u j).symm
  rw [hf,eval_scale,eval_scale]
  linarith only [mul_le_mul_of_nonneg_left (he (mark i j)) (ceiling_pos i).le]

theorem eval_combined (x : A × Pick n → ℝ) (j : ℕ) :
    eval (totalVec p n j) x =
      eval (widthVec p n j) x / width j + eval (feeVec p n j) x := by
  rw [← eval_quotient]
  simp only [eval,totalVec,Portion.totalDue,add_mul,sum_add_distrib,widthVec,feeVec]

theorem adjusted_bound {j : ℕ} (h : Horizon i n) (hj : base ≤ j) :
    eval (totalVec p n j) (uniform n) ≤ ∑ a, (p a).purse j := by
  apply under_mean h.pos
  intro a
  have ht := (p a).mean h hj
  rw [← sum_attach] at ht
  exact ht

theorem simultaneous (h : Horizon i n) :
    ∃ f : A → Pick n, ∀ j, base ≤ j →
      ∑ a, (p a).totalDue j n (f a).val ≤ (∑ a, (p a).purse j) + endError i j := by
  let x : A × Pick n → ℝ := uniform n
  let w : Fin n → A × Pick n → ℝ := fun b => slotVec p n b.val
  choose a ha using fun u : A × Pick n => (p u.1).encode h.pos u.2
  have hw : ∀ b u, 0 ≤ w b u := fun b u => (p u.1).slot_nonneg n u.2.val b.val
  have hW : ∀ u, ∑ b, w b u ≤ 13 := fun u => (p u.1).slot_sum n u.2.val
  obtain ⟨y,hy,ho,hb,hc,_⟩ := Panels.realize Prod.fst w a hw hW x
    (fun _ => by unfold x uniform; positivity) (uniform_total h.pos)
  obtain ⟨f,hf⟩ := from_integral y hy ho
  refine ⟨f,fun j hj => ?_⟩
  have hv := width_round p h hj x y hb
  have he := fee_round p a ha x y hc j
  have hu : eval (totalVec p n j) x ≤ ∑ b, (p b).purse j := adjusted_bound p h hj
  have hd := div_le_div_of_nonneg_right hv (width_pos j).le
  rw [sub_div] at hd
  change (∑ b, totalVec p n j (b,f b)) ≤ _
  rw [← hf,eval_combined]
  rw [eval_combined] at hu
  unfold endError
  linarith only [hu,hd,he]

end Assignment

end
end ReciprocalSeed.Reservoir
end

section
namespace ReciprocalSeed.Reservoir
noncomputable section

open ReciprocalStrips ReciprocalStrips.Tail ReciprocalStrips.EndBound Finset


section

variable {α : Type} {i : ℕ}

/-- Reassemble all of the portions without imposing any compatibility
between their placements. -/
theorem join_portions (p : α → Portion i) (bs : α → List RowBooking)
    (h : ∀ a, Cut [(p a).box] ((bs a).map RowBooking.rect))
    (ha : ∀ a, ∀ b ∈ bs a, allowed i b) (xs : List α) :
    Cut (xs.map (fun a => (p a).box)) ((xs.flatMap bs).map RowBooking.rect) ∧
    (∀ b ∈ xs.flatMap bs, allowed i b) ∧
    ∀ j, ((xs.flatMap bs).map (RowBooking.weight j)).sum =
      (xs.map fun a => ((bs a).map (RowBooking.weight j)).sum).sum := by
  induction xs with
  | nil => exact ⟨Cut.refl _,by simp,fun _ => rfl⟩
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_append,List.map_cons]
    refine ⟨(h x).append ih.1,?_,?_⟩
    · intro b hb
      exact (List.mem_append.mp hb).elim (ha x b) (ih.2.1 b)
    · intro j
      rw [List.map_append,List.sum_append,ih.2.2,List.map_cons,List.sum_cons]

theorem get_map (xs : List α) {β : Type} (f : α → β) :
    ((List.finRange xs.length).map (fun a => f (xs.get a))) = xs.map f := by
  have hm : (List.finRange xs.length).map xs.get = xs := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  simpa only [List.map_map,Function.comp_def] using congrArg (List.map f) hm

theorem book_portions (ps : List (Portion i)) :
    ∃ rs : List RowBooking, Cut (ps.map Portion.box) (rs.map RowBooking.rect) ∧
      (∀ r ∈ rs, allowed i r) ∧ ∀ j, base ≤ j →
        (rs.map (RowBooking.weight j)).sum ≤
          (ps.map fun p => p.purse j).sum + endError i j := by
  obtain ⟨n,h⟩ := horizon_exists i
  obtain ⟨f,hf⟩ := Assignment.simultaneous ps.get h
  choose bs hc ha hw using fun a : Fin ps.length => (ps.get a).construct h.pos (f a)
  obtain ⟨hp,hr,hs⟩ := join_portions ps.get bs hc ha (List.finRange ps.length)
  rw [get_map ps Portion.box] at hp
  refine ⟨_,hp,hr,fun j hj => ?_⟩
  rw [hs,← Fin.sum_univ_def]
  have hu := hf j hj
  rw [Fin.sum_univ_def (fun a => (ps.get a).purse j),get_map ps (fun p => p.purse j)] at hu
  simpa only [hw] using hu

/-- Every eligible list of ends at stage i admits one simultaneous physical
cut and charges valid at *all* scales, including all later stages. -/
theorem book_ends (es : List Shape)
    (h : ∀ e ∈ es, usable e ∧ ceiling (i+1) < small e ∧ small e ≤ ceiling i) :
    ∃ rs : List RowBooking, Cut es (rs.map RowBooking.rect) ∧
      (∀ r ∈ rs, 9/100*ceiling i ≤ r.rect.h ∧ r.rect.h ≤ 9/10*ceiling i) ∧
      ∀ j, base ≤ j → (rs.map (RowBooking.weight j)).sum ≤ load j [] es + endError i j := by
  obtain ⟨ps,hp,he⟩ := prepare_ends es h
  obtain ⟨rs,hr,ha,hw⟩ := book_portions ps
  refine ⟨rs,hp.trans hr,ha,fun j hj => ?_⟩
  simpa only [load,List.map_nil,List.sum_nil,zero_div,zero_add,he] using hw j hj

end

end
end ReciprocalSeed.Reservoir
end

section
namespace ReciprocalStrips.Tail.Physical
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


def edge (i : ℕ) := max first (atPlace i)

theorem edge_next (i : ℕ) : edge (i+1) = atPlace (i+1) := by
  have := q_step i
  have := first_le_q i
  unfold edge atPlace
  omega

theorem edge_bound (i : ℕ) : edge i < atPlace (i+1) ∧ base ≤ atPlace (i+1) := by
  have hs := q_step i
  have hf := first_le_q i
  unfold edge atPlace
  unfold first base at *
  omega

theorem edge_first (i : ℕ) : first ≤ edge i := le_max_left _ _
theorem edge_at (i : ℕ) : atPlace i ≤ edge i := le_max_right _ _

theorem first_pos {j : ℕ} (hj : first ≤ j) : 0 < j :=
  lt_of_lt_of_le (by decide : 0 < first) hj

theorem next_floor (i : ℕ) : base ≤ q (i+1) :=
  (edge_bound i).2.trans (Nat.sub_le _ _)

structure Line where
  rect : Shape
  fee : ℕ → ℝ

def fresh (r : Shape) : Line := ⟨r,fun l => oldTip l r⟩

def booked (r : RowBooking) : Line := ⟨r.rect,r.fee⟩

def bin (a : Line) : ℕ := index a.rect.h
def weight (l : ℕ) (a : Line) : ℝ := rows l a.rect/width l + a.fee l

structure Good (a : Line) : Prop where
  reg : regular a.rect
  top : a.rect.h ≤ level base
  nonneg : ∀ l, 0 ≤ a.fee l
  pays : ∀ ns, Ordinary a.rect ns → (∀ n ∈ ns, Takes (bin a) n) →
    ∀ l, base ≤ l → ends l (tip a.rect ns) ≤ a.fee l

def Lines (j : ℕ) (as : List Line) : Prop :=
  ∀ a ∈ as, Good a ∧ j ≤ bin a

def Ends (i : ℕ) (es : List Shape) : Prop :=
  ∀ e ∈ es, usable e ∧ small e ≤ ceiling i

theorem good_fresh {r : Shape} (h : regular r) (ht : r.h ≤ level base) : Good (fresh r) :=
  ⟨h,ht,fun l => oldTip_nonneg l h,fun _ ho hn l _ => oldTip_ge l ht ho hn⟩

theorem Good.bounds {a : Line} (h : Good a) : Bin (bin a) a.rect.h :=
  index_bin h.reg.1 h.top

theorem Good.high {a : Line} {j : ℕ} (h : Good a) (hj : 0 < j) (ha : j ≤ bin a) :
    a.rect.h ≤ level j := h.bounds.2.trans (level_down hj ha)

theorem born {r : Shape} {i : ℕ} (hr : regular r) (ht : r.h ≤ 9/10*ceiling i) :
    r.h ≤ level base ∧ q (i+1) ≤ index r.h := by
  have h := ht.trans (ceiling_slow i).le
  have hb := h.trans (level_down (base_pos le_rfl) (next_floor i))
  exact ⟨hb,bin_ge (index_bin hr.1 hb) h⟩

theorem good_booked {r : RowBooking} {i : ℕ} (h : r.rect.h ≤ 9/10*ceiling i) :
    Good (booked r) ∧ q (i+1) ≤ bin (booked r) := by
  obtain ⟨ht,hh⟩ := born r.reg h
  exact ⟨⟨r.reg,ht,r.nonneg,fun ns ho _ l hl => r.pays ns ho l hl⟩,hh⟩

theorem newborn {i j n : ℕ} {H : ℝ} (hj : edge i ≤ j) (hn : Takes j n)
    (hh : Bin j H) :
    Good (fresh (roof H n)) ∧ q (i+1) ≤ bin (fresh (roof H n)) := by
  have hf := (edge_first i).trans hj
  have hr := new_regular hf hn hh
  have hh' : H ≤ ceiling i := hh.2.trans (level_down (atPlace_pos _) ((edge_at i).trans hj))
  have hl := (stripe_bounds hf hn hh).1
  have hm := wide_close hn.1
  have hh'' : (roof H n).h ≤ 9/10*ceiling i := by
    change H - high n ≤ _
    linarith only [hl,hm,hh',high_pos n]
  obtain ⟨ht,hk⟩ := born hr hh''
  exact ⟨good_fresh hr ht,hk⟩

variable {as bs : List Line} {i j k : ℕ} {es fs : List Shape}

theorem Lines.append (ha : Lines j as) (hb : Lines j bs) : Lines j (as ++ bs) :=
  fun a h => (List.mem_append.mp h).elim (ha a) (hb a)

theorem Lines.weaken (ha : Lines j as) (h : k ≤ j) : Lines k as :=
  fun a hm => ⟨(ha a hm).1,h.trans (ha a hm).2⟩

theorem Ends.append (ha : Ends i es) (hb : Ends i fs) : Ends i (es ++ fs) :=
  fun a h => (List.mem_append.mp h).elim (ha a) (hb a)

theorem bill_rows (ha : Lines j as) (l : ℕ) :
    ((as.map Line.rect).map (rows l)).sum / width l ≤ (as.map (weight l)).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have hn := (ha a (by simp)).1.nonneg l
    have ht := ih fun b h => ha b (List.mem_cons_of_mem _ h)
    simp only [List.map_cons,List.sum_cons,add_div,weight]
    exact add_le_add (le_add_of_nonneg_right hn) ht

theorem ends_nonneg (he : Ends i es) (l : ℕ) : 0 ≤ (es.map (ends l)).sum := by
  apply List.sum_nonneg
  intro z hz
  obtain ⟨r,h,rfl⟩ := List.mem_map.mp hz
  have hh := small_pos (he r h).1
  have hx := lower_pos l
  have hw := sub_nonneg.mpr (small_le_big r)
  unfold ends EndBound.potential EndBound.price
  split <;> positivity

theorem bill_fresh (l : ℕ) (rs : List Shape) :
    ((rs.map fresh).map (weight l)).sum = (rs.map (ordinaryCost l)).sum := by
  rw [List.map_map]
  rfl

end
end ReciprocalStrips.Tail.Physical
end

section
namespace ReciprocalStrips.Tail.Physical
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


def numbers (z : Spent) : List ℕ := List.range' 1 125000005 ++ z.map Prod.fst
def placed (z : Spent) := (z.map Prod.fst).map Shape.tile
def loose (as : List Line) (es cs : List Shape) := as.map Line.rect ++ es ++ cs

structure Layout (z : Spent) (as : List Line) (es cs : List Shape) : Prop where
  pack : Pack unitBoard ((numbers z).map Shape.tile ++ loose as es cs)
  area : mass ((numbers z).map Shape.tile ++ loose as es cs) = 1

variable {z r : Spent} {as bs : List Line} {es cs fs ds : List Shape} {j i : ℕ}

theorem Layout.move (a : Layout z as es cs)
    (h : Cut (loose as es cs) (placed r ++ loose bs fs ds)) :
    Layout (z++r) bs fs ds := by
  have he : (numbers (z++r)).map Shape.tile =
      (numbers z).map Shape.tile ++ placed r := by
    simp only [numbers,placed,List.map_append,List.append_assoc]
  constructor
  · rw [he,List.append_assoc]
    exact h.rel _ a.pack
  · rw [he,List.append_assoc,mass_append,← h.mass_eq,← mass_append]
    exact a.area

theorem Layout.revise (a : Layout z as es cs)
    (h : Cut (loose as es cs) (loose bs fs ds)) : Layout z bs fs ds := by
  constructor
  · exact h.rel _ a.pack
  · rw [mass_append,← h.mass_eq,← mass_append]
    exact a.area

theorem Layout.perm (a : Layout z as es cs)
    (hz : z.Perm r) (ha : as.Perm bs) : Layout r bs es cs := by
  have hp : (numbers z).Perm (numbers r) := (hz.map Prod.fst).append_left _
  have hp' := (hp.map Shape.tile).append (((ha.map Line.rect).append_right es).append_right cs)
  exact ⟨a.pack.perm hp',(mass_perm hp').symm.trans a.area⟩

theorem Layout.sum (a : Layout z as es cs) :
    mass ((numbers z).map Shape.tile) + mass (as.map Line.rect) + mass es + mass cs = 1 := by
  simpa only [loose,mass_append,add_assoc] using a.area

structure Paid (z : Spent) : Prop where
  lower : ∀ p ∈ z, start ≤ p.1
  unique : (z.map Prod.fst).Nodup
  payment : ∀ l, base ≤ l → (z.map (charged l)).sum ≤ newLimit l

theorem paid_of {i : ℕ} (h : Earned i z) : Paid z := ⟨h.lower,h.unique,h.payment⟩

theorem Paid.lower' (a : Paid z) {n : ℕ} (h : n ∈ z.map Prod.fst) : start ≤ n := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact a.lower p hp

theorem Paid.distinct (a : Paid z) : (numbers z).Nodup := by
  refine List.nodup_append.mpr ⟨List.nodup_range' _,a.unique,?_⟩
  intro n hn m hz
  have h := a.lower' hz
  have := List.mem_range'_1.mp hn
  unfold start at h
  omega

def Past (j : ℕ) (z : Spent) := ∀ p ∈ z, column p.1 < j+30

theorem Past.append (h : Past j z) (h' : Past j r) : Past j (z++r) :=
  fun p hp => (List.mem_append.mp hp).elim (h p) (h' p)

theorem Past.step (h : Past j z) : Past (j+1) z :=
  fun p hp => by have := h p hp; omega

theorem Past.highs (h : Past j z) (hj : first ≤ j) (a : Paid z) :
    ∀ n ∈ numbers z, 0 < n ∧ level (j+30) ≤ high n := by
  intro n hn
  rcases List.mem_append.mp hn with hh|hh
  · obtain ⟨hl,hu⟩ := List.mem_range'_1.mp hh
    refine ⟨hl,(level_down (by decide : 0 < first+30) (Nat.add_le_add_right hj _)).trans ?_⟩
    have hm : (n:ℝ) ≤ 125000005 := by exact_mod_cast (show n ≤ 125000005 by omega)
    change level (first+30) ≤ 1/((n:ℝ)+1)
    rw [le_div_iff₀ (by positivity)]
    norm_num [first,level,B]
    linarith
  · have hs := a.lower' hh
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hh
    exact ⟨label_pos hs,(level_down (by omega) (h p hp)).trans (column_bin hs).1.le⟩

def Covers (j : ℕ) (z : Spent) := ∀ n, start ≤ n → column n < j+10 → n ∈ z.map Prod.fst

theorem small_mem {n : ℕ} (hn : 0 < n) (hs : n < start) (z : Spent) : n ∈ numbers z := by
  unfold start at hs
  exact List.mem_append.mpr (.inl (List.mem_range'_1.mpr ⟨hn,by omega⟩))

theorem Covers.contains (h : Covers j z) {n : ℕ} (hn : 0 < n) (hk : n < beginAt (j+10)) :
    n ∈ numbers z := by
  by_cases hs : n < start
  · exact small_mem hn hs z
  have hs' := not_lt.mp hs
  exact List.mem_append.mpr (.inr (h n hs' (lt_of_not_ge fun hh =>
    hk.not_ge ((begin_iff (by omega)).mpr ⟨hs',hh⟩))))

theorem Covers.mass_lower (h : Covers j z) (hj : first ≤ j) :
    1 - level j ≤ mass ((numbers z).map Shape.tile) := by
  let m := beginAt (j+10)
  have hm : start ≤ m ∧ j+10 ≤ column m := (begin_iff (by omega)).mp le_rfl
  have hp := label_pos hm.1
  have hu : 1/(m:ℝ) < level j := wide_below hm.1 hj (by omega)
  have ht : List.range' 1 (m-1) ⊆ numbers z := by
    intro n hn
    obtain ⟨hl,hh⟩ := List.mem_range'_1.mp hn
    apply h.contains hl
    change n < m
    omega
  obtain ⟨s,hs⟩ := extend_perm (List.nodup_range' _) ht
  have hg := mass_perm (hs.map Shape.tile)
  rw [List.map_append,mass_append,mass_span (by decide),Nat.cast_one,div_one] at hg
  have he : 1 + ((m-1:ℕ):ℝ) = (m:ℝ) := by
    exact_mod_cast (show 1 + (m-1) = m by omega)
  rw [he] at hg
  have hz : 0 ≤ mass (s.map Shape.tile) := by
    unfold mass
    rw [List.map_map]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hx
    simp only [Function.comp_apply,Shape.area,Shape.tile]
    positivity
  linarith only [hg,hz,hu]

theorem Layout.unused (a : Layout z as es cs) (ha : Lines j as) (he : Ends i es)
    (hj : first ≤ j) (h : Covers j z) : mass cs ≤ level j := by
  have hp : 0 ≤ mass (as.map Line.rect) := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    have hr := (ha b hb).1.reg
    exact mul_nonneg (hr.1.le.trans hr.2) hr.1.le
  have hq : 0 ≤ mass es := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    have hd := (he r hr).1
    exact mul_nonneg hd.1.le hd.2.le
  linarith only [hp,hq,h.mass_lower hj,a.sum]

end
end ReciprocalStrips.Tail.Physical
end

section
namespace ReciprocalStrips.Tail.Physical
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


def depth (j : ℕ) := if hj : first ≤ j then (Stage.exists hj).choose else 0

theorem depth_stage (j : ℕ) (hj : first ≤ j) : Stage j (depth j) := by
  rw [depth,dite_eq_left hj]
  exact (Stage.exists hj).choose_spec

theorem depth_first : depth first = 0 := (depth_stage _ le_rfl).unique stage_start

def Sized (v : ℝ) := 896/1000000000 ≤ v ∧ v ≤ 902/1000000000

theorem Sized.pos {v : ℝ} (h : Sized v) : 0 < v := lt_of_lt_of_le (by norm_num) h.1

theorem Sized.space {j : ℕ} {v : ℝ} (h : Sized v) (hj : first ≤ j) :
    level j ≤ blade v (depth j) := by
  have ht := (depth_stage j hj).1
  unfold threshold at ht
  have hs : 31450*(2:ℝ)^depth j ≤ 2*j := by exact_mod_cast ht
  have hk : (18471:ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < (j:ℝ) := by linarith
  have hv := h.1
  have h₂ : (18471:ℝ)^2 ≤ (j:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hk _
  have h₃ := mul_le_mul_of_nonneg_right h₂ hp.le
  unfold level blade B
  field_simp
  linarith only [hs,h₃,mul_le_mul_of_nonneg_right hv (pow_pos hp 3).le,hp]

def halfCost (v : ℝ) (l j : ℕ) : ℝ := by
  classical
  exact if Hit l (level j/2) then 2*blade v (depth j) else 0

def risk (v : ℝ) (l j : ℕ) :=
  pairPrice v j (depth j) + halfCost v l j / width l

theorem risk_total {v : ℝ} (hv : Sized v) {l : ℕ} (hl : base ≤ l) (j : ℕ) :
    14/5*(59*v) + ∑ t ∈ Ico first j, risk v l t ≤ 12/10000 + 192/10000 := by
  have hs : ∀ t ∈ Ico first j, first ≤ t := fun _ h => (mem_Ico.mp h).1
  have hf := full_price hv.pos.le hv.2 le_rfl depth_stage _ hs
  have hh : (∑ t ∈ Ico first j, halfCost v l t) / width l ≤ 192/10000 := by
    apply half_budget hv.pos.le hv.2 hl depth
    intro t ht
    refine ⟨hs t ht,depth_stage t (hs t ht),?_,?_⟩
    · unfold halfCost
      split
      · exact le_rfl
      · exact mul_nonneg (by norm_num) (blade_nonneg hv.pos.le _)
    · exact fun h => ite_eq_right h
  unfold risk
  have he : (∑ x ∈ Ico first j, halfCost v l x / width l) = (∑ x ∈ Ico first j, halfCost v l x) / width l := by
    simp only [div_eq_mul_inv,sum_mul]
  rw [sum_add_distrib,he,← add_assoc]
  exact add_le_add hf hh

def fund (v : ℝ) (d : ℕ) (cs : List Shape) := 14/5*(capital v d cs + long cs)

theorem fund_nonneg {v : ℝ} {d : ℕ} {cs : List Shape} (hv : Sized v)
    (hc : Columns (blade v d) cs) : 0 ≤ fund v d cs := by
  have hx : 0 ≤ long cs := by
    rw [uniform_width (fun c h => (hc c h).1)]
    exact mul_nonneg (Nat.cast_nonneg _) (blade_nonneg hv.pos.le _)
  have hr := rise_nonneg hc
  have hp := hv.pos
  have hu := scale_pos
  unfold fund capital ReciprocalSeed.Reservoir.reserve
  positivity

def credit (v : ℝ) (i j : ℕ) (z : Spent) (l : ℕ) :=
  oldLimit l + 352/100000 + (z.map (charged l)).sum +
  (∑ t ∈ range i, endError t l) + 1563/100000 + 14/5*(59*v) +
  ∑ t ∈ Ico first j, risk v l t

theorem credit_bound {v : ℝ} (hv : Sized v) {l : ℕ} (hl : base ≤ l)
    {z : Spent} (hz : (z.map (charged l)).sum ≤ newLimit l) (i j : ℕ) :
    credit v i j z l ≤ 124/125 := by
  unfold credit
  linarith only [hz,risk_total hv hl j,endError_all i l,budget l]

theorem credit_move (v : ℝ) (i j : ℕ) (z r : Spent) (l : ℕ) :
    credit v i j (z++r) l = credit v i j z l + (r.map (charged l)).sum := by
  rw [credit,credit,List.map_append,List.sum_append]
  ring

theorem credit_step (v : ℝ) (i j : ℕ) (z : Spent) (l : ℕ) (hj : first ≤ j) :
    credit v i (j+1) z l = credit v i j z l + risk v l j := by
  rw [credit,credit,sum_Ico_succ_top hj,← add_assoc]

theorem credit_ends (v : ℝ) (i j : ℕ) (z : Spent) (l : ℕ) :
    credit v (i+1) j z l = credit v i j z l + endError i l := by
  rw [credit,credit,sum_range_succ]
  ring

def Bill (v : ℝ) (i j d : ℕ) (z : Spent) (as : List Line) (es cs : List Shape) :=
  ∀ l, base ≤ l → (as.map (weight l)).sum + (es.map (ends l)).sum + fund v d cs ≤
    credit v i j z l

theorem Bill.load_le {v : ℝ} {i j d k : ℕ} {z : Spent} {as : List Line}
    {es cs : List Shape} (h : Bill v i j d z as es cs)
    (hv : Sized v) (ha : Lines k as) (hc : Columns (blade v d) cs) {l : ℕ} (hl : base ≤ l)
    (hz : (z.map (charged l)).sum ≤ newLimit l) :
    load l (as.map Line.rect) es ≤ 124/125 := by
  unfold load
  linarith only [bill_rows ha l,h l hl,fund_nonneg hv hc,credit_bound hv hl hz i j]

end
end ReciprocalStrips.Tail.Physical
end

section
namespace ReciprocalStrips.Tail.Physical
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


def sprout (p : ℕ × ℝ) := fresh (roof p.2 p.1)
def growth (r : Spent) := r.map sprout
def Tag (j : ℕ) (p : ℕ × ℝ) := Takes j p.1 ∧ Bin j p.2
def Tagged (j : ℕ) (r : Spent) := ∀ p ∈ r, Tag j p
def Pending (j : ℕ) (r : Spent) := ∀ p ∈ r, ∃ k, j ≤ k ∧ Tag k p

variable {i j k : ℕ} {x y z r s t : Spent}

theorem bill_growth (r : Spent) (l : ℕ) :
    ((growth r).map (weight l)).sum = (r.map (charged l)).sum := by
  rw [growth,List.map_map]
  rfl

theorem Tagged.new (h : Tagged j r) (hj : edge i ≤ j) :
    Lines (q (i+1)) (growth r) := by
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  exact newborn hj (h p hp).1 (h p hp).2

theorem Tagged.past (h : Tagged j r) : Past j r := fun p hp => (h p hp).1.2.2

theorem Tagged.pending (h : Tagged j r) : Pending j r := fun p hp => ⟨j,le_rfl,h p hp⟩

theorem Pending.append (h : Pending j r) (h' : Pending j s) : Pending j (r++s) :=
  fun p hp => (List.mem_append.mp hp).elim (h p) (h' p)

theorem Pending.weaken (h : Pending j r) (h' : k ≤ j) : Pending k r := by
  intro p hp
  obtain ⟨i,hi,ha⟩ := h p hp
  exact ⟨i,h'.trans hi,ha⟩

theorem Pending.nonneg (h : Pending j r) (hj : first ≤ j) (l : ℕ) :
    0 ≤ (r.map (charged l)).sum := by
  apply List.sum_nonneg
  intro a ha
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
  obtain ⟨k,hk,ht⟩ := h p hp
  have hr := new_regular (hj.trans hk) ht.1 ht.2
  unfold charged ordinaryCost
  apply add_nonneg _ (oldTip_nonneg l hr)
  apply div_nonneg _ (width_pos _).le
  unfold rows
  split
  · exact hr.1.le.trans hr.2
  · exact le_rfl

theorem Pending.paid (h : Pending j r) (hj : first ≤ j) (hz : (z++r).Perm t)
    (ht : Paid t) : Paid z := by
  have hd := (hz.map Prod.fst).nodup_iff.mpr ht.unique
  rw [List.map_append] at hd
  refine ⟨fun p hp => ht.lower p (hz.mem_iff.mp (List.mem_append.mpr (.inl hp))),
    (List.nodup_append.mp hd).1,?_⟩
  intro l hl
  have he := (hz.map (charged l)).sum_eq
  rw [List.map_append,List.sum_append] at he
  exact (le_add_of_nonneg_right (h.nonneg hj l)).trans (he.le.trans (ht.payment l hl))

theorem Pending.covers (h : Pending j r) (hz : (z++r).Perm t)
    (ht : Earned i t) (hj : j ≤ atPlace i) : Covers j z := by
  intro n hn hk
  have hm := (hz.map Prod.fst).mem_iff.mpr (ht.covers n hn (by omega))
  rw [List.map_append] at hm
  rcases List.mem_append.mp hm with hm|hm
  · exact hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  obtain ⟨k,hu,ha⟩ := h p hp
  have := ha.1.2.1
  omega

def spares (j : ℕ) (ns : List ℕ) : Spent := ns.map fun n => (n,level j)

theorem tag_spares {ns : List ℕ} (hj : first ≤ j) (hn : ∀ n ∈ ns, Takes j n) :
    Tagged j (spares j ns) := by
  intro p hp
  obtain ⟨n,hm,rfl⟩ := List.mem_map.mp hp
  exact ⟨hn n hm,level_lt (first_pos hj) (by omega),le_rfl⟩

theorem can_fill {ns : List ℕ} (hj : first ≤ j) (hn : ∀ n ∈ ns, Takes j n) :
    Can (level j) ns := by
  intro n hm
  have h := stripe_bounds hj (hn n hm)
    (show Bin j (level j) from ⟨level_lt (first_pos hj) (by omega),le_rfl⟩)
  exact ⟨label_pos (hn n hm).1,h.1,h.2.2⟩

theorem spares_append (j : ℕ) (xs ys : List ℕ) :
    spares j (xs++ys) = spares j xs ++ spares j ys := List.map_append

theorem placed_spares (j : ℕ) (xs : List ℕ) :
    placed (spares j xs) = xs.map Shape.tile := by
  simp only [placed,spares,List.map_map,Function.comp_def]

theorem growth_spares (j : ℕ) (xs : List ℕ) :
    (growth (spares j xs)).map Line.rect = xs.map (roof (level j)) := by
  simp only [growth,spares,List.map_map,Function.comp_def]
  rfl

end
end ReciprocalStrips.Tail.Physical
end

section
namespace ReciprocalStrips.Tail.Physical
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


variable {i j : ℕ} {v : ℝ} {ns ps rs : List ℕ} {cs ds es fs hs : List Shape}

theorem half_good (hh : HalfRows (level j) v hs) (hj : edge i ≤ j) :
    Lines (q (i+1)) (hs.map fresh) := by
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hw,_,he⟩ := hh r hr
  have hp := level_pos (first_pos ((edge_first i).trans hj))
  have ht : level j ≤ ceiling i := level_down (atPlace_pos i) ((edge_at i).trans hj)
  have hg : regular r := ⟨by linarith only [hp,he],by linarith only [hw,he,hp]⟩
  obtain ⟨hu,hb⟩ := born (i:=i) hg (by linarith only [he,ht,hp])
  exact ⟨good_fresh hg hu,hb⟩

theorem cost_split (l : ℕ) (xs : List Shape) :
    (xs.map (ordinaryCost l)).sum =
      (xs.map (rows l)).sum / width l + (xs.map (oldTip l)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,add_div,ordinaryCost]
    ring

theorem half_old (hh : HalfRows (level j) v hs) (hj : edge i ≤ j) (l : ℕ) :
    (hs.map (oldTip l)).sum ≤ (hs.map (fun r => (14:ℝ)/5*(r.h+90*r.w/j))).sum := by
  have hg := half_good hh hj
  have hf := (edge_first i).trans hj
  apply List.sum_le_sum
  intro r hr
  obtain ⟨ha,_⟩ := hg (fresh r) (List.mem_map.mpr ⟨r,hr,rfl⟩)
  have h : regular r := ha.reg
  apply (oldTip_high l h).trans
  have hu : j ≤ index r.h := bin_ge ha.bounds (by
    change r.h ≤ level j
    rw [(hh r hr).2.2]
    linarith only [level_nonneg j])
  have hp : (0:ℝ) < j := by exact_mod_cast first_pos hf
  have hw := h.1.trans_le h.2
  rw [div_mul_eq_mul_div (90:ℝ) (index r.h:ℝ) r.w]
  gcongr

theorem budget_half (b : Batch (level j) (blade v (depth j)) ns cs ps rs ds es fs hs)
    (hv : Sized v) (hj : edge i ≤ j) (l : ℕ) :
    ((hs.map fresh).map (weight l)).sum ≤ risk v l j := by
  have h := half_rows_width (ℓ:=l) hv.pos.le b.halves b.few
  have hc : (hs.map (rows l)).sum ≤ halfCost v l j := by
    unfold halfCost
    split
    · exact h.1
    · rename_i hn
      exact (h.2 hn).le
  rw [bill_fresh,cost_split,risk,add_comm]
  exact add_le_add ((half_old b.halves hj l).trans (b.half_price hv.pos.le))
    (div_le_div_of_nonneg_right hc (width_pos l).le)

theorem tip_bound {r : Shape} (l : ℕ) (h : usable r) :
    ends l r ≤ 14/5*big r := by
  unfold ends EndBound.potential
  have hs := sub_nonneg.mpr (small_le_big r)
  split
  · have hb := (small_pos h).trans_le (small_le_big r)
    positivity
  · linarith only [mul_le_mul_of_nonneg_right (min_le_left (14/5:ℝ)
      (EndBound.price (lower l/small r))) hs]

theorem tips_bound (l : ℕ) (xs : List Shape) (cost : Shape → ℝ)
    (h : ∀ r ∈ xs, usable r ∧ big r ≤ cost r) :
    (xs.map (ends l)).sum ≤ 14/5*(xs.map cost).sum := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
    have ha := h r List.mem_cons_self
    have hb := ih fun s hs => h s (List.mem_cons_of_mem _ hs)
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,mul_add]
    exact add_le_add ((tip_bound l ha.1).trans
      (mul_le_mul_of_nonneg_left ha.2 (by norm_num))) hb

theorem budget_ends (b : Batch (level j) (blade v (depth j)) ns cs ps rs ds es fs hs)
    (hv : Sized v) (hj : edge i ≤ j) (hc : Columns (blade v (depth j)) cs) :
    Ends i (es++fs) ∧ ∀ l, ((es++fs).map (ends l)).sum + fund v (depth j) ds ≤
      fund v (depth j) cs := by
  have hf := (edge_first i).trans hj
  have ht : level j ≤ ceiling i := level_down (atPlace_pos _) ((edge_at i).trans hj)
  have hp := level_pos (first_pos hf)
  have hh := hv.space hf
  have h₁ : ∀ r ∈ es, usable r ∧ big r ≤ r.h ∧ small r ≤ ceiling i := by
    intro r hr
    obtain ⟨hw,hwe,he⟩ := b.tips r hr
    exact ⟨⟨hw,he.symm ▸ hp⟩,max_le (hwe.trans he.ge) le_rfl,
      (min_le_right _ _).trans (he.le.trans ht)⟩
  have h₂ : ∀ r ∈ fs, usable r ∧ big r ≤ r.w ∧ small r ≤ ceiling i := by
    intro r hr
    obtain ⟨hw,hhp,hhe⟩ := b.small r hr
    exact ⟨⟨hw.symm ▸ blade_pos hv.pos _,hhp⟩,
      max_le le_rfl (hhe.le.trans (hh.trans hw.ge)),
      (min_le_right _ _).trans (hhe.le.trans ht)⟩
  constructor
  · exact Ends.append (fun r hr => ⟨(h₁ r hr).1,(h₁ r hr).2.2⟩)
      (fun r hr => ⟨(h₂ r hr).1,(h₂ r hr).2.2⟩)
  intro l
  have he : (es.map (ends l)).sum ≤ 14/5*rise es :=
    tips_bound l es Shape.h fun r hr => ⟨(h₁ r hr).1,(h₁ r hr).2.1⟩
  have ht' : (fs.map (ends l)).sum ≤ 14/5*long fs :=
    tips_bound l fs Shape.w fun r hr => ⟨(h₂ r hr).1,(h₂ r hr).2.1⟩
  obtain ⟨h₃,h₄⟩ := b.account (blade_nonneg hv.pos.le _) hc
  rw [List.map_append,List.sum_append]
  unfold fund capital
  linarith only [h₃,h₄,he,ht']

end
end ReciprocalStrips.Tail.Physical
end

section
namespace ReciprocalStrips.Tail.Physical
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


structure Scene (v : ℝ) (i j d : ℕ) (z : Spent) (as : List Line) (es cs : List Shape) : Prop where
  size : Sized v
  layout : Layout z as es cs
  ends : Ends i es
  cols : Columns (blade v d) cs
  bill : Bill v i j d z as es cs

variable {v : ℝ} {i j d : ℕ} {z r : Spent} {as bs : List Line} {es cs : List Shape}

theorem Scene.perm (a : Scene v i j d z as es cs) (hp : z.Perm r) (hl : as.Perm bs) :
    Scene v i j d r bs es cs := by
  refine ⟨a.size,a.layout.perm hp hl,a.ends,a.cols,?_⟩
  intro l he
  unfold credit
  rw [← (hl.map (weight l)).sum_eq,← (hp.map (charged l)).sum_eq]
  exact a.bill l he

theorem Scene.available (a : Scene v i (edge i) d z as es cs) {h : List Shape}
    (ha : Lines (edge i) as) (hz : Paid z) (hk : (earlier i (as.map Line.rect)).Perm h) :
    Available i h (as.map Line.rect) := by
  refine ⟨?_,hk,?_⟩
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hg,hh⟩ := ha b hb
    exact ⟨hg.reg,hg.top,(edge_at i).trans hh⟩
  intro l hl
  have hh := a.bill.load_le a.size ha a.cols hl (hz.payment l hl)
  unfold load at hh
  exact (le_add_of_nonneg_right (ends_nonneg a.ends l)).trans hh

theorem Scene.survival (a : Scene v i (j+1) d z as es cs)
    (hj : edge i ≤ j) (hb : j < atPlace (i+1))
    (ha : Lines (j+1) as) (hz : Paid z) (hp : Past j z) : 0 < mass cs := by
  let u := max j base
  have hju : j ≤ u := le_max_left _ _
  have hu : base ≤ u := le_max_right _ _
  have ht : u ≤ q (i+1) := max_le (hb.le.trans (Nat.sub_le _ _)) (next_floor i)
  have hf := (edge_first i).trans hj
  apply survives hf hu hju _ _ _ hz.distinct (hp.highs hf hz) a.layout.sum
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hg,hh⟩ := ha b hb
    refine ⟨hg.reg,hg.high (base_pos hu) (max_le (by omega) ?_)⟩
    exact index_ge hg.reg.1 hg.top
  · intro x hx
    obtain ⟨h₁,h₂⟩ := a.ends x hx
    exact ⟨h₁,h₂.trans (ceiling_bound hu ht)⟩
  · intro l hl
    exact a.bill.load_le a.size ha a.cols (hu.trans hl) (hz.payment _ (hu.trans hl))

theorem Scene.advance (a : Scene v i (j+1) (depth j) z as es cs)
    (hj : first ≤ j) (ha : Lines (j+1) as) (hz : Covers (j+1) z) :
    ∃ ds, Scene v i (j+1) (depth (j+1)) z as es ds := by
  have hn := depth_stage (j+1) (by omega)
  rcases stage_next (depth_stage j hj) with h|⟨hk,h⟩
  · rw [hn.unique h]
    exact ⟨cs,a⟩
  rw [hn.unique h]
  have hu : mass cs ≤ 201/200 * level (threshold (depth j)) := by
    rw [← hk]
    have ht := a.layout.unused ha a.ends (by omega) hz
    linarith only [ht,level_nonneg (j+1)]
  obtain ⟨ds,hcut,hc,hl,hf⟩ := split_account a.size.pos a.cols hu
  refine ⟨ds,a.size,a.layout.revise (hcut.left _),a.ends,hc,?_⟩
  intro l h₁
  apply le_trans _ (a.bill l h₁)
  unfold fund
  rw [hl]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hf le_rfl) (by norm_num))

end
end ReciprocalStrips.Tail.Physical
end

section
namespace ReciprocalStrips.Tail.Physical
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


abbrev Act := Line × List ℕ
def journey (a : Act) : Shape × List ℕ := (a.1.rect,a.2)
def rowSpent (a : Act) := rowUse (journey a)
def used (ts : List Act) := ts.flatMap rowSpent
def lines (ts : List Act) := ts.map Prod.fst
def residue (ts : List Act) := ts.map fun t => tip t.1.rect t.2

structure Legal (a : Act) : Prop where
  good : Good a.1
  count : a.2.length = jobs a.1.rect
  takes : ∀ n ∈ a.2, Takes (bin a.1) n

def Now (j : ℕ) (ts : List Act) := ∀ a ∈ ts, Legal a ∧ bin a.1 = j
def Work (i j : ℕ) (ts : List Act) :=
  ∀ a ∈ ts, Legal a ∧ j ≤ bin a.1 ∧ bin a.1 < atPlace (i+1)
def Free (i j : ℕ) (ds : Defaults) :=
  ∀ d ∈ ds, j ≤ d.2 ∧ d.2 < atPlace (i+1) ∧ Takes d.2 d.1

variable {ts us : List Act} {ds : Defaults} {i j : ℕ} {a : Act}

theorem Legal.ordinary (h : Legal a) : Ordinary a.1.rect a.2 :=
  ordinary_of_takes h.good.reg h.good.top h.count h.takes

theorem Legal.tag (h : Legal a) : Tagged (bin a.1) (rowSpent a) := by
  intro p hp
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hp
  exact ⟨h.takes n hn,h.good.bounds⟩

theorem Work.lines_ok (h : Work i j ts) : Lines j (lines ts) := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact ⟨(h a ha).1.good,(h a ha).2.1⟩

theorem Work.future (h : Work i j ts) : Pending j (used ts) := by
  intro p hp
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hp
  exact ⟨_,(h a ha).2.1,(h a ha).1.tag p hm⟩

theorem Free.future (h : Free i j ds) (hj : first ≤ j) : Pending j (ds.map spareUse) := by
  intro p hp
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
  obtain ⟨hl,_,hn⟩ := h d hd
  exact ⟨d.2,hl,hn,level_lt (first_pos (hj.trans hl)) (by omega),le_rfl⟩

theorem Now.tags (h : Now j ts) : Tagged j (used ts) := by
  intro p hp
  obtain ⟨a,ha,hm⟩ := List.mem_flatMap.mp hp
  rw [← (h a ha).2]
  exact (h a ha).1.tag p hm

theorem Now.tips (h : Now j ts) (hj : edge i ≤ j) : Ends i (residue ts) := by
  intro e he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
  obtain ⟨hg,he⟩ := h a ha
  exact ⟨hg.ordinary.tip_usable,(min_le_right _ _).trans
    (hg.good.high (atPlace_pos i) (((edge_at i).trans hj).trans he.ge))⟩

theorem Now.fees (h : Now j ts) (l : ℕ) (hl : base ≤ l) :
    ((residue ts).map (ends l)).sum ≤ ((lines ts).map (weight l)).sum := by
  rw [residue,lines,List.map_map,List.map_map]
  apply List.sum_le_sum
  intro a ha
  have hg := (h a ha).1
  have he := hg.good.pays _ hg.ordinary hg.takes l hl
  apply he.trans
  apply le_add_of_nonneg_left
  apply div_nonneg _ (width_pos _).le
  unfold rows
  split
  · exact hg.good.reg.1.le.trans hg.good.reg.2
  · exact le_rfl

theorem Now.cut (h : Now j ts) :
    Cut ((lines ts).map Line.rect)
        (placed (used ts) ++ (growth (used ts)).map Line.rect ++ residue ts) := by
  induction ts with
  | nil => exact Cut.refl _
  | cons a ts ih =>
    have h₁ := (h a List.mem_cons_self).1.ordinary.cut
    have h₂ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have ht := h₁.append h₂
    rw [show [a.1.rect] ++ (lines ts).map Line.rect =
        (lines (a::ts)).map Line.rect by rfl] at ht
    apply ht.reorder
    have he : used (a::ts) = rowSpent a ++ used ts := rfl
    have hp : placed (rowSpent a) = a.2.map Shape.tile := by
      simp only [rowSpent,rowUse,journey,placed,List.map_map,Function.comp_def]
    have hf : (growth (rowSpent a)).map Line.rect = a.2.map (roof a.1.rect.h) := by
      simp only [rowSpent,rowUse,journey,growth,List.map_map,Function.comp_def]
      rfl
    have hpp (x y : Spent) : placed (x++y) = placed x ++ placed y := by
      simp only [placed,List.map_append]
    have hff (x y : Spent) : growth (x++y) = growth x ++ growth y := List.map_append
    rw [he,hpp,hff,List.map_append,hp,hf]
    apply Multiset.coe_eq_coe.mp
    simp only [residue,List.map_cons,← Multiset.coe_add,← Multiset.cons_coe,
      ← Multiset.singleton_add,Multiset.coe_nil,add_zero]
    ac_rfl

end
end ReciprocalStrips.Tail.Physical
end

section
namespace ReciprocalStrips.Tail.Physical
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


variable {v : ℝ} {i j : ℕ} {z r t : Spent} {as : List Line}
    {cs ds es fs gs hs : List Shape} {ns ps rs : List ℕ}

theorem Scene.batch (a : Scene v i j (depth j) z as es cs) (hj : edge i ≤ j)
    (b : Batch (level j) (blade v (depth j)) ns cs ps rs ds fs gs hs) :
    Scene v i (j+1) (depth j) (z ++ spares j ps)
      (as ++ (growth (spares j ps) ++ hs.map fresh)) (es ++ (fs++gs)) ds := by
  obtain ⟨he,hf⟩ := budget_ends b a.size hj a.cols
  refine ⟨a.size,a.layout.move ?_,a.ends.append he,b.columns,?_⟩
  · apply (b.cut.left (as.map Line.rect ++ es)).reorder
    rw [placed_spares,loose,List.map_append,List.map_append,growth_spares]
    have h : (hs.map fresh).map Line.rect = hs := by
      simp only [List.map_map,show Line.rect ∘ fresh = id from rfl,List.map_id]
    rw [h]
    apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add]
    ac_rfl
  intro l hl
  rw [credit_move,credit_step _ _ _ _ _ ((edge_first i).trans hj)]
  simp only [List.map_append,List.sum_append,bill_growth]
  have ht := hf l
  rw [List.map_append,List.sum_append] at ht
  linarith only [a.bill l hl,ht,budget_half b a.size hj l]

theorem Scene.fills (a : Scene v i j (depth j) z as es cs)
    (hj : edge i ≤ j) (hb : j < atPlace (i+1))
    (ha : Lines (j+1) as) (hp : Past j z)
    (hn : ∀ n ∈ ns, Takes j n) (hr : Pending j r) (ht : Paid t)
    (hz : (z ++ spares j ns ++ r).Perm t) :
    ∃ bs fs ds, Lines (q (i+1)) bs ∧
      Scene v i (j+1) (depth j) (z ++ spares j ns) (as++bs) fs ds := by
  have hf := (edge_first i).trans hj
  obtain ⟨ps,rs,ds,fs,gs,hs,b⟩ :=
    fill (level_pos (first_pos hf)) (a.size.space hf) (can_fill hf hn) a.cols
  have h₁ : Tagged j (spares j ps) := tag_spares hf fun n hm =>
    hn n (b.labels.symm ▸ List.mem_append.mpr (.inl hm))
  have h₂ : Tagged j (spares j rs) := tag_spares hf fun n hm =>
    hn n (b.labels.symm ▸ List.mem_append.mpr (.inr hm))
  have hbs := (h₁.new hj).append (half_good b.halves hj)
  have a' := a.batch hj b
  have he : ns = ps := by
    have hpaid : Paid (z ++ spares j ps) := by
      rw [b.labels,spares_append,← List.append_assoc z,List.append_assoc (z ++ spares j ps)] at hz
      exact (h₂.pending.append hr).paid hf hz ht
    have hle : j+1 ≤ q (i+1) := le_trans hb (Nat.sub_le _ _)
    have h := a'.survival hj hb (ha.append (hbs.weaken hle)) hpaid (hp.append h₁.past)
    have hnil : rs = [] := by
      by_contra hh
      rw [b.exhausted hh] at h
      simp [mass] at h
    simpa only [hnil,List.append_nil] using b.labels
  rw [he]
  exact ⟨_,_,_,hbs,a'⟩

end
end ReciprocalStrips.Tail.Physical
end

section
namespace ReciprocalStrips.Tail.Physical
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


variable {v : ℝ} {i j d : ℕ} {z r t : Spent} {as bs : List Line} {ts : List Act}
    {cs ds es : List Shape} {ns : List ℕ}

theorem Scene.orders (a : Scene v i j d z (lines ts++as) es cs)
    (hj : edge i ≤ j) (ht : Now j ts) :
    Scene v i j d (z ++ used ts) (as ++ growth (used ts)) (es ++ residue ts) cs := by
  refine ⟨a.size,a.layout.move ?_,a.ends.append (ht.tips hj),a.cols,?_⟩
  · unfold loose
    rw [List.map_append,List.map_append]
    apply (((ht.cut.right _).right _).right _).reorder
    apply Multiset.coe_eq_coe.mp
    simp only [← Multiset.coe_add]
    ac_rfl
  intro l hl
  rw [credit_move]
  have h := a.bill l hl
  simp only [List.map_append,List.sum_append,bill_growth] at h ⊢
  linarith only [h,ht.fees l hl]

theorem Scene.bucket (a : Scene v i j (depth j) z (lines ts++as) es cs)
    (hj : edge i ≤ j) (hb : j < atPlace (i+1))
    (ha : Lines (j+1) as) (hp : Past j z) (hnow : Now j ts)
    (hn : ∀ n ∈ ns, Takes j n) (hr : Pending (j+1) r) (ht : Earned (i+1) t)
    (hz : (z ++ used ts ++ spares j ns ++ r).Perm t) :
    ∃ bs fs ds, Lines (q (i+1)) bs ∧
      Scene v i (j+1) (depth (j+1)) (z ++ used ts ++ spares j ns) (as++bs) fs ds ∧
      Past (j+1) (z ++ used ts ++ spares j ns) := by
  have h₁ := hnow.tags
  have hf := (edge_first i).trans hj
  have h₂ := tag_spares hf hn
  have hq : j+1 ≤ q (i+1) := le_trans hb (Nat.sub_le _ _)
  have hnew := h₁.new hj
  have ha' := ha.append (hnew.weaken hq)
  obtain ⟨bs,fs,ds,hh,hh'⟩ := (a.orders hj hnow).fills hj hb ha' (hp.append h₁.past)
    hn (hr.weaken (by omega : j ≤ j+1)) (paid_of ht) hz
  have he := hr.covers hz ht hb
  obtain ⟨ds',hds'⟩ := hh'.advance hf (ha'.append (hh.weaken hq)) he
  rw [List.append_assoc as] at hds'
  exact ⟨_,_,ds',hnew.append hh,hds',((hp.append h₁.past).append h₂.past).step⟩

def Side (i : ℕ) (k : List Shape) (as : List Line) :=
  Lines (atPlace (i+1)) as ∧ (earlier (i+1) (as.map Line.rect)).Perm k

theorem later_none (ha : Lines (q i) as) : earlier i (as.map Line.rect) = [] := by
  unfold earlier
  apply List.filter_eq_nil_iff.mpr
  intro r hr
  obtain ⟨a,hm,rfl⟩ := List.mem_map.mp hr
  simpa [bin] using (not_lt.mpr (ha a hm).2)

theorem Side.append {k : List Shape} (h : Side i k as) (hb : Lines (q (i+1)) bs) :
    Side i k (as++bs) := by
  refine ⟨h.1.append (hb.weaken (Nat.sub_le _ _)),?_⟩
  rw [List.map_append,earlier,List.filter_append]
  change (earlier (i+1) (as.map Line.rect) ++ earlier (i+1) (bs.map Line.rect)).Perm k
  rw [later_none hb,List.append_nil]
  exact h.2

end
end ReciprocalStrips.Tail.Physical
end

section
namespace ReciprocalStrips.Tail.Physical
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


theorem grouping {α : Type} (p : α → Bool) (xs : List α) :
    ((xs.filter p) ++ (xs.filter fun a => !p a)).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a xs ih =>
    cases h : p a with
    | true =>
      simpa only [List.filter_cons,h,Bool.not_true,Bool.false_eq_true,↓reduceIte,
        List.cons_append] using ih.cons a
    | false =>
      simp only [List.filter_cons,h,Bool.not_false,Bool.false_eq_true,↓reduceIte]
      exact List.perm_middle.trans (ih.cons a)

theorem lines_group {ts xs ys : List Act} (h : (xs++ys).Perm ts) :
    (lines xs++lines ys).Perm (lines ts) := by
  simpa only [lines,List.map_append] using h.map Prod.fst

theorem used_group {ts xs ys : List Act} (h : (xs++ys).Perm ts) :
    (used xs++used ys).Perm (used ts) := by
  simpa only [used,List.flatMap_append] using h.flatMap_right rowSpent

theorem Work.split {i j : ℕ} {ts : List Act} (h : Work i j ts) :
    ∃ xs ys, (xs++ys).Perm ts ∧ Now j xs ∧ Work i (j+1) ys := by
  refine ⟨_,_,grouping (fun a => decide (bin a.1 = j)) ts,?_,?_⟩
  · intro a ha
    obtain ⟨hm,he⟩ := List.mem_filter.mp ha
    exact ⟨(h a hm).1,of_decide_eq_true he⟩
  · intro a ha
    obtain ⟨hm,he⟩ := List.mem_filter.mp ha
    have hn : bin a.1 ≠ j := by simpa using he
    obtain ⟨hg,hj,hh⟩ := h a hm
    exact ⟨hg,by omega,hh⟩

theorem Free.split {i j : ℕ} {ds : Defaults} (h : Free i j ds) :
    ∃ ns ys, (spares j ns ++ ys.map spareUse).Perm (ds.map spareUse) ∧
      (∀ n ∈ ns, Takes j n) ∧ Free i (j+1) ys := by
  let p := fun a : ℕ × ℕ => decide (a.2 = j)
  let xs := ds.filter p
  let ys := ds.filter fun a => !p a
  have hx : ∀ a ∈ xs, Takes j a.1 ∧ a.2 = j := by
    intro a ha
    obtain ⟨hm,he⟩ := List.mem_filter.mp ha
    have he' : a.2 = j := of_decide_eq_true he
    exact ⟨he' ▸ (h a hm).2.2,he'⟩
  refine ⟨xs.map Prod.fst,ys,?_,?_,?_⟩
  · have he : spares j (xs.map Prod.fst) = xs.map spareUse := by
      rw [spares,List.map_map]
      apply List.map_congr_left
      intro a ha
      simp only [Function.comp_def,spareUse,(hx a ha).2]
    rw [he,← List.map_append]
    exact (grouping p ds).map _
  · intro n hn
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hn
    exact (hx a ha).1
  intro a ha
  obtain ⟨hm,he⟩ := List.mem_filter.mp ha
  obtain ⟨hl,hh,ht⟩ := h a hm
  have hn : a.2 ≠ j := by simpa [p] using he
  exact ⟨by omega,hh,ht⟩

theorem compose_work {as : List Line} {os : Orders}
    (h : os.map Prod.fst = as.map Line.rect) :
    ∃ ts : List Act, lines ts = as ∧ ts.map journey = os := by
  induction as generalizing os with
  | nil =>
    have he : os = [] := List.map_eq_nil_iff.mp h
    exact ⟨[],rfl,he.symm⟩
  | cons a as ih =>
    cases os with
    | nil => simp at h
    | cons o os =>
      obtain ⟨r,ns⟩ := o
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨he,h⟩ := h
      subst r
      obtain ⟨ts,h₁,h₂⟩ := ih h
      refine ⟨(a,ns)::ts,?_,?_⟩
      · exact congrArg (List.cons a) h₁
      · exact congrArg (List.cons (a.rect,ns)) h₂

theorem choose_rows (i : ℕ) (as : List Line) :
    ∃ xs ys : List Line, (xs++ys).Perm as ∧ xs.map Line.rect = due i (as.map Line.rect) ∧
      (∀ a ∈ xs, bin a < atPlace (i+1)) ∧
      (∀ a ∈ ys, atPlace (i+1) ≤ bin a) ∧
      earlier (i+1) (ys.map Line.rect) = carry i (as.map Line.rect) := by
  let p := fun a : Line => decide (bin a < atPlace (i+1))
  refine ⟨_,_,grouping p as,?_,?_,?_,?_⟩
  · simp only [due,List.filter_map,Function.comp_def,p,bin]
    rfl
  · intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  · intro a ha
    simpa [p] using (List.mem_filter.mp ha).2
  · simp only [earlier,carry,List.filter_map,List.filter_filter,Function.comp_def,p,bin]
    apply congrArg (List.map Line.rect)
    apply congrArg (fun f => as.filter f)
    funext a
    by_cases h : index a.rect.h < atPlace (i + 1)
    · simp [h,not_le.mpr h]
    · simp [h,le_of_not_gt h]

theorem delivery_split {i : ℕ} {as : List Line} {os : Orders} {ds : Defaults}
    (h : Delivery i (as.map Line.rect) os ds) (hl : Lines (edge i) as) :
    ∃ ts bs, (lines ts++bs).Perm as ∧ Work i (edge i) ts ∧ Free i (edge i) ds ∧
      Side i (carry i (as.map Line.rect)) bs ∧ used ts = os.flatMap rowUse := by
  obtain ⟨xs,ys,hp,he,hx,hy,hc⟩ := choose_rows i as
  obtain ⟨ts,ht,hu⟩ := compose_work (h.exact_rows.trans he.symm)
  have hm : Lines (edge i) (xs++ys) := fun a ha => hl a (hp.mem_iff.mp ha)
  refine ⟨ts,ys,by rwa [ht],?_,?_,⟨?_,List.Perm.of_eq hc⟩,?_⟩
  · intro a ha
    have hf : a.1 ∈ xs := ht ▸ List.mem_map.mpr ⟨a,ha,rfl⟩
    have hg := hm _ (List.mem_append.mpr (.inl hf))
    have h₁ := h.orders (journey a) (hu ▸ List.mem_map.mpr ⟨a,ha,rfl⟩)
    exact ⟨⟨hg.1,h₁.1,h₁.2⟩,hg.2,hx _ hf⟩
  · intro d hd
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h.defaults d hd
    exact ⟨max_le h₁ h₂,h₃,h₄⟩
  · exact fun a ha => ⟨(hm a (List.mem_append.mpr (.inr ha))).1,hy a ha⟩
  · rw [← hu,List.flatMap_map]
    rfl

end
end ReciprocalStrips.Tail.Physical
end

section
namespace ReciprocalStrips.Tail.Physical
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


structure Scan (v : ℝ) (i : ℕ) (t : Spent) (k : List Shape) (j : ℕ)
    (z : Spent) (ts : List Act) (ds : Defaults) (bs : List Line) (es cs : List Shape) : Prop where
  past : Past j z
  work : Work i j ts
  free : Free i j ds
  side : Side i k bs
  scene : Scene v i j (depth j) z (lines ts++bs) es cs
  target : (z ++ used ts ++ ds.map spareUse).Perm t

variable {v : ℝ} {i j : ℕ} {t z : Spent} {k : List Shape} {ts : List Act}
    {ds : Defaults} {bs : List Line} {es cs : List Shape}

theorem interleave {x y u s w r : Spent} (hu : (x++y).Perm u) (hw : (s++w).Perm r) (z : Spent) :
    (z++x++s++(y++w)).Perm (z++u++r) := by
  apply List.Perm.trans _ ((hu.append_left z).append hw)
  apply Multiset.coe_eq_coe.mp
  simp only [← Multiset.coe_add]
  ac_rfl

theorem Scan.step (a : Scan v i t k j z ts ds bs es cs)
    (hj : edge i ≤ j) (hb : j < atPlace (i+1)) (ht : Earned (i+1) t) :
    ∃ z' ts' ds' bs' es' cs', Scan v i t k (j+1) z' ts' ds' bs' es' cs' := by
  obtain ⟨xs,ys,hp,hn,hy⟩ := a.work.split
  obtain ⟨ns,ws,hq,hs,hw⟩ := a.free.split
  have h₁ := ((lines_group hp).append_right bs).symm
  rw [List.append_assoc] at h₁
  have h₂ := a.scene.perm (List.Perm.refl _) h₁
  have h₃ := (interleave (used_group hp) hq z).trans a.target
  have h₄ := hy.lines_ok.append (a.side.1.weaken hb)
  have hf : first ≤ j := (edge_first i).trans hj
  have h₅ := hy.future.append (hw.future (by omega))
  obtain ⟨us,fs,gs,hu,hscene,hpast⟩ := h₂.bucket hj hb h₄ a.past hn hs h₅ ht h₃
  rw [List.append_assoc (lines ys)] at hscene
  refine ⟨_,ys,ws,_,_,_,hpast,hy,hw,a.side.append hu,hscene,?_⟩
  rw [List.append_assoc _ (used ys)]
  exact h₃

def Scanning (v : ℝ) (i : ℕ) (t : Spent) (k : List Shape) (j : ℕ) :=
  ∃ z ts ds bs es cs, Scan v i t k j z ts ds bs es cs

theorem Scanning.run (h : Scanning v i t k (edge i)) (ht : Earned (i+1) t)
    (hj : edge i ≤ j) (hb : j ≤ atPlace (i+1)) :
    Scanning v i t k j := by
  induction j, hj using Nat.le_induction with
  | base => exact h
  | succ j hj ih =>
    obtain ⟨z,ts,ds,bs,es,cs,a⟩ := ih (by omega)
    exact a.step hj hb ht

theorem Scanning.finish (h : Scanning v i t k (edge i)) (ht : Earned (i+1) t) :
    ∃ bs es cs, Side i k bs ∧ Past (atPlace (i+1)) t ∧
      Scene v i (atPlace (i+1)) (depth (atPlace (i+1))) t bs es cs := by
  obtain ⟨z,ts,ds,bs,es,cs,a⟩ := h.run ht (edge_bound i).1.le le_rfl
  have ht₁ : ts = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    have h := a.work b hb
    exact h.2.2.not_ge h.2.1
  have ht₂ : ds = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro b hb
    have h := a.free b hb
    exact h.2.1.not_ge h.1
  subst ts ds
  have he : z.Perm t := by
    simpa only [used,List.flatMap_nil,List.map_nil,List.append_nil] using a.target
  refine ⟨bs,es,cs,a.side,fun p hp => a.past p (he.mem_iff.mpr hp),?_⟩
  exact a.scene.perm he (List.Perm.refl _)

theorem scan_start (a : Scene v i (edge i) (depth (edge i)) z bs es cs)
    (hp : Past (edge i) z) (ha : Lines (edge i) bs) {os : Orders}
    (hd : Delivery i (bs.map Line.rect) os ds) :
    Scanning v i (extendUse z os ds) (carry i (bs.map Line.rect)) (edge i) := by
  obtain ⟨ts,rs,h₁,h₂,h₃,h₄,h₅⟩ := delivery_split hd ha
  refine ⟨z,ts,ds,rs,es,cs,hp,h₂,h₃,h₄,a.perm (List.Perm.refl _) h₁.symm,?_⟩
  rw [h₅]
  exact List.Perm.refl _

end
end ReciprocalStrips.Tail.Physical
end

section
namespace ReciprocalStrips.Tail.Physical
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


variable {i j : ℕ} {es : List Shape} {v : ℝ} {z : Spent} {as : List Line}

theorem rebook (h : Ends i es) :
    ∃ bs fs, Lines (q (i+1)) bs ∧ Ends (i+1) fs ∧ Cut es (bs.map Line.rect ++ fs) ∧
      ∀ l, base ≤ l → (bs.map (weight l)).sum + (fs.map (ends l)).sum ≤
        (es.map (ends l)).sum + endError i l := by
  let p := fun r : Shape => decide (ceiling (i+1) < small r)
  let xs := es.filter p
  let fs := es.filter fun r => !p r
  have hp : (xs++fs).Perm es := grouping p es
  have hx : ∀ r ∈ xs, usable r ∧ ceiling (i+1) < small r ∧ small r ≤ ceiling i := by
    intro r hr
    obtain ⟨hm,ht⟩ := List.mem_filter.mp hr
    exact ⟨(h r hm).1,of_decide_eq_true ht,(h r hm).2⟩
  have hf : Ends (i+1) fs := by
    intro r hr
    obtain ⟨hm,ht⟩ := List.mem_filter.mp hr
    exact ⟨(h r hm).1,by simpa [p] using ht⟩
  obtain ⟨rs,hc,ha,hb⟩ := book_ends xs hx
  refine ⟨rs.map booked,fs,?_,hf,?_,?_⟩
  · intro a hm
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    exact good_booked (ha b hb).2
  · rw [List.map_map]
    exact (Cut.perm hp.symm).trans (hc.right fs)
  intro l hl
  rw [← (hp.map (ends l)).sum_eq,List.map_append,List.sum_append,List.map_map]
  change (rs.map (RowBooking.weight l)).sum + _ ≤ _
  have hu := hb l hl
  simp only [load,List.map_nil,List.sum_nil,zero_div,zero_add] at hu
  linarith only [hu]

theorem Scene.cycle {cs k : List Shape}
    (a : Scene v i (atPlace (i+1)) (depth (atPlace (i+1))) z as es cs)
    (ha : Side i k as) :
    ∃ bs fs, Side i k bs ∧ Scene v (i+1) (atPlace (i+1)) (depth (atPlace (i+1))) z bs fs cs := by
  obtain ⟨bs,fs,hb,hf,hc,hw⟩ := rebook a.ends
  refine ⟨as++bs,fs,ha.append hb,a.size,a.layout.revise ?_,hf,a.cols,?_⟩
  · unfold loose
    rw [List.map_append,List.append_assoc (as.map Line.rect) (bs.map Line.rect) fs]
    exact (hc.left _).right _
  intro l hl
  rw [credit_ends,List.map_append,List.sum_append]
  linarith only [a.bill l hl,hw l hl]

def Stable (v : ℝ) (H : History) (i : ℕ) :=
  ∃ k z as es cs, H i k z ∧ Past (edge i) z ∧ Lines (edge i) as ∧
    (earlier i (as.map Line.rect)).Perm k ∧
    Scene v i (edge i) (depth (edge i)) z as es cs

theorem Stable.next {H : History} (a : Stable v H i) (sch : Scheduler H) :
    Stable v H (i+1) := by
  obtain ⟨k,z,as,es,cs,hz,hp,ha,hk,hscene⟩ := a
  have hv := hscene.available ha (paid_of (sch.invariant hz)) hk
  obtain ⟨os,ds,hd,hh⟩ := sch.advance hz hv
  obtain ⟨bs,fs,gs,hbs,hpast,hscene'⟩ :=
    (scan_start hscene hp ha hd).finish (sch.invariant hh)
  obtain ⟨us,xs,hu,hf⟩ := hscene'.cycle hbs
  unfold Stable
  rw [edge_next]
  exact ⟨_,_,us,xs,gs,hh,hpast,hu.1,hu.2,hf⟩

theorem Stable.first_n {H : History} (a : Stable v H i) (sch : Scheduler H)
    {n : ℕ} (hn : n < beginAt (atPlace i+10)) :
    Pack unitBoard ((List.range' 1 n).map Shape.tile) := by
  obtain ⟨k,z,as,es,cs,hz,_,_,_,hs⟩ := a
  have hc : Covers (atPlace i) z := (sch.invariant hz).covers
  exact prefixes n hs.layout.pack fun _ h₁ h₂ => hc.contains h₁ (h₂.trans_lt hn)

theorem eventually_covers (n : ℕ) : ∃ i, n < beginAt (atPlace i+10) := by
  refine ⟨column n+1,lt_of_not_ge ?_⟩
  intro h
  have hs := ((begin_iff (by omega)).mp h).2
  have ht := q_ge (column n+1)
  unfold atPlace at hs
  unfold first at ht
  omega

end
end ReciprocalStrips.Tail.Physical
end
end

section
namespace ReciprocalStrips.Tail.Physical
open ReciprocalSeed ReciprocalSeed.Reservoir Finset
noncomputable section


theorem edge_zero : edge 0 = first := max_eq_left (Nat.sub_le first _)

theorem init_lines {rs : List Shape} (h : Bridge.RegularList rs) :
    Lines first (rs.map fresh) := by
  intro a ha
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
  obtain ⟨hg,ht⟩ := h r hr
  exact ⟨good_fresh hg ht,(show first ≤ base by decide).trans (index_ge hg.1 ht)⟩

theorem init_ends {es : List Shape} (h : Bridge.RegularList es) : Ends 0 es := by
  intro r hr
  obtain ⟨hg,ht⟩ := h r hr
  exact ⟨⟨hg.1.trans_le hg.2,hg.1⟩,(min_le_right _ _).trans
    (ht.trans (level_down (atPlace_pos 0) (by decide)))⟩

theorem init_fund {v : ℝ} {d : Shape} (h : Bridge.Reserve d) (he : d.w = 59*v) :
    Sized v ∧ ∃ cs, Cut [d] cs ∧ Columns (blade v 0) cs ∧
      fund v 0 cs ≤ 1563/100000 + 14/5*(59*v) := by
  obtain ⟨hl,hh,hy,ha⟩ := h
  have hv : Sized v := ⟨by linarith,by linarith⟩
  have hm : (59*v)*d.h ≤ 352/1000/scale := by rw [← he]; exact ha
  obtain ⟨cs,hc,hv',hw,hb⟩ := start_account hv.pos hy.le hm
  rw [← he] at hc
  refine ⟨hv,cs,hc,hv',?_⟩
  have hp := hv.pos
  have hq : (14:ℝ)/5*((352/1000+201/200*4/(3*(17/10)^3))/(scale*v)) ≤
      1563/100000 := by
    rw [← mul_div_assoc]
    unfold scale
    rw [div_le_iff₀ (by positivity)]
    linarith only [hv.1]
  rw [fund,hw]
  linarith only [hb,hq]

theorem init_layout {d : Shape} {rs es cs : List Shape}
    (hp : Pack unitBoard (Bridge.run 1 125000005 ++ d::(rs++es)))
    (hm : mass (d::(rs++es)) = 1/(125000006:ℝ)) (hc : Cut [d] cs) :
    Layout [] (rs.map fresh) es cs := by
  have h₁ : Cut (d::(rs++es)) (loose (rs.map fresh) es cs) := by
    apply (hc.right (rs++es)).reorder
    unfold loose
    rw [List.map_map,show Line.rect ∘ fresh = id from rfl,List.map_id]
    exact List.perm_append_comm
  have he : numbers [] = List.range' 1 125000005 := by
    rw [numbers,List.map_nil,List.append_nil]
  constructor
  · rw [he]
    exact h₁.rel _ hp
  · rw [he,mass_append,← h₁.mass_eq,hm,mass_span (by decide)]
    norm_num

theorem stable_zero (hs : Bridge.ReadySeed) {H : History} (sch : Scheduler H) :
    ∃ v, Stable v H 0 := by
  obtain ⟨d,rs,es,hp,hm,hd,hr,he,hw⟩ := hs
  let v := d.w/59
  obtain ⟨hv,cs,hc,hs,hf⟩ := init_fund (v:=v) hd (by unfold v; ring)
  refine ⟨v,?_⟩
  unfold Stable
  rw [edge_zero,depth_first]
  refine ⟨[],[],rs.map fresh,es,cs,sch.initial,by simp [Past],init_lines hr,?_,
    hv,init_layout hp hm hc,init_ends he,hs,?_⟩
  · have hh : Lines (q 0) (rs.map fresh) := init_lines hr
    rw [later_none hh]
  intro l hl
  rw [bill_fresh]
  simp only [credit,List.map_nil,List.sum_nil,range_zero,sum_empty,Ico_self,add_zero]
  linarith only [hw l hl,hf]

theorem prefix_all (hs : Bridge.ReadySeed) {H : History} (sch : Scheduler H) (n : ℕ) :
    Pack unitBoard ((List.range' 1 n).map Shape.tile) := by
  obtain ⟨v,hv⟩ := stable_zero hs sch
  obtain ⟨i,hi⟩ := eventually_covers n
  have hh (j : ℕ) : Stable v H j := by
    induction j with
    | zero => exact hv
    | succ j ih => exact ih.next sch
  exact (hh i).first_n sch hi

end
end ReciprocalStrips.Tail.Physical
end
