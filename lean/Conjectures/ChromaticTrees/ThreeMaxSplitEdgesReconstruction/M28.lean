import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M24
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M25
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M27

noncomputable section

-- === StanleyM3.Disjoint.Paired ===
section
/-! Data of the possible pairing at a new variation. All contacts
and all intermediate columns are measured in the original cost. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}

theorem Index.left_all {α : Type} {g : RTree → α}
    (ix : Index g l h X₀ Y₀) (i : Fin m) : X₀ i ∈ l+h := Multiset.mem_add.mpr (.inl (ix.mem_left i))
theorem Index.right_all {α : Type} {g : RTree → α}
    (ix : Index g l h X₀ Y₀) (i : Fin m) : Y₀ i ∈ l+h := Multiset.mem_add.mpr (.inr (ix.mem_right i))

def band (a b e : ℕ) : Finset ℕ := (range (e+1)).image (fun i => a-(b+i))

theorem mem_band (hi : i ≤ e) : a-(b+i) ∈ band a b e :=
  mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩

theorem exclusive_band (hh : 2*(b+e) < a) : Exclusive a (band a b e) := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have := mem_range.mp hj
  omega

abbrev Record.markBand (r : Record q) (e : ℕ) := band a r.b e

structure Duo (r : Record q) (e w : ℕ) (X₀ Y₀ : Fin m → RTree) (p₀ : Fin m → ℕ) : Prop
    extends Index (r.new e) l h X₀ Y₀ where
  next : r.Next e
  trail : Trail q false r
  apart : r.disjoint
  half : 2*(r.b+e) < a
  touch : ∀ i, Touch r (X₀ i) (Y₀ i) (p₀ i)
  order : ∀ i, w = p₀ i + sumDepth (r.label e) h (X₀ i)
  choice : (e=r.geo ∧ ∀ i, p₀ i=r.geo) ∨
    (e=r.geo → ∀ i, r.γ (Y₀ i) = r.γ (X₀ i))

theorem paired (n : r.Next e) (tr : Trail q false r) (hd : r.disjoint)
    (hh : 2*(r.b+e) < a) (he : l.map (r.new e) = h.map (r.new e)) (hn : (l.map (r.new e)).Nodup) :
    ∃ X₀ Y₀ p₀ w, Duo r e w X₀ Y₀ p₀ := by
  obtain ⟨x,y,ix⟩ := indexing q.lenL he hn
  choose p hp using fun i => cross_contact tr hd (ix.mem_left i) (ix.mem_right i)
  obtain ⟨w,hw,hc⟩ := n.alphaorder tr hd (he ▸ hn)
  refine ⟨x,y,p,w,ix,n,tr,hd,hh,hp,
    fun i => hw _ (ix.mem_left i) _ (ix.mem_right i) (ix.paired i) _ (hp i),?_⟩
  rcases hc with ⟨h₀,hc⟩|hc
  · exact .inl ⟨h₀,fun i => hc _ (ix.mem_left i) _ (ix.mem_right i) (ix.paired i) _ (hp i)⟩
  exact .inr fun h₀ i => hc h₀ _ (ix.mem_left i) _ (ix.mem_right i) (ix.paired i)

def names (r : Record q) (e : ℕ) (X₀ : Fin m → RTree) (i : Fin m) := r.corrected e (X₀ i)

theorem listed_sum {M : Type} [AddCommMonoid M] (he : univ.val.map X₀ = l) (f : RTree → M) :
    (l.map f).sum = ∑ i, f (X₀ i) := by
  rw [← he,Multiset.map_map]; rfl

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem cost : LocalBudget a r.b e := local_budget g.trail g.apart g.next.pos g.next.bounded

theorem rightName (i : Fin m) : r.corrected e (Y₀ i) = r.corrected e (X₀ i) :=
  curve_inj ((g.next.label_iff g.trail g.cost.outer (g.left_all i) (g.right_all i)).mpr (g.paired i))

theorem injective : Function.Injective (names r e X₀) := by
  intro i j he
  exact g.unique ((g.next.label_iff g.trail g.cost.outer (g.left_all j) (g.left_all i)).mp
    (congrArg curve he))

theorem short (i j : Fin m) (hne : i ≠ j) :
    0 < reach (names r e X₀) i j ∧ reach (names r e X₀) i j + 2 ≤ e := by
  have hd := g.injective.ne hne
  obtain ⟨t,ht,he,hd',hv⟩ := g.next.contact_pos g.trail g.cost.outer (g.left_all j)
    (g.left_all i) (fun h => hd (curve_inj h))
  rw [reach,names,names,order_at hd' hv]
  omega

theorem bound (i j : Fin m) : reach (names r e X₀) i j < e := by
  by_cases he : i = j
  · subst j; simpa [reach] using g.next.pos
  have := (g.short i j he).2
  omega

theorem total (i : Fin m) : w = p₀ i + ∑ j, reach (names r e X₀) i j := by
  rw [g.order i,sumDepth,listed_sum g.right]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [depth_comm,depth,Record.label,Record.label,g.rightName,← curve_sub,curve_order]
  rfl

end Duo
end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Band ===
section
/-! The earlier marks are all allowed. Off the paired entry the
new contact is strictly less than e, and at the paired entry
every earlier contact is at least the order of the old slope. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}

theorem cover_list (he : univ.val.map X₀ = l) (hx : x ∈ l) : ∃ i, X₀ i = x := by
  rw [← he] at hx
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hx
  exact ⟨i,hi⟩

theorem deriv_B (r : Record q) (hx : x ∈ l+h) (j : ℕ) :
    deriv (a-(r.b+j)) x = r.B j x := by
  rw [Record.B,markAt,E,q.maximal _ hx]; rfl

theorem Record.Next.before_B (n : r.Next e) (tr : Trail q false r)
    (hb : 2*r.b+e<a) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hj : j < e) (hd : i ≤ r.d) (hc : Close i (r.L y) (r.L x)) :
    Close i (r.B j y) (r.B j x) := by
  have ht := n.bounded
  have he := r.corrected_common tr (n.earlier j hj) (by omega)
    (by have := n.inner;omega) _ hx _ hy
  have hh : markAt (Path.lower y r.b) j = markAt (Path.lower x r.b) j := by
    simpa [Record.corrected,Record.defect,show j ≠ r.geo by omega] using he.symm
  have h₁ := (r.transfer_geom (e := j) hy (by omega)).mono (show i ≤ _ by omega)
  rw [hh] at h₁
  exact (h₁.trans (hc.mul_right _)).trans
    ((r.transfer_geom (e := j) hx (by omega)).mono (by omega)).symm

def pairCost (r : Record q) (e : ℕ) (x : RTree) (p : ℕ) (y : RTree) :=
  if r.new e y = r.new e x then p else depth (r.label e x) (r.label e y)

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem costs (i j : Fin m) : pairCost r e (X₀ i) (p₀ i) (Y₀ j) =
    (if j=i then p₀ i else 0) + reach (names r e X₀) i j := by
  by_cases he : j=i
  · subst j
    simp [pairCost,g.paired,reach]
  rw [pairCost,ite_eq_right (g.distinct he),ite_eq_right he,zero_add,depth_comm,depth,
    Record.label,Record.label,g.rightName,← curve_sub,curve_order]
  rfl

theorem budget (i : Fin m) : (h.map (pairCost r e (X₀ i) (p₀ i))).sum = w := by
  rw [listed_sum g.right,g.total i]
  simp_rw [g.costs i,sum_add_distrib]
  simp

theorem costs_bound (i j : Fin m) :
    pairCost r e (X₀ i) (p₀ i) (Y₀ j) < k ∧
    ∀ t ∈ r.markBand e,
      Close (pairCost r e (X₀ i) (p₀ i) (Y₀ j)) (deriv t (Y₀ j)) (deriv t (X₀ i)) := by
  have he := g.next.bounded
  have hg := r.geo_lt
  have hk := g.trail.small
  have hb := g.cost.outer
  have hl := g.left_all i
  have hr := g.right_all j
  by_cases hji : j=i
  · subst j
    rw [pairCost,ite_eq_left (g.paired i)]
    have ht := g.touch i
    refine ⟨ht.bound g.trail,fun t h₁ => ?_⟩
    obtain ⟨n,hn,rfl⟩ := mem_image.mp h₁
    rw [deriv_B _ hr,deriv_B _ hl]
    rcases (Nat.le_of_lt_succ (mem_range.mp hn)).eq_or_lt with rfl|hn
    · exact ht.B_close g.trail g.cost (g.rightName _)
    exact g.next.before_B g.trail hb hl hr hn (by have := ht.high; omega) (ht.L_close g.trail)
  rw [g.costs,ite_eq_right hji,zero_add]
  have ht := g.bound i j
  refine ⟨by omega,fun t h₁ => ?_⟩
  obtain ⟨n,hn,rfl⟩ := mem_image.mp h₁
  rw [deriv_B _ hr,deriv_B _ hl]
  rcases (Nat.le_of_lt_succ (mem_range.mp hn)).eq_or_lt with rfl|hn
  · apply ((B_difference g.trail g.cost he hl hr).mono ht.le).dvd
    apply dvd_mul_of_dvd_right
    rw [g.rightName]
    exact (Close.symm (show Close (reach (names r n X₀) i j) (r.corrected n (X₀ i))
      (r.corrected n (X₀ j)) from X_pow_dvd_iff.mpr fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h))
  exact g.next.before_B g.trail hb hl hr hn (by omega)
    ((r.current g.trail.prior hr hl).product.mono (by omega))

theorem moments : Joint l h (w+1) m (geoA 1) (r.markBand e) deriv := by
  let i : Fin m := ⟨0,by have := q.three; omega⟩
  rw [← g.budget i]
  refine geo_margin q (exclusive_band g.half) (g.mem_left i) ?_
  intro y hy
  obtain ⟨j,rfl⟩ := cover_list g.right hy
  exact g.costs_bound i j

end Duo
end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Tilt ===
section
/-! Absorb a paired earlier correction into the slope. This changes
the slope only from order d onwards, while its product with the
remaining paired error starts at d+e. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}
variable {A B U V F' G' : Series}

theorem tilt (hu : Close d U F) (h₀ : F.coeff 0 = 1) (hd : 0 < d)
    (hv : Close (d+e) (V-U) (G-F)) (hc : Close e G F) :
    ∃ T : Series, Close d T 1 ∧ Close (d+e) (T * U) F ∧ Close (d+e) (T * V) G := by
  have hp := (hu.coeff hd).trans h₀
  obtain ⟨I,hi⟩ := Conv.unit_approx (d+e) hp
  have he : Close (d+e) (I*F*U) F := by
    rw [mul_right_comm]
    simpa only [one_mul] using hi.mul_right F
  have ht : Close d (I*F) 1 := by
    apply Close.cancel (A := U) _ (hp.trans_ne one_ne_zero)
    rw [mul_comm U,mul_one]
    exact (he.mono (by omega)).trans hu.symm
  refine ⟨I*F,ht,he,?_⟩
  have hg := (hv.mul_left (I*F)).trans (ht.times hc)
  rw [mul_sub,one_mul] at hg
  simpa only [sub_add_cancel] using hg.add he

theorem reach_congr {T S : Fin m → Series} (hs : Function.Injective S)
    (hb : ∀ i j, reach S i j < e) (hc : ∀ i, Close e (T i) (S i)) :
    Function.Injective T ∧ reach T = reach S := by
  have hh (i j) (hij : i ≠ j) :
      T i-T j ≠ 0 ∧ reach T i j = reach S i j := by
    have he := (hc i).sub (hc j)
    have hn : (T i-T j).coeff (reach S i j) ≠ 0 := by
      rw [he.coeff (hb i j)]
      exact trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr (hs.ne hij))
    refine ⟨fun hz => hn (by rw [hz,coeff_zero]),order_at ?_ hn⟩
    exact (he.mono (hb i j).le).dvd (X_pow_dvd_iff.mpr fun _ ht =>
      coeff_eq_zero_of_lt_natTrailingDegree ht)
  refine ⟨fun i j h => by_contra fun hij => (hh i j hij).1 (sub_eq_zero.mpr h),?_⟩
  funext i j
  by_cases he : i=j
  · subst j; simp [reach]
  exact (hh i j he).2

abbrev Record.Linear (r : Record q) (e : ℕ) (U : RTree → Series) :=
  Generated (l+h) (geoA 1) (r.markBand e) deriv U

def SameAt (r : Record q) (e : ℕ) (X₀ Y₀ : Fin m → RTree) :=
  e = r.geo → ∀ i, r.γ (Y₀ i) = r.γ (X₀ i)

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

omit g in
theorem B_linear (hj : j ≤ e) : r.Linear e (r.B j) :=
  (Generated.slope _ (mem_band hj)).congr (fun _ hx => deriv_B _ hx _)

theorem pair_tilt {U : RTree → Series} (ha : SameAt r e X₀ Y₀)
    (hc : ∀ x ∈ l+h, Close r.d (U x) (r.L x))
    (hv : ∀ i, Close (r.d+e) (U (Y₀ i)-U (X₀ i)) (r.L (Y₀ i)-r.L (X₀ i)))
    (i : Fin m) :
    ∃ T : Series, Close e T (names r e X₀ i) ∧
      Close (r.d+e) (r.B e (X₀ i)) (T * U (X₀ i)) ∧
      Close (r.d+e) (r.B e (Y₀ i)) (T * U (Y₀ i)) := by
  have hd := r.positive.trans r.geo_lt
  have hh := g.next.bounded
  obtain ⟨T,hT,hx,hy⟩ := tilt (hc _ (g.left_all i)) (path_zero ..) hd
    (hv i) (((g.touch i).L_close g.trail).mono (hh.trans (g.touch i).low))
  let S := r.corrected e (X₀ i) - r.defect e (X₀ i)
  have hs : Close e S (names r e X₀ i) := by
    rw [Close,show S = _ from rfl,names,sub_right_comm,sub_self,zero_sub,dvd_neg,Record.defect]
    split
    · exact dvd_mul_left _ _
    exact dvd_zero _
  refine ⟨T*S,?_,?_,?_⟩
  · simpa only [one_mul] using (hT.mono (hh.trans r.geo_lt.le)).mul hs
  · rw [mul_right_comm]
    exact (r.corrected_transfer (g.left_all i) g.cost.outer).trans (hx.symm.mul_right _)
  have hv' : r.defect e (Y₀ i) = r.defect e (X₀ i) := by
    unfold Record.defect
    split
    · rename_i he
      rw [ha he]
    rfl
  have he := r.corrected_transfer (g.right_all i) g.cost.outer
  rw [g.rightName,hv'] at he
  rw [mul_right_comm]
  exact he.trans (hy.symm.mul_right _)

theorem impossible {U : RTree → Series} (ha : SameAt r e X₀ Y₀) (hu : r.Linear e U)
    (hc : ∀ x ∈ l+h, Close r.d (U x) (r.L x))
    (hv : ∀ i, Close (r.d+e) (U (Y₀ i)-U (X₀ i)) (r.L (Y₀ i)-r.L (X₀ i))) : False := by
  choose T hT hB using g.pair_tilt ha hc hv
  obtain ⟨hin,hr⟩ := reach_congr g.injective g.bound hT
  have hd := r.positive.trans r.geo_lt
  have hU (x) (hx : x ∈ l+h) := ((hc _ hx).coeff hd).trans (path_zero ..)
  have h₀ : Criterion r.d e w X₀ Y₀ T U (r.B e) := by
    refine ⟨by have := q.three; omega, hin,fun i j => by rw [hr]; exact (g.bound _ _).le,
      fun i => ⟨hU _ (g.left_all i),hU _ (g.right_all i)⟩,hB,?_⟩
    intro i
    have ht := g.touch i
    have hp := ht.high
    refine ⟨p₀ i,by omega,by rw [hr]; exact g.total i,?_,?_⟩
    · exact Close.symm (((hv i).mono (by omega)).dvd (ht.L_close g.trail))
    rw [← neg_sub,coeff_neg,neg_ne_zero,(hv i).coeff (by omega),ht.L_head g.trail]
    exact ht.hit
  exact h₀.impossible g.toIndex g.moments hu (B_linear le_rfl)

end Duo

theorem Generated.replace_base {K : Type} [CommRing K] {ι : Type}
    {s : Multiset RTree} {A A' F : RTree → K} {B : ι → RTree → K} {S : Finset ι}
    (hh : Generated s A S B F) (ha : Generated s A' S B A) : Generated s A' S B F := by
  induction hh with
  | base => exact ha
  | one => exact Generated.one
  | slope i hi => exact Generated.slope i hi
  | scale c _ ih => exact Generated.scale c ih
  | add _ _ ih ih' => exact ih.add ih'
  | congr _ he ih => exact ih.congr he

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem initial (hb : r.b=k) (ha : SameAt r e X₀ Y₀) : False := by
  obtain ⟨L,hL,hc⟩ := g.next.affpath hb (S := r.markBand e) (fun _ hj => mem_band hj.le)
  exact g.impossible ha (hL.replace_base (generated_Q q _))
    (fun _ hx => (hc _ hx).mono (by omega))
    (fun i => (hc _ (g.right_all i)).sub (hc _ (g.left_all i)))

theorem later (old : Trail q false t) (adj : t.Next (r.b-t.b))
    (ha : SameAt r e X₀ Y₀) (hp : SameAt t (r.b-t.b) X₀ Y₀) : False := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  let H z := r.slope z + (r.L x-r.slope x)
  have hh : r.Linear e H := (B_linear (Nat.zero_le _)).add (Generated.const _)
  refine g.impossible ha hh ?_ ?_
  · intro y hy
    have he := r.slope_difference g.trail hy hx'
    rw [Close,show H y - _ = (r.slope y-r.slope x) - (r.L y-r.L x) by unfold H; ring]
    exact he
  intro i
  have ht : r.b=t.b+(r.b-t.b) := by have := adj.pos; omega
  have he := adj.slope_later ht old (g.right_all i) (g.left_all i) hx'
  have hv : C (t.γ (Y₀ i)-t.γ (X₀ i))*X^(r.b-t.b)*t.correction (r.b-t.b) x = 0 := by
    rw [Record.correction]
    split
    · rename_i h
      rw [hp h,sub_self,map_zero,zero_mul,zero_mul]
    rw [mul_zero]
  rw [hv,add_zero] at he
  rw [show H _ - H _ = r.slope (Y₀ i)-r.slope (X₀ i) from add_sub_add_right_eq_sub _ _ _]
  exact he.mono (Nat.add_le_add_left g.next.bounded _)

end Duo

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Specialize ===
section
/-! A simultaneous rational specialization preserves all pair
contacts under consideration and all possible opposite sums. The
extra rational parameter keeps two earlier columns independent. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}
open Obstruction (skipCost skipCost_coeff)
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ} {f g h₀ : RTree → Series} {u₀ v₀ : ℚ}

theorem avoid_poly (S : Finset ℚ[X]) :
    ∃ u : ℚ, ∀ P ∈ S, P ≠ 0 → P.eval u ≠ 0 := by
  let T := S.erase 0
  have hp : ∏ P ∈ T, P ≠ 0 := prod_ne_zero_iff.mpr fun P h => (mem_erase.mp h).1
  by_contra! hh
  apply hp
  apply eq_of_infinite_eval_eq
  apply Set.Infinite.mono _ Set.infinite_univ
  intro u _
  obtain ⟨P,hP,hne,he⟩ := hh u
  change eval u _ = eval u _
  rw [eval_zero,eval_prod]
  exact prod_eq_zero (mem_erase.mpr ⟨hne,hP⟩) he

abbrev Atom := ℚ[X] × ℚ[X] × ℚ[X]
def readAtom (u v : ℚ) (A : Atom) : Plot.V :=
  (A.1.eval u,A.2.1.eval u + v * A.2.2.eval u)

theorem read_add (A B : Atom) (u v : ℚ) :
    readAtom u v (A+B) = readAtom u v A + readAtom u v B := by
  ext <;> simp [readAtom]; ring

theorem read_sub (A B : Atom) (u v : ℚ) :
    readAtom u v (A-B) = readAtom u v A - readAtom u v B := by
  ext <;> simp [readAtom]; ring

theorem pick (S : Finset Atom) : ∃ u v : ℚ, ∀ A ∈ S, readAtom u v A = 0 → A = 0 := by
  obtain ⟨u,hu⟩ := avoid_poly (S.image Prod.fst ∪ S.image (fun A => A.2.1) ∪
    S.image (fun A => A.2.2))
  let Q (A : Atom) : ℚ[X] := C (A.2.1.eval u) + X*C (A.2.2.eval u)
  obtain ⟨v,hv⟩ := avoid_poly (S.image Q)
  refine ⟨u,v,fun A hA he => ?_⟩
  have hh : Q A = 0 := by
    by_contra hn
    apply hv _ (mem_image.mpr ⟨A,hA,rfl⟩) hn
    unfold Q
    rw [eval_add,eval_C,eval_mul,eval_X,eval_C]
    exact congrArg Prod.snd he
  have h₀ : A.2.1.eval u = 0 := by simpa [Q] using congrArg (eval 0) hh
  have h₁ : A.2.2.eval u = 0 := by simpa [Q,h₀] using congrArg (eval 1) hh
  exact Prod.ext (by_contra fun hn => hu _ (mem_union_left _ (mem_union_left _
    (mem_image.mpr ⟨A,hA,rfl⟩))) hn (congrArg Prod.fst he)) (Prod.ext
    (by_contra fun hn => hu _ (mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨A,hA,rfl⟩))) hn h₀) (by_contra fun hn => hu _ (mem_union_right _
        (mem_image.mpr ⟨A,hA,rfl⟩)) hn h₁))

def atom (f g h : RTree → Series) (x : RTree) (i : ℕ) : Atom :=
  ((f x).coeff i,(g x).coeff i,(h x).coeff i)

def spot (f g h : RTree → Series) (u v : ℚ) (x : RTree) : Plot.Path2 :=
  ((f x).map (evalRingHom u),(g x).map (evalRingHom u) + C v * (h x).map (evalRingHom u))

theorem spot_coeff (x : RTree) (i : ℕ) :
    Plot.coord (spot f g h₀ u₀ v₀ x) i = readAtom u₀ v₀ (atom f g h₀ x i) := by
  simp [Plot.coord,spot,readAtom,atom,coeff_C_mul]

def sample (t : Multiset RTree) (k : ℕ) (f g h : RTree → Series) : Finset Atom :=
  insert 0 (((t.toFinset ×ˢ range k).image (fun p => atom f g h p.1 p.2)) ∪
    ((t.toFinset ×ˢ range k).image (fun p => ((f p.1).coeff p.2,0,0))))

theorem mem_sample {t : Multiset RTree} (hx : x ∈ t) (hi : i < k) :
    atom f g h₀ x i ∈ sample t k f g h₀ :=
  mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨(x,i),mem_product.mpr ⟨Multiset.mem_toFinset.mpr hx,
    mem_range.mpr hi⟩,rfl⟩))

def Accurate (t : Multiset RTree) (k : ℕ) (f g h : RTree → Series) (u v : ℚ) :=
  ∀ A ∈ sample t k f g h, ∀ B ∈ sample t k f g h, ∀ C ∈ sample t k f g h,
    ∀ D ∈ sample t k f g h, readAtom u v A + readAtom u v B =
      readAtom u v C + readAtom u v D → A+B=C+D

theorem accurate (t : Multiset RTree) (k : ℕ) (f g h : RTree → Series) :
    ∃ u v, Accurate t k f g h u v := by
  let S := sample t k f g h
  let T := (S ×ˢ S).image (fun p => p.1+p.2)
  obtain ⟨u,v,hv⟩ := pick ((T ×ˢ T).image (fun p => p.1-p.2))
  refine ⟨u,v,fun A hA B hB C hC D hD he => sub_eq_zero.mp (hv _ ?_ ?_)⟩
  · refine mem_image.mpr ⟨(A+B,C+D),mem_product.mpr ⟨?_,?_⟩,rfl⟩
    · exact mem_image.mpr ⟨(A,B),mem_product.mpr ⟨hA,hB⟩,rfl⟩
    exact mem_image.mpr ⟨(C,D),mem_product.mpr ⟨hC,hD⟩,rfl⟩
  rw [read_sub,read_add,read_add,he,sub_self]


namespace Accurate
variable {t₀ : Multiset RTree} (ha : Accurate t₀ k f g h₀ u₀ v₀)
include ha

theorem first (hx : x ∈ t₀) (hy : y ∈ t₀) (hi : i<k)
    (he : (Plot.coord (spot f g h₀ u₀ v₀ x) i).1 = (Plot.coord (spot f g h₀ u₀ v₀ y) i).1) :
    (f x).coeff i = (f y).coeff i := by
  have hh (z) (hz : z ∈ t₀) : ((f z).coeff i,0,0) ∈ sample t₀ k f g h₀ :=
    mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(z,i),mem_product.mpr
      ⟨Multiset.mem_toFinset.mpr hz,mem_range.mpr hi⟩,rfl⟩))
  have hz : (0 : Atom) ∈ sample t₀ k f g h₀ := mem_insert_self ..
  rw [spot_coeff,spot_coeff] at he
  exact congrArg Prod.fst (add_right_cancel (ha _ (hh x hx) _ hz _ (hh y hy) _ hz
    (congrArg (· + _) (Prod.ext he rfl))))

theorem pair (hx : x ∈ t₀) (hy : y ∈ t₀) (hi : i<k)
    (he : Plot.coord (spot f g h₀ u₀ v₀ x) i = Plot.coord (spot f g h₀ u₀ v₀ y) i) :
    atom f g h₀ x i = atom f g h₀ y i := by
  rw [spot_coeff,spot_coeff] at he
  have hz : (0 : Atom) ∈ sample t₀ k f g h₀ := mem_insert_self ..
  exact add_right_cancel (ha _ (mem_sample hx hi) _ hz _ (mem_sample hy hi) _ hz
    (congrArg (· + _) he))

theorem near (hx : x ∈ t₀) (hy : y ∈ t₀) (hn : n ≤ k)
    (he : Plot.Near n (spot f g h₀ u₀ v₀ x) (spot f g h₀ u₀ v₀ y)) :
    Close n (f x) (f y) ∧ Close n (g x) (g y) ∧ Close n (h₀ x) (h₀ y) := by
  have hh i (hi : i<n) := ha.pair hx hy (hi.trans_le hn) (he _ hi)
  exact ⟨Close.of_coeff (fun _ hi => congrArg Prod.fst (hh _ hi)),
    Close.of_coeff (fun _ hi => congrArg (fun p => p.2.1) (hh _ hi)),
    Close.of_coeff (fun _ hi => congrArg (fun p => p.2.2) (hh _ hi))⟩

theorem four {w z : RTree} (hx : x ∈ t₀) (hy : y ∈ t₀) (hz : z ∈ t₀) (hw : w ∈ t₀)
    (hn : n ≤ k) (he : Plot.Near n
      (spot f g h₀ u₀ v₀ x + spot f g h₀ u₀ v₀ y)
      (spot f g h₀ u₀ v₀ z + spot f g h₀ u₀ v₀ w)) :
    Close n (f x+f y) (f z+f w) ∧ Close n (g x+g y) (g z+g w) ∧
      Close n (h₀ x+h₀ y) (h₀ z+h₀ w) := by
  have hh (i) (hi : i<n) : atom f g h₀ x i + atom f g h₀ y i =
      atom f g h₀ z i + atom f g h₀ w i := by
    have h := he _ hi
    have hk := hi.trans_le hn
    rw [Plot.coord_add,Plot.coord_add,spot_coeff,spot_coeff,spot_coeff,spot_coeff] at h
    exact ha _ (mem_sample hx hk) _ (mem_sample hy hk) _ (mem_sample hz hk)
      _ (mem_sample hw hk) h
  refine ⟨Close.of_coeff ?_,Close.of_coeff ?_,Close.of_coeff ?_⟩
  · intro i hi;rw [coeff_add,coeff_add];exact congrArg Prod.fst (hh i hi)
  · intro i hi;rw [coeff_add,coeff_add];exact congrArg (fun p => p.2.1) (hh i hi)
  intro i hi;rw [coeff_add,coeff_add];exact congrArg (fun p => p.2.2) (hh i hi)

end Accurate

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Transfer ===
section
/-! Transport joint moments to a rational plane and to projections
whose coefficients are themselves polynomials in two variables. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}
open Obstruction (skipCost skipCost_coeff)
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ} {f g h₀ : RTree → Series} {u₀ v₀ : ℚ}
open Pairing (bracket)
variable {K K' : Type} [CommRing K] [CommRing K'] {ι : Type}
variable {T : Finset ι} {t₀ : Multiset RTree} {A F : RTree → K} {B : ι → RTree → K}

theorem Generated.map (hh : Generated t₀ A T B F) (π : K →+* K') :
    Generated t₀ (fun x => π (A x)) T (fun i x => π (B i x)) (fun x => π (F x)) := by
  induction hh with
  | base => exact Generated.base
  | one => simp only [map_one];exact Generated.one
  | slope i hi => exact Generated.slope i hi
  | add _ _ hx hy => simpa only [map_add] using hx.add hy
  | scale c _ ih => simpa only [map_mul] using Generated.scale (π c) ih
  | congr _ he ih => exact ih.congr fun _ hx => congrArg π (he _ hx)

section
variable {a : RTree → ℚ[X]} {M : ι → RTree → ℚ[X]} {Z : RTree → Plot.Path2}
variable (hL : univ.val.map X₀=l) (hR : univ.val.map Y₀=h)
variable (hh : Joint l h N m a T M) (hf : Generated (l+h) a T M (fun x => (Z x).1))
variable (hg : Generated (l+h) a T M (fun x => (Z x).2))
include hL hR hh hf hg

theorem energy : Plot.Energy N (Z ∘ X₀) (Z ∘ Y₀) := by
  intro L j hj
  have hx := hf.map (mapRingHom (C : ℚ →+* ℚ[X]))
  have hy := hg.map (mapRingHom (C : ℚ →+* ℚ[X]))
  have hgen := ((Generated.scale L.1 hx).add
    (Generated.scale L.2.1 hy)).add (Generated.const L.2.2)
  have hv := (hh.map (C : ℚ →+* ℚ[X])).power hgen hj
  rw [bracket,listed_sum hL,listed_sum hR] at hv
  exact hv

theorem trials : Plot.Trials N (Z ∘ X₀) (Z ∘ Y₀) := by
  intro s hs
  let L (F : Plot.Form) (x : RTree) :=
    C F.dir.1 * (Z x).2 - C F.dir.2 * (Z x).1 + C F.offset
  have hgen (f) (hw : f ∈ s.map L) : Generated (l+h) a T M f := by
    obtain ⟨F,_,rfl⟩ := List.mem_map.mp hw
    exact ((Generated.scale _ hg).sub (Generated.scale _ hf)).add (Generated.const _)
  have hv := Ideal.mem_span_singleton.mp (hh.moment.list _ hgen (by simpa using hs))
  rw [bracket,listed_sum hL,listed_sum hR] at hv
  simp only [List.map_map,Function.comp_def] at hv
  exact hv
end

theorem tests {a : RTree → Series} {M : ι → RTree → Series}
    (hL : univ.val.map X₀=l) (hR : univ.val.map Y₀=h)
    (hh : Joint l h N m a T M) (hf : Generated (l+h) a T M f)
    (hg : Generated (l+h) a T M g) (he : Generated (l+h) a T M h₀) (u v : ℚ) :
    Plot.Energy N (spot f g h₀ u v ∘ X₀) (spot f g h₀ u v ∘ Y₀) ∧
    Plot.Trials N (spot f g h₀ u v ∘ X₀) (spot f g h₀ u v ∘ Y₀) := by
  let π := mapRingHom (evalRingHom u)
  have hq := hh.map (evalRingHom u)
  have hx := hf.map π
  have hy := (hg.map π).add (Generated.scale (C v) (he.map π))
  exact ⟨energy hL hR hq hx hy,trials hL hR hq hx hy⟩

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Panel ===
section
/-! Three marked columns: a new one and two earlier ones. The two
earlier marks may coincide. Contact costs are read after a faithful
rational specialization of the three columns. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}
open Obstruction (skipCost skipCost_coeff)
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ} {f g h₀ : RTree → Series} {u₀ v₀ : ℚ}
variable {α : Type} {label : RTree → α}

theorem Plot.wide_of_vertical {A B : Fin m → Plot.V}
    (hh : ∃ i, (A i).1=(B i).1 ∧ A i ≠ B i)
    (hv : ∃ i j, (A i).1 ≠ (A j).1) : Plot.Wide A B := by
  obtain ⟨i,hi,hn⟩ := hh
  obtain ⟨u,v,h⟩ := hv
  intro d hd c hl hr
  have he (i j) := (hl i).trans (hr j).symm
  have hy : (A i).2 ≠ (B i).2 := fun he => hn (Prod.ext hi he)
  have hd₁ : d.1=0 := by
    have ht := he i i
    rw [Plot.det,Plot.det,hi,sub_left_inj,← sub_eq_zero,← mul_sub] at ht
    exact (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hy)
  have ht := (hl u).trans (hl v).symm
  rw [Plot.det,Plot.det,hd₁,zero_mul,zero_mul,sub_right_inj,← sub_eq_zero,← mul_sub] at ht
  exact hd (Prod.ext hd₁ ((mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr h)))

theorem Accurate.wide (ha : Accurate (l+h) k f g h₀ u₀ v₀) (hk : 0<k)
    (ix : Index label l h X₀ Y₀)
    (hf : ∀ i, (f (X₀ i)).coeff 0 = (f (Y₀ i)).coeff 0)
    (hg : ∃ i, (g (X₀ i)).coeff 0 ≠ (g (Y₀ i)).coeff 0)
    (hv : ∃ i j, (f (X₀ i)).coeff 0 ≠ (f (X₀ j)).coeff 0) :
    Plot.Wide (Plot.ground (spot f g h₀ u₀ v₀ ∘ X₀))
      (Plot.ground (spot f g h₀ u₀ v₀ ∘ Y₀)) := by
  apply Plot.wide_of_vertical
  · obtain ⟨i,hi⟩ := hg
    refine ⟨i,?_,fun h => hi (congrArg (fun p => p.2.1)
      (ha.pair (ix.left_all i) (ix.right_all i) hk h))⟩
    simp only [Plot.ground,Function.comp_apply,spot_coeff,readAtom,atom,hf]
  obtain ⟨i,j,hij⟩ := hv
  exact ⟨i,j,fun h => hij (ha.first (ix.left_all i) (ix.left_all j) hk h)⟩

theorem Accurate.contact (ha : Accurate (l+h) k f g h₀ u₀ v₀)
    (hb : 0 < b) (hb' : b ≤ k) (hx : x ∈ l) (hy : y ∈ h)
    (hh : ¬ Close (k-b+1) (g x) (g y)) :
    ∃ n, b+n ≤ k ∧ Plot.Contact n (spot f g h₀ u₀ v₀ x) (spot f g h₀ u₀ v₀ y) := by
  have hn : ¬ Plot.Near (k-b+1) (spot f g h₀ u₀ v₀ x) (spot f g h₀ u₀ v₀ y) :=
    fun h => hh (ha.near (by simp [hx]) (by simp [hy]) (by omega) h).2.1
  unfold Plot.Near at hn
  push Not at hn
  obtain ⟨ht,he⟩ := Nat.find_spec hn
  exact ⟨Nat.find hn,by omega,fun i hi => by_contra
    (fun h => Nat.find_min hn hi ⟨by omega,h⟩),he⟩

theorem skip_back (h : Close d F G) (he : Close n (skipCost d F) (skipCost d G)) :
    Close (d+n) F G := by
  rw [Close,pow_add,skip_sub h]
  exact mul_dvd_mul (dvd_refl _) he

structure Panel (q : Alpha a m s c k l h u v) (b : ℕ) (S : Finset ℕ)
    (D : ℕ → ℕ) (f g h₀ : RTree → Series) : Prop where
  pos : 0 < b
  small : b ≤ k
  exclusive : Exclusive a S
  bound : ∀ i ∈ S, D i ≤ b
  common : ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i ∈ S, Close (D i) (deriv i x) (deriv i y)
  columns : S.image (geoB D) = {f,g,h₀}
  early : ∀ x ∈ l, ∀ y ∈ h, ¬Close (k-b+1) (g x) (g y)

namespace Panel
variable (p : Panel q b S D f g h₀)
include p

theorem gen (F : RTree → Series) (hf : F ∈ ({f,g,h₀} : Finset (RTree → Series))) :
    Generated (l+h) (geoA b) S (geoB D) F := by
  rw [← p.columns] at hf
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hf
  exact Generated.slope _ hi

theorem row (ha : Accurate (l+h) k f g h₀ u₀ v₀) (hx : x ∈ l) (hy : y ∈ h)
    (hn : b+n ≤ k) (he : Plot.Contact n (spot f g h₀ u₀ v₀ x) (spot f g h₀ u₀ v₀ y)) :
    ∀ i ∈ S, Close (D i+n) (deriv i y) (deriv i x) := by
  intro i hi
  have h₁ : x ∈ l+h := by simp [hx]
  have h₂ : y ∈ l+h := by simp [hy]
  obtain ⟨hf,hg,hh⟩ := ha.near h₁ h₂ (by omega) he.low
  apply Close.symm
  apply skip_back (p.common _ h₁ _ h₂ _ hi)
  change Close n (geoB D i x) (geoB D i y)
  have ht := mem_image_of_mem (geoB D) hi
  rw [p.columns] at ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with h|h|h <;> rw [h] <;> assumption

end Panel

def Twin (n : ℕ) (X₀ Y₀ : Fin m → RTree) (p q : Fin m → Fin m) (F : RTree → Series) :=
  ∀ i j, Close n (F (X₀ i)+F (X₀ (p i))) (F (Y₀ j)+F (Y₀ (q j)))

theorem Panel.projection (p : Panel q b S D f g h₀)
    (ha : Accurate (l+h) k f g h₀ u₀ v₀) (ix : Index label l h X₀ Y₀) (hm : 4≤m)
    (hf : ∀ i, (f (X₀ i)).coeff 0 = (f (Y₀ i)).coeff 0)
    (hg : ∃ i, (g (X₀ i)).coeff 0 ≠ (g (Y₀ i)).coeff 0)
    (hv : ∃ i j, (f (X₀ i)).coeff 0 ≠ (f (X₀ j)).coeff 0) :
    Plot.Diam b (spot f g h₀ u₀ v₀ ∘ X₀) (spot f g h₀ u₀ v₀ ∘ Y₀) := by
  choose! δ hδ hc using fun x hx y hy =>
    ha.contact p.pos p.small hx hy (p.early x hx y hy)
  let z : Fin m := ⟨0,by omega⟩
  let w := (h.map (δ (X₀ z))).sum
  have he := geo_gain (η := δ (X₀ z)) q p.small p.exclusive p.bound p.common (ix.mem_left z)
    (fun y hy => ⟨hδ _ (ix.mem_left z) _ hy,
      p.row ha (ix.mem_left z) hy (hδ _ (ix.mem_left z) _ hy) (hc _ (ix.mem_left z) _ hy)⟩)
  obtain ⟨h₁,h₂⟩ := tests ix.left ix.right he (p.gen f (by simp)) (p.gen g (by simp))
    (p.gen h₀ (by simp)) u₀ v₀
  have H : Plot.Frame m (w+b) w (spot f g h₀ u₀ v₀ ∘ X₀) (spot f g h₀ u₀ v₀ ∘ Y₀)
      (fun i j => δ (X₀ i) (Y₀ j)) :=
    ⟨hm,ha.wide q.positive ix hf hg hv,fun i j => hc _ (ix.mem_left i) _ (ix.mem_right j),
      Nat.lt_add_of_pos_right p.pos,⟨z,(listed_sum ix.right _).symm⟩,h₁,h₂⟩
  exact H.directionslift rfl

/-- The third coordinate is read by a single faithful perturbation
of the second. The same opposite index functions serve all columns. -/
theorem Panel.lift (p : Panel q b S D f g h₀) (ix : Index label l h X₀ Y₀) (hm : 4≤m)
    (hf : ∀ i, (f (X₀ i)).coeff 0 = (f (Y₀ i)).coeff 0)
    (hg : ∃ i, (g (X₀ i)).coeff 0 ≠ (g (Y₀ i)).coeff 0)
    (hv : ∃ i j, (f (X₀ i)).coeff 0 ≠ (f (X₀ j)).coeff 0) :
    ∃ p q, Twin b X₀ Y₀ p q f ∧ Twin b X₀ Y₀ p q g ∧ Twin b X₀ Y₀ p q h₀ := by
  obtain ⟨_,_,ha⟩ := accurate (l+h) k f g h₀
  obtain ⟨P,Q,hq⟩ := p.projection ha ix hm hf hg hv
  have he i j := ha.four (ix.left_all i) (ix.left_all (P i)) (ix.right_all j)
    (ix.right_all (Q j)) p.small (hq i j)
  exact ⟨P,Q,fun i j => (he i j).1,fun i j => (he i j).2.1,fun i j => (he i j).2.2⟩

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Width ===
section
/-! The first varying coefficient of the new mark is the coefficient
of the new type up to a common translation. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}
open Obstruction (skipCost skipCost_coeff)
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ}
variable {P Q : Fin m → Fin m}

abbrev newColumn (r : Record q) (e σ : ℕ) (x : RTree) := skipCost σ (r.B e x)
abbrev oldColumn (r : Record q) (x : RTree) := skipCost r.geo (r.slope x)

structure Width (r : Record q) (e σ : ℕ) (X₀ : Fin m → RTree) : Prop where
  pos : 0 < σ
  bound : σ+2 ≤ e
  same : ∀ x ∈ l+h, ∀ y ∈ l+h, Close σ (r.corrected e x) (r.corrected e y)
  hit : ∃ i j, (names r e X₀ i).coeff σ ≠ (names r e X₀ j).coeff σ

theorem old_head (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    (oldColumn r y).coeff 0 - (oldColumn r x).coeff 0 = r.γ y-r.γ x := by
  rw [oldColumn,oldColumn,skipCost_coeff,skipCost_coeff,add_zero,← coeff_sub,
    (r.slope_difference tr hy hx).coeff r.geo_lt,coeff_sub]
  exact r.leading tr.prior hy hx

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem represented (hx : x ∈ l+h) :
    ∃ i, r.corrected e x = names r e X₀ i := by
  rcases Multiset.mem_add.mp hx with h|h
  · obtain ⟨i,rfl⟩ := cover_list g.left h
    exact ⟨_,rfl⟩
  obtain ⟨i,rfl⟩ := cover_list g.right h
  exact ⟨_,g.rightName i⟩

theorem width : ∃ σ, Width r e σ X₀ := by
  obtain ⟨i,j,hij⟩ : ∃ i j : Fin m, i ≠ j := by
    have := q.three
    exact ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp⟩
  have ht : ∃ n, ∃ u v, (names r e X₀ u).coeff n ≠ (names r e X₀ v).coeff n := by
    by_contra! he
    exact g.injective.ne hij (by ext n : 2; exact he n _ _)
  let σ := Nat.find ht
  obtain ⟨u,v,huv⟩ := Nat.find_spec ht
  have hn : names r e X₀ u ≠ names r e X₀ v := fun h => huv (by rw [h])
  have hs : ∀ i j, Close σ (names r e X₀ i) (names r e X₀ j) :=
    fun i j => Close.of_coeff fun n hn =>
      by_contra (fun h => Nat.find_min ht hn ⟨i,j,h⟩)
  have he : reach (names r e X₀) u v = σ :=
    order_at (hs u v) (by rw [coeff_sub];exact sub_ne_zero.mpr huv)
  have hh := g.short u v (fun he => hn (by rw [he]))
  rw [he] at hh
  refine ⟨σ,hh.1,hh.2,?_,u,v,huv⟩
  intro x hx y hy
  obtain ⟨i,hx'⟩ := g.represented hx
  obtain ⟨j,hy'⟩ := g.represented hy
  rw [hx',hy'];exact hs i j

theorem B_close (hσ : Width r e σ X₀) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close σ (r.B e x) (r.B e y) := by
  have he := B_difference g.trail g.cost g.next.bounded hy hx
  exact (he.mono (by have := hσ.bound;omega)).dvd
    (dvd_mul_of_dvd_right (hσ.same _ hx _ hy) _)

theorem B_coefficient (hσ : Width r e σ X₀) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    (newColumn r e σ x).coeff 0 - (newColumn r e σ y).coeff 0 =
      (r.corrected e x).coeff σ - (r.corrected e y).coeff σ := by
  have he := B_difference g.trail g.cost g.next.bounded hy hx
  rw [newColumn,newColumn,skipCost_coeff,skipCost_coeff,add_zero,← coeff_sub,
    he.coeff (by have := hσ.bound;omega),left_edge _ _ (hσ.same _ hx _ hy),
    Record.L,path_zero,one_mul,coeff_sub]

theorem new_paired (hσ : Width r e σ X₀) (i : Fin m) :
    (newColumn r e σ (X₀ i)).coeff 0 = (newColumn r e σ (Y₀ i)).coeff 0 := by
  rw [← sub_eq_zero,g.B_coefficient hσ (g.left_all i) (g.right_all i),g.rightName,sub_self]

theorem new_varies (hσ : Width r e σ X₀) :
    ∃ i j, (newColumn r e σ (X₀ i)).coeff 0 ≠ (newColumn r e σ (X₀ j)).coeff 0 := by
  obtain ⟨i,j,hij⟩ := hσ.hit
  refine ⟨i,j,fun h => hij (sub_eq_zero.mp ?_)⟩
  rw [names,names,← g.B_coefficient hσ (g.left_all i) (g.left_all j),h,sub_self]

end Duo
end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Orient ===
section
/-! Application of the lifting lemma to either choice of the earlier
slope, retaining the current slope as third column. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}
open Obstruction (skipCost skipCost_coeff)
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ}
variable {P Q : Fin m → Fin m}

theorem deriv_old (r : Record q) (hx : x ∈ l+h) :
    deriv (a-r.b) x = r.slope x := by
  rw [deriv,Record.slope,markAt,E,q.maximal _ hx]

theorem cross_early (tr : Trail q false r) (hd : r.disjoint)
    (hx : x ∈ l) (hy : y ∈ h) :
    ¬ Close (k-(r.geo+1)+1) (oldColumn r x) (oldColumn r y) := by
  intro hh
  have he := skip_back (r.slope_agree tr (x:=x) (y:=y) (by simp [hx]) (by simp [hy])) hh
  obtain ⟨i,ht⟩ := cross_contact tr hd hx hy
  exact ht.hit (X_pow_dvd_iff.mp he.symm _ (by have := ht.bound tr;omega))

structure View (r : Record q) (t : Record q) : Prop where
  trail : Trail q false t
  disjoint : t.disjoint
  le : t.b ≤ r.b
  geo : r.geo ≤ t.geo
  same : t.b=r.b → r.geo=t.geo

def tag (r t : Record q) (e : ℕ) : Finset ℕ := {a-(r.b+e),a-t.b,a-r.b}
def chargeAt (r t : Record q) (e σ : ℕ) (i : ℕ) :=
  if i=a-(r.b+e) then σ else if i=a-t.b then t.geo else r.geo

theorem Twin.of_equal {f g : RTree → Series} (hf : Twin n X₀ Y₀ P Q f)
    (h₁ : ∀ i, f (X₀ i)=g (X₀ i)) (h₂ : ∀ i, f (Y₀ i)=g (Y₀ i)) :
    Twin n X₀ Y₀ P Q g := by
  intro i j
  simpa only [h₁,h₂] using hf i j

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem panel (hσ : Width r e σ X₀) (v : View r t) :
    ∃ f g h₀ : RTree → Series, Panel q (t.geo+1) (tag r t e) (chargeAt r t e σ) f g h₀ ∧
      (∀ x ∈ l+h, f x=newColumn r e σ x) ∧ (∀ x ∈ l+h, g x=oldColumn t x) ∧
      (∀ x ∈ l+h, h₀ x=oldColumn r x) := by
  let d := chargeAt r t e σ
  have hb := g.half
  have he := g.next.pos
  have ho := v.le
  have hg := v.geo
  have hs := hσ.bound
  have hc := g.next.bounded
  have h₁ : d (a-(r.b+e))=σ := by simp [d,chargeAt]
  have h₂ : d (a-t.b)=t.geo := by
    rw [show d = chargeAt r t e σ from rfl,chargeAt,ite_eq_right (by omega),ite_eq_left rfl]
  have h₃ : d (a-r.b)=r.geo := by
    rw [show d = chargeAt r t e σ from rfl,chargeAt,ite_eq_right (by omega)]
    split
    · exact (v.same (by omega)).symm
    rfl
  have h₁' (x) (hx : x ∈ l+h) : geoB d (a-(r.b+e)) x = newColumn r e σ x := by
    change skipCost _ (deriv _ _) = _
    rw [h₁,deriv_B r hx]
  have h₂' (x) (hx : x ∈ l+h) : geoB d (a-t.b) x = oldColumn t x := by
    change skipCost _ (deriv _ _) = _
    rw [h₂,deriv_old t hx]
  have h₃' (x) (hx : x ∈ l+h) : geoB d (a-r.b) x = oldColumn r x := by
    change skipCost _ (deriv _ _) = _
    rw [h₃,deriv_old r hx]
  refine ⟨_,_,_,⟨Nat.succ_pos _,v.trail.geo_lt,?_,?_,?_,?_,?_⟩,h₁',h₂',h₃'⟩
  · intro i hi
    simp only [tag,mem_insert,mem_singleton] at hi
    omega
  · intro i hi
    change d i ≤ _
    simp only [tag,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> omega
  · intro x hx y hy i hi
    change Close (d i) _ _
    simp only [tag,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · rw [h₁,deriv_B r hx,deriv_B r hy];exact g.B_close hσ hx hy
    · rw [h₂,deriv_old t hx,deriv_old t hy];exact t.slope_agree v.trail hx hy
    rw [h₃,deriv_old r hx,deriv_old r hy];exact r.slope_agree g.trail hx hy
  · simp only [tag,image_insert,image_singleton];rfl
  intro x hx y hy
  rw [h₂' _ (by simp [hx]),h₂' _ (by simp [hy])]
  exact cross_early v.trail v.disjoint hx hy

end Duo

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem projected_twins (hσ : Width r e σ X₀) (v : View r t) (hm : 4 ≤ m)
    (hp : ∃ i, t.γ (Y₀ i) ≠ t.γ (X₀ i)) :
    ∃ P Q, Twin (t.geo+1) X₀ Y₀ P Q (newColumn r e σ) ∧
      Twin (t.geo+1) X₀ Y₀ P Q (oldColumn t) ∧
      Twin (t.geo+1) X₀ Y₀ P Q (oldColumn r) := by
  obtain ⟨f,h',u,hp₀,hf,hh,hu⟩ := g.panel hσ v
  have h₁ (i) : (f (X₀ i)).coeff 0 = (f (Y₀ i)).coeff 0 := by
    rw [hf _ (g.left_all i),hf _ (g.right_all i),g.new_paired hσ]
  have h₂ : ∃ i, (h' (X₀ i)).coeff 0 ≠ (h' (Y₀ i)).coeff 0 := by
    obtain ⟨i,hi⟩ := hp
    refine ⟨i,fun he => hi (sub_eq_zero.mp ?_)⟩
    rw [hh _ (g.left_all i),hh _ (g.right_all i)] at he
    rw [← old_head v.trail (g.left_all i) (g.right_all i),he,sub_self]
  have h₃ : ∃ i j, (f (X₀ i)).coeff 0 ≠ (f (X₀ j)).coeff 0 := by
    obtain ⟨i,j,hij⟩ := g.new_varies hσ
    exact ⟨i,j,by rw [hf _ (g.left_all i),hf _ (g.left_all j)]; exact hij⟩
  obtain ⟨P,Q,hF,hH,hU⟩ := hp₀.lift g.toIndex hm h₁ h₂ h₃
  exact ⟨P,Q,hF.of_equal (fun _ => hf _ (g.left_all _)) (fun _ => hf _ (g.right_all _)),
    hH.of_equal (fun _ => hh _ (g.left_all _)) (fun _ => hh _ (g.right_all _)),
    hU.of_equal (fun _ => hu _ (g.left_all _)) (fun _ => hu _ (g.right_all _))⟩

end Duo

theorem unscale_pair {x x' y y' : Series}
    (hu : Close d x y) (hv : Close d x' y')
    (he : Close n (skipCost d x + skipCost d x') (skipCost d y + skipCost d y')) :
    Close (d+n) (x+x') (y+y') := by
  rw [Close,add_sub_add_comm,skip_sub hu,skip_sub hv,← mul_add,pow_add]
  rw [Close,add_sub_add_comm] at he
  exact mul_dvd_mul (dvd_refl _) he

theorem Twin.old (ix : Index (r.new e) l h X₀ Y₀)
    (tr : Trail q false t) (h₀ : Twin n X₀ Y₀ P Q (oldColumn t)) :
    Twin (t.geo+n) X₀ Y₀ P Q t.slope := by
  intro i j
  exact unscale_pair (t.slope_agree tr (ix.left_all _) (ix.right_all _))
    (t.slope_agree tr (ix.left_all _) (ix.right_all _)) (h₀ i j)

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Mirror ===
section
/-! Opposite indices in the original new-type matching. Equality
through the first e layers of the B-coordinate identifies the same
opposite on the two lists. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}
open Obstruction (skipCost skipCost_coeff)
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ}
variable {P Q : Fin m → Fin m}
variable {I J : Fin m}

theorem Close.rest {U V : Series} (h : Close n (F+U) (G+V)) (hc : Close n F G) :
    Close n U V := by
  have hh := h.sub hc
  simpa only [add_sub_cancel_left] using hh

def Cancel (n : ℕ) (X₀ Y₀ : Fin m → RTree) (I J : Fin m) (F : RTree → Series) :=
  Close n (F (Y₀ I)-F (X₀ I)) (F (X₀ J)-F (Y₀ J))

theorem Twin.cancel {F : RTree → Series} (h : Twin n X₀ Y₀ P P F) (I : Fin m) :
    Cancel n X₀ Y₀ I (P I) F := by
  rw [Cancel,Close,show ∀ a b c d : Series, (a-b)-(c-d)=(a+d)-(b+c) from fun _ _ _ _ => by ring]
  exact (h I I).symm

theorem Cancel.leading (tr : Trail q false r) (ix : Index (r.new e) l h X₀ Y₀)
    (hc : Cancel n X₀ Y₀ I J r.slope) (hn : r.geo < n) :
    r.γ (Y₀ I)-r.γ (X₀ I) = r.γ (X₀ J)-r.γ (Y₀ J) := by
  have ha := Close.coeff hc hn
  rw [coeff_sub,coeff_sub] at ha
  rw [← old_head tr (ix.left_all I) (ix.right_all I),← old_head tr (ix.right_all J) (ix.left_all J)]
  simpa only [oldColumn,skipCost_coeff,add_zero] using ha

structure Mirror (r t : Record q) (e σ : ℕ)
    (X₀ Y₀ : Fin m → RTree) (I J : Fin m) : Prop where
  width : Width r e σ X₀
  diff : (names r e X₀ I).coeff σ ≠ (names r e X₀ J).coeff σ
  B : Cancel (σ+(t.geo+1)) X₀ Y₀ I J (r.B e)
  E : Cancel (r.geo+(t.geo+1)) X₀ Y₀ I J r.slope
  old : t.γ (Y₀ I)-t.γ (X₀ I) = t.γ (X₀ J)-t.γ (Y₀ J)

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem distinguish (hij : Close e (r.B e (X₀ I)) (r.B e (X₀ J))) : I=J := by
  have hv := B_difference g.trail g.cost g.next.bounded (g.left_all J) (g.left_all I)
  have hh : Close e (r.corrected e (X₀ I)) (r.corrected e (X₀ J)) := by
    apply Close.cancel (A := r.L (X₀ J)) _ (by rw [Record.L,path_zero];exact one_ne_zero)
    rw [Close,← mul_sub]
    exact hv.symm.dvd hij
  by_contra hn
  have hs := g.bound I J
  exact trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr (g.injective.ne hn))
    (X_pow_dvd_iff.mp hh _ hs)

theorem same_opposite (h : Twin n X₀ Y₀ P Q (r.B e)) (hn : e ≤ n) : P=Q := by
  have he (i) : Close e (r.B e (Y₀ i)) (r.B e (X₀ i)) :=
    ((g.touch i).B_close g.trail g.cost (g.rightName i)).mono (g.next.bounded.trans (g.touch i).low)
  funext i
  exact g.distinguish (((h i i).mono hn).rest (he i).symm |>.trans (he (Q i)))

theorem off_center (hσ : Width r e σ X₀) (h : Twin n X₀ Y₀ P P (newColumn r e σ)) (hn : 0<n) :
    ∃ i, (names r e X₀ i).coeff σ ≠ (names r e X₀ (P i)).coeff σ := by
  obtain ⟨i,j,hij⟩ := g.new_varies hσ
  by_contra! hh
  have hv (i) : (newColumn r e σ (X₀ i)).coeff 0 = (newColumn r e σ (X₀ (P i))).coeff 0 := by
    rw [← sub_eq_zero,g.B_coefficient hσ (g.left_all _) (g.left_all _)]
    exact sub_eq_zero.mpr (hh _)
  have ht := (h i j).coeff hn
  rw [coeff_add,coeff_add,← g.new_paired hσ,← g.new_paired hσ,← hv,← hv,← two_mul,← two_mul] at ht
  exact hij (mul_left_cancel₀ (by norm_num : (2:ℚ[X]) ≠ 0) ht)

theorem mirror (v : View r t) (hm : 4 ≤ m)
    (hp : ∃ i, t.γ (Y₀ i) ≠ t.γ (X₀ i)) :
    ∃ σ I J, Mirror r t e σ X₀ Y₀ I J := by
  obtain ⟨σ,hσ⟩ := g.width
  obtain ⟨P,Q,hB,hJ,hE⟩ := g.projected_twins hσ v hm hp
  have hh : Twin (σ+(t.geo+1)) X₀ Y₀ P Q (r.B e) := by
    intro i j
    exact unscale_pair (g.B_close hσ (g.left_all i) (g.right_all j))
      (g.B_close hσ (g.left_all (P i)) (g.right_all (Q j))) (hB i j)
  have he := g.same_opposite hh (by have := g.next.bounded;have := v.geo;omega)
  subst Q
  obtain ⟨I,hI⟩ := g.off_center hσ hB (Nat.succ_pos _)
  refine ⟨σ,I,P I,hσ,hI,hh.cancel I,(hE.old g.toIndex g.trail).cancel I,?_⟩
  have hz := Close.coeff ((hJ.old g.toIndex v.trail).cancel I)
    (show t.geo < t.geo + (t.geo + 1) by omega)
  rw [coeff_sub,coeff_sub] at hz
  rw [← old_head v.trail (g.left_all I) (g.right_all I),
    ← old_head v.trail (g.right_all (P I)) (g.left_all (P I))]
  simpa only [oldColumn,skipCost_coeff,add_zero] using hz

end Duo
end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Cancel ===
section
/-! Recover the opposite-sum cancellation for the path product. At
the first record the omitted polynomial has degree strictly below
the cut length, which resolves the low initial completion case. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}
open Obstruction (skipCost skipCost_coeff)
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ}
variable {P Q : Fin m → Fin m}
variable {I J : Fin m}

theorem geom_P_degree (x : RTree) : (geom x.P).natDegree < x.order :=
  natDegree_map_le.trans_lt x.P_degree

theorem Close.full (h : Close d F G) (hf : F.natDegree < d) (hg : G.natDegree < d) :
    F=G := by
  ext i : 2
  rcases lt_or_ge i d with hi|hi
  · exact h.coeff hi
  rw [coeff_eq_zero_of_natDegree_lt (hf.trans_le hi),coeff_eq_zero_of_natDegree_lt (hg.trans_le hi)]

theorem Cancel.mono {F : RTree → Series} (h : Cancel n X₀ Y₀ I J F)
    (hn : d ≤ n) : Cancel d X₀ Y₀ I J F := Close.mono h hn

theorem Cancel.of_close {F G : RTree → Series} (h : Cancel n X₀ Y₀ I J F)
    (h₁ : Close n (F (Y₀ I)-F (X₀ I)) (G (Y₀ I)-G (X₀ I)))
    (h₂ : Close n (F (X₀ J)-F (Y₀ J)) (G (X₀ J)-G (Y₀ J))) :
    Cancel n X₀ Y₀ I J G := (h₁.symm.trans h).trans h₂

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem initial_full (hb : r.b = k) (hc : Cancel r.d X₀ Y₀ I J r.L) :
    r.L (Y₀ I)-r.L (X₀ I) = r.L (X₀ J)-r.L (Y₀ J) := by
  let C := pathProd (X₀ I) (r.b-r.d)
  have hr (x) (hx : x ∈ l+h) : r.L x=C*r.Rseg x := by
    rw [Record.L,r.current_path hx,pathProd,Path.product,Record.initial_route hb hx (g.left_all I)]
    rfl
  have hp (x) (hx : x ∈ l+h) : (r.Rseg x).natDegree < r.d :=
    (geom_P_degree _).trans_eq (r.order hx)
  have ht : (C.coeff 0) ≠ 0 := (path_zero ..).trans_ne one_ne_zero
  unfold Cancel at hc
  rw [hr _ (g.right_all I),hr _ (g.left_all I),hr _ (g.left_all J),hr _ (g.right_all J),
    ← mul_sub,← mul_sub] at hc ⊢
  have he := (hc.cancel ht).full
    ((natDegree_sub_le ..).trans_lt (max_lt (hp _ (g.right_all I)) (hp _ (g.left_all I))))
    ((natDegree_sub_le ..).trans_lt (max_lt (hp _ (g.left_all J)) (hp _ (g.right_all J))))
  rw [he]

theorem initial_cancel (hb : r.b=k) (hm : Mirror r r e σ X₀ Y₀ I J) (hi : p₀ I=r.geo) :
    Cancel (p₀ I+σ+1) X₀ Y₀ I J r.L := by
  have hσ := hm.width.bound
  have he := g.next.bounded
  have ht := hm.E.mono (show min k (p₀ I+σ+1) ≤ r.geo+(r.geo+1) by omega)
  have hh (x) (hx : x ∈ l+h) (y) (hy : y ∈ l+h) :
      Close k (r.slope x - r.slope y) (r.L x - r.L y) := by
    rw [r.slope_initial hb hx hy]
    exact Close.plus (dvd_mul_left _ _) _
  have hd := ht.of_close (G := r.L)
    ((hh _ (g.right_all I) _ (g.left_all I)).mono (min_le_left ..))
    ((hh _ (g.left_all J) _ (g.right_all J)).mono (min_le_left ..))
  rcases le_total (p₀ I+σ+1) k with hk|hk
  · exact hd.mono (by omega)
  rw [min_eq_left hk] at hd
  rw [Cancel,g.initial_full hb (hd.mono g.trail.small)]
  exact Close.refl ..

theorem later_cancel {u : Record q} (old : Trail q false u) (adj : u.Next (r.b-u.b))
    (h : Mirror r t e σ X₀ Y₀ I J)
    (hp : r.b-u.b=u.geo →
      u.γ (Y₀ I)-u.γ (X₀ I)=u.γ (X₀ J)-u.γ (Y₀ J)) (hi : p₀ I ≤ t.geo) :
    Cancel (p₀ I+σ+1) X₀ Y₀ I J r.L := by
  have ht : r.b=u.b+(r.b-u.b) := by have := adj.pos;omega
  have hg := h.width.bound
  have he := g.next.bounded
  have hv := (g.touch I).high
  have hn : p₀ I+σ+1 ≤ r.d+r.geo := by omega
  have hx := g.left_all I
  have h₁ := (adj.slope_later ht old (g.right_all I) (g.left_all I) hx).mono hn
  have h₂ := (adj.slope_later ht old (g.left_all J) (g.right_all J) hx).mono hn
  have hh := (h₁.symm.trans (h.E.mono (by omega))).trans h₂
  by_cases hq : r.b-u.b=u.geo
  · rw [hp hq,Close,add_sub_add_right_eq_sub] at hh
    exact hh
  rw [Record.correction,ite_eq_right hq,mul_zero,mul_zero,add_zero,add_zero] at hh
  exact hh

end Duo
end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Clash ===
section
/-! The coefficient at p+σ of the two opposite B-increments. The
common correction cancels at that precision and the product of the
two first differences is nonzero. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}
variable {X₀ Y₀ : Fin m → RTree} {p₀ : Fin m → ℕ} {σ : ℕ}
open Obstruction (skipCost skipCost_coeff)
variable {S : Finset ℕ} {D : ℕ → ℕ} {N : ℕ}
variable {P Q : Fin m → Fin m}
variable {I J : Fin m}

theorem Touch.rev (h : Touch r x y i) : Touch r y x i :=
  ⟨h.right,h.left,h.low,h.high,h.close.symm,by rw [← neg_sub,coeff_neg,neg_ne_zero];exact h.hit⟩

theorem Touch.peak (h : Touch r x y i) (tr : Trail q false r) :
    Plot.Peak (r.L y-r.L x) i ((r.slope y-r.slope x).coeff i) :=
  ⟨h.L_close tr,h.L_head tr,h.hit⟩

theorem Touch.at_reference (h' : Touch r x y i) (tr : Trail q false r)
    (hb : LocalBudget a r.b e) (he : e ≤ r.geo)
    (hs : r.corrected e y = r.corrected e x) (hz : z ∈ l+h) :
    Close (i+e) (r.B e y-r.B e x)
      ((r.L y-r.L x)*r.corrected e x + r.L z*(r.defect e x-r.defect e y)) := by
  have hh := (h'.B_relation tr hb hs).mono
    (show i+e ≤ r.d+e by have := h'.high;omega)
  rw [hs] at hh
  apply hh.trans
  apply Close.add
  · rw [Close,mul_sub,sub_right_comm,sub_self,zero_sub,dvd_neg,pow_add]
    refine mul_dvd_mul (h'.L_close tr) ?_
    rw [Record.defect]
    split
    · exact dvd_mul_left _ _
    exact dvd_zero _
  rw [Close,← sub_mul,add_comm,pow_add]
  exact mul_dvd_mul ((r.current tr.prior h'.left hz).product.mono he) (h'.defect_close tr)

theorem defect_fold (htr : Trail q false r) {x' y' : RTree}
    (h₁ : Touch r x y i) (h₂ : Touch r x' y' i)
    (hh : Close (i+σ+1) (r.L y-r.L x) (r.L y'-r.L x')) :
    r.defect e x-r.defect e y = r.defect e x'-r.defect e y' := by
  have ht := h₁.low
  have he := hh.coeff (show r.geo < i+σ+1 by omega)
  rw [Record.L,Record.L,Record.L,Record.L,coeff_sub,coeff_sub,
    r.leading htr.prior h₁.right h₁.left,r.leading htr.prior h₂.right h₂.left] at he
  unfold Record.defect
  split
  · rw [← sub_mul,← sub_mul,← map_sub,← map_sub,← neg_sub (r.γ y),← neg_sub (r.γ y'),he]
  rfl

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem clash (hm : Mirror r t e σ X₀ Y₀ I J)
    (hc : Cancel (p₀ I+σ+1) X₀ Y₀ I J r.L) (hi : p₀ I ≤ t.geo) : False := by
  have hσ := hm.width.bound
  have he := g.next.bounded
  have ht := g.touch I
  have ht' := (g.touch J).rev
  have hh : p₀ J = p₀ I := ((ht.peak g.trail).agree (ht'.peak g.trail) hc (by omega)).1
  rw [hh] at ht'
  have hor := defect_fold (e:=e) g.trail ht ht' hc
  have hl := (ht.at_reference g.trail g.cost he (g.rightName I) ht.left).mono
    (show p₀ I+σ+1 ≤ p₀ I+e by omega)
  have hr := (ht'.at_reference g.trail g.cost he (g.rightName J).symm ht.left).mono
    (show p₀ I+σ+1 ≤ p₀ I+e by omega)
  rw [hor] at hl
  rw [g.rightName J] at hr
  have hu := (hl.symm.trans (hm.B.mono (by omega))).trans hr
  rw [Close,add_sub_add_right_eq_sub] at hu
  let A := r.L (Y₀ I)-r.L (X₀ I)
  let B := names r e X₀ I
  let C := names r e X₀ J
  have hv : Close (p₀ I+σ+1) (A*B) (A*C) :=
    Close.trans hu ((Close.symm hc).mul_right _)
  have hz : Plot.Peak (B-C) σ ((B-C).coeff σ) :=
    ⟨hm.width.same _ (g.left_all I) _ (g.left_all J),rfl,by rw [coeff_sub];exact sub_ne_zero.mpr hm.diff⟩
  have hp := (ht.peak g.trail).mul hz
  rw [Close,← mul_sub] at hv
  exact hp.ne (hp.coeff.symm.trans (X_pow_dvd_iff.mp hv _ (Nat.lt_succ_self _)))

end Duo

namespace Duo
variable (g : Duo r e w X₀ Y₀ p₀)
include g

theorem previous_correction (hm : 4 ≤ m) (old : Trail q false t) (hd : t.disjoint)
    (adj : t.Next (r.b-t.b)) : SameAt t (r.b-t.b) X₀ Y₀ := by
  intro he
  by_contra! hn
  have hb := adj.pos
  have hs := (adj.spacing (t:=r) (by omega)).1
  have hv : View r t := ⟨old,hd,by omega,by have := r.geo_lt;omega,fun _ => by omega⟩
  obtain ⟨_,I,J,h⟩ := g.mirror hv hm hn
  have hi : p₀ I ≤ t.geo := by have := (g.touch I).high;omega
  exact g.clash h (g.later_cancel old adj h (fun _ => h.old) hi) hi

theorem current_failure (hm : 4 ≤ m) (hn : ¬SameAt r e X₀ Y₀) :
    ∃ σ I J, Mirror r r e σ X₀ Y₀ I J ∧ p₀ I=r.geo := by
  have hu := g.choice.resolve_right hn
  have hp : ∃ i, r.γ (Y₀ i) ≠ r.γ (X₀ i) := by
    by_contra! h
    exact hn fun _ => h
  obtain ⟨σ,I,J,h⟩ := g.mirror ⟨g.trail,g.apart,le_rfl,le_rfl,fun _ => rfl⟩ hm hp
  exact ⟨σ,I,J,h,hu.2 I⟩

theorem no_initial (hm : 4 ≤ m) (hb : r.b=k) : False := by
  by_cases he : SameAt r e X₀ Y₀
  · exact g.initial hb he
  obtain ⟨_,I,J,h,hi⟩ := g.current_failure hm he
  exact g.clash h (g.initial_cancel hb h hi) hi.le

theorem no_later (hm : 4 ≤ m) (old : Trail q false t) (hd : t.disjoint)
    (adj : t.Next (r.b-t.b)) : False := by
  have hp := g.previous_correction hm old hd adj
  by_cases he : SameAt r e X₀ Y₀
  · exact g.later old adj he hp
  obtain ⟨_,I,J,h,hi⟩ := g.current_failure hm he
  refine g.clash h (g.later_cancel old adj h ?_ hi.le) hi.le
  intro hu
  rw [hp hu,hp hu,sub_self,sub_self]

end Duo

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.FourOrMore ===
section
/-! ## Section 7, four or more branches

After each disjoint record the next variation is within the linear
range by the full completion interval. Its new segment is again
disjoint, but its order is strictly smaller. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open MvPolynomial (pderiv pderiv_mul)
open scoped Classical
variable {a m s c k d b i j n e w : ℕ} {l h u v : Multiset RTree}
variable {x y z : RTree} {F G : Series}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}

/-- Only disjointness at the immediately preceding record is needed. -/
def Preceded (r : Record q) :=
  r.b=k ∨ ∃ t : Record q, Trail q false t ∧ t.disjoint ∧ t.Next (r.b-t.b)

/-- Proposition alphalinear. -/
theorem alphalinear (hm : 4 ≤ m) (n : r.Next e) (tr : Trail q false r)
    (hd : r.disjoint) (hp : Preceded r) :
    ∀ x ∈ l, ∀ y ∈ h, r.new e x ≠ r.new e y := by
  have hh : 2*(r.b+e)<a := by have := room_four tr hd hm;have := n.bounded;omega
  rcases n.alphamatch tr hd (by omega) with he|⟨he,hn⟩
  · exact he
  obtain ⟨x,y,p,w,g⟩ := paired n tr hd hh he hn
  rcases hp with hb|⟨t,ht,h₁,h₂⟩
  · exact (g.no_initial hm hb).elim
  exact (g.no_later hm ht h₁ h₂).elim

theorem smaller (hm : 4 ≤ m) (tr : Trail q false r) (hd : r.disjoint) (hp : Preceded r) :
    ∃ t : Record q, t.d < r.d ∧ Trail q false t ∧ t.disjoint ∧ Preceded t := by
  obtain ⟨e,n⟩ := geomnext tr hd
  have hh : 2*(r.b+e)<a := by have := room_four tr hd hm;have := n.bounded;omega
  obtain ⟨t,hb,hs,hc⟩ := n.extend hh
  refine ⟨t,hs.trans_lt (n.bounded.trans_lt r.geo_lt),n.trail tr hb (by simp),?_,
    .inr ⟨r,tr,hd,by rw [hb,Nat.add_sub_cancel_left]; exact n⟩⟩
  intro x hx y hy he
  exact alphalinear hm n tr hd hp _ hx _ hy
    ((hc _ (by simp [hx]) _ (by simp [hy])).mp he)

/-- Disjointness at the first failure is impossible for m ≥ 4. -/
theorem four_or_more (q : Alpha a m s c k l h u v) (hm : 4 ≤ m) : False := by
  have he : ∃ d, ∃ r : Record q, r.d=d ∧ Trail q false r ∧ r.disjoint ∧ Preceded r := by
    obtain ⟨r,hb,hd⟩ := q.initial
    exact ⟨r.d,r,rfl,.initial _ hb,hd,.inl hb⟩
  obtain ⟨r,hr,tr,hd,hp⟩ := Nat.find_spec he
  obtain ⟨t,ht,tt,h₁,h₂⟩ := smaller hm tr hd hp
  exact Nat.find_min he (ht.trans_eq hr) ⟨t,rfl,tt,h₁,h₂⟩

end StanleyM3.Disjoint
end

-- === StanleyM3.Pairing.LeadingWeight ===
section
/-! Leading layers, allowing the prescribed leading coefficient to be
zero. These product rules apply to multisets and to selections of a
specified number of marked branches. -/
namespace StanleyM3.Pairing
open Polynomial RTree M3 StanleyM3.Path
variable {a m s k L i j n d b q r : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {f g f' g' : RTree → R}

structure WeightAt (F : R) (n : ℕ) (A : R) : Prop where
  low : Agree n F 0
  value : layer F n = A

theorem WeightAt.mul (h : WeightAt F n A) (g : WeightAt G j B) :
    WeightAt (F*G) (n+j) (A*B) :=
  ⟨h.low.vanish_mul g.low,by rw [leading_product h.low g.low,h.value,g.value]⟩

theorem WeightAt.add (h : WeightAt F n A) (g : WeightAt G n B) :
    WeightAt (F+G) n (A+B) :=
  ⟨h.low.vanish_add g.low,by rw [Connected.layer_add,h.value,g.value]⟩

theorem WeightAt.sub (h : WeightAt F n A) (g : WeightAt G n B) :
    WeightAt (F-G) n (A-B) :=
  ⟨by simpa using h.low.sub g.low,by rw [StanleyM3.Path.layer_sub,h.value,g.value]⟩

theorem WeightAt.zero (n : ℕ) : WeightAt 0 n 0 :=
  ⟨Agree.refl _ _,by simp [layer]⟩

theorem WeightAt.start (F : R) : WeightAt F 0 (layer F 0) :=
  ⟨fun _ hi => by omega,rfl⟩

theorem weight_pure (h : Pure n F) : WeightAt F n F :=
  ⟨agree_zero.mpr fun _ hi => layer_pure_zero h hi.ne,layer_pure_eq h⟩

theorem weight_product (hf : ∀ x ∈ l, WeightAt (f x) i (f' x)) :
    WeightAt (product f l) (l.card*i) (product f' l) := by
  induction l using Multiset.induction_on with
  | empty =>
    rw [Multiset.card_zero,zero_mul]
    simp only [product,Multiset.map_zero,Multiset.prod_zero]
    exact ⟨fun _ hi => by omega,by simp [layer]⟩
  | cons x l ih =>
    rw [Multiset.card_cons,Nat.succ_mul,add_comm]
    simpa only [product,Multiset.map_cons,Multiset.prod_cons] using
      (hf x (by simp)).mul (ih (fun y hy => hf y (Multiset.mem_cons_of_mem hy)))

theorem lin_leading (hg : ∀ x ∈ l, WeightAt (g x) i (g' x))
    (hf : ∀ x ∈ l, WeightAt (f x) j (f' x)) (n : ℕ) :
    WeightAt ((linProd g f l).coeff n) ((l.card-n)*i+n*j) ((linProd g' f' l).coeff n) := by
  induction l using Multiset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero =>
      rw [lin_zero,lin_zero,Nat.zero_mul j,add_zero,Nat.sub_zero]
      exact weight_product hg
    | succ n =>
      rw [linProd,linProd,Multiset.map_zero,Multiset.prod_zero,Multiset.map_zero,
        Multiset.prod_zero,coeff_one,ite_eq_right (by omega)]
      exact WeightAt.zero _
  | @cons z l ih =>
    cases n with
    | zero =>
      rw [lin_zero,lin_zero,Nat.sub_zero,zero_mul,add_zero]
      exact weight_product hg
    | succ n =>
      have hh := ih (fun y hy => hg y (Multiset.mem_cons_of_mem hy))
        (fun y hy => hf y (Multiset.mem_cons_of_mem hy))
      rw [lin_coeff,lin_coeff]
      apply WeightAt.add
      · by_cases hn : n+1 ≤ l.card
        · have ht := (hg z (by simp)).mul (hh (n+1))
          rw [Multiset.card_cons,Nat.succ_sub_succ_eq_sub,
            show l.card-n = (l.card-(n+1))+1 by omega,Nat.succ_mul]
          convert ht using 1
          omega
        rw [coeff_eq_zero_of_natDegree_lt ((lin_degree g f l).trans_lt (not_le.mp hn)),
          coeff_eq_zero_of_natDegree_lt ((lin_degree g' f' l).trans_lt (not_le.mp hn)),
          mul_zero,mul_zero]
        exact WeightAt.zero _
      · rw [Multiset.card_cons,Nat.succ_sub_succ_eq_sub,Nat.succ_mul]
        convert (hf z (by simp)).mul (hh n) using 1
        omega

theorem layer_mul_zero_index (F G : R) : layer (F*G) 0 = layer F 0 * layer G 0 :=
  ((WeightAt.start F).mul (WeightAt.start G)).value

theorem layer_pow_zero_index (F : R) (n : ℕ) : layer (F^n) 0 = (layer F 0)^n := by
  induction n with
  | zero => simp [layer]
  | succ n ih => rw [pow_succ,layer_mul_zero_index,ih,pow_succ]

theorem leading_eval {P : R[X]} (hh : ∀ i, Agree n (P.coeff i) 0)
    (h : layer A 0 = layer B 0) : layer (P.eval A) n = layer (P.eval B) n := by
  rw [eval_eq_sum_range,eval_eq_sum_range,layer_sum,layer_sum]
  apply Finset.sum_congr rfl
  intro i _
  have f : WeightAt (P.coeff i) n (layer (P.coeff i) n) := ⟨hh i,rfl⟩
  rw [show layer _ n = _ from (f.mul (WeightAt.start (A^i))).value,
    show layer (P.coeff i * B^i) n = _ from (f.mul (WeightAt.start (B^i))).value,
    layer_pow_zero_index,layer_pow_zero_index,h]

end StanleyM3.Pairing
end

-- === StanleyM3.Cross.Center ===
section
/-! Translate the slope polynomial by a common slope, and rescale the
remaining indeterminate to the first contact. The initial form is constant. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Pairing (WeightAt shift scalar)

theorem Opening.slope_zero (g : Opening a m s c k w H l h u v x y) {z : RTree} (hz : z ∈ l+h) :
    layer (slope (a-k) z) 0 = 1 := by
  have h₁ := g.half
  have h₂ := g.positive
  rw [M3.slope_zero (g.maximal z hz) (by omega) (by omega),g.one hz,Nat.cast_one]

theorem Opening.grad_at (g : Opening a m s c k w H l h u v x y) (i : Fin m)
    {z : RTree} (hz : z ∈ l+h) :
    WeightAt (grad (x i) (a-k) z) H (gamma k H (x i) - gamma k H z) :=
  ⟨agree_sub.mpr (g.initial_column.agree _ (g.left_mem i) _ hz),
    g.slope_layer hz (g.left_mem i) g.hlt⟩

theorem Opening.same_gamma (g : Opening a m s c k w H l h u v x y) (i : Fin m) :
    gamma k H (y i) = gamma k H (x i) := by rw [gamma,gamma,g.paired.same]

theorem Opening.pair_slope (g : Opening a m s c k w H l h u v x y) (i : Fin m) :
    slope (a-k) (y i)-slope (a-k) (x i) = tag k (y i)-tag k (x i) := by
  rw [g.slope_sub (g.left_mem i) (g.right_mem i),g.paired.same,sub_self,add_zero]

theorem Opening.row_floor (g : Opening a m s c k w H l h u v x y) (i : Fin m) :
    (m-1)*H ≤ rowSum k x i := by
  calc
    _ = ∑ _j ∈ univ.erase i, H := by simp
    _ ≤ _ := sum_le_sum fun j hj => g.least _ _ (mem_erase.mp hj).1.symm

theorem Opening.weight_floor (g : Opening a m s c k w H l h u v x y) : m*H < w := by
  have hm := g.three
  let i : Fin m := ⟨0,by omega⟩
  have hv := g.row_min (g.paired.mem_left i) (g.paired.mem_right i) g.failure.pref
  have hk := g.hlt
  have h₁ := g.row_floor i
  have h₂ := g.weights i
  have hh : (m-1)*H+H=m*H := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  omega

def shiftedProd {ι : Type} (H : ℕ) (U : ι → R) (S : Finset ι) : R[X] :=
  ∏ i ∈ S, (C (U i) + X*C (shift H))

def centeredSlope (a k : ℕ) (z : RTree) (x : Fin m → RTree) (i : Fin m) :=
  slope (a-k) (x i) - slope (a-k) z

def centeredDelta (a k H : ℕ) (z : RTree) (x y : Fin m → RTree) :=
  shiftedProd H (centeredSlope a k z x) univ - shiftedProd H (centeredSlope a k z y) univ

theorem center_apply (p₀ : Aligned k l h x y) (z : RTree) (A : R) :
    (centeredDelta a k H z x y).eval A =
    (Epoly a k l h).eval (A*shift H-slope (a-k) z) := by
  rw [centeredDelta,Epoly,eval_sub,eval_sub,Pairing.lin_eval,Pairing.lin_eval,
    Pairing.product,Pairing.product,← p₀.left,← p₀.right,Multiset.map_map,Multiset.map_map]
  simp only [shiftedProd,eval_prod,eval_add,eval_C,eval_mul,eval_X,centeredSlope,mul_one,
    show ∀ A B C : R, A-B+C=A+(C-B) by intros;ring]
  rfl

variable (z : Alternate a m s c k w H l h u v x y)
include z

theorem Alternate.eval_layer (i : Fin m) (A : R) (hA : layer A 0 = -1) (hn : n ≤ w) :
    layer ((Epoly a k l h).eval A) n = if n=w then rowLead k x y i else 0 := by
  by_cases he : n=w
  · subst n
    rw [ite_eq_left rfl,Pairing.leading_eval (fun j => (z.element i j).1)
      (B := -1) (by rw [hA];simp [layer])]
    rw [eval_eq_sum_range' (show (Epoly a k l h).natDegree < (Epoly a k l h).natDegree+2 by omega),
      Pairing.layer_sum,sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
    · rw [pow_one,mul_neg_one,layer,map_neg,coeff_neg]
      change -layer _ _ = _
      rw [(z.element i 1).2,ite_eq_left rfl,neg_neg]
    intro j _ hj
    have hv := (WeightAt.mk (z.element i j).1 rfl).mul (WeightAt.start ((-1:R)^j))
    rw [Nat.add_zero] at hv
    rw [hv.value,(z.element i j).2,ite_eq_right hj,zero_mul]
  rw [ite_eq_right he,eval_eq_sum_range,Pairing.layer_sum]
  exact sum_eq_zero fun j _ => layers_agree ((z.element i j).1.vanish_left _) (by omega)

theorem Alternate.focus (i : Fin m) (hn : n ≤ w) :
    Pairing.focus n (centeredDelta a k H (x i) x y) =
      C (if n=w then rowLead k x y i else 0) := by
  apply Pairing.scalar_ext
  intro t
  rw [Pairing.focus_eval _ _ (Pairing.pure_scalar t),center_apply z.paired,eval_C]
  apply z.eval_layer _ _ _ hn
  rw [layer_sub,Pairing.layer_zero_mul (Pairing.pure_scalar t),z.slope_zero (z.left_mem i),
    layer_pure_zero (Pairing.shift_pure H) z.hpos.ne, mul_zero,zero_sub]

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Nodes ===
section
/-! The first weighted Vandermonde equations. Their degree m−2 range is
enough to isolate a fibre whenever the leading nodes are not distinct. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset
variable {a m s c k w H J n d r t j : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i b : Fin m} {A B F G : R}

open Pairing (WeightAt)

def points (k H : ℕ) (x : Fin m → RTree) (b i : Fin m) :=
  gamma k H (x b) - gamma k H (x i)

def jump (k : ℕ) (x y : Fin m → RTree) (i : Fin m) := tag k (y i)-tag k (x i)

theorem weight_pow (hh : WeightAt F n A) (d : ℕ) : WeightAt (F^d) (d*n) (A^d) := by
  induction d with
  | zero => simp; exact ⟨fun _ h => by omega,by simp [layer]⟩
  | succ d ih => rw [pow_succ,pow_succ,Nat.succ_mul];exact ih.mul hh

theorem weight_center (g : Opening a m s c k w H l h u v x y) (i : Fin m)
    {z : RTree} (hz : z ∈ l+h) :
    WeightAt (centered (x i).Q z) k (tag k (x i)-tag k z) := by
  have hk : k < a := by have := g.half;omega
  refine ⟨agree_sub.mpr (g.failure.pref.qagree g.toPair hk.le (g.left_mem i) hz),?_⟩
  rw [centered,layer_sub,truncate_Q _ _ (hk.trans_eq (g.left_order i).symm),
    truncate_Q _ _ (hk.trans_eq (g.maximal _ hz).symm)]
  rfl

theorem jump_moment (g : Opening a m s c k w H l h u v x y) (b : Fin m) (hj : j+1 < m) :
    ∑ i, jump k x y i * points k H x b i ^ j = 0 := by
  have hm := moments g.toMixed g.paired g.initial_column g.initial_column (fun _ => rfl)
    (g.left_order b) (q:=1) (t:=j) (e:=0) (by omega)
  simp only [pow_one,pow_zero,one_mul,zero_mul,zero_add,add_zero] at hm
  have he := layers_agree hm (show k + j*H < _ by
    have hh := Nat.mul_pos (show 0 < m-(1+j) by omega) g.positive;omega)
  rw [sumDiff,layer_sub,Pairing.layer_sum,Pairing.layer_sum,← sum_sub_distrib] at he
  refine Eq.trans (sum_congr rfl ?_) he
  intro i _
  have hx := (weight_center g b (g.left_mem i)).mul
    (weight_pow (g.grad_at b (g.left_mem i)) j)
  have hy := (weight_center g b (g.right_mem i)).mul
    (weight_pow (g.grad_at b (g.right_mem i)) j)
  rw [hx.value,hy.value,g.same_gamma,points,jump]
  ring

theorem moment_poly {K : Type} [CommRing K] {f s : Fin m → K} (P : K[X])
    (hm : ∀ j, j+1 < m → ∑ i, f i*s i^j = 0) (hd : P.natDegree+1 < m) :
    ∑ i, f i * P.eval (s i) = 0 := by
  simp only [eval_eq_sum_range,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  simp_rw [show ∀ i, f i * (P.coeff j * s i ^ j) = P.coeff j*(f i*s i ^ j) by intros;ring]
  rw [← mul_sum,hm j (by have := mem_range.mp hj;omega),mul_zero]

def fibre {ι : Type} [Fintype ι] (f : ι → R) (b : R) :=
  (univ : Finset ι).filter (fun i => f i = b)

def classes {ι : Type} [Fintype ι] (f : ι → R) := univ.image f

theorem class_mem {f : Fin m → R} (i : Fin m) : f i ∈ classes f := mem_image_of_mem _ (mem_univ _)

theorem fibre_total {f : Fin m → R} :
    ∑ b ∈ classes f, (fibre f b).card = m := by
  simp only [fibre,card_eq_sum_ones]
  rw [sum_fiberwise_of_maps_to (fun i _ => class_mem i)]
  simp

theorem fibre_moment {f D : Fin m → R} (he : ¬Function.Injective f)
    (hm : ∀ j, j+1 < m → ∑ i, D i*f i^j = 0) (hb : B ∈ classes f) :
    ∑ i ∈ fibre f B, D i = 0 := by
  let S := (classes f).erase B
  let P := Lagrange.nodal S id
  have hc : (classes f).card < m := by
    have h := card_image_le (s:=univ) (f:=f)
    rw [card_univ,Fintype.card_fin] at h
    apply lt_of_le_of_ne h
    intro hh
    apply he
    have hv : Set.InjOn f ↑(univ : Finset (Fin m)) :=
      card_image_iff.mp (by rw [card_univ,Fintype.card_fin];exact hh)
    exact fun i _ => hv (mem_univ i) (mem_univ _)
  have hd : P.natDegree+1 < m := by
    rw [show P = _ from rfl,Lagrange.natDegree_nodal,show S = _ from rfl,card_erase_of_mem hb]
    have := card_pos.mpr (show (classes f).Nonempty from ⟨B,hb⟩)
    omega
  have hp : P.eval B ≠ 0 := by
    rw [show P = _ from rfl,Lagrange.eval_nodal]
    exact prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr (mem_erase.mp hi).1.symm
  apply mul_right_cancel₀ hp
  rw [zero_mul,sum_mul,fibre,sum_filter]
  refine Eq.trans (sum_congr rfl ?_) (moment_poly P hm hd)
  intro i _
  by_cases he : f i = B
  · rw [he,ite_eq_left rfl]
  have hi : f i ∈ S := mem_erase.mpr ⟨he,class_mem i⟩
  have hh : P.eval (f i) = 0 := Lagrange.eval_nodal_at_node (v:=id) hi
  rw [ite_eq_right he,hh,mul_zero]

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Primitive ===
section
/-! A proper polar part with no simple pole has a rational primitive.
The degree bound at infinity will rule this out for a nonzero constant
numerator supported on two or more distinct centres. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {K : Type} [Field K] [CharZero K] {P Q : K[X]} {a b : K} {n r : ℕ}

theorem euler_inverse (hd : P.natDegree < n) :
    ∃ Q : K[X], Q.natDegree < n ∧ X * derivative Q - C (n:K)*Q = P := by
  let Q : K[X] := ∑ i ∈ range n, C (P.coeff i / ((i:K)-n)) * X^i
  have hc (i : ℕ) : Q.coeff i = P.coeff i / ((i:K)-n) := by
    unfold Q
    rw [finsetSum_coeff]
    by_cases hi : i < n
    · rw [sum_eq_single_of_mem i (mem_range.mpr hi),coeff_C_mul_X_pow,ite_eq_left rfl]
      exact fun j _ hj => by rw [coeff_C_mul_X_pow,ite_eq_right hj.symm]
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_le (le_of_not_gt hi)),zero_div]
    exact sum_eq_zero fun j hj => by
      rw [coeff_C_mul_X_pow,ite_eq_right ((mem_range.mp hj).trans_le (le_of_not_gt hi)).ne']
  have he (i : ℕ) : Q.coeff i * ((i:K)-n) = P.coeff i := by
    rw [hc]
    by_cases hi : i=n
    · subst i
      rw [coeff_eq_zero_of_natDegree_lt hd,zero_div,zero_mul]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Nat.cast_injective.ne hi))
  have hw (i : ℕ) : (X*derivative Q).coeff i = Q.coeff i*i := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]
  refine ⟨Q,?_,?_⟩
  · apply lt_of_not_ge
    intro hn
    have h₀ : Q ≠ 0 := by intro h;rw [h,natDegree_zero] at hn;omega
    apply leadingCoeff_ne_zero.mpr h₀
    rw [leadingCoeff,hc,coeff_eq_zero_of_natDegree_lt (hd.trans_le hn),zero_div]
  ext i
  rw [coeff_sub,hw,coeff_C_mul]
  linear_combination he i

theorem polar_primitive (hd : P.natDegree < n) (a : K) :
    ∃ Q : K[X], Q.natDegree < n ∧ (X-C a) * derivative Q - C (n:K)*Q = P := by
  obtain ⟨Q,hq,he⟩ := euler_inverse (P:=P.comp (X+C a)) (n:=n)
    (by rw [natDegree_comp,natDegree_X_add_C,mul_one];exact hd)
  refine ⟨Q.comp (X-C a),by rw [natDegree_comp,natDegree_X_sub_C,mul_one];exact hq,?_⟩
  have h := congrArg (fun f : K[X] => f.comp (X-C a)) he
  simp only [sub_comp,mul_comp,X_comp,C_comp,comp_assoc,add_comp,sub_add_cancel,comp_X] at h
  rw [derivative_comp,map_sub,derivative_X,derivative_C,sub_zero,one_mul]
  exact h

def wr (P Q : K[X]) := derivative P*Q-P*derivative Q

omit [CharZero K] in
theorem wr_eq (P Q U : K[X]) : wr (P*U) (Q*U) = wr P Q * U^2 := by
  rw [wr,wr,derivative_mul,derivative_mul]
  ring

omit [CharZero K] in
theorem wr_polar {n : ℕ} (hn : 0 < n) (he : (X-C a) * derivative Q - C (n:K)*Q = P) :
    wr Q ((X-C a)^n) = P * (X-C a)^(n-1) := by
  rw [wr,derivative_pow,map_sub,derivative_X,derivative_C,sub_zero,mul_one,← he,
    show ((X-C a)^n) = (X-C a)*(X-C a)^(n-1) by rw [← pow_succ',Nat.sub_add_cancel hn],
    C_eq_natCast]
  ring

theorem wr_high (hp : P ≠ 0) (hd : P.natDegree < Q.natDegree) :
    Q.natDegree ≤ (wr P Q).natDegree+1 := by
  have hq : Q ≠ 0 := by intro h;rw [h,natDegree_zero] at hd;omega
  let i := P.natDegree+Q.natDegree-1
  have h₁ : (P*derivative Q).coeff i = P.leadingCoeff * (Q.leadingCoeff * Q.natDegree) := by
    rw [show i=P.natDegree+(derivative Q).natDegree by
      dsimp [i]; rw [natDegree_derivative];omega,
      coeff_mul_degree_add_degree,leadingCoeff_derivative]
  have h₂ : (derivative P*Q).coeff i = (P.leadingCoeff * P.natDegree) * Q.leadingCoeff := by
    by_cases e : P.natDegree = 0
    · rw [derivative_eq_zero.mpr e,e,zero_mul,coeff_zero,Nat.cast_zero,mul_zero,zero_mul]
    rw [show i=(derivative P).natDegree+Q.natDegree by
      dsimp [i]; rw [natDegree_derivative];omega,
      coeff_mul_degree_add_degree,leadingCoeff_derivative]
  have h : (wr P Q).coeff i ≠ 0 := by
    rw [wr,coeff_sub,h₁,h₂]
    convert mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (leadingCoeff_ne_zero.mpr hq))
      (sub_ne_zero.mpr (Nat.cast_injective (R:=K) |>.ne hd.ne)) using 1
    ring
  have hh := le_natDegree_of_ne_zero h
  dsimp [i] at hh
  omega

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Residue ===
section
/-! A sum of proper polar parts with no simple poles cannot have nonzero
constant numerator. This is a degree argument over any field of characteristic zero. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
variable {K ι : Type} [Field K] [DecidableEq ι] {S : Finset ι}
  {A B : ι → K[X]} {v : ι → K} {n : ι → ℕ} {c : K}

def block (v : ι → K) (n : ι → ℕ) (S : Finset ι) := ∏ i ∈ S, (X-C (v i))^(n i)

def response (v : ι → K) (n : ι → ℕ) (S : Finset ι) (A : ι → K[X]) :=
  ∑ i ∈ S, A i * block v n (S.erase i)

omit [DecidableEq ι] in
theorem block_degree (v : ι → K) (n : ι → ℕ) (S : Finset ι) :
    (block v n S).natDegree = ∑ i ∈ S,n i := by
  rw [block,natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))]
  simp [natDegree_pow]

theorem block_erase (v : ι → K) (n : ι → ℕ) {i : ι} (hi : i ∈ S) :
    block v n S = (X-C (v i))^(n i) * block v n (S.erase i) :=
  (mul_prod_erase _ _ hi).symm

theorem response_degree (hh : S.Nonempty) (ha : ∀ i ∈ S, (A i).natDegree < n i) :
    (response v n S A).natDegree < (block v n S).natDegree := by
  rw [response,block_degree]
  have hp : 0 < ∑ i ∈ S, n i := sum_pos (fun i hi =>
    Nat.zero_lt_of_lt (ha i hi)) hh
  apply Nat.lt_of_le_pred hp
  apply natDegree_sum_le_of_forall_le
  intro i hi
  refine natDegree_mul_le.trans ?_
  rw [block_degree,← add_sum_erase _ _ hi]
  exact Nat.le_pred_of_lt (Nat.add_lt_add_right (ha i hi) _)

omit [DecidableEq ι] in
theorem wr_sum (A : ι → K[X]) (P : K[X]) (S : Finset ι) :
    wr (∑ i ∈ S,A i) P = ∑ i ∈ S, wr (A i) P := by
  simp only [wr,map_sum,sum_mul,sum_sub_distrib]

theorem residue_eq (hn : ∀ i ∈ S, 0 < n i)
    (he : ∀ i ∈ S, (X-C (v i))*derivative (B i)-C (n i:K)*B i = A i) :
    wr (response v n S B) (block v n S) =
      response v (fun i => n i + 1) S A * block v (fun i => n i-1) S := by
  rw [response,response,wr_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [block_erase v n hi,wr_eq,wr_polar (hn i hi) (he i hi),
    block_erase v (fun i => n i-1) hi]
  have hh : block v n (S.erase i)^2 =
      block v (fun j => n j+1) (S.erase i) * block v (fun j => n j-1) (S.erase i) := by
    rw [block,block,block,← prod_mul_distrib,← prod_pow]
    apply prod_congr rfl
    intro j hj
    have hp := hn j (mem_of_mem_erase hj)
    rw [← pow_add,← pow_mul,show n j * 2=n j+1+(n j-1) by omega]
  rw [hh]
  ring

theorem response_inj (hv : Function.Injective v)
    (ha : ∀ i ∈ S, (A i).natDegree < n i) (he : response v n S A = 0) :
    ∀ i ∈ S, A i = 0 := by
  intro i hi
  have hd : (X-C (v i))^(n i) ∣ A i * block v n (S.erase i) := by
    rw [response,← add_sum_erase _ _ hi] at he
    have hh : (X-C (v i))^(n i) ∣ ∑ j ∈ S.erase i, A j * block v n (S.erase j) := by
      apply Finset.dvd_sum
      intro j hj
      rw [block_erase v n (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩ : i ∈ S.erase j)]
      exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
    exact (dvd_add_left hh).mp (by rw [he];exact dvd_zero _)
  have hc : IsCoprime ((X-C (v i))^(n i)) (block v n (S.erase i)) :=
    IsCoprime.prod_right (fun j hj => (pairwise_coprime_X_sub_C hv (mem_erase.mp hj).1.symm).pow)
  by_contra hne
  have hh := natDegree_le_of_dvd (hc.dvd_of_dvd_mul_right hd) hne
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hh
  exact (ha i hi).not_ge hh

variable [CharZero K]

theorem no_residue (hv : Function.Injective v) (hs : 2 ≤ S.card)
    (ha : ∀ i ∈ S, (A i).natDegree < n i)
    (he : response v (fun i => n i+1) S A = C c) :
    c = 0 ∧ ∀ i ∈ S, A i = 0 := by
  have hn (i) (hi : i ∈ S) : 0 < n i := Nat.zero_lt_of_lt (ha i hi)
  have hi (i) : ∃ P : K[X], i ∈ S →
      P.natDegree < n i ∧ (X-C (v i))*derivative P-C (n i:K)*P=A i := by
    by_cases h : i ∈ S
    · obtain ⟨Q,hq,e⟩ := polar_primitive (ha i h) (v i)
      exact ⟨Q,fun _ => ⟨hq,e⟩⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose B hB using hi
  have hw := residue_eq hn (B:=B) (A:=A) (v:=v) (fun i h => (hB i h).2)
  rw [he] at hw
  have hn' : (block v (fun i => n i-1) S).natDegree+S.card = (block v n S).natDegree := by
    rw [block_degree,block_degree,card_eq_sum_ones,← sum_add_distrib]
    exact sum_congr rfl fun i h => Nat.sub_add_cancel (hn i h)
  have hc : c = 0 := by
    by_contra hne
    have h₁ : C c * block v (fun i => n i-1) S ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr hne) (prod_ne_zero_iff.mpr fun i _ =>
        pow_ne_zero _ (X_sub_C_ne_zero _))
    have h₂ : response v n S B ≠ 0 := by
      intro h
      rw [h,wr] at hw
      exact h₁ (by simpa using hw.symm)
    have hh := wr_high h₂ (response_degree (card_pos.mp (by omega)) (fun i h => (hB i h).1))
    rw [hw,natDegree_mul (left_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₁),natDegree_C] at hh
    omega
  rw [hc,map_zero] at he
  exact ⟨hc,response_inj hv (fun i hi => (ha i hi).trans (Nat.lt_succ_self _)) he⟩

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Normalize ===
section
/-! Clear the common homogeneous multiplier of X before applying the
characteristic-zero polar-parts criterion. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

open Finset
open Pairing (shift)
variable {S : Finset R} {A : R → R[X]} {v : R} {n : R → ℕ} {H : ℕ}

def straighten (H : ℕ) : R[X] →+* FieldR[X] :=
  (compRingHom (X*C (liftR (shift H))⁻¹)).comp (mapRingHom liftR)

theorem straighten_C (H : ℕ) (v : R) : straighten H (C v) = C (liftR v) := by
  rw [straighten,RingHom.comp_apply,coe_mapRingHom,coe_compRingHom_apply,map_C,C_comp]

theorem straighten_linear (H : ℕ) (v : R) :
    straighten H (X*C (shift H)-C v) = X-C (liftR v) := by
  rw [map_sub,straighten_C,map_mul,straighten_C,straighten,RingHom.comp_apply,
    coe_mapRingHom,coe_compRingHom_apply,map_X,X_comp,mul_assoc,← map_mul,
    inv_mul_cancel₀ (lift_ne (Pairing.shift_ne _)),map_one,mul_one]

theorem straighten_inj (H : ℕ) : Function.Injective (straighten H) := by
  intro P Q he
  apply Polynomial.map_injective liftR lift_inj
  have hh := congrArg (fun f : FieldR[X] => f.comp (X*C (liftR (shift H)))) he
  simp only [straighten,RingHom.comp_apply,coe_mapRingHom,coe_compRingHom_apply,
    comp_assoc,mul_comp,X_comp,C_comp,mul_assoc,← map_mul,
    mul_inv_cancel₀ (lift_ne (Pairing.shift_ne _)),map_one,mul_one,comp_X] at hh
  exact hh

theorem straighten_degree (H : ℕ) (P : R[X]) : (straighten H P).natDegree ≤ P.natDegree := by
  rw [straighten,RingHom.comp_apply,coe_mapRingHom,coe_compRingHom_apply,natDegree_comp]
  have hh : (X*C (liftR (shift H))⁻¹).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  exact (Nat.mul_le_mul_left _ hh).trans (by rw [mul_one];exact natDegree_map_le)

theorem no_residue_scaled (hs : 2 ≤ S.card)
    (ha : ∀ i ∈ S, (A i).natDegree+1 < n i)
    (he : (∑ i ∈ S, A i * ∏ j ∈ S.erase i, (X*C (shift H)-C j)^(n j)) = C v) :
    v = 0 ∧ ∀ i ∈ S, A i = 0 := by
  have hh (i) (hi : i ∈ S) : (straighten H (A i)).natDegree < n i-1 :=
    (straighten_degree H _).trans_lt (by have := ha i hi;omega)
  have hw := congrArg (straighten H) he
  simp only [map_sum,map_mul,map_prod,map_pow,straighten_linear,straighten_C] at hw
  have h₀ : response liftR (fun i => n i-1+1) S (fun i => straighten H (A i)) = C (liftR v) := by
    rw [← hw,response]
    apply sum_congr rfl
    intro i hi
    congr 1
    apply prod_congr rfl
    intro j hj
    have := ha j (mem_of_mem_erase hj)
    dsimp only
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n j)]
  obtain ⟨hv,hj⟩ := no_residue lift_inj hs hh h₀
  exact ⟨lift_inj (hv.trans (map_zero _).symm),
    fun i hi => straighten_inj H ((hj i hi).trans (map_zero _).symm)⟩

end StanleyM3.Cross
end

end
