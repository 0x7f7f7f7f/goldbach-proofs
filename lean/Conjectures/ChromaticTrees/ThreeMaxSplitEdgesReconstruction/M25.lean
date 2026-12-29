import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M02
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M15
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M24

noncomputable section

-- === StanleyM3.Disjoint.Faces ===
section
/-! Test a direction by mapping its linear form to a polynomial
vanishing at the origin. The order of this projection counts the
opposite entries outside the current label. -/
namespace StanleyM3.Disjoint
open Polynomial Finset HighCol
open scoped Classical
variable {K : Type} [Field K] {ι : Type}
variable {f : ι → R[X]} {g : ι → K[X]} {l h t : Multiset ι} {x y z : ι}
variable {F G : K[X]} {D : R[X]} {n j w : ℕ} {a b : K} {π : R →+* K[X]}

structure Lead (F : K[X]) (n : ℕ) (a : K) : Prop where
  dvd : X^n ∣ F
  coeff : F.coeff n = a

theorem Lead.mul (hf : Lead F n a) (hg : Lead G j b) : Lead (F*G) (n+j) (a*b) := by
  obtain ⟨A,hA⟩ := hf.dvd
  obtain ⟨B,hB⟩ := hg.dvd
  refine ⟨by rw [pow_add]; exact mul_dvd_mul hf.dvd hg.dvd,?_⟩
  rw [← hf.coeff,← hg.coeff,hA,hB,mul_mul_mul_comm,← pow_add,coeff_X_pow_mul',
    coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left le_rfl,ite_eq_left le_rfl,
    ite_eq_left le_rfl,Nat.sub_self,Nat.sub_self,Nat.sub_self,Obstruction.mul_0]

theorem Lead.add (hf : Lead F n a) (hg : Lead G n b) : Lead (F+G) n (a+b) :=
  ⟨dvd_add hf.dvd hg.dvd,by rw [coeff_add,hf.coeff,hg.coeff]⟩

theorem Lead.neg (hf : Lead F n a) : Lead (-F) n (-a) :=
  ⟨dvd_neg.mpr hf.dvd, by rw [coeff_neg,hf.coeff]⟩

theorem Lead.order (hf : Lead F n a) (ha : a ≠ 0) : F.natTrailingDegree = n := by
  have hn : F ≠ 0 := fun he => ha (by rw [← hf.coeff,he,coeff_zero])
  refine le_antisymm (natTrailingDegree_le_of_ne_zero (hf.coeff.trans_ne ha)) ?_
  exact le_of_not_gt fun hh =>
    trailingCoeff_ne_zero.mpr hn (X_pow_dvd_iff.mp hf.dvd _ hh)

theorem Lead.zero (F : K[X]) : Lead F 0 (F.coeff 0) := ⟨by simp,rfl⟩

theorem Lead.shift (hf : Lead F n a) : Lead (X*F) (n+1) a := by
  refine ⟨by rw [pow_succ']; exact mul_dvd_mul (dvd_refl _) hf.dvd,?_⟩
  rw [coeff_X_mul,hf.coeff]

/-- The direction separating different labels has one simple zero.
Within one label, the projection of the actual leading factor is a unit. -/
structure Face (π : R →+* K[X]) (F : R[X]) (G : K[X]) : Prop where
  same : G = 0 → (π F.trailingCoeff).coeff 0 ≠ 0
  other : G ≠ 0 → 0 < G.natTrailingDegree ∧
    F.natTrailingDegree = G.natTrailingDegree ∧
    Lead (π F.trailingCoeff) 1 G.trailingCoeff

theorem Face.swap (h : Face π D G) : Face π (-D) (-G) := by
  constructor
  · intro he
    rw [trailingCoeff_neg,map_neg,coeff_neg,neg_ne_zero]
    exact h.same (neg_eq_zero.mp he)
  intro hn
  obtain ⟨hp,hh,he⟩ := h.other (neg_ne_zero.mp hn)
  rw [natTrailingDegree_neg,natTrailingDegree_neg,trailingCoeff_neg,map_neg,trailingCoeff_neg]
  exact ⟨hp,hh,he.neg⟩

def Faces (π : R →+* K[X]) (f : ι → R[X]) (g : ι → K[X]) (l h : Multiset ι) : Prop :=
  ∀ x ∈ l, ∀ y ∈ h, Face π (f y-f x) (g y-g x)

theorem Faces.swap (d : Faces π f g l h) : Faces π f g h l := by
  intro y hy x hx
  rw [← neg_sub,← neg_sub (g y)]
  exact (d x hx y hy).swap

theorem face_count (hd : ∀ y ∈ t, Face π (f y-f x) (g y-g x)) :
    (π (cross f t x).trailingCoeff).natTrailingDegree + (t.map g).count (g x) = t.card ∧
    π (cross f t x).trailingCoeff ≠ 0 := by
  induction t using Multiset.induction_on with
  | empty =>
    simp only [cross,Multiset.map_zero,Multiset.prod_zero,trailingCoeff_eq_coeff_zero
      (show (1:R[X]).coeff 0 ≠ 0 by simp)]
    simp
  | @cons y t ih =>
    obtain ⟨hh,hn⟩ := ih (fun y hy => hd _ (Multiset.mem_cons_of_mem hy))
    have he := hd _ (Multiset.mem_cons_self ..)
    rw [cross_cons,trailingCoeff_mul,map_mul,Multiset.map_cons,Multiset.card_cons]
    by_cases hs : g x = g y
    · have hu := he.same (sub_eq_zero.mpr hs.symm)
      have hz := (Lead.zero _).order hu
      have hv : π (f y-f x).trailingCoeff ≠ 0 := by
        intro ht; rw [ht,coeff_zero] at hu; exact hu rfl
      rw [natTrailingDegree_mul hv hn,hz,← hs,Multiset.count_cons_self]
      exact ⟨by omega,mul_ne_zero hv hn⟩
    have hu := (he.other (sub_ne_zero.mpr (Ne.symm hs))).2.2
    have hv : π (f y-f x).trailingCoeff ≠ 0 := by
      intro ht
      have hh := hu.coeff
      rw [ht,coeff_zero] at hh
      exact (trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hs))) hh.symm
    rw [natTrailingDegree_mul hv hn,hu.order (trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hs))),
      Multiset.count_cons_of_ne hs]
    exact ⟨by omega,mul_ne_zero hv hn⟩

theorem Faces.counts (d : Faces π f g l h) (q : Rows f l h w) (hx : x ∈ l) (hz : z ∈ l) :
    (h.map g).count (g x) = (h.map g).count (g z) := by
  have hh := (face_count (d x hx)).1
  rw [q.common x hx z hz] at hh
  exact add_left_cancel (hh.trans (face_count (d z hz)).1.symm)

theorem Faces.cover (d : Faces π f g l h) (q : Rows f l h w)
    (hx : x ∈ l) (hy : y ∈ h) (he : g x = g y) : l.map g ⊆ h.map g := by
  intro b hb
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hb
  apply Multiset.count_pos.mp
  rw [d.counts q hz hx,he]
  exact Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ hy)

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Paths ===
section
/-! Geometric agreement of ordered paths. Completion of an unmarked
component depends only on its order, which transports agreement through
a varying string of frames. -/
namespace StanleyM3.Disjoint
open Polynomial RTree M3 StanleyM3.Path HFT.High
variable {a m s c k b d i j e n : ℕ} {l h u v : Multiset RTree} {x y w z : RTree}
variable {p p' p₁ p₂ : List RTree}

theorem geom_U (ho : x.order = y.order) : geom x.U = geom y.U := by
  rw [U,U,geom_pure (complete_pure x.order x.P),geom_pure (complete_pure y.order y.P)]
  change C (barR x.U) * X^x.order = C (barR y.U) * X^y.order
  rw [same_bar_U ho,ho]

theorem geom_sub (ho : x.order = y.order) :
    geom x.Q - geom y.Q = geom x.P - geom y.P := by
  rw [Q_eq,Q_eq,map_add,map_add,geom_U ho,add_sub_add_right_eq_sub]

theorem geom_Q (ho : x.order = y.order) (hc : Close n (geom x.P) (geom y.P)) :
    Close n (geom x.Q) (geom y.Q) := by
  rw [Close,geom_sub ho]; exact hc

theorem geom_plug (p : List RTree) (ho : x.order = y.order) :
    geom (Path.plug p x).Q - geom (Path.plug p y).Q = geom (off p)*(geom x.P-geom y.P) := by
  induction p with
  | nil => rw [Path.plug,Path.plug,geom_sub ho,off,map_one,one_mul]
  | cons w p ih =>
    rw [geom_sub (by rw [order_plug,order_plug,ho]),Path.plug,Path.plug,P_link,P_link,
      map_mul,map_mul,← mul_sub,ih,off,map_mul,mul_assoc]

/-- Agreement of the off-path product and of every upper tree obtained
by appending a final frame. -/
structure Similar (n : ℕ) (p p' : List RTree) : Prop where
  order : span p = span p'
  product : Close n (geom (off p)) (geom (off p'))
  plug : ∀ {x y : RTree}, x.order = y.order → Close n (geom x.P) (geom y.P) →
    Close n (geom (Path.plug p x).Q) (geom (Path.plug p' y).Q)

namespace Similar

theorem refl (n : ℕ) (p : List RTree) : Similar n p p := by
  refine ⟨rfl,Close.refl ..,fun hxy hc => ?_⟩
  rw [Close,geom_plug _ hxy]
  exact dvd_mul_of_dvd_right hc _

theorem mono (h : Similar n p p') (hi : i ≤ n) : Similar i p p' := by
  refine ⟨h.order,h.product.mono hi,fun {x y} ho hc => ?_⟩
  exact ((refl i p).plug ho hc).trans ((h.plug (x := y) rfl (Close.refl ..)).mono hi)

theorem append (h : Similar n p p') (h' : Similar n p₁ p₂) :
    Similar n (p++p₁) (p'++p₂) := by
  refine ⟨by rw [span_append,span_append,h.order,h'.order],?_,?_⟩
  · rw [off_append,off_append,map_mul,map_mul]
    exact h.product.mul h'.product
  intro x y ho hc
  rw [plug_append,plug_append]
  have hs : (Path.plug p₁ x).order = (Path.plug p₂ y).order := by rw [order_plug,order_plug,h'.order,ho]
  apply h.plug hs
  have he := h'.plug ho hc
  rwa [Close,geom_sub hs] at he

theorem single (ho : x.order = y.order) (hc : Close n (geom x.P) (geom y.P)) :
    Similar n [x] [y] := by
  refine ⟨by simp [span,ho],by simpa [off] using hc,?_⟩
  intro w z hh he
  apply geom_Q (by rw [order_plug,order_plug]; simp [span,ho,hh])
  simp only [Path.plug,P_link,map_mul]
  exact hc.mul (geom_Q hh he)

end Similar

variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}

def Prior (r : Record q) (n : ℕ) :=
  ∀ x ∈ l+h, ∀ y ∈ l+h, ∀ i < r.b, Similar n (route x i) (route y i)

theorem Record.current (r : Record q) (hp : Prior r r.d) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Similar r.geo (route x r.b) (route y r.b) := by
  have he := hp _ hx _ hy (r.b-r.d) (r.cut _ hx).2.2.1
  rw [(r.segment_eq hx).1,(r.segment_eq hy).1]
  have hh := r.geo_agree hx hy
  rw [map_sub] at hh
  exact (he.mono r.geo_lt.le).append (Similar.single ((r.order hx).trans (r.order hy).symm) hh)

theorem Record.current_head (r : Record q) (hp : Prior r r.d)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hj : j ≤ r.b) :
    Similar r.geo (route x j) (route y j) := by
  rcases hj.eq_or_lt with rfl|hj
  · exact r.current hp hx hy
  exact (hp _ hx _ hy _ hj).mono r.geo_lt.le

theorem Record.Next.between (n : r.Next e) (hb : 2*(r.b+e) < a) (hp : Prior r r.d)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hj : j < r.b+e) :
    Similar r.geo (route x j) (route y j) := by
  by_cases he : j ≤ r.b
  · exact r.current_head hp hx hy he
  let d := j-r.b
  have hd : r.b+d = j := Nat.add_sub_of_le (by omega)
  have hs := n.through hx hy
  by_cases ht : Present (Path.lower x r.b) d
  · have ht' := (hs.present d (by omega)).mp ht
    have hr := hs.route_eq (by omega : d ≤ e-1) (by rw [r.lower_order hx]; omega)
    rw [← hd,(local_route (r.present hx) ht (by rw [q.maximal _ hx]; omega)).1,
      (local_route (r.present hy) ht' (by rw [q.maximal _ hy]; omega)).1,hr]
    exact (r.current hp hx hy).append (Similar.refl ..)
  have ht' := mt (hs.present d (by omega)).mpr ht
  have hn := mt (local_present (r.present hx) (j := d) (by rw [q.maximal _ hx]; omega)).mpr ht
  have hn' := mt (local_present (r.present hy) (j := d) (by rw [q.maximal _ hy]; omega)).mpr ht'
  rw [hd] at hn hn'
  simp only [route,dite_eq_right hn,dite_eq_right hn']
  exact Similar.refl ..

theorem Trail.prior (tr : Trail q strong r) : Prior r r.d := by
  induction tr with
  | initial r he =>
    intro x hx y hy j hj
    have hh := q.failure.before.upper.same hx hy ((q.maximal _ hx).trans (q.maximal _ hy).symm)
    rw [hh.route_eq (by omega : j ≤ k-1) (by rw [q.maximal _ hx]; have := q.half; omega)]
    exact Similar.refl ..
  | @step r t old adj _ ih =>
    have hpos := adj.pos
    have ht : r.b+(t.b-r.b) = t.b := by omega
    intro x hx y hy j hj
    exact (adj.between (by rw [ht]; exact t.half) ih hx hy (by rwa [ht])).mono
      ((Record.ordered (show r.b < t.b by omega)).trans adj.bounded)

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.PositivePole ===
section
/-! The pole at a line of repeated residue points. Working recursively
with one linear factor at a time gives positive rational coefficients
of the truncated reciprocal without introducing a fraction field. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}
open Polynomial
variable {K : Type} [CommRing K]
variable {H : Series} {Φ : ℚ[X]} {I : Finset (Fin m)} {r : Fin m → ℚ}

def alongLine (r : Fin m → ℚ) (i : Fin m) : Series := C (C (r i)*X) + X

theorem line_zero (H : Series) (a : ℚ) :
    (H * (C (C a * X) + X)).coeff 0 = H.coeff 0 * (C a * X) := by
  rw [mul_add,coeff_add,coeff_mul_C,coeff_mul_X_zero,add_zero]

theorem line_coeff (H : Series) (a : ℚ) (j : ℕ) :
    (H * (C (C a * X) + X)).coeff (j+1) =
      H.coeff (j+1) * (C a * X) + H.coeff j := by
  rw [mul_add,coeff_add,coeff_mul_C,coeff_mul_X]

theorem reciprocal_step (hr : ∀ i ∈ I, 0 < r i)
    (he : Close n (H * ∏ i ∈ I, alongLine r i) (C Φ)) :
    ∀ j < n, ∃ c : ℚ, 0 ≤ c ∧ (I.Nonempty → 0 < c) ∧
      (-X)^j * H.coeff j = H.coeff 0 * C c := by
  induction I using Finset.induction_on generalizing H with
  | empty =>
    rw [prod_empty,mul_one] at he
    intro j hj
    rcases j.eq_zero_or_pos with rfl|hp
    · exact ⟨1,by norm_num,fun _ => by norm_num,by simp⟩
    exact ⟨0,by norm_num,by simp,by rw [he.coeff hj,coeff_C,ite_eq_right hp.ne'];simp⟩
  | @insert i s hi ih =>
    have ha := hr i (mem_insert_self ..)
    rw [prod_insert hi,← mul_assoc] at he
    have hh := ih (fun j hj => hr j (mem_insert_of_mem hj)) he
    intro j hj
    induction j with
    | zero => exact ⟨1,by norm_num,fun _ => by norm_num,by simp⟩
    | succ j step =>
      obtain ⟨b,hb,_,he'⟩ := hh _ hj
      obtain ⟨c,_,hc,hc'⟩ := step (by omega)
      have hp := add_pos_of_nonneg_of_pos hb (div_pos (hc (insert_nonempty ..)) ha)
      refine ⟨b+c/r i,hp.le,fun _ => hp,?_⟩
      apply mul_right_cancel₀ (mul_ne_zero (C_ne_zero.mpr ha.ne') (X_ne_zero : (X:ℚ[X]) ≠ 0))
      rw [alongLine,line_coeff,line_zero,pow_succ] at he'
      have ht : C (c/r i) * (C (r i) : ℚ[X]) = C c := by
        rw [← map_mul,div_mul_cancel₀ _ ha.ne']
      rw [map_add C,pow_succ]
      linear_combination he' + X * hc' - H.coeff 0 * X * ht

theorem line_divides (hr : ∀ i ∈ I, 0 < r i) (hi : I.Nonempty) (hj : 0 < n)
    (he : Close n (H * ∏ i ∈ I, alongLine r i) (C Φ)) :
    X^(I.card+n-1) ∣ Φ := by
  obtain ⟨b,_,hb,he'⟩ := reciprocal_step hr he (n-1) (by omega)
  have hdiv : X^(n-1) ∣ H.coeff 0 := by
    refine ⟨C b⁻¹ * C ((-1:ℚ)^(n-1)) * H.coeff (n-1),?_⟩
    rw [map_pow,map_neg,map_one,show -(X:ℚ[X])=(-1)*X by ring,mul_pow] at *
    have hn : C b * (C b⁻¹ : ℚ[X]) = 1 := by rw [← map_mul,mul_inv_cancel₀ (hb hi).ne',map_one]
    linear_combination -C b⁻¹ * he' - H.coeff 0 * hn
  have hh := he.coeff hj
  rw [Obstruction.mul_0,coeff_C_zero] at hh
  rw [← hh,mul_comm,show I.card+n-1=I.card+(n-1) by omega,pow_add]
  refine mul_dvd_mul ?_ hdiv
  simp only [coeff_zero_eq_eval_zero,eval_prod,alongLine,eval_add,eval_C,eval_X,add_zero,
    prod_mul_distrib,prod_const]
  exact dvd_mul_left _ _

end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Nodal ===
section
/-! A projected power-sum comparison gives equality of every
genuine-root evaluation at the same precision. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}
open Polynomial
variable {K : Type} [CommRing K]
open Moments (rootsPoly)
variable {f g : Fin m → K[X]} {I : Finset (Fin m)} {N t : ℕ} {x y : K[X]}

def block (f : Fin m → K[X]) (I : Finset (Fin m)) :=
  ∏ i ∈ I, (X-C (f i))

def SumClose (N : ℕ) (f g : Fin m → K[X]) := ∀ j < m, Close N
  (∑ i, (f i)^j) (∑ i, (g i)^j)

def Positive (N : ℕ) (f g : Fin m → K[X]) := ∀ j, 0 < j →
  X^N ∣ (block f univ - block g univ).coeff j

theorem block_roots {L : Type} [CommRing L] (π : K[X] →+* L) (f : Fin m → K[X]) :
    (block f univ).map π = rootsPoly (fun i => π (f i)) := by
  rw [block,Polynomial.map_prod]; simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl

theorem SumClose.positive [Algebra ℚ K] (h : SumClose N f g) : Positive N f g := by
  let J := Ideal.span ({(X:K[X])^N} : Set K[X])
  let π := Ideal.Quotient.mk J
  have hh (j) (hj : j<m) :
      Moments.power (fun i => π (f i)) j = Moments.power (fun i => π (g i)) j := by
    have he := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (h j hj))
    rw [map_sub,map_sum,map_sum,sub_eq_zero] at he
    simpa only [Moments.power,map_pow] using he
  intro j hj
  have hz : π ((block f univ-block g univ).coeff j) = 0 := by
    by_cases hπ : Nontrivial (K[X] ⧸ J)
    · obtain ⟨a,ha⟩ := Moments.constant_of_powers hh
      rw [← coeff_map π,Polynomial.map_sub,block_roots,block_roots,ha,coeff_C,
        ite_eq_right hj.ne']
    exact (not_nontrivial_iff_subsingleton.mp hπ).elim _ _
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)

theorem Positive.eval_eq (h : Positive N f g) (x y : K[X]) :
    Close N ((block f univ - block g univ).eval x)
      ((block f univ - block g univ).eval y) := by
  rw [eval_eq_sum_range,eval_eq_sum_range]
  apply Close.sum
  intro j _
  rcases j.eq_zero_or_pos with rfl|hp
  · rw [pow_zero,pow_zero];exact Close.refl ..
  exact Close.of_dvd (dvd_mul_of_dvd_left (h _ hp) _) (dvd_mul_of_dvd_left (h _ hp) _)

def row (f g : Fin m → K[X]) (i : Fin m) := ∏ j, (f i-g j)
def col (f g : Fin m → K[X]) (j : Fin m) := ∏ i, (g j-f i)

theorem block_at (f g : Fin m → K[X]) (i : Fin m) :
    (block f univ - block g univ).eval (f i) = -row f g i := by
  change (rootsPoly f - rootsPoly g).eval _ = _
  rw [eval_sub,Moments.rootsPoly_at,Moments.eval_rootsPoly,zero_sub]
  rfl

theorem block_other (f g : Fin m → K[X]) (j : Fin m) :
    (block f univ - block g univ).eval (g j) = col f g j := by
  change (rootsPoly f - rootsPoly g).eval _ = _
  rw [eval_sub,Moments.rootsPoly_at,Moments.eval_rootsPoly,sub_zero]
  rfl

theorem Positive.rows (h : Positive N f g) (i j : Fin m) :
    Close N (row f g i) (row f g j) := by
  have he := h.eval_eq (f i) (f j)
  rw [block_at,block_at,Close,← neg_sub_neg,neg_neg,neg_neg] at he
  exact Close.symm he

theorem Positive.cols (h : Positive N f g) (i j : Fin m) :
    Close N (-row f g i) (col f g j) := by
  have he := h.eval_eq (f i) (g j)
  rwa [block_at,block_other] at he

theorem Positive.constant (h : Positive N f g) (i : Fin m) :
    Close N ((block f univ-block g univ).coeff 0) (-row f g i) := by
  have he := h.eval_eq 0 (f i)
  rw [← coeff_zero_eq_eval_zero,block_at] at he
  exact he


def slice (F : K[X][X]) (t : ℕ) := (Bivariate.swap F).coeff t

theorem slice_coeff (F : K[X][X]) (t j : ℕ) :
    (slice F t).coeff j = (F.coeff j).coeff t := switched_coeff ..

theorem slice_zero (F : K[X][X]) :
    slice F 0 = F.map (evalRingHom 0) := by
  ext j
  rw [slice_coeff,coeff_map,coe_evalRingHom,coeff_zero_eq_eval_zero]

theorem slice_sub (P Q : K[X][X]) (t : ℕ) :
    slice (P-Q) t = slice P t - slice Q t := by
  rw [slice,map_sub,coeff_sub];rfl

theorem slice_block (f : Fin m → K[X]) (I : Finset (Fin m)) :
    slice (block f I) 0 = ∏ i ∈ I, (X-C ((f i).coeff 0)) := by
  rw [slice_zero,block,Polynomial.map_prod]
  simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,coe_evalRingHom,
    coeff_zero_eq_eval_zero]

theorem slice_positive (h : Positive N f g) (i : Fin m) (ht : t < N) :
    slice (block f univ-block g univ) t = C (-(row f g i).coeff t) := by
  ext j
  rw [slice_coeff,coeff_C]
  split
  · subst j; rw [(h.constant i).coeff ht,coeff_neg]
  exact X_pow_dvd_iff.mp (h j (by omega)) _ ht

theorem slice_mul {F G : K[X][X]} (ht : ∀ j < t, slice F j = 0) :
    slice (F * G) t = slice F t * slice G 0 := by
  rw [slice,map_mul,Disjoint.edge _ _ (X_pow_dvd_iff.mpr ht)]
  rfl

theorem slice_deg [Nontrivial K] (f g : Fin m → K[X]) (hI : 0 < I.card) (t : ℕ) :
    (slice (block f I - block g I) t).natDegree < I.card := by
  have hd (f : Fin m → K[X]) : (block f I).natDegree = I.card := by
    rw [block,natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp
  have hm (f : Fin m → K[X]) : (block f I).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  let F := slice (block f I - block g I) t
  by_cases he : F = 0
  · exact lt_of_eq_of_lt (congrArg natDegree he) (by simp [hI])
  rw [natDegree_lt_iff_degree_lt he,degree_lt_iff_coeff_zero]
  intro i hi
  rw [slice_coeff,coeff_sub]
  rcases hi.eq_or_lt with rfl|hi
  · rw [← hd f,(hm f).coeff_natDegree,hd f,← hd g,(hm g).coeff_natDegree,
      sub_self,coeff_zero]
  rw [coeff_eq_zero_of_natDegree_lt ((hd f).trans_lt hi),
    coeff_eq_zero_of_natDegree_lt ((hd g).trans_lt hi),sub_zero,coeff_zero]

end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Reciprocal ===
section
/-! Some class has a nonvanishing reciprocal sum at the greatest
contact. A double count proves this over every characteristic-zero
field, with all multiplicities retained. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree
open scoped Classical
variable {K : Type} [Field K]
variable {q m : ℕ} {A B : K[X]}

def depth (A B : K[X]) := (B-A).natTrailingDegree
def residue (q : ℕ) (A B : K[X]) : K :=
  if depth A B = q then (B-A).trailingCoeff⁻¹ else 0

theorem same_depth (A : K[X]) : depth A A = 0 := by simp [depth]

theorem depth_comm (A B : K[X]) : depth A B = depth B A := by
  rw [depth,depth,← neg_sub A,natTrailingDegree_neg]

theorem residue_anti (q : ℕ) (A B : K[X]) : residue q A B = -residue q B A := by
  rw [residue,residue,depth_comm]
  split
  · rw [← neg_sub A,trailingCoeff_neg,inv_neg]
  rw [neg_zero]

theorem residue_calc (hq : 0 < q) (A B : K[X]) :
    (B.coeff q - A.coeff q) * residue q A B =
      if depth A B = q then 1 else 0 := by
  rw [residue]
  split
  · rename_i he
    have hn : B-A ≠ 0 := by
      intro hh
      rw [depth,hh,natTrailingDegree_zero] at he
      exact hq.ne he
    rw [← coeff_sub,← he,depth]
    exact mul_inv_cancel₀ (trailingCoeff_ne_zero.mpr hn)
  rw [mul_zero]

variable [CharZero K]

theorem nonzero_residue (hq : 0 < q) (b : Fin m → K[X])
    (ht : ∃ i j, depth (b i) (b j) = q) :
    ∃ i, (∑ j, residue q (b i) (b j)) ≠ 0 := by
  by_contra! hz
  let f (i j : Fin m) := (b i).coeff q * residue q (b i) (b j)
  let M := (univ : Finset (Fin m × Fin m)).filter (fun t => depth (b t.1) (b t.2) = q)
  have hm : 0 < M.card := by
    obtain ⟨i,j,h⟩ := ht
    exact card_pos.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hc (i j : Fin m) : -f j i - f i j =
      if depth (b i) (b j) = q then 1 else 0 := by
    unfold f
    rw [← residue_calc hq,sub_mul,residue_anti q (b i) (b j)]
    ring
  have hh : (∑ i, ∑ j, f i j) = 0 := by
    unfold f
    simp only [← mul_sum,hz,mul_zero,sum_const_zero]
  have he : (M.card : K) =
      ∑ i, ∑ j, (if depth (b i) (b j) = q then (1:K) else 0) := by
    rw [← Fintype.sum_prod_type' (fun i j => if depth (b i) (b j) = q then (1:K) else 0),
      ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp_rw [← hc,sum_sub_distrib,sum_neg_distrib] at he
  rw [sum_comm (f := fun i j => f j i),hh,neg_zero,sub_zero] at he
  exact Nat.cast_ne_zero.mpr hm.ne' he

theorem maximum_row {h : Multiset RTree} (g : RTree → K[X])
    (hv : ¬M3.Common h g) (hp : ∀ x ∈ h, ∀ y ∈ h, g x ≠ g y → 0 < depth (g x) (g y)) :
    ∃ x ∈ h, ∃ q, 0 < q ∧ (∀ y ∈ h, depth (g x) (g y) ≤ q) ∧
      (h.map fun y => residue q (g x) (g y)).sum ≠ 0 := by
  obtain ⟨xs,hx⟩ := M3.listing h rfl
  have mem (i) : xs i ∈ h := by rw [← hx]; exact Multiset.mem_map_of_mem _ (by simp)
  have cov (x) (h₁ : x ∈ h) : ∃ i, xs i = x := by
    rw [← hx] at h₁
    obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp h₁
    exact ⟨i,hi⟩
  unfold M3.Common at hv
  push Not at hv
  obtain ⟨x,h₁,y,h₂,he⟩ := hv
  obtain ⟨i,rfl⟩ := cov x h₁
  obtain ⟨j,rfl⟩ := cov y h₂
  let d (t : Fin h.card × Fin h.card) := depth (g (xs t.1)) (g (xs t.2))
  obtain ⟨t,_,ht⟩ := exists_max_image univ d ⟨(i,j),mem_univ _⟩
  have hq := (hp _ h₁ _ h₂ he).trans_le (ht (i,j) (mem_univ _))
  obtain ⟨z,hz⟩ := nonzero_residue hq (fun u => g (xs u)) ⟨t.1,t.2,rfl⟩
  refine ⟨xs z,mem z,d t,hq,?_,?_⟩
  · intro y hy
    obtain ⟨v,rfl⟩ := cov y hy
    exact ht (z,v) (mem_univ _)
  rw [M3.list_sum hx]; exact hz

end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Pole ===
section
/-! A divided-difference pole test for interclass contacts of varying
orders. Multiplication by tᵠ lets the leading coefficient of the
tangent read exactly the reciprocal sum at the maximal contact q. -/
namespace StanleyM3.Disjoint
open Polynomial Finset HighCol
open scoped Classical
variable {K : Type} [Field K] {ι : Type}
variable {f : ι → R[X]} {g : ι → K[X]} {l h t : Multiset ι} {x y z : ι}
variable {F G : K[X]} {D : R[X]} {n j w q : ℕ} {a b : K} {π : R →+* K[X]}

theorem face_at (h : Face π D G) (hg : G ≠ 0) :
    At D G.natTrailingDegree D.trailingCoeff := by
  rw [← (h.other hg).2.1]; exact at_order _

theorem face_ne (h : Face π D G) (hg : G ≠ 0) : D.trailingCoeff ≠ 0 := by
  intro he
  have hv := (h.other hg).2.2.coeff
  rw [he,map_zero,coeff_zero] at hv
  exact trailingCoeff_ne_zero.mpr hg hv.symm

theorem at_power (h : n ≤ q) :
    At ((X:R[X])^q) n (if n=q then 1 else 0) :=
  ⟨pow_dvd_pow _ h,coeff_X_pow _ _⟩

theorem flag_proj (π : R →+* K[X]) (n q : ℕ) :
    π (if n=q then (1:R) else 0) = C (if n=q then (1:K) else 0) := by
  split <;> simp

theorem Lead.flag (hb : Lead (π D.trailingCoeff) n b) (k q : ℕ) :
    Lead (X * (π ((if k=q then (1:R) else 0) * D.trailingCoeff))) (n+1)
      ((if k=q then 1 else 0)*b) := by
  rw [map_mul,flag_proj]
  apply Lead.shift
  refine ⟨dvd_mul_of_dvd_right hb.dvd _,?_⟩
  rw [coeff_C_mul,hb.coeff]

def rhoSum (g : ι → K[X]) (q : ℕ) (x : ι) (t : Multiset ι) :=
  (t.map fun y => residue q (g x) (g y)).sum

theorem outside (hx : ∀ y ∈ t, Face π (f y-f x) (g y-g x))
    (hz : ∀ y ∈ t, Face π (f y-f z) (g y-g z)) (he : g z = g x)
    (ht : ∀ y ∈ t, g y ≠ g x) (hq : ∀ y ∈ t, depth (g x) (g y) ≤ q) :
    ∃ n P D, P ≠ 0 ∧
      (cross f t x).natTrailingDegree = n ∧ (cross f t z).natTrailingDegree = n ∧
      Lead (π (cross f t x).trailingCoeff) t.card P ∧
      Lead (π (cross f t z).trailingCoeff) t.card P ∧
      At (X^q * tangent f t x z) n D ∧ Lead (X * π D) t.card (P * rhoSum g q x t) := by
  induction t using Multiset.induction_on with
  | empty =>
    refine ⟨0,1,0,one_ne_zero,?_⟩
    simp only [cross,tangent,factors,Multiset.map_zero,Multiset.prod_zero,Multiset.card_zero,
      diff_one,mul_zero,natTrailingDegree_one,trailingCoeff_eq_coeff_zero
      (show (1 : R[X]).coeff 0 ≠ 0 by simp),coeff_one,map_zero,
      rhoSum,Multiset.sum_zero]
    exact ⟨trivial,trivial,⟨by simp,by simp⟩,⟨by simp,by simp⟩,⟨by simp,by simp⟩,⟨by simp,by simp⟩⟩
  | @cons y t ih =>
    obtain ⟨n,P,D,hP,h1,h2,h3,h4,h5,h6⟩ := ih
      (fun _ h => hx _ (Multiset.mem_cons_of_mem h))
      (fun _ h => hz _ (Multiset.mem_cons_of_mem h))
      (fun _ h => ht _ (Multiset.mem_cons_of_mem h))
      (fun _ h => hq _ (Multiset.mem_cons_of_mem h))
    have hy := Multiset.mem_cons_self y t
    have ha := hx _ hy
    have hb := hz _ hy
    rw [he] at hb
    let k := depth (g x) (g y)
    let v := (g y-g x).trailingCoeff
    have hv : g y-g x ≠ 0 := sub_ne_zero.mpr (ht _ hy)
    have hv' : v ≠ 0 := trailingCoeff_ne_zero.mpr hv
    have hk := hq y hy
    have hx' := face_at ha hv
    have hz' := face_at hb hv
    have hx'' := at_order (cross f t x)
    have hz'' := at_order (cross f t z)
    rw [h1] at hx''
    rw [h2] at hz''
    have hn1 : (cross f t x).trailingCoeff ≠ 0 := by
      intro e; have hh := h3.coeff; rw [e,map_zero,coeff_zero] at hh; exact hP hh.symm
    have hn2 : (cross f t z).trailingCoeff ≠ 0 := by
      intro e; have hh := h4.coeff; rw [e,map_zero,coeff_zero] at hh; exact hP hh.symm
    let W := (f y-f x).trailingCoeff * D +
      (if k=q then (1:R) else 0) * (cross f t z).trailingCoeff
    refine ⟨k+n,v*P,W,mul_ne_zero hv' hP,?_,?_,?_,?_,?_,?_⟩
    · rw [cross_cons]
      exact (hx'.mul hx'').order (mul_ne_zero (face_ne ha hv) hn1)
    · rw [cross_cons]
      exact (hz'.mul hz'').order (mul_ne_zero (face_ne hb hv) hn2)
    · rw [cross_cons,trailingCoeff_mul,map_mul,Multiset.card_cons,Nat.add_comm]
      exact (ha.other hv).2.2.mul h3
    · rw [cross_cons,trailingCoeff_mul,map_mul,Multiset.card_cons,Nat.add_comm]
      exact (hb.other hv).2.2.mul h4
    · rw [tangent_cons,mul_add,mul_left_comm]
      exact (hx'.mul h5).add ((at_power hk).mul hz'')
    unfold W
    rw [map_add,mul_add,map_mul,mul_left_comm,Multiset.card_cons,rhoSum,Multiset.map_cons,
      Multiset.sum_cons]
    have hh := (ha.other hv).2.2.mul h6
    rw [Nat.add_comm] at hh
    have hi := hh.add (h4.flag k q)
    convert hi using 1
    change v * P * ((if k=q then v⁻¹ else 0) + rhoSum g q x t) =
      v * (P * rhoSum g q x t) + (if k=q then 1 else 0)*P
    split
    · rw [mul_add,mul_comm v P,mul_assoc P,mul_inv_cancel₀ hv']; ring
    ring


theorem inside_regular (hx : ∀ y ∈ t, Face π (f y-f x) (g y-g x))
    (ht : ∀ y ∈ t, g y = g x) : (π (cross f t x).trailingCoeff).coeff 0 ≠ 0 := by
  induction t using Multiset.induction_on with
  | empty => simp [cross,trailingCoeff_eq_coeff_zero (show (1:R[X]).coeff 0 ≠ 0 by simp)]
  | @cons y t ih =>
    rw [cross_cons,trailingCoeff_mul,map_mul,Obstruction.mul_0]
    exact mul_ne_zero ((hx _ (Multiset.mem_cons_self ..)).same (sub_eq_zero.mpr
      (ht _ (Multiset.mem_cons_self ..)))) (ih
        (fun _ h => hx _ (Multiset.mem_cons_of_mem h)) (fun _ h => ht _ (Multiset.mem_cons_of_mem h)))

theorem coeff_factor {A B U V : R[X]} {c d b : R} (hc : At A n c) (hn : c ≠ 0)
    (hd : At U n d) (hb : At B j b) (hq : 0 < q)
    (hz : X^(n+j+q) ∣ A*V + U*B) : c ∣ d*b := by
  have ht := hd.mul hb
  have hv : X^(n+j) ∣ A*V := (dvd_add_left ht.dvd).mp (mono_dvd hz (by omega))
  have he := X_pow_dvd_iff.mp hz (n+j) (by omega)
  rw [coeff_add,ht.coeff] at he
  have h : c ∣ (A*V).coeff (n+j) + d*b := he.symm ▸ (dvd_zero c)
  exact (dvd_add_right (hc.factor_dvd hn hv)).mp h

theorem projected_pole {A B D : R} {a b : K} (hr : a ≠ 0)
    (ha : Lead (π A) n a) (hb : (π B).coeff 0 ≠ 0)
    (hd : Lead (X*π D) n (a*b)) (hh : A ∣ D*B) : b = 0 := by
  have he : X^(n+1) ∣ X*π D * π B := by
    rw [mul_assoc,← map_mul,pow_succ']
    exact mul_dvd_mul (dvd_refl _) (dvd_trans ha.dvd (map_dvd π hh))
  have hz := X_pow_dvd_iff.mp he n (by omega)
  rw [edge _ _ hd.dvd,hd.coeff] at hz
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hb)).resolve_left hr

theorem Faces.no_repeat (d : Faces π f g l h) (p : Rows f l h w)
    (hl : l = x ::ₘ z ::ₘ t) (he : g z = g x)
    (hq : 0 < q) (hmax : ∀ y ∈ h, depth (g x) (g y) ≤ q) :
    rhoSum g q x h = 0 := by
  let U := h.filter (fun y => g y ≠ g x)
  let V := h.filter (fun y => ¬g y ≠ g x)
  have hh : h = U+V := (Multiset.filter_add_not _ h).symm
  have hx : x ∈ l := by rw [hl]; simp
  have hz : z ∈ l := by rw [hl]; simp
  have hu (y) (hy : y ∈ U) : y ∈ h := (Multiset.mem_filter.mp hy).1
  have hv (y) (hy : y ∈ V) : g y = g x := not_not.mp (Multiset.mem_filter.mp hy).2
  obtain ⟨n,P,D,hP,h₁,h₂,h₃,h₄,h₅,h₆⟩ := outside
    (fun y hy => d x hx y (hu y hy)) (fun y hy => d z hz y (hu y hy)) he
    (fun _ hy => (Multiset.mem_filter.mp hy).2) (fun y hy => hmax _ (hu y hy))
  have hr := inside_regular (t := V) (fun y hy => d z hz y (Multiset.mem_filter.mp hy).1)
    (fun y hy => (hv _ hy).trans he.symm)
  have hf := p.order z hz
  have hn := p.nonzero z hz
  rw [hh,cross_add] at hf hn
  rw [natTrailingDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),h₂] at hf
  have ht : X^(w+q) ∣ X^q * tangent f h x z := by
    rw [Nat.add_comm,pow_add]
    exact mul_dvd_mul (dvd_refl _) (p.divided _ _ _ hl)
  rw [hh,tangent_add,mul_add,mul_left_comm,← mul_assoc (X^q),← hf] at ht
  have hA := at_order (cross f U x)
  rw [h₁] at hA
  have hn' : (cross f U x).trailingCoeff ≠ 0 := by
    intro e
    have hu := h₃.coeff
    rw [e,map_zero,coeff_zero] at hu
    exact hP hu.symm
  have hB := coeff_factor hA hn' h₅ (at_order _) hq ht
  have hC := projected_pole hP h₃ hr h₆ hB
  rw [hh,rhoSum,Multiset.map_add,Multiset.sum_add]
  have hD : (V.map fun y => residue q (g x) (g y)).sum = 0 := by
    apply Multiset.sum_eq_zero
    intro v hv'
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hv'
    rw [hv _ hy,residue,same_depth,ite_eq_right hq.ne]
  rw [hD,add_zero]
  exact hC



section Matching
variable [CharZero K] {l h : Multiset RTree} {f : RTree → R[X]} {g : RTree → K[X]}
    {x y : RTree}

theorem Faces.simple (d : Faces π f g l h) (p : Rows f l h w) (p' : Rows f h l w)
    (hx : x ∈ l) (hy : y ∈ h) (he : g x = g y) (hv : ¬ M3.Common (l+h) g) :
    (l.map g).Nodup := by
  have hl := d.cover p hx hy he
  have hr := d.swap.cover p' hy hx he.symm
  have hall (z) (hz : z ∈ l+h) : g z ∈ h.map g :=
    (Multiset.mem_add.mp hz).elim (fun h => hl (Multiset.mem_map_of_mem _ h))
      (fun h => Multiset.mem_map_of_mem _ h)
  have hv' : ¬ M3.Common h g := by
    intro hn
    apply hv
    intro z hz z' hz'
    obtain ⟨s,hs,hs'⟩ := Multiset.mem_map.mp (hall _ hz)
    obtain ⟨t,ht,ht'⟩ := Multiset.mem_map.mp (hall _ hz')
    exact hs'.symm.trans ((hn _ hs _ ht).trans ht')
  have hp (s) (hs : s ∈ h) (t) (ht : t ∈ h) (hne : g s ≠ g t) : 0 < depth (g s) (g t) := by
    obtain ⟨u,hu,hu'⟩ := Multiset.mem_map.mp (hr (Multiset.mem_map_of_mem g hs))
    rw [← hu'] at hne ⊢
    exact ((d _ hu _ ht).other (sub_ne_zero.mpr (Ne.symm hne))).1
  obtain ⟨b,hb,q,hq,hmax,hne⟩ := maximum_row g hv' hp
  have hs : (l.map g).count (g b) ≤ 1 := by
    by_contra! hh
    rw [Multiset.count_map] at hh
    let S := l.filter (fun x => g b = g x)
    have ht : 1 < S.card := hh
    obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < S.card)
    obtain ⟨t,h₁⟩ := Multiset.exists_cons_of_mem hx
    rw [h₁,Multiset.card_cons] at ht
    obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < t.card)
    obtain ⟨u,h₂⟩ := Multiset.exists_cons_of_mem hz
    have hx' : g b = g x := (Multiset.mem_filter.mp hx).2
    have hz' : g b = g z :=
      (Multiset.mem_filter.mp (show z ∈ S by rw [h₁]; exact Multiset.mem_cons_of_mem hz)).2
    have he' : l = x ::ₘ z ::ₘ (u + l.filter (fun y => ¬g b = g y)) := by
      calc
        l = S + l.filter (fun y => ¬g b = g y) := (Multiset.filter_add_not _ _).symm
        _ = _ := by rw [h₁,h₂,Multiset.cons_add,Multiset.cons_add]
    apply hne
    rw [hx']
    exact d.no_repeat p he' (hz'.symm.trans hx') hq
      (fun y hy => by rw [← hx']; exact hmax y hy)
  apply Multiset.nodup_iff_count_le_one.mpr
  intro c
  by_cases hc : c ∈ l.map g
  · obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp (hl hc)
    rw [d.swap.counts p' hu hb]
    exact hs
  rw [Multiset.count_eq_zero.mpr hc]
  exact Nat.zero_le _

theorem Faces.matching (d : Faces π f g l h) (p : Rows f l h w) (p' : Rows f h l w)
    (hx : x ∈ l) (hy : y ∈ h) (he : g x = g y) (hv : ¬ M3.Common (l+h) g) :
    l.map g = h.map g ∧ (l.map g).Nodup := by
  have hl := d.simple p p' hx hy he hv
  have hr := d.swap.simple p' p hy hx he.symm (by rw [add_comm]; exact hv)
  refine ⟨Multiset.ext.mpr ?_,hl⟩
  intro c
  by_cases hc : c ∈ l.map g
  · exact (Multiset.count_eq_one_of_mem hl hc).trans
      (Multiset.count_eq_one_of_mem hr (d.cover p hx hy he hc)).symm
  exact (Multiset.count_eq_zero.mpr hc).trans
    (Multiset.count_eq_zero.mpr (fun hv => hc (d.swap.cover p' hy hx he.symm hv))).symm

end Matching


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.ResidueBlock ===
section
/-! Reduction modulo one residue block. Before the first difference,
the two block products agree separately. At the first difference only
the block's own variation survives modulo the root power. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
variable {U : Fin m → V} {a b c : ℚ} {F G : Form} {s t : List Form}
open Polynomial
variable {K : Type} [CommRing K]
variable {f g : Fin m → K[X]} {I : Finset (Fin m)} {N t l : ℕ}
variable {P Q P' Q' : K[X][X]}

theorem group_slice (hp : ∀ j < t, slice (P-P') j = 0)
    (hq : ∀ j < t, slice (Q-Q') j = 0) :
    slice (P*Q-P'*Q') t =
      slice (P-P') t * slice Q 0 + slice (Q-Q') t * slice P' 0 := by
  rw [show P*Q-P'*Q' = (P-P')*Q+(Q-Q')*P' by ring,
    show ∀ A B : K[X][X], slice (A+B) t = slice A t+slice B t from fun _ _ => by
      rw [slice,map_add,coeff_add]; rfl,
    slice_mul hp,slice_mul hq]

theorem group_close [IsDomain K] (hq : (slice Q 0).coeff 0 ≠ 0)
    (hp : slice P' 0 = X^n) (hd : ∀ j, (slice (P-P') j).natDegree < n)
    (he : ∀ j < t, slice (P*Q-P'*Q') j = 0) :
    ∀ j < t, slice (P-P') j = 0 ∧ slice (Q-Q') j = 0 := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hh := he _ hj
    rw [group_slice (fun i hi => (ih _ hi (hi.trans hj)).1)
      (fun i hi => (ih _ hi (hi.trans hj)).2),hp] at hh
    have ht : Close n (slice Q 0 * slice (P-P') j) (slice Q 0 * 0) := by
      rw [Close,mul_zero,sub_zero,mul_comm,eq_neg_of_add_eq_zero_left hh,dvd_neg]
      exact dvd_mul_left _ _
    have hz : slice (P-P') j = 0 := by
      have hu := ht.cancel hq
      rw [Close,sub_zero] at hu
      by_contra hn
      have hc := natDegree_le_of_dvd hu hn
      rw [natDegree_X_pow] at hc
      exact (hd _).not_ge hc
    rw [hz,zero_mul,zero_add] at hh
    exact ⟨hz,(mul_eq_zero.mp hh).resolve_right (pow_ne_zero _ X_ne_zero)⟩

theorem group_at [IsDomain K] (hq : (slice Q 0).coeff 0 ≠ 0)
    (hp : slice P' 0 = X^n) (hd : ∀ j, (slice (P-P') j).natDegree < n)
    (he : ∀ j < t, slice (P*Q-P'*Q') j = 0) :
    Close n (slice (P-P') t * slice Q 0) (slice (P*Q-P'*Q') t) := by
  have hh := group_close hq hp hd he
  rw [group_slice (fun j hj => (hh _ hj).1) (fun j hj => (hh _ hj).2),hp]
  exact (Close.plus (dvd_mul_left _ _) _).symm

theorem block_division (f : Fin m → K[X]) (I : Finset (Fin m)) :
    block f I * block f (univ \ I) = block f univ := by
  rw [mul_comm,block,block,block,prod_sdiff (subset_univ _)]

theorem block_reduced [IsDomain K] (h : Positive N f g) (ht : t < N)
    (hd : X^t ∣ row f g i) (hI : 0 < I.card)
    (hg : ∀ j ∈ I, (g j).coeff 0=0)
    (hf : ∀ j ∉ I, (f j).coeff 0 ≠ 0) :
    ∃ H : K[X], Close I.card
      (H * ∏ j ∈ univ \ I, (X-C ((f j).coeff 0))) (C (-(row f g i).coeff t)) := by
  have h₁ : (slice (block f (univ \ I)) 0).coeff 0 ≠ 0 := by
    rw [slice_block,coeff_zero_eq_eval_zero,eval_prod]
    refine prod_ne_zero_iff.mpr fun j hj => ?_
    rw [eval_sub,eval_X,eval_C,zero_sub,neg_ne_zero]
    exact hf _ (mem_sdiff.mp hj).2
  have h₂ : slice (block g I) 0 = X^I.card := by
    rw [slice_block,prod_congr rfl (g := fun _ => X)
      (fun j hj => by rw [hg j hj,map_zero,sub_zero]),prod_const]
  have he : ∀ j<t, slice (block f I * block f (univ \ I) -
      block g I * block g (univ \ I)) j = 0 := by
    intro j hj
    rw [block_division,block_division,slice_positive h i (hj.trans ht),
      X_pow_dvd_iff.mp hd _ hj,neg_zero,map_zero]
  have hh := group_at h₁ h₂ (slice_deg f g hI) he
  rw [block_division,block_division,slice_positive h i ht,slice_block] at hh
  exact ⟨_,hh⟩

end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Path2 ===
section
/-! Finite plane trajectories and their rational projections. The
cost variable is outermost, while an independent variable separates
plane directions in each coefficient. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
open Polynomial
abbrev Path2 := ℚ[X] × ℚ[X]
variable {A₀ B₀ : Fin m → Path2} {x₀ y₀ : Path2}
variable {N t l : ℕ} {δ : Fin m → Fin m → ℕ}

def coord (x : Path2) (j : ℕ) : V := ((x.1).coeff j,(x.2).coeff j)
def ground (A : Fin m → Path2) (i : Fin m) := coord (A i) 0

def diff (A B : Fin m → Path2) (δ : Fin m → Fin m → ℕ) (i j : Fin m) :=
  coord (B j) (δ i j) - coord (A i) (δ i j)

def Near (n : ℕ) (x y : Path2) := ∀ i<n, coord x i = coord y i

structure Contact (n : ℕ) (x y : Path2) : Prop where
  low : Near n x y
  hit : coord x n ≠ coord y n

theorem Contact.zero (h : Contact n x₀ y₀) :
    n=0 ↔ coord x₀ 0 ≠ coord y₀ 0 := by
  constructor
  · rintro rfl;exact h.hit
  intro hh
  exact Nat.eq_zero_of_not_pos (fun hp => hh (h.low 0 hp))

theorem Near.pair (h : Near n x₀ y₀) : Close n x₀.1 y₀.1 ∧ Close n x₀.2 y₀.2 :=
  ⟨Close.of_coeff (fun i hi => congrArg Prod.fst (h i hi)),
    Close.of_coeff (fun i hi => congrArg Prod.snd (h i hi))⟩

theorem coord_add (x y : Path2) (i : ℕ) : coord (x+y) i = coord x i + coord y i := by
  simp [coord]

theorem coord_sub (x y : Path2) (i : ℕ) : coord (x-y) i = coord x i - coord y i := by
  simp [coord]

def proj (d u : V) : ℚ[X] := C (det d u)+C (dot d u)*X
def view (x d : V) (z : Path2) : Series :=
  C (proj d x) - C (proj d (1,0)) * z.1.map C - C (proj d (0,1)) * z.2.map C

theorem proj_sub (d u v : V) : proj d (u-v) = proj d u - proj d v := by
  rw [proj,proj,proj,det_sub,dot_sub,map_sub,map_sub];ring

theorem proj_neg (d u : V) : proj d (-u) = -proj d u := by
  rw [← zero_sub u,proj_sub];simp [proj]

theorem proj_split (d u : V) :
    proj d u = proj d (1,0)*C u.1 + proj d (0,1)*C u.2 := by
  simp [proj,det,dot]
  ring

theorem proj_ne (hd : d ≠ 0) (hv : v ≠ 0) : proj d v ≠ 0 := by
  intro hh
  have he := congrArg (eval 0) hh
  simp [proj] at he
  have he' := congrArg (eval 1) hh
  simp [proj,he] at he'
  exact dot_nonzero hd hv he he'

theorem proj_injective (hd : d ≠ 0) : Function.Injective (proj d) := by
  intro u v he
  by_contra hn
  exact proj_ne hd (sub_ne_zero.mpr hn) (by rw [proj_sub,he,sub_self])

theorem proj_zero (d : V) : proj d 0 = 0 := by simp [proj]

theorem view_zero (x d : V) (z : Path2) :
    (view x d z).coeff 0 = proj d (x-coord z 0) := by
  rw [view,coeff_sub,coeff_sub,coeff_C_zero,coeff_C_mul,coeff_C_mul,
    coeff_map,coeff_map,proj_sub,proj_split d (coord _ _),← sub_add_eq_sub_sub]
  rfl

theorem view_sub (x d : V) (u v : Path2) (n : ℕ) :
    (view x d u-view x d v).coeff n = proj d (coord v n - coord u n) := by
  rw [view,view,coeff_sub,coeff_sub,coeff_sub,coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,
    coeff_C_mul,coeff_C_mul,coeff_map,coeff_map,coeff_map,coeff_map,proj_sub,
    proj_split d (coord v n),proj_split d (coord u n)]
  simp only [coord];ring

theorem view_low (h : Near n x₀ y₀) (x d : V) :
    X^n ∣ view x d x₀ - view x d y₀ := by
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  rw [view_sub,h _ hi,sub_self,proj_zero]

def axisEval (L : Series × Series × Series) (z : Path2) :=
  L.1 * (z.1.map C) + L.2.1 * (z.2.map C) + L.2.2

def Energy (N : ℕ) (A B : Fin m → Path2) :=
  ∀ L, SumClose N (axisEval L ∘ A) (axisEval L ∘ B)

theorem Energy.projection (h : Energy N A₀ B₀) (x d : V) :
    Positive N (view x d ∘ A₀) (view x d ∘ B₀) := by
  have he : view x d = axisEval (-C (proj d (1,0)),-C (proj d (0,1)),C (proj d x)) := by
    funext z
    simp only [view,axisEval];ring
  rw [he];exact (h _).positive

def prodForm (s : List Form) (z : Path2) :=
  (s.map (fun F => C F.dir.1 * z.2 - C F.dir.2 * z.1 + C F.offset)).prod

def Trials (N : ℕ) (A B : Fin m → Path2) :=
  ∀ s : List Form, s.length < m → Close N (∑ i, prodForm s (A i)) (∑ i, prodForm s (B i))

structure Frame (m : ℕ) (N l : ℕ) (A B : Fin m → Path2) (δ : Fin m → Fin m → ℕ) : Prop where
  size : 4 ≤ m
  wide : Wide (ground A) (ground B)
  hit : ∀ i j, Contact (δ i j) (A i) (B j)
  budget : l < N
  total : ∃ i, ∑ j, δ i j = l
  power : Energy N A B
  test : Trials N A B

end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Peaks ===
section
/-! The first nonzero projected product, with exact contact cost.
A second use of the same coefficient calculation counts parallel
directions in its leading form. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
open Polynomial
variable {A₀ B₀ : Fin m → Path2} {x₀ y₀ : Path2}
variable {N t l : ℕ} {δ : Fin m → Fin m → ℕ}
variable {K : Type} [CommRing K] [IsDomain K] {F G : K[X]} {a b : K}

structure Peak (F : K[X]) (n : ℕ) (a : K) : Prop where
  dvd : X^n ∣ F
  coeff : F.coeff n = a
  ne : a ≠ 0

omit [IsDomain K] in
theorem Peak.neg (h : Peak F n a) : Peak (-F) n (-a) :=
  ⟨dvd_neg.mpr h.dvd,by rw [coeff_neg,h.coeff],neg_ne_zero.mpr h.ne⟩

theorem Peak.mul (h : Peak F n a) (g : Peak G t b) :
    Peak (F*G) (n+t) (a*b) := by
  refine ⟨by rw [pow_add];exact mul_dvd_mul h.dvd g.dvd,?_,mul_ne_zero h.ne g.ne⟩
  obtain ⟨A,hA⟩ := h.dvd
  obtain ⟨B,hB⟩ := g.dvd
  rw [← h.coeff,← g.coeff,hA,hB,mul_mul_mul_comm,← pow_add,coeff_X_pow_mul',
    coeff_X_pow_mul',coeff_X_pow_mul',ite_eq_left le_rfl,ite_eq_left le_rfl,ite_eq_left le_rfl,
    Nat.sub_self,Nat.sub_self,Nat.sub_self,Obstruction.mul_0]

theorem Peak.prod {F : Fin m → K[X]} {n : Fin m → ℕ} {a : Fin m → K}
    (I : Finset (Fin m)) (h : ∀ i ∈ I, Peak (F i) (n i) (a i)) :
    Peak (∏ i ∈ I, F i) (∑ i ∈ I, n i) (∏ i ∈ I, a i) := by
  induction I using Finset.induction_on with
  | empty => simp; exact ⟨by simp,by simp,one_ne_zero⟩
  | @insert i I hi ih =>
    rw [prod_insert hi,sum_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun _ hj => h _ (mem_insert_of_mem hj))

omit [IsDomain K] in
theorem Peak.low (h : Peak F n a) (ht : t<n) : F.coeff t=0 :=
  X_pow_dvd_iff.mp h.dvd _ ht

omit [IsDomain K] in
theorem Peak.agree (h : Peak F n a) (g : Peak G t b) (hc : Close N F G) (hn : n<N) :
    t=n ∧ b=a := by
  have he : t=n := by
    rcases lt_trichotomy t n with ht|ht|ht
    · exact (g.ne (by rw [← g.coeff,← hc.coeff (ht.trans hn),h.low ht])).elim
    · exact ht
    exact (h.ne (by rw [← h.coeff,hc.coeff hn,g.low ht])).elim
  subst t
  rw [← g.coeff,← h.coeff,hc.coeff hn]
  exact ⟨rfl,rfl⟩

omit [IsDomain K] in
theorem Peak.index (h : Peak F n a) : F.natTrailingDegree=n := by
  have hn : F ≠ 0 := by intro hh; exact h.ne (by rw [← h.coeff,hh,coeff_zero])
  refine le_antisymm (natTrailingDegree_le_of_ne_zero (h.coeff.trans_ne h.ne)) ?_
  exact le_of_not_gt fun he => trailingCoeff_ne_zero.mpr hn (h.low he)

theorem projected_peak (h : Contact n x₀ y₀) (x : V) (hd : d ≠ 0) :
    Peak (view x d x₀ - view x d y₀) n (proj d (coord y₀ n - coord x₀ n)) :=
  ⟨view_low h.low x d,view_sub ..,proj_ne hd (sub_ne_zero.mpr h.hit.symm)⟩

theorem projected_order (hd : d ≠ 0) (hv : v ≠ 0) :
    ∃ a, Peak (proj d v) (if det d v=0 then 1 else 0) a := by
  by_cases h : det d v=0
  · rw [ite_eq_left h,proj,h,map_zero,zero_add]
    exact ⟨dot d v,by rw [pow_one]; exact dvd_mul_left _ _,by simp,dot_nonzero hd hv h⟩
  rw [ite_eq_right h]
  exact ⟨det d v,by simp,by simp [proj],h⟩

theorem order_count (hd : d ≠ 0) (hn : ∀ i, A i ≠ 0) :
    (∏ i, proj d (A i)).natTrailingDegree = count d A := by
  choose a h using fun i => projected_order hd (hn i)
  have hh := (Peak.prod univ (fun i _ => h i)).index
  rwa [← sum_filter,sum_const,smul_eq_mul,mul_one] at hh

theorem order_reverse (hd : d ≠ 0) (hn : ∀ i, A i ≠ 0) :
    (∏ i, -proj d (A i)).natTrailingDegree = count d A := by
  choose a h using fun i => projected_order hd (hn i)
  have hh := (Peak.prod univ (fun i _ => (h i).neg)).index
  rwa [← sum_filter,sum_const,smul_eq_mul,mul_one] at hh


namespace Frame
variable (g : Frame m N l A₀ B₀ δ)
include g

theorem nonzero (i j : Fin m) : diff A₀ B₀ δ i j ≠ 0 :=
  sub_ne_zero.mpr (g.hit _ _).hit.symm

theorem peak_row (x : V) (hd : d ≠ 0) (i : Fin m) :
    Peak (row (view x d ∘ A₀) (view x d ∘ B₀) i)
      (∑ j, δ i j) (∏ j, proj d (diff A₀ B₀ δ i j)) :=
  Peak.prod univ (fun j _ => projected_peak (g.hit i j) x hd)

theorem peak_col (x : V) (hd : d ≠ 0) (j : Fin m) :
    Peak (col (view x d ∘ A₀) (view x d ∘ B₀) j)
      (∑ i, δ i j) (∏ i, -proj d (diff A₀ B₀ δ i j)) := by
  apply Peak.prod
  intro i _
  rw [Function.comp_apply,Function.comp_apply,← neg_sub]
  exact (projected_peak (g.hit i j) x hd).neg

theorem row_sum (i : Fin m) : ∑ j, δ i j = l := by
  obtain ⟨k,hk⟩ := g.total
  have hd : (1,0) ≠ (0 : V) := by simp
  have h := (g.peak_row 0 hd k).agree (g.peak_row 0 hd i)
    ((g.power.projection 0 _).rows k i) (hk.trans_lt g.budget)
  exact h.1.trans hk

theorem col_sum (j : Fin m) : ∑ i, δ i j = l := by
  obtain ⟨k,hk⟩ := g.total
  have hd : (1,0) ≠ (0 : V) := by simp
  have h := (g.peak_row 0 hd k).neg.agree (g.peak_col 0 hd j)
    ((g.power.projection 0 _).cols k j) (hk.trans_lt g.budget)
  exact h.1.trans hk

theorem deck : Deck (ground A₀) (ground B₀) (diff A₀ B₀ δ) := by
  refine ⟨g.size,g.wide,g.nonzero,fun i j h => ?_,?_,?_⟩
  · rw [diff,((g.hit i j).zero).mpr h]; rfl
  · intro d hd i j
    have hh := (g.peak_row 0 hd i).agree (g.peak_row 0 hd j)
      ((g.power.projection 0 _).rows i j) ((g.row_sum i).trans_lt g.budget)
    rw [← order_count hd (g.nonzero i),← order_count hd (g.nonzero j),hh.2]
  intro d hd i j
  have hh := (g.peak_row 0 hd i).neg.agree (g.peak_col 0 hd j)
    ((g.power.projection 0 _).cols i j) ((g.row_sum i).trans_lt g.budget)
  rw [← order_count hd (g.nonzero i),← order_reverse hd (fun z => g.nonzero z j),hh.2,
    natTrailingDegree_neg]

end Frame

end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.PoleOrder ===
section
/-! Each line through distinct matched nodes contributes at least
the total number of its entries minus one to the leading product. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
open Polynomial
variable {A₀ B₀ : Fin m → Path2} {x₀ y₀ : Path2}
variable {N t l : ℕ} {δ : Fin m → Fin m → ℕ}

theorem endpoint (hd : d ≠ 0) (hne : A i ≠ A j) (he : det d (A j-A i)=0) :
    ∃ x, ∃ I : Finset (Fin m), (∀ k, k ∈ I ↔ A k=x) ∧
      I ⊆ fiber A (A i) d ∧ 0 < I.card ∧ (fiber A (A i) d \ I).Nonempty ∧
      ∀ k ∈ fiber A (A i) d \ I, det d (A k-x)=0 ∧ 0 < dot d (A k-x) := by
  let T := fiber A (A i) d
  have hi : i ∈ T := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hj : j ∈ T := mem_filter.mpr ⟨mem_univ _,by rwa [det_sub,sub_eq_zero] at he⟩
  obtain ⟨k,hk,hmin⟩ := exists_min_image T (fun k => dot d (A k)) ⟨i,hi⟩
  let I := univ.filter (fun u => A u = A k)
  have hh (u) : u ∈ I ↔ A u=A k := by simp [I]
  refine ⟨A k,I,hh,?_,card_pos.mpr ⟨k,(hh k).mpr rfl⟩,?_,?_⟩
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _,((congrArg _ ((hh _).mp hs)).trans (mem_filter.mp hk).2)⟩
  · by_cases hv : A i = A k
    · exact ⟨j,mem_sdiff.mpr ⟨hj,fun h => hne (hv.trans ((hh _).mp h).symm)⟩⟩
    exact ⟨i,mem_sdiff.mpr ⟨hi,mt (hh _).mp hv⟩⟩
  intro u hu
  have hv := (mem_sdiff.mp hu).1
  have hw := (mem_filter.mp hv).2.trans (mem_filter.mp hk).2.symm
  rw [det_sub,dot_sub,sub_eq_zero]
  exact ⟨hw,sub_pos.mpr ((hmin _ hv).lt_of_ne
    (fun h => (mem_sdiff.mp hu).2 ((hh _).mpr (axes hd hw h.symm))))⟩

theorem line_fact {T I : Finset (Fin m)} (hi : I ⊆ T)
    {f : Fin m → ℚ[X]} (he : ∀ j ∈ T \ I, det d (A j-x) = 0)
    (hf : ∀ j, f j = proj d (x-A j)) :
    ∏ j ∈ univ \ I, (X-C (f j)) =
      (∏ j ∈ univ \ T, (X-C (f j))) *
      ∏ j ∈ T \ I, alongLine (fun i => dot d (A i-x)) j := by
  have hh : T \ I ⊆ univ \ I := by
    intro j hj
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hj).2⟩
  have hs : (univ \ I) \ (T \ I) = univ \ T := by
    ext i
    simp only [mem_sdiff,mem_univ,true_and]
    exact ⟨fun h ht => h.2 ⟨ht,h.1⟩,fun h => ⟨mt (@hi i) h,fun ht => h ht.1⟩⟩
  rw [← prod_sdiff hh,hs]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [hf,show x - A i = -(A i-x) from (neg_sub ..).symm,proj_neg,proj,he i hi,map_zero,zero_add,map_neg,alongLine]
  ring

namespace Frame
variable (g : Frame m N l A₀ B₀ δ)
include g

theorem pole (hmatch : ground B₀ = ground A₀) : Pole (ground A₀) (diff A₀ B₀ δ) := by
  intro d hd i j hne he
  obtain ⟨x,I,hI,hsub,hpos,hne',hmin⟩ := endpoint hd hne he
  let f := view x d ∘ A₀
  let g' := view x d ∘ B₀
  have hf (j) : (f j).coeff 0 = proj d (x-ground A₀ j) := view_zero ..
  have hg (j) (hj : j ∈ I) : (g' j).coeff 0=0 := by
    rw [show (g' j).coeff 0 = proj d (x-ground B₀ j) from view_zero ..,hmatch,
      (hI j).mp hj,sub_self,proj_zero]
  have hn (j) (hj : j ∉ I) : (f j).coeff 0 ≠ 0 := by
    rw [hf]
    exact proj_ne hd (sub_ne_zero.mpr (fun h => hj ((hI j).mpr h.symm)))
  have hp := g.peak_row x hd i
  rw [g.row_sum i] at hp
  obtain ⟨H,hH⟩ := block_reduced (f := f) (g := g') (g.power.projection x d) g.budget
    hp.dvd hpos hg hn
  rw [line_fact hsub (fun j hj => (hmin _ hj).1) hf,← mul_assoc] at hH
  have hh := line_divides (fun j hj => (hmin j hj).2) hne' hpos hH
  rw [hp.coeff,dvd_neg,card_sdiff_add_card_eq_card hsub] at hh
  have hl : (fiber (ground A₀) (ground A₀ i) d).card-1 ≤
      (∏ j, proj d (diff A₀ B₀ δ i j)).natTrailingDegree := by
    apply le_of_not_gt
    intro h
    exact trailingCoeff_ne_zero.mpr hp.ne (X_pow_dvd_iff.mp hh _ h)
  rw [order_count hd (g.nonzero i)] at hl
  omega

end Frame
end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Align ===
section
/-! Matching residue rows. The equal residue lists are reindexed
before any simplicity assumption. The multiplicity bound is then
applied to an arbitrary such indexing. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
open Polynomial
variable {A₀ B₀ : Fin m → Path2} {x₀ y₀ : Path2}
variable {N t l : ℕ} {δ : Fin m → Fin m → ℕ}

theorem perm_of_lists {K : Type} {x y : Fin m → K} (h : univ.val.map x = univ.val.map y) :
    ∃ p : Equiv.Perm (Fin m), y ∘ p = x := by
  have he (c : K) : Fintype.card {i // x i = c} = Fintype.card {i // y i = c} := by
    rw [Fintype.card_subtype,Fintype.card_subtype]
    have ht := congrArg (Multiset.count c) h
    rw [Multiset.count_map,Multiset.count_map] at ht
    simpa only [← Finset.filter_val, Finset.card_val,eq_comm] using ht
  let e (c : K) := Fintype.equivOfCardEq (he c)
  let p := (Equiv.sigmaFiberEquiv x).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv y))
  exact ⟨p,funext fun i => (e (x i) ⟨i,rfl⟩).property⟩

theorem perm_of_roots {K : Type} [CommRing K] [IsDomain K] {x y : Fin m → K}
    (h : ∏ i, (X-C (x i)) = ∏ i, (X-C (y i))) :
    ∃ p : Equiv.Perm (Fin m), y ∘ p = x := by
  apply perm_of_lists
  rw [← roots_multiset_prod_X_sub_C (univ.val.map x),← roots_multiset_prod_X_sub_C (univ.val.map y),
    Multiset.map_map,Multiset.map_map]
  exact congrArg roots h

namespace Frame
variable (g : Frame m N l A₀ B₀ δ)
include g

theorem align (hl : 0 < l) : ∃ p : Equiv.Perm (Fin m), ground (B₀ ∘ p) = ground A₀ := by
  let d : V := (1,0)
  have hd : d ≠ 0 := by simp [d]
  obtain ⟨i,hi⟩ := g.total
  have he := slice_positive (g.power.projection 0 d) i (hl.trans g.budget)
  rw [(g.peak_row 0 hd i).low (show 0 < _ by rwa [hi]),neg_zero,map_zero,slice_sub,
    slice_block,slice_block,sub_eq_zero] at he
  obtain ⟨p,hp⟩ := perm_of_roots he
  refine ⟨p,funext fun j => ?_⟩
  have hh := congrFun hp j
  simp only [Function.comp_apply,view_zero,zero_sub] at hh
  exact neg_injective (proj_injective hd hh)

theorem perm (p : Equiv.Perm (Fin m)) :
    Frame m N l A₀ (B₀ ∘ p) (fun i j => δ i (p j)) := by
  refine ⟨g.size,?_,fun i j => g.hit i (p j),g.budget,?_,?_,?_⟩
  · intro d hd c ha hb
    apply g.wide d hd c ha
    intro i
    obtain ⟨j,rfl⟩ := p.surjective i
    exact hb j
  · obtain ⟨i,hi⟩ := g.total
    exact ⟨i,(Equiv.sum_comp p (δ i)).trans hi⟩
  · intro L j hj
    have hp := g.power L j hj
    change Close _ _ (∑ i, (axisEval L (B₀ (p i)))^j)
    rwa [Equiv.sum_comp p (fun i => (axisEval L (B₀ i))^j)]
  intro s hs
  change Close _ _ (∑ i, prodForm s (B₀ (p i)))
  rw [Equiv.sum_comp p (fun i => prodForm s (B₀ i))]
  exact g.test s hs

theorem separate (hl : l = 0) : Separate (ground A₀) (ground B₀) := by
  intro i j
  have he := g.row_sum i
  rw [hl,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at he
  exact (g.hit i j).zero.mp (he _ (mem_univ _))

theorem matched (he : ground B₀ = ground A₀) :
    Function.Injective (ground A₀) ∧ Clean (diff A₀ B₀ δ) ∧
      (∀ i j, i ≠ j → ground A₀ i ≠ ground B₀ j) := by
  have h := g.deck
  rw [he] at h
  have hi := matched_injective h (g.pole he)
  exact ⟨hi,matched_clean h hi,fun i j hij => by rw [he];exact hi.ne hij⟩

theorem diagonal (ho : ∀ i j, i ≠ j → ground A₀ i ≠ ground B₀ j) (i : Fin m) :
    δ i i = l := by
  rw [← g.row_sum i,sum_eq_single_of_mem i (mem_univ _)
    (fun j _ hji => (g.hit i j).zero.mpr (ho _ _ hji.symm))]

end Frame
end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Returns ===
section
/-! Completion terms for all earlier hosts of a marked path.
Their geometric variations gain the order of the final frame. -/
namespace StanleyM3.Disjoint
open Polynomial RTree M3 StanleyM3.Path
variable {a m s c k b d i j e n : ℕ} {l h u v : Multiset RTree} {x y w z : RTree}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}

def pathProd (x : RTree) (b : ℕ) := geom (Path.product x b)
def returned (x : RTree) (b : ℕ) (w : RTree) :=
  geom (Path.plug (route x b) w).Q - pathProd x b * geom w.P

theorem path_zero (x : RTree) (b : ℕ) : (pathProd x b).coeff 0 = 1 := geom_zero (product_zero ..)

theorem path_step (hc : Consecutive x i j) (hb : i+j ≤ x.order) :
    pathProd x j = pathProd x i * geom (lastSeg j x).P := by
  rw [pathProd,pathProd,Path.product,Path.product,(lastSeg_eq hc hb).1,off_append,off,off,
    mul_one,map_mul]

theorem returned_step (hc : Consecutive x i j) (hb : i+j ≤ x.order) (w : RTree) :
    returned x j w = returned x i (link (lastSeg j x) w) + pathProd x j * geom w.U := by
  rw [returned,returned,(lastSeg_eq hc hb).1,plug_append,path_step hc hb,P_link,
    map_mul,Q_eq w,map_add]
  simp only [Path.plug]
  ring

theorem returns (hx : x ∈ l+h) (hy : y ∈ l+h) (hb : 2*j < a) (ha : Present x j)
    (hp : ∀ i ≤ j, Similar n (route x i) (route y i)) (hw : w.order = z.order)
    (q : Alpha a m s c k l h u v) :
    Close (w.order+n) (returned x j w) (returned y j z) := by
  induction j using Nat.strong_induction_on generalizing w z with
  | ind j ih =>
    by_cases he : j = 0
    · subst j
      have eq (u v : RTree) : returned u 0 v = geom v.U := by
        simp only [returned,route_zero,Path.plug,pathProd,Path.product,off,map_one,one_mul,
          Q_eq,map_add,add_sub_cancel_left]
      rw [eq,eq,geom_U hw]; exact Close.refl ..
    obtain ⟨i,hc⟩ := previous ha (Nat.pos_of_ne_zero he)
    have hc' := q.table.consecutive q.maximal hb hx hy hc
    have hij := hc.2.2.1
    have hx' : i+j ≤ x.order := by rw [q.maximal _ hx]; omega
    have hy' : i+j ≤ y.order := by rw [q.maximal _ hy]; omega
    have ho : (link (lastSeg j x) w).order = (link (lastSeg j y) z).order := by
      rw [order_link,order_link,(lastSeg_eq hc hx').2.2.1,(lastSeg_eq hc' hy').2.2.1,hw]
    have hi := ih i hij (by omega) hc.1 (fun _ h => hp _ (h.trans hij.le)) ho
    have hu : X^w.order ∣ geom w.U := by
      rw [U,geom_pure (complete_pure ..)]
      exact dvd_mul_left _ _
    have hp' : Close n (pathProd x j) (pathProd y j) := (hp _ le_rfl).product
    rw [returned_step hc hx',returned_step hc' hy',← geom_U hw]
    exact (hi.mono (by rw [order_link]; omega)).add
      (by rw [Nat.add_comm]; exact hp'.times hu)

theorem current_return (r : Record q) (hp : Prior r r.d)
    (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close (r.d+r.geo)
      (geom (upper x r.b).Q - pathProd x r.b) (geom (upper y r.b).Q - pathProd y r.b) := by
  have hg := returns hx hy (j := r.b-r.d) (n := r.geo)
    (by have := r.half; omega) (r.cut _ hx).1
    (fun _ hi => (hp _ hx _ hy _ (hi.trans_lt (r.cut _ hx).2.2.1)).mono r.geo_lt.le)
    ((r.order hx).trans (r.order hy).symm) q
  have he (w : RTree) (hw : w ∈ l+h) :
      geom (upper w r.b).Q - pathProd w r.b = returned w (r.b-r.d) (r.seg w) := by
    rw [(r.segment_eq hw).2.2.2,path_step (r.cut _ hw) (by
      rw [q.maximal _ hw]; have := r.half; omega)]
    rfl
  rw [he _ hx,he _ hy]
  rwa [r.order hx] at hg

theorem common_upper (hx : x ∈ l+h) (hy : y ∈ l+h) (hb : 2*j < a)
    (ha : Present x j) (hj : 0 < j) (hp : ∀ i ≤ j, Similar n (route x i) (route y i))
    (q : Alpha a m s c k l h u v) :
    Close n (geom (upper x j).Q) (geom (upper y j).Q) := by
  obtain ⟨i,hc⟩ := previous ha hj
  have hc' := q.table.consecutive q.maximal hb hx hy hc
  have hij := hc.2.2.1
  have hx' : i+j ≤ x.order := by rw [q.maximal _ hx]; omega
  have hy' : i+j ≤ y.order := by rw [q.maximal _ hy]; omega
  have he : Close n (pathProd x j) (pathProd y j) := (hp _ le_rfl).product
  rw [path_step hc hx',path_step hc' hy'] at he
  have hh : Close n (pathProd x i) (pathProd y i) := (hp _ hij.le).product
  have ht := he.left_cancel hh (by rw [path_zero]; exact one_ne_zero)
  rw [(lastSeg_eq hc hx').2.2.2,(lastSeg_eq hc' hy').2.2.2]
  exact (hp _ hij.le).plug ((lastSeg_eq hc hx').2.2.1.trans
    (lastSeg_eq hc' hy').2.2.1.symm) ht


theorem lower_close (q : Alpha a m s c k l h u v) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hj : 2*j < a) (ha : Present x j) (hn : n ≤ k)
    (hs : Close n (pathProd x j) (pathProd y j)) :
    Close n (geom (Path.lower x j).P) (geom (Path.lower y j).P) := by
  have ha' : Present y j := (show Present x j = Present y j from
    q.table.present q.maximal hj _ hx _ hy).mp ha
  have hu := q.half
  have hh (w) (hw : w ∈ l+h) (hp : Present w j) :
      Close k (geom w.P) (pathProd w j * geom (Path.lower w j).P) := by
    rw [pathProd,← map_mul]
    exact geom_close ((remove_path hp).mono (by rw [q.maximal _ hw]; omega))
  have he : Agree k x.P y.P := fun i hi => q.common i hi _ hx _ hy
  have hb := ((hh x hx ha).symm.trans (geom_close he)).trans (hh y hy ha')
  exact (hb.mono hn).left_cancel hs (by rw [path_zero]; exact one_ne_zero)

theorem Record.current_path (r : Record q) (hx : x ∈ l+h) :
    pathProd x r.b = pathProd x (r.b-r.d) * geom (r.seg x).P :=
  path_step (r.cut _ hx) (by rw [q.maximal _ hx]; have := r.half; omega)

theorem Record.leading (r : Record q) (hp : Prior r r.d) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    (pathProd x r.b).coeff r.geo - (pathProd y r.b).coeff r.geo = r.γ x - r.γ y := by
  have hs : Close r.d (pathProd x (r.b-r.d)) (pathProd y (r.b-r.d)) :=
    (hp _ hx _ hy _ (r.cut _ hx).2.2.1).product
  have he := hs.mul_right (geom (r.seg x).P)
  have hg := r.geo_agree hx hy
  rw [map_sub] at hg
  rw [r.current_path hx,r.current_path hy,he.coeff r.geo_lt,← coeff_sub,← mul_sub,
    left_edge _ _ hg,path_zero,one_mul,coeff_sub,geom_coeff,geom_coeff]
  rfl

theorem Record.lower_pair (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close (r.geo+1) (pathProd x r.b * geom (Path.lower x r.b).P)
      (pathProd y r.b * geom (Path.lower y r.b).P) := by
  have hn := tr.geo_lt
  have hh (w) (hw : w ∈ l+h) :
      Close k (geom w.P) (pathProd w r.b * geom (Path.lower w r.b).P) := by
    rw [pathProd,← map_mul]
    exact geom_close ((remove_path (r.present hw)).mono (by
      rw [q.maximal _ hw]; have := q.half; have := r.half; omega))
  have he : Agree k x.P y.P := fun i hi => q.common i hi _ hx _ hy
  exact (((hh x hx).symm.trans (geom_close he)).trans (hh y hy)).mono hn

theorem Record.lower_leading (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    (geom (Path.lower x r.b).P).coeff r.geo - (geom (Path.lower y r.b).P).coeff r.geo =
      -(r.γ x - r.γ y) := by
  have hs : Close r.geo (pathProd x r.b) (pathProd y r.b) := (r.current tr.prior hx hy).product
  have hl := lower_close q hx hy r.half (r.present hx) tr.geo_lt.le hs
  have he := hs.edge (geom (Path.lower x r.b).P)
  have h₁ := (Record.lower_pair tr hx hy).coeff (Nat.lt_succ_self _)
  rw [r.leading tr.prior hx hy,geom_zero (P_zero _),mul_one,h₁] at he
  have h₂ := hl.edge (pathProd y r.b)
  rw [mul_comm _ (pathProd y r.b),mul_comm _ (pathProd y r.b),path_zero,mul_one] at h₂
  linear_combination -he - h₂


end StanleyM3.Disjoint
end

-- === StanleyM3.Disjoint.Rigidity ===
section
/-! At order λ the ordinary signed moments of test products become
first-difference equations on each paired slot, including λ = 0. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
open Polynomial
variable {A₀ B₀ : Fin m → Path2} {x₀ y₀ : Path2}
variable {N t l : ℕ} {δ : Fin m → Fin m → ℕ}

def readForm (F : Form) (z : Path2) : ℚ[X] :=
  C F.dir.1 * z.2 - C F.dir.2 * z.1 + C F.offset

theorem read_zero (F : Form) (z : Path2) :
    (readForm F z).coeff 0 = val F (coord z 0) := by
  rw [readForm,coeff_add,coeff_sub,coeff_C_mul,coeff_C_mul,coeff_C_zero];rfl

theorem read_sub (F : Form) (x y : Path2) (l : ℕ) :
    (readForm F y - readForm F x).coeff l = det F.dir (coord y l-coord x l) := by
  rw [readForm,readForm,add_sub_add_right_eq_sub,coeff_sub,coeff_sub,coeff_sub,
    coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,det_sub]
  simp only [det,coord]

theorem prod_cons (F : Form) (s : List Form) (z : Path2) :
    prodForm (F::s) z = readForm F z * prodForm s z := rfl

theorem prod_zero (s : List Form) (z : Path2) :
    (prodForm s z).coeff 0 = out s (coord z 0) := by
  induction s with
  | nil => simp [prodForm]
  | cons F s ih => rw [prod_cons,Obstruction.mul_0,read_zero,ih,out_cons]

theorem read_close (h : Near l x₀ y₀) (F : Form) : Close l (readForm F y₀) (readForm F x₀) := by
  refine X_pow_dvd_iff.mpr fun j hj => ?_
  rw [read_sub,h j hj,sub_self,det_zero]

theorem prod_close (h : Near l x₀ y₀) (s : List Form) :
    Close l (prodForm s y₀) (prodForm s x₀) := by
  induction s with
  | nil => simp [Close,prodForm]
  | cons F s ih => exact (read_close h F).mul ih

theorem prod_shift (h : Near l x₀ y₀) (s : List Form) :
    (prodForm s y₀ - prodForm s x₀).coeff l =
      shift (coord x₀ 0) (coord y₀ 0) (coord y₀ l - coord x₀ l) s := by
  induction s with
  | nil => simp [prodForm,shift]
  | cons F s ih =>
    rw [prod_cons,prod_cons,show readForm F y₀ * prodForm s y₀ - readForm F x₀ * prodForm s x₀ =
      (readForm F y₀-readForm F x₀) * prodForm s y₀ +
        readForm F x₀ * (prodForm s y₀-prodForm s x₀) by ring,
      coeff_add,edge _ _ (read_close h F),left_edge _ _ (prod_close h s),read_sub,
      prod_zero,read_zero,ih,shift]

namespace Frame
variable (g : Frame m N l A₀ B₀ δ)
include g

theorem jet (hd : ∀ i, δ i i = l) :
    Jet (ground A₀) (ground B₀) (fun i => diff A₀ B₀ δ i i) := by
  intro s hs
  have hh := (g.test s hs).symm.coeff g.budget
  rw [← sub_eq_zero,← coeff_sub,← Finset.sum_sub_distrib,finsetSum_coeff] at hh
  refine (sum_congr rfl (g := fun i => (prodForm s (B₀ i)-prodForm s (A₀ i)).coeff l)
    ?_).trans hh
  intro i _
  dsimp only
  rw [diff,hd,prod_shift (show Near l (A₀ i) (B₀ i) by
    rw [← hd i];exact (g.hit i i).low)];rfl

theorem rigid : ∃ (p : Equiv.Perm (Fin m)) (c : ℚ),
    Config (ground A₀) (ground (B₀ ∘ p)) (diff A₀ (B₀ ∘ p) (fun i j => δ i (p j))) c := by
  rcases l.eq_zero_or_pos with hl|hl
  · have hs := g.separate hl
    have hj := g.jet (g.diagonal fun i j _ => hs i j)
    have hg (i) : ground B₀ i = ground A₀ i + (1:ℚ) • diff A₀ B₀ δ i i := by
      rw [g.deck.node i i (hs _ _),one_smul,add_sub_cancel]
    exact ⟨1,1,g.deck,g.deck.separated_clean hs hj hg,hg,fun i j _ => hs i j,hj⟩
  obtain ⟨p,hp⟩ := g.align hl
  obtain ⟨_,hc,ho⟩ := (g.perm p).matched hp
  refine ⟨p,0,(g.perm p).deck,hc,?_,ho,(g.perm p).jet ((g.perm p).diagonal ho)⟩
  intro i; rw [hp,zero_smul,add_zero]

end Frame
end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Direction ===
section
/-! Lift a simple reduced direction by annihilating one exact linear
factor. The powers of t are removed using the full row contact. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
open Polynomial
variable {A₀ B₀ : Fin m → Path2} {x₀ y₀ : Path2}
variable {N t l : ℕ} {δ : Fin m → Fin m → ℕ}
open Obstruction (skipCost skipCost_coeff skipCost_restore)

def cut (n : ℕ) (x y : Path2) : Path2 :=
  (skipCost n (y.1-x.1),skipCost n (y.2-x.2))

def red (A B : Fin m → Path2) (δ : Fin m → Fin m → ℕ) (i j : Fin m) :=
  cut (δ i j) (A i) (B j)

def wedge (x y : Path2) := x.1*y.2-x.2*y.1

theorem wedge_self (x : Path2) : wedge x x=0 := by unfold wedge;ring
theorem wedge_swap (x y : Path2) : wedge x y = -wedge y x := by unfold wedge;ring
theorem wedge_add (x y z : Path2) : wedge x (y+z) = wedge x y+wedge x z := by simp [wedge];ring
theorem wedge_sub (x y z : Path2) : wedge x (y-z) = wedge x y-wedge x z := by simp [wedge];ring
theorem wedge_zero (x y : Path2) :
    (wedge x y).coeff 0 = det (coord x 0) (coord y 0) := by
  rw [wedge,coeff_sub,Obstruction.mul_0,Obstruction.mul_0];rfl

theorem red_zero (i j : Fin m) : coord (red A₀ B₀ δ i j) 0 = diff A₀ B₀ δ i j := by
  rw [red,cut,coord,skipCost_coeff,skipCost_coeff,Nat.add_zero,coeff_sub,coeff_sub]
  rfl

theorem wedge_cut (h : Contact n x₀ y₀) (d : Path2) :
    wedge d (y₀-x₀) = X^n * wedge d (cut n x₀ y₀) := by
  obtain ⟨hu,hv⟩ := h.low.pair
  change d.1 * (y₀.2-x₀.2) - d.2 * (y₀.1-x₀.1) = _
  rw [wedge,cut]
  change _ = X^n * (d.1 * skipCost n (y₀.2-x₀.2) - d.2 * skipCost n (y₀.1-x₀.1))
  rw [mul_sub (X^n),mul_left_comm (X^n) d.1,mul_left_comm (X^n) d.2,skipCost_restore hv.symm,
    skipCost_restore hu.symm]

theorem Energy.wedge_positive (h : Energy N A₀ B₀) (d : Path2) :
    Positive N (wedge d ∘ A₀) (wedge d ∘ B₀) := by
  let L : Series × Series × Series := (-d.2.map C,d.1.map C,0)
  have he (x : Path2) : axisEval L x = (wedge d x).map C := by
    simp only [L,axisEval,wedge,Polynomial.map_sub,Polynomial.map_mul]
    ring
  apply SumClose.positive
  intro j hj
  have hp := h L j hj
  rw [Close] at hp
  simp only [Function.comp_apply,he,← Polynomial.map_pow,← Polynomial.map_sum,
    ← Polynomial.map_sub] at hp
  apply X_pow_dvd_iff.mpr
  intro k hk
  have hz := X_pow_dvd_iff.mp hp k hk
  rw [coeff_map] at hz
  exact C_injective (hz.trans (map_zero _).symm)

namespace Frame
variable (g : Frame m N l A₀ B₀ δ)
include g

theorem row_factor (i : Fin m) (d : Path2) :
    row (wedge d ∘ A₀) (wedge d ∘ B₀) i =
      X^l * ∏ j, -wedge d (red A₀ B₀ δ i j) := by
  rw [← g.row_sum i,← Finset.prod_pow_eq_pow_sum,← prod_mul_distrib,row]
  refine prod_congr rfl fun j _ => ?_
  rw [Function.comp_apply,Function.comp_apply,← wedge_sub,← neg_sub (B₀ j) (A₀ i)]
  rw [show ∀ x, wedge d (-x) = -wedge d x by intro; simp [wedge];ring,wedge_cut (g.hit _ _)]
  rw [mul_neg]; rfl

theorem cross_project {p q : Fin m} (hc : Clean (diff A₀ B₀ δ)) (hn : N=l+n)
    (he : det (diff A₀ B₀ δ i j) (diff A₀ B₀ δ p q) = 0) :
    X^n ∣ wedge (red A₀ B₀ δ i j) (B₀ q-A₀ p) := by
  let d := red A₀ B₀ δ i j
  let F (a b : Fin m) := -wedge d (red A₀ B₀ δ a b)
  have hz : ∏ k, F i k = 0 := prod_eq_zero (mem_univ j) (by unfold F d;rw [wedge_self,neg_zero])
  have ht := (g.power.wedge_positive d).rows p i
  rw [g.row_factor,g.row_factor] at ht
  change Close _ (X^l * ∏ k, F p k) (X^l * ∏ k, F i k) at ht
  rw [hz,mul_zero,Close,sub_zero,hn,pow_add] at ht
  have hh := (mul_dvd_mul_iff_left (pow_ne_zero l X_ne_zero)).mp ht
  let Z := ∏ k ∈ univ.erase q, F p k
  have hZ : Z.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,show Z = _ from rfl,eval_prod]
    refine prod_ne_zero_iff.mpr fun k hk => ?_
    unfold F d
    rw [← coeff_zero_eq_eval_zero,coeff_neg,neg_ne_zero,wedge_zero,
      red_zero,red_zero]
    exact fun ht => hc p k q (mem_erase.mp hk).1 (trans (g.nonzero i j) ht he)
  have hu : Close n (Z * F p q) (Z * 0) := by
    rw [Close,mul_zero,sub_zero,mul_comm]
    rwa [← mul_prod_erase _ _ (mem_univ q)] at hh
  have hv := hu.cancel hZ
  unfold F at hv
  rw [Close,sub_zero,dvd_neg] at hv
  rw [wedge_cut (g.hit p q)]
  exact dvd_mul_of_dvd_right hv _

end Frame
end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Opposite ===
section
/-! Lifting opposite sums. A sum of two opposite chords is parallel
to two distinct reduced directions. Its first n coefficients therefore
vanish, in both coordinates at once. -/
namespace StanleyM3.Disjoint.Plot
open Finset
open scoped Classical
variable {m n : ℕ}
variable {x y z u v d p q : V}
variable {A B : Fin m → V} {D : Fin m → Fin m → V}
variable {i j k : Fin m}
open Polynomial
variable {A₀ B₀ : Fin m → Path2} {x₀ y₀ : Path2}
variable {N t l : ℕ} {δ : Fin m → Fin m → ℕ}

theorem det_cancel {a b c : ℚ[X]} (ha : a.coeff 0 ≠ 0)
    (hd : X^n ∣ a*(b-c)) : Close n b c :=
  Close.cancel (A:=a) (by rw [Close,← mul_sub];exact hd) ha

theorem independent {v u : Path2} (hd : det (coord u 0) (coord v 0) ≠ 0)
    (hu : X^n ∣ wedge u (y₀-x₀)) (hv : X^n ∣ wedge v (y₀-x₀)) : Near n x₀ y₀ := by
  have he : (wedge u v).coeff 0 ≠ 0 := by rwa [wedge_zero]
  have hh (b c : ℚ[X]) :
      X^n ∣ b*wedge u (y₀-x₀) - c*wedge v (y₀-x₀) :=
    dvd_sub (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)
  have h₁ : Close n y₀.1 x₀.1 := by
    apply det_cancel he
    convert hh v.1 u.1 using 1
    simp [wedge];ring
  have h₂ : Close n y₀.2 x₀.2 := by
    apply det_cancel he
    convert hh v.2 u.2 using 1
    simp [wedge];ring
  intro i hi
  exact Prod.ext (h₁.symm.coeff hi) (h₂.symm.coeff hi)

def Diam (n : ℕ) (A B : Fin m → Path2) :=
  ∃ p q : Fin m → Fin m, ∀ i j, Near n (A i+A (p i)) (B j+B (q j))

namespace Frame
variable (g : Frame m N l A₀ B₀ δ)
include g

theorem parallel_sum {c : ℚ} {p q : Fin m} (hn : N=l+n)
    (h : Config (ground A₀) (ground B₀) (diff A₀ B₀ δ) c)
    (hi : normed (ground A₀) p = -normed (ground A₀) i)
    (hj : normed (ground B₀) q = -normed (ground B₀) j) :
    X^n ∣ wedge (red A₀ B₀ δ i j) ((B₀ j+B₀ q)-(A₀ i+A₀ p)) := by
  rw [add_sub_add_comm,wedge_add]
  exact dvd_add (g.cross_project h.clean hn (det_self _))
    (g.cross_project h.clean hn (h.opposite_parallel hi hj))

theorem lift {c : ℚ} (hn : N=l+n)
    (h : Config (ground A₀) (ground B₀) (diff A₀ B₀ δ) c) :
    Diam n A₀ B₀ := by
  obtain ⟨h₁,h₂⟩ := h.opposite
  choose p hp using h₁
  choose q hq using h₂
  refine ⟨p,q,fun i j => ?_⟩
  have he : normed (ground A₀) i = -normed (ground A₀) (p i) := by rw [hp,neg_neg]
  have hx := g.parallel_sum hn h (hp i) (hq j)
  have hy := g.parallel_sum hn h he (hq j)
  rw [add_comm (A₀ (p i))] at hy
  refine independent ?_ hx hy
  rw [red_zero,red_zero]
  exact h.col j i (p i) (h.opposite_neq (hp i))

/-- Plane version of directionslift, with arbitrary finite cost
precision n after the row contacts. No numbering of the vertices
or extension by roots of unity is required. -/
theorem directionslift (hn : N=l+n) : Diam n A₀ B₀ := by
  obtain ⟨π,c,hc⟩ := g.rigid
  obtain ⟨p,q,he⟩ := (g.perm π).lift hn hc
  refine ⟨p,fun j => π (q (π.symm j)),fun i j => ?_⟩
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using he i (π.symm j)

end Frame
end StanleyM3.Disjoint.Plot
end

-- === StanleyM3.Disjoint.Slopes ===
section
/-! Geometric slopes at and above a record. All earlier marks have
common coefficients below d, including absent positions. -/
namespace StanleyM3.Disjoint
open Polynomial Finset RTree M3 StanleyM3.Path
open scoped Classical
variable {a m s c k b d i j e n : ℕ} {l h u v : Multiset RTree} {x y w z : RTree}
variable {q : Alpha a m s c k l h u v} {r t : Record q} {strong : Bool}

def markAt (x : RTree) (b : ℕ) : Series := geom (E x b)
def pieceAt (x : RTree) (b i : ℕ) := geom (Path.term x b i)
def termAt (x : RTree) (b : ℕ) := geom (earlier x b)
def leafAt (x : RTree) (i : ℕ) := (geom x.P).coeff i

theorem pieceAt_eq (x : RTree) (hi : i ≤ b) (hb : b < x.order) :
    pieceAt x b i = if Present x i then
      geom (upper x i).Q * (C (leafAt (Path.lower x i) (b-i)) * X^(b-i)) else 0 := by
  rw [pieceAt,term_eq_piece hi hb,piece]
  split
  · rw [map_mul,geom_layer]; rfl
  rw [map_zero]

theorem pieceAt_cost (x : RTree) (hi : i ≤ b) (hb : b < x.order) :
    X^(b-i) ∣ pieceAt x b i := by
  rw [pieceAt_eq x hi hb]
  split
  · exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  exact dvd_zero _

theorem termAt_eq (x : RTree) (b : ℕ) : termAt x b = ∑ i ∈ Ico 1 b, pieceAt x b i := by
  rw [termAt,earlier,map_sum]; rfl

theorem markAt_eq (x : RTree) (hp : 0 < b) (hb : 2*b < x.order) :
    markAt x b = termAt x b + C (leafAt x b) * X^b +
      if Present x b then geom (upper x b).Q else 0 := by
  rw [markAt,firstmark x hp hb,map_add,map_add,geom_layer]
  by_cases ha : Present x b <;> simp [ha,termAt,leafAt]

theorem markAt_zero (x : RTree) : markAt x 0 = 1 := by rw [markAt,E_zero,map_one]

theorem Record.low_piece (r : Record q) (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hp : 0 < i) (hi : i < r.b) (hj : 2*j < a) (hij : i ≤ j) :
    Close r.d (pieceAt x j i) (pieceAt y j i) := by
  have hx' : j < x.order := by rw [q.maximal _ hx]; omega
  have hy' : j < y.order := by rw [q.maximal _ hy]; omega
  have ht : Present x i = Present y i := q.table.present q.maximal (by omega) _ hx _ hy
  by_cases hd : r.d ≤ j-i
  · exact Close.of_dvd (mono_dvd (pieceAt_cost x hij hx') hd)
      (mono_dvd (pieceAt_cost y hij hy') hd)
  rw [pieceAt_eq _ hij hx',pieceAt_eq _ hij hy',← ht]
  split
  · rename_i ha
    have hs := lower_close q hx hy (by omega) ha tr.small (tr.prior _ hx _ hy _ hi).product
    rw [leafAt,leafAt,hs.coeff (by omega)]
    exact (common_upper hx hy (by omega) ha hp
      (fun i hh => tr.prior _ hx _ hy _ (hh.trans_lt hi)) q).mul_right _
  exact Close.refl ..

theorem Record.earlier_common (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hj : j ≤ r.b) : Close r.d (termAt x j) (termAt y j) := by
  rw [termAt_eq,termAt_eq]
  have := r.half
  refine Close.sum _ fun i hi => ?_
  have ⟨h₁,h₂⟩ := mem_Ico.mp hi
  exact r.low_piece tr hx hy h₁ (by omega) (by omega) h₂.le

theorem Record.earlier_mark (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hj : j < r.b) : Close r.d (markAt x j) (markAt y j) := by
  rcases j.eq_zero_or_pos with rfl|hp
  · rw [markAt_zero,markAt_zero]; exact Close.refl ..
  have hh := r.half
  have hv : Present x j = Present y j := q.table.present q.maximal (by omega) _ hx _ hy
  rw [markAt_eq _ hp (by rw [q.maximal _ hx]; omega),
    markAt_eq _ hp (by rw [q.maximal _ hy]; omega),← hv]
  refine ((Record.earlier_common tr hx hy hj.le).add ?_).add ?_
  · by_cases he : j < r.d
    · have hc : leafAt x j = leafAt y j := by
        rw [leafAt,leafAt,geom_coeff,geom_coeff]
        exact congrArg HFT.High.barR (q.common j (he.trans_le tr.small) _ hx _ hy)
      rw [hc]; exact Close.refl ..
    exact Close.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  split
  · rename_i ha
    exact common_upper hx hy (by omega) ha hp
      (fun i hi => tr.prior _ hx _ hy _ (hi.trans_lt hj)) q
  exact Close.refl ..

namespace Record
variable (r : Record q)
abbrev L (x : RTree) := pathProd x r.b
abbrev Rseg (x : RTree) := geom (r.seg x).P
abbrev slope (x : RTree) := markAt x r.b
abbrev B (e : ℕ) (x : RTree) := markAt x (r.b+e)
end Record


namespace Record
variable (r : Record q)

theorem slope_eq (hx : x ∈ l+h) : r.slope x =
    termAt x r.b + C (leafAt x r.b) * X^r.b + geom (upper x r.b).Q := by
  rw [slope,markAt_eq _ r.b_pos (by rw [q.maximal _ hx]; exact r.half),ite_eq_left (r.present hx)]

theorem slope_difference (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close r.d (r.slope x - r.slope y) (r.L x - r.L y) := by
  have hh : Close r.d (termAt x r.b + C (leafAt x r.b) * X^r.b)
      (termAt y r.b + C (leafAt y r.b) * X^r.b) :=
    (earlier_common tr hx hy le_rfl).add
      (Close.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ r.size) _)
        (dvd_mul_of_dvd_right (pow_dvd_pow _ r.size) _))
  have he := (current_return r tr.prior hx hy).mono (Nat.le_add_right r.d r.geo)
  rw [r.slope_eq hx,r.slope_eq hy,add_sub_add_comm,Close,add_sub_assoc]
  exact dvd_add hh (by rw [sub_sub_sub_comm]; exact he)

theorem slope_initial (hb : r.b = k) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    r.slope x - r.slope y =
      r.L x - r.L y + C (leafAt x k - leafAt y k) * X^k := by
  have hs := q.failure.before.upper.same hx hy ((q.maximal _ hx).trans (q.maximal _ hy).symm)
  have he : termAt x r.b = termAt y r.b :=
    congrArg geom (by rw [hb]; exact q.failure.common_earlier q.maximal _ hx _ hy)
  have hr := hs.route_eq (show r.b-r.d ≤ k-1 by have := (r.cut _ hx).2.2.1; omega)
    (by rw [q.maximal _ hx]; have := r.half; omega)
  have hu : geom (upper x r.b).Q - geom (upper y r.b).Q = r.L x - r.L y := by
    rw [(r.segment_eq hx).2.2.2,(r.segment_eq hy).2.2.2,hr,
      geom_plug _ ((r.order hx).trans (r.order hy).symm)]
    rw [L,L,r.current_path hx,r.current_path hy,mul_sub]
    rw [pathProd,pathProd,Path.product,Path.product,hr]
  rw [r.slope_eq hx,r.slope_eq hy,he,add_sub_add_comm,add_sub_add_left_eq_sub,hu,
    map_sub,sub_mul,add_comm]
  rw [hb]

theorem slope_agree (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    Close r.geo (r.slope x) (r.slope y) := by
  have he : Close r.geo (r.L x) (r.L y) := (r.current tr.prior hx hy).product
  exact ((r.slope_difference tr hx hy).mono r.geo_lt.le).dvd he

theorem slope_contact (tr : Trail q strong r) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : r.seg x ≠ r.seg y) : ¬Close (r.d-1) (r.slope x) (r.slope y) := by
  intro hh
  have he : Close (r.d-1) (r.L x) (r.L y) :=
    ((r.slope_difference tr hx hy).symm.mono (Nat.sub_le ..)).dvd hh
  have hp : Close r.d (pathProd x (r.b-r.d)) (pathProd y (r.b-r.d)) :=
    (tr.prior _ hx _ hy _ (r.cut _ hx).2.2.1).product
  rw [L,L,r.current_path hx,r.current_path hy] at he
  apply r.geo_diff hx hy hn
  rw [map_sub]
  exact he.left_cancel (hp.mono (Nat.sub_le ..)) (by rw [path_zero]; exact one_ne_zero)

end Record


end StanleyM3.Disjoint
end

end
