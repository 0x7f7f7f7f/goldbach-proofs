import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M02
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M04
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M14
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M16
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.PNat.Basic
import Mathlib.RingTheory.MvPowerSeries.Basic

noncomputable section

-- === StanleyM3.NW.Palette ===
section
/-! ## Proper colourings by an unbounded palette

The exponent vector of a monomial records the number of vertices of each
colour. Each fibre is finite, even if the palette is infinite. Relabelling
by an embedding gives a bijection on every corresponding pair of fibres. -/
namespace StanleyM3.NW
open SimpleGraph Finset
open scoped Classical
variable {α β V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

def exponents (c : G.Coloring α) : α →₀ ℕ :=
  ∑ v, Finsupp.single (c v) 1

abbrev Fiber (G : SimpleGraph V) (d : α →₀ ℕ) :=
  {c : G.Coloring α // exponents c = d}

theorem color_used (c : G.Coloring α) (v : V) : c v ∈ (exponents c).support := by
  rw [Finsupp.mem_support_iff]
  have h : Finsupp.single (c v) 1 ≤ exponents c :=
    single_le_sum (f:=fun w => Finsupp.single (c w) (1:ℕ))
      (fun _ _ => zero_le) (mem_univ v)
  exact Nat.ne_of_gt (lt_of_lt_of_le (by simp) (h (c v)))

theorem exponents_recolor (c : G.Coloring α) (f : α ↪ β) :
    exponents (G.recolorOfEmbedding f c) = Finsupp.embDomain f (exponents c) := by
  change _ = Finsupp.embDomain.addMonoidHom f (∑ v, Finsupp.single (c v) 1)
  rw [map_sum,exponents]
  exact sum_congr rfl fun v _ => (Finsupp.embDomain_single f (c v) 1).symm

def sendFiber (f : α ↪ β) (d : α →₀ ℕ) :
    Fiber G d → Fiber G (Finsupp.embDomain f d) := fun c =>
  ⟨G.recolorOfEmbedding f c.1,by rw [exponents_recolor,c.2]⟩

theorem sendFiber_bijective (G : SimpleGraph V) (f : α ↪ β) (d : α →₀ ℕ) :
    Function.Bijective (sendFiber (G:=G) f d) := by
  constructor
  · intro a b he
    exact Subtype.ext ((G.recolorOfEmbedding f).injective (congrArg Subtype.val he))
  rintro ⟨c,hc⟩
  have hh (v : V) : ∃ i, f i = c v := by
    have hv := color_used c v
    rw [hc,Finsupp.support_embDomain] at hv
    obtain ⟨i,_,hi⟩ := mem_map.mp hv
    exact ⟨i,hi⟩
  choose a ha using hh
  let c' : G.Coloring α := Coloring.mk a fun {v w} hvw h =>
    c.valid hvw ((ha v).symm.trans ((congrArg f h).trans (ha w)))
  have he : G.recolorOfEmbedding f c' = c := DFunLike.ext _ _ ha
  have he' : exponents c' = d := Finsupp.embDomain_injective f (by
    rw [← exponents_recolor,he,hc])
  exact ⟨⟨c',he'⟩,Subtype.ext he⟩


def fiberEquiv (G : SimpleGraph V) (f : α ↪ β) (d : α →₀ ℕ) :
    Fiber G d ≃ Fiber G (Finsupp.embDomain f d) :=
  Equiv.ofBijective _ (sendFiber_bijective G f d)

theorem finite_palette (d : β →₀ ℕ) :
    ∃ (k : ℕ) (f : Fin k ↪ β) (d' : Fin k →₀ ℕ), Finsupp.embDomain f d' = d := by
  let e := Fintype.equivFin (↥d.support)
  let f := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ d.support))
  refine ⟨_,f,(Finsupp.mem_range_embDomain_iff f d).mpr ?_⟩
  intro b hb
  exact ⟨e ⟨b,hb⟩,congrArg Subtype.val (e.symm_apply_apply _)⟩

theorem finite_fiber (G : SimpleGraph V) (d : β →₀ ℕ) : Finite (Fiber G d) := by
  obtain ⟨k,f,d',hd'⟩ := finite_palette d
  rw [← hd']
  exact Finite.of_equiv _ (fiberEquiv G f d')

omit [Fintype V] in
theorem product_monomial (c : G.Coloring α) (s : Finset V) :
    (∏ v ∈ s,MvPolynomial.X (c v)) =
      MvPolynomial.monomial (∑ v ∈ s,Finsupp.single (c v) 1) (1:ℚ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih =>
    rw [prod_insert hv,sum_insert hv,add_comm,MvPolynomial.monomial_add_single,
      pow_one,← ih,mul_comm]

theorem coeff_X_fiber (G : SimpleGraph V) {k : ℕ} (d : Fin k →₀ ℕ) :
    (X G k).coeff d = (Nat.card (Fiber G d) : ℚ) := by
  rw [X_apply,MvPolynomial.coeff_sum,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp_rw [product_monomial,MvPolynomial.coeff_monomial]
  rw [sum_boole]
  rfl

end StanleyM3.NW
end

-- === StanleyM3.NW.Ordinary ===
section
/-! ## The ordinary chromatic symmetric function

This definition uses positive integers as colours and a formal series in
countably many variables. Each coefficient counts all proper colourings
with that exponent vector, a finite set by `finite_fiber`. -/
namespace StanleyM3.NW
open SimpleGraph Finset
open scoped Classical
variable {V W : Type} [Fintype V] [Fintype W]
variable {G : SimpleGraph V} {H : SimpleGraph W}

def ordinaryX (G : SimpleGraph V) : MvPowerSeries ℕ+ ℚ :=
  fun d => ↑(Nat.card (Fiber G d))

theorem ordinaryX_coeff (G : SimpleGraph V) (d : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff d (ordinaryX G) = (Nat.card (Fiber G d) : ℚ) := rfl

theorem ordinaryX_symm (G : SimpleGraph V) (f : ℕ+ ↪ ℕ+) (d : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.embDomain f d) (ordinaryX G) =
      MvPowerSeries.coeff d (ordinaryX G) := by
  rw [ordinaryX_coeff,ordinaryX_coeff,Nat.card_congr (fiberEquiv G f d)]

theorem ordinaryX_palette (G : SimpleGraph V) {k : ℕ} (f : Fin k ↪ ℕ+) (d : Fin k →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.embDomain f d) (ordinaryX G) = (X G k).coeff d := by
  rw [coeff_X_fiber,ordinaryX_coeff,Nat.card_congr (fiberEquiv G f d)]

def palette (k : ℕ) : Fin k ↪ ℕ+ :=
  ⟨fun i => ⟨i.val+1,Nat.succ_pos _⟩,fun _ _ h => Fin.ext (Nat.succ.inj (congrArg PNat.val h))⟩


theorem ordinaryX_eq_iff_X_eq : ordinaryX G = ordinaryX H ↔ X G = X H := by
  constructor
  · intro he
    funext k
    ext d
    rw [← ordinaryX_palette G (palette k),← ordinaryX_palette H (palette k),he]
  intro he
  apply MvPowerSeries.ext
  intro d
  obtain ⟨k,f,d',hd⟩ := finite_palette d
  rw [← hd,ordinaryX_palette,ordinaryX_palette,he]

theorem ordinaryX_eq_iff_cutU_eq_of_isAcyclic (hG : G.IsAcyclic) (hH : H.IsAcyclic) :
    ordinaryX G = ordinaryX H ↔ Cuts.cutU G = Cuts.cutU H :=
  ordinaryX_eq_iff_X_eq.trans (X_eq_iff_cutU_eq_of_isAcyclic hG hH)

theorem ordinaryX_eq_iff_cutU_eq (hG : G.IsTree) (hH : H.IsTree) :
    ordinaryX G = ordinaryX H ↔ Cuts.cutU G = Cuts.cutU H :=
  ordinaryX_eq_iff_X_eq.trans (X_eq_iff_cutU_eq hG hH)


theorem X_eq_of_iso (f : G ≃g H) : X G = X H := by
  funext k
  rw [X_apply,X_apply,← Equiv.sum_comp (coloringCongr f (Equiv.refl (Fin k)))]
  apply sum_congr rfl
  intro c _
  rw [← Equiv.prod_comp f.toEquiv
    (fun w => MvPolynomial.X ((coloringCongr f (Equiv.refl (Fin k)) c) w) :
      W → MvPolynomial (Fin k) ℚ)]
  refine prod_congr rfl fun v _ => ?_
  change MvPolynomial.X (c v) = MvPolynomial.X (c (f.symm (f v)))
  rw [f.symm_apply_apply]

theorem ordinaryX_eq_of_iso (f : G ≃g H) : ordinaryX G = ordinaryX H :=
  ordinaryX_eq_iff_X_eq.mpr (X_eq_of_iso f)

end StanleyM3.NW
end

-- === StanleyM3.Path.Counts ===
section
/-! Single-edge counts and their universal packing bound. -/
namespace StanleyM3.Path
open RTree Centroid

variable {x y z : RTree} {s : Multiset RTree} {j k v w : ℕ}

def countOrder (s : Multiset RTree) (j : ℕ) : ℕ := (s.map order).count j

def number (x : RTree) (j : ℕ) : ℕ := countOrder (descendants x) j

def below (x : RTree) : Multiset RTree := x ::ₘ descendants x

theorem descendants_bind (s : Multiset RTree) :
    descendants (node s) = s.bind below := by
  rw [descendants_node]
  have h := (Multiset.bind_cons s id descendants).symm
  rw [Multiset.map_id] at h
  exact h

theorem desc_cons (x : RTree) (s : Multiset RTree) :
    descendants (node (x ::ₘ s)) = below x + descendants (node s) := by
  rw [descendants_bind, descendants_bind, Multiset.cons_bind]

theorem count_add (s t : Multiset RTree) (j : ℕ) :
    countOrder (s + t) j = countOrder s j + countOrder t j := by
  simp [countOrder]

theorem count_below (x : RTree) (j : ℕ) :
    countOrder (below x) j = number x j + if j = x.order then 1 else 0 := by
  simp [number, below, countOrder, Multiset.count_cons]

theorem number_cons (x : RTree) (s : Multiset RTree) (j : ℕ) :
    number (node (x ::ₘ s)) j = countOrder (below x) j + number (node s) j := by
  rw [number, desc_cons, count_add]
  rfl

theorem number_zero (j : ℕ) : number (node 0) j = 0 := by
  simp [number, countOrder, descendants_node]

theorem number_pos : 0 < number x j ↔ ∃ y ∈ descendants x, y.order = j :=
  Multiset.count_pos.trans Multiset.mem_map

theorem number_eq_zero (h : x.order ≤ j) : number x j = 0 := by
  by_contra! hz
  obtain ⟨y, hy, rfl⟩ := number_pos.mp (Nat.pos_of_ne_zero hz)
  exact (descendant_lt hy).not_ge h

theorem packing (x : RTree) (j : ℕ) : number x j * j < x.order := by
  induction x using RTree.induction with
  | h s ih =>
    induction s using Multiset.induction_on with
    | empty => rw [number_zero, zero_mul]; exact order_pos _
    | @cons z s h =>
      have hz := ih z (Multiset.mem_cons_self ..)
      have hs := h fun w hw => ih w (Multiset.mem_cons_of_mem hw)
      rw [number_cons, count_below, order_node, total_cons, Nat.add_mul]
      rw [order_node] at hs
      split
      · next he =>
        rw [number_eq_zero he.symm.le, zero_add, one_mul]
        omega
      rw [add_zero]
      omega

theorem at_most_one (hj : x.order ≤ 2 * j) : number x j ≤ 1 := by
  by_contra! h
  have h' := Nat.mul_le_mul_right j (show 2 ≤ number x j from h)
  exact (packing x j).not_ge (hj.trans h')

theorem number_coeff (x : RTree) (j : ℕ) :
    x.P.coeff (Finsupp.single j 1) = (number x j : ℚ) := coeff_P x j

theorem layer_number (x : RTree) (j : ℕ) :
    (layer x.P j).coeff (Finsupp.single j 1) = (number x j : ℚ) := by
  rw [← single_deriv, Connected.pderiv_layer, ite_eq_left le_rfl, Nat.sub_self,
    constant_layer, ite_eq_left rfl, single_deriv, number_coeff]

theorem common_layer_number (he : number x j = number y j) :
    (layer x.P j).coeff (Finsupp.single j 1) = (layer y.P j).coeff (Finsupp.single j 1) := by
  rw [layer_number, layer_number, he]

end StanleyM3.Path
end

-- === StanleyM3.M3.SlopeConstant ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv constantCoeff pderiv_mul pderiv_X_self pderiv_X_of_ne)
open HFT (cut cut_p)
open Centroid (coeff_Q descendants)
open StanleyM3.Path (number)

theorem deriv_cut (F : R) (hr : 0 < r) (ha : r ≤ a) :
    pderiv r (cut a F) = cut a (pderiv r F) := by
  induction F using MvPolynomial.induction_on with
  | C x => simp [cut]
  | add F G h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X F i ih =>
    rw [map_mul,pderiv_mul,ih,pderiv_mul,map_add,map_mul,map_mul]
    by_cases e : i = r
    · subst i; rw [cut_p hr ha,pderiv_X_self,map_one]
    rw [pderiv_X_of_ne e,map_zero]
    by_cases h : 1 ≤ i ∧ i ≤ a
    · rw [cut_p h.1 h.2,pderiv_X_of_ne e]
    rw [show cut a (p i) = 0 by simp [cut,p,h],map_zero]

theorem cut_zero (F : R) (a : ℕ) :
    layer (cut a F) 0 = MvPolynomial.C (constantCoeff F) := by
  induction F using MvPolynomial.induction_on with
  | C x => simp [cut,layer,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G h g => rw [map_add,Connected.layer_add,h,g,map_add,map_add]
  | mul_X F i _ =>
    rw [map_mul,map_mul MvPolynomial.constantCoeff,MvPolynomial.constantCoeff_X,mul_zero,map_zero]
    by_cases h : 1 ≤ i ∧ i ≤ a
    · rw [cut_p h.1 h.2,layer_mul_p,ite_eq_right (by omega)]
    rw [show cut a (p i) = 0 by simp [cut,p,h],mul_zero]
    simp [layer]

theorem slope_zero (hx : x.order = a) (hr : 0 < r) (ha : r < a) :
    layer (slope r x) 0 = (number x r : R) := by
  have h : cut a x.Q = x.Q := by
    rw [Q_eq,map_add,HFT.cut_P x hx.le,U,HFT.cut_complete (HFT.cut_P x hx.le) hx.le]
  have e := deriv_cut x.Q hr ha.le
  rw [h] at e
  rw [slope,e,cut_zero,Centroid.single_deriv,coeff_Q,Multiset.map_cons,Multiset.count_cons]
  simp [hx,ha.ne,Path.number,Path.countOrder]

theorem slope_bit (hx : x.order = a) (hr : a < 2*r) (ha : r < a) :
    layer (slope r x ^ 2 - slope r x) 0 = 0 := by
  have h := slope_zero hx (by omega) ha
  have hle : number x r ≤ 1 := Path.at_most_one (by omega)
  rw [sq,layer,map_sub,coeff_sub]
  change layer (slope r x * slope r x) 0 - layer (slope r x) 0 = 0
  rw [product_at _ (fun _ hi => (Nat.not_lt_zero _ hi).elim),h]
  rcases (show number x r = 0 ∨ number x r = 1 by omega) with h|h <;> simp [h]

end StanleyM3.M3
end

-- === StanleyM3.M3.ShortRows ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S : Type} [CommRing S] {π : R →+* S}
variable (J : Precision n π) (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
variable (hc : Clear r u v) (hr : r < a) (hw : a < 2*r)

theorem match_two {f g : RTree → S}
    (h₁ : Match l h (fun x => f x*g x)) (h₂ : Match l h (fun x => f x*g x^2))
    (he : ∀ x ∈ l+h, (g x - 1)^2=0) : Match l h f := by
  refine ((h₁.scale 2).minus h₂).congr ?_
  intro x hx
  linear_combination -f x * he x hx

theorem match_square {f g : RTree → S}
    (h₁ : Match l h (fun x => f x*g x)) (h₂ : Match l h (fun x => f x*g x^2))
    (h₃ : Match l h (fun x => f x*g x^3))
    (h₄ : Match l h (fun x => f x^2*g x^2)) (h₅ : Match l h (fun x => f x^2*g x^3))
    (he : ∀ x ∈ l+h, (g x-1)^3 = 0)
    (hw : ∀ x ∈ l+h, (g x-1)^2*(f x^2-f x)=0) : Match l h (fun x => f x^2) := by
  refine (((h₄.scale 3).minus (h₅.scale 2)).plus
    (((h₃.minus (h₂.scale 2)).plus h₁).scale 3)).congr ?_
  intro x hx
  linear_combination (3*f x-2*f x^2)*he x hx - 3 * hw x hx

include J
theorem Precision.step (h : Agree d x.Q y.Q) (k : ℕ) (hn : n ≤ k*d) :
    (π y.Q * revQ π x - 1)^k = 0 := by
  have e : π y.Q * revQ π x - 1 = π (y.Q-x.Q) * revQ π x := by
    rw [map_sub,sub_mul,revQ,Ring.mul_inverse_cancel _ (J.attach _)]
  have hh := J.eq.mpr (((agree_sub.mpr h.symm).pow_zero k).mono hn)
  rw [map_zero] at hh
  rw [e,mul_pow,← map_pow,hh,zero_mul]

theorem Precision.step_weighted (h : Agree d x.Q y.Q) (k : ℕ) (hn : n ≤ k*d+1)
    (hc : layer F 0 = 0) :
    (π y.Q * revQ π x - 1)^k * π F = 0 := by
  have e : π y.Q * revQ π x - 1 = π (y.Q-x.Q) * revQ π x := by
    rw [map_sub,sub_mul,revQ,Ring.mul_inverse_cancel _ (J.attach _)]
  have hf : Agree 1 F 0 := agree_zero.mpr fun i hi => by rw [show i=0 by omega,hc]
  have hh := J.eq.mpr ((((agree_sub.mpr h.symm).pow_zero k).vanish_mul hf).mono hn)
  rw [map_zero] at hh
  rw [e,mul_pow,mul_right_comm,← map_pow,← map_mul,hh,zero_mul]

theorem Precision.pull {f : RTree → R} (hf : Match l h (fun x => π (f x))) :
    Agree n (l.map f).sum (h.map f).sum := by
  rw [← J.eq,map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map]
  exact hf

include q hc hw hr

theorem Precision.first_two (A : S) (hn : n+a+r ≤ (m-1)*a+s+1) :
    Match l h (fun x => π (slope r x) * (A*revQ π x)) ∧
    Match l h (fun x => π (slope r x) * (A*revQ π x)^2) := by
  refine ⟨((J.m1 q hc (by omega)).scale A).congr ?_,
    ((J.m2 q hc hr.le hw hn).scale (A^2)).congr ?_⟩
  · intro z _;ring
  intro z hz
  rw [show slope a z = 1 from top_deriv (q.maximal z hz),map_one];ring

include hp
theorem Precision.linear_sum (hn : n+a+r ≤ (m-1)*a+s+1) (hd : n ≤ 2*(a-r)) :
    Agree n (l.map (slope r)).sum (h.map (slope r)).sum := by
  obtain ⟨x,hx⟩ := q.exists_left
  obtain ⟨h₁,h₂⟩ := J.first_two q hc hr hw (π x.Q) hn
  apply J.pull
  refine match_two (g:=fun z => π x.Q * revQ π z) h₁ h₂ ?_
  intro z hz
  exact J.step (hp.layers.qagree q (Nat.sub_le ..) hz (by simp [hx])) 2 hd

theorem Precision.quadratic_sum (hn : n+a+a+r ≤ (m-1)*a+s+1) (hd : n ≤ 2*(a-r)+1) :
    Agree n (l.map fun z => slope r z^2).sum (h.map fun z => slope r z^2).sum := by
  obtain ⟨x,hx⟩ := q.exists_left
  let A := π x.Q
  let g := fun z => A * revQ π z
  let f := fun z => π (slope r z)
  obtain ⟨h₁,h₂⟩ := J.first_two q hc hr hw A (by omega)
  have h₃ : Match l h (fun z => f z*g z^3) := by
    refine ((J.m3 q hc hr.le hr.le hw hn).scale (A^3)).congr ?_
    intro z hz; rw [show slope a z = 1 from top_deriv (q.maximal z hz),map_one]
    unfold f g;ring
  have h₄ : Match l h (fun z => f z^2*g z^2) := by
    refine ((J.m2 q hc le_rfl hw (by omega)).scale (A^2)).congr ?_
    intro z _; unfold f g;ring
  have h₅ : Match l h (fun z => f z^2*g z^3) := by
    refine ((J.m3 q hc hr.le le_rfl hw (by omega)).scale (A^3)).congr ?_
    intro z hz; rw [show slope a z = 1 from top_deriv (q.maximal z hz),map_one]
    unfold f g;ring
  have hq (z) (hz : z ∈ l+h) := hp.layers.qagree q (Nat.sub_le ..) hz
    (show x ∈ l+h by simp [hx])
  have e₁ (z) (hz : z ∈ l+h) : (g z-1)^3 = 0 := J.step (hq z hz) 3 (by omega)
  have e₂ (z) (hz : z ∈ l+h) : (g z-1)^2*(f z^2-f z) = 0 := by
    have e := J.step_weighted (hq z hz) 2 hd (slope_bit (q.maximal z hz) hw hr)
    rwa [map_sub,map_pow] at e
  apply J.pull
  exact (match_square h₁ h₂ h₃ h₄ h₅ e₁ e₂).congr fun z _ => (map_pow π _ _).symm

end StanleyM3.M3
end

-- === StanleyM3.M3.SymmetricMarks ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

theorem bound_sum {f : RTree → R} (hl : ∀ x ∈ l, (wt (f x)).natDegree ≤ d) :
    (wt (l.map f).sum).natDegree ≤ d := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,map_add]
    exact natDegree_add_le_of_degree_le (hl _ (by simp)) (ih fun z hz => hl _ (by simp [hz]))

theorem sel_from_square {f : RTree → R} (h₁ : (l.map f).sum = (h.map f).sum)
    (h₂ : (l.map fun x => f x^2).sum = (h.map fun x => f x^2).sum) :
    sel f l 2 = sel f h 2 := by
  apply mul_left_cancel₀ (by norm_num : (2:R) ≠ 0)
  rw [sel_two,sel_two,h₁,h₂]

variable (q : Pair a m s l h u v) (hp : Prepared a r l h u v) (hr : r < a) (hc : Clear r u v)
include q hp hr hc
theorem Prepared.first_sym :
    sel (slope r) l 1 = sel (slope r) h 1 := by
  obtain ⟨_,hlt⟩ := q.room hp.layers
  have hm := q.three
  have h₂ := Nat.mul_le_mul_right a (show 2 ≤ m-1 by omega)
  have e := (precision (a-r+1)).linear_sum q hp hc hr (by omega) (by omega) (by omega)
  rw [sel_one,sel_one]
  exact e.eq_of_bound
    (Nat.lt_succ_of_le (bound_sum (fun x hx => slope_bound (q.left x hx) r)))
    (Nat.lt_succ_of_le (bound_sum (fun x hx => slope_bound (q.right x hx) r)))

theorem Prepared.second_sym_large (he : u ≠ v) (hm : 4 ≤ m) :
    sel (slope r) l 2 = sel (slope r) h 2 := by
  obtain ⟨hle,hlt⟩ := q.room hp.layers
  have h₂ := Nat.mul_le_mul_right a (show 3 ≤ m-1 by omega)
  have hd := Nat.mul_le_mul_right (a-r) hm
  have hs := (q.gap_small he).1
  have hv := (precision (2*(a-r)+1)).quadratic_sum q hp hc hr (by omega) (by omega) le_rfl
  have h₁ := hp.first_sym q hr hc
  rw [sel_one,sel_one] at h₁
  refine sel_from_square h₁ (hv.eq_of_bound ?_ ?_)
  · refine Nat.lt_succ_of_le (bound_sum ?_)
    intro x hx
    rw [map_pow,natDegree_pow,two_mul]
    have := slope_bound (q.left x hx) r;omega
  refine Nat.lt_succ_of_le (bound_sum ?_)
  intro x hx
  rw [map_pow,natDegree_pow,two_mul]
  have := slope_bound (q.right x hx) r;omega

theorem Prepared.second_sym (he : u ≠ v) (hs : r ≤ s ∨ 4 ≤ m) :
    sel (slope r) l 2 = sel (slope r) h 2 := by
  rcases hs with hs|hm
  · exact hp.sel_small q hr hs hc he q.three
  exact hp.second_sym_large q hr hc he hm

end StanleyM3.M3
end

-- === StanleyM3.M3.MarkPrecision ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)

theorem subst_deriv (hr : r ≠ a) (F : R) :
    pderiv r (subst a 0 F) = subst a 0 (pderiv r F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [subst]
  | add F G h g => rw [map_add,map_add,h,g,map_add,map_add]
  | mul_X F i h =>
    rw [map_mul,pderiv_mul,h,pderiv_mul,map_add,map_mul,map_mul]
    by_cases e : i = a
    · subst i; rw [subst_at,map_zero,pderiv_X_of_ne hr.symm,map_zero]
    rw [subst_ne _ e]
    by_cases e' : i = r
    · subst i;rw [pderiv_X_self,map_one]
    rw [pderiv_X_of_ne e',map_zero]

theorem subst_pd (hr : r ≠ a) (F : R) (t : ℕ) :
    pd r t (subst a 0 F) = subst a 0 (pd r t F) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [pd_succ,ih,subst_deriv hr,pd_succ]

theorem subst_layer (F : R) (a i : ℕ) :
    layer (subst a 0 F) i = subst a 0 (layer F i) := by
  induction F using MvPolynomial.induction_on generalizing i with
  | C c => cases i <;> simp [layer,subst,wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
  | add F G h g => rw [map_add,Connected.layer_add,h,g,Connected.layer_add,map_add]
  | mul_X F j h =>
    rw [map_mul,layer_mul_p]
    by_cases e : j = a
    · subst j; rw [subst_at,mul_zero]
      split <;> simp [layer]
    rw [subst_ne _ e,layer_mul_p,h]
    split <;> simp [subst_ne _ e]

theorem Agree.drop_mark (h : Agree n F G) (a : ℕ) :
    Agree n (subst a 0 F) (subst a 0 G) := by
  intro i hi; rw [subst_layer,subst_layer,h i hi]

theorem mix_mark (hr : r < a) (t j : ℕ) (F : R) :
    subst a 0 (mix a r j t F) = j.factorial • pd r t ((mark a F).coeff j) := by
  have h : subst a 0 (pd a j F) = j.factorial • (mark a F).coeff j := by
    rw [← mark_eval,mark_pd,← coeff_zero_eq_eval_zero,coeff_iterate_derivative]
    simp [Nat.descFactorial_self]
  rw [mix,← subst_pd hr.ne,h,pd_smul]

variable {t : ℕ}
theorem Pair.mark_prec (q : Pair a m s l h u v) (hr : r < a) (hc : Clear r u v)
    (hh : a < 2*r) (he : u ≠ v) (heq : sel (slope r) l t = sel (slope r) h t) (j : ℕ) :
    Agree (gap l h u v) (pd r t (col a l h u v j)) 0 := by
  have hv : Agree (gap l h u v) (mix a r j t (delta l h u v)) 0 := by
    rcases lt_trichotomy (j+t) m with h|h|h
    · apply agree_zero.mpr
      intro i hi
      have h₁ := Nat.mul_le_mul_right a (show j+t ≤ m-1 by omega)
      rw [Nat.add_mul] at h₁
      have h₂ := Nat.mul_le_mul_left t hr.le
      have h₃ := (q.gap_small he).1
      exact q.mix_low (by omega)
    · exact q.mixed_gap hr.le hc hh h he heq
    rw [q.mixed_over hr.le hc hh h]
    exact Agree.refl _ _
  have h := hv.drop_mark a
  rw [mix_mark hr,map_zero,← smul_zero j.factorial] at h
  exact h.cancel_smul (Nat.factorial_ne_zero j)


def Flat (r n : ℕ) (F : R) := ∀ t ≤ 2, Agree n (pd r t F) 0

theorem Flat.mul (h : Flat r n F) (G : R) : Flat r n (F*G) := by
  have h₀ := h 0 (by decide)
  have h₁ : Agree n (pderiv r F) 0 := h 1 (by decide)
  have h₂ : Agree n (pderiv r (pderiv r F)) 0 := h 2 le_rfl
  intro t ht
  rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl
  · exact h₀.vanish_left _
  · change Agree n (pderiv r (F*G)) 0
    rw [pderiv_mul]
    exact (h₁.vanish_left _).vanish_add (h₀.vanish_left _)
  change Agree n (pderiv r (pderiv r (F*G))) 0
  rw [pderiv_mul,map_add,pderiv_mul,pderiv_mul]
  exact ((h₂.vanish_left _).vanish_add (h₁.vanish_left _)).vanish_add
    ((h₁.vanish_left _).vanish_add (h₀.vanish_left _))

theorem Flat.add (h : Flat r n F) (g : Flat r n G) : Flat r n (F+G) := by
  intro t ht;rw [pd_add];exact (h t ht).vanish_add (g t ht)

theorem Flat.eval {f : R[X]} (h : ∀ i, Flat r n (f.coeff i)) (G : R) :
    Flat r n (f.eval G) := by
  rw [eval_eq_sum_range]
  induction f.natDegree+1 with
  | zero =>
    rw [Finset.range_zero,Finset.sum_empty]
    intro t _; rw [pd_zero_poly]; exact Agree.refl _ _
  | succ k ih =>
    rw [Finset.sum_range_succ]; exact ih.add ((h k).mul _)

theorem Flat.cancel (h : Flat r n (F*G)) (hz : pderiv r G = 0) (hg : Starts 0 G) :
    Flat r n F := by
  intro t ht
  have e := h t ht
  rw [mul_comm,pd_const_mul hz,mul_comm] at e
  exact Agree.cancel (H:=G) (by rw [zero_mul];exact e) hg

theorem Prepared.regular_product (q : Pair a m s l h u v)
    (hp : Prepared a r l h u v) (hr : r < a) (hc : Clear r u v)
    (he : u ≠ v) (hs : r ≤ s ∨ 4 ≤ m) (hx : x ∈ l) :
    Flat r (gap l h u v) (h.map fun y => tailQ y-tailQ x).prod := by
  have hh := (q.room hp.layers).2
  have hv (t) (ht : t ≤ 2) : sel (slope r) l t = sel (slope r) h t := by
    rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl
    · rw [sel_zero,sel_zero]
    · exact hp.first_sym q hr hc
    exact hp.second_sym q hr hc he hs
  have hf : ∀ j, Flat r (gap l h u v) ((mark a (delta l h u v)).coeff j) :=
    fun j t ht => q.mark_prec hr hc (by omega) he (hv t ht) _
  have h' := Flat.eval hf (-tailQ x)
  rw [mark_eval,delta,map_sub,map_mul,true_root hx (q.left x hx),zero_mul,zero_sub,map_mul,
    (HFT.forest_low q.smallR).subst_eq,other_product q.right,← mul_neg_one] at h'
  exact (h'.cancel (by simp) (starts_zero.mpr (by simp [layer]))).cancel
    (Connected.pderiv_forest (fun z hz => hc z (by simp [hz]))) (forest_start _)

end StanleyM3.M3
end

-- === StanleyM3.M3.Squares ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

theorem leading_product (h : Agree n F 0) (g : Agree m G 0) :
    layer (F*G) (n+m) = layer F n * layer G m := by
  rw [layer,map_mul,coeff_mul,Finset.sum_eq_single_of_mem (n,m) (by simp)]
  · rfl
  rintro ⟨i,j⟩ hi he
  simp only [Finset.mem_antidiagonal,ne_eq,Prod.mk.injEq] at hi he
  by_cases hn : i < n
  · rw [show (wt F).coeff i = 0 from layers_agree h hn,zero_mul]
  rw [show (wt G).coeff j = 0 from layers_agree g (by omega),mul_zero]

inductive Squares : R → Prop
  | term (A : R) : Squares (A^2)
  | add {F G : R} : Squares F → Squares G → Squares (F+G)

theorem Squares.mul (h : Squares F) (A : R) : Squares (F*A^2) := by
  induction h with
  | term B => rw [← mul_pow];exact .term _
  | add _ _ hf hg => rw [add_mul];exact .add hf hg

def PositiveLead (F : R) := ∀ i, Agree i F 0 → ∀ φ : ℕ → ℚ, 0 ≤ MvPolynomial.eval φ (layer F i)

theorem PositiveLead.split (hf : PositiveLead F) (hg : PositiveLead G)
    (h : Agree i (F+G) 0) : Agree i F 0 ∧ Agree i G 0 := by
  induction i with
  | zero => exact ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ i ih =>
    obtain ⟨ha,hb⟩ := ih (h.mono (Nat.le_succ i))
    have he := layers_agree h (show i < i+1 by omega)
    rw [Connected.layer_add] at he
    have ea : layer F i = 0 := by
      apply MvPolynomial.funext
      intro φ
      have hφ := congrArg (MvPolynomial.eval φ) he
      rw [map_add,map_zero] at hφ
      rw [map_zero]
      exact le_antisymm ((le_add_of_nonneg_right (hg i hb φ)).trans_eq hφ) (hf i ha φ)
    rw [ea,zero_add] at he
    constructor
    · refine agree_zero.mpr fun j hj => ?_
      rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|lt
      · exact ea
      exact layers_agree ha lt
    refine agree_zero.mpr fun j hj => ?_
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|lt
    · exact he
    exact layers_agree hb lt

theorem Squares.lead (h : Squares F) : PositiveLead F := by
  induction h with
  | term A =>
    intro i hi φ
    rw [sq] at hi ⊢
    by_cases e : A = 0
    · simp [e,layer]
    have hA := starts e
    have hs := hA.mul hA
    have hl := hi.le_first hs.ne
    rw [hs.first_eq] at hl
    rcases hl.eq_or_lt with rfl|lt
    · rw [leading_product hA.1 hA.1,map_mul];exact mul_self_nonneg _
    rw [layers_agree hs.1 lt,map_zero]
  | add _ _ hf hg =>
    intro i hi φ
    obtain ⟨ha,hb⟩ := hf.split hg hi
    rw [Connected.layer_add,map_add]
    exact add_nonneg (hf i ha φ) (hg i hb φ)

theorem Squares.left (hf : Squares F) (hg : Squares G) (h : Agree i (F+G) 0) :
    Agree i F 0 := (hf.lead.split hg.lead h).1

theorem cancel_power (h : Agree (2*n) (F^2) 0) : Agree n F 0 := by
  by_cases he : F = 0
  · subst F;exact Agree.refl _ _
  have hh := (starts he).pow 2
  have e := h.le_first hh.ne
  rw [hh.first_eq] at e
  exact (starts he).1.mono (by omega)

open MvPolynomial (pderiv)

theorem curvature {ι : Type} {s : Multiset ι} {f : ι → R}
    (h : ∀ i ∈ s, pderiv r (pderiv r (f i)) = 0) :
    Squares (L2 r r (s.map f).prod) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,L2_linear (by simp),← sq]
    exact .term _
  | cons i s ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,L2_mul,L2_linear (h _ (by simp)),← sq]
    exact .add ((Squares.term _).mul _) ((ih fun j hj => h j (by simp [hj])).mul _)

theorem regular_factor (hs : Starts m F) (hg : Starts n G)
    (hF : pderiv r (pderiv r F) = 0) (hG : Squares (L2 r r G))
    (h : Flat r (m+n) (F*G)) : Agree m (pderiv r F) 0 := by
  have h₁ : Agree (m+n) (pderiv r (F*G)) 0 := h 1 (by decide)
  have h₂ : Agree (m+n) (pderiv r (pderiv r (F*G))) 0 := h 2 le_rfl
  have hh : Agree (2*(m+n)) (L2 r r (F*G)) 0 := by
    rw [L2,sub_eq_add_neg,two_mul]
    exact (h₁.vanish_mul h₁).vanish_add (((hs.mul hg).1.vanish_mul h₂).vanish_neg)
  rw [L2_mul,L2_linear hF,← sq] at hh
  have hz := ((Squares.term _).mul _).left (hG.mul _) hh
  rw [← mul_pow] at hz
  have hv := cancel_power hz
  by_cases he : pderiv r F = 0
  · rw [he];exact Agree.refl _ _
  have hi := (starts he).mul hg
  have e := hv.le_first hi.ne
  rw [hi.first_eq] at e
  exact (starts he).1.mono (by omega)

end StanleyM3.M3
end

-- === StanleyM3.M3.Regular ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_X_of_ne)
variable {z : RTree}

theorem slope_tail (hx : x.order = a) (hr : r < a) : pderiv r (tailQ x) = slope r x := by
  rw [tailQ,map_sub,p,hx,pderiv_X_of_ne hr.ne',sub_zero]; rfl

def Regular (r : ℕ) (l h : Multiset RTree) :=
  ∀ x ∈ l, ∀ y ∈ h, Agree (rho x y) (slope r y) (slope r x)

theorem Prepared.regular (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hr : r < a) (hc : Clear r u v) (he : u ≠ v) (hs : r ≤ s ∨ 4 ≤ m) :
    Regular r l h := by
  intro x hx y hy
  have hh : a < 2*r := by have := (q.room hp.layers).2; omega
  have hflat := hp.regular_product q hr hc he hs hx
  have hz (z) (hz : z ∈ h) :
      pderiv r (pderiv r (tailQ z-tailQ x)) = 0 := by
    rw [map_sub,slope_tail (q.right z hz) hr,slope_tail (q.left x hx) hr,map_sub,
      slope_const (q.right z hz) hh,slope_const (q.left x hx) hh,sub_self]
  have hρ (z) (hz : z ∈ h) := rho_start (q.left x hx) (q.right z hz) (q.separate hx hz)
  have hf := hρ y hy
  obtain ⟨w,ew⟩ := Multiset.exists_cons_of_mem hy
  have sub (z) (hz : z ∈ w) : z ∈ h := by rw [ew]; exact Multiset.mem_cons_of_mem hz
  have hg := starts_prod (s:=w) (f:=fun z => tailQ z-tailQ x) (n:=rho x)
    (fun z hz => hρ z (sub _ hz))
  have hh' := curvature (s:=w) (r:=r) (f:=fun z => tailQ z-tailQ x)
    (fun z h => hz z (sub _ h))
  rw [← q.row_sum hx,ew,Multiset.map_cons,Multiset.sum_cons,Multiset.map_cons,
    Multiset.prod_cons] at hflat
  have e := regular_factor hf hg (hz y hy) hh' hflat
  rwa [map_sub,slope_tail (q.right y hy) hr,slope_tail (q.left x hx) hr,agree_sub] at e

theorem slope_low (hx : x.order = a) (hy : y.order = a) (hr : r < a) (hr' : 0 < r)
    (h : Agree (a-r) (slope r y) (slope r x)) :
    slope r y - slope r x = layer (y.P-x.P) (a-r) := by
  have e (z : RTree) (hz : z.order = a) :
      slope r z = layer z.P (a-r) + pderiv r z.P + complete (a-r) (pderiv r z.P) := by
    have hh := Connected.pderiv_Q z (j:=z.order-r) (by omega)
    rw [hz,Nat.sub_sub_self hr.le] at hh;exact hh
  have h₁ : Agree (a-r) (pderiv r y.P) (pderiv r x.P) := by
    intro i hi
    have eq (z : RTree) (hz : z.order = a) : layer (slope r z) i = layer (pderiv r z.P) i := by
      rw [e z hz,Connected.layer_add,Connected.layer_add,layer_pure_zero (layer_pure _ _) hi.ne,
        layer_pure_zero (complete_pure _ _) hi.ne,zero_add,add_zero]
    rw [← eq y hy,← eq x hx,h i hi]
  have h₂ := h₁.eq_of_bound (show (wt (pderiv r y.P)).natDegree < a-r by
    have := pd_bound (Nat.le_sub_one_of_lt (y.P_degree.trans_eq hy)) r;omega)
    (show (wt (pderiv r x.P)).natDegree < a-r by
    have := pd_bound (Nat.le_sub_one_of_lt (x.P_degree.trans_eq hx)) r;omega)
  rw [e y hy,e x hx,h₂,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
  simp [layer]


theorem Pair.row_min (q : Pair a m s l h u v) (hx : x ∈ l) (hy : y ∈ h) (hl : Layers (l+h) d) :
    d ≤ rho x y :=
  (agree_sub.mpr (hl.cross hx hy).symm).le_first (sub_ne_zero.mpr (fun he =>
    q.separate hx hy (P_injective he.symm)))

theorem Regular.diff (hr : r < a) (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hreg : Regular r l h) (hx : x ∈ l) (hy : y ∈ h) :
    slope r y - slope r x = layer (y.P-x.P) (a-r) := by
  have := (q.room hp.layers).2
  exact slope_low (q.left x hx) (q.right y hy) hr (by omega)
    ((hreg x hx y hy).mono (q.row_min hx hy hp.layers))

theorem Regular.tangent (hr : r < a) (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hreg : Regular r l h) (hx : x ∈ l) (hy : y ∈ h) :
    Tangent r (rho x y) (if rho x y = a-r then 1 else 0) (tailQ y-tailQ x) := by
  have hh := q.separate hx hy
  have hs := rho_start (q.left _ hx) (q.right _ hy) hh
  have hm := q.row_min hx hy hp.layers
  have hv := starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun e => hh (P_injective e.symm)))
  refine ⟨hs.1,?_⟩
  rw [map_sub,slope_tail (q.right _ hy) hr,slope_tail (q.left _ hx) hr,hreg.diff hr q hp hx hy]
  split
  · rename_i he
    rw [one_smul]
    apply Agree.trans _ ((((tail_prefix (q.right y hy)).sub (tail_prefix (q.left x hx))).symm).mono
      (rho_lt (q.left x hx) (q.right y hy) hh))
    intro i hi
    rw [layer,layer_pure,coeff_C_mul_X_pow]
    split
    · subst i; rfl
    exact (layers_agree hv.1 (show i < rho x y by omega)).symm
  · rw [zero_smul,layers_agree hv.1 (show a-r < rho x y by omega)]
    exact Agree.refl _ _

theorem Regular.constant (hr : r < a) (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hreg : Regular r l h) :
    Common (l+h) (fun x => layer (slope r x) 0) := by
  apply q.cross_common
  intro x hx y hy
  exact (hreg x hx y hy).symm 0 (lt_of_lt_of_le (by omega : 0 < a-r) (q.row_min hx hy hp.layers))

end StanleyM3.M3
end

-- === StanleyM3.M3.Boundary ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_pow)

theorem root_boundary {f : R[X]} (hm : 0 < m) (hd : f.natDegree ≤ m)
    (ht : pderiv r (f.coeff m) = 0)
    (hf : ∀ i < m, Agree n (f.coeff i) 0)
    (hg : ∀ i < m-1, Agree n (pderiv r (f.coeff i)) 0) (A : R) :
    Agree n (pderiv r (f.eval A))
      ((pderiv r (f.coeff (m-1)) + f.coeff m * (m • pderiv r A)) * A^(m-1)) := by
  have e : Agree n (pderiv r (∑ i ∈ Finset.range (m-1), f.coeff i*A^i)) 0 := by
    rw [map_sum]
    apply agree_sum_zero
    intro i hi
    have := Finset.mem_range.mp hi
    rw [pderiv_mul]
    exact ((hg _ this).vanish_left _).vanish_add ((hf _ (by omega)).vanish_left _)
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.sum_range_succ]
  have hv : ∑ i ∈ Finset.range m, f.coeff i*A^i =
      (∑ i ∈ Finset.range (m-1), f.coeff i*A^i)+f.coeff (m-1)*A^(m-1) := by
    rw [← Finset.sum_range_succ,Nat.sub_add_cancel hm]
  rw [hv,map_add,map_add,pderiv_mul,pderiv_mul,ht,zero_mul,zero_add,pderiv_pow (n:=m)]
  have h₁ := (hf (m-1) (by omega)).vanish_left (pderiv r (A^(m-1)))
  have he : (pderiv r (f.coeff (m-1)) + f.coeff m * (m • pderiv r A)) * A^(m-1) =
      0+(pderiv r (f.coeff (m-1))*A^(m-1)+0)+f.coeff m*(m*A^(m-1)*pderiv r A) := by
    rw [nsmul_eq_mul];ring
  rw [he]
  exact (e.add ((Agree.refl _ _).add h₁)).add (Agree.refl _ _)

theorem tail_sum_deriv (hr : r < a) (hl : ∀ x ∈ l, x.order = a) :
    pderiv r (l.map tailQ).sum = sel (slope r) l 1 := by
  rw [sel_one,map_multiset_sum,Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl (fun x hx => slope_tail (hl x hx) hr)

theorem Agree.summed {f g : RTree → R} (h : ∀ x ∈ l, Agree n (f x) (g x)) :
    Agree n (l.map f).sum (l.map g).sum := by
  induction l using Multiset.induction_on with
  | empty => exact Agree.refl _ _
  | cons x l ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact (h x (by simp)).add (ih fun z hz => h z (by simp [hz]))

variable (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
  (hr : r < a) (hc : Clear r u v) (he : u ≠ v) (hg : Regular r l h)
include q hp hr hc he hg
theorem Prepared.boundary (hx : x ∈ l) :
    Agree (gap l h u v + 1) (pderiv r (h.map fun y => tailQ y-tailQ x).prod) 0 := by
  have hz₁ := Connected.pderiv_forest (s:=u) fun z hz => hc z (by simp [hz])
  have hz₂ := Connected.pderiv_forest (s:=v) fun z hz => hc z (by simp [hz])
  have ht : pderiv r (col a l h u v m) = 0 := by rw [q.col_top,map_sub,hz₁,hz₂,sub_self]
  have hs := (q.gap_small he).1
  have hlow (j : ℕ) (hj : j < m) : Agree (gap l h u v+1) (col a l h u v j) 0 := by
    have h₁ := Nat.mul_le_mul_left a (show j ≤ m-1 by omega)
    rw [mul_comm a (m-1)] at h₁
    exact (q.col_low j).mono (by omega)
  have hlow' (j : ℕ) (hj : j < m-1) : Agree (gap l h u v+1) (pderiv r (col a l h u v j)) 0 :=
    (q.col_deriv hj hr.le).mono (by omega)
  have hv := root_boundary (by have := q.three;omega : 0 < m) q.degree ht hlow hlow' (-tailQ x)
  change Agree _ (pderiv r _) ((pderiv r (col a l h u v (m-1)) +
    col a l h u v m * (m • pderiv r (-tailQ x))) * _) at hv
  rw [mark_eval,delta,map_sub,map_mul,true_root hx (q.left x hx),zero_mul,zero_sub,map_mul,
    (HFT.forest_low q.smallR).subst_eq,other_product q.right,map_neg,pderiv_mul,
    hz₂,mul_zero,add_zero,q.col_top,q.col_second,map_sub,pderiv_mul,pderiv_mul,
    hz₁,hz₂,mul_zero,mul_zero,add_zero,add_zero,tail_sum_deriv hr q.left,
    tail_sum_deriv hr q.right,← hp.first_sym q hr hc,← mul_sub,map_neg,slope_tail (q.left x hx) hr,
    mul_comm (sel _ _ _),← mul_add] at hv
  have hzero : Agree 1 (sel (slope r) l 1 + m • -slope r x) 0 := by
    have hh : Agree 1 (l.map (slope r)).sum (l.map fun _ => slope r x).sum :=
      Agree.summed fun z hz i hi => by
        rw [show i=0 by omega]
        exact hg.constant hr q hp z (by simp [hz]) x (by simp [hx])
    rw [Multiset.map_const',Multiset.sum_replicate,q.lenL] at hh
    rw [sel_one,smul_neg,← sub_eq_add_neg,agree_sub]
    exact hh
  have hh := (hv.trans (((q.gap_small he).2.1.vanish_mul hzero).vanish_left _)).vanish_neg
  rw [neg_neg] at hh
  exact Agree.cancel (H:=forest v) (by rw [zero_mul];exact hh) (forest_start v)

end StanleyM3.M3
end

-- === StanleyM3.M3.Pass ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv)

variable (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
  (hr : r < a) (he : u ≠ v)
include q hp hr he

theorem Prepared.advance_regular (hg : Regular r l h) :
    Common (l+h) (fun x => layer x.P (a-r)) ∧ Common (l+h) (slope r) := by
  have hc : Clear r u v := Connected.small_below q hp
  have hv : Common (l+h) (fun x => layer x.P (a-r)) := by
    apply q.cross_common
    intro x hx y hy
    let b := fun z => if rho x z = a-r then 1 else 0
    have hh := Tangent.product (s:=h) (f:=fun z => tailQ z-tailQ x) (n:=rho x) (b:=b)
      (r:=r) (fun z hz => hg.tangent hr q hp hx hz)
    rw [q.row_sum hx] at hh
    have hz := hh.zero (q.genuine hx) (hp.boundary q hr hc he hg hx)
    have h₀ := starts (sub_ne_zero.mpr (show y.P ≠ x.P from
      fun e => q.separate hx hy (P_injective e.symm)))
    rcases (q.row_min hx hy hp.layers).eq_or_lt with e|e
    · obtain ⟨w,ew⟩ := Multiset.exists_cons_of_mem hy
      rw [ew,Multiset.map_cons,Multiset.sum_cons,show b y=1 by simp [b,e]] at hz
      omega
    exact (agree_sub.mp h₀.1 (a-r) e).symm
  refine ⟨hv,q.cross_common ?_⟩
  intro x hx y hy
  symm
  rw [← sub_eq_zero,hg.diff hr q hp hx hy]
  rw [show layer (y.P-x.P) (a-r) = layer y.P (a-r) - layer x.P (a-r) by simp [layer]]
  exact sub_eq_zero.mpr (hv y (by simp [hy]) x (by simp [hx]))

theorem Prepared.pass (hs : r ≤ s ∨ 4 ≤ m ∨ Regular r l h) :
    Prepared a (r-1) l h u v := by
  have hc : Clear r u v := Connected.small_below q hp
  have hg : Regular r l h := by
    rcases hs with h|h|h
    · exact hp.regular q hr hc he (.inl h)
    · exact hp.regular q hr hc he (.inr h)
    exact h
  obtain ⟨h₁,h₂⟩ := hp.advance_regular q hr he hg
  refine ⟨fun x hx => Nat.le_sub_one_of_lt (hc x hx),?_,?_⟩
  · intro i hi
    by_cases e : i = a-r
    · rwa [e]
    exact hp.layers i (by omega)
  intro i hi
  by_cases e : i = a-r
  · rw [e,Nat.sub_sub_self hr.le]
    exact h₂
  exact hp.marked i (by omega)

end StanleyM3.M3
end

-- === StanleyM3.M3.Global ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

/-- An initial interval of common layers and marks excludes every direct
smaller branch at a position in this interval. -/
theorem Pair.prepared (q : Pair a m s l h u v) (hl : Layers (l+h) k)
    (hm : Marked a (l+h) k) : Prepared a (a-k) l h u v := by
  suffices aux : ∀ i ≤ k, Prepared a (a-i) l h u v from aux k le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.sub_zero]
    refine ⟨?_, fun j hj => hl j (by omega), fun j hj => hm j (by omega)⟩
    intro x hx
    exact (Multiset.mem_add.mp hx).elim (fun h => (q.smallL _ h).le) (fun h => (q.smallR _ h).le)
  | succ i ih =>
    intro hi
    refine ⟨fun x hx => ?_,fun j hj => hl _ (by omega),fun j hj => hm _ (by omega)⟩
    have e := Connected.small_below q (ih (by omega)) x hx
    omega

theorem Prepared.barrier (q : Pair a m s l h u v) (hp : Prepared a r l h u v)
    (hr : r < a) (he : u ≠ v) : s < r ∧ m = 3 := by
  have ht := q.three
  by_contra! hn
  have hb : r ≤ s ∨ 4 ≤ m := by omega
  clear hn
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases hz : r = 0
    · have := (q.room hp.layers).2
      omega
    exact ih (r-1) (by omega) (hp.pass q hr he (hb.imp_right Or.inl)) (by omega) (by omega)

theorem Comparison.small_lt (q : Comparison a m s c l h u v) : s < c := by
  by_cases he : u = v
  · exact q.lt_of_common he
  exact ((q.startH he).1.barrier q.toPair q.smaller he).1

theorem Comparison.three_of_ne (q : Comparison a m s c l h u v) (he : u ≠ v) : m = 3 :=
  ((q.startH he).1.barrier q.toPair q.smaller he).2

theorem Comparison.active (q : Comparison a m s c l h u v) (he : u ≠ v) (hk : 0 < k)
    (hl : Layers (l+h) k) (hm : Marked a (l+h) k) : s < a-k :=
  ((q.prepared hl hm).barrier q.toPair (by have := q.pos;omega) he).1

/-- The global reduction, including both alternatives of the master bound. -/
theorem Comparison.master (q : Comparison a m s c l h u v) (hl : Layers (l+h) k) :
    s < c ∧ c < a ∧ m*k ≤ gap l h u v ∧
    ((u = v ∧ Starts (gap l h u v) ((l.map P).sum-(h.map P).sum) ∧ gap l h u v < a) ∨
     (u ≠ v ∧ m = 3 ∧ Starts (gap l h u v) (forest u-forest v) ∧ gap l h u v < s)) := by
  refine ⟨q.small_lt,q.smaller,(q.room hl).1,?_⟩
  by_cases e : u = v
  · refine .inl ⟨e,?_,q.gap_lt⟩
    unfold gap discrepancy
    rw [ite_eq_left e]
    exact starts (sub_ne_zero.mpr (q.big_first e).1)
  exact .inr ⟨e,q.three_of_ne e,(q.gap_small e).2,(q.gap_small e).1⟩

end StanleyM3.M3
end

-- === StanleyM3.M3.Raise ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open MvPolynomial (pderiv pderiv_mul pderiv_pow pderiv_comm)
variable {t : ℕ} {f : R → R}

def raise (d i : ℕ) (f : R → R) (F : R) :=
  d * pderiv i F * f F - F * pderiv i (f F)

theorem Rule.raise (h : Rule f d) (i : ℕ) :
    Rule (M3.raise d i f) (d+1) := by
  intro F G
  by_cases hd : d = 0
  · subst d; simp only [M3.raise,h F G,pow_zero,map_add,mul_one,zero_mul,
      Nat.cast_zero,zero_add,pow_one];ring
  simp only [M3.raise,h F G,pderiv_mul,map_add,pderiv_pow]
  conv_lhs =>
    rw [show F^d = F^(d-1)*F from (pow_sub_one_mul hd _).symm,
      show G^d = G^(d-1)*G from (pow_sub_one_mul hd _).symm]
  rw [pow_succ,pow_succ,show F^d = F^(d-1)*F from (pow_sub_one_mul hd _).symm,
    show G^d = G^(d-1)*G from (pow_sub_one_mul hd _).symm]
  ring

/-- A logarithmic derivative with j marks, t of them at size r. -/
structure Formula (a r j t : ℕ) (f : R → R) : Prop where
  rule : Rule f j
  loss : ∀ {n F G}, Agree n F G → Agree (n-j*a) (f F) (f G)
  value : ∀ x : RTree, x.order = a →
    f x.Q = ((j-1).factorial:R) * slope r x^t

theorem Formula.base (a r : ℕ) : Formula a r 1 0 (pderiv a) where
  rule := deriv_rule _
  loss := fun h => by rw [one_mul];exact h.pd a
  value := fun x hx => by rw [top_deriv hx];simp

theorem Formula.other (hr : r ≤ a) : Formula a r 1 1 (pderiv r) where
  rule := deriv_rule _
  loss := fun h => by rw [one_mul];exact (h.pd r).mono (by omega)
  value := fun x _ => by simp [slope]

theorem Formula.step (h : Formula a r j t f) (hi : r ≤ i) (hi' : i ≤ a)
    (hh : a < 2*r) (hj : 0 < j)
    (hc : ∀ x : RTree, x.order = a → slope i x = slope r x^k) :
    Formula a r (j+1) (t+k) (raise j i f) where
  rule := h.rule.raise i
  loss := by
    intro n F G he
    simp only [Nat.succ_mul, M3.raise]
    exact (((Agree.refl _ _).mul ((he.pd i).mono (by omega))).mul
      ((h.loss he).mono (by omega))).sub ((he.mono (by omega)).mul
        (((h.loss he).pd i).mono (by omega)))
  value := by
    intro x hx
    have hv : pderiv i (slope r x) = 0 := slope_zeroth hx hh hi
    have h₀ : pderiv i (((j-1).factorial:R) * slope r x ^ t) = 0 := by
      rw [pderiv_mul,pderiv_pow,hv]
      simp
    have h₁ : (j.factorial:R) = (j:R)*((j-1).factorial:R) := by
      exact_mod_cast (Nat.mul_factorial_pred hj.ne').symm
    rw [M3.raise,h.value x hx,h₀,show pderiv i x.Q = _ from hc x hx,
      Nat.add_sub_cancel,h₁,pow_add]
    ring

theorem formula_exists (hr : r ≤ a) (hh : a < 2*r) (hj : 0 < j) (ht : t ≤ j) :
    ∃ f, Formula a r j t f := by
  induction j generalizing t with
  | zero => omega
  | succ j ih =>
    by_cases h : j = 0
    · subst j
      rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
      · exact ⟨_, Formula.base ..⟩
      exact ⟨_, Formula.other hr⟩
    rcases ht.eq_or_lt with e|e
    · subst t
      obtain ⟨f,hf⟩ := ih (by omega) (t:=j) le_rfl
      exact ⟨_,hf.step le_rfl hr hh (by omega) (fun x _ => (pow_one (slope r x)).symm)⟩
    obtain ⟨f,hf⟩ := ih (by omega) (Nat.le_of_lt_succ e)
    exact ⟨_,hf.step hr le_rfl hh (by omega) (k:=0)
      (fun x hx => by rw [pow_zero];exact top_deriv hx)⟩


variable {S : Type} [CommRing S] {π : R →+* S}

theorem factorial_unit (π : R →+* S) (j : ℕ) : IsUnit (π (j.factorial:R)) := by
  have hh := (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero (R:=ℚ) |>.mpr (Nat.factorial_ne_zero j)))
  simpa only [map_natCast] using (hh.map (algebraMap ℚ R)).map π

theorem Precision.log_moment (J : Precision n π) (q : Pair a m s l h u u)
    (hr : r ≤ a) (hh : a < 2*r) (hj : 0 < j) (ht : t ≤ j)
    (hc : j*a+n ≤ (m-1)*a+s+1) :
    Match l h (fun x => π (slope r x)^t * revQ π x^j) := by
  obtain ⟨f,hf⟩ := formula_exists hr hh hj ht
  have e := (q.cancel rfl).2
  have he := J.eq.mpr ((hf.loss e).mono (show n ≤ _ by omega))
  have eg := J.eq.mpr (e.mono (show n ≤ _ by omega))
  have eq (b : Multiset RTree) : π (f (forest b)) =
      π (forest b)^j * (b.map fun x => π (f x.Q)*revQ π x^j).sum :=
    hf.rule.unit_sum π J.attach _
  rw [eq l,eq h,← eg] at he
  apply Match.cancel (factorial_unit π (j-1))
  refine Match.congr ((J.unit l).pow j |>.mul_left_cancel he) ?_
  intro x hx
  rw [hf.value x (q.maximal x hx),map_mul,map_pow,mul_assoc]

end StanleyM3.M3
end

-- === StanleyM3.M3.ClassSplit ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open scoped Classical

/-- One matched class and a short annihilating list of all other labels.
The list can contain repetitions. One occurrence of a repeated *other*
label is dropped so there are enough positive power sums left. -/
structure ClassSplit (f : RTree → R) (l h : Multiset RTree) where
  base : RTree
  ls : Multiset RTree
  hs : Multiset RTree
  lt : Multiset RTree
  ht : Multiset RTree
  mask : Multiset R
  onL : base ∈ ls
  left : l = ls+lt
  right : h = hs+ht
  sizes : ls.card = hs.card
  extra : 2 ≤ ht.card
  degree : mask.card+1 = ht.card
  same : ∀ y ∈ ls+hs, f y = f base
  hit : ∀ y ∈ lt+ht, f y ∈ mask
  off : f base ∉ mask
  actual : ∀ z ∈ mask, ∃ y ∈ h, f y = z

theorem class_split {f : RTree → R}
    (hm : l.map f = h.map f) (hn : ¬Common (l+h) f) (hd : ¬(l.map f).Nodup) :
    Nonempty (ClassSplit f l h) := by
  rw [Multiset.nodup_iff_count_le_one] at hd
  push Not at hd
  obtain ⟨b,hb⟩ := hd
  have hv : ∃ x ∈ l, f x ≠ b := by
    by_contra! bad
    apply hn
    have all (z) (hz : z ∈ l+h) : f z = b := by
      have h₀ : f z ∈ l.map f := by
        rcases Multiset.mem_add.mp hz with h|h
        · exact Multiset.mem_map_of_mem _ h
        rw [hm]; exact Multiset.mem_map_of_mem _ h
      obtain ⟨y,hy,he⟩ := Multiset.mem_map.mp h₀
      exact he.symm.trans (bad y hy)
    exact fun x hx y hy => (all _ hx).trans (all _ hy).symm
  obtain ⟨x,hx,hne⟩ := hv
  let p := fun z : R => z = f x
  let neg := fun z : R => ¬p z
  let s := l.filter (p ∘ f)
  let t := h.filter (p ∘ f)
  let u := l.filter (neg ∘ f)
  let v := h.filter (neg ∘ f)
  have hmap (p : R → Prop) [DecidablePred p] :
      (l.filter (p ∘ f)).map f = (h.filter (p ∘ f)).map f := by
    rw [← Multiset.filter_map,← Multiset.filter_map,hm]
  have hs : s.card = t.card := by
    simpa only [Multiset.card_map,s,t] using congrArg Multiset.card (hmap p)
  have hmv : u.map f = v.map f := hmap neg
  have hc : 1 < (v.map f).count b := by
    change 1 < ((h.filter (neg ∘ f)).map f).count b
    rw [← Multiset.filter_map,Multiset.count_filter,ite_eq_left (show neg b from hne.symm),← hm]
    exact hb
  obtain ⟨w,hw⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp
    (show 0 < (v.map f).count b by omega))
  rw [hw,Multiset.count_cons_self] at hc
  have hw' : b ∈ w := Multiset.count_pos.mp (by omega)
  have hc' := congrArg Multiset.card hw
  rw [Multiset.card_map,Multiset.card_cons] at hc'
  have := Multiset.card_pos_iff_exists_mem.mpr ⟨b,hw'⟩
  refine ⟨⟨x,s,t,u,v,w,Multiset.mem_filter.mpr ⟨hx,rfl⟩,(Multiset.filter_add_not (p ∘ f) l).symm,
    (Multiset.filter_add_not (p ∘ f) h).symm,hs,by omega,hc'.symm,?_,?_,?_,?_⟩⟩
  · intro y hy
    rcases Multiset.mem_add.mp hy with hy|hy <;> exact (Multiset.mem_filter.mp hy).2
  · intro y hy
    have h₀ : f y ∈ v.map f := by
      rcases Multiset.mem_add.mp hy with hy|hy
      · rw [← hmv];exact Multiset.mem_map_of_mem _ hy
      exact Multiset.mem_map_of_mem _ hy
    rw [hw,Multiset.mem_cons] at h₀
    exact h₀.elim (fun e => e.symm ▸ hw') id
  · intro he
    have h₀ : f x ∈ v.map f := by rw [hw]; exact Multiset.mem_cons_of_mem he
    obtain ⟨z,hz,he⟩ := Multiset.mem_map.mp h₀
    exact (Multiset.mem_filter.mp hz).2 he
  intro z hz
  have h₀ : z ∈ v.map f := by rw [hw];exact Multiset.mem_cons_of_mem hz
  obtain ⟨y,hy,e⟩ := Multiset.mem_map.mp h₀
  exact ⟨y,(Multiset.mem_filter.mp hy).1,e⟩

end StanleyM3.M3
end

-- === StanleyM3.M3.Mask ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

def maskValue (w : Multiset R) (A : R) := (w.map (fun b => A-b)).prod

theorem mask_zero {w : Multiset R} (h : A ∈ w) : maskValue w A = 0 := by
  obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem h
  simp [maskValue]

theorem Pure.start (h : StanleyM3.Pure i A) (hn : A ≠ 0) : Starts i A := by
  refine ⟨agree_zero.mpr (fun j hj => layer_pure_zero h hj.ne),?_⟩
  rwa [layer,h,coeff_C_mul_X_pow,ite_eq_left rfl]

theorem mask_start {w : Multiset R} (h : A ∉ w) (ha : Pure k A) (hw : ∀ b ∈ w, Pure k b) :
    Starts (w.card*k) (maskValue w A) := by
  induction w using Multiset.induction_on with
  | empty => simp [maskValue,starts_zero,layer]
  | cons b w ih =>
    rw [Multiset.mem_cons,not_or] at h
    have hv : Pure k (A-b) := by rw [Pure,map_sub,ha,hw b (by simp),map_sub,sub_mul]
    rw [Multiset.card_cons,Nat.succ_mul,add_comm]
    rw [maskValue,Multiset.map_cons,Multiset.prod_cons]
    exact (Pure.start hv (sub_ne_zero.mpr h.1)).mul
      (ih h.2 (fun z hz => hw z (by simp [hz])))

variable {S : Type} [CommRing S] {π : R →+* S} {f : RTree → R}

theorem Match.mask {g : RTree → S} (π : R →+* S) (w : Multiset R) (B : R)
    (hm : ∀ t ≤ w.card, Match l h (fun x => π (B+f x)^t*g x)) :
    Match l h (fun x => π (maskValue w (f x)) * g x) := by
  suffices aux : ∀ i j, i+j ≤ w.card →
      ∀ z : Multiset R, z.card=j →
      Match l h (fun x => π (maskValue z (f x)) * π (B+f x)^i * g x) by
    simpa only [pow_zero,mul_one] using aux 0 w.card (by omega) w rfl
  intro i j hij z hz
  subst j
  induction z using Multiset.induction_on generalizing i with
  | empty =>
    simpa [maskValue] using hm i (by omega)
  | cons c z ih =>
    rw [Multiset.card_cons] at hij
    refine ((ih (i+1) (by omega)).minus ((ih i (by omega)).scale (π (B+c)))).congr ?_
    intro x _
    rw [show maskValue (c ::ₘ z) (f x) = (f x-c)*maskValue z (f x) by simp [maskValue],
      map_mul,map_sub,map_add,map_add]
    ring

theorem map_split {g : RTree → S} {b : S} (k : RTree → S)
    (he : l = u+v) (hu : ∀ x ∈ u, g x = b) (hv : ∀ x ∈ v, g x = 0) :
    (l.map (fun x => g x*k x)).sum = b*(u.map k).sum := by
  rw [he,Multiset.map_add,Multiset.sum_add,← scalar_sum]
  have eq : u.map (fun x => g x*k x) = u.map (fun x => b*k x) :=
    Multiset.map_congr rfl (fun x hx => by rw [hu x hx])
  have ez : v.map (fun x => g x*k x) = v.map (fun _ => (0:S)) :=
    Multiset.map_congr rfl (fun x hx => by rw [hv x hx,zero_mul])
  rw [eq,ez]
  simp

theorem ClassSplit.isolate (s : ClassSplit f l h) (π : R →+* S) (g : RTree → S)
    (hm : Match l h (fun x => π (maskValue s.mask (f x)) * g x)) :
    π (maskValue s.mask (f s.base))*(s.ls.map g).sum =
    π (maskValue s.mask (f s.base))*(s.hs.map g).sum := by
  have he (x) (hx : x ∈ s.ls+s.hs) : π (maskValue s.mask (f x)) = π (maskValue s.mask (f s.base)) :=
    by rw [s.same x hx]
  have hz (x) (hx : x ∈ s.lt+s.ht) : π (maskValue s.mask (f x)) = 0 := by
    rw [mask_zero (s.hit x hx),map_zero]
  unfold Match at hm
  exact (map_split g s.left (fun z hz' => he z (by simp [hz']))
    (fun z hz' => hz z (by simp [hz']))).symm.trans (hm.trans
      (map_split g s.right (fun z hz' => he z (by simp [hz']))
        (fun z hz' => hz z (by simp [hz']))))

theorem cancel_start (hs : Starts k A) (he : Agree n (A*F) (A*G)) :
    Agree (n-k) F G := by
  by_cases hh : F=G
  · subst G;exact Agree.refl _ _
  have h := agree_sub.mpr he
  rw [← mul_sub] at h
  have h₁ := starts (sub_ne_zero.mpr hh)
  have h₂ := hs.mul h₁
  have h₃ := h.le_first h₂.ne
  rw [h₂.first_eq] at h₃
  exact agree_sub.mp (h₁.1.mono (by omega))

end StanleyM3.M3
end

-- === StanleyM3.M3.SelectClass ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S : Type} [CommRing S] {π : R →+* S} {f : RTree → R} {t : ℕ}

def invPoly (n : ℕ) (x : RTree) : R := ∑ i ∈ Finset.range n, (1-x.Q)^i

theorem Precision.inverse (J : Precision n π) (x : RTree) : π (invPoly n x) = revQ π x := by
  have h : Agree 1 (1-x.Q) 0 := by
    rw [agree_sub]
    intro i hi;rw [show i=0 by omega,(bounds x).2];simp [layer]
  have e : π ((1-x.Q)^n) = 0 := by
    rw [← map_zero π,J.eq];simpa using h.pow_zero n
  apply (J.attach x).mul_right_cancel
  rw [revQ,Ring.inverse_mul_cancel _ (J.attach x),← map_mul]
  have hv : invPoly n x*x.Q = 1-(1-x.Q)^n := by
    simpa [invPoly] using geom_sum_mul_neg (1-x.Q) n
  rw [hv,map_sub,e,map_one,sub_zero]

variable (q : Pair a m s l h u u) (d' : ClassSplit f l h)
  (hh : 2*k < a) (hs : ∃ B, ∀ x ∈ l+h, slope (a-k) x = B+f x)
  (hf : ∀ x ∈ l+h, Pure k (f x))

theorem ClassSplit.select (d' : ClassSplit f l h) (π : R →+* S)
    (g : RTree → R) (B : R)
    (hm : ∀ t ≤ d'.mask.card, Match l h (fun x => π (B+f x)^t * π (g x))) :
    π (maskValue d'.mask (f d'.base)*(d'.ls.map g).sum) =
      π (maskValue d'.mask (f d'.base)*(d'.hs.map g).sum) := by
  rw [map_mul,map_mul,map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map]
  exact d'.isolate π (fun x => π (g x)) (Match.mask π d'.mask B hm)

theorem ClassSplit.actual_base (d' : ClassSplit f l h) : d'.base ∈ l := by
  conv_lhs => rw [d'.left]
  exact Multiset.mem_add.mpr (.inl d'.onL)

include q d' hh hs hf

theorem Precision.chosen (J : Precision a π) (h₁ : d'.mask.card ≤ j) (h₂ : j ≤ m-2) :
    Agree (a-d'.mask.card*k) (d'.ls.map (fun x => invPoly a x ^ j)).sum
      (d'.hs.map (fun x => invPoly a x ^ j)).sum := by
  have he := d'.extra
  have hd := d'.degree
  have hm := q.three
  have hp : 0 < j := by omega
  have hc : j*a+a ≤ (m-1)*a+s+1 := by
    have hma := Nat.mul_le_mul_right a (show j+1 ≤ m-1 by omega)
    rw [Nat.succ_mul] at hma;omega
  have base := hf _ (Multiset.mem_add.mpr (.inl d'.actual_base))
  have hm' : ∀ b ∈ d'.mask, Pure k b := by
    intro b hb
    obtain ⟨y,hy,rfl⟩ := d'.actual _ hb
    exact hf _ (Multiset.mem_add.mpr (.inr hy))
  obtain ⟨B,hB⟩ := hs
  refine cancel_start (mask_start d'.off base hm') (J.eq.mp (d'.select π _ B ?_))
  intro t ht
  refine (J.log_moment q (Nat.sub_le a k) (by omega) hp (ht.trans h₁) hc).congr ?_
  intro x hx
  rw [hB x hx,map_pow (f:=π) (invPoly a x),J.inverse]

end StanleyM3.M3
end

-- === StanleyM3.M3.Cluster ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

open Finset
variable {S : Type} [CommRing S] {π : R →+* S} {f : RTree → S}

theorem listing (l : Multiset RTree) (he : l.card = n) :
    ∃ x : Fin n → RTree, univ.val.map x = l := by
  have h : l.toList.length = n := (Multiset.length_toList l).trans he
  subst n
  rw [← Multiset.length_toList l]
  exact ⟨l.toList.get,by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩

theorem list_sum {x : Fin n → RTree} (he : univ.val.map x = l) (f : RTree → S) :
    (l.map f).sum = ∑ i, f (x i) := by
  rw [← he,Multiset.map_map]; rfl

theorem list_prod {x : Fin n → RTree} (he : univ.val.map x = l) (f : RTree → S) :
    (l.map f).prod = ∏ i, f (x i) := by
  rw [← he,Multiset.map_map]; rfl

theorem elem_prod (f : Fin n → S) : Moments.elem f n = ∏ i, f i := by
  have e : (univ : Finset (Fin n)).powersetCard n = {univ} := by
    simpa using Finset.powersetCard_self (univ : Finset (Fin n))
  rw [Moments.elem,Finset.esymm_map_val,e,sum_singleton]

variable [Algebra ℚ S]
theorem cluster {I : Ideal S} (hI : I^m = ⊥) (he : l.card = h.card)
    (hf : ∀ x, f x - 1 ∈ I) (hd : 0 < d)
    (hp : ∀ j, d ≤ j → j < d+l.card → Match l h (fun x => f x ^ j)) :
    (l.map (fun x => f x-1)).prod = (h.map (fun x => f x-1)).prod := by
  obtain ⟨x,hx⟩ := listing l rfl
  obtain ⟨y,hy⟩ := listing h he.symm
  let b := fun i : Fin l.card => d+i.val
  have hb : Function.Injective b := fun i j e => Fin.ext (Nat.add_left_cancel e)
  let u := fun i => f (x i) - 1
  let v := fun i => f (y i) - 1
  have h (i : Fin l.card) : Moments.row m (b i) u = Moments.row m (b i) v := by
    have hi := i.isLt
    have ht : b i ≠ 0 := by unfold b;omega
    have e := hp (b i) (by unfold b;omega) (by unfold b;omega)
    unfold Match at e
    rw [list_sum hx,list_sum hy] at e
    simpa only [Moments.row,ite_eq_right ht,Moments.power,u,v,add_sub_cancel] using e
  have hall := Moments.power_eq_of_rows (x:=u) (y:=v) hb (fun i => hf _) (fun i => hf _)
    hI (.inl (Fintype.card_fin _).le) h
  rw [list_prod hx,list_prod hy]
  exact (elem_prod u).symm.trans ((Moments.elem_of_power (fun j _ => hall j)).trans (elem_prod v))


omit [Algebra ℚ S] in
theorem cluster_mem {I : Ideal S} (J : Precision n π)
    (hI : ∀ y : RTree, π y.Q - 1 ∈ I) (x y : RTree) :
    π x.Q * revQ π y - 1 ∈ I := by
  have e : π x.Q * revQ π y - 1 = (π x.Q-1-(π y.Q-1))*revQ π y := by
    rw [sub_sub_sub_cancel_right,sub_mul,revQ,Ring.mul_inverse_cancel _ (J.attach _)]
  rw [e]
  exact I.mul_mem_right _ (I.sub_mem (hI x) (hI y))

theorem cluster_vanish {I : Ideal S} (J : Precision n π) (hI : I^m = ⊥)
    (hu : ∀ y : RTree, π y.Q-1 ∈ I) (he : l.card = h.card) (hx : x ∈ l)
    (hd : 0 < d) (hp : ∀ j, d ≤ j → j < d+l.card → Match l h (fun y => revQ π y ^ j)) :
    π (h.map (fun y => y.Q-x.Q)).prod = 0 := by
  let f := fun y : RTree => π x.Q * revQ π y
  have hm (j) (hj : d ≤ j) (hl : j < d+l.card) : Match l h (fun y => f y ^ j) := by
    exact ((hp j hj hl).scale (π x.Q^j)).congr (fun y _ => (mul_pow _ _ _).symm)
  have h₀ := cluster (f:=f) hI he (cluster_mem J hu x) hd hm
  have ze : (l.map fun y => f y-1).prod = 0 := by
    apply Multiset.prod_eq_zero
    exact Multiset.mem_map.mpr ⟨x,hx,by rw [show f x = 1 from Ring.mul_inverse_cancel _ (J.attach _),sub_self]⟩
  rw [ze] at h₀
  have hg (y : RTree) : π (x.Q-y.Q) = (f y-1)*π y.Q := by
    rw [map_sub,sub_mul,one_mul]
    unfold f revQ
    rw [mul_assoc,Ring.inverse_mul_cancel _ (J.attach _),mul_one]
  have hg' (y : RTree) : π (y.Q-x.Q) = (f y-1)*(-π y.Q) := by
    rw [mul_neg,← hg,← map_neg,neg_sub]
  rw [map_multiset_prod,Multiset.map_map,show (π ∘ fun y => y.Q-x.Q) =
    (fun y => (f y-1)*(-π y.Q)) from funext hg',Multiset.prod_map_mul,← h₀,zero_mul]

omit [Algebra ℚ S] in
theorem quotient_ideal (χ : R[X] →+* S) (hz : χ (X^n) = 0) :
    ∃ I : Ideal S, I^n = ⊥ ∧ ∀ y : RTree, χ (wt y.Q) - 1 ∈ I := by
  refine ⟨Ideal.span {χ X},?_,?_⟩
  · rw [Ideal.span_singleton_pow,Ideal.span_singleton_eq_bot,← map_pow,hz]
  intro y
  rw [Ideal.mem_span_singleton]
  have h : X ∣ wt y.Q-1 := X_dvd_iff.mpr (by rw [coeff_sub,
    show (wt y.Q).coeff 0 = 1 from (bounds y).2]; simp)
  have e := map_dvd χ h
  rw [map_sub,map_one] at e
  exact e

theorem jet_ideal (n : ℕ) : ∃ I : Ideal (Jet n), I^n = ⊥ ∧
    ∀ y : RTree, jet n y.Q - 1 ∈ I :=
  quotient_ideal (S:=Jet n) (Ideal.Quotient.mk (truncation n))
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _))

end StanleyM3.M3
end

-- === StanleyM3.M3.Repeated ===
section
namespace StanleyM3.M3
open RTree Polynomial
variable {a b c n m i j k d e r s : ℕ} {x y : RTree}
variable {A B C' E F G H : R} {l h u v : Multiset RTree}

variable {S : Type} [CommRing S] {π : R →+* S} {f : RTree → R}

theorem Precision.long_inverse (J : Precision n π) (hn : n ≤ a) (x : RTree) :
    π (invPoly a x) = revQ π x := by
  have e := (precision a).inverse x
  have he : Agree a (invPoly a x * x.Q) 1 := by
    apply (precision a).eq.mp
    rw [map_mul,map_one,e,revQ,Ring.inverse_mul_cancel _ ((precision a).attach x)]
  have hv := J.eq.mpr (he.mono hn)
  rw [map_mul,map_one] at hv
  apply (J.attach x).mul_right_cancel
  rw [revQ,Ring.inverse_mul_cancel _ (J.attach x),hv]

theorem Precision.group_match (J : Precision (a-d*k) π)
    (q : Pair a m s l h u u) (z : ClassSplit f l h)
    (hd : d = z.mask.card) (hh : 2*k < a)
    (hs : ∃ B, ∀ x ∈ l+h, slope (a-k) x = B+f x)
    (hf : ∀ x ∈ l+h, Pure k (f x)) (h₁ : d ≤ j) (h₂ : j < d+z.ls.card) :
    Match z.ls z.hs (fun x => revQ π x^j) := by
  subst d
  have hm := q.lenR
  rw [z.right,Multiset.card_add,← z.sizes,← z.degree] at hm
  have he := J.eq.mpr ((precision a).chosen q z hh hs hf h₁ (by omega))
  rw [map_multiset_sum,map_multiset_sum,Multiset.map_map,Multiset.map_map] at he
  simp only [Function.comp_def,map_pow,J.long_inverse (Nat.sub_le a _)] at he
  exact he

theorem group_high (q : Pair a m s l h u u) (z : ClassSplit f l h)
    (hh : 2*k < a) (hs : ∃ B, ∀ x ∈ l+h, slope (a-k) x = B+f x)
    (hf : ∀ x ∈ l+h, Pure k (f x)) :
    Agree (a-z.mask.card*k) (z.hs.map fun y => y.Q-z.base.Q).prod 0 := by
  let n := a-z.mask.card*k
  have hd := z.degree
  have he := z.extra
  obtain ⟨I,hI,hq⟩ := jet_ideal n
  apply jet_zero.mp
  exact cluster_vanish (precision n) hI hq z.sizes z.onL
    (show 0 < z.mask.card by omega) (fun j hj hl =>
      (precision n).group_match q z rfl hh hs hf hj hl)

theorem prod_agree {f : RTree → R} (h : ∀ y ∈ l, Agree k (f y) 0) :
    Agree (l.card*k) (l.map f).prod 0 := by
  induction l using Multiset.induction_on with
  | empty => intro i hi;simp at hi
  | cons y l ih =>
    rw [Multiset.card_cons,Nat.succ_mul,add_comm,Multiset.map_cons,Multiset.prod_cons]
    exact (h y (by simp)).vanish_mul (ih fun z hz => h z (by simp [hz]))

theorem Pair.genuineQ (q : Pair a m s l h u v) (hx : x ∈ l) :
    Starts (gap l h u v) (h.map fun y => y.Q-x.Q).prod := by
  have hh : h.map (fun y => y.Q-x.Q) = h.map (fun y => tailQ y-tailQ x) := by
    refine Multiset.map_congr rfl (fun y hy => ?_)
    rw [tailQ,tailQ,q.left _ hx,q.right _ hy,sub_sub_sub_cancel_right]
  rw [hh]; exact q.genuine hx

/-- Only one nonempty label class must be isolated. Drop one copy of a
duplicated label outside it. The resulting polynomial costs sufficiently
little precision to force a contradiction at any genuine root in the class. -/
theorem Pair.repeated (q : Pair a m s l h u u) (_hk : 0 < k)
    (hh : 2*k < a) (hl : Layers (l+h) k)
    (hs : ∃ B, ∀ x ∈ l+h, slope (a-k) x = B + layer x.P k)
    (hn : ¬ Common (l+h) (fun x => layer x.P k))
    (he : l.map (fun x => layer x.P k) = h.map (fun x => layer x.P k)) :
    (l.map (fun x => layer x.P k)).Nodup := by
  by_contra hd
  obtain ⟨z⟩ := class_split he hn hd
  have hv := group_high q z hh hs (fun x _ => layer_pure _ _)
  have hw : Agree (z.ht.card*k) (z.ht.map (fun y => y.Q-z.base.Q)).prod 0 := by
    refine prod_agree (fun y hy => agree_sub.mpr ?_)
    have hy' : y ∈ h := by rw [z.right];exact Multiset.mem_add.mpr (.inr hy)
    exact hl.qagree q (by omega) (Multiset.mem_add.mpr (.inr hy'))
      (Multiset.mem_add.mpr (.inl z.actual_base))
  have hm := hv.vanish_mul hw
  rw [← Multiset.prod_add,← Multiset.map_add] at hm
  have hfull := q.genuineQ z.actual_base
  have hq : (z.hs+z.ht).map (fun y => y.Q-z.base.Q) = h.map (fun y => y.Q-z.base.Q) :=
    congrArg (Multiset.map _) z.right.symm
  rw [hq] at hm
  have hh' := hm.le_first hfull.ne
  rw [hfull.first_eq,← z.degree,Nat.succ_mul] at hh'
  have ht := q.gap_lt
  omega

end StanleyM3.M3
end

-- === StanleyM3.Path.Frames ===
section
/-! At every strict ancestor of a chosen descendant remove the path child.
The resulting rooted trees, in order from the root, encode the whole path.
Each step retains its off-path children as an unordered multiset. -/
namespace StanleyM3.Path
open RTree Centroid
open scoped Classical

variable {x y z w u : RTree} {p q r : List RTree} {i j k d : ℕ}

/-- Restore a path child at the root of a segment. -/
def link (w y : RTree) : RTree := node (y ::ₘ w.children)

@[simp] theorem children_link (w y : RTree) :
    (link w y).children = y ::ₘ w.children := by simp [link]

theorem order_children (w : RTree) : total w.children + 1 = w.order := by
  simpa only [node_children] using (order_node w.children).symm

@[simp] theorem order_link (w y : RTree) :
    (link w y).order = w.order + y.order := by
  have := order_children w
  rw [link, order_node, total_cons]
  omega

theorem P_link (w y : RTree) : (link w y).P = w.P * y.Q := by
  rw [link, P_node, forest_cons, mul_comm]
  rfl

theorem link_injective (w : RTree) : Function.Injective (link w) := by
  intro y z h
  have he := congrArg children h
  rwa [children_link, children_link, Multiset.cons_inj_left] at he

theorem frame_injective (y : RTree) : Function.Injective fun w => link w y := by
  intro w u h
  change link w y = link u y at h
  have he := congrArg children h
  rw [children_link, children_link, Multiset.cons_inj_right] at he
  simpa only [node_children] using congrArg node he

theorem link_of_child (hy : y ∈ x.children) : ∃ w, x = link w y := by
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hy
  exact ⟨node s, by rw [link, children_node, ← hs, node_children]⟩

theorem large_link_eq (he : link w y = link u z)
    (h : (link w y).order ≤ y.order + z.order) : y = z ∧ w = u := by
  have hm : z ∈ (link w y).children := by rw [he, children_link]; simp
  rw [children_link, Multiset.mem_cons] at hm
  have he' : y = z := by
    rcases hm with h' | h'
    · exact h'.symm
    have := child_lt h'
    rw [order_link] at h
    omega
  subst z
  exact ⟨rfl, frame_injective y he⟩

/-- The sum of the segment orders is the position of the lower tree. -/
def span : List RTree → ℕ
  | [] => 0
  | w :: p => w.order + span p

/-- Rebuild from the bottom up, retaining the lower tree. -/
def plug : List RTree → RTree → RTree
  | [], y => y
  | w :: p, y => link w (plug p y)

/-- The rooted tree above the last edge. Only nonempty paths are used. -/
def upperPath : List RTree → RTree
  | [] => node 0
  | w :: p => if p = [] then w else link w (upperPath p)

theorem span_append (p q : List RTree) : span (p ++ q) = span p + span q := by
  induction p with
  | nil => simp [span]
  | cons w p ih => simp [span, ih, add_assoc]

theorem zero_iff (p : List RTree) : span p = 0 ↔ p = [] := by
  cases p with
  | nil => simp [span]
  | cons w p => simp [span, Nat.ne_of_gt w.order_pos]

theorem span_pos (h : p ≠ []) : 0 < span p :=
  Nat.pos_of_ne_zero (mt (zero_iff p).mp h)

theorem plug_append (p q : List RTree) (x : RTree) :
    plug (p ++ q) x = plug p (plug q x) := by
  induction p <;> simp [plug, *]

theorem plug_injective (p : List RTree) : Function.Injective (plug p) := by
  induction p with
  | nil => exact Function.injective_id
  | cons w p ih => exact (link_injective w).comp ih

theorem order_plug (p : List RTree) (x : RTree) :
    (plug p x).order = span p + x.order := by
  induction p <;> simp [plug, span, *, add_assoc]

theorem upper_snoc (p : List RTree) (w : RTree) :
    upperPath (p ++ [w]) = plug p w := by
  induction p <;> simp [upperPath, plug, *]

theorem order_upper (hp : p ≠ []) : (upperPath p).order = span p := by
  induction p with
  | nil => contradiction
  | cons w p ih =>
    rw [upperPath, span]
    split
    · next h => simp [h, span]
    · next h => rw [order_link, ih h]

theorem plugged_descendant (hp : p ≠ []) (y : RTree) : y ∈ descendants (plug p y) := by
  induction p with
  | nil => contradiction
  | cons w p ih =>
    have hc : plug p y ∈ (plug (w :: p) y).children := by simp [plug]
    by_cases h : p = []
    · subst p
      exact child_mem hc
    exact below_child hc (ih h)

theorem of_descendant (hy : y ∈ descendants x) :
    ∃ p, p ≠ [] ∧ plug p y = x := by
  induction x using RTree.induction with
  | h s ih =>
    rw [descendants_node, Multiset.mem_add] at hy
    rcases hy with h | h
    · obtain ⟨w, he⟩ := link_of_child (show y ∈ (node s).children by simpa)
      exact ⟨[w], List.cons_ne_nil _ _, he.symm⟩
    obtain ⟨z, hz, h⟩ := Multiset.mem_bind.mp h
    obtain ⟨p, _, hp⟩ := ih z hz h
    obtain ⟨w, he⟩ := link_of_child (show z ∈ (node s).children by simpa)
    exact ⟨w :: p, List.cons_ne_nil _ _, by rw [plug, hp, ← he]⟩

/-- If the two lower trees do not fit side by side, the longer path is
an extension of the shorter one. This statement preserves the attachment sites. -/
theorem chain (he : plug p y = plug q z)
    (hl : (plug p y).order ≤ y.order + z.order) (hy : z.order ≤ y.order) :
    ∃ r, q = p ++ r ∧ y = plug r z := by
  induction p generalizing q with
  | nil => exact ⟨q, rfl, he⟩
  | cons w p ih =>
    cases q with
    | nil =>
      have hh := congrArg order he
      rw [order_plug, span, plug] at hh
      have := w.order_pos
      omega
    | cons u q =>
      rw [plug, plug] at he
      rw [plug] at hl
      have h1 := order_plug p y
      have h2 := order_plug q z
      obtain ⟨h, rfl⟩ := large_link_eq he (by omega)
      rw [order_link] at hl
      obtain ⟨r, rfl, hr⟩ := ih h (by omega)
      exact ⟨r, rfl, hr⟩

theorem same_position (he : plug p y = plug q z)
    (hl : (plug p y).order ≤ 2 * y.order) (hs : span p = span q) :
    p = q ∧ y = z := by
  have hh := congrArg order he
  rw [order_plug, order_plug] at hh
  obtain ⟨r, rfl, hr⟩ := chain he (by omega) (by omega)
  rw [span_append] at hs
  have hr' := (zero_iff r).mp (by omega)
  subst r
  exact ⟨(List.append_nil p).symm, hr⟩

end StanleyM3.Path
end

-- === StanleyM3.Path.PairCount ===
section
/-! Counting ordered choices of two cuts. Nested pairs are counted once
for each occurrence of the outer subtree and each occurrence within it. -/
namespace StanleyM3.Path
open RTree Centroid

variable {x y : RTree} {s t : Multiset RTree} {v w : ℕ}

def pairsIn (s : Multiset RTree) (v w : ℕ) : ℕ :=
  (s.map fun x => if v = x.order then number x w else 0).sum

def nested (x : RTree) (v w : ℕ) : ℕ := pairsIn (descendants x) v w

theorem pairs_add (s t : Multiset RTree) (v w : ℕ) :
    pairsIn (s + t) v w = pairsIn s v w + pairsIn t v w := by
  simp [pairsIn]

theorem pairs_below (x : RTree) (v w : ℕ) :
    pairsIn (below x) v w = (if v = x.order then number x w else 0) + nested x v w := by
  simp [pairsIn, below, nested]

theorem nested_zero_outer (h : x.order ≤ v) : nested x v w = 0 := by
  apply Multiset.sum_eq_zero
  intro a ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ha
  have := descendant_lt hy
  exact ite_eq_right (by omega)

theorem nested_zero_inner (h : v ≤ w) : nested x v w = 0 := by
  apply Multiset.sum_eq_zero
  intro a ha
  obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp ha
  split
  · next h' => exact number_eq_zero (h' ▸ h)
  · rfl

theorem nested_pos : 0 < nested x v w ↔
    ∃ y ∈ descendants x, y.order = v ∧ ∃ z ∈ descendants y, z.order = w := by
  constructor
  · contrapose!
    intro h
    apply Nat.le_zero.mpr
    apply Multiset.sum_eq_zero
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ha
    split
    · next he =>
      by_contra! hn
      obtain ⟨z, hz, hw⟩ := number_pos.mp (Nat.pos_of_ne_zero hn)
      exact h y hy he.symm z hz hw
    · rfl
  rintro ⟨y, hy, rfl, hz⟩
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hy
  rw [nested, pairsIn, hs, Multiset.map_cons, Multiset.sum_cons, ite_eq_left rfl]
  exact Nat.add_pos_left (number_pos.mpr hz) _

/-- A mixed second derivative counts ordered choices. The diagonal removes
the impossible choice of the same edge twice. -/
def tally (s : Multiset RTree) (v w : ℕ) : ℚ :=
  (countOrder s v : ℚ) * countOrder s w -
  (if v = w then (countOrder s v : ℚ) else 0) -
  pairsIn s v w - pairsIn s w v +
  pairsIn s (v + w) v + pairsIn s (v + w) w

theorem tally_add (s t : Multiset RTree) (v w : ℕ) :
    tally (s + t) v w = tally s v w + tally t v w +
      (countOrder s v : ℚ) * countOrder t w + (countOrder s w : ℚ) * countOrder t v := by
  simp only [tally, count_add, pairs_add, Nat.cast_add]
  split <;> ring

theorem tally_below (x : RTree) (v w : ℕ) :
    tally (below x) v w = tally (descendants x) v w +
      if v + w = x.order then (number x v : ℚ) + number x w else 0 := by
  simp only [tally, count_below, pairs_below, Nat.cast_add]
  change ((number x v : ℚ) + _) * ((number x w : ℚ) + _) - _ - _ - _ + _ + _ =
    (number x v : ℚ) * number x w - (if v = w then (number x v : ℚ) else 0) -
    nested x v w - nested x w v + nested x (v+w) v + nested x (v+w) w + _
  split_ifs <;> first | omega | (simp only [Nat.cast_one, Nat.cast_zero]; ring)

end StanleyM3.Path
end

-- === StanleyM3.Path.PairDerivative ===
section
/-! Differentiate before taking the constant term. This makes the two
choices ordered and avoids a separate product rule on the diagonal. -/
namespace StanleyM3.Path
open RTree Centroid MvPolynomial
open Connected (pderiv_layer pderiv_complete layer_Q_top)

variable {x : RTree} {v w i : ℕ}

def second (f : R) (v w : ℕ) : ℚ := constantCoeff (pderiv w (pderiv v f))

theorem second_coeff (f : R) (v w : ℕ) :
    second f v w = f.coeff (Finsupp.single v 1 + Finsupp.single w 1) *
      if v = w then 2 else 1 := by
  rw [second, single_deriv, coeff_pderiv, add_comm (Finsupp.single w 1)]
  by_cases h : v = w
  · subst v
    simp [one_add_one_eq_two]
  simp [h]

theorem second_layer (f : R) (v w i : ℕ) :
    second (layer f i) v w = if v + w = i then second f v w else 0 := by
  rw [second, pderiv_layer]
  split
  · rw [pderiv_layer]
    split
    · rw [constant_layer, second]
      split_ifs <;> first | omega | rfl
    · rw [map_zero, ite_eq_right (by omega)]
  rw [map_zero, map_zero, ite_eq_right (by omega)]

theorem second_add (f g : R) (v w : ℕ) :
    second (f + g) v w = second f v w + second g v w := by
  simp [second]

theorem second_mul (f g : R) (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (v w : ℕ) :
    second (f * g) v w = second f v w + second g v w +
      f.coeff (Finsupp.single v 1) * g.coeff (Finsupp.single w 1) +
      f.coeff (Finsupp.single w 1) * g.coeff (Finsupp.single v 1) := by
  rw [second, pderiv_mul, map_add (pderiv w), pderiv_mul, pderiv_mul]
  simp only [map_add, map_mul, hf, hg, ← single_deriv, second]
  ring

theorem second_P_zero (h : x.order ≤ v + w) : second x.P v w = 0 := by
  have hz : layer x.P (v+w) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (x.P_degree.trans_le h)
  have hh := second_layer x.P v w (v+w)
  rw [hz, ite_eq_left rfl] at hh
  exact hh.symm.trans (by simp [second])

theorem second_U (x : RTree) (hv : 0 < v) (hw : 0 < w) :
    second x.U v w = if v + w = x.order then (number x v : ℚ) + number x w else 0 := by
  split
  · next he =>
    rw [second, U, pderiv_complete _ hv (by omega), show x.order - v = w by omega,
      map_add (pderiv w), pderiv_layer, ite_eq_left le_rfl, pderiv_complete _ hw le_rfl,
      Nat.sub_self, map_add, map_add, constant_layer, constant_layer, ite_eq_left rfl,
      ite_eq_left rfl, single_deriv, single_deriv, number_coeff, number_coeff]
    simp [complete, add_comm]
  · next he =>
    rw [← layer_Q_top, second_layer, ite_eq_right he]

theorem second_P (x : RTree) (hv : 0 < v) (hw : 0 < w) :
    second x.P v w = tally (descendants x) v w := by
  induction x using RTree.induction with
  | h s ih =>
    induction s using Multiset.induction_on with
    | empty =>
      simp [second, tally, descendants_node, countOrder, pairsIn]
    | @cons z s hs =>
      have hz := ih z (Multiset.mem_cons_self ..)
      have h := hs fun y hy => ih y (Multiset.mem_cons_of_mem hy)
      have hp : (node (z ::ₘ s)).P = z.Q * (node s).P := by simp
      rw [hp, desc_cons, tally_add, second_mul _ _ (constant_Q z) (constant_P _), h,
        Centroid.coeff_Q, Centroid.coeff_Q, Centroid.coeff_P, Centroid.coeff_P, Q_eq,
        second_add, hz, second_U z hv hw, tally_below]
      rfl

theorem second_Q (x : RTree) (hv : 0 < v) (hw : 0 < w) :
    second x.Q v w = tally (below x) v w := by
  rw [Q_eq, second_add, second_P x hv hw, second_U x hv hw, tally_below]

end StanleyM3.Path
end

-- === StanleyM3.Path.Nest ===
section
/-! The two-cut identities of §2. For distinct orders the mixed coefficient
already counts unordered cuts once. For two equal orders the second pderiv_zero
derivative counts both orderings. -/
namespace StanleyM3.Path
open RTree Centroid

variable {x : RTree} {v w r : ℕ}

def quadratic (x : RTree) (v w : ℕ) : ℚ :=
  x.Q.coeff (Finsupp.single v 1 + Finsupp.single w 1)

theorem tally_formula (x : RTree) (v w : ℕ) :
    tally (descendants x) v w = (number x v : ℚ) * number x w -
    (if v = w then (number x v : ℚ) else 0) - nested x v w - nested x w v +
    nested x (v+w) v + nested x (v+w) w := rfl

theorem second_short (hv : 0 < v) (hw : 0 < w) (h : v + w < x.order) :
    quadratic x v w * (if v = w then 2 else 1) = tally (descendants x) v w := by
  rw [quadratic, ← second_coeff, second_Q x hv hw, tally_below, ite_eq_right h.ne, add_zero]

/-- Equation (nest), off the diagonal. -/
theorem nest (hw : 0 < w) (hvw : w < v) (h : v + w < x.order) :
    quadratic x v w = (number x v : ℚ) * number x w - nested x v w +
      nested x (v+w) v + nested x (v+w) w := by
  have he := second_short (hw.trans hvw) hw h
  rwa [tally_formula, ite_eq_right hvw.ne', ite_eq_right hvw.ne', mul_one,
    nested_zero_inner hvw.le, Nat.cast_zero, sub_zero, sub_zero] at he

/-- Equation (nest), including repeated component sizes. -/
theorem nest_diagonal (hr : 0 < r) (h : 2 * r < x.order) :
    quadratic x r r = ((number x r).choose 2 : ℚ) + nested x (2*r) r := by
  have he := second_short hr hr (show r + r < x.order by omega)
  rw [tally_formula, ite_eq_left rfl, ite_eq_left rfl, nested_zero_inner le_rfl,
    Nat.cast_zero, sub_zero, sub_zero] at he
  rw [Nat.cast_choose_two, two_mul]
  apply mul_right_cancel₀ (show (2 : ℚ) ≠ 0 by decide)
  rw [he]
  ring

/-- Distinct proper subtrees of the given orders must be nested if
their orders sum to at least the order of the ambient tree. -/
theorem forced_nesting (hw : 0 < w) (hvw : w < v) (h : x.order ≤ v + w) :
    nested x v w = number x v * number x w := by
  have he := second_P x (hw.trans hvw) hw
  rw [second_P_zero h, tally_formula, ite_eq_right hvw.ne',
    nested_zero_inner hvw.le, nested_zero_outer h, nested_zero_outer h,
    Nat.cast_zero, sub_zero, sub_zero, add_zero, add_zero] at he
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.cast_mul]
  exact (sub_eq_zero.mp he.symm).symm

end StanleyM3.Path
end

end
