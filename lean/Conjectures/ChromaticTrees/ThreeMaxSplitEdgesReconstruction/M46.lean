import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M14
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M17
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M28
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M34
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M35
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M36
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M41
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M45

noncomputable section

-- === StanleyM3.Three.RigidTrio ===
section
/-! Two consequences of the integral profile theorem. A constant
row of three nonzero coefficients summing to zero cannot annihilate
three distinct profiles. Neither can it generate the differences
of three distinct pairs at all weights. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)
variable {Q U : Record q}
variable {X₀ Y₀ : Trio RTree} {d₀ : Trio R}

def omission (x : RTree) := wt x.P
def rawGap (X₀ Y₀ : Trio RTree) (i : Fin 3) := omission (X₀ i)-omission (Y₀ i)

theorem omission_inj (ho : x.order=y.order) (he : omission x=omission y) : x=y := by
  apply geometric_prefix ho
  intro i _
  rw [layer,map_sub]
  unfold omission at he
  rw [he,sub_self,coeff_zero,map_zero]

theorem layer_eq (x : RTree) (i : ℕ) : (omission x).coeff i = layer x.P i := rfl

theorem minor_eq {a b : R} {A B : R[X]} (ha : a ≠ 0) (he : C a*B=C b*A) (i j : ℕ) :
    A.coeff i * B.coeff j=A.coeff j * B.coeff i := by
  have hh (i) : a*B.coeff i=b*A.coeff i := by
    rw [← coeff_C_mul,he,coeff_C_mul]
  apply mul_left_cancel₀ ha
  linear_combination A.coeff i * hh j - A.coeff j * hh i

theorem no_gap (hX : ∀ i, (X₀ i).order=d) (hY : ∀ i, (Y₀ i).order=d)
    (hd : ∀ i, d₀ i ≠ 0) (hu : ∑ i, d₀ i=0)
    (he : ∀ i, C (d₀ 0)*rawGap X₀ Y₀ i=C (d₀ i)*rawGap X₀ Y₀ 0) :
    ∀ i, X₀ i=Y₀ i := by
  have hz : ∑ i, rawGap X₀ Y₀ i=0 := by
    apply mul_left_cancel₀ (C_ne_zero.mpr (hd 0))
    rw [mul_sum,mul_zero,sum_congr rfl (fun i _ => he i),← sum_mul,← map_sum,hu,map_zero,zero_mul]
  by_cases h : rawGap X₀ Y₀ 0=0
  · intro i
    apply omission_inj ((hX i).trans (hY i).symm)
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp ((he i).trans (by rw [h,mul_zero]))).resolve_left (C_ne_zero.mpr (hd 0))
  have hn (i) : X₀ i ≠ Y₀ i := by
    intro hxy
    have he' := he i
    rw [show rawGap X₀ Y₀ i=0 from by rw [rawGap,hxy,sub_self],mul_zero] at he'
    exact mul_ne_zero (C_ne_zero.mpr (hd i)) h he'.symm
  exfalso
  apply no_collinear_pairs (hn 0) (hn 1) (hn 2) (hX _) (hX _) (hX _) (hY _) (hY _) (hY _)
  · intro i _
    have hh := congrArg (fun f : R[X] => f.coeff i) hz
    simpa only [Fin.sum_univ_three,coeff_add,rawGap,coeff_sub,layer_eq,coeff_zero] using hh
  intro i _ j _
  simpa only [rawGap,coeff_sub,layer_eq] using minor_eq (hd _) (he 1) i j

theorem no_triple (hX : ∀ i, (X₀ i).order=d)
    (hd : ∀ i, d₀ i ≠ 0) (hu : ∑ i, d₀ i=0)
    (he : ∑ i, omission (X₀ i)*C (d₀ i)=0) :
    ∀ i, X₀ i=X₀ 0 := by
  let F := omission ∘ X₀
  have hf (i j) : F i=F j → X₀ i=X₀ j := omission_inj ((hX i).trans (hX j).symm)
  have hh (i : Fin 3) : ∑ j, (F j-F i)*C (d₀ j)=0 := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,← map_sum,hu,map_zero,mul_zero,sub_zero]
    exact he
  have h₁ := hh 0
  rw [Fin.sum_univ_three,sub_self,zero_mul,zero_add] at h₁
  by_cases h : X₀ 1=X₀ 0
  · have h' : F 1=F 0 := congrArg omission h
    rw [h',sub_self,zero_mul,zero_add] at h₁
    have hh' := hf 2 0 (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right (C_ne_zero.mpr (hd 2))))
    intro i;fin_cases i <;> simp_all
  have hv : F 1-F 0 ≠ 0 := sub_ne_zero.mpr (mt (hf _ _) h)
  have hn : X₀ 2 ≠ X₀ 0 := by
    intro he'
    rw [show F 2=F 0 from congrArg omission he',sub_self,zero_mul,add_zero] at h₁
    exact mul_ne_zero hv (C_ne_zero.mpr (hd _)) h₁
  have h₂ : X₀ 2 ≠ X₀ 1 := by
    intro he'
    have hz := hh 1
    rw [Fin.sum_univ_three,show F 2=F 1 from congrArg omission he',sub_self,zero_mul,add_zero,
      zero_mul,add_zero] at hz
    exact mul_ne_zero (sub_ne_zero.mpr (mt (hf _ _) (Ne.symm h))) (C_ne_zero.mpr (hd _)) hz
  exfalso
  obtain ⟨i,j,hij⟩ := HFT.Profiles.nonzero_minor false (Ne.symm h) (Ne.symm hn) (Ne.symm h₂)
    ((hX _).trans (hX _).symm) ((hX _).trans (hX _).symm)
  have hm : C (d₀ 2)*(F 2-F 0) = C (-d₀ 1)*(F 1-F 0) := by
    rw [map_neg];linear_combination h₁
  have hx := minor_eq (hd 2) hm i.val j.val
  apply hij
  apply HFT.IntegralTree.injective
  simp only [map_mul,map_sub,HFT.Profiles.embed_entries,Bool.false_eq_true,ite_false]
  conv_rhs => rw [mul_comm]
  simpa only [F,Function.comp_apply,coeff_sub,layer_eq] using hx

end StanleyM3.Three
end

-- === StanleyM3.Three.NextMark ===
section
/-! A further raw step can neither differ within a pair nor agree
throughout the pairs. The first alternative violates parity, the
second violates the noncollinearity of omitted profiles. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)
variable {Q U : Record q}

def direct (P : Record q) (x : RTree) := wt (markRow P.b x)

def leftSeg (P : Record q) (D : Deck 3 l h) (i : Fin 3) := P.seg (D.left i)
def rightSeg (P : Record q) (D : Deck 3 l h) (i : Fin 3) := P.seg (D.right i)
def commonPath (P : Record q) (D : Deck 3 l h) :=
  wt (routeProduct (P.b-P.d) (D.left 0))

theorem direct_test (U : Record q) : Observable a k l h (direct U) := by
  have ht := Observable.mark q U.half (Nat.zero_le _) (fun _ _ _ _ _ hi => by omega)
  apply ht.congr
  intro z _
  ext i : 2
  rw [columnAt,tail_coeff,zero_add]
  rfl

theorem direct_approx (tr : Trail q true U) (D : Deck 3 l h) (hx : x ∈ l+h) :
    Close U.d (direct U x) (commonPath U D * omission (U.seg x)) := by
  have hh := close_wt (mark_approx tr (x:=D.left 0) (by simp [D.left_mem]) hx)
  rw [map_mul] at hh
  exact hh

theorem direct_pair (tr : Trail q true U) (D : Deck 3 l h) (i : Fin 3) :
    Close U.d (pairedDiff D (direct U) i)
      (commonPath U D * rawGap (leftSeg U D) (rightSeg U D) i) := by
  rw [rawGap,mul_sub]
  exact (direct_approx tr D (x:=D.left i) (by simp [D.left_mem])).sub
    (direct_approx tr D (x:=D.right i) (by simp [D.right_mem]))

theorem left_size (U : Record q) (D : Deck 3 l h) (i : Fin 3) :
    (leftSeg U D i).order=U.d := U.order (by simp [D.left_mem])

theorem right_size (U : Record q) (D : Deck 3 l h) (i : Fin 3) :
    (rightSeg U D i).order=U.d := U.order (by simp [D.right_mem])

theorem common_unit (U : Record q) (D : Deck 3 l h) :
    (commonPath U D).coeff 0 ≠ 0 :=
  (route_zero (U.b-U.d) (D.left 0)).trans_ne one_ne_zero

theorem restrict_poly {f g : R[X]} (hc : Close n f g) (hf : f.natDegree<n) (hg : g.natDegree<n) :
    f=g := by
  ext i : 2
  rcases lt_or_ge i n with hi|hi
  · exact hc.coeff hi
  rw [coeff_eq_zero_of_natDegree_lt (hf.trans_le hi),coeff_eq_zero_of_natDegree_lt (hg.trans_le hi)]

theorem gap_deg (U : Record q) (D : Deck 3 l h) (i : Fin 3) :
    (rawGap (leftSeg U D) (rightSeg U D) i).natDegree < U.d :=
  (natDegree_sub_le ..).trans_lt (max_lt
    ((P_degree _).trans_eq (left_size U D i)) ((P_degree _).trans_eq (right_size U D i)))

namespace Junction
variable (J : Junction P Q D)
include J

theorem next_paired (W : Step Q U) :
    ∀ i, leftSeg U D i=rightSeg U D i := by
  apply no_gap (left_size U D) (right_size U D) (d₀:=dRow P D)
    (fun i => sub_ne_zero.mpr (J.nz i)) J.row_sum
  intro i
  apply restrict_poly _ ((natDegree_C_mul_le ..).trans_lt (gap_deg U D i))
    ((natDegree_C_mul_le ..).trans_lt (gap_deg U D 0))
  apply Close.cancel (A:=commonPath U D) _ (common_unit U D)
  rw [mul_left_comm (commonPath U D),mul_left_comm (commonPath U D) (C (dRow P D i))]
  exact ((direct_pair W.trail D i).symm.mul_left _).trans
    (((J.fixed (direct_test U) i).mono W.descending).trans
      ((direct_pair W.trail D 0).mul_left _))

end Junction

namespace Junction
variable (J : Junction P Q D)
include J

theorem fixed_left (W : Step Q U) :
    ∑ i, omission (leftSeg U D i)*C (dRow P D i) = 0 := by
  have hv (i) : X^U.d ∣ pairedDiff D (direct U) i := by
    have he := direct_pair W.trail D i
    rw [rawGap,J.next_paired W i,sub_self,mul_zero,Close,sub_zero] at he
    exact he
  have ha := J.annihilate (direct_test U) W.descending hv
  have hg : Against U.d (rawRow P D) (fun i => omission (leftSeg U D i)) := by
    apply Against.unscale (common_unit U D)
    exact ha.same (fun i => (direct_approx W.trail D (J.index.left_all i)).symm)
  let Y := ∑ i, omission (leftSeg U D i) * C (dRow P D i)
  have hz : Y.natDegree ≤ U.d-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    apply (natDegree_mul_C_le ..).trans
    have hh := (P_degree _).trans_eq (left_size U D i)
    exact Nat.le_sub_one_of_lt hh
  have hh := U.raw_pos.trans U.raw_lt
  exact restrict_poly (show Close U.d Y 0 by rw [Close,sub_zero];exact hg)
    (hz.trans_lt (by omega)) (by simpa using hh)

theorem impossible_step (W : Step Q U) : False := by
  have hl := no_triple (left_size U D) (d₀:=dRow P D) (fun _ => sub_ne_zero.mpr (J.nz _))
    J.row_sum (J.fixed_left W)
  have hc (x) (hx : x ∈ l+h) : U.seg x=leftSeg U D 0 := by
    obtain ⟨i,rfl⟩ := D.occurs hx
    cases i with
    | inl i => exact hl i
    | inr i => exact (J.next_paired W i).symm.trans (hl i)
  exact U.vary (fun x hx y hy => (hc x hx).trans (hc y hy).symm)

theorem impossible : False := by
  have hb := J.first.symm.trans_lt J.step.lt
  obtain ⟨n,hn,hv⟩ := advance_matched J.step.trail hb J.paired J.room
  obtain ⟨U,hU,_,_⟩ := hv.extend (by have := J.room;omega)
  exact J.impossible_step (U:=U) ⟨J.step.trail,by rwa [hU,Nat.add_sub_cancel_left],by omega⟩

end Junction

/-- Proposition firstthree. At the first variation a shared type
would lead to a matched junction and an impossible further step. -/
theorem firstthree (H : Frame P e r z) (hb : P.b=k) :
    ∀ x ∈ l, ∀ y ∈ h, P.new e x ≠ P.new e y := by
  rcases H.next.alphamatch H.trail H.disjoint H.room.outer with h|⟨he,hn⟩
  · exact h
  obtain ⟨_,_,_,_,_,_,T⟩ := H.triple_frame hb he hn
  obtain ⟨_,J⟩ := T.junction he hn
  exact J.impossible.elim

end StanleyM3.Three
end

-- === StanleyM3.Three.Main ===
section
/-! ## Section 7, three branches

Start a journey at the second disjoint record. At each later record
both alternatives give a further step with strictly smaller original
first differing weight. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}
variable {q : Alpha a 3 s c k l h u v} {P : Record q} {z w σ : ℕ} {δ : ℚ[X]}
variable {N : ℕ → R} {S : Finset ℕ}
variable {D : Deck 3 l h} {b₀ : Fin 3 → ℕ} {ι κ : Fin 3}
open Finset
open Obstruction (skipCost skipCost_coeff)
variable {Q U : Record q}

theorem journey_start (q : Alpha a 3 s c k l h u v) :
    ∃ Q : Record q, Journey q Q := by
  obtain ⟨P,hb,hd⟩ := q.initial
  have tr : Trail q true P := .initial _ hb
  obtain ⟨e,hn⟩ := geomnext tr hd
  have H : Frame P e (a-(P.b+e)) (a-P.b) := ⟨tr,hd,hn,rfl,rfl⟩
  have he := firstthree H hb
  obtain ⟨Q,hQ,_,hc⟩ := step_with tr hd hn (H.threecross he)
  refine ⟨Q,.second hQ.trail (hb.symm.trans_lt hQ.lt) ?_⟩
  intro x hx y hy hxy
  exact he x hx y hy ((hc _ (by simp [hx]) _ (by simp [hy])).mp hxy)

theorem disjoint_step (tr : Journey q P) (hd : P.disjoint) :
    ∃ Q, Step P Q ∧ Q.raw<P.raw := by
  obtain ⟨e,hn⟩ := geomnext tr.trail hd
  have H : Frame P e (a-(P.b+e)) (a-P.b) := ⟨tr.trail,hd,hn,rfl,rfl⟩
  have hh : 2*(P.b+e)<a := by
    rcases hn.alphamatch tr.trail hd H.room.outer with he|⟨he,_⟩
    · exact H.threecross he
    exact H.threecrossmatch tr.later he
  obtain ⟨Q,hQ,_,_⟩ := step_with tr.trail hd hn hh
  exact ⟨Q,hQ,Q.raw_lt.trans_le hQ.descending⟩

theorem journey_step (tr : Journey q P) :
    ∃ Q, Step P Q ∧ Q.raw<P.raw :=
  (classify tr.trail tr.later).elim (disjoint_step tr) (matched_step tr)

theorem exactly_three (q : Alpha a 3 s c k l h u v) : False := by
  classical
  have hh : ∃ n, ∃ P : Record q, P.raw=n ∧ Journey q P := by
    obtain ⟨P,hP⟩ := journey_start q
    exact ⟨_,P,rfl,hP⟩
  obtain ⟨P,hP,tr⟩ := Nat.find_spec hh
  obtain ⟨Q,hQ,ht⟩ := journey_step tr
  exact Nat.find_min hh (ht.trans_eq hP) ⟨Q,rfl,.step tr hQ⟩

/-- Corollary three: a disjoint first remainder cannot occur with
three maximal branches. -/
theorem three (q : Alpha a m s c k l h u v) (hm : m=3) : False := by
  subst m; exact exactly_three q

end StanleyM3.Three
end

-- === StanleyM3.Track.Pencil ===
section
/-! A homogeneous pencil can be sampled along its second coordinate.
Its value at one and all first-coordinate choices determine the
same cost bound everywhere. -/
namespace StanleyM3.Track
open Polynomial Finset StanleyM3.Many
open scoped Classical
variable {m n k a b c d e f r h u g w W : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {x y z : Fin m → T} {D L : Fin m → T}
variable {p q t : T} {α β γ : ℚ}

def pencilPoly (x y : Fin m → T) (a w : T) : T[X] :=
  ∏ i, (C (w-a*x i)-X*C (y i))

theorem pencil_eval (x y z : Fin m → T) (a w b : T) :
    (pencilPoly x y a w-pencilPoly x z a w).eval b =
      (gap x y z a b).eval w := by
  rw [pencilPoly,pencilPoly,eval_sub,eval_prod,eval_prod,gap,eval_sub,
    Moments.eval_rootsPoly,Moments.eval_rootsPoly]
  congr 1 <;> refine prod_congr rfl fun i _ => ?_ <;>
    rw [eval_sub,eval_C,eval_mul,eval_X,eval_C,line,sub_sub]

theorem homogeneous (x y z : Fin m → T) (a w c : T) :
    (gap x y z (c*a) c).eval (c*w) = c^m*(gap x y z a 1).eval w := by
  rw [gap,gap,eval_sub,eval_sub,Moments.eval_rootsPoly,Moments.eval_rootsPoly,
    Moments.eval_rootsPoly,Moments.eval_rootsPoly,mul_sub,
    show c^m = ∏ _ : Fin m,c by simp,← prod_mul_distrib,← prod_mul_distrib]
  congr 1 <;> refine prod_congr rfl fun i _ => ?_ <;> rw [line,line] <;> ring

theorem pencil_all (h : ∀ a w : T, Van n ((gap x y z a 1).eval w)) (a b w : T) :
    Van n ((gap x y z a b).eval w) := by
  let F := pencilPoly x y a w-pencilPoly x z a w
  have hh (c : ℚ) : Van n (F.eval (C c)) := by
    rw [show F = pencilPoly x y a w-pencilPoly x z a w from rfl,pencil_eval]
    by_cases hc : c=0
    · subst c
      rw [map_zero,gap,show line x y a 0 = line x z a 0 by funext i; simp [line],sub_self,eval_zero]
      exact .zero _
    have he (u : T) : C c*(C c⁻¹*u) = u := by
      rw [← mul_assoc,← map_mul,mul_inv_cancel₀ hc,map_one,one_mul]
    have ht := homogeneous x y z (C c⁻¹*a) (C c⁻¹*w) (C c)
    rw [he,he] at ht
    rw [ht]
    exact (h _ _).left _
  obtain ⟨G,hG⟩ := sample hh
  rw [← pencil_eval,show pencilPoly x y a w-pencilPoly x z a w=F from rfl,hG,eval_mul,eval_C]
  exact dvd_mul_right _ _

theorem translate (h : ∀ a w : T, Van n ((gap x y z a 1).eval w))
    (a b w d : T) (u : ℕ) :
    Van (n+u) ((gap x y z a b).eval (w+X^u*d)-(gap x y z a b).eval w) := by
  apply lipschitz (pencil_all h a b)
  rw [add_sub_cancel_left]; exact dvd_mul_right _ _

end StanleyM3.Track
end

-- === StanleyM3.Track.Rescale ===
section
/-! For each admissible scale the off-diagonal orders give the
precision of a complete product. A single diagonal term fixes the
order used in all translated comparisons. -/
namespace StanleyM3.Track
open Polynomial Finset StanleyM3.Many
open scoped Classical
variable {m n k a b c d e f r h u g w W : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {x y z : Fin m → T} {D L : Fin m → T}
variable {p q t : T} {α β γ : ℚ}

def CrossAt (ρ : Fin m → Fin m → ℕ) (c : ℕ) (A A' : Fin m → T) :=
  ∀ i j, i ≠ j → Van (ρ i j+c) (A i-A' j)

def costs (ρ : Fin m → Fin m → ℕ) (c : ℕ) (i j : Fin m) := ρ i j+c

theorem times_sub (E : Fin m → T) (c : ℕ) (i j : Fin m) :
    times c E i-times c E j = X^c*(E i-E j) := by rw [times,times,mul_sub]

theorem line_prod {t : ℚ} (he : ∀ i j, i ≠ j → Van (ρ i j+c) (times c E i-times c E j))
    (hc : CrossAt ρ c A A') (hp : Term k (A i-A' i) t) (z : T) :
    Van (k+localSum (costs ρ c) i) (atLine A A' E B B' i (X^c*z) 0) := by
  rw [atLine,← mul_prod_erase _ _ (mem_univ i),sub_self,mul_zero,add_zero,zero_mul,add_zero]
  apply hp.low.mul
  apply Van.prod (k:=costs ρ c i)
  intro j hj
  have hn := (mem_erase.mp hj).1.symm
  rw [zero_mul,add_zero,mul_comm (X^c),mul_assoc,← times_sub]
  exact (hc i j hn).add ((he i j hn).left _)

variable (H : Network k d e u w W A A' E B B' Z J ρ)
include H

theorem scaled (c : ℕ) (i j) (hn : i ≠ j) :
    Van (ρ i j+c) (times c E i-times c E j) ∧
    (times c E i-times c E j).coeff (ρ i j+c) ≠ 0 := by
  have hh := H.e_order i j hn
  rw [times_sub,coeff_X_pow_mul]
  exact ⟨by rw [add_comm];exact Van.scale hh.1 c,hh.2⟩

theorem window (hc : c ≤ k) (hp : CrossAt ρ c A A') :
    Window (times c E) A A' (costs ρ c) (u+c) (u+c) := by
  have h₀ := H.pos.trans_le H.low
  refine ⟨H.size,by omega,by omega,fun i j _ => by rw [costs,costs,H.symm],
    fun i j hn => Nat.add_le_add_right (H.between i j hn).1 _,?_,
    fun i j h => (scaled H c i j h).1,fun i j h => (scaled H c i j h).2,hp,?_⟩
  · obtain ⟨i,j,hij,he⟩ := H.achieved
    exact ⟨i,j,hij,by rw [costs,he]⟩
  obtain ⟨i,_,_,_⟩ := H.achieved
  obtain ⟨s,t,ht,ht'⟩ := first_term (sub_ne_zero.mpr (H.unequal i))
  have he (i j) (h : i ≠ j) := (scaled H c i j h).1
  obtain ⟨r,hr,hr'⟩ := den_term (ρ:=costs ρ c) (he i)
    (fun j h => (scaled H c i j h).2) ht ht'
  have hv := H.firstColumn i c (s+localSum (costs ρ c) i) hc (line_prod he hp ht)
  have hv' (a w : T) : Van (s+localSum (costs ρ c) i)
      ((gap (times c E) A A' a 1).eval w) := by
    have h₁ (F : Fin m → T) : times 0 F=F := by funext j;simp [times]
    have hh := main_power (c:=c) A A' E B B' w a
    rw [h₁,h₁] at hh
    rw [hh]; exact (hv _ _).left _
  exact ⟨i,_,r,hr,hr',pencil_all hv',fun a b t d => translate hv' a b t d _⟩


theorem raised (hc : c≤k) (hh : ∀ i j, Van (u+c) (A i-A' j)) : CrossAt ρ c A A' := by
  induction c with
  | zero =>
    intro i j h
    rw [Nat.add_zero]
    exact (H.uniform i j).down ((H.between i j h).2.le.trans H.base)
  | succ c ih =>
    have ht := window H (c:=c) (by omega) (ih (by omega)
      (fun i j => (hh i j).down (by omega)))
    intro i j h
    exact ht.improve (fun _ _ => hh _ _) h

theorem open_at (hu : u≤n) (hc : n≤u+k) (hh : ∀ i j, Van n (A i-A' j)) :
    Window (times (n-u) E) A A' (costs ρ (n-u)) n n := by
  have he : n-u≤k := by omega
  have hr := window H he (raised H he (fun i j => (hh i j).down (by omega)))
  rwa [Nat.add_sub_of_le hu] at hr

omit H in
/-- Opposite diagonal increments at the second scale. -/
theorem opposite (q : Network k d e u w W A A' E B B' Z J ρ)
    (h : ∀ i j, Van (k+e) (A i-A j)) {i : Fin m}
    (hi : (A i-A' i).coeff (k+e)≠0) :
    ∃ j, i≠j ∧ Van (ρ i j+(k+e)+1) ((A i-A' i)+(A j-A' j)) := by
  have := q.wide
  have := q.base
  have := q.pos
  have := q.low
  have ht := open_at q (n:=k+e) (by omega) (by omega)
    (fun i j => (h i j).trans (q.start j))
  obtain ⟨j,hj,he⟩ := ht.opposite hi
  refine ⟨j,hj,he.down ?_⟩
  unfold costs;omega

end StanleyM3.Track
end

-- === StanleyM3.Track.Secant ===
section
/-! The secant identity holds through the full test precision. The
top surviving moment is independent of the omitted node set up to
that precision. No inversion of a nonconstant polynomial is needed. -/
namespace StanleyM3.Track
open Polynomial Finset StanleyM3.Many
open scoped Classical
variable {m n k a b c d e f r h u g w W : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {x y z : Fin m → T} {D L : Fin m → T}
variable {p q t : T} {α β γ : ℚ}

def front (x D : Fin m → T) (r : ℕ) := moments x D (m-r)

theorem erase_level (h : Tests x D f n r) {S : Finset (Fin m)} (hk : k+S.card+r=m) :
    Van (f+n) (eraseSum x D S k - front x D r) := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    rw [erase_empty,front,show m-r=k by simp at hk;omega,sub_self]
    exact .zero _
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hk
    rw [erase_step _ _ _ hi,sub_right_comm]
    exact (ih (by omega)).sub ((h.erase_low (by omega : k+S.card+r<m)).left _)

theorem secant (h : Tests x D f n 1) (h₂ : Tests x (fun i => D i*L i) f n 2)
    (hij : i ≠ j) :
    Van (f+n) ((L i-L j)*front x D 1 -
      (x i-x j)*front x (fun i => D i*L i) 2) := by
  have ht := card_omit hij
  have hd := erase_level h (S:=univ.erase i) (k:=0) (by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin];omega)
  rw [erase_den] at hd
  have hh := erase_level h₂ (S:=omitTwo i j) (k:=0) (by omega)
  have hv := h.erase_low (S:=omitTwo i j) (k:=0) (by omega)
  have hs := ((hh.sub (hv.left (L j))).left (x i-x j)).sub (hd.left (L i-L j))
  convert hs using 1
  linear_combination -(split_secant x D L hij)

theorem means (g : Grid x y z ρ f n) :
    ∃ U V : T, U.coeff 0 ≠ 0 ∧
      ∀ i j, Van n ((mid y z i-mid y z j)*U - (x i-x j)*V) := by
  obtain ⟨U,hU⟩ := (g.one.all (m-1)).dvd
  obtain ⟨V,hV⟩ := (g.two.all (m-2)).dvd
  refine ⟨U,V,?_,fun i j => ?_⟩
  · have he := g.initial
    rwa [lead,edge,hU,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self] at he
  by_cases hij : i=j
  · rw [hij,sub_self,sub_self,zero_mul,zero_mul,sub_self];exact .zero _
  have he := secant g.one g.two hij
  rw [front,front,hU,hV,mul_left_comm _ (X^f),mul_left_comm (x i-x j) (X^f),← mul_sub] at he
  exact he.unscale

end StanleyM3.Track
end

-- === StanleyM3.Track.Factor ===
section
/-! The first variation of A determines the full normalized difference
column of E. The common factor is fixed by dividing a single varying
difference by its nonzero rational constant coefficient. -/
namespace StanleyM3.Track
open Polynomial Finset StanleyM3.Many
open scoped Classical
variable {m n k a b c d e f r h u g w W : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {x y z : Fin m → T} {D L : Fin m → T}
variable {p q t : T} {α β γ : ℚ}

def jumpAt (A : Fin m → T) (k : ℕ) (i j : Fin m) := (A i).coeff k-(A j).coeff k

theorem factorize (h : ¬constantAt A k) (hn : 0<n)
    {R V : T} (hr : R.coeff 0≠0)
    (he : ∀ i j, Van n (C (jumpAt A k i j)*R - (x i-x j)*V)) :
    ∃ (α : ℚ) (F : T), α≠0 ∧ F.coeff 0=1 ∧
      (∀ i j, jumpAt A k i j=α*(x i-x j).coeff 0) ∧
      ∀ i j, Van n ((x i-x j) - C ((x i-x j).coeff 0)*F) := by
  unfold constantAt at h
  push Not at h
  obtain ⟨a,b,hb⟩ := h
  have hh (i j) : jumpAt A k i j*R.coeff 0 = (x i-x j).coeff 0*V.coeff 0 := by
    simpa only [coeff_zero_eq_eval_zero,eval_mul,eval_C] using (he i j).same hn
  have ha : jumpAt A k a b ≠ 0 := sub_ne_zero.mpr hb
  have hv := (hh a b).symm.trans_ne (mul_ne_zero ha hr)
  let α := V.coeff 0 / R.coeff 0
  have hα : α ≠ 0 := div_ne_zero (right_ne_zero_of_mul hv) hr
  have hc (i j) : jumpAt A k i j=α*(x i-x j).coeff 0 := by
    unfold α
    apply mul_right_cancel₀ hr
    rw [hh,mul_right_comm _ _ (R.coeff 0),div_mul_cancel₀ _ hr,mul_comm]
  let B := (x a-x b).coeff 0
  have hB : B ≠ 0 := left_ne_zero_of_mul hv
  refine ⟨α,C B⁻¹ * (x a-x b),hα,?_,hc,fun i j => ?_⟩
  · rw [coeff_C_mul,show (x a-x b).coeff 0=B from rfl,inv_mul_cancel₀ hB]
  have ht := (he i j).sub ((he a b).left (C ((x i-x j).coeff 0)*C B⁻¹))
  rw [hc,hc a b,map_mul,map_mul,show (x a-x b).coeff 0=B from rfl] at ht
  apply Van.cancel_unit (p:=V) _ (right_ne_zero_of_mul hv)
  have hu : C B⁻¹ * (C B:T)=1 := by rw [← map_mul,inv_mul_cancel₀ hB,map_one]
  convert ht.opp using 1
  linear_combination -(C α * C ((x i-x j).coeff 0) * R) * hu

theorem mid_scaled (hs : ∀ i, Van e (y i-z i))
    (hy : ∀ i j, Van e ((y i-y j)-C (jumpAt A k i j)*p)) (i j : Fin m) :
    Van e (mid y z i-mid y z j-2*(C (jumpAt A k i j)*p)) := by
  convert ((hy i j).left 2).sub ((hs i).sub (hs j)) using 1
  rw [mid,mid]; ring


variable (H : Network k d e u w W A A' E B B' Z J ρ)
include H

theorem initial_coeff (h : ¬ constantAt A k)
    (hp : ∀ i j, Van (k+e)
      ((A i-A j)-X^k*C (jumpAt A k i j)*p)) : p.coeff 0=1 := by
  unfold constantAt at h
  push Not at h
  obtain ⟨i,j,hi⟩ := h
  have hh := (hp i j).same (show k < k+e by have := H.pos;omega)
  rw [mul_assoc,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self,coeff_C_mul,coeff_sub] at hh
  apply mul_left_cancel₀ (sub_ne_zero.mpr hi)
  rw [mul_one];exact hh.symm

theorem first_coordinates (h : ¬constantAt A k) :
    ∃ (x : Fin m → T) (R V : T), R.coeff 0 ≠ 0 ∧
      (∀ i j, E i-E j=X^u*(x i-x j)) ∧
      ∀ i j, Van e (C (jumpAt A k i j)*R - (x i-x j)*V) := by
  have hl := H.low
  have hw := H.wide
  have hd := H.base
  have hk : e≤k := by omega
  have ht := open_at H (n:=k) (by omega) (by omega) H.uniform
  obtain ⟨a,b,x,y,z,hx,hy,hz⟩ := ht.coordinates
  obtain ⟨f,hg⟩ := ht.grid hx hy hz
  obtain ⟨U,V,hU,hs⟩ := means hg
  obtain ⟨P,hP⟩ := H.vary h
  have h₀ := initial_coeff H h hP
  have he (i j) : E i-E j=X^u*(x i-x j) := by
    have hh := rescale_diff hx hx i j
    rw [times_sub,show k = k-u+u from (Nat.sub_add_cancel (by omega : u≤k)).symm] at hh
    rw [Nat.add_sub_cancel,pow_add, mul_assoc] at hh
    exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hh
  have hyz (i) : Van e (y i-z i) := by
    have hh := H.start i
    rw [rescale_diff hy hz] at hh
    exact hh.unscale
  have hyy (i j) : Van e ((y i-y j)-C (jumpAt A k i j)*P) := by
    have hh := hP i j
    rw [rescale_diff hy hy,mul_assoc,← mul_sub] at hh
    exact hh.unscale
  refine ⟨x,2*P*U,V,?_,he,fun i j => ?_⟩
  · rw [← constantCoeff_apply,map_mul,map_mul,map_ofNat,constantCoeff_apply,
      constantCoeff_apply,h₀,mul_one]
    exact mul_ne_zero (by norm_num) hU
  convert ((hs i j).down hk).sub ((mid_scaled hyz hyy i j).right U) using 1
  ring

end StanleyM3.Track
end

-- === StanleyM3.Track.Main ===
section
/-! The first scale produces a single unit polynomial, simultaneously
for every base point. The second scale is Track.opposite. -/
namespace StanleyM3.Track
open Polynomial Finset StanleyM3.Many
open scoped Classical
variable {m n k a b c d e f r h u g w W : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {x y z : Fin m → T} {D L : Fin m → T}
variable {p q t : T} {α β γ : ℚ}

theorem affine (q : Network k d e u w W A A' E B B' Z J ρ)
    (h : ¬constantAt A k) : Tracks A E k e u := by
  obtain ⟨x,R,V,hR,he,hv⟩ := first_coordinates q h
  obtain ⟨α,F,hα,hF,hx,hy⟩ := factorize h q.pos hR hv
  intro b
  have hc i : (E i-E b).coeff u = (x i-x b).coeff 0 := by
    rw [he,coeff_X_pow_mul',ite_eq_left le_rfl,tsub_self]
  refine ⟨α,F,hα,hF,fun i => ?_,fun i => ?_⟩
  · rw [hc]; exact hx i b
  rw [hc,he,mul_assoc,← mul_sub]
  exact (hy i b).scale u

end StanleyM3.Track
end

-- === StanleyM3.Many.Main ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

/-- At the initial cut the two recovered columns yield the same
opposite pair, impossible for the new marked row. -/
theorem Network.impossible {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
    {w W : ℕ} (q : Network k d e u w W A A' E B B' Z J ρ) : False := by
  obtain ⟨h,i,hi⟩ := GeoRows.rigid q (Track.affine q)
  obtain ⟨j,hij,hpair⟩ := Track.opposite q h hi
  exact q.reflect_pair hij hi hpair

open RTree M3 StanleyM3.Path
open Cross (Mismatch heights orders underneath)
variable {s w H J δ : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {τ : ℕ → ℚ} {t : RTree}
variable (q : Mismatch a m s c k w H J d e δ l h v v' x y W P)
include q

theorem impossible (hm : 4 ≤ m) : False := by
  rcases q.endpoint.eq_or_lt with hJ|hJ
  · subst J
    obtain ⟨τ,μ,ρ,g⟩ := GeoRows.geometry q hm
    obtain ⟨w',W',hn⟩ := (scene q g).network
    exact hn.impossible
  exact late q hm hJ

end StanleyM3.Many
end

-- === StanleyM3.Main ===
section
/-! ## Reconstruction from the chromatic symmetric function

The only split-size hypothesis concerns the first graph. The vertices of
the two finite trees may have different types, and no roots are specified. -/
namespace StanleyM3
open SimpleGraph
open scoped Classical

variable {a m s c k : ℕ} {l h u v : Multiset RTree}

theorem Cross.Mixed.impossible (q : Cross.Mixed a m s c k l h u v) : False :=
  Cross.beta_mixed q fun p hm => Many.impossible p hm

theorem Disjoint.Alpha.impossible (q : Disjoint.Alpha a m s c k l h u v) : False := by
  rcases q.three.eq_or_lt with hm|hm
  · exact Three.three q hm.symm
  exact Disjoint.four_or_more q hm

/-- A first failure is either shared, mixed, or disjoint. The shared case
is already eliminated by the first-failure partition. -/
theorem M3.Comparison.impossible (q : M3.Comparison a m s c l h u v) : False := by
  obtain ⟨k,_,_,hb⟩ := q.branches
  exact hb.elim Cross.Mixed.impossible Disjoint.Alpha.impossible

variable {V W : Type} [Fintype V] [Fintype W] {T : SimpleGraph V} {T' : SimpleGraph W}

/-- A finite tree with at least three edges of maximum smaller-component
size is determined among all finite trees by its chromatic symmetric function. -/
theorem reconstruct_of_X_eq (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T)
    (hX : NW.X T = NW.X T') : Nonempty (T ≃g T') := by
  by_contra hn
  obtain ⟨_,_,_,_,h⟩ := M3.reduce_graphs hT hT' hm hX hn
  exact h.impossible

/-- Equivalently, the cut polynomial suffices. -/
theorem reconstruct_of_cutU_eq (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T)
    (hU : Cuts.cutU T = Cuts.cutU T') : Nonempty (T ≃g T') :=
  reconstruct_of_X_eq hT hT' hm ((NW.X_eq_iff_cutU_eq hT hT').mpr hU)

/-- Main theorem, using the formal series over positive-integer colourings. -/
theorem main_theorem (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T)
    (hX : NW.ordinaryX T = NW.ordinaryX T') : Nonempty (T ≃g T') :=
  reconstruct_of_X_eq hT hT' hm (NW.ordinaryX_eq_iff_X_eq.mp hX)

theorem ordinaryX_eq_iff_iso (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T) :
    NW.ordinaryX T = NW.ordinaryX T' ↔ Nonempty (T ≃g T') :=
  ⟨main_theorem hT hT' hm,fun ⟨f⟩ => NW.ordinaryX_eq_of_iso f⟩

theorem cutU_eq_iff_iso (hT : T.IsTree) (hT' : T'.IsTree) (hm : 3 ≤ Centroid.m T) :
    Cuts.cutU T = Cuts.cutU T' ↔ Nonempty (T ≃g T') :=
  (NW.ordinaryX_eq_iff_cutU_eq hT hT').symm.trans (ordinaryX_eq_iff_iso hT hT' hm)


/-- A statement of the hypothesis as a comparison between actual edges. -/
def maximizingEdges (T : SimpleGraph V) : Finset (Sym2 V) :=
  T.edgeFinset.filter fun e => ∀ b ∈ T.edgeFinset, Centroid.split T b ≤ Centroid.split T e

theorem card_maximizingEdges (T : SimpleGraph V) : (maximizingEdges T).card = Centroid.m T := by
  rw [Centroid.m,Centroid.count_splits,maximizingEdges]
  congr 1
  refine Finset.filter_congr fun e he => ⟨fun h => le_antisymm ?_
    (Centroid.split_le (mem_edgeFinset.mp he)),fun h b hb => ?_⟩
  · apply Multiset.sup_le.mpr
    intro n hn
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hn
    exact h b (Finset.mem_val.mp hb)
  exact (Centroid.split_le (mem_edgeFinset.mp hb)).trans_eq h

theorem reconstruct_of_three_maximizers (hT : T.IsTree) (hT' : T'.IsTree)
    (hm : 3 ≤ (maximizingEdges T).card)
    (hX : NW.ordinaryX T = NW.ordinaryX T') : Nonempty (T ≃g T') :=
  main_theorem hT hT' ((card_maximizingEdges T) ▸ hm) hX

end StanleyM3
end

end
