import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup061OrbitCycles
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup000Mapping
import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup053EqualCounts

section zOrbitByEdge

/-! The tail mass on paths with specified first link is the mass of shorter paths with the corresponding marked link. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K] {W : ℕ → Arr K[X] → ℝ}

lemma tail_edge (hp : Irreducible P) (ht : P.map θ=P) (h : PathWeight θ P W)
    (hb : B ∈ links s t P) (H : K[X]) :
    (∑ N ∈ links t s (H*P), (primitive P (N*B)-cyclic θ P (N*B))*W s (N*B)) =
    ∑ M ∈ links t t H, primitive P (sandwichAt θ M B)*W t M := by
  refine Eq.trans (b:=∑ N ∈ links t s (H*P), if Div P (B.map (frob θ)*N)
        then primitive P (N*B)*W s (N*B) else 0) ?_ ?_
  · refine sum_congr rfl fun N hn => ?_
    rw [tail_value]
    by_cases he : Div P (N*B)
    · simp [primitive,he]
    rw [rotated_tail hp ht (link_det hb)
      (by rw [link_det hn];exact dvd_mul_left _ _) he]
  rw [shorten_sum hp (link_frob ht hb) H (fun N => primitive P (N*B)*W s (N*B))]
  refine sum_congr rfl fun M hm => ?_
  rw [← h.shorten hm hb]
  rfl

lemma tail_empty (θ : K →+* K) (P H : K[X]) (W : ℕ → Arr K[X] → ℝ) (s : ℕ) :
    (∑ M ∈ links s s H, if (M.map (AdjoinRoot.mk P)).Blank
      then (primitive P M-cyclic θ P M)*W s M else 0)=0 := by
  refine sum_eq_zero fun M _ => ?_
  rw [← div_iff_blank]
  split
  next he => simp [primitive,cyclic,he,Tail.of_div θ he]
  rfl

end DSWBlock.Cover

end

end zOrbitByEdge

section zOrbitRows

/-! Row sums of fork masses equal the noncyclic part of the primitive return. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K] {W : ℕ → Arr K[X] → ℝ}

lemma fork_row (hp : Irreducible P) (ht : P.map θ=P) (h : PathWeight θ P W)
    (H : K[X]) (s : ℕ) :
    (∑ t ∈ range (s+P.natDegree+1), forkAt θ P W H s t) =
    primAt P W (H*(P*P)) s - loopAt θ P W (H*(P*P)) s := by
  have he := path_sum hp (H*P) s s (fun M => (primitive P M-cyclic θ P M)*W s M)
  rw [tail_empty,nsmul_zero,add_zero,mul_assoc H] at he
  rw [primAt,loopAt,← mul_sub,← sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [← he,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [forkAt,smul_eq_mul]
  congr 2
  exact sum_congr rfl fun _ hb => (tail_edge hp ht h hb _).symm

lemma fork_empty (θ : K →+* K) (P H : K[X]) (W : ℕ → Arr K[X] → ℝ)
    (he : s+P.natDegree<t ∨ t+P.natDegree<s) :
    forkAt θ P W H s t=0 := by
  have hh : links s t P=∅ := by
    by_contra hn
    obtain ⟨B,hb⟩ := nonempty_iff_ne_empty.mpr hn
    obtain ⟨_,_,h₁,h₂⟩ := link_deg hb
    omega
  simp [forkAt,hh]

end DSWBlock.Cover

end

end zOrbitRows

section zOrbitRectangle

/-! Exchanging the two endpoints costs one step of height cut, uniformly in the path length. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K] {W : ℕ → Arr K[X] → ℝ}

lemma by_row_le (A : ℕ → ℕ → ℝ) (p k : ℕ) (ha : ∀ s t, 0 ≤ A s t)
    (he : ∀ s t, s+p<t ∨ t+p<s → A s t=0) :
    (∑ s ∈ range k, ∑ t ∈ range (s+p+1), A s t) ≤
      ∑ t ∈ range (k+p), ∑ s ∈ range (t+p+1), A s t := by
  refine le_trans (b:=∑ s ∈ range k, ∑ t ∈ range (k+p), A s t) ?_ ?_
  · refine sum_le_sum fun s hs => sum_le_sum_of_subset_of_nonneg
      (range_mono ?_) (fun t _ _ => ha _ _)
    rw [mem_range] at hs
    omega
  rw [sum_comm]
  refine sum_le_sum fun t _ => ?_
  rcases le_total k (t+p+1) with h|h
  · exact sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => ha _ _
  apply ge_of_eq
  refine sum_subset (range_mono h) fun s _ hs => he s t (.inr ?_)
  rw [mem_range] at hs
  omega

lemma by_col_le (A : ℕ → ℕ → ℝ) (p k : ℕ) (ha : ∀ s t, 0 ≤ A s t)
    (he : ∀ s t, s+p<t ∨ t+p<s → A s t=0) :
    (∑ t ∈ range k, ∑ s ∈ range (t+p+1), A s t) ≤
      ∑ s ∈ range (k+p), ∑ t ∈ range (s+p+1), A s t :=
  by_row_le (fun t s => A s t) p k (fun _ _ => ha _ _) (fun _ _ h => he _ _ h.symm)

end DSWBlock.Cover

end

end zOrbitRectangle

section zOrbitWindow

/-! Full and cyclic masses up to a height cutoff and their positivity. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K] {W : ℕ → Arr K[X] → ℝ}

def fullMass (P : K[X]) (W : ℕ → Arr K[X] → ℝ) (k n : ℕ) :=
  ∑ s ∈ range k, fullAt W (P^(2*n)) s
def primMass (P : K[X]) (W : ℕ → Arr K[X] → ℝ) (k n : ℕ) :=
  ∑ s ∈ range k, primAt P W (P^(2*n)) s
def loopMass (θ : K →+* K) (P : K[X]) (W : ℕ → Arr K[X] → ℝ) (k n : ℕ) :=
  ∑ s ∈ range k, loopAt θ P W (P^(2*n)) s

lemma prim_difference (hm : P.Monic) (h : PathWeight θ P W) (k n : ℕ) :
    primMass P W k (n+1)=fullMass P W k (n+1)-fullMass P W k n := by
  rw [primMass,fullMass,fullMass,← sum_sub_distrib,Nat.mul_add,mul_one,pow_add,pow_two]
  exact sum_congr rfl fun _ _ => primAt_eq hm h _ _

lemma loop_mono (h : PathWeight θ P W) (hk : k ≤ r) (n : ℕ) :
    loopMass θ P W k n ≤ loopMass θ P W r n := by
  refine sum_le_sum_of_subset_of_nonneg (range_mono hk)
    (fun s _ _ => mul_nonneg (volume_pos K s).le (sum_nonneg fun M _ =>
      mul_nonneg ?_ (h.nonneg _ _)))
  unfold cyclic
  split <;> simp

lemma mass_nonneg (h : PathWeight θ P W) (k n : ℕ) :
    0 ≤ fullMass P W k n :=
  sum_nonneg fun _s _ => mul_nonneg (volume_pos ..).le (sum_nonneg fun _ _ => h.nonneg _ _)

lemma loop_nonneg (h : PathWeight θ P W) (k n : ℕ) : 0 ≤ loopMass θ P W k n := by
  simpa only [loopMass,range_zero,sum_empty] using loop_mono h (Nat.zero_le k) n

lemma loop_le_prim (h : PathWeight θ P W) (k n : ℕ) :
    loopMass θ P W k n ≤ primMass P W k n := by
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun M _ => mul_le_mul_of_nonneg_right ?_ (h.nonneg _ _))
    (volume_pos ..).le
  by_cases he : Div P M
  · simp [primitive,cyclic,he,Tail.of_div θ he]
  rw [primitive,ite_eq_right he,cyclic]
  split <;> simp

end DSWBlock.Cover

end

end zOrbitWindow

section zOrbitEndpoints

/-! The two end sums of the tail correspondence at successive positive half lengths. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K] {W : ℕ → Arr K[X] → ℝ}

lemma end_rows (hp : Irreducible P) (ht : P.map θ=P) (h : PathWeight θ P W)
    (k n : ℕ) :
    (∑ s ∈ range k, ∑ t ∈ range (s+P.natDegree+1),
      forkAt θ P W (P^(2*n)) s t) =
    primMass P W k (n+1)-loopMass θ P W k (n+1) := by
  rw [primMass,loopMass,← sum_sub_distrib,Nat.mul_add,mul_one,pow_add,pow_two]
  exact sum_congr rfl fun _ _ => fork_row hp ht h _ _

lemma end_columns (hp : Irreducible P) (ht : P.map θ=P) (W : ℕ → Arr K[X] → ℝ)
    (k n : ℕ) (hn : 0<n) :
    (∑ t ∈ range k, ∑ s ∈ range (t+P.natDegree+1),
      forkAt θ P W (P^(2*n)) s t) =
    (Fintype.card K:ℝ)^P.natDegree * primMass P W k n-loopMass θ P W k n := by
  rw [primMass,loopMass,mul_sum,← sum_sub_distrib,show 2*n=2*n-1+1 by omega,pow_succ]
  exact sum_congr rfl fun _ _ => fork_column hp ht _ _ _

lemma ends (hp : Irreducible P) (hd : P.natDegree=1) (ht : P.map θ=P)
    (h : PathWeight θ P W) (k n : ℕ) (hn : 0<n) :
    primMass P W k (n+1)-loopMass θ P W k (n+1) ≤
      (Fintype.card K:ℝ)*primMass P W (k+1) n-loopMass θ P W (k+1) n ∧
    (Fintype.card K:ℝ)*primMass P W k n-loopMass θ P W k n ≤
      primMass P W (k+1) (n+1)-loopMass θ P W (k+1) (n+1) := by
  have hu := by_row_le (forkAt θ P W (P^(2*n))) P.natDegree k (fun _ _ => fork_nonneg h)
    (fun _ _ => fork_empty _ _ _ _)
  have hl := by_col_le (forkAt θ P W (P^(2*n))) P.natDegree k (fun _ _ => fork_nonneg h)
    (fun _ _ => fork_empty _ _ _ _)
  rw [end_rows hp ht h,end_columns hp ht W _ _ hn,hd,pow_one] at hu hl
  exact ⟨hu,hl⟩

end DSWBlock.Cover

end

end zOrbitEndpoints

section zOrbitTelescope

/-! Two estimates in opposite directions from the cyclic trace, without a boundary estimate at high vertices. -/
noncomputable section
open Polynomial Finset
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K : Type} [Field K] {P Q H L : K[X]} {θ : K →+* K} {s t n k r m u : ℕ}
  {A B M N : Arr K[X]}
variable [Fintype K] {W : ℕ → Arr K[X] → ℝ}

theorem full_from_loop (hp : Irreducible P) (hm : P.Monic) (hd : P.natDegree=1)
    (ht : P.map θ=P) (h : PathWeight θ P W) (k n : ℕ) :
    fullMass P W k (n+1) ≤ loopMass θ P W k (n+1) +
      (Fintype.card K:ℝ)*fullMass P W (k+1) n + fullMass P W k 1 := by
  induction n with
  | zero =>
    exact le_add_of_nonneg_left (add_nonneg (loop_nonneg h _ _)
      (mul_nonneg (by positivity) (mass_nonneg h _ _)))
  | succ i ih =>
    have he := (ends hp hd ht h k (i+1) (by omega)).1
    rw [prim_difference hm h,prim_difference hm h] at he
    linarith only [he,ih,loop_mono h (Nat.le_succ k) (i+1)]

theorem loop_from_full (hp : Irreducible P) (hm : P.Monic) (hd : P.natDegree=1)
    (ht : P.map θ=P) (h : PathWeight θ P W) (k n : ℕ) :
    loopMass θ P W (k+1) (n+1) ≤ fullMass P W (k+1) (n+1) -
      (Fintype.card K:ℝ)*fullMass P W k n + (Fintype.card K:ℝ)*fullMass P W k 0 := by
  induction n with
  | zero =>
    rw [sub_add_cancel]
    refine (loop_le_prim h (k+1) (0+1)).trans ?_
    rw [prim_difference hm h]
    exact sub_le_self _ (mass_nonneg h _ _)
  | succ i ih =>
    have he := (ends hp hd ht h k (i+1) (by omega)).2
    rw [prim_difference hm h,prim_difference hm h] at he
    linarith only [he,ih,loop_mono h (Nat.le_succ k) (i+1)]

end DSWBlock.Cover

end

end zOrbitTelescope

section zCoverArithmetic

/-! Comparison for a choice of a splitting field, root and sufficiently large ambient field. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

variable {L : Type} [Field L] [Algebra L F] [IsAlgClosed L] [IsAlgClosed F]
  [Fintype K] [Fintype E] {P : K[X]} {a : E} {x : Fin (2*l) → F}

omit [IsAlgClosed L] [IsAlgClosed F] [Fintype K] [Fintype E] in
lemma disjoint_at_root (κ : K →+* E) (j : E →+* F)
    (hc : IsCoprime Q P) (ha : (P.map κ).eval a=0) :
    IsCoprime (Q.map (j.comp κ)) (X-C (j a)) := by
  rw [← Polynomial.map_map,← map_C,← map_X j,← Polynomial.map_sub,isCoprime_map]
  exact ((isCoprime_map κ).mpr hc).of_isCoprime_of_dvd_right (dvd_iff_isRoot.mpr ha)

theorem selected_le [Fintype (AdjoinRoot Q)] (κ : K →+* E)
    [Fintype (AdjoinRoot (Q.map κ))] (j : E →+* F)
    (hq : Q.Monic) (hc : IsCoprime Q P) (hp : Irreducible P) (hm : P.Monic)
    (ha : (P.map κ).eval a=0) (he : Fintype.card E=Fintype.card K^P.natDegree)
    (ho : (2:K)≠0) (hn : 1<u*P.natDegree) (hr : u<r)
    (hj : ∃ i : E →+* L, (algebraMap L F).comp i=j)
    (hl : u+(u*P.natDegree-1)<l) (hx : IsTranscendenceBasis L x) (k : ℕ) :
    count (selected (j.comp κ) Q (P^(2*u)) (u*P.natDegree) k) ≤
    count (pack (powerHom κ) (residuePower κ Q) ((X-C a)^(2*u)) u r) := by
  obtain ⟨b,hb⟩ := ground_side (j.comp κ) hq
  obtain ⟨e,hj'⟩ := upper_side κ j hq he
  have hi : ∃ i : K →+* L, (algebraMap L F).comp i=j.comp κ := by
    obtain ⟨i,rfl⟩ := hj
    exact ⟨i.comp κ,rfl⟩
  rw [← hb]
  refine selected_transfer b e (powerHom_apply _) hp hm ?_ hn ho ?_ ?_
    hl hx hr (hq.map _) (hq.map _) (map_lift hi _) ?_ (residuePower_honors _ _)
    (residuePower_honors _ _) k
  · rw [hb,hj',← Polynomial.map_map,eval_map_apply,ha,dswRoot_map_zero]
  · rwa [hb]
  · rwa [hj']
  rw [hj']
  exact disjoint_at_root κ j hc ha

end DSWBlock.Cover

end

end zCoverArithmetic

section zCoverSelectedBound

/-! Comparison over finite fields for all degrees at least two, with only square discriminants omitted. -/
noncomputable section
open Polynomial
open scoped Classical
namespace DSWBlock.Cover
open Arr Plane
variable {K E F : Type} [Field K] [Field E] [Field F]
  {ι : K →+* F} {θ : K →+* K} {σ : F →+* F}
  {Q H f g : K[X]} {U D h : F[X]} {s t r k l u d n q : ℕ}

variable [Fintype K] [Fintype E] {P : K[X]} {a : E}

theorem selected_bound [Fintype (AdjoinRoot Q)] (κ : K →+* E)
    [Fintype (AdjoinRoot (Q.map κ))]
    (hq : Q.Monic) (hc : IsCoprime Q P) (hp : Irreducible P) (hm : P.Monic)
    (ha : (P.map κ).eval a=0) (he : Fintype.card E=Fintype.card K^P.natDegree)
    (ho : (2:K)≠0) (hd : 2≤P.natDegree) (hu : 0<u) (hr : u<r) (k : ℕ) :
    ∃ (F : Type) (_ : Field F) (j : E →+* F),
      count (selected (j.comp κ) Q (P^(2*u)) (u*P.natDegree) k) ≤
      count (pack (powerHom κ) (residuePower κ Q) ((X-C a)^(2*u)) u r) := by
  let L := AlgebraicClosure E
  let l := u+(u*P.natDegree-1)+1
  let F := Lang.Ambient L (2*l)
  let j : E →+* F := (algebraMap L F).comp (algebraMap E L)
  have hn : 1<u*P.natDegree := lt_of_lt_of_le hd (Nat.le_mul_of_pos_left _ hu)
  exact ⟨F,inferInstance,j,selected_le κ j hq hc hp hm ha he ho hn hr
    ⟨algebraMap E L,rfl⟩ (Nat.lt_succ_self _) (Lang.generic_basis L (2*l)) k⟩

end DSWBlock.Cover

end

end zCoverSelectedBound

section zGramSecond

/-! The Gram product of two terms spaced by two indices has just one boundary correction. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {V : ℕ → FamilyEnd K R} (h : GramLaw k L V)

omit [CommRing R] in
lemma pair_square_cut {a : ℝ} (n : ℕ) (F G : HeckeFamily K R) :
    0 ≤ pairN n F F - 2*a*pairN n F G + a^2*pairN n G G := by
  have hp := pairN_pos n (F + (-a) • G)
  rw [pairN_add,pairN_smul,pairN_add_right,pairN_add_right,pairN_smul_right,
    pairN_smul_right,pairN_comm n G F] at hp
  linarith

include h
lemma GramLaw.zero (hf : Clean F) (hs : Stops n F) :
    kernel k n V F F 0 = pairN n (V 0 F) F := by
  simpa [kernel] using h.drop hf hs hs 0 (l:=n) (by simp)

lemma GramLaw.second (hf : Clean F) (hs : Stops n F) (m : ℕ)
    (hl : n+(2*m+2)*k ≤ l) :
    pairN l (V (m+2) F) (V m F) =
      kernel k n V F F (m+1) - L^(2*(m+1)) * pairN n (V 0 F) F := by
  induction m with
  | zero =>
    rw [h.drop hf hs hs 2 (by simpa using hl),h.square hf hf hs hs 0,h.zero hf hs]
    norm_num
  | succ m ih =>
    have he := h.shift hf hf hs hs (m+2) m (l:=l)
      (by rwa [show m+2+m+2=2*(m+1)+2 by omega])
    rw [show m+2+m+2=2*(m+1+1) by omega] at he
    have hh : n+(2*m+2)*k ≤ l := le_trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega : 2*m+2 ≤ 2*(m+1)+2)) n) hl
    rw [show m.succ + 2 = m+2+1 by omega,he,ih hh,h.square hf hf hs hs m.succ]
    simp only [Nat.mul_succ,pow_add]
    ring

end DSWBlock.Plane

end

end zGramSecond

section zGramLower

/-! One-sided lower bound for Chebyshev differences, without any spectral hypothesis. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {V : ℕ → FamilyEnd K R} (h : GramLaw k L V)
include h

lemma GramLaw.base_pos (hf : Clean F) (hs : Stops n F) :
    0 ≤ pairN n (V 0 F) F := by
  rw [← h.zero hf hs,kernel]
  exact pairN_pos _ _

lemma GramLaw.lower (hf : Clean F) (hs : Stops n F) (m : ℕ) :
    -(2*L^(2*(m+1))) * pairN n (V 0 F) F ≤
      pairN n (V (2*(m+1)) F) F - L^2 * pairN n (V (2*m) F) F := by
  cases m with
  | zero =>
    have he := h.square hf hf hs hs 0
    rw [h.zero hf hs] at he
    have hn : 0 ≤ kernel k n V F F (0+1) := pairN_pos _ _
    norm_num at he hn ⊢
    linarith
  | succ m =>
    let l := n+(2*m+2)*k
    have hh (i : ℕ) (hi : i ≤ 2*m+2) :
        pairN l (V i F) (V i F) = kernel k n V F F i :=
      ((show Stops (n+i*k) (V i F) from (h.step i).stops hs).pair
        (Nat.add_le_add_left (Nat.mul_le_mul_right k hi) n) _)
    have hn := pair_square_cut (a:=L^2) l (V (m+2) F) (V m F)
    rw [hh _ (by omega),hh m (by omega),h.second hf hs m le_rfl] at hn
    have ha := h.square hf hf hs hs (m+1)
    have hb := h.square hf hf hs hs m
    rw [ha] at hn
    rw [show 2*(m.succ+1) = 2*(m+1)+2 by omega,pow_add]
    rw [show 2*(m+1)+2=2*(m+1+1) by omega]
    linear_combination hn - (L^2) * hb

end DSWBlock.Plane

end

end zGramLower

section zHeightCharge

/-! The mass at a height, after dividing by the stabilizer weight, is bounded uniformly in that height. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {V : ℕ → FamilyEnd K R}

lemma GramLaw.base_le (h : GramLaw k L V) (hf : Clean F) (hs : Stops n F) :
    pairN n (V 0 F) F ≤ normN n F ^ 2 := by
  have he := h.drop hf hs hs 0 (l:=n) (by simp)
  have hh := pair_square_cut (a:=1) n (V 0 F) F
  rw [normN_sq]
  linarith

def heightCharge (R : Type) [CommRing R] [Fintype R] : ℝ :=
  ∑ x ∈ prims R, ‖pulse x‖^2

def heightTrace (V : ℕ → FamilyEnd K R) (s m : ℕ) : ℝ :=
  returnTrace (V (2*m)) s / volume K s

lemma charge_pos (R : Type) [CommRing R] [Fintype R] :
    0 ≤ heightCharge R := sum_nonneg fun _ _ => sq_nonneg _

lemma GramLaw.charge (h : GramLaw k L V) (s : ℕ) :
    heightTrace V s 0 ≤ heightCharge R := by
  rw [heightTrace,Nat.mul_zero,div_le_iff₀ (volume_pos K s),returnTrace,heightCharge,sum_mul]
  refine sum_le_sum fun x hx => ?_
  refine (h.base_le (origin_clean hx s) (origin_stops K s x)).trans ?_
  rw [origin,pin_norm (Nat.lt_succ_self s),mul_comm]

def heightDiff (L : ℝ) (V : ℕ → FamilyEnd K R) (s : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => heightTrace V s (m+1) - L^2 * heightTrace V s m

lemma GramLaw.height_lower (h : GramLaw k L V) (s m : ℕ) :
    -(2*L^(2*m))*heightCharge R ≤ heightDiff L V s m := by
  cases m with
  | zero => simp [heightDiff,charge_pos]
  | succ m =>
    have ht : 0 ≤ L^(2*(m+1)) := by rw [pow_mul]; positivity
    have hh := mul_le_mul_of_nonpos_left (h.charge s)
      (show -(2*L^(2*(m+1))) ≤ 0 by linarith)
    refine hh.trans ?_
    rw [heightDiff,heightTrace,heightTrace,heightTrace,Nat.mul_zero,← mul_div_assoc,
      ← mul_div_assoc,← sub_div]
    apply div_le_div_of_nonneg_right _ (volume_pos K s).le
    rw [returnTrace,returnTrace,returnTrace,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun x hx => h.lower (origin_clean hx s) (origin_stops K s x) m

end DSWBlock.Plane

end

end zHeightCharge

section zRateTools

/-! The one-sided rate is stable under addition, changes at finitely many indices and positive rescaling. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {a b : ℕ → ℝ}

lemma UpperRate.plus (ha : UpperRate L a) (hb : UpperRate L b) :
    UpperRate L (fun m => a m + b m) := by
  intro B h
  obtain ⟨C,hc,ic⟩ := ha B h
  obtain ⟨D,hd,id⟩ := hb B h
  refine ⟨C+D,add_pos hc hd,fun m => ?_⟩
  rw [add_mul]
  exact add_le_add (ic m) (id m)

lemma UpperRate.scale (ha : UpperRate L a) {c : ℝ} (hc : 0 < c) :
    UpperRate L (fun m => c*a m) := by
  intro B h
  obtain ⟨C,hp,ic⟩ := ha B h
  refine ⟨c*C,mul_pos hc hp,fun m => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ic m) hc.le

lemma UpperRate.tail (ha : UpperRate L a) (hl : 0 < L) (n : ℕ)
    (he : ∀ m, n ≤ m → b m ≤ a m) : UpperRate L b := by
  intro B h
  have hp := hl.trans h
  obtain ⟨C,hc,ic⟩ := ha B h
  let D := ∑ i ∈ range n, |b i|/B^(2*i)
  have hd : 0 ≤ D := sum_nonneg fun i _ => by positivity
  refine ⟨C+D,by positivity,fun m => ?_⟩
  by_cases hm : n ≤ m
  · exact (he m hm).trans ((ic m).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd) (by positivity)))
  have hy : |b m|/B^(2*m) ≤ D :=
    single_le_sum (f:=fun i => |b i|/B^(2*i)) (fun i _ => by positivity)
      (mem_range.mpr (by omega))
  exact (le_abs_self _).trans ((div_le_iff₀ (by positivity : 0 < B^(2*m))).mp
    (hy.trans (le_add_of_nonneg_left hc.le)))

end DSWBlock.Plane

end

end zRateTools

section zHeightTotal

/-! Summing the Chebyshev differences over a growing range of heights. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}


variable {V : ℕ → FamilyEnd K R}

def aggregate (k r : ℕ) (L : ℝ) (V : ℕ → FamilyEnd K R) (m : ℕ) : ℝ :=
  ∑ s ∈ range (r+m*k), heightDiff L V s m

def chargeCost (R : Type) [CommRing R] [Fintype R] (k r : ℕ) (L : ℝ) (m : ℕ) : ℝ :=
  ↑(r+m*k) * (2*L^(2*m)*heightCharge R)

lemma charge_rate (R : Type) [CommRing R] [Fintype R] (k r : ℕ) (hl : 0 < L) :
    UpperRate L (chargeCost R k r L) := by
  have hc := charge_pos R
  apply slow_rate hl (C:=((r:ℝ)+k)*2*heightCharge R) (by positivity)
  intro m
  have hh : (↑(r+m*k):ℝ) ≤ (↑(2*m:ℕ)+1 : ℝ)*((r:ℝ)+k) := by
    push_cast
    nlinarith [show 0 ≤ (m:ℝ)*r by positivity,show 0 ≤ (m:ℝ)*k by positivity]
  have hp : 0 ≤ L^(2*m) := by positivity
  unfold chargeCost
  exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 2*L^(2*m)*heightCharge R)).trans
    (le_of_eq (by ring))

lemma GramLaw.aggregate_le (h : GramLaw k L V) (hs : s < r+m*k) :
    heightDiff L V s m ≤ aggregate k r L V m + chargeCost R k r L m := by
  let d := 2*L^(2*m)*heightCharge R
  have hh (i : ℕ) : 0 ≤ heightDiff L V i m + d := by
    unfold d
    linarith only [h.height_lower i m]
  have hd := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (by rw [pow_mul]; positivity : 0 ≤ L^(2*m))) (charge_pos R)
  have ht := single_le_sum (f:=fun i => heightDiff L V i m + d) (fun i _ => hh i)
    (mem_range.mpr hs)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at ht
  exact (le_add_of_nonneg_right hd).trans ht

end DSWBlock.Plane

end

end zHeightTotal

section zWholeHeight

/-! An upper bound on a single sum recovers all height bounds and the sharp norm. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {V : ℕ → FamilyEnd K R} (h : GramLaw k L V)
include h

lemma GramLaw.from_sum (hk : 0 < k) (hl : 0 < L)
    (ht : UpperRate L (aggregate k r L V)) (s : ℕ) :
    UpperRate L (heightTrace V s) := by
  have hd : UpperRate L (heightDiff L V s) := by
    apply (ht.plus (charge_rate R k r hl)).tail hl (s+1)
    intro m hm
    have he : m ≤ m*k := by simpa using Nat.mul_le_mul_left m hk
    exact h.aggregate_le (by omega)
  apply hd.feedback hl
  intro m
  rw [heightDiff]
  ring

lemma GramLaw.from_sum_returns (hk : 0 < k) (hl : 0 < L)
    (ht : UpperRate L (aggregate k r L V)) (s : ℕ) :
    EvenReturns L V s := by
  have hq := (h.from_sum hk hl ht s).scale (volume_pos K s)
  unfold heightTrace at hq
  simp only [mul_div_cancel₀ _ (volume_pos K s).ne'] at hq
  exact hq

theorem GramLaw.from_sum_norm (hk : 0 < k) (hl : 0 < L)
    (ht : UpperRate L (aggregate k r L V)) (hf : Clean F) (hs : Stops n F) :
    normN n (V 1 F) ≤ 2*L*normN n F :=
  (h.step 1).bound h.moments hl (h.from_sum_returns hk hl ht) hf hs

end DSWBlock.Plane

end

end zWholeHeight

section zGramUpper

/-! The complementary square identity gives a sharp upper bound on each Chebyshev difference. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {V : ℕ → FamilyEnd K R} (h : GramLaw k L V)

def stepBound (L : ℝ) (V : ℕ → FamilyEnd K R) : Prop :=
  ∀ n F, Clean F → Stops n F → normN n (V 1 F) ≤ 2*L * normN n F

omit [CommRing R] in
lemma pair_square_plus {a : ℝ} (n : ℕ) (F G : HeckeFamily K R) :
    pairN n (F + a • G) (F + a • G) =
      pairN n F F + 2*a*pairN n F G + a^2*pairN n G G := by
  rw [pairN_add,pairN_smul,pairN_add_right,pairN_add_right,pairN_smul_right,
    pairN_smul_right,pairN_comm n G F]
  ring

lemma stepBound.sq (hb : stepBound L V) (hf : Clean F) (hs : Stops n F) :
    pairN n (V 1 F) (V 1 F) ≤ 4*L^2 * pairN n F F := by
  have hd := pow_le_pow_left₀ (normN_pos n _) (hb n F hf hs) 2
  rw [normN_sq,mul_pow,normN_sq] at hd
  linarith

include h

lemma GramLaw.upper (hb : stepBound L V) (hf : Clean F) (hs : Stops n F) (m : ℕ) :
    pairN n (V (2*(m+1)) F) F - L^2 * pairN n (V (2*m) F) F ≤
      (2*L^(2*(m+1))) * pairN n (V 0 F) F := by
  cases m with
  | zero =>
    have he := h.square hf hf hs hs 0
    rw [h.zero hf hs] at he
    have hu := hb.sq ((h.step 0).clean hf) (h.stops hs 0 (l:=n+1*k) (by simp))
    rw [h.moments.zero hf,((h.stops hs 0 (l:=n) (by simp)).pair (Nat.le_add_right _ _)),
      h.drop hf hs hs 0 (by simp)] at hu
    unfold kernel at he
    norm_num at he hu ⊢
    linarith
  | succ m =>
    let l := n+(2*m+2)*k
    have hh (i : ℕ) (hi : i ≤ 2*m+2) :
        pairN l (V i F) (V i F) = kernel k n V F F i :=
      ((show Stops (n+i*k) (V i F) from (h.step i).stops hs).pair
        (Nat.add_le_add_left (Nat.mul_le_mul_right k hi) n) _)
    have hu := hb.sq ((h.step (m+1)).clean hf) (h.stops hs (m+1) (l:=l)
      (Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega)) n))
    rw [h.moments.succ hf,pair_square_plus,hh _ (by omega),hh m (by omega),
      hh (m+1) (by omega),h.second hf hs m le_rfl,h.square hf hf hs hs (m+1)] at hu
    have hb' := h.square hf hf hs hs m
    rw [show 2*(m.succ+1) = 2*(m+1)+2 by omega,pow_add]
    rw [show 2*(m+1)+2=2*(m+1+1) by omega]
    linear_combination hu + (L^2) * hb'

end DSWBlock.Plane

end

end zGramUpper

section zHeightIff

/-! An equivalence for one upper bound on a single sequence, for every choice of the initial cutoff. -/
noncomputable section
open Polynomial Finset CuspWindow AdjoinRoot
open OddEulerRemoval (divs)
open scoped Classical InnerProductSpace
namespace DSWBlock.Plane
variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]
  {π : K[X] →+* R} {H P J : K[X]} {n m s t b : ℕ} {D : Arr K}
  {F G : HeckeFamily K R} {T : HeckeFamily K R → HeckeFamily K R} {k r l : ℕ} {L : ℝ}

variable {V : ℕ → FamilyEnd K R} (h : GramLaw k L V)
include h

lemma GramLaw.height_upper (hb : stepBound L V) (s m : ℕ) :
    heightDiff L V s m ≤ 2*L^(2*m)*heightCharge R := by
  cases m with
  | zero => simp [heightDiff,charge_pos]
  | succ m =>
    have ht : 0 ≤ L^(2*(m+1)) := by rw [pow_mul]; positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.charge s)
      (by positivity : 0 ≤ 2*L^(2*(m+1))))
    rw [heightDiff,heightTrace,heightTrace,heightTrace,Nat.mul_zero,← mul_div_assoc,
      ← mul_div_assoc,← sub_div]
    apply div_le_div_of_nonneg_right _ (volume_pos K s).le
    rw [returnTrace,returnTrace,returnTrace,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_le_sum fun x hx => h.upper hb (origin_clean hx s) (origin_stops K s x) m

lemma GramLaw.aggregate_upper (hb : stepBound L V) (r m : ℕ) :
    aggregate k r L V m ≤ chargeCost R k r L m := by
  have hu := sum_le_sum (s:=range (r+m*k)) fun s _ => h.height_upper hb s m
  simpa only [aggregate,chargeCost,sum_const,card_range,nsmul_eq_mul] using hu

theorem GramLaw.total_iff (hk : 0 < k) (hl : 0 < L) (r : ℕ) :
    UpperRate L (aggregate k r L V) ↔ stepBound L V := by
  refine ⟨fun ht _ _ hf hs => h.from_sum_norm hk hl ht hf hs,fun hb => ?_⟩
  exact (charge_rate R k r hl).tail hl 0 (fun m _ => h.aggregate_upper hb r m)

end DSWBlock.Plane

end

end zHeightIff
