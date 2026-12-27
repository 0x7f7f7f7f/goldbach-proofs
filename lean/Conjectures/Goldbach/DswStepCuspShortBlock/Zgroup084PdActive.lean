import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup083PdKoszul

section zPdActive

/-! Characterization of the first surviving classes by horizontal rows. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}
variable {a b : Set Ω} {D M L : Module.End K (Rows w s)}
open Forms Forms.Koszul
variable {I : Type} [Fintype I] {A B₀ : Finset I} {e : Order I} {i : I}
  {U : I → Module.End K (Rows w Set.univ)}

lemma zero_class {V : Type} [AddCommGroup V] [Module K V]
    {D : I → Module.End K V} (x : cyc e A D 0) : ∀ i ∈ A, D i (x.val ∅)=0 := by
  intro i hi
  have h := x.property {i} (singleton_subset_iff.mpr hi) (card_singleton _)
  rw [delta_apply,sum_singleton,erase_singleton] at h
  exact (smul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

lemma trivial_zeroth {V : Type} [AddCommGroup V] [Module K V]
    {D : I → Module.End K V} (x : cyc e A D 0) (hx : x.val ∅=0) :
    Boundary e A D 0 x.val := by
  refine ⟨0,fun s _ hs => ?_⟩
  rw [map_zero,Pi.zero_apply,card_eq_zero.mp hs,hx]

variable {cut : I → Set Ω} [Nonempty J]

lemma Available.top (g : Available U e B₀ cut) (hf : Flat e univ U)
    {n : ℕ} (hn : Fintype.card I = #B₀+n) :
    ∃ P : Stage U e B₀ (region cut B₀), Clear e univ U n ∧
      ∃ f : H e univ U n →ₗ[K] H e B₀ P.op 0, Function.Injective f := by
  have h : region cut univ = Set.univ := by ext; simp [region]
  have ht := g.reduce (n:=n) (subset_univ B₀)
  rw [h] at ht
  exact ht (Stage.first hf) (by rw [card_univ,hn])

lemma Available.clear (g : Available U e B₀ cut) (hf : Flat e univ U)
    {n : ℕ} (hn : Fintype.card I = #B₀+n)
    (hz : ∀ P : Stage U e B₀ (region cut B₀), ∀ x, (∀ i ∈ B₀, P.op i x=0) → x=0) :
    Clear e univ U (n+1) := by
  obtain ⟨P,hp,f,hf⟩ := g.top hf hn
  intro d hd
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with h|rfl
  · exact hp _ h
  intro x hx
  apply (mkH_zero (⟨x,hx⟩ : cyc e univ U d)).mp
  apply hf
  rw [map_zero]
  obtain ⟨y,he⟩ := mkH_surj (f (mkH e univ U d ⟨x,hx⟩))
  rw [← he,mkH_zero]
  exact trivial_zeroth y (hz P _ (zero_class y))

end DSWBlock.Phase.Dense

end

end zPdActive

section zPdPivotCut

/-! Compatible disjoint supports and strict lower terms. -/
noncomputable section
open Finset Dwork Filter Topology
open scoped Classical
namespace DSWBlock.Phase.Dense
open DSWBlock.Phase.Germ
variable [BasePrime] {J Ω : Type} {w : Weights J Ω} {s : Set Ω} {j : J} {B : ℝ}
variable {a b : Set Ω} {D M L : Module.End K (Rows w s)}
open Forms Forms.Koszul
variable {I : Type} [Fintype I] {A B₀ : Finset I} {e : Order I} {i : I}
  {U : I → Module.End K (Rows w Set.univ)}
namespace Shift
variable (r : Shift w) {c : K}

lemma respects_up (hc : c≠0) (h : ∀ u ∈ a, r.σ u ∈ a) :
    Respects (r.pivot hc).up a := by
  intro x hx i hi
  change c • r.pre x.val i=0
  by_cases hn : i ∈ Set.range r.σ
  · obtain ⟨u,rfl⟩ := hn
    rw [r.hit,hx u (mt (h u) hi),smul_zero]
  rw [r.other _ hn,smul_zero]

lemma respects_down (hc : c≠0) (h : ∀ u, r.σ u ∈ a → u ∈ a) :
    Respects (r.pivot hc).down a := by
  intro x hx i hi
  change c⁻¹ • x.val (r.σ i)=0
  rw [hx _ (mt (h i) hi),smul_zero]

def Strict (D : Module.End K (Bank w)) (j : J) (t : ℝ) :=
  ∃ b : ℝ, 0 ≤ b ∧ b < t ∧ ∀ f, size j (D f) ≤ b * size j f

lemma lead (hc : c ≠ 0) (D : Module.End K (Bank w))
    (h : ∀ j, Strict (c • r.liftRow - D) j (‖c‖ * (r.v j).val)) :
    Nonempty (Leading (r.pivot hc) D) := by
  choose b hb hl he using h
  have hp (j) : 0 < ‖c‖ * (r.v j).val := mul_pos (norm_pos_iff.mpr hc) (r.v j).2
  refine ⟨⟨fun j => b j / (‖c‖ * (r.v j).val),
    fun j => div_nonneg (hb j) (hp j).le,
    fun j => (div_lt_one (hp j)).mpr (hl j), fun j x => ?_⟩⟩
  rw [← mul_assoc]
  change _ ≤ ‖c‖*(r.v j).val*(b j / (‖c‖*(r.v j).val))*size j x
  rw [mul_div_cancel₀ _ (hp j).ne']
  exact he j x

lemma supplies {cut : I → Set Ω} (hc : c≠0)
    (hcut : cut i = (Set.range r.σ)ᶜ) (hi : i ∈ A)
    (hm : ∀ l ∉ A, ∀ m, r.σ m ∈ cut l ↔ m ∈ cut l)
    (h : ∀ j, Strict (c • r.liftRow - U i) j (‖c‖ * (r.v j).val))
    (P : Stage U e A (region cut A)) :
    ∃ F : Pivot w (region cut A) (cut i), Nonempty (Leading F (P.op i)) := by
  have hl (u) : r.σ u ∈ region cut A ↔ u ∈ region cut A :=
    ⟨fun h l he => (hm l he u).mp (h l he),fun h l he => (hm l he u).mpr (h l he)⟩
  obtain ⟨H⟩ := r.lead hc _ h
  rw [hcut]
  exact ⟨_,⟨Leading.slice P hi H (r.respects_up hc fun u => (hl u).mpr)
    (r.respects_down hc fun u => (hl u).mp)⟩⟩

end Shift

end DSWBlock.Phase.Dense

end

end zPdPivotCut

section zPdLattice

/-! Orthant of exponent vectors with specified invertible coordinates. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}

def orthant (R : Finset I) : AddSubmonoid (I → ℤ) := {
  carrier := {u | ∀ i ∉ R, 0 ≤ u i}
  zero_mem' _ _ := le_rfl
  , add_mem' {_ _} hx hy i hi := add_nonneg (hx i hi) (hy i hi)
}

abbrev L (R : Finset I) := ↥(orthant R)
def pos (R : Finset I) (m : I → ℕ) : L R :=
  ⟨fun i => m i,fun _ _ => Int.natCast_nonneg _⟩
def eps (R : Finset I) (i : I) : L R :=
  pos R (if i ∈ R then 0 else coord i)
@[simp] lemma pos_at (m : Index I) (i : I) : (pos R m).val i = m i := rfl
@[simp] lemma add_at (m n : L R) (i : I) : (m+n).val i = m.val i + n.val i := rfl
@[simp] lemma zero_at (R : Finset I) (i : I) : (0:L R).val i = 0 := rfl
lemma eps_at (R : Finset I) (i k : I) :
    (eps R i).val k = if i ∈ R then 0 else if k=i then 1 else 0 := by
  by_cases hi : i ∈ R <;> simp [eps,hi,coord]

lemma divides {m n : L R} : (∃ u, m+u=n) ↔ ∀ i ∉ R, m.val i ≤ n.val i := by
  constructor
  · rintro ⟨u,rfl⟩ i hi
    exact le_add_of_nonneg_right (u.property i hi)
  intro h
  exact ⟨⟨n.val-m.val,fun i hi => sub_nonneg.mpr (h i hi)⟩,
    Subtype.ext (add_sub_cancel ..)⟩

variable [Fintype I]

abbrev Radii (J I : Type) := J → I → PosReal
variable (r : Radii J I)

def weights (R : Finset I) : Weights J (L R) :=
  fun j u => ⟨∏ i, (r j i).1 ^ (u.val i),prod_pos (fun i _ => zpow_pos (r j i).2 _)⟩

@[simp] lemma weights_zero (R : Finset I) (j : J) : (weights r R j 0).1=1 := by simp [weights]

lemma weights_add (j : J) (m n : L R) :
    (weights r R j (m+n)).1 = (weights r R j m).1 * (weights r R j n).1 := by
  simp only [weights,add_at]
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => zpow_add₀ (r j i).2.ne' _ _

def move (m : L R) : Shift (weights r R) where
  σ u := m+u
  inj _ _ h := add_left_cancel h
  v j := weights r R j m
  scale j n := weights_add r j m n

end DSWBlock.Phase.Grid

end

end zPdLattice

section zPdMovers

/-! Multiplication by monomials on the partially localized series. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}

abbrev Space (r : Radii J I) (R : Finset I) := Bank (weights r R)
abbrev Mult (r : Radii J I) (u : L R) : Module.End K (Space r R) := (move r u).liftRow
abbrev dropBy (r : Radii J I) (u : L R) : Module.End K (Space r R) := (move r u).lower

variable (r)
lemma at_add (m : L R) (x : Space r R) (u : L R) :
    (Mult r m x).val (m+u) = x.val u := (move r m).hit .. 

lemma off (m : L R) (x : Space r R) (u : L R)
    (hu : ¬ ∃ v, m+v=u) : (Mult r m x).val u = 0 := (move r m).other x.val hu

lemma off_at (m : L R) (x : Space r R) (u : L R) {i : I}
    (hi : i ∉ R) (hu : u.val i < m.val i) : (Mult r m x).val u = 0 :=
  off r m x u fun h => hu.not_ge (divides.mp h i hi)

lemma at_lower (m : L R) (x : Space r R) (u : L R) :
    (dropBy r m x).val u = x.val (m+u) := rfl

lemma lower_lift (m : L R) (x : Space r R) :
    dropBy r m (Mult r m x)=x :=
  Subtype.ext (funext (at_add r m x))

lemma mult_inj (m : L R) : Function.Injective (Mult r m) :=
  Function.LeftInverse.injective (g := dropBy r m) (lower_lift r m)

lemma mult_zero (x : Space r R) : Mult r 0 x = x := by
  refine Subtype.ext (funext fun i => ?_)
  simpa only [zero_add] using at_add r (0:L R) x i

lemma mult_add (m n : L R) (x : Space r R) :
    Mult r (m+n) x = Mult r m (Mult r n x) := by
  refine Subtype.ext (funext fun i => ?_)
  by_cases hm : ∃ v, m+v=i
  · obtain ⟨v,rfl⟩ := hm
    rw [at_add]
    by_cases hn : ∃ t, n+t=v
    · obtain ⟨u,rfl⟩ := hn
      rw [← add_assoc,at_add,at_add]
    rw [off _ n x v hn,off]
    rintro ⟨t,ht⟩
    exact hn ⟨t,add_left_cancel ((add_assoc ..).symm.trans ht)⟩
  rw [off _ m _ _ hm,off]
  rintro ⟨t,ht⟩
  exact hm ⟨n+t,(add_assoc ..).symm.trans ht⟩

lemma mult_commute (m n : L R) (x : Space r R) :
    Mult r m (Mult r n x)=Mult r n (Mult r m x) := by
  rw [← mult_add,← mult_add,add_comm m n]

end DSWBlock.Phase.Grid

end

end zPdMovers

section zPdIndexEuler

/-! Euler derivatives and their commutators with monomials. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}

omit [Fintype I] in
lemma coord_small (u : L R) (i : I) : ‖(u.val i : K)‖ ≤ 1 :=
  IsUltrametricDist.norm_intCast_le_one _ _

def degree (r : Radii J I) (R : Finset I) (i : I) : Module.End K (Space r R) where
  toFun x := loadRow _ (fun u => (u.val i:K) * x.val u) (fun j => size j x)
    (fun j => size_nonneg j _) fun j u => by
      rw [norm_mul,mul_assoc]
      exact (mul_le_of_le_one_left
        (mul_nonneg (norm_nonneg _) (weights r R j u).2.le) (coord_small u i)).trans
          (digit_le j x u)
  map_add' x y := Subtype.ext (funext fun u => mul_add _ _ _)
  map_smul' c x := Subtype.ext (funext fun u => mul_left_comm _ c _)

lemma degree_apply (x : Space r R) (u : L R) :
    (degree r R i x).val u = (u.val i:K) * x.val u := rfl

lemma degree_le (x : Space r R) (j : J) : size j (degree r R i x) ≤ size j x := by
  refine size_le (size_nonneg ..) fun u => ?_
  rw [degree_apply,norm_mul,mul_assoc]
  exact (mul_le_of_le_one_left
    (mul_nonneg (norm_nonneg _) (weights r R j u).2.le) (coord_small u i)).trans (digit_le ..)

lemma degree_comm (i k : I) (x : Space r R) :
    degree r R i (degree r R k x) = degree r R k (degree r R i x) :=
  Subtype.ext (funext fun _ => mul_left_comm ..)

lemma degree_mult (m : L R) (x : Space r R) :
    degree r R i (Mult r m x) = Mult r m (degree r R i x) + (m.val i : K) • Mult r m x := by
  refine Subtype.ext (funext fun u => ?_)
  rw [Submodule.coe_add,Pi.add_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,degree_apply]
  by_cases h : ∃ v, m+v=u
  · obtain ⟨v,rfl⟩ := h
    rw [at_add,at_add,degree_apply,add_at,Int.cast_add,add_mul,add_comm,smul_eq_mul]
  rw [off _ _ _ _ h,off _ _ _ _ h,smul_zero,mul_zero,zero_add]

end DSWBlock.Phase.Grid

end

end zPdIndexEuler

section zPdTwistedEuler

/-! The commuting Euler operators for an arbitrary polynomial. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)

def factor (i : I) (l : A) := (W l i : K)*(dworkGamma pz * a l)
def aug (r : Radii J I) (R : Finset I) (i : I) : Module.End K (Space r R) :=
  ∑ l, factor a W i l • Mult r (pos R (W l))
def euler (r : Radii J I) (R : Finset I) (i : I) : Module.End K (Space r R) :=
  degree r R i + aug a W r R i

lemma aug_apply (x : Space r R) :
    aug a W r R i x = ∑ l, factor a W i l • Mult r (pos R (W l)) x := by
  simp only [aug,LinearMap.sum_apply,LinearMap.smul_apply]

lemma euler_apply (x : Space r R) :
    euler a W r R i x = degree r R i x + aug a W r R i x := rfl

lemma aug_mult (m : L R) (x : Space r R) :
    aug a W r R i (Mult r m x) = Mult r m (aug a W r R i x) := by
  rw [aug_apply,aug_apply,map_sum]
  exact sum_congr rfl fun _ _ => by rw [map_smul,mult_commute]

lemma aug_comm (i k : I) (x : Space r R) :
    aug a W r R i (aug a W r R k x) = aug a W r R k (aug a W r R i x) := by
  rw [aug_apply (i:=k),map_sum,aug_apply (i:=k)]
  exact sum_congr rfl fun _ _ => by rw [map_smul,aug_mult]

lemma cross (i k : I) (x : Space r R) :
    degree r R i (aug a W r R k x) - aug a W r R k (degree r R i x) =
    degree r R k (aug a W r R i x) - aug a W r R i (degree r R k x) := by
  simp only [aug_apply,map_sum,map_smul,← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [degree_mult,smul_add,add_sub_cancel_left,smul_smul,pos_at,Int.cast_natCast]
  congr 1
  unfold factor
  ring

lemma euler_comm (i k : I) (x : Space r R) :
    euler a W r R i (euler a W r R k x) = euler a W r R k (euler a W r R i x) := by
  have h := cross a W i k x
  rw [sub_eq_sub_iff_add_eq_add] at h
  simp only [euler_apply,map_add]
  rw [degree_comm i k,aug_comm _ _ i k,add_assoc,← add_assoc
    (aug a W r R i (degree r R k x)), add_comm (aug a W r R i (degree r R k x)) (degree r R i (aug a W r R k x)),h]
  abel

end DSWBlock.Phase.Grid

end

end zPdTwistedEuler

section zPdConnection

/-! Logarithmic and ordinary derivatives in a common operator complex. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)

def conn (r : Radii J I) (R : Finset I) (i : I) : Module.End K (Space r R) :=
  (dropBy r (eps R i)).comp (euler a W r R i)

lemma euler_off (x : Space r R) (u : L R) (hi : i ∉ R) (hu : u.val i=0) :
    (euler a W r R i x).val u=0 := by
  rw [euler_apply,aug_apply,Submodule.coe_add,Pi.add_apply,degree_apply,hu,Int.cast_zero,
    zero_mul,zero_add,Submodule.coe_sum,Finset.sum_apply]
  refine sum_eq_zero fun l _ => ?_
  by_cases h : W l i=0
  · simp [factor,h]
  rw [Submodule.coe_smul_of_tower,Pi.smul_apply,off_at _ _ _ _ hi,smul_zero]
  rw [hu,pos_at]
  exact_mod_cast Nat.pos_of_ne_zero h

lemma restore (x : Space r R) :
    Mult r (eps R i) (conn a W r R i x) = euler a W r R i x := by
  refine Subtype.ext (funext fun u => ?_)
  by_cases hu : ∃ v, eps R i+v=u
  · obtain ⟨v,rfl⟩ := hu
    rw [at_add];rfl
  rw [off _ _ _ _ hu]
  have h : ¬ ∀ k ∉ R, (eps R i).val k ≤ u.val k := mt divides.mpr hu
  obtain ⟨k,hk⟩ := not_forall.mp h
  obtain ⟨hk,hl⟩ := not_imp.mp hk
  have hv := u.property k hk
  rw [eps_at] at hl
  have he : k=i := by by_contra hh; simp [hh,hv] at hl
  subst k
  rw [ite_eq_right hk,ite_eq_left rfl] at hl
  exact (euler_off a W x u hk (by omega)).symm

lemma expand (i : I) (m : L R) (x : Space r R) :
    euler a W r R i (Mult r m x) =
      Mult r m (euler a W r R i x) + (m.val i:K) • Mult r m x := by
  rw [euler_apply,degree_mult,aug_mult,euler_apply,map_add,add_right_comm]

lemma cross_conn (x : Space r R) {k : I} (h : i ≠ k) :
    Mult r (eps R k) (Mult r (eps R i) (conn a W r R i (conn a W r R k x))) =
      euler a W r R i (euler a W r R k x) := by
  rw [restore,← restore (i:=k),expand,eps_at,ite_eq_right h,ite_self,Int.cast_zero,zero_smul,add_zero]

lemma commute (i k : I) (x : Space r R) :
    conn a W r R i (conn a W r R k x) = conn a W r R k (conn a W r R i x) := by
  by_cases hi : i=k
  · rw [hi]
  apply mult_inj r (eps R i)
  apply mult_inj r (eps R k)
  rw [cross_conn a W x hi,mult_commute,cross_conn a W x (Ne.symm hi),euler_comm]

end DSWBlock.Phase.Grid

end

end zPdConnection

section zPdExpense

/-! Uniform strict bounds on the remainder of a finite sum. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}

lemma bound_sum {A : Type} (s : Finset A) (M : A → Module.End K (Space r R))
    (j : J) (B : ℝ) (hb : 0 < B)
    (h : ∀ l ∈ s, Shift.Strict (M l) j B) :
    Shift.Strict (∑ l ∈ s, M l) j B := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    exact ⟨0,le_rfl,hb,fun x => by rw [LinearMap.zero_apply,size_zero,zero_mul]⟩
  | @insert k s hk ih =>
    obtain ⟨b,hb₀,hb₁,hu⟩ := h k (mem_insert_self ..)
    obtain ⟨c,hc₀,hc₁,hv⟩ := ih fun l hl => h l (mem_insert_of_mem hl)
    refine ⟨max b c,hb₀.trans (le_max_left _ _),max_lt hb₁ hc₁,fun x => ?_⟩
    rw [sum_insert hk,LinearMap.add_apply,max_mul_of_nonneg _ _ (size_nonneg ..)]
    exact (size_add ..).trans (max_le_max (hu x) (hv x))

lemma bill (m : L R) (a : K) (j : J) (x : Space r R) :
    size j (a • Mult r m x) ≤ ‖a‖*(weights r R j m).val * size j x := by
  rw [mul_assoc]
  exact (size_smul ..).trans (mul_le_mul_of_nonneg_left ((move r m).up_le ..) (norm_nonneg _))

lemma strict_add {D E : Module.End K (Space r R)} {j : J} {B : ℝ}
    (h : Shift.Strict D j B) (g : Shift.Strict E j B) : Shift.Strict (D+E) j B := by
  obtain ⟨b,hb₀,hb₁,hu⟩ := h
  obtain ⟨c,hc₀,hc₁,hv⟩ := g
  refine ⟨max b c,hb₀.trans (le_max_left _ _),max_lt hb₁ hc₁,fun x => ?_⟩
  rw [LinearMap.add_apply,max_mul_of_nonneg _ _ (size_nonneg ..)]
  exact (size_add ..).trans (max_le_max (hu x) (hv x))

end DSWBlock.Phase.Grid

end

end zPdExpense

section zPdFlat

/-! Flatness of the partially localized connection. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)

open Forms Forms.Koszul

lemma flat_of_commute {V : Type} [AddCommGroup V] [Module K V]
    (D : I → Module.End K V) (e : Order I)
    (h : ∀ i k x, D i (D k x) = D k (D i x)) :
    Flat e univ D := by
  intro x s _
  let F (i k : I) :=
    if k = i then (0:V) else
      (sign e (s.erase i) i * sign e ((s.erase i).erase k) k) •
        D i (D k (x ((s.erase i).erase k)))
  have he : delta e D (delta e D x) s = ∑ i ∈ s, ∑ k ∈ s, F i k := by
    rw [delta_apply]
    refine sum_congr rfl fun i hi => ?_
    rw [delta_apply,map_sum,smul_sum,← add_sum_erase s _ hi]
    rw [show F i i = 0 from ite_eq_left rfl,zero_add]
    exact sum_congr rfl fun k hk => by
      rw [map_smul,smul_smul,show F i k = _ from ite_eq_right (mem_erase.mp hk).1]
  have hs : ∀ i ∈ s, ∀ k ∈ s, F i k = -F k i := by
    intro i hi k hk
    by_cases hn : k=i
    · subst k;simp [F]
    let t := (s.erase i).erase k
    have ht : i ∉ t := fun h => notMem_erase _ _ (mem_of_mem_erase h)
    have hu : k ∉ t := notMem_erase _ _
    have hb := sign_swap e ht hu (Ne.symm hn)
    have e₁ : insert k t = s.erase i := insert_erase (mem_erase.mpr ⟨hn,hk⟩)
    have e₂ : insert i t = s.erase k := by
      rw [show t = _ from erase_right_comm (s:=s) (a:=i) (b:=k)]
      exact insert_erase (mem_erase.mpr ⟨Ne.symm hn,hi⟩)
    rw [e₁,e₂] at hb
    unfold F
    rw [ite_eq_right hn,ite_eq_right (Ne.symm hn),erase_right_comm (s:=s) (a:=k) (b:=i),
      h i k,← neg_smul,hb,neg_neg]
  rw [he]
  have hz : (∑ i ∈ s, ∑ k ∈ s, F i k) = -(∑ i ∈ s, ∑ k ∈ s, F i k) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun k hk => by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i hi => hs i hi k hk
  have hm : (2:K) • (∑ i ∈ s, ∑ k ∈ s, F i k) = 0 := by
    rw [two_smul,← eq_neg_iff_add_eq_zero];exact hz
  exact (smul_eq_zero.mp hm).resolve_left (by norm_num)

theorem flat (r : Radii J I) (R : Finset I) (e : Order I) :
    Flat e univ (conn a W r R) := flat_of_commute _ _ (commute a W)

end DSWBlock.Phase.Grid

end

end zPdFlat

section zPdDominance

/-! An explicit term-by-term criterion for monomial division. -/
noncomputable section
open Finset Dwork TgfqtLongProof.EvalSum
open scoped Classical
namespace DSWBlock.Phase.Grid
open TgfqtLongProof.EvalSum.Action DSWBlock.Phase.Dense DSWBlock.Phase.Germ
variable {J I : Type} {R : Finset I} {i : I}
variable [Fintype I] [BasePrime] {r : Radii J I}
variable {A : Type} [Fintype A] (a : A → K) (W : A → Index I)

def rate (r : Radii J I) (R : Finset I) (i : I) (l : A) (j : J) : ℝ :=
  ‖factor a W i l‖ * (weights r R j (pos R (W l))).val

def dominant (r : Radii J I) (R : Finset I) (i : I) (l : A) : Prop :=
  ∀ j, 1 < rate a W r R i l j ∧ ∀ m, m ≠ l → rate a W r R i m j < rate a W r R i l j

variable {a W} {l : A}

lemma dominant.euler (h : dominant a W r R i l) (j : J) :
    Shift.Strict (Grid.euler a W r R i -
      factor a W i l • Mult r (pos R (W l))) j (rate a W r R i l j) := by
  obtain ⟨hp,hl⟩ := h j
  unfold Grid.euler aug
  change Shift.Strict (degree r R i + ∑ k, factor a W i k • Mult r (pos R (W k)) - factor a W i l • Mult r (pos R (W l)) : Module.End K (Space r R)) _ _
  rw [← add_sum_erase _ _ (mem_univ l)]
  have trim (x y z : Module.End K (Space r R)) : x+(y+z)-y = x+z := by abel
  rw [trim]
  refine strict_add ⟨1,zero_le_one,hp,fun x => ?_⟩
    (bound_sum _ _ _ _ (zero_lt_one.trans hp) fun m hm => ?_)
  · rw [one_mul]
    exact degree_le ..
  exact ⟨_,mul_nonneg (norm_nonneg _) (weights r R j (pos R (W m))).2.le,hl _ (mem_erase.mp hm).1,
    fun x => bill ..⟩

lemma dominant.strict (h : dominant a W r R i l) {m : L R}
    (hm : pos R (W l)=eps R i + m) (j : J) :
    Shift.Strict (factor a W i l • Mult r m - conn a W r R i)
      j (‖factor a W i l‖ * (weights r R j m).val) := by
  obtain ⟨b,hb,hb',hh⟩ := h.euler j
  let u := (weights r R j (eps R i)).1
  have hu : 0 < u := (weights r R j (eps R i)).2
  refine ⟨b/u,div_nonneg hb hu.le,(div_lt_iff₀ hu).mpr ?_,fun x => ?_⟩
  · unfold rate at hb'
    rw [hm, weights_add,mul_comm (weights r R j (eps R i)).1,← mul_assoc] at hb'
    exact hb'
  rw [div_mul_eq_mul_div,le_div_iff₀ hu,mul_comm]
  let y := (Grid.euler a W r R i - factor a W i l • Mult r (pos R (W l))) x
  have he : (factor a W i l • Mult r m - conn a W r R i) x =
      -(dropBy r (eps R i) y) := by
    simp only [y,hm,LinearMap.sub_apply,LinearMap.smul_apply,mult_add,map_sub,map_smul,
      lower_lift,neg_sub,conn,LinearMap.comp_apply]
  rw [he,size_neg]
  exact ((move r (eps R i)).lower_le j y).trans (hh x)

end DSWBlock.Phase.Grid

end

end zPdDominance
