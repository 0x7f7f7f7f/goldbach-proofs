import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M13
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M27
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M28
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M33
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M34

noncomputable section

-- === StanleyM3.Many.Strip ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {F G : R} {τ : ℕ → ℚ} {σ : ℕ → T} {t : RTree}
variable {s L j : ℕ} {x y : Fin m → RTree} {l h v v' : Multiset RTree}

def atLine (A A' E B B' : Fin m → T) (i : Fin m) (z v : T) :=
  ∏ j, (A i-A' j+z*(E i-E j)+v*(B i-B' j))

def lineAt (τ : ℕ → ℚ) (r b : ℕ) (x y : Fin m → RTree) :=
  atLine (Arow τ x) (Arow τ y) (Erow τ r x) (Erow τ b x) (Erow τ b y)

def fullAt (τ : ℕ → ℚ) (r b : ℕ) (x y : Fin m → RTree) :=
  spread (Arow τ x) (Arow τ y) (Erow τ r x) (Erow τ b x) (Erow τ b y)

variable (q : Chart a m s r b l h v x y)
include q

theorem Chart.scaled_root (τ : ℕ → ℚ) (c : ℚ) (w z v' : T) (i : Fin m) :
    assess (perturb (fun i => C (c^i)*base τ i) a r b w (dilate c z) (dilate c v'))
      (subst a (-tailQ (x i)) (core l h)) =
      -((-1)^m * dilate c (lineAt τ r b x y i z v')) := by
  rw [q.at_root,lineAt,atLine,map_prod,show (-1:T)^m=∏ _ : Fin m,(-1:T) by simp,
    ← prod_mul_distrib]
  refine congrArg Neg.neg (prod_congr rfl fun j _ => ?_)
  rw [q.toMarks.form (q.right_order j),q.toMarks.form (q.left_order i),q.same j]
  simp only [dilate_base,map_add,map_mul,map_sub,Arow,Erow]
  ring

theorem Chart.strip_lift (τ : ℕ → ℚ) (w z v' : T) (i : Fin m)
    (h : ∀ c : ℚ, ∃ Z V, dilate c Z=C (c^r)*z ∧ dilate c V=C (c^b)*v' ∧
      Van n (lineAt τ r b x y i Z V)) : Van n (fullAt τ r b x y w z v') := by
  rw [fullAt,← q.eval]
  have hx : x i ∈ l := by rw [← q.alignL];exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ i))
  apply recover q.toPair hx
  intro c
  obtain ⟨Z,V,hz,hv,hh⟩ := h c
  rw [perturb_dilated,← hz,← hv,q.scaled_root]
  exact ((hh.dilate c).left _).opp

theorem Chart.two (τ : ℕ → ℚ) (i : Fin m) (hc : c≤r) (hg : g≤b)
    (h : ∀ z v, Van n (lineAt τ r b x y i (X^c*z) (X^g*v)))
    (w z v' : T) : Van n (fullAt τ r b x y w (X^c*z) (X^g*v')) := by
  apply q.strip_lift τ _ _ _ i
  intro t
  have := q.high
  have := q.small
  obtain ⟨Z,hz⟩ := dilate_find t hc (by omega) z
  obtain ⟨V,hv⟩ := dilate_find t hg (by omega) v'
  exact ⟨_,_,hz,hv,h _ _⟩

theorem Chart.one (τ : ℕ → ℚ) (i : Fin m) (hc : c≤r)
    (h : ∀ z, Van n (lineAt τ r b x y i (X^c*z) 0))
    (w z : T) : Van n (fullAt τ r b x y w (X^c*z) 0) := by
  apply q.strip_lift τ _ _ _ i
  intro t
  have := q.small
  obtain ⟨Z,hz⟩ := dilate_find t hc (by omega) z
  exact ⟨_,0,hz,by simp,h _⟩

theorem Chart.strip (τ : ℕ → ℚ) (hd : d ≤ b) :
    Strip d (Arow τ x) (Arow τ y) (Erow τ r x) (Erow τ b x) (Erow τ b y) := by
  intro i g n hg hh w z v'
  have := q.small
  have hv := q.two (n:=n) τ i (by omega : 1≤r) (by omega : g+1≤b)
  simp only [pow_one] at hv
  exact hv hh w z v'

end StanleyM3.Many
end

-- === StanleyM3.Many.Mismatch ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3 StanleyM3.Path
open Cross (Mismatch heights orders underneath)
variable {s w H J δ : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {τ : ℕ → ℚ} {t : RTree}
variable (q : Mismatch a m s c k w H J d e δ l h v v' x y W P)
include q

theorem chart (hm : 4 ≤ m) : Chart a m s (a-J) (a-J-δ) l h v x y := by
  have hv : Pair a m s l h v v := q.cancel_small.symm ▸ q.toPair
  have hh := q.half_next hm
  have hd := q.distance
  have he := q.endpoint
  have hk := q.positive
  exact ⟨hv,⟨by omega,by omega,by omega⟩,q.paired.left,q.paired.right,
    fun i => (q.slope_pair i).symm⟩

theorem raw_low (τ : ℕ → ℚ) (i j : Fin m) :
    Van k (Arow τ x i-Arow τ y j) := by
  rw [Arow,Arow,← map_sub]
  exact readAt_low _ (agree_sub.mpr (q.rho_uniform i j))

theorem diag_low (τ : ℕ → ℚ) (i : Fin m) :
    Van (orders x y i) (Arow τ x i-Arow τ y i) := by
  rw [Arow,Arow,← map_sub]
  exact readAt_low _ (q.diagonal i).1

omit q in
theorem raw_unit (τ : ℕ → ℚ) (x : Fin m → RTree) (i : Fin m) :
    (Arow τ x i).coeff 0=1 := by
  rw [Arow,readAt_coeff,(bounds _).2,map_one]

theorem arrival_order (ht : t ∈ l+h) : (underneath J δ t).order=δ :=
  (q.arrives _ ht).upper_order q.distance

theorem tip_order (τ : ℕ → ℚ) (i : Fin m) :
    (readAt τ ((underneath J δ (x i)).Q-(underneath J δ (y i)).Q)).natDegree ≤ δ := by
  apply (readAt_deg ..).trans
  rw [map_sub]
  exact (natDegree_sub_le ..).trans (max_le
    ((bounds _).1.trans_eq (arrival_order q (q.left_mem i)))
    ((bounds _).1.trans_eq (arrival_order q (q.right_mem i))))

omit q in
theorem common_trunk (τ : ℕ → ℚ) (i : Fin m) :
    (readAt τ (product (x i) J)).coeff 0=1 := by
  rw [readAt_coeff,product]
  rw [off_zero,map_one]

theorem arrival (τ : ℕ → ℚ) (i : Fin m) :
    Van (d+δ) ((Erow τ (a-J-δ) x i-Erow τ (a-J-δ) y i)-
      readAt τ (product (x i) J)*readAt τ ((underneath J δ (x i)).Q-(underneath J δ (y i)).Q)) := by
  rw [Erow,Erow,← map_sub,← map_mul,← map_sub]
  exact readAt_low _ (agree_sub.mpr (q.reaches.unpaired_low i q.prior q.arrives))

theorem common_next (τ : ℕ → ℚ) (i j : Fin m) :
    X ∣ Erow τ (a-J-δ) x i-Erow τ (a-J-δ) y j := by
  have := q.beyond
  have := q.distance
  rw [X_dvd_iff,Erow,Erow,coeff_sub,readAt_coeff,readAt_coeff,
    M3.slope_zero (q.left_order _) (by omega) (by omega),
    M3.slope_zero (q.right_order _) (by omega) (by omega),
    show number (x i) (a-J-δ)=number (y j) (a-J-δ) from
      q.table _ (by omega) (by omega) _ (q.left_mem _) _ (q.right_mem _),sub_self]

theorem raw_contact : ∃ i j, i≠j ∧ heights k x i j-(H-e) = e := by
  obtain ⟨i,j,hn,he⟩ := q.achieved
  have := q.reduced
  exact ⟨i,j,hn,by rw [heights,← he];omega⟩

theorem delayed_diag (hJ : k<J) (i : Fin m) : m*k+(m-1)+1 ≤ orders x y i := by
  rcases q.history with hh|hh
  · omega
  have h₁ := q.room_J
  have h₂ := q.weights i
  have he (j) (hj : j ∈ univ.erase i) : heights k x i j + 1 + k ≤ J+(H-e) := by
    have := q.contact_lt_d (mem_erase.mp hj).1.symm
    omega
  have hl := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,sum_const,
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,mul_one] at hl
  have hm := q.three
  have h₃ : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  unfold Cross.rowSum at h₂
  unfold heights at hl
  unfold orders
  omega

end StanleyM3.Many
end

-- === StanleyM3.Many.Select ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3 StanleyM3.Path
open Cross (Mismatch heights orders underneath)
variable {s w H J δ : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {τ : ℕ → ℚ} {t : RTree}

def faithful (τ : ℕ → ℚ) (F : R) :=
  F≠0 → MvPolynomial.eval τ (layer F (first F)) ≠ 0

theorem choose_good (S : Finset R) : ∃ τ, ∀ F ∈ S, faithful τ F := by
  let U := S.erase 0
  let B := ∏ F ∈ U,layer F (first F)
  have hb : B ≠ 0 := prod_ne_zero_iff.mpr (fun F hF => (starts (mem_erase.mp hF).1).2)
  obtain ⟨τ,hτ⟩ := Classical.byContradiction
    (fun h : ¬∃ τ, MvPolynomial.eval τ B ≠ 0 => hb (MvPolynomial.funext fun τ => by
      rw [map_zero]; exact Classical.byContradiction fun he => h ⟨τ,he⟩))
  unfold B at hτ
  rw [map_prod,prod_ne_zero_iff] at hτ
  exact ⟨τ,fun F hF hn => hτ F (mem_erase.mpr ⟨hn,hF⟩)⟩

theorem faithful.order {F G : R} (ht : faithful τ (F-G)) (hs : Starts n (F-G)) :
    X^n ∣ readAt τ F-readAt τ G ∧ (readAt τ F-readAt τ G).coeff n ≠ 0 := by
  rw [← map_sub]
  refine ⟨(readAt_low τ hs.1).dvd,?_⟩
  rw [readAt_coeff,← hs.first_eq];exact ht hs.ne

theorem faithful.kept {F : R} (ht : faithful τ F) (h : F≠0) : readAt τ F≠0 := by
  intro he
  exact ht h (by rw [← readAt_coeff,he,coeff_zero])

def costAt (x : Fin m → RTree) (k H e : ℕ) (i j : Fin m) := heights k x i j-(H-e)

def pointAt (τ : ℕ → ℚ) (x : Fin m → RTree) (J : ℕ) (i : Fin m) :=
  readAt τ (product (x i) J)

def newAt (τ : ℕ → ℚ) (x y : Fin m → RTree) (J δ : ℕ) (i : Fin m) :=
  readAt τ ((underneath J δ (x i)).Q-(underneath J δ (y i)).Q)

def ChartSheet (a d δ e J H k : ℕ) (x y : Fin m → RTree) (τ : ℕ → ℚ) :=
  Sheet d δ e (Arow τ x) (Arow τ y) (Erow τ (a-J) x)
    (Erow τ (a-J-δ) x) (Erow τ (a-J-δ) y)
    (pointAt τ x J) (newAt τ x y J δ) (costAt x k H e)


variable (q : Mismatch a m s c k w H J d e δ l h v v' x y W P)
include q

theorem select_sheet (hm : 4 ≤ m) : ∃ τ, ChartSheet a d δ e J H k x y τ := by
  let slopes (p : Fin m × Fin m) := M3.slope (a-J) (x p.1)-M3.slope (a-J) (x p.2)
  let leaves (p : Fin m × Fin m) := product (x p.1) J-product (x p.2) J
  let gaps (i) := (underneath J δ (x i)).Q-(underneath J δ (y i)).Q
  obtain ⟨τ,hτ⟩ := choose_good (univ.image slopes ∪ univ.image leaves ∪ univ.image gaps)
  have hd := q.width.trans q.endpoint
  refine ⟨τ,hm,q.distance,q.short,q.height,?_,fun i j hj => q.drop_bounds hj,
    raw_contact q,?_,?_,?_,?_,?_,common_next q τ,arrival q τ,tip_order q τ,?_,
    (chart q hm).strip τ (by have := q.beyond;omega)⟩
  · intro i j
    rw [costAt,costAt,Cross.heights_symm k x i j]
  · intro i j h
    exact (hτ (slopes (i,j)) (mem_union_left _ (mem_union_left _
      (mem_image_of_mem _ (mem_univ _))))).order (q.slope_contact h)
  · intro i j h
    exact (hτ (leaves (i,j)) (mem_union_left _ (mem_union_right _
      (mem_image_of_mem _ (mem_univ _))))).order (q.trunk_start h)
  · intro i
    exact (common_trunk (x:=x) (J:=J) τ i).trans_ne one_ne_zero
  · intro i j
    exact ((raw_low q τ i j).down q.width).dvd
  · intro i
    exact ((diag_low q τ i).down ((Nat.add_le_add_right hd _).trans (q.limit i))).dvd
  obtain ⟨i,hi⟩ := q.wrong
  exact ⟨i,(hτ (gaps i) (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))).kept
    (sub_ne_zero.mpr (Q_injective.ne hi))⟩

end StanleyM3.Many
end

-- === StanleyM3.Many.Elementary ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {Y Y' V U U' : Fin m → T} {M D R₀ : T}
open Moments

def lifted (A Y : Fin m → T) : T[X] := ∏ i, (X*C (Y i)+C (A i))

theorem lifted_eval (A Y : Fin m → T) (p : T) :
    (lifted A Y).eval p = ∏ i, (p*Y i+A i) := by
  simp only [lifted,eval_prod,eval_add,eval_C,eval_mul,eval_X]

theorem lifted_coeff (A Y : Fin m → T) (k : ℕ) :
    (lifted A Y).coeff k =
      ∑ s ∈ univ.powersetCard k, (∏ i ∈ s,Y i) * (∏ i ∈ univ \ s,A i) := by
  rw [lifted,prod_add,finsetSum_coeff,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib,prod_const,← map_prod,← map_prod,mul_assoc,← map_mul,mul_comm,
    coeff_C_mul_X_pow]
  simp only [eq_comm (a:=k)]

theorem lifted_one (Y : Fin m → T) (k : ℕ) :
    (lifted 1 Y).coeff k = elem Y k := by
  simp only [lifted_coeff,Pi.one_apply,prod_const_one,mul_one,elem,esymm_map_val]

theorem lifted_zero (A Y : Fin m → T) : (lifted A Y).coeff 0 = ∏ i,A i := by
  rw [coeff_zero_eq_eval_zero,lifted_eval]
  simp

theorem lifted_scaled (Y A U : Fin m → T) (D : T) (h : ∀ i,A i*U i=D) (k : ℕ) :
    D^k * (lifted A Y).coeff k = (∏ i,A i) * elem (fun i => U i*Y i) k := by
  rw [lifted_coeff,elem,esymm_map_val,mul_sum,mul_sum]
  apply sum_congr rfl
  intro s hs
  have h₀ : (∏ i ∈ s,A i)*(∏ i ∈ s,U i)=D^k := by
    rw [← prod_mul_distrib]
    simp only [h,prod_const,(mem_powersetCard.mp hs).2]
  rw [← h₀,prod_mul_distrib,← prod_sdiff (mem_powersetCard.mp hs).1 (f:=A)]
  ring

theorem unit_product (h : ∀ i, (A i).coeff 0≠0) : (∏ i,A i).coeff 0≠0 := by
  rw [← constantCoeff_apply,map_prod]
  exact prod_ne_zero_iff.mpr fun i _ => h i

theorem moments_lift (h : ∀ i, A i*U i=D) (h' : ∀ i, A' i*U' i=D)
    (hu : ∀ i,(A i).coeff 0≠0)
    (hc : ∀ k<m, Van n ((lifted A Y-lifted A' Y').coeff k)) (hk : k<m) :
    Van n (power (fun i => U i*Y i) k-power (fun i => U' i*Y' i) k) := by
  have h₀ := hc 0 (by omega)
  rw [coeff_sub,lifted_zero,lifted_zero] at h₀
  apply power_low
  intro j hj
  have hh := (hc j (hj.trans_lt hk)).left (D^j)
  rw [coeff_sub,mul_sub,lifted_scaled Y A U D h,lifted_scaled Y' A' U' D h'] at hh
  apply Van.cancel_unit (p:=∏ i,A i) _ (unit_product hu)
  rw [mul_sub]
  exact hh.trans (by rw [← sub_mul];exact h₀.symm.right _)

end StanleyM3.Many
end

-- === StanleyM3.Many.RawBand ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {F G : R} {τ : ℕ → ℚ} {σ : ℕ → T} {t : RTree}
variable {s L j : ℕ} {x y : Fin m → RTree} {l h v v' : Multiset RTree}

theorem raw_test (hh : ∀ i,Van i (σ i)) (hf : Agree n F 0) :
    Van n (assess σ F) := by
  choose f he using (fun i => (hh i).dvd)
  let φ := eval₂RingHom (assess f) X
  have h₀ : φ X = X := eval₂_X ..
  have h₁ (p : R) : φ (C p)=assess f p := eval₂_C ..
  have hv : assess σ F = φ (wt F) := by
    clear hf
    induction F using MvPolynomial.induction_on with
    | C a =>
      rw [show wt (MvPolynomial.C a)=C (MvPolynomial.C a) by
        simp [wt,algebraMap_apply,MvPolynomial.algebraMap_eq],h₁]
      simp [assess]
    | add F G hF hG => rw [map_add,map_add,map_add,hF,hG]
    | mul_X F i hF =>
      rw [map_mul,map_mul,map_mul,hF,← show p i = MvPolynomial.X i from rfl,
        assess_p,he,wt_p,map_mul,h₁,assess_p,map_pow,h₀,mul_comm (f i)]
  have hd : X^n ∣ wt F := X_pow_dvd_iff.mpr fun i hi => layers_agree hf hi
  have ht := map_dvd φ hd
  rw [map_pow,h₀,← hv] at ht
  exact ht

variable (q : Chart a m s r b l h v x y)
include q

theorem Chart.low : Agree ((m-1)*a+s+1) (core l h) 0 :=
  agree_sub.mpr (q.cancel rfl).2

theorem Chart.paid (τ : ℕ → ℚ) (z w : T) :
    Van ((m-1)*a+s+1) (fullAt τ r b x y 0 (X^r*z) (X^r*w)) := by
  rw [fullAt,← q.eval]
  apply raw_test _ q.low
  intro i
  rw [perturb]
  apply Van.add (show Van i (base τ i) from dvd_mul_left _ _)
  split
  · exact Van.zero _
  split
  · subst i; exact dvd_mul_right _ _
  split
  · subst i; exact (pow_dvd_pow X q.small.le).trans (dvd_mul_right _ _)
  exact Van.zero _

theorem Chart.change (τ : ℕ → ℚ) (z w : T) (h : Van n w) :
    Van ((m-1)*a+s+1+n) (fullAt τ r b x y 0 (X^r*z) (X^r*w) -
      fullAt τ r b x y 0 (X^r*z) 0) := by
  let G (x' : Fin m → RTree) := ∏ i, (C (Arow τ x' i+X^r*z*Erow τ r x i)+
    X*C (X^r*Erow τ b x' i))
  have he (W : T) : (G x-G y).eval W=fullAt τ r b x y 0 (X^r*z) (X^r*W) := by
    simp only [G,fullAt,spread,pencil,eval_sub,eval_prod,eval_add,eval_C,eval_mul,eval_X,zero_add]
    exact congrArg₂ Sub.sub (prod_congr rfl fun _ _ => by ring) (prod_congr rfl fun _ _ => by ring)
  have hv := lipschitz (F:=G x-G y) (n:=(m-1)*a+s+1) (fun W => by
    rw [he]; exact q.paid ..) (show Van n (w-0) by rwa [sub_zero])
  rwa [he,he,mul_zero] at hv

end StanleyM3.Many
end

-- === StanleyM3.Many.RawCoeff ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {Y Y' V U U' : Fin m → T} {M D R₀ : T}
open Moments

def opening (A A' E B B' : Fin m → T) (a b : T) :=
  lifted A (line E B a b) - lifted A' (line E B' a b)

theorem opening_eval (A A' E B B' : Fin m → T) (a b t : T) :
    (opening A A' E B B' a b).eval t = spread A A' E B B' 0 (t*a) (t*b) := by
  rw [opening,eval_sub,lifted_eval,lifted_eval,spread,pencil,pencil]
  congr 1 <;> exact prod_congr rfl (fun i _ => by rw [line];ring)

theorem resample {F : T[X]} (h : ∀ t : T, Van n (F.eval (X^r*t)))
    (hk : r*k+u≤n) : Van u (F.coeff k) := by
  have hv := sampled (F:=F.comp (C (X^r)*X)) (n:=n) (fun t => by
    rw [eval_comp,eval_mul,eval_C,eval_X];exact h _) k
  rw [comp_C_mul_X_coeff,← pow_mul,mul_comm] at hv
  exact (hv.down hk).unscale

open RTree M3
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {F G : R} {τ : ℕ → ℚ} {σ : ℕ → T} {t : RTree}
variable {s L j : ℕ} {x y : Fin m → RTree} {l h v v' : Multiset RTree}
variable (q : Chart a m s r b l h v x y)
include q

theorem Chart.raw_coeff (τ : ℕ → ℚ)
    (hh : ∀ z : T, Van n (fullAt τ r b x y 0 z 0))
    (hm : (m-1)*r+n ≤ (m-1)*a+s+1+u) (p v' : T) (hv : Van u v') (hk : k<m) :
    Van n ((opening (Arow τ x) (Arow τ y) (Erow τ r x) (Erow τ b x)
      (Erow τ b y) p v').coeff k) := by
  let H := opening (Arow τ x) (Arow τ y) (Erow τ r x) (Erow τ b x) (Erow τ b y) p
  have h₁ : Van n ((H 0).coeff k) := sampled (fun t => by
    unfold H
    rw [opening_eval,mul_zero];exact hh _) k
  have h₂ : Van n ((H v'-H 0).coeff k) := by
    apply resample (n:=(m-1)*a+s+1+u) (r:=r)
    · intro t
      unfold H
      rw [eval_sub,opening_eval,opening_eval,mul_zero,mul_assoc,mul_assoc (X^r) t v']
      exact q.change _ _ _ (hv.left _)
    rw [mul_comm]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right r (by omega : k≤m-1)) n).trans hm
  rw [coeff_sub] at h₂
  simpa only [sub_add_cancel,H] using h₂.add h₁

end StanleyM3.Many
end

-- === StanleyM3.Many.Translate ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {Y Y' V U U' : Fin m → T} {M D R₀ : T}
open Moments

abbrev TaylorRing (n : ℕ) := T ⧸ (Ideal.span ({(X:T)^n} : Set T))
abbrev trunc (n : ℕ) : T →+* TaylorRing n := Ideal.Quotient.mk _

theorem trunc_eq {p q : T} : trunc n p=trunc n q ↔ Van n (p-q) := by
  rw [trunc,Ideal.Quotient.eq,Ideal.mem_span_singleton,Van]

theorem pow_trunc (Y : Fin m → T) (n k : ℕ) :
    trunc n (power Y k)=power (fun i => trunc n (Y i)) k := by
  rw [power,map_sum,power];simp only [map_pow]

theorem zero_power {Y Y' : Fin m → T}
    (h : ∀ k<m, Van n (power Y k - power Y' k)) (r s : T) :
    Van n ((rootsPoly Y-rootsPoly Y').eval r - (rootsPoly Y-rootsPoly Y').eval s) := by
  by_cases hn : n=0
  · subst n;exact Van.bottom _
  have hne : (1:TaylorRing n) ≠ 0 := by
    rw [← map_one (trunc n),← map_zero (trunc n),Ne,trunc_eq,sub_zero]
    intro ht
    have hx := ht.at_zero (Nat.pos_of_ne_zero hn)
    simp at hx
  let : Nontrivial (TaylorRing n) := ⟨1,0,hne⟩
  have he (k) (hk : k<m) :
      power (fun i => trunc n (Y i)) k=power (fun i => trunc n (Y' i)) k := by
    rw [← pow_trunc,← pow_trunc,trunc_eq];exact h _ hk
  obtain ⟨a,ha⟩ := constant_of_powers he
  have hv (b : T) : trunc n ((rootsPoly Y-rootsPoly Y').eval b)=a := by
    have hh := congrArg (eval (trunc n b)) ha
    simp only [eval_sub,eval_rootsPoly,eval_C] at hh
    simpa only [eval_sub,eval_rootsPoly,map_sub,map_prod] using hh
  rw [← trunc_eq,hv,hv]

theorem translate_power {Y Y' : Fin m → T}
    (h : ∀ k<m,Van n (power Y k - power Y' k)) (a : T) (hk : k<m) :
    Van n (power (fun i => Y i-a) k-power (fun i => Y' i-a) k) := by
  have hv (b : T) :
      (rootsPoly (fun i => Y i-a)-rootsPoly (fun i => Y' i-a)).eval b =
      (rootsPoly Y-rootsPoly Y').eval (b+a) := by
    simp only [eval_sub,eval_rootsPoly]
    congr 1 <;> exact prod_congr rfl fun _ _ => by ring
  let G := rootsPoly (fun i => Y i-a)-rootsPoly (fun i => Y' i-a)
  have hh : ∀ b,Van n ((G-C (G.eval 0)).eval b) := fun b => by
    rw [eval_sub,eval_C]; unfold G; rw [hv,hv]; exact zero_power h _ _
  apply power_low
  intro j hj
  apply elem_low
  intro l hl
  have ht := sampled hh (m-l)
  rw [coeff_sub,coeff_C,ite_eq_right (by omega),sub_zero] at ht
  exact ht

end StanleyM3.Many
end

-- === StanleyM3.Many.ProjectionTest ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}

def localSum (ρ : Fin m → Fin m → ℕ) (i : Fin m) :=
  ∑ j ∈ univ.erase i,ρ i j

theorem den_term (h : ∀ j, i ≠ j → Van (ρ i j) (x i-x j))
    (he : ∀ j, i ≠ j → (x i-x j).coeff (ρ i j) ≠ 0)
    (hd : Term k (y i-z i) α) (ha : α ≠ 0) :
    ∃ t, Term (k+localSum ρ i) (den x (delta y z) i) t ∧ t ≠ 0 := by
  have hh := Term.prod (S:=univ.erase i) (k:=ρ i) (f:=fun j => x i-x j)
    (b:=fun j => (x i-x j).coeff (ρ i j)) (fun j hj => (h j (mem_erase.mp hj).1.symm).term)
  exact ⟨_,hd.mul hh,mul_ne_zero ha (prod_ne_zero_iff.mpr fun j hj =>
    he j (mem_erase.mp hj).1.symm)⟩

def matchedPowers (x y z : Fin m → T) (n : ℕ) :=
  ∀ (a b : T) k, k<m → Van n (power (line x y a b) k-power (line x z a b) k)

structure Locations (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) : Prop where
  size : 4 ≤ m
  symmetry : ∀ i j, i ≠ j → ρ i j=ρ j i
  different : ∃ i j, value x i ≠ value x j
  xx : ∀ i j, i ≠ j → Van (ρ i j) (x i-x j)
  sharp : ∀ i j, i ≠ j → (x i-x j).coeff (ρ i j) ≠ 0
  yz : ∀ i j, i ≠ j → Van (ρ i j) (y i-z j)

theorem Locations.grid (q : Locations x y z ρ)
    (hd : Term k (y i-z i) α) (ha : α≠0) (hn : 0<n)
    (hp : matchedPowers x y z (k+localSum ρ i+n)) :
    Grid x y z ρ (k+localSum ρ i) n := by
  have hs (a b w w' : T) := zero_power (hp a b) w w'
  have hl (a b : T) : Van (k+localSum ρ i) ((gap x y z a b).eval (line x y a b i)) := by
    rw [← neg_neg ((gap ..).eval _),← row_eq,row,← mul_prod_erase _ _ (mem_univ i)]
    apply Van.opp
    apply Van.mul (k:=localSum ρ i) (n:=k)
    · rw [factor,sub_self,mul_zero,zero_add]; exact hd.low.left _
    exact Van.prod (k:=ρ i) fun j hj => ((q.xx _ _ (mem_erase.mp hj).1.symm).left _).add
      ((q.yz _ _ (mem_erase.mp hj).1.symm).left _)
  have hv : Projective x y z (k+localSum ρ i) n := by
    refine ⟨fun a b w => ?_,hs⟩
    have h₁ : Van (k+localSum ρ i) ((gap x y z a b).eval w - (gap x y z a b).eval
        (line x y a b i)) := (hs a b w _).down (Nat.le_add_right ..)
    simpa only [sub_add_cancel] using h₁.add (hl a b)
  obtain ⟨t,ht,hne⟩ := den_term (q.xx i) (q.sharp i) hd ha
  exact ⟨hv,q.size,hn,fun h => q.symmetry _ _ h,q.different,fun h => q.xx _ _ h,
    fun h => q.sharp _ _ h,fun h => q.yz _ _ h,
    ((hv.one.node hn i).coeff.symm.trans ht.coeff).trans_ne hne⟩

end StanleyM3.Many
end

-- === StanleyM3.Many.Weighted ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {Y Y' V U U' : Fin m → T} {M D R₀ : T}
open Moments

/-- A high-precision comparison of projected powers before cancelling
a power common to all entries. -/
def RangeTest (x y z : Fin m → T) (u n : ℕ) :=
  ∀ (c d a : T) (Y Z : Fin m → T), Van u d →
    (∀ i, line x y c d i-a=X^(2*u)*Y i) →
    (∀ i, line x z c d i-a=X^(2*u)*Z i) →
    ∀ k<m, Van n (power Y k-power Z k)

theorem power_scale (h : ∀ i, A i=X^u*U i) (k : ℕ) :
    power A k = X^(u*k)*power U k := by
  rw [power,power,mul_sum]
  exact sum_congr rfl fun i _ => by rw [h,mul_pow,← pow_mul]

theorem power_same (h : ∀ i,Van n (A i-A' i)) (k : ℕ) :
    Van n (power A k - power A' k) := by
  rw [← trunc_eq,pow_trunc,pow_trunc]
  exact congrArg (fun f => power f k) (funext fun i => trunc_eq.mpr (h i))

theorem shrink (hx : ∀ i, A i=X^u*U i) (hy : ∀ i, A' i=X^u*U' i)
    (h : Van (u*k+n) (power A k-power V k)) (hc : ∀ i,Van (u+n) (A' i-V i)) :
    Van n (power U k-power U' k) := by
  have hv (i) : Van u (V i) := by
    have hh := (hc i).symm.down (Nat.le_add_right u n)
    have he := hh.add (show Van u (A' i) by rw [hy];exact dvd_mul_right _ _)
    rwa [sub_add_cancel] at he
  choose L hl using fun i => (hv i).dvd
  rw [power_scale hx,power_scale hl,← mul_sub] at h
  exact h.unscale.trans (power_same (A:=L) (A':=U') (fun i => by
    have he := (hc i).symm
    rw [hy,hl,← mul_sub] at he
    exact he.unscale) k)

def renorm (U A : Fin m → T) (i) := U i*A i

theorem normalized_test (h : ∀ i, A i*U i=D) (h' : ∀ i, A' i*U' i=D)
    (hu : ∀ i,(A i).coeff 0≠0) (he : ∀ i,Van (2*u+n) (U i-U' i))
    (hc : ∀ c d : T,Van u d → ∀ k<m,
      Van (2*u*(m-1)+n) ((opening A A' E B B' c d).coeff k)) :
    RangeTest (renorm U E) (renorm U B) (renorm U B') u n := by
  intro c d a Y Z hd hy hz k hk
  have hp (j) (hj : j<m) := moments_lift h h' hu (hc c d hd) hj
  have hv := translate_power hp a hk
  have hl := Nat.mul_le_mul_left (2*u) (show k≤m-1 by omega)
  apply shrink (u:=2*u) (A:=fun i => U i*line E B c d i-a)
    (A':=fun i => U i*line E B' c d i-a) _ _ (hv.down (Nat.add_le_add_right hl _))
  · intro i
    rw [sub_sub_sub_cancel_right,← sub_mul]
    exact (he i).right _
  · intro i
    rw [← hy];unfold line renorm;ring
  intro i
  rw [← hz];unfold line renorm;ring

end StanleyM3.Many
end

-- === StanleyM3.Many.Pivot ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}
variable {x' y' z' : Fin m → T} {p q : T}

/-- Data after clearing the branch denominators, before choosing the
second direction modulo the first. -/
structure Wide (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) (d e u : ℕ) : Prop where
  size : 4 ≤ m
  positive : 0<u
  width : u<d
  short : e≤u
  pair : ∀ i j, i≠j → ρ i j=ρ j i
  within : ∀ i j, i≠j → u≤ρ i j ∧ ρ i j<d
  attained : ∃ i j, i≠j ∧ ρ i j=u
  xx : ∀ i j, i≠j → Van (ρ i j) (x i-x j)
  sharp : ∀ i j, i≠j → (x i-x j).coeff (ρ i j) ≠ 0
  test : RangeTest x y z u (m*(d-u)+u)
  active : ∃ i k t, k≤e ∧ Term k (y i-z i) t ∧ t≠0

def rotate (p q : T) (c : ℕ) (x y : Fin m → T) (i : Fin m) :=
  X^c*(p*y i-q*x i)

def fits (p q : T) (c u : ℕ) (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) :=
  ∀ i j, i ≠ j → Van (ρ i j+u) (rotate p q c x y i-rotate p q c x z j)

structure Pivot (x y z : Fin m → T) (ρ : Fin m → Fin m → ℕ) (d e u c : ℕ) (p q : T) : Prop
    extends Wide x y z ρ d e u where
  close : Van u p
  unit : p.coeff u ≠ 0
  high : c<d
  adjusted : fits p q c u x y z ρ
  least : ∀ b, fits p q b u x y z ρ → c≤b
  fixed : ∃ i j, i≠j ∧ rotate p q c x y i-rotate p q c x z j=0

theorem Wide.pivot (w : Wide x y z ρ d e u) : ∃ p q c, Pivot x y z ρ d e u c p q := by
  obtain ⟨i,j,h,he⟩ := w.attained
  let p := x i-x j
  let q := y i-z j
  have hp := w.xx i j h
  have ht := w.sharp i j h
  rw [he] at hp ht
  have hv : fits p q (d-1) u x y z ρ := by
    intro l t hl
    have hh := (hp.right (y l-z t)).sub
      (((w.xx l t hl).down (w.within _ _ hl).1).left q)
    rw [rotate,rotate,← mul_sub,show p*y l-q*x l-(p*z t-q*x t)=
      p*(y l-z t)-q*(x l-x t) by ring]
    exact (hh.scale (d-1)).down (by have := (w.within _ _ hl).2;omega)
  have H : ∃ c,fits p q c u x y z ρ := ⟨_,hv⟩
  refine ⟨p,q,Nat.find H,w,hp,ht,?_,Nat.find_spec H,fun b h => Nat.find_min' H h,
    i,j,h,?_⟩
  · have := Nat.find_min' H hv
    have := w.width
    omega
  unfold rotate p q;ring

end StanleyM3.Many
end

-- === StanleyM3.Many.Basis ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w w' : T}
open Moments

variable {α β γ : ℚ}
variable {x' y' z' : Fin m → T} {p q : T}

structure Basis (x y z x' y' z' : Fin m → T) (ρ : Fin m → Fin m → ℕ) (d e u c : ℕ)
    (p q : T) : Prop extends Pivot x y z ρ d e u c p q where
  reduced : ∀ i j, x i-x j = X^u*(x' i-x' j)
  rotated : ∀ i j, rotate p q c x y i-rotate p q c x z j = X^(2*u)*(y' i-z' j)
  tests : matchedPowers x' y' z' (m*(d-u)+u)

theorem Pivot.all_low (w : Pivot x y z ρ d e u c p q) (i j : Fin m) :
    Van (2*u) (rotate p q c x y i-rotate p q c x z j) := by
  have hv (a b : Fin m) (h : a≠b) :=
    (w.adjusted a b h).down (show 2*u ≤ ρ a b+u by have := (w.within _ _ h).1;omega)
  by_cases h : i=j
  · subst j
    obtain ⟨a,ha,b,hb,h₁⟩ := one_lt_card.mp (show 1 < (univ.erase i).card by
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];have := w.size;omega)
    exact ((hv i a (mem_erase.mp ha).1.symm).trans (hv b a h₁.symm).symm).trans
      (hv b i (mem_erase.mp hb).1)
  exact hv i j h

theorem Pivot.basis (w : Pivot x y z ρ d e u c p q) :
    ∃ x' y' z', Basis x y z x' y' z' ρ d e u c p q := by
  let l : Fin m := ⟨0,by have := w.size;omega⟩
  have hh (i : Fin m) : Van u (x i-x l) := by
    by_cases hi : i=l
    · rw [hi,sub_self];exact Van.zero _
    exact (w.xx i l hi).down (w.within _ _ hi).1
  let R := rotate p q c x z l
  choose x' hx using (fun i => (hh i).dvd)
  choose y' hy using (fun i => (w.all_low i l).dvd)
  choose z' hz using (fun i => ((w.all_low l i).symm.trans (w.all_low l l)).dvd)
  refine ⟨x',y',z',w,?_,?_,?_⟩
  · intro i j
    rw [mul_sub,← hx,← hx,sub_sub_sub_cancel_right]
  · intro i j
    rw [mul_sub,← hy,← hz,sub_sub_sub_cancel_right]
  intro a b k hk
  let S := X^u*a-b*X^c*q
  let T' := b*X^c*p
  let U := X^u*a*x l+b*R
  refine w.test S T' U (line x' y' a b) (line x' z' a b) (w.close.left _) ?_ ?_ k hk
  · intro i
    rw [line,line,mul_add,mul_left_comm _ a,mul_left_comm _ b,← hy,
      show X^(2*u)*x' i=X^u*(x i-x l) by rw [hx,two_mul,pow_add,mul_assoc]]
    unfold S T' U R rotate
    ring
  intro i
  rw [line,line,mul_add,mul_left_comm _ a,mul_left_comm _ b,← hz,
    show X^(2*u)*x' i=X^u*(x i-x l) by rw [hx,two_mul,pow_add,mul_assoc]]
  unfold S T' U R rotate
  ring

end StanleyM3.Many
end

-- === StanleyM3.Many.Locate ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w' : T}
open Moments

variable {α β γ : ℚ}
variable {x' y' z' : Fin m → T} {p q : T}
variable (w : Basis x y z x' y' z' ρ d e u c p q)
include w

theorem Basis.points : Locations x' y' z' (fun i j => ρ i j-u) := by
  have hv (i j : Fin m) (h : i≠j) : (x' i-x' j).coeff (ρ i j-u) ≠ 0 := by
    have hh := w.sharp _ _ h
    rwa [w.reduced,coeff_X_pow_mul',ite_eq_left (w.within _ _ h).1] at hh
  refine ⟨w.size,fun i j h => by rw [w.pair i j h],?_,?_,hv,?_⟩
  · obtain ⟨i,j,h,he⟩ := w.attained
    have hh := hv i j h
    rw [he,tsub_self,coeff_sub] at hh
    exact ⟨i,j,sub_ne_zero.mp hh⟩
  · intro i j h
    have hh := w.xx i j h
    rw [w.reduced] at hh
    exact Van.unscale (by rw [Nat.add_sub_of_le (w.within i j h).1];exact hh)
  intro i j h
  have hh := w.adjusted i j h
  rw [w.rotated] at hh
  exact Van.unscale (by rw [show 2*u+(ρ i j-u)=ρ i j+u by have := w.within i j h;omega]; exact hh)

theorem Basis.bound (i : Fin m) :
    localSum (fun i j => ρ i j-u) i + d ≤ m*(d-u)+u := by
  have hh : localSum (fun i j => ρ i j-u) i ≤ (m-1)*(d-u) := calc
    _ ≤ ∑ _j ∈ univ.erase i,(d-u) := sum_le_sum fun j hj =>
      Nat.sub_le_sub_right (w.within _ _ (mem_erase.mp hj).1.symm).2.le _
    _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul]
  have he : (m-1)*(d-u)+(d-u)=m*(d-u) := by
    rw [← Nat.succ_mul,show (m-1).succ=m by have := i.isLt;omega]
  have := w.width
  omega

theorem Basis.diag (i : Fin m) :
    X^c*p*(y i-z i) = X^(2*u)*(y' i-z' i) := by
  rw [← w.rotated,rotate,rotate];ring

theorem Basis.diag_first (hd : Term k (y i-z i) α) (hα : α≠0) :
    u ≤ c+k ∧ Term (c+k-u) (y' i-z' i) (p.coeff u*α) := by
  have hh := (w.close.term.mul hd).scale c
  rw [← mul_assoc,w.diag] at hh
  have hl := hh.le (mul_ne_zero w.unit hα) (show Van (2*u) _ from dvd_mul_right _ _)
  refine ⟨by omega,?_⟩
  rw [show c+(u+k)=2*u+(c+k-u) by omega] at hh
  exact hh.unscale

theorem Basis.grid (hd : Term k (y i-z i) α) (hα : α≠0) (hk : k≤e) :
    ∃ f n, Grid x' y' z' (fun i j => ρ i j-u) f n := by
  let r := fun i j => ρ i j-u
  let g := c+k-u+localSum r i
  have h₀ : g < m*(d-u)+u := by
    have := w.bound i
    have := w.short
    have := w.high
    unfold g r;omega
  have hp := w.tests
  have hn : 0 < m*(d-u)+u-g := Nat.sub_pos_of_lt h₀
  have hs : matchedPowers x' y' z' (g+(m*(d-u)+u-g)) := by
    rw [Nat.add_sub_of_le h₀.le];exact hp
  exact ⟨_,_,w.points.grid (w.diag_first hd hα).2 (mul_ne_zero w.unit hα) hn hs⟩

end StanleyM3.Many
end

-- === StanleyM3.Many.Signal ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {x y z : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {a₀ b₀ w' : T}
open Moments

variable {α β γ : ℚ}
variable {x' y' z' : Fin m → T} {p q : T}
variable (w : Basis x y z x' y' z' ρ d e u c p q)
include w

theorem Basis.live : ∃ i,value (delta y' z') i ≠ 0 := by
  obtain ⟨i,k,t,hk,hd,ht⟩ := w.active
  obtain ⟨f,n,hg⟩ := w.grid hd ht hk
  by_contra! hall
  have hc : 0<c := by
    have ⟨hl,hh⟩ := w.diag_first hd ht
    have hs := w.short
    by_contra! he
    rw [show c+k-u=0 by omega] at hh
    exact mul_ne_zero w.unit ht (hh.coeff.symm.trans (hall i))
  obtain ⟨s,hs⟩ := hg.constant hall
  obtain ⟨a,b,hab,hv⟩ := w.fixed
  rw [w.rotated] at hv
  have h₀ := (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ X_ne_zero)
  have hz : s=0 := by rw [← hs a b hab,slope,h₀,coeff_zero,zero_div]
  suffices h₁ : fits p q (c-1) u x y z ρ by have := w.least _ h₁;omega
  intro i j h
  have h₂ := hg.atY h
  have h₃ := (div_eq_iff (hg.neX h)).mp (hs i j h)
  rw [hz,zero_mul] at h₃
  have h₄ := (h₂.step h₃).scale (2*u)
  have hh := (w.within _ _ h).1
  rw [← w.rotated,show 2*u+(ρ i j-u+1)=1+(ρ i j+u) by omega] at h₄
  apply Van.unscale (k:=1)
  rw [rotate,rotate,mul_sub,← mul_assoc,← mul_assoc,← pow_add,
    show 1+(c-1)=c by omega]
  exact h₄

theorem Basis.promote (hi : value (delta y' z') i ≠ 0) :
    ∃ j,i≠j ∧ Van (ρ i j-u+d) ((y' i-z' i)+(y' j-z' j)) := by
  let r := fun i j => ρ i j-u
  let f := localSum r i
  have hs : f+d ≤ m*(d-u)+u := w.bound i
  have h₀ : Term 0 (y' i-z' i) (value (delta y' z') i) := Term.zero _
  have h₁ : matchedPowers x' y' z' (0+localSum r i+d) := by
    intro a b k hk
    rw [zero_add]
    exact (w.tests a b k hk).down hs
  have hg := w.points.grid h₀ hi (by have := w.width;omega : 0<d) h₁
  obtain ⟨j,hj,hh⟩ := hg.opposite hi
  rw [add_comm d] at hh
  exact ⟨j,hj,hh⟩

theorem Basis.raw_signal (hi : value (delta y' z') i ≠ 0) :
    ∃ k t, k≤e ∧ Term k (y i-z i) t ∧ t≠0 ∧ c+k=u := by
  have hn : y i-z i ≠ 0 := by
    intro he
    have h := w.diag i
    rw [he,mul_zero] at h
    have hv := (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ X_ne_zero)
    exact hi (by rw [value,delta,hv,coeff_zero])
  obtain ⟨k,t,hd,ht⟩ := first_term hn
  obtain ⟨hl,hh⟩ := w.diag_first hd ht
  have hk : c+k=u := by
    by_contra! h
    exact hi (hh.low.at_zero (show 0 < c+k-u by omega))
  obtain ⟨b,l,t₀,h₀,h₁,h₂⟩ := w.active
  have := (w.diag_first h₁ h₂).1
  exact ⟨k,t,by omega,hd,ht,hk⟩


omit w in
theorem Wide.opposite (h : Wide x y z ρ d e u) :
    ∃ i j k t, i≠j ∧ k≤e ∧ Term k (y i-z i) t ∧ t≠0 ∧
      Van (ρ i j+1+k) ((y i-z i)+(y j-z j)) := by
  obtain ⟨p,q,c,hp⟩ := h.pivot
  obtain ⟨x',y',z',w⟩ := hp.basis
  obtain ⟨i,hi⟩ := w.live
  obtain ⟨k,t,hk,hd,ht,hc⟩ := w.raw_signal hi
  obtain ⟨j,hj,hv⟩ := w.promote hi
  have hh := hv.scale (2*u)
  rw [mul_add,← w.diag,← w.diag,← mul_add,mul_assoc] at hh
  refine ⟨i,j,k,t,hj,hk,hd,ht,?_⟩
  apply w.close.term.cancel w.unit
  apply Van.unscale (k:=c)
  exact hh.down (by have := (h.within _ _ hj).1;have := h.width;omega)

end StanleyM3.Many
end

-- === StanleyM3.Many.UnitChange ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {Y Y' V U U' : Fin m → T} {M D R₀ : T}
open Moments

theorem common_scale (h : ∀ i, A i*U i=D) (h' : ∀ i, A' i*U' i=D)
    (hu : ∀ i,(A i).coeff 0≠0) (hc : Van n (A i-A' j)) : Van n (U i-U' j) := by
  apply Van.cancel_unit (p:=A i) _ (hu i)
  rw [mul_sub,h,← h' j,← sub_mul]
  exact hc.symm.right _

theorem scale_diff {E : Fin m → T} (k : ℕ) (h : Van (k+1) (U i-U j)) :
    Van (k+1) (renorm U E i-renorm U E j-U i*(E i-E j)) := by
  rw [renorm,renorm,show U i*E i-U j*E j-U i*(E i-E j)=(U i-U j)*E j by ring]
  exact h.right _

theorem scale_order {E : Fin m → T} (h : Van (k+1) (U i-U j))
    (he : X^k ∣ E i-E j ∧ (E i-E j).coeff k≠0) (hu : (U i).coeff 0≠0) :
    Van k (renorm U E i-renorm U E j) ∧ (renorm U E i-renorm U E j).coeff k≠0 := by
  have hp := (Term.zero (U i)).mul (show Van k _ from he.1).term
  rw [zero_add] at hp
  have hh := hp.replace (scale_diff k h)
  exact ⟨hh.low,hh.coeff.trans_ne (mul_ne_zero hu he.2)⟩

theorem renorm_jump (U B B' : Fin m → T) (i : Fin m) :
    renorm U B i-renorm U B' i=U i*(B i-B' i) := (mul_sub ..).symm

theorem scale_back {V P : T} (hp : P.coeff 0≠0) {α : ℚ} (h : Term k (P*V) α)
    (hα : α≠0) : Van k V ∧ V.coeff k≠0 := by
  have hv := h.low.cancel_unit hp
  refine ⟨hv,right_ne_zero_of_mul ((coeff_low_mul hv (q:=P)).symm.trans_ne (h.coeff.trans_ne hα))⟩

theorem both_scaled {x y u v : T} (hv : v.coeff 0≠0)
    (h : Van k x) (he : Van n (u-v)) (hh : Van (n+k) (u*x+v*y)) : Van (n+k) (x+y) := by
  apply Van.cancel_unit (p:=v) _ hv
  rw [show v*(x+y)=(u*x+v*y)-(u-v)*x by ring]
  exact hh.sub (he.mul h)


theorem Sheet.deny (q : Sheet d e u A A' E B B' Z J ρ)
    (hu : ∀ i, (U i).coeff 0≠0) (hc : ∀ i j, Van d (U i-U j))
    (ht : RangeTest (renorm U E) (renorm U B) (renorm U B') u (m*(d-u)+u)) :
    False := by
  have hh (i j : Fin m) (h : i≠j) := scale_order
    ((hc i j).down (q.between i j h).2) (q.e_order i j h) (hu i)
  have hw : Wide (renorm U E) (renorm U B) (renorm U B') ρ d e u := by
    refine ⟨q.size,q.pos.trans_le q.low,q.wide,q.low,fun i j _ => q.symm i j,
      q.between,q.achieved,fun i j h => (hh i j h).1,fun i j h => (hh i j h).2,ht,?_⟩
    obtain ⟨i,k,t,_,hk,hd,hne⟩ := q.get_term
    have h := (Term.zero (U i)).mul hd
    rw [zero_add,← renorm_jump] at h
    exact ⟨i,k,_,hk,h,mul_ne_zero (hu _) hne⟩
  obtain ⟨i,j,k,t,hij,hk,hv,he,hr⟩ := hw.opposite
  rw [renorm_jump] at hv
  rw [renorm_jump,renorm_jump] at hr
  have ⟨h₀,h₁⟩ := scale_back (hu i) hv he
  exact q.rejoin hij hk h₁ h₀.term (both_scaled (hu j) h₀
    ((hc _ _).down (q.between i j hij).2) hr)

end StanleyM3.Many
end

-- === StanleyM3.Many.Delay ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {Y Y' V U U' : Fin m → T} {M D R₀ : T}
open Moments

def partialWeight (A A' : Fin m → T) (i : Fin m) :=
  (∏ j ∈ univ.erase i,A j)*(∏ j,A' j)

theorem common_clear (A A' : Fin m → T) (i) :
    A i*partialWeight A A' i=(∏ j,A j)*(∏ j,A' j) := by
  rw [partialWeight,← mul_assoc,mul_prod_erase _ _ (mem_univ _)]

theorem Sheet.pure_row (q : Sheet d e u A A' E B B' Z J ρ) (i : Fin m)
    (h : Van (m*d) (A i-A' i)) (z : T) :
    Van (m*d+(m-1)*u) (atLine A A' E B B' i (X^0*z) 0) := by
  rw [atLine,← mul_prod_erase _ _ (mem_univ i),sub_self (E i),mul_zero,zero_mul,add_zero,add_zero]
  apply h.mul
  have hv (j) (hj : j ∈ univ.erase i) :
      Van u (A i-A' j+X^0*z*(E i-E j)+0*(B i-B' j)) := by
    have hne := (mem_erase.mp hj).1.symm
    rw [zero_mul,add_zero]
    exact ((show Van d _ from q.raw _ _).down q.wide.le).add
      (((show Van _ _ from (q.e_order i j hne).1).down (q.between i j hne).1).left _)
  have hh := Van.prod (k:=fun _ => u) hv
  rwa [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul] at hh

theorem Sheet.high_test (q : Sheet d e u A A' E B B' Z J ρ)
    (ha : ∀ i,(A i).coeff 0≠0) (ha' : ∀ i,(A' i).coeff 0≠0)
    (hd : ∀ i, Van (m*d) (A i-A' i))
    (h : ∀ p v : T, Van u v → ∀ i<m,Van (m*d+(m-1)*u) ((opening A A' E B B' p v).coeff i)) :
    False := by
  let U := partialWeight A A'
  let U' := partialWeight A' A
  let D := (∏ i,A i)*(∏ i,A' i)
  have hl : ∀ i, A i*U i = D := common_clear A A'
  have hr : ∀ i, A' i*U' i=D := fun i => (common_clear A' A i).trans (mul_comm ..)
  have hu (i) : (U i).coeff 0 ≠ 0 := by
    have he : D.coeff 0≠0 := by
      unfold D
      rw [← constantCoeff_apply,map_mul,constantCoeff_apply,constantCoeff_apply]
      exact mul_ne_zero (unit_product ha) (unit_product ha')
    rw [← hl i,← constantCoeff_apply,map_mul] at he
    exact right_ne_zero_of_mul he
  have hc (i j : Fin m) : Van d (U i-U j) := by
    let l : Fin m := ⟨0,by have := q.size;omega⟩
    exact common_scale hl hl ha ((show Van d _ from q.raw i l).trans
       (show Van d _ from q.raw j l).symm)
  refine q.deny hu hc (normalized_test hl hr ha ?_ ?_)
  · intro i
    apply (common_scale hl hr ha (hd i)).down
    have hp := Nat.mul_le_mul_right u (show 3≤m by have := q.size;omega)
    rw [Nat.mul_sub]
    have hm := Nat.mul_le_mul_left m q.wide.le
    omega
  intro p v hv j hj
  rw [show 2*u*(m-1)+(m*(d-u)+u)=m*d+(m-1)*u by
    rw [Nat.mul_sub m d,Nat.sub_mul,one_mul,mul_comm (2*u),Nat.sub_mul,one_mul,
      show m*(2*u)=2*(m*u) by ring]
    have hm := Nat.mul_le_mul_left m q.wide.le
    have := Nat.mul_le_mul_right u (show 1≤m by omega)
    rw [one_mul] at this
    omega]
  exact h _ _ hv j hj

end StanleyM3.Many
end

-- === StanleyM3.Many.Late ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
open RTree M3 StanleyM3.Path
open Cross (Mismatch heights orders underneath)
variable {s w H J δ : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {τ : ℕ → ℚ} {t : RTree}
variable (q : Mismatch a m s c k w H J d e δ l h v v' x y W P)
include q

theorem delayed_room (hJ : k<J) :
    (m-1)*(a-J)+(m*d+(m-1)*e) ≤ (m-1)*a+s+1+e := by
  have ⟨_,hh⟩ := q.history.resolve_left (fun h => hJ.ne h.1.symm)
  have hm := q.three
  have hd := q.width
  have he := q.height
  have h₁ := Nat.mul_le_mul_left (m-2) (show e≤d by omega)
  have h₂ : (m-2)*e+e=(m-1)*e := by rw [← Nat.succ_mul,show (m-2).succ=m-1 by omega]
  have h₃ : m*d+(m-2)*d=(m-1)*(d+d) := by
    rw [← Nat.add_mul,Nat.mul_add,← Nat.add_mul,show m+(m-2)=(m-1)+(m-1) by omega]
  have h₄ := Nat.mul_le_mul_left (m-1) (show d+d≤J by omega)
  have h₅ : (m-1)*(a-J)+(m-1)*J=(m-1)*a := by
    rw [← Nat.mul_add,Nat.sub_add_cancel (by have := q.half_J;omega)]
  omega

/-- The delayed mismatch uses only the original variables, evaluated at
one rational point preserving the required leading terms. -/
theorem late (hm : 4 ≤ m) (hJ : k<J) : False := by
  obtain ⟨τ,hτ⟩ := select_sheet q hm
  have hc := chart q hm
  unfold ChartSheet at hτ
  have hd (i : Fin m) : Van (m*d) (Arow τ x i-Arow τ y i) :=
    (diag_low q τ i).down ((Nat.mul_le_mul_left m q.width).trans
      (by have := delayed_diag q hJ i;omega))
  have hu (x : Fin m → RTree) (i : Fin m) := (raw_unit τ x i).trans_ne one_ne_zero
  apply hτ.high_test (hu x) (hu y) hd
  have hh : ∀ z, Van (m*d+(m-1)*e) (fullAt τ (a-J) (a-J-δ) x y 0 z 0) := by
    let i : Fin m := ⟨0,by omega⟩
    intro z
    have hv := hc.one τ i (Nat.zero_le _) (hτ.pure_row i (hd i)) 0 z
    rwa [pow_zero,one_mul] at hv
  intro p v hp j hj
  exact hc.raw_coeff τ hh (delayed_room q hJ) p v hp hj

end StanleyM3.Many
end

-- === StanleyM3.Many.Immediate ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

def constantAt (A : Fin m → T) (k : ℕ) := ∀ i j, (A i).coeff k=(A j).coeff k

def oneColumn (Z : Fin m → T) :=
  ∃ (c : Fin m → ℚ) (P : T), ∀ i j, Z i-Z j=P*C (c i-c j)

/-- Geometric specialization at a rational point, at the initial cut. -/
structure Instant (k d e u : ℕ) (A A' E B B' Z J : Fin m → T)
    (ρ : Fin m → Fin m → ℕ) : Prop extends Sheet d e u A A' E B B' Z J ρ where
  proper : ∀ i, (J i).natDegree < e
  unequal : ∀ i, A i ≠ A' i
  marked : ∀ i j, E i-E j=Z i-Z j+X^k*C ((A i).coeff k-(A j).coeff k)
  newmark : ∀ i, B i-B' i = Z i*J i+X^(k+e)*C ((A i-A' i).coeff (k+e))
  commonFactor : ∃ (U : T) (R : Fin m → T), U.coeff 0 ≠ 0 ∧
    (∀ i, (R i).natDegree < d) ∧ ∀ i, Z i=U*R i
  vary : ¬constantAt A k → ∃ P : T, ∀ i j,
    Van (k+e) ((A i-A j)-X^k*C ((A i).coeff k-(A j).coeff k)*P)
  earlier : constantAt A k → (¬∀ i j, Van (k+e) (A i-A j)) → oneColumn Z

open RTree

def GeoInput (a k d δ : ℕ) (x y : Fin m → RTree) : Prop :=
  ∃ (τ : ℕ → ℚ) (u : ℕ) (ρ : Fin m → Fin m → ℕ),
    Instant k d δ u (Arow τ x) (Arow τ y) (Erow τ (a-k) x)
      (Erow τ (a-k-δ) x) (Erow τ (a-k-δ) y)
      (pointAt τ x k) (newAt τ x y k δ) ρ

end StanleyM3.Many
end

-- === StanleyM3.GeoRows.Read ===
section
/-! Specializing the geometric parameter to a rational point while
retaining the distinctions among finitely many equal-order pairs. -/
namespace StanleyM3.GeoRows
open Polynomial Finset RTree M3 StanleyM3.Path Many
open StanleyM3.Disjoint (Series geom geom_sub geom_plug geom_zero geom_layer geom_close markAt)
open Cross (Mismatch underneath orders)
open scoped Classical
variable {a m s c k w H d e δ n : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {ξ : ℚ}
variable {i j : Fin m}

def atXi (ξ : ℚ) : Series →+* T := mapRingHom (evalRingHom ξ)

theorem atXi_coeff (ξ : ℚ) (F : Series) (n : ℕ) :
    (atXi ξ F).coeff n = (F.coeff n).eval ξ := coeff_map _ _

theorem atXi_C (ξ : ℚ) (F : T) :
    atXi ξ (C F) = C (F.eval ξ) := Polynomial.map_C _

theorem atXi_X (ξ : ℚ) : atXi ξ X = X := Polynomial.map_X _

theorem atXi_geom (ξ : ℚ) (F : R) :
    atXi ξ (geom F) = readAt (fun _ => ξ) F := by
  ext n
  rw [atXi_coeff,Disjoint.geom_coeff,readAt_coeff]
  have he : (evalRingHom ξ).comp HFT.High.barR = MvPolynomial.eval (fun _ => ξ) := by
    ext i
    · simp [HFT.High.barR]
    change eval ξ (HFT.High.barR (p i)) = _
    rw [HFT.High.bar_p,eval_X,MvPolynomial.eval_X]
  exact DFunLike.congr_fun he _

theorem read_sub {z t : RTree} (ho : z.order=t.order) (ξ : ℚ) :
    readAt (fun _ => ξ) z.Q-readAt (fun _ => ξ) t.Q =
      readAt (fun _ => ξ) z.P-readAt (fun _ => ξ) t.P := by
  simpa only [map_sub,atXi_geom] using congrArg (atXi ξ) (geom_sub ho)

theorem eval_sub {z t : RTree} (ho : z.order=t.order) (ξ : ℚ) :
    (readAt (fun _ => ξ) z.P-readAt (fun _ => ξ) t.P).eval 1 = 0 := by
  have he := congrArg (evalRingHom ξ) (Disjoint.Conv.eval_equal ho)
  rw [← atXi_geom,← atXi_geom,← map_sub]
  rw [← eval_map_apply,map_one,map_zero] at he
  exact he

theorem pick_pairs (S : Finset (RTree × RTree)) :
    ∃ ξ : ℚ, ∀ p ∈ S, p.1.order=p.2.order → p.1≠p.2 →
      readAt (fun _ => ξ) p.1.P ≠ readAt (fun _ => ξ) p.2.P := by
  let D (p : RTree × RTree) := geom p.1.P-geom p.2.P
  let f (p) := (D p).coeff (D p).natTrailingDegree
  obtain ⟨ξ,hξ⟩ := Disjoint.avoid_poly (S.image f)
  refine ⟨ξ,fun p hp ho hn => ?_⟩
  obtain ⟨_,_,_,hh⟩ := Cross.cutP_hit ho hn
  have ha : f p ≠ 0 := (Cross.hit_exists hh.ne).2
  intro he
  apply hξ _ (mem_image_of_mem f hp) ha
  unfold f
  rw [← atXi_coeff]
  unfold D
  rw [map_sub,atXi_geom,atXi_geom,he,sub_self,coeff_zero]

end StanleyM3.GeoRows
end

-- === StanleyM3.GeoRows.Path ===
section
/-! At the first cut all branches have the same path up to the last
frame.  The convolution kernel of that path is therefore common. -/
namespace StanleyM3.GeoRows
open Polynomial Finset RTree M3 StanleyM3.Path Many
open StanleyM3.Disjoint (Series geom geom_sub geom_plug geom_zero geom_layer geom_close markAt)
open Cross (Mismatch underneath orders)
open scoped Classical
variable {a m s c k w H d e δ n : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {ξ : ℚ}
variable {i j : Fin m}

open StanleyM3.Disjoint.Conv (kernel tail tail_mul host tail_coeff kernel_zero)
variable (q : Mismatch a m s c k w H k d e δ l h v v' x y W P)
include q

theorem common_path (i j : Fin m) : P i=P j := by
  have hk := q.half
  have hd := q.height
  have hP (t : Fin m) : route (x t) (k-d)=P t :=
    (identify (by rw [q.left_order];omega) (by have := q.length t;omega)
      (q.left_plug t).symm).1
  have he := q.failure.before.upper.same (q.left_mem i) (q.left_mem j)
    ((q.left_order i).trans (q.left_order j).symm)
  rw [← hP,← hP,he.route_eq (by omega : k-d ≤ k-1) (by rw [q.left_order];omega)]

theorem lower_mark (i j : Fin m) (hn : n<δ) :
    markAt (lower (x i) k) n=markAt (lower (x j) k) n := by
  have hp := (q.prior _ (q.left_mem i) _ (q.left_mem j)).mono (show n≤δ-1 by omega)
  have hs := q.below_common (q.left_mem i) (q.left_mem j)
  have hh := q.reaches.lower_half
  have he := (marks_through hp.order (by rw [q.left_below];omega : 2*n<(lower (x i) k).order)).mpr
    ⟨hp,hs.mono (hn.trans_le q.short)⟩ n le_rfl
  exact congrArg geom he

theorem common_factor (ξ : ℚ) :
    ∃ (U : T) (R : Fin m → T), U.coeff 0 ≠ 0 ∧
      (∀ i, (R i).natDegree < d) ∧ ∀ i, pointAt (fun _ => ξ) x k i=U*R i := by
  let b : Fin m := ⟨0,by have := q.three;omega⟩
  refine ⟨readAt (fun _ => ξ) (off (P b)),fun i => readAt (fun _ => ξ) (W i).P,?_,?_,?_⟩
  · rw [readAt_coeff,off_zero,map_one];exact one_ne_zero
  · exact fun i => (readAt_deg ..).trans_lt ((W i).P_degree.trans_eq (q.size i))
  intro i
  rw [pointAt,q.left_trunk,common_path q i b,map_mul]

theorem point_eval (ξ : ℚ) (i j : Fin m) :
    (pointAt (fun _ => ξ) x k i-pointAt (fun _ => ξ) x k j).eval 1=0 := by
  rw [pointAt,pointAt,q.left_trunk,q.left_trunk,common_path q i j,← map_sub,
    ← mul_sub,map_mul,map_sub,eval_mul,eval_sub ((q.size i).trans (q.size j).symm),mul_zero]

theorem difference (ξ : ℚ) (i j : Fin m) :
    Van k (Arow (fun _ => ξ) x i-Arow (fun _ => ξ) x j) :=
  (raw_low q _ i j).trans (raw_low q _ j j).symm

theorem full_path (b i : Fin m) (hn : n<δ) :
    geom (M3.slope (a-(k+n)) (x i))-geom (M3.slope (a-(k+n)) (x b)) =
      PowerSeries.coeff n (kernel (P b) * tail k (geom (x i).Q-geom (x b).Q)) +
      (geom (product (x i) k)-geom (product (x b) k)) * markAt (lower (x b) k) n := by
  have hp : x i=plug (P b) (link (W i) (lower (x i) k)) := by
    rw [← common_path q i b];exact q.left_plug i
  have h := host (P b) ((q.size i).trans (q.size b).symm)
    ((q.left_below i).trans (q.left_below b).symm)
    (by rw [q.left_below,q.size,q.length];have := q.beyond;omega) (lower_mark q i b hn)
  have he := Disjoint.geom_close ((q.rho_uniform i b).trans (q.rho_uniform b b).symm)
  rw [← hp,← q.left_plug b,q.size,q.length,← geom_sub ((q.left_order i).trans
    (q.left_order b).symm),tail_mul _ he,lower_mark q i b hn,markAt,markAt,
    E_eq (q.left_order i),E_eq (q.left_order b)] at h
  rw [q.left_trunk,q.left_trunk,common_path q i b,map_mul geom,map_mul geom,← mul_sub]
  exact h

theorem row_formula (ξ : ℚ) (b i : Fin m) (hn : n<δ) :
    Erow (fun _ => ξ) (a-(k+n)) x i-Erow (fun _ => ξ) (a-(k+n)) x b =
      (∑ r ∈ range (n+1),
        atXi ξ (PowerSeries.coeff (n-r) (kernel (P b))) *
        X^(k+r) * C ((Arow (fun _ => ξ) x i-Arow (fun _ => ξ) x b).coeff (k+r))) +
      (pointAt (fun _ => ξ) x k i-pointAt (fun _ => ξ) x k b) *
        atXi ξ (markAt (lower (x b) k) n) := by
  have h := congrArg (atXi ξ) (full_path q b i hn)
  rw [mul_comm (kernel _),PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_add,map_sum,map_mul,map_sub,
    atXi_geom,atXi_geom,map_sub,atXi_geom,atXi_geom] at h
  refine h.trans (congrArg (· + _) (sum_congr rfl fun r _ => ?_))
  rw [tail_coeff,map_mul,map_mul,map_pow,atXi_X,atXi_C,← atXi_coeff,map_sub,atXi_geom,atXi_geom,
    Arow,Arow]
  ring

theorem initial_mark (ξ : ℚ) (i j : Fin m) :
    Erow (fun _ => ξ) (a-k) x i-Erow (fun _ => ξ) (a-k) x j =
      pointAt (fun _ => ξ) x k i-pointAt (fun _ => ξ) x k j+
      X^k*C ((Arow (fun _ => ξ) x i).coeff k-(Arow (fun _ => ξ) x j).coeff k) := by
  have h := row_formula q ξ j i q.distance
  simpa only [Nat.zero_add,Nat.add_zero,sum_range_one,Nat.sub_zero,kernel_zero,map_one,one_mul,coeff_sub,
    Disjoint.markAt_zero,mul_one,add_comm] using h

theorem gap_short (ξ : ℚ) (i : Fin m) :
    (newAt (fun _ => ξ) x y k δ i).natDegree < δ := by
  have hx := arrival_order q (q.left_mem i)
  have hy := arrival_order q (q.right_mem i)
  rw [newAt,map_sub,read_sub (hx.trans hy.symm)]
  exact (natDegree_sub_le ..).trans_lt (max_lt
    ((readAt_deg ..).trans_lt ((underneath k δ (x i)).P_degree.trans_eq hx))
    ((readAt_deg ..).trans_lt ((underneath k δ (y i)).P_degree.trans_eq hy)))

theorem new_mark (ξ : ℚ) (i : Fin m) :
    Erow (fun _ => ξ) (a-k-δ) x i-Erow (fun _ => ξ) (a-k-δ) y i =
      pointAt (fun _ => ξ) x k i*newAt (fun _ => ξ) x y k δ i +
      X^(k+δ)*C ((Arow (fun _ => ξ) x i-Arow (fun _ => ξ) y i).coeff (k+δ)) := by
  have ho := (arrival_order q (q.left_mem i)).trans (arrival_order q (q.right_mem i)).symm
  have h := congrArg geom (q.reaches.unpaired i q.prior q.arrives)
  rw [map_sub,map_add,geom_layer,map_sub,map_sub,geom_plug _ ho,
    ← geom_sub ((q.left_order i).trans (q.right_order i).symm),← geom_sub ho,add_comm] at h
  have he := congrArg (atXi ξ) h
  rw [map_add,map_mul,map_mul,atXi_C,map_pow,atXi_X,← atXi_coeff] at he
  simp only [map_sub,atXi_geom] at he
  rw [mul_comm _ (X^_)] at he
  rw [newAt,map_sub];exact he

end StanleyM3.GeoRows
end

-- === StanleyM3.GeoRows.Minor ===
section
/-! The original paired minor can be applied at every earlier position.
After canceling the common path contribution, its triangular convolution
recovers the same minor for each omitted coefficient. -/
namespace StanleyM3.GeoRows
open Polynomial Finset RTree M3 StanleyM3.Path Many
open StanleyM3.Disjoint (Series geom geom_sub geom_plug geom_zero geom_layer geom_close markAt)
open Cross (Mismatch underneath orders)
open scoped Classical
variable {a m s c k w H d e δ n : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {ξ : ℚ}
variable {i j : Fin m}

open StanleyM3.Disjoint.Conv (kernel kernel_zero)

variable {S : Type} [CommRing S] [IsDomain S]

theorem cancel_kernel (φ : T →+* S) (hx : φ X ≠ 0) (k : ℕ)
    (K : ℕ → T) (hk : K 0 = 1) (A B : T) (L M : S)
    (h : ∀ j<δ,
      φ (∑ r ∈ range (j+1), K (j-r)*X^(k+r)*C (A.coeff (k+r))) * M =
      φ (∑ r ∈ range (j+1), K (j-r)*X^(k+r)*C (B.coeff (k+r))) * L)
    (hn : n<δ) :
    φ (C (A.coeff (k+n))) * M = φ (C (B.coeff (k+n))) * L := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have he := sub_eq_zero.mpr (h n hn)
    simp only [map_sum,sum_mul,map_mul,map_pow,mul_assoc,← sum_sub_distrib,← mul_sub] at he
    rw [sum_range_succ,sum_eq_zero (fun i hi => by
      rw [ih i (mem_range.mp hi) ((mem_range.mp hi).trans hn),sub_self,mul_zero,mul_zero]),
      zero_add,Nat.sub_self,hk,map_one,one_mul] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx))

variable (q : Mismatch a m s c k w H k d e δ l h v v' x y W P)
include q

theorem earlier_paired (hn : n<δ) : Cross.PairedMark a k (a-(k+n)) x y := by
  have hd : H-e=0 := by
    rcases q.history with hh|hh
    · omega
    have := q.height;omega
  rw [← Nat.sub_sub]
  rcases n.eq_zero_or_pos with h₀|h₀
  · subst n
    rw [Nat.sub_zero]
    exact ⟨hd ▸ q.paid,q.slope_pair⟩
  have hr := q.reaches.smaller_reach h₀ hn.le
  have hp : Cross.Known l h k n := fun _ hx _ hy => (q.prior _ hx _ hy).mono (by omega)
  exact ⟨hd ▸ hr.control hp,fun i => hr.matched_eq i (hp _ (q.left_mem i) _ (q.right_mem i))
    ((Nat.add_lt_add_left hn _).trans_le (q.limit i))⟩

theorem paired_minor (ξ : ℚ) (b t i : Fin m) (hn : n<δ) :
    (Erow (fun _ => ξ) (a-(k+n)) x i-Erow (fun _ => ξ) (a-(k+n)) x b) *
      (Erow (fun _ => ξ) (a-k) x t-Erow (fun _ => ξ) (a-k) x b) =
    (Erow (fun _ => ξ) (a-(k+n)) x t-Erow (fun _ => ξ) (a-(k+n)) x b) *
      (Erow (fun _ => ξ) (a-k) x i-Erow (fun _ => ξ) (a-k) x b) := by
  have hh := hn.trans_le (q.short.trans q.reduced)
  have he := (earlier_paired q hn).exact_minor q.toOpening (by omega) b t i
  rw [Cross.triangle,sub_eq_zero] at he
  simpa only [map_mul,map_sub,Erow,Cross.col,Cross.top] using congrArg (readAt (fun _ => ξ)) he

theorem mapped_minor (ξ : ℚ) (b t i : Fin m) (φ : T →+* S) (hx : φ X ≠ 0)
    (hz : φ (pointAt (fun _ => ξ) x k i-pointAt (fun _ => ξ) x k b) *
        φ (Erow (fun _ => ξ) (a-k) x t-Erow (fun _ => ξ) (a-k) x b) =
      φ (pointAt (fun _ => ξ) x k t-pointAt (fun _ => ξ) x k b) *
        φ (Erow (fun _ => ξ) (a-k) x i-Erow (fun _ => ξ) (a-k) x b))
    (hn : n<δ) :
    φ (C ((Arow (fun _ => ξ) x i-Arow (fun _ => ξ) x b).coeff (k+n))) *
      φ (Erow (fun _ => ξ) (a-k) x t-Erow (fun _ => ξ) (a-k) x b) =
    φ (C ((Arow (fun _ => ξ) x t-Arow (fun _ => ξ) x b).coeff (k+n))) *
      φ (Erow (fun _ => ξ) (a-k) x i-Erow (fun _ => ξ) (a-k) x b) := by
  refine cancel_kernel φ hx k (fun r => atXi ξ (PowerSeries.coeff r (kernel (P b))))
    (by rw [kernel_zero,map_one]) _ _ _ _ ?_ hn
  intro r hr
  have he := paired_minor q ξ b t i hr
  rw [row_formula q ξ b i hr,row_formula q ξ b t hr] at he
  have hv := congrArg φ he
  rw [map_mul,map_mul,map_add,map_add,map_mul φ (_-_) (atXi ξ _),
    map_mul φ (_-_) (atXi ξ _)] at hv
  linear_combination hv - φ (atXi ξ (markAt (lower (x b) k) r)) * hz

end StanleyM3.GeoRows
end

-- === StanleyM3.GeoRows.Columns ===
section
/-! Evaluating the initial minor at one detects variation of the first
omitted coefficient.  If it is constant, keep the entire polynomial
instead, to detect an affine column in the path products. -/
namespace StanleyM3.GeoRows
open Polynomial Finset RTree M3 StanleyM3.Path Many
open StanleyM3.Disjoint (Series geom geom_sub geom_plug geom_zero geom_layer geom_close markAt)
open Cross (Mismatch underneath orders)
open scoped Classical
variable {a m s c k w H d e δ n : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {ξ : ℚ}
variable {i j : Fin m}

variable {A Z : Fin m → T}

theorem affine_mod (hl : ∀ i j, Van k (A i-A j))
    (hm : ∀ b t i : Fin m, ∀ n<δ, (A i-A b).coeff (k+n) * (A t-A b).coeff k =
      (A t-A b).coeff (k+n) * (A i-A b).coeff k)
    (hv : ¬constantAt A k) :
    ∃ P : T, ∀ i j, Van (k+δ) ((A i-A j)-X^k*C ((A i).coeff k-(A j).coeff k)*P) := by
  unfold constantAt at hv
  push Not at hv
  obtain ⟨t,b,ht⟩ := hv
  have hn : (A t-A b).coeff k ≠ 0 := by rw [coeff_sub];exact sub_ne_zero.mpr ht
  obtain ⟨R,hR⟩ := (hl t b).dvd
  refine ⟨R*C ((A t-A b).coeff k)⁻¹,fun i j => ?_⟩
  rw [show X^k*C ((A i).coeff k-(A j).coeff k)*(R*C ((A t-A b).coeff k)⁻¹) =
    (A t-A b)*C ((A i).coeff k-(A j).coeff k)*C ((A t-A b).coeff k)⁻¹ by
      rw [hR];ring]
  apply X_pow_dvd_iff.mpr
  intro r hr
  rw [coeff_sub,coeff_mul_C,coeff_mul_C]
  by_cases hp : r<k
  · rw [(hl i j).at_zero hp,(hl t b).at_zero hp,zero_mul,zero_mul,sub_self]
  have hh (u) := hm b t u (r-k) (by omega)
  have he : (A i-A j).coeff r * (A t-A b).coeff k =
      (A t-A b).coeff r * ((A i).coeff k-(A j).coeff k) := by
    simp only [show k+(r-k)=r by omega,coeff_sub] at hh ⊢
    linear_combination hh i - hh j
  rw [← he,mul_inv_cancel_right₀ hn,sub_self]

theorem affine_column (hl : ∀ i j, Van k (A i-A j))
    (hm : ∀ b t i : Fin m, ∀ n<δ, C ((A i-A b).coeff (k+n)) * (Z t-Z b) =
      C ((A t-A b).coeff (k+n)) * (Z i-Z b))
    (hv : ¬∀ i j, Van (k+δ) (A i-A j)) : oneColumn Z := by
  have hh : ∃ t b n, n<δ ∧ (A t-A b).coeff (k+n) ≠ 0 := by
    by_contra! h
    apply hv
    intro i j
    apply X_pow_dvd_iff.mpr
    intro r hr
    by_cases hp : r<k
    · exact (hl i j).at_zero hp
    simpa only [show k+(r-k)=r by omega] using h i j (r-k) (by omega)
  obtain ⟨t,b,n,hn,ht⟩ := hh
  refine ⟨fun i => (A i).coeff (k+n), (Z t-Z b)*C ((A t-A b).coeff (k+n))⁻¹,fun i j => ?_⟩
  have he : C ((A i).coeff (k+n)-(A j).coeff (k+n)) * (Z t-Z b) =
      C ((A t-A b).coeff (k+n)) * (Z i-Z j) := by
    have hi := hm b t i n hn
    have hj := hm b t j n hn
    simp only [coeff_sub,map_sub] at hi hj ⊢
    linear_combination hi - hj
  rw [mul_right_comm, mul_comm (Z t-Z b),he,mul_comm _ (Z i-Z j),mul_assoc,
    ← map_mul,mul_inv_cancel₀ ht,map_one,mul_one]

variable (q : Mismatch a m s c k w H k d e δ l h v v' x y W P)
include q

theorem theta_at_one (ξ : ℚ) (b i : Fin m) :
    (Erow (fun _ => ξ) (a-k) x i-Erow (fun _ => ξ) (a-k) x b).eval 1 =
      (Arow (fun _ => ξ) x i-Arow (fun _ => ξ) x b).coeff k := by
  rw [initial_mark q,eval_add,point_eval q,zero_add,eval_mul,eval_pow,eval_X,one_pow,one_mul,
    eval_C,coeff_sub]

theorem vary (ξ : ℚ) (hv : ¬constantAt (Arow (fun _ => ξ) x) k) :
    ∃ P : T, ∀ i j, Van (k+δ) ((Arow (fun _ => ξ) x i-Arow (fun _ => ξ) x j)-
      X^k*C ((Arow (fun _ => ξ) x i).coeff k-(Arow (fun _ => ξ) x j).coeff k)*P) := by
  refine affine_mod (difference q ξ) ?_ hv
  intro b t i n hn
  have he := mapped_minor q ξ b t i (evalRingHom 1) (by simp)
    (by simp only [coe_evalRingHom,point_eval q,zero_mul]) hn
  simpa only [coe_evalRingHom,eval_C,theta_at_one q] using he

theorem earlier (ξ : ℚ) (hc : constantAt (Arow (fun _ => ξ) x) k)
    (hv : ¬∀ i j, Van (k+δ) (Arow (fun _ => ξ) x i-Arow (fun _ => ξ) x j)) :
    oneColumn (pointAt (fun _ => ξ) x k) := by
  have hh (i j : Fin m) :
      Erow (fun _ => ξ) (a-k) x i-Erow (fun _ => ξ) (a-k) x j =
        pointAt (fun _ => ξ) x k i-pointAt (fun _ => ξ) x k j := by
    rw [initial_mark q,hc i j,sub_self,map_zero,mul_zero,add_zero]
  refine affine_column (difference q ξ) ?_ hv
  intro b t i n hn
  have he := mapped_minor q ξ b t i (RingHom.id T) X_ne_zero
    (by rw [hh,hh,mul_comm]) hn
  rw [hh,hh] at he
  exact he

end StanleyM3.GeoRows
end

-- === StanleyM3.GeoRows.Sheet ===
section
/-! Recompute the contacts after rational specialization.  The common
factor of the path products has invertible constant coefficient. -/
namespace StanleyM3.GeoRows
open Polynomial Finset RTree M3 StanleyM3.Path Many
open StanleyM3.Disjoint (Series geom geom_sub geom_plug geom_zero geom_layer geom_close markAt)
open Cross (Mismatch underneath orders)
open scoped Classical
variable {a m s c k w H d e δ n : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {ξ : ℚ}
variable {i j : Fin m}

def contact (Z : Fin m → T) (i j : Fin m) := (Z i-Z j).natTrailingDegree

theorem contact_symm (Z : Fin m → T) (i j : Fin m) :
    contact Z i j=contact Z j i := by
  rw [contact,contact,← neg_sub,natTrailingDegree_neg]

theorem contact_exact {Z : Fin m → T} (hn : Z i≠Z j) :
    X^(contact Z i j) ∣ Z i-Z j ∧ (Z i-Z j).coeff (contact Z i j)≠0 :=
  ⟨X_pow_dvd_iff.mpr fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h,
    trailingCoeff_ne_zero.mpr (sub_ne_zero.mpr hn)⟩

theorem contact_small {Z R : Fin m → T} {U : T} (hu : U.coeff 0≠0)
    (hd : ∀ i, (R i).natDegree < d) (he : ∀ i, Z i=U*R i) (hn : Z i≠Z j) :
    contact Z i j < d := by
  by_contra! h
  have hm : Disjoint.Close d (U*R i) (U*R j) := by
    rw [← he,← he]
    exact Disjoint.mono_dvd (contact_exact hn).1 h
  have hh : Van d (R i-R j) := hm.cancel hu
  apply hn
  rw [he,he,sub_eq_zero.mp (hh.kill ((natDegree_sub_le ..).trans_lt (max_lt (hd i) (hd j))))]

variable (q : Mismatch a m s c k w H k d e δ l h v v' x y W P)
include q

theorem rational_point :
    ∃ ξ : ℚ, (∀ i, Arow (fun _ => ξ) x i ≠ Arow (fun _ => ξ) y i) ∧
      Function.Injective (pointAt (fun _ => ξ) x k) ∧
      ∃ i, newAt (fun _ => ξ) x y k δ i ≠ 0 := by
  let motifs (p : Fin m × Fin m) := (W p.1,W p.2)
  let bases (i) := (x i,y i)
  let tips (i) := (underneath k δ (x i),underneath k δ (y i))
  obtain ⟨ξ,hξ⟩ := pick_pairs (univ.image bases ∪ univ.image motifs ∪ univ.image tips)
  refine ⟨ξ,?_,?_,?_⟩
  · intro i
    have ho := (q.left_order i).trans (q.right_order i).symm
    rw [Arow,Arow,← sub_ne_zero,read_sub ho,sub_ne_zero]
    exact hξ (bases i) (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _))))
      ho (q.separate (q.paired.mem_left i) (q.paired.mem_right i))
  · intro i j he
    by_contra hn
    have hu : readAt (fun _ => ξ) (off (P j))≠0 := by
      intro hz
      have ht := congrArg (fun A : T => A.coeff 0) hz
      simp [readAt_coeff,off_zero] at ht
    rw [pointAt,pointAt,q.left_trunk,q.left_trunk,common_path q i j,map_mul,map_mul] at he
    exact hξ (motifs (i,j))
      (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _))))
      ((q.size i).trans (q.size j).symm) (q.inj.ne hn) (mul_left_cancel₀ hu he)
  obtain ⟨i,hi⟩ := q.wrong
  have ho := (arrival_order q (q.left_mem i)).trans (arrival_order q (q.right_mem i)).symm
  refine ⟨i,?_⟩
  rw [newAt,map_sub,read_sub ho,sub_ne_zero]
  exact hξ (tips i) (mem_union_right _ (mem_image_of_mem _ (mem_univ _))) ho hi

theorem contact_bounds (hξ : Function.Injective (pointAt (fun _ => ξ) x k)) (hn : i≠j) :
    δ ≤ contact (pointAt (fun _ => ξ) x k) i j ∧
    contact (pointAt (fun _ => ξ) x k) i j < d := by
  obtain ⟨_,_,hu,hd,he⟩ := common_factor q ξ
  refine ⟨?_,contact_small hu hd he (hξ.ne hn)⟩
  by_contra! ht
  apply (contact_exact (hξ.ne hn)).2
  have hv := (q.trunk_start hn).1.mono (q.short.trans (q.drop_bounds hn).1)
  rw [pointAt,pointAt,← map_sub]
  exact (readAt_low _ hv).at_zero ht

theorem selected (hm : 4 ≤ m) (hξ : Function.Injective (pointAt (fun _ => ξ) x k))
    (hw : ∃ i, newAt (fun _ => ξ) x y k δ i ≠ 0) :
    ∃ u, Sheet d δ u (Arow (fun _ => ξ) x) (Arow (fun _ => ξ) y)
      (Erow (fun _ => ξ) (a-k) x) (Erow (fun _ => ξ) (a-k-δ) x) (Erow (fun _ => ξ) (a-k-δ) y)
      (pointAt (fun _ => ξ) x k) (newAt (fun _ => ξ) x y k δ)
      (contact (pointAt (fun _ => ξ) x k)) := by
  let Z := pointAt (fun _ => ξ) x k
  let pairs := univ.filter fun p : Fin m × Fin m => p.1≠p.2
  have hp (i j : Fin m) : (i,j) ∈ pairs ↔ i≠j := by simp [pairs]
  obtain ⟨i,j,hn,_⟩ := q.achieved
  obtain ⟨⟨b,t⟩,hb,hmin⟩ := exists_min_image pairs (fun p => contact Z p.1 p.2)
    ⟨(i,j),(hp i j).mpr hn⟩
  have ht := (hp b t).mp hb
  have ⟨hu,hd⟩ := contact_bounds q hξ ht
  refine ⟨_,hm,q.distance,hu,hd,contact_symm _,?_,⟨b,t,ht,rfl⟩,?_,
    fun i j h => contact_exact (hξ.ne h),?_,?_,?_,common_next q _,arrival q _,
    fun i => (gap_short q ξ i).le,hw,(chart q hm).strip _ (by have := q.width;have := q.beyond;omega)⟩
  · exact fun i j h => ⟨hmin (i,j) ((hp i j).mpr h),(contact_bounds q hξ h).2⟩
  · intro i j h
    have hc := (contact_bounds q hξ h).2.trans_le q.width
    have ⟨hz,hz'⟩ := contact_exact (hξ.ne h)
    rw [initial_mark q]
    have hv : Van k (X^k*C ((Arow (fun _ => ξ) x i).coeff k-(Arow (fun _ => ξ) x j).coeff k)) :=
      dvd_mul_right _ _
    exact ⟨dvd_add hz (hv.down hc.le).dvd,by rw [coeff_add,hv.at_zero hc,add_zero];exact hz'⟩
  · exact fun i => (common_trunk (x:=x) (J:=k) _ i).trans_ne one_ne_zero
  · exact fun i j => ((raw_low q _ i j).down q.width).dvd
  exact fun i => ((diag_low q _ i).down ((Nat.add_le_add_right q.width _).trans (q.limit i))).dvd

end StanleyM3.GeoRows
end

-- === StanleyM3.GeoRows.Main ===
section
/-! The geometric input for an immediate mismatch with at least four
large branches. All rows are read at the same rational specialization. -/
namespace StanleyM3.GeoRows
open RTree Many
variable {a m s c k w H d e δ : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree}

theorem geometry (q : Cross.Mismatch a m s c k w H k d e δ l h v v' x y W P)
    (hm : 4 ≤ m) : Many.GeoInput a k d δ x y := by
  obtain ⟨ξ,ha,hz,hw⟩ := rational_point q
  obtain ⟨u,hs⟩ := selected q hm hz hw
  exact ⟨fun _ => ξ,u,_,hs,gap_short q ξ,ha,initial_mark q ξ,new_mark q ξ,
    common_factor q ξ,vary q ξ,earlier q ξ⟩

end StanleyM3.GeoRows
end

-- === StanleyM3.Many.LinearTests ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}
variable {A A' E B B' Z J : Fin m → T} {ρ : Fin m → Fin m → ℕ}
variable {Y Y' V U U' : Fin m → T} {M D R₀ : T}
open Moments

def expression (E B B' : Fin m → T) (k : ℕ) :=
  ∑ i, ((X*C (E i) + C (B i))^(k+1) - (X*C (E i) + C (B' i))^(k+1))

theorem expression_coeff (E B B' : Fin m → T) (k : ℕ) :
    (expression E B B' k).coeff k = (k+1).choose k * moments E (delta B B') k := by
  rw [expression,finsetSum_coeff,moments,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_sub,linear_coeff _ _ (by omega),linear_coeff _ _ (by omega),
    Nat.add_sub_cancel_left,pow_one,pow_one,delta]
  ring

theorem expression_test {A A' E : Fin m → T}
    (h : ∀ w a, Van n ((gap E A A' a 1).eval w)) (k : ℕ) :
    Van n (moments E (delta A A') k) := by
  have hv (a : T) : Van n ((expression E A A' k).eval a) := by
    have hh : Van n (power (line E A a 1) (k+1)-power (line E A' a 1) (k+1)) :=
      power_low fun _ _ => elem_low (fun _ _ => sampled (F:=gap E A A' a 1) (fun w => h w a) _)
    simpa only [power,line,one_mul,expression,eval_finsetSum,eval_sub,eval_pow,eval_add,eval_mul,
      eval_C,eval_X,sum_sub_distrib] using hh
  have ht := sampled hv k
  rw [expression_coeff] at ht
  exact ht.nat (Nat.choose_pos (by omega))

def times (k : ℕ) (Y : Fin m → T) (i : Fin m) := X^k * Y i

theorem extract_linear (h : ∀ w a, Van n ((gap (times c E) (times g B) (times g B') a 1).eval w))
    (k : ℕ) (hk : g+c*k+u ≤ n) : Van u (moments E (delta B B') k) := by
  have hv := (expression_test h k).down hk
  apply Van.unscale (k:=g+c*k)
  convert hv using 1
  rw [moments,moments,mul_sum,pow_add]
  refine sum_congr rfl fun i _ => ?_
  simp only [delta,times,mul_pow,← pow_mul]
  ring


theorem main_power (A A' E B B' : Fin m → T) (w z : T) :
    (gap (times c E) (times 0 A) (times 0 A') z 1).eval w =
      (-1)^m * spread A A' E B B' (-w) (X^c*z) 0 := by
  rw [gap,eval_sub,eval_rootsPoly,eval_rootsPoly,spread,pencil,pencil,mul_sub,
    show (-1:T)^m=∏ _ : Fin m,(-1:T) by simp,← prod_mul_distrib,← prod_mul_distrib]
  congr 1 <;> refine prod_congr rfl fun i _ => ?_ <;> rw [line,times,times] <;> ring

theorem new_power (E B B' : Fin m → T) (w z : T) :
    (gap (times c E) (times g B) (times g B') z 1).eval w =
      (-1)^m * spread 0 0 E B B' (-w) (X^c*z) (X^g*1) := by
  rw [gap,eval_sub,eval_rootsPoly,eval_rootsPoly,spread,pencil,pencil,mul_sub,
    show (-1:T)^m=∏ _ : Fin m,(-1:T) by simp,← prod_mul_distrib,← prod_mul_distrib]
  congr 1 <;> refine prod_congr rfl fun i _ => ?_ <;> rw [line,times,times,Pi.zero_apply] <;> ring

theorem high_marks (h : ∀ w z v : T, Van n (spread A A' E B B' w (X^c*z) (X^g*v)))
    (w z v : T) : Van n (spread 0 0 E B B' w (X^c*z) (X^g*v)) := by
  let F := rayProd A E B w (X^c*z) (X^g*v) - rayProd A' E B' w (X^c*z) (X^g*v)
  have hv : ∀ t, Van n (F.eval t) := by
    intro t
    unfold F
    rw [eval_sub,eval_ray,eval_ray,mul_left_comm t (X^c),mul_left_comm t (X^g)]
    exact h _ _ _
  simpa only [F,coeff_sub,coeff_ray,spread] using sampled hv m

end StanleyM3.Many
end

-- === StanleyM3.Many.Scene ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

/-- The two column recovery statements and the initial geometric data. -/
structure Scene (k d e u : ℕ) (A A' E B B' Z J : Fin m → T)
    (ρ : Fin m → Fin m → ℕ) : Prop extends Instant k d e u A A' E B B' Z J ρ where
  base : d≤k
  uniform : ∀ i j, Van k (A i-A' j)
  start : ∀ i, Van (k+e) (A i-A' i)
  extra : ∀ i, Van (2*k-u+1) (A i-A' i)
  firstColumn : ∀ i c n, c≤k →
    (∀ z, Van n (atLine A A' E B B' i (X^c*z) 0)) →
    ∀ w z, Van n (spread A A' E B B' w (X^c*z) 0)
  secondColumn : ∀ i c g n, c≤k → g≤k →
    (∀ z v, Van n (atLine A A' E B B' i (X^c*z) (X^g*v))) →
    ∀ w z v, Van n (spread A A' E B B' w (X^c*z) (X^g*v))

open RTree M3 StanleyM3.Path
open Cross (Mismatch heights orders underneath)
variable {s w H J δ : ℕ} {l h v v' : Multiset RTree}
variable {x y W : Fin m → RTree} {P : Fin m → List RTree} {τ : ℕ → ℚ} {t : RTree}

theorem scene {u : ℕ} {ρ : Fin m → Fin m → ℕ}
    (q : Mismatch a m s c k w H k d e δ l h v v' x y W P)
    (g : Instant k d δ u (Arow τ x) (Arow τ y) (Erow τ (a-k) x)
      (Erow τ (a-k-δ) x) (Erow τ (a-k-δ) y)
      (pointAt τ x k) (newAt τ x y k δ) ρ) :
    Scene k d δ u (Arow τ x) (Arow τ y) (Erow τ (a-k) x)
      (Erow τ (a-k-δ) x) (Erow τ (a-k-δ) y)
      (pointAt τ x k) (newAt τ x y k δ) ρ := by
  have hh := q.beyond
  have hc := chart q g.size
  have hd := q.height
  have he : e=H := (q.history.resolve_right (by have := q.positive_e;omega)).2
  have hu : H≤u := by
    obtain ⟨i,j,hij,hr⟩ := g.achieved
    have h₁ := (g.e_order _ _ hij).2
    have h₂ := readAt_low τ (q.slope_contact hij).1
    rw [map_sub] at h₂
    have := q.drop_bounds hij
    exact le_of_not_gt (fun h => h₁ (h₂.at_zero (by omega)))
  refine ⟨g,q.width,raw_low q τ,fun i => (diag_low q τ i).down (q.limit i),
    fun i => (diag_low q τ i).down (by have := q.sharp_order i;have := g.size;have := q.limit i;have := q.distance;omega),
    fun i c n h => hc.one τ i (by omega),fun i c g n h h' => hc.two τ i (by omega) (by omega)⟩

end StanleyM3.Many
end

-- === StanleyM3.Many.Network ===
section
namespace StanleyM3.Many
open Polynomial Finset
open scoped Classical
variable {m n k a b c d e f r h u g : ℕ}
variable {i j l : Fin m}

structure Network (k d e u w W : ℕ) (A A' E B B' Z J : Fin m → T)
    (ρ : Fin m → Fin m → ℕ) : Prop extends Scene k d e u A A' E B B' Z J ρ where
  regularD : Tests E (delta A A') w 1 1
  regularV : Tests E (delta B B') W 1 1
  headD : edge E (delta A A') w 1 ≠ 0
  headV : edge E (delta B B') W 1 ≠ 0

def Tracks (A E : Fin m → T) (k e u : ℕ) : Prop :=
  ∀ b : Fin m, ∃ (α : ℚ) (F : T), α≠0 ∧ F.coeff 0=1 ∧
    (∀ i, (A i).coeff k-(A b).coeff k=α*(E i-E b).coeff u) ∧
    ∀ i, Van (u+e) ((E i-E b) - X^u*C ((E i-E b).coeff u)*F)

end StanleyM3.Many
end

-- === StanleyM3.GeoRows.RigidTests ===
section
/-! Translation, reduction modulo the node polynomial, and rescaling
of the moment tests at an initial contact. -/
namespace StanleyM3.GeoRows.Rigidity
open Polynomial Finset Many
open scoped Classical
variable {m k d e u w W s r n : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {L x V D : Fin m → T} {b i j : Fin m}
variable {P Q U F H : T} {γ : Fin m → ℚ}

open Moments (rootsPoly rootsPoly_at rootsPoly_degree)

theorem poly_low {R : T[X]} (h : ∀ r≤R.natDegree, Van n (moments x D r)) :
    Van n (∑ i,D i*R.eval (x i)) := by
  simp only [eval_eq_sum_range,mul_sum]
  rw [sum_comm]
  apply Van.sum
  intro r hr
  have hv := (h r (Nat.le_of_lt_succ (mem_range.mp hr))).left (R.coeff r)
  rw [moments,mul_sum] at hv
  simp only [mul_left_comm (R.coeff r)] at hv
  exact hv

theorem extend_low (hm : 0<m) (h : ∀ r<m, Van n (moments x D r)) (r : ℕ) :
    Van n (moments x D r) := by
  let R := X^r %ₘ rootsPoly x
  have hd : R.natDegree<m := by
    have hm₁ : rootsPoly x≠1 := by
      intro he
      have := rootsPoly_degree x
      rw [he,natDegree_one] at this
      omega
    exact (natDegree_modByMonic_lt _ (show (rootsPoly x).Monic from Lagrange.nodal_monic ..)
      hm₁).trans_eq (rootsPoly_degree x)
  have he (i) : R.eval (x i)=(x i)^r := by
    rw [show R=X^r %ₘ rootsPoly x from rfl,modByMonic_eq_sub_mul_div,Polynomial.eval_sub,
      eval_mul,rootsPoly_at,zero_mul,sub_zero,eval_pow,eval_X]
  simpa only [he,moments] using poly_low (R:=R) (fun j hj => h j (hj.trans_lt hd))

theorem shifted (a : T) (h : ∀ j≤r, Van n (moments x D j)) :
    Van n (moments (fun i => x i-a) D r) := by
  have hv := poly_low (R:=(X-C a)^r) (x:=x) (D:=D) (n:=n)
    (fun j hj => h j (by rwa [natDegree_pow,natDegree_X_sub_C,mul_one] at hj))
  simpa only [moments,eval_pow,Polynomial.eval_sub,eval_X,eval_C] using hv

theorem shifted_test (ht : Tests E V n 1 1) (b : Fin m) :
    Tests (fun i => E i-E b) V n 1 1 :=
  ⟨fun _ => shifted _ fun j _ => ht.all j,fun _ hr => shifted _ fun j hj => ht.low j (by omega)⟩

theorem shifted_edge (ht : Tests E V n 1 1) (he : edge E V n 1≠0) (b : Fin m) :
    edge (fun i => E i-E b) V n 1≠0 := by
  rw [← ((shifted_test ht b).node (by decide) b).coeff,den]
  simp only [sub_sub_sub_cancel_right]
  exact (ht.node (by decide) b).coeff.trans_ne he

theorem rescale (h : ∀ i,L i=X^u*x i) (D : Fin m → T) (r : ℕ) :
    moments L D r=X^(r*u)*moments x D r := by
  rw [moments,moments,mul_sum]
  exact sum_congr rfl fun i _ => by rw [h,mul_pow,← pow_mul,Nat.mul_comm u];ring

theorem size_lower (h : ∀ i,Van u (L i)) (hv : ∀ i,Van s (V i))
    (he : edge L V W 1≠0) : s+(m-1)*u ≤ W := by
  have hh : Van (s+(m-1)*u) (moments L V (m-1)) := by
    apply Van.sum
    intro i _
    apply (hv i).mul
    rw [Van,Nat.mul_comm, pow_mul]
    exact pow_dvd_pow_of_dvd (h i).dvd _
  exact le_of_not_gt fun h => he (hh.at_zero h)

theorem reduced_test (hm : 0<m) (hs : s+(m-1)*u=W)
    (ht : Tests L V W 1 1) (he : edge L V W 1≠0) (h : ∀ i,L i=X^u*x i) :
    Tests x V s 1 1 ∧ edge x V s 1≠0 := by
  have hv := (ht.all (m-1)).term
  have hh := hv.coeff.trans_ne he
  rw [rescale h] at hv hh
  rw [← hs,Nat.add_comm s] at hv hh
  have he' : edge x V s 1≠0 := hv.unscale.coeff.trans_ne hh
  have hl (r : ℕ) (hr : r+1<m) : Van (s+1) (moments x V r) := by
    have hb := Nat.mul_le_mul_right u (show r≤m-1 by omega)
    have h₀ := (ht.low r hr).down (by omega : r*u+(s+1) ≤ W+1)
    rw [rescale h] at h₀
    exact h₀.unscale
  refine ⟨⟨extend_low hm ?_,hl⟩,he'⟩
  intro r hr
  by_cases hr' : r+1<m
  · exact (hl _ hr').down (Nat.le_succ _)
  rw [show r=m-1 by omega]
  exact hv.unscale.low

end StanleyM3.GeoRows.Rigidity
end

-- === StanleyM3.GeoRows.RigidBase ===
section
/-! A nonzero last moment excludes a triangular recurrence starting
at zero.  Uniform contacts also recover the order of each weight
from its nodal product. -/
namespace StanleyM3.GeoRows.Rigidity
open Polynomial Finset Many
open scoped Classical
variable {m k d e u w W s r n : ℕ} {A A' E B B' Z J : Fin m → T}
variable {ρ : Fin m → Fin m → ℕ} {L x V D : Fin m → T} {b i j : Fin m}
variable {P Q U F H : T} {γ : Fin m → ℚ}


theorem triangle (hm : 0<m) (ht : Tests L V W 1 1) (he : edge L V W 1≠0)
    (hf : F.coeff 0≠0) (hh : H.coeff 0≠0) (hj : ∑ i,J i=0)
    (h : ∀ r<m, Van (W+1) (F*moments L V r-U*moments L J r-H*moments L J (r+1))) :
    False := by
  have low (r : ℕ) (hr : r<m) : Van (W+1) (moments L J r) := by
    induction r with
    | zero => simp only [moments,pow_zero,mul_one,hj];exact .zero _
    | succ r ih =>
      have hl := (((ht.low _ hr).left F).sub ((ih (by omega)).left U)).sub (h r (by omega))
      rw [sub_sub_cancel] at hl
      exact hl.cancel_unit hh
  have hl := (h (m-1) (by omega)).add ((extend_low hm low (m-1+1)).left H)
  rw [sub_add_cancel] at hl
  have ht' := hl.add ((low (m-1) (by omega)).left U)
  rw [sub_add_cancel] at ht'
  exact he ((ht'.cancel_unit hf).at_zero (Nat.lt_succ_self _))

theorem individual (ht : Tests L V W 1 1) (hx : ∀ i,L i=X^u*x i)
    (hi : Function.Injective (value x)) (hs : s+(m-1)*u ≤ W) (i : Fin m) :
    Van s (V i) := by
  have hf (j) : Term u (L i-L j) (value x i-value x j) := by
    have he := (Term.zero (x i-x j)).scale u
    rw [add_zero,coeff_sub] at he
    rw [hx,hx,← mul_sub];exact he
  have hp := Term.prod (S:=univ.erase i) (k:=fun _ => u) (f:=fun j => L i-L j)
    (b:=fun j => value x i-value x j) (fun j _ => hf j)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,smul_eq_mul] at hp
  apply hp.cancel (prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr
    (hi.ne (mem_erase.mp hj).1.symm))
  rw [add_comm,mul_comm _ (V i)]
  exact (ht.node (by decide) i).low.down hs

def offset (E : Fin m → T) (b : Fin m) (i : Fin m) := E i-E b
def charge (A A' : Fin m → T) (k e : ℕ) (i : Fin m) := (A i-A' i).coeff (k+e)

variable (q : Network k d e u w W A A' E B B' Z J ρ)
include q

theorem floorE (b i : Fin m) : Van u (offset E b i) := by
  by_cases hi : i=b
  · rw [offset,hi,sub_self];exact Van.zero _
  exact (show Van (ρ i b) (E i-E b) from (q.e_order i b hi).1).down (q.between i b hi).1

theorem floorZ (b i : Fin m) : Van e (Z i-Z b) := by
  by_cases hi : i=b
  · rw [hi,sub_self];exact Van.zero _
  exact (show Van (ρ i b) (Z i-Z b) from (q.z_order i b hi).1).down
    (q.low.trans (q.between i b hi).1)

theorem total_bound : (m-1)*u ≤ W := by
  obtain ⟨i,_,_⟩ := q.achieved
  simpa only [zero_add] using size_lower (floorE q i) (fun _ => Van.bottom _)
    (shifted_edge q.regularV q.headV i)

theorem size_weak : e ≤ W := by
  have hb := Nat.mul_le_mul_right u (by have := q.size;omega : 1≤m-1)
  rw [one_mul] at hb
  exact q.low.trans (hb.trans (total_bound q))

theorem initial_sum : ∑ i,J i=0 := by
  obtain ⟨b,_,_⟩ := q.achieved
  have hz : Van e (∑ i,delta B B' i) := by
    simpa only [moments,pow_zero,mul_one] using (q.regularV.all 0).down (size_weak q)
  have hh : Van e ((∑ i,delta B B' i)-Z b*∑ i,J i) := by
    rw [mul_sum]
    apply Van.equal
    intro i _
    have hv := ((floorZ q b i).right (J i)).add
      (((Van.bottom (C (charge A A' k e i))).scale (k+e)).down (by omega : e≤k+e+0))
    rw [delta,q.newmark,← sub_add_eq_add_sub,← sub_mul]
    exact hv
  have hv := hz.sub hh
  rw [sub_sub_cancel] at hv
  apply (hv.cancel_unit (q.z_unit b)).kill
  exact (natDegree_sum_le_of_forall_le _ _ (fun i _ => Nat.le_sub_one_of_lt (q.proper i))).trans_lt
    (by have := q.pos;omega)

theorem cost_upper (b : Fin m) (hx : ∀ i,offset E b i=X^u*x i)
    (hi : Function.Injective (value x)) : W<e+(m-1)*u := by
  by_contra! h
  obtain ⟨i,hi'⟩ := q.wrong
  have hv := individual (shifted_test q.regularV b) hx hi h i
  rw [delta,q.newmark] at hv
  have ht := hv.sub (((Van.bottom (C ((A i-A' i).coeff (k+e)))).scale (k+e)).down
    (by omega : e≤k+e+0))
  rw [add_sub_cancel_right] at ht
  exact hi' ((ht.cancel_unit (q.z_unit i)).kill (q.proper i))

end StanleyM3.GeoRows.Rigidity
end

end
