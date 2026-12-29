import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M18
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M19

noncomputable section

-- === StanleyM3.Cross.Start ===
section
/-! A first failure with varying upper trees and a type shared by opposite rows. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

def kind (k : ℕ) (x : RTree) := upper x k

def tag (k : ℕ) (x : RTree) := layer x.P k

def contact (k : ℕ) (x y : RTree) := rho (kind k x) (kind k y)

def gamma (k i : ℕ) (x : RTree) := layer (kind k x).P i

/-- The usual costs with two free variables. The dummy index zero is
assigned cost one so the free-cost bookkeeping applies literally. -/
def rate (a k i : ℕ) := if i = a ∨ i = a-k then 0 else max 1 i

def line (a k : ℕ) := scaled (cost (rate a k))

structure Mixed (a m s c k : ℕ) (l h u v : Multiset RTree) : Prop
    extends Comparison a m s c l h u v where
  failure : Failure a (l+h) k
  table : Table (l+h) a
  varying : ¬Common (l+h) (fun x => code x k)
  shared : ∃ x ∈ l, ∃ y ∈ h, code x k = code y k

variable (q : Mixed a m s c k l h u v)
include q

theorem Mixed.swap : Mixed a m s c k h l v u := by
  obtain ⟨x,hx,y,hy,he⟩ := q.shared
  exact ⟨q.toComparison.swap, by rw [add_comm]; exact q.failure,
    by rw [add_comm]; exact q.table, by rw [add_comm]; exact q.varying, y,hy,x,hx,he.symm⟩

theorem Mixed.positive : 0 < k := q.failure.positive

theorem Mixed.half : 2*k < a := q.failure.half

theorem Mixed.narrow : m*k < a := (q.room q.failure.pref).1.trans_lt q.gap_lt

theorem Mixed.below (he : u ≠ v) : s < a-k := by
  have hm := q.failure.before.marks
  rw [Nat.sub_add_cancel q.positive] at hm
  exact q.active he q.positive q.failure.pref hm

theorem Mixed.present (hx : x ∈ l+h) : Present x k := by
  by_contra hn
  have he (y) (hy : y ∈ l+h) : ¬Present y k := by
    rw [show Present y k = Present x k from q.table.present q.maximal q.half y hy x hx]
    exact hn
  apply q.varying
  intro y hy z hz
  simp [Path.code,he y hy,he z hz]

theorem Mixed.one (hx : x ∈ l+h) : number x (a-k) = 1 := by
  have he := indicator x q.positive (q.half.le.trans_eq (q.maximal x hx).symm)
  rwa [q.maximal x hx,ite_eq_left (q.present hx)] at he

theorem Mixed.kind_order (hx : x ∈ l+h) : (kind k x).order = k :=
  (q.present hx).upper_order q.positive

theorem Mixed.kind_shared : ∃ x ∈ l, ∃ y ∈ h, kind k x = kind k y := by
  obtain ⟨x,hx,y,hy,he⟩ := q.shared
  exact ⟨x,hx,y,hy,(code_eq_iff.mp he).2 (q.present (Multiset.mem_add.mpr (.inl hx)))⟩

theorem Mixed.kind_varying : ¬Common (l+h) (kind k) := by
  intro he
  apply q.varying
  intro x hx y hy
  exact code_eq_iff.mpr ⟨iff_of_true (q.present hx) (q.present hy),fun _ => he x hx y hy⟩

theorem Mixed.slope_sub (hx : x ∈ l+h) (hy : y ∈ l+h) :
    slope (a-k) y - slope (a-k) x =
      tag k y - tag k x + ((kind k y).Q - (kind k x).Q) := by
  have hs := q.failure.before.upper.same hy hx ((q.maximal y hy).trans (q.maximal x hx).symm)
  have he := hs.first_eq q.positive (q.half.trans_eq (q.maximal y hy).symm)
    (fun i hi => q.failure.pref i hi y hy x hx)
  rw [E_eq (q.maximal y hy),E_eq (q.maximal x hx),extra,extra,
      ite_eq_left (q.present hy),ite_eq_left (q.present hx)] at he
  exact he

theorem Mixed.free : Free a k (rate a k) := by
  refine ⟨q.positive,q.half,by simp [rate],by simp [rate],fun i h₁ h₂ => ?_⟩
  simp [rate,h₁,h₂]

theorem Mixed.account : ∃ w, Book a m s k l h u v (rate a k) w 1 0 := by
  obtain ⟨x,hx⟩ := q.exists_left
  obtain ⟨w,ε,η,b⟩ := q.book q.free (fun y hy z hz => (q.one hy).trans (q.one hz).symm)
  have he : ε = 1 := (b.counts x (by simp [hx])).symm.trans (q.one (by simp [hx]))
  have hn : η = 0 := by
    by_contra h
    exact (q.below (b.extra h).1).not_ge (b.extra h).2
  exact ⟨w,by rwa [he,hn] at b⟩

theorem Mixed.rows (b : Book a m s k l h u v (rate a k) w 1 0) :
    Rows (line a k) l h w ∧ Rows (line a k) h l w :=
  HighCol.book_rows q.toPair b

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Cost ===
section
/-! Returning a positive cost to the second mark, on an affine row. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

open HFT (cut cut_p)

def price (a k e i : ℕ) := if i=a then 0 else if i=a-k then e else i

theorem price_top (a k e : ℕ) : price a k e a = 0 := by simp [price]

theorem price_last (ha : 0 < a) (hk : 0 < k) (e : ℕ) : price a k e (a-k) = e := by
  simp [price,show a-k ≠ a by omega]

theorem price_le (he : e ≤ a-k) (i : ℕ) : price a k e i ≤ i := by
  unfold price
  split_ifs <;> omega

theorem cut_tail (hx : x.order = a) : cut a (tailQ x) = tailQ x := by
  have hp := x.order_pos
  rw [tailQ,map_sub,Q_eq,map_add,HFT.cut_P x hx.le,U,
    HFT.cut_complete (HFT.cut_P x hx.le) hx.le,cut_p hp hx.le]

theorem rate_price (hf : cut a F = F) (k : ℕ) :
    cost (rate a k) F = cost (price a k 0) F := by
  have he : (cost (rate a k)).comp (cut a) = (cost (price a k 0)).comp (cut a) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    by_cases hi : 1 ≤ i ∧ i ≤ a
    · rw [show cut a (MvPolynomial.X i) = cut a (p i) from rfl, cut_p hi.1 hi.2, cost_p, cost_p]
      simp only [rate, price, max_eq_right hi.1]
      split_ifs <;> simp_all
    rw [show cut a (MvPolynomial.X i) = 0 by simp [cut, hi], map_zero, map_zero]
  simpa only [AlgHom.comp_apply, hf] using DFunLike.congr_fun he F

theorem cost_same {d d' : ℕ → ℕ} (hh : ∀ i, d i ≠ d' i → pderiv i F = 0) :
    cost d F = cost d' F := by
  rw [cost,cost,MvPolynomial.aeval_eq_eval₂Hom,MvPolynomial.aeval_eq_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr' rfl _ rfl
  intro i hi _
  rw [show d i = d' i by by_contra hn; exact avoids (hh i hn) hi]

theorem price_inactive (ht : pderiv a F = 0) (hz : pderiv (a-k) F = 0) (e : ℕ) :
    cost (price a k e) F = wt F := by
  change cost _ F = cost id F
  apply cost_same
  intro i hi
  by_cases hx : i=a
  · rwa [hx]
  by_cases hy : i=a-k
  · rwa [hy]
  exact (hi (by simp [price,hx,hy])).elim

def body (a k : ℕ) (x : RTree) : R := tailQ x - p (a-k)*slope (a-k) x

theorem independent (hx : x.order = a) (hp : 0 < k) (hk : 2*k < a) :
    pderiv a (body a k x) = 0 ∧ pderiv (a-k) (body a k x) = 0 := by
  have ho : a-k < a := by omega
  have hb : (wt (slope (a-k) x)).natDegree ≤ k := (slope_bound hx _).trans (by omega)
  constructor
  · rw [body,map_sub,pderiv_mul,p,pderiv_X_of_ne ho.ne,
      Connected.pderiv_of_degree (hb.trans_lt (show k < a by omega)),
      zero_mul,mul_zero,zero_add,sub_zero,tailQ,map_sub,hx,top_deriv hx,p,pderiv_X_self,sub_self]
  rw [body,map_sub,pderiv_mul,p,pderiv_X_self,slope_const hx (by omega),
    mul_zero,one_mul,add_zero,slope_tail hx ho,sub_self]

theorem line_price (hx : x.order = a) (hp : 0 < k) (hk : 2*k < a) (e : ℕ) :
    cost (price a k e) (tailQ x) =
      wt (body a k x) + C (p (a-k))*X^e*wt (slope (a-k) x) := by
  obtain ⟨h₁,h₂⟩ := independent hx hp hk
  have hb : (wt (slope (a-k) x)).natDegree ≤ k := (slope_bound hx _).trans (by omega)
  have hs := Pairing.cost_fixed (c := price a k e) (fun i (hi : i ≤ k) => by
    simp [price,show i ≠ a by omega,show i ≠ a-k by omega]) hb
  rw [← price_inactive h₁ h₂ e,← hs,body,map_sub,map_mul,cost_p,
    price_last (by omega) hp,sub_add_cancel]

theorem line_eq (hx : x.order = a) (hp : 0 < k) (hk : 2*k < a) :
    line a k x = wt (body a k x) + C (p (a-k))*wt (slope (a-k) x) := by
  rw [line,scaled,rate_price (cut_tail hx),line_price hx hp hk,pow_zero,mul_one]

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Difference ===
section
/-! Contact order between upper trees and the three leading forms in a row. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

theorem gamma_pd (k : ℕ) (hi : i < r) (x : RTree) : pderiv r (gamma k i x) = 0 := by
  rw [gamma,Connected.pderiv_layer,ite_eq_right hi.not_ge]

theorem tag_pd (hk : k < r) (x : RTree) : pderiv r (tag k x) = 0 := by
  rw [tag,Connected.pderiv_layer,ite_eq_right hk.not_ge]

theorem contact_symm (k : ℕ) (x y : RTree) : contact k x y = contact k y x := by
  rw [contact,contact,rho,rho,← neg_sub (kind k y).P,first,first,map_neg,natTrailingDegree_neg]

theorem contact_pos (hn : kind k y ≠ kind k x) : 0 < contact k x y := by
  have h₀ : Agree 1 ((kind k y).P - (kind k x).P) 0 := by
    apply agree_sub.mpr
    intro i hi
    rw [show i=0 by omega,P_zero,P_zero]
  exact h₀.le_first (sub_ne_zero.mpr (fun e => hn (P_injective e)))

theorem gamma_start (hn : kind k y ≠ kind k x) :
    Starts (contact k x y) ((kind k y).P - (kind k x).P) :=
  starts (sub_ne_zero.mpr (fun e => hn (P_injective e)))

theorem gamma_ne (hn : kind k y ≠ kind k x) :
    gamma k (contact k x y) y - gamma k (contact k x y) x ≠ 0 := by
  simpa only [gamma,layer_sub] using (gamma_start hn).2

theorem body_low (hx : x.order = a) (hi : i < a-k) :
    layer (body a k x) i = layer x.P i := by
  rw [body,layer_sub,mul_comm,layer_mul_p,ite_eq_right hi.not_ge,sub_zero]
  exact tail_prefix hx _ (by omega)

theorem with_C (hp : 0 < k) (hk : 2*k < a) (hx : x.order = a) (hy : y.order = a) :
    line a k y - line a k x = wt (tailQ y - tailQ x) +
      (C (p (a-k)) - C (p (a-k))*X^(a-k))*wt (slope (a-k) y - slope (a-k) x) := by
  rw [line_eq hx hp hk,line_eq hy hp hk,body,body]
  simp only [map_sub,map_mul,wt_p]
  ring

variable (q : Mixed a m s c k l h u v)
include q

theorem Mixed.contact_lt (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : kind k y ≠ kind k x) :
    contact k x y < k :=
  rho_lt (q.kind_order hx) (q.kind_order hy) hn.symm

theorem Mixed.slope_layer (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i < k) :
    layer (slope (a-k) y - slope (a-k) x) i = gamma k i y - gamma k i x := by
  have hy' := truncate_Q (kind k y)
  have hx' := truncate_Q (kind k x)
  rw [q.kind_order hy] at hy'
  rw [q.kind_order hx] at hx'
  rw [q.slope_sub hx hy,Connected.layer_add,layer_sub,tag,tag,
    upper_low y hi,upper_low x hi,sub_self,zero_add,layer_sub,hy' _ hi,hx' _ hi]
  rfl

theorem Mixed.coeff_low (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i < k) :
    (line a k y-line a k x).coeff i = p (a-k)*(gamma k i y-gamma k i x) := by
  have hl : i < a-k := by have := q.half; omega
  rw [line_eq (q.maximal x hx) q.positive q.half,line_eq (q.maximal y hy) q.positive q.half,
    coeff_sub,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,← q.slope_layer hx hy hi,
    layer_sub]
  change layer _ _ + _ - (layer _ _ + _) = _
  rw [body_low (q.maximal y hy) hl,body_low (q.maximal x hx) hl,
    show layer y.P i = layer x.P i from q.failure.pref i hi y hy x hx]
  simp [layer,mul_sub]

theorem Mixed.outside (hx : x ∈ l+h) (hy : y ∈ l+h) (hn : kind k y ≠ kind k x) :
    At (line a k y-line a k x) (contact k x y)
      (p (a-k)*(gamma k (contact k x y) y - gamma k (contact k x y) x)) := by
  have hi := q.contact_lt hx hy hn
  refine ⟨X_pow_dvd_iff.mpr (fun i hi' => ?_),q.coeff_low hx hy hi⟩
  rw [q.coeff_low hx hy (hi'.trans hi),gamma,gamma,← layer_sub,
    agree_zero.mp (gamma_start hn).1 i hi',mul_zero]

theorem Mixed.inside (hx : x ∈ l+h) (hy : y ∈ l+h) (he : kind k y = kind k x) :
    At (line a k y-line a k x) k ((1+p (a-k))*(tag k y-tag k x)) := by
  refine ⟨X_pow_dvd_iff.mpr (fun i hi => ?_),?_⟩
  · rw [q.coeff_low hx hy hi,gamma,gamma,he,sub_self,mul_zero]
  have hl : k < a-k := by have := q.half; omega
  have hs : slope (a-k) y - slope (a-k) x = tag k y-tag k x := by
    rw [q.slope_sub hx hy,he,sub_self,add_zero]
  rw [line_eq (q.maximal x hx) q.positive q.half,line_eq (q.maximal y hy) q.positive q.half, add_sub_add_comm,← mul_sub,← map_sub wt (slope (a-k) y),hs,coeff_add,coeff_sub,coeff_C_mul,map_sub,
    tag,tag,layer_pure,layer_pure,coeff_sub,coeff_C_mul_X_pow,coeff_C_mul_X_pow,
    ite_eq_left rfl,ite_eq_left rfl]
  change layer _ _ - layer _ _ + _ = _
  rw [body_low (q.maximal y hy) hl,body_low (q.maximal x hx) hl,add_mul,one_mul]

theorem Mixed.equal_tag (hx : x ∈ l+h) (hy : y ∈ l+h) (he : kind k y = kind k x)
    (ht : tag k y = tag k x) :
    line a k y-line a k x = wt (tailQ y - tailQ x) := by
  rw [with_C q.positive q.half (q.maximal x hx) (q.maximal y hy),
    q.slope_sub hx hy,he,ht,sub_self,sub_self,add_zero,map_zero,mul_zero,add_zero]

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Factors ===
section
/-! Removing powers of the two linear factors from a cross row. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

theorem zp (r : ℕ) : Prime (p r) := MvPolynomial.prime_X

theorem op (r : ℕ) : Prime (1+p r) :=
  HighCol.linear_prime (r := r) (by rw [map_add,MvPolynomial.pderiv_one,p,pderiv_X_self,zero_add])

theorem not_dvd_z (hf : pderiv r F = 0) (hn : F ≠ 0) : ¬p r ∣ F := by
  intro h
  have e := HighCol.linear_factor (show pderiv r (p r) = 1 from pderiv_X_self _)
    (show pderiv r (pderiv r F) = 0 by rw [hf,map_zero]) h
  exact hn (by simpa only [hf,mul_zero] using e)

theorem not_dvd_o (hf : pderiv r F = 0) (hn : F ≠ 0) : ¬1+p r ∣ F := by
  intro h
  have e := HighCol.linear_factor (show pderiv r (1+p r) = 1 by
    rw [map_add,MvPolynomial.pderiv_one,p,pderiv_X_self,zero_add])
    (show pderiv r (pderiv r F) = 0 by rw [hf,map_zero]) h
  exact hn (by simpa only [hf,mul_zero] using e)

theorem z_not_o (r : ℕ) : ¬p r ∣ 1+p r :=
  fun h => (zp r).not_dvd_one ((dvd_add_left (dvd_refl _)).mp h)

theorem o_not_z (r : ℕ) : ¬1+p r ∣ p r :=
  fun h => (op r).not_dvd_one ((dvd_add_left h).mp (dvd_refl _))

def rank (k : ℕ) (x y : RTree) : ℕ :=
  if kind k y = kind k x then rho x y else contact k x y

def principal (k : ℕ) (x y : RTree) : R :=
  if kind k y = kind k x then layer (tailQ y-tailQ x) (rho x y)
  else gamma k (contact k x y) y - gamma k (contact k x y) x

def multiplier (a k : ℕ) (x y : RTree) : R :=
  if kind k y = kind k x then
    if tag k y = tag k x then 1 else 1+p (a-k)
  else p (a-k)

theorem multiplier_ne (a k : ℕ) (x y : RTree) : multiplier a k x y ≠ 0 := by
  unfold multiplier
  split_ifs
  · exact one_ne_zero
  · exact (op _).ne_zero
  exact (zp _).ne_zero

theorem rank_le (hp : k ≤ rho x y) (hc : kind k y ≠ kind k x → contact k x y < k) :
    rank k x y ≤ rho x y := by
  unfold rank
  split
  · exact le_rfl
  next h => exact (hc h).le.trans hp

variable (q : Mixed a m s c k l h u v)
include q

theorem Mixed.tag_diff (hx : x ∈ l) (hy : y ∈ h) (hn : tag k y ≠ tag k x) :
    rho x y = k := by
  refine le_antisymm ?_ (q.row_min hx hy q.failure.pref)
  by_contra! hf
  have hs := starts (sub_ne_zero.mpr (show y.P ≠ x.P from fun e =>
    q.separate hx hy (P_injective e.symm)))
  exact hn (agree_sub.mp hs.1 k hf)

theorem Mixed.principal_tag (hx : x ∈ l) (hy : y ∈ h) (he : kind k y = kind k x)
    (hn : tag k y ≠ tag k x) : principal k x y = tag k y-tag k x := by
  have hk : k < a := by have := q.half; omega
  rw [principal,ite_eq_left he,q.tag_diff hx hy hn,layer_sub,
    tail_prefix (q.right y hy) k hk,tail_prefix (q.left x hx) k hk]
  rfl

theorem Mixed.factor (hx : x ∈ l) (hy : y ∈ h) :
    At (line a k y-line a k x) (rank k x y) (multiplier a k x y * principal k x y) := by
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  by_cases he : kind k y = kind k x
  · by_cases ht : tag k y = tag k x
    · rw [q.equal_tag hx' hy' he ht,rank,multiplier,principal,
        ite_eq_left he,ite_eq_left he,ite_eq_left he,ite_eq_left ht,one_mul]
      exact ⟨agree_iff.mp (agree_sub.mp
        (rho_start (q.left x hx) (q.right y hy) (q.separate hx hy)).1),rfl⟩
    rw [q.principal_tag hx hy he ht,rank,multiplier,ite_eq_left he,ite_eq_left he,
      ite_eq_right ht,q.tag_diff hx hy ht]
    exact q.inside hx' hy' he
  rw [rank,principal,multiplier,ite_eq_right he,ite_eq_right he,ite_eq_right he]
  exact q.outside hx' hy' he

theorem Mixed.principal_ne (hx : x ∈ l) (hy : y ∈ h) : principal k x y ≠ 0 := by
  unfold principal
  split
  · exact (rho_start (q.left x hx) (q.right y hy) (q.separate hx hy)).2
  next hn => exact gamma_ne hn

theorem Mixed.trail (hx : x ∈ l) (hy : y ∈ h) :
    (line a k y-line a k x).trailingCoeff = multiplier a k x y * principal k x y :=
  (q.factor hx hy).trail (mul_ne_zero (multiplier_ne a k x y) (q.principal_ne hx hy))

theorem Mixed.principal_pd (hx : x ∈ l) (hy : y ∈ h) : pderiv (a-k) (principal k x y) = 0 := by
  have hk : k < a-k := by have := q.half; omega
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  by_cases he : kind k y = kind k x
  · by_cases ht : tag k y = tag k x
    · have hm : a-k < a := by have := q.positive; have := q.half; omega
      have hs : pderiv (a-k) (tailQ y-tailQ x) = 0 := by
        rw [map_sub,slope_tail (q.right y hy) hm,slope_tail (q.left x hx) hm,
          q.slope_sub hx' hy',he,ht,sub_self,sub_self,add_zero]
      rw [principal,ite_eq_left he,Connected.pderiv_layer,hs]
      simp [layer]
    rw [q.principal_tag hx hy he ht,map_sub,tag_pd hk,tag_pd hk,sub_self]
  have hl := (q.contact_lt hx' hy' he).trans hk
  rw [principal,ite_eq_right he,map_sub,gamma_pd _ hl,gamma_pd _ hl,sub_self]

theorem Mixed.regular (hx : x ∈ l) (hy : y ∈ h) (he : kind k y = kind k x) :
    ¬p (a-k) ∣ (line a k y-line a k x).trailingCoeff := by
  rw [q.trail hx hy,(zp _).dvd_mul,multiplier,ite_eq_left he]
  refine not_or.mpr ⟨?_,not_dvd_z (q.principal_pd hx hy) (q.principal_ne hx hy)⟩
  split
  · exact (zp _).not_dvd_one
  exact z_not_o _

theorem Mixed.tag_divides (hx : x ∈ l) (hy : y ∈ h) :
    1+p (a-k) ∣ (line a k y-line a k x).trailingCoeff ↔
      kind k y = kind k x ∧ tag k y ≠ tag k x := by
  rw [q.trail hx hy,(op _).dvd_mul,
    or_iff_left (not_dvd_o (q.principal_pd hx hy) (q.principal_ne hx hy)),multiplier]
  split_ifs <;> simp_all only [ne_eq,not_true_eq_false,
    and_false,and_self,not_false_eq_true, (op _).not_dvd_one, o_not_z,
    false_and, dvd_refl]

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Counts ===
section
/-! Every row has the same number of opposite occurrences of its own upper type. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

theorem power_le (hp : Prime A) (hn : ¬A ∣ F) (he : A^i * F = A^j * G) : j ≤ i := by
  by_contra! hij
  have hd : A^(i+1) ∣ A^i * F := he.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow _ hij) G
  rw [pow_succ] at hd
  exact hn ((mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hd)

theorem power_eq (hp : Prime A) (hf : ¬A ∣ F) (hg : ¬A ∣ G) (he : A^i * F = A^j * G) :
    i = j := le_antisymm (power_le hp hg he.symm) (power_le hp hf he)

variable (q : Mixed a m s c k l h u v)
include q

theorem Mixed.z_power (hx : x ∈ l) (ht : t ⊆ h) :
    ∃ F : R, ¬p (a-k) ∣ F ∧ (cross (line a k) t x).trailingCoeff *
      p (a-k)^((t.map (kind k)).count (kind k x)) = p (a-k)^t.card * F := by
  induction t using Multiset.induction_on with
  | empty =>
    refine ⟨1,(zp _).not_dvd_one,?_⟩
    simp [cross,trailingCoeff_eq_coeff_zero (show (1:R[X]).coeff 0 ≠ 0 by simp)]
  | @cons y t ih =>
    obtain ⟨F,hF,hE⟩ := ih (fun _ hu => ht (Multiset.mem_cons_of_mem hu))
    have hy := ht (Multiset.mem_cons_self ..)
    rw [HighCol.cross_cons,trailingCoeff_mul,Multiset.map_cons,Multiset.count_cons,
      Multiset.card_cons,pow_add,pow_succ]
    by_cases he : kind k y = kind k x
    · refine ⟨(line a k y-line a k x).trailingCoeff*F,
        fun hd => ((zp _).dvd_mul.mp hd).elim (q.regular hx hy he) hF,?_⟩
      rw [he,ite_eq_left rfl,pow_one]
      linear_combination p (a-k)*(line a k y-line a k x).trailingCoeff * hE
    refine ⟨principal k x y*F,fun hd => ((zp _).dvd_mul.mp hd).elim
      (not_dvd_z (q.principal_pd hx hy) (q.principal_ne hx hy)) hF,?_⟩
    rw [ite_eq_right (Ne.symm he),pow_zero,mul_one,q.trail hx hy,multiplier,ite_eq_right he]
    linear_combination p (a-k)*principal k x y * hE

theorem Mixed.same_count (qr : Rows (line a k) l h w) (hx : x ∈ l) (hz : z ∈ l) :
    (h.map (kind k)).count (kind k x) = (h.map (kind k)).count (kind k z) := by
  obtain ⟨F,hF,hE⟩ := q.z_power hx (Multiset.Subset.refl h)
  obtain ⟨G,hG,hD⟩ := q.z_power hz (Multiset.Subset.refl h)
  rw [qr.common x hx z hz] at hE
  apply power_eq (zp (a-k)) hG hF
  apply mul_left_cancel₀ (pow_ne_zero h.card (zp (a-k)).ne_zero)
  rw [mul_left_comm _ _ G,mul_left_comm _ _ F,← hE,← hD]
  ring

theorem Mixed.cover (qr : Rows (line a k) l h w) : l.map (kind k) ⊆ h.map (kind k) := by
  obtain ⟨x,hx,y,hy,he⟩ := q.kind_shared
  intro c hc
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hc
  apply Multiset.count_pos.mp
  rw [q.same_count qr hz hx,he]
  exact Multiset.count_pos.mpr (Multiset.mem_map_of_mem _ hy)

theorem Mixed.right_vary (qr : Rows (line a k) l h w) : ¬Common h (kind k) := by
  intro hh
  have he (x) (hx : x ∈ l+h) : ∃ y ∈ h, kind k y = kind k x := by
    rcases Multiset.mem_add.mp hx with hx|hx
    · exact Multiset.mem_map.mp (q.cover qr (Multiset.mem_map_of_mem _ hx))
    exact ⟨x,hx,rfl⟩
  apply q.kind_varying
  intro x hx y hy
  obtain ⟨x',hx',he'⟩ := he x hx
  obtain ⟨y',hy',hf'⟩ := he y hy
  exact he'.symm.trans ((hh x' hx' y' hy').trans hf')

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Interval ===
section
/-! A polynomial in an open-closed weight interval of length a is recovered
from its restriction to the hyperplane x+1+z=0. Any nonzero multiple of
x+1+z has weight span at least a. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

def Band (d a : ℕ) (F : R) : Prop :=
  Agree (d+1) F 0 ∧ (wt F).natDegree ≤ d+a

theorem Band.sub (h : Band n a F) (g : Band n a G) : Band n a (F-G) := by
  refine ⟨by simpa only [sub_zero] using h.1.sub g.1,?_⟩
  rw [map_sub]
  exact (natDegree_sub_le ..).trans (max_le h.2 g.2)

theorem Band.add (h : Band n a F) (g : Band n a G) : Band n a (F+G) := by
  refine ⟨by simpa only [add_zero] using h.1.add g.1,?_⟩
  rw [map_add]
  exact natDegree_add_le_of_degree_le h.2 g.2

theorem Band.neg (h : Band n a F) : Band n a (-F) :=
  ⟨h.1.vanish_neg,by rw [map_neg,natDegree_neg];exact h.2⟩

theorem Band.of_pure (h : Pure i F) (hl : n < i) (hh : i ≤ n+a) : Band n a F := by
  refine ⟨agree_zero.mpr (fun j hj => layer_pure_zero h (by omega)),?_⟩
  rw [h]
  exact (natDegree_C_mul_X_pow_le ..).trans hh

theorem width (hr : 0 < r) (hr' : r < a) :
    layer (p a + (1+p r)) 0 = 1 ∧ (wt (p a+(1+p r))).natDegree = a := by
  have hp : ∀ i : ℕ, (wt (p i)).natDegree = i := fun i => by
    rw [wt_p,natDegree_C_mul_X_pow _ _ (zp i).ne_zero]
  constructor
  · simp [layer,show 0 ≠ r by omega,show 0 ≠ a by omega]
  rw [map_add,natDegree_add_eq_left_of_natDegree_lt, hp]
  rw [map_add,map_one,add_comm,natDegree_add_one,hp,hp]
  exact hr'

theorem Band.recover (hf : Band n a F) (hr : 0 < r) (hr' : r < a)
    (hz : subst a (-(1+p r)) F = 0) : F = 0 := by
  have hd := sub_dvd_eval_sub (p a) (-(1+p r)) (mark a F)
  rw [mark_eval,mark_eval,HighCol.subst_self,hz,sub_zero,sub_neg_eq_add] at hd
  obtain ⟨G,rfl⟩ := hd
  by_contra hn
  obtain ⟨h₀,h₁⟩ := width hr hr'
  have hs : Starts 0 (p a+(1+p r)) := starts_zero.mpr (h₀.trans_ne one_ne_zero)
  have hg := right_ne_zero_of_mul hn
  have hc := hf.1.le_first hn
  rw [(hs.mul (starts hg)).first_eq,zero_add] at hc
  have hb := hf.2
  rw [map_mul,natDegree_mul (wt_ne hs.ne) (wt_ne hg),h₁] at hb
  have hx : G = 0 := (starts hg).1.eq_of_bound (by omega) (by simp;omega)
  exact hg hx

theorem Band.unique (hf : Band n a F) (hg : Band n a G) (hr : 0 < r) (hr' : r < a)
    (he : subst a (-(1+p r)) F = subst a (-(1+p r)) G) : F = G :=
  sub_eq_zero.mp ((hf.sub hg).recover hr hr' (by rw [map_sub,he,sub_self]))

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Reciprocal ===
section
/-! At the largest contact there is a vertex with nonzero sum of reciprocal
differences. Pairing the two orientations avoids any order on the function field. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

abbrev FieldR := FractionRing R
abbrev liftR := algebraMap R FieldR

theorem lift_inj : Function.Injective liftR := IsFractionRing.injective _ _

theorem lift_ne (hn : A ≠ 0) : liftR A ≠ 0 := (map_ne_zero_iff liftR lift_inj).mpr hn

open Finset

theorem nonzero_reciprocal {α K : Type} [Field K] [CharZero K] (s : Multiset α)
    (D : α → α → Prop) [DecidableRel D] (g : α → K) (hs : ∀ x y, D x y → D y x)
    (hn : ∀ x ∈ s, ∀ y ∈ s, D x y → g y ≠ g x)
    (he : ∃ x ∈ s, ∃ y ∈ s, D x y) :
    ∃ x ∈ s, (s.map fun y => if D x y then (g y-g x)⁻¹ else 0).sum ≠ 0 := by
  by_contra! hh
  let I := Fin s.toList.length
  let f : I → α := s.toList.get
  have hf : univ.val.map f = s := by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]
  have hm (i : I) : f i ∈ s := by
    rw [← hf]
    exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _))
  let E : Finset (I × I) := univ.filter (fun z => D (f z.1) (f z.2))
  have hp : 0 < E.card := by
    obtain ⟨x,hx,y,hy,hd⟩ := he
    rw [← hf] at hx hy
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hy
    exact card_pos.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  let b (i j : I) := if D (f i) (f j) then -g (f i)*(g (f j)-g (f i))⁻¹ else 0
  have hz : ∑ i : I, ∑ j : I, b i j = 0 := by
    apply sum_eq_zero
    intro i _
    have hc := hh _ (hm i)
    rw [← hf,Multiset.map_map] at hc
    change (∑ j : I, if D (f i) (f j) then (g (f j)-g (f i))⁻¹ else 0) = 0 at hc
    rw [show (∑ j : I, b i j) = -g (f i) *
      (∑ j : I, if D (f i) (f j) then (g (f j)-g (f i))⁻¹ else 0) by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by simp [b,mul_ite],hc,mul_zero]
  have ho (i j : I) : b i j + b j i = if D (f i) (f j) then (1:K) else 0 := by
    by_cases hd : D (f i) (f j)
    · unfold b
      rw [ite_eq_left hd,ite_eq_left hd,ite_eq_left (hs _ _ hd),
        ← neg_sub (g (f j)),inv_neg]
      have he := mul_inv_cancel₀ (sub_ne_zero.mpr (hn _ (hm i) _ (hm j) hd))
      linear_combination he
    simp [b,hd,mt (hs (f j) (f i)) hd]
  apply (Nat.cast_ne_zero (R:=K)).mpr hp.ne'
  calc
    (E.card : K) = ∑ _ ∈ E, (1:K) := by simp
    _ = ∑ i : I, ∑ j : I, (b i j + b j i) := by
      unfold E
      rw [sum_filter,Fintype.sum_prod_type]
      simp_rw [ho]
    _ = 0 := by simp only [sum_add_distrib,hz,zero_add]; rw [sum_comm,hz]


def invSum {α : Type} (s : Multiset α) (d : α → ℕ) (g : α → R) (n : ℕ) : FieldR :=
  (s.map fun y => if d y = n then (liftR (g y))⁻¹ else 0).sum

def outer (h : Multiset RTree) (k : ℕ) (x : RTree) := h.filter (fun y => kind k y ≠ kind k x)
def inner (h : Multiset RTree) (k : ℕ) (x : RTree) := h.filter (fun y => kind k y = kind k x)

theorem outer_add (h : Multiset RTree) (k : ℕ) (x : RTree) : outer h k x + inner h k x = h := by
  rw [add_comm]
  exact Multiset.filter_add_not _ _

theorem invSum_outer (h : Multiset RTree) (k n : ℕ) (x : RTree) :
    invSum (outer h k x) (contact k x) (principal k x) n =
      (h.map fun y => if kind k y ≠ kind k x ∧ contact k x y = n then
        (liftR (gamma k n y)-liftR (gamma k n x))⁻¹ else 0).sum := by
  induction h using Multiset.induction_on with
  | empty => simp [invSum,outer]
  | @cons y t ih =>
    unfold invSum outer at *
    by_cases he : kind k y = kind k x
    · simp [he,ih]
    rw [Multiset.filter_cons_of_pos (p:=fun y => kind k y ≠ kind k x) _ he,Multiset.map_cons,Multiset.map_cons,
      Multiset.sum_cons,Multiset.sum_cons,ih]
    by_cases h : contact k x y = n
    · rw [ite_eq_left h,ite_eq_left (And.intro he h),principal,ite_eq_right he,h,map_sub]
    rw [ite_eq_right h,ite_eq_right (fun e => h e.2)]

theorem critical (hv : ¬Common h (kind k)) :
    ∃ n, 0 < n ∧ (∀ x ∈ h, ∀ y ∈ h, kind k y ≠ kind k x → contact k x y ≤ n) ∧
      ∃ x ∈ h, invSum (outer h k x) (contact k x) (principal k x) n ≠ 0 := by
  let E := (h.toFinset ×ˢ h.toFinset).filter (fun z => kind k z.2 ≠ kind k z.1)
  have hm (x y) : (x,y) ∈ E ↔ x ∈ h ∧ y ∈ h ∧ kind k y ≠ kind k x := by
    simp [E,and_assoc]
  have he : E.Nonempty := by
    unfold Common at hv
    push Not at hv
    obtain ⟨x,hx,y,hy,hn⟩ := hv
    exact ⟨(y,x),(hm ..).mpr ⟨hy,hx,hn⟩⟩
  obtain ⟨⟨x,y⟩,ht,ht'⟩ := exists_max_image E (fun z => contact k z.1 z.2) he
  obtain ⟨hx,hy,hn⟩ := (hm x y).mp ht
  let n := contact k x y
  refine ⟨n,contact_pos hn,fun u hu v hv he =>
    ht' (u,v) ((hm ..).mpr ⟨hu,hv,he⟩),?_⟩
  simp_rw [invSum_outer]
  refine nonzero_reciprocal h (fun i j => kind k j ≠ kind k i ∧ contact k i j = n)
    (fun i => liftR (gamma k n i)) ?_ ?_ ⟨x,hx,y,hy,hn,rfl⟩
  · exact fun i j hd => ⟨Ne.symm hd.1,(contact_symm k j i).trans hd.2⟩
  intro i _ j _ hd
  apply lift_inj.ne
  rw [← hd.2]
  exact sub_ne_zero.mp (gamma_ne hd.1)

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Pole ===
section
/-! Variable contact orders in a divided difference. Multiplication by Xⁿ
puts every summand at the same lower bound. Exactly the terms at contact n
contribute to its coefficient there. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

variable {α : Type} {f : α → R[X]} {d : α → ℕ} {g : α → R}
  {S L H U : Multiset α} {b z' : α}

theorem at_pow (h : i ≤ n) : At (X^n) i (if i=n then (1:R) else 0) :=
  ⟨pow_dvd_pow _ h,by rw [coeff_X_pow]⟩

theorem divided_initial
    (hs : ∀ y ∈ S, d y ≤ n ∧ g y ≠ 0 ∧ pderiv r (g y) = 0 ∧
      At (f y-f b) (d y) (p r*g y) ∧ At (f y-f z') (d y) (p r*g y)) :
    ∃ (D : ℕ) (A B T : R), A ≠ 0 ∧ pderiv r A = 0 ∧ pderiv r B = 0 ∧
      liftR B = liftR A * invSum S d g n ∧
      At (cross f S b) D (p r ^ S.card * A) ∧
      At (cross f S z') D (p r ^ S.card * A) ∧
      At (X^n * tangent f S b z') D T ∧ p r*T = p r ^ S.card * B := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨0,1,0,0,one_ne_zero,by simp,by simp,by simp [invSum],?_⟩
    simp [cross,tangent,HighCol.factors]
    exact ⟨⟨by simp,by simp⟩,⟨by simp,by simp⟩⟩
  | @cons y S ih =>
    obtain ⟨D,A,B,T,hA,ha,hb,he,h₁,h₂,h₃,hT⟩ :=
      ih (fun i hi => hs _ (Multiset.mem_cons_of_mem hi))
    obtain ⟨hn,hg,hg',hy,hz⟩ := hs y (Multiset.mem_cons_self ..)
    let δ := if d y = n then (1:R) else 0
    have hδ : pderiv r δ = 0 := by unfold δ; split <;> simp
    refine ⟨d y+D,g y*A,g y*B + δ*A, p r*g y*T+δ*(p r ^ S.card*A),
      mul_ne_zero hg hA,by rw [pderiv_mul,hg',ha,zero_mul,mul_zero,add_zero],
      by rw [map_add,pderiv_mul,pderiv_mul,hg',ha,hb,hδ]; simp,?_,?_,?_,?_,?_⟩
    · have hv : invSum (y ::ₘ S) d g n =
          (if d y=n then (liftR (g y))⁻¹ else 0) + invSum S d g n := by
        rw [invSum,Multiset.map_cons,Multiset.sum_cons]; rfl
      rw [map_add,map_mul,map_mul,map_mul,he,hv]
      unfold δ
      by_cases hh : d y=n
      · rw [ite_eq_left hh,ite_eq_left hh,map_one,mul_add,mul_right_comm _ (liftR A),
          mul_inv_cancel₀ (lift_ne hg)]
        ring
      rw [ite_eq_right hh,ite_eq_right hh,map_zero]; ring
    · rw [HighCol.cross_cons,Multiset.card_cons,pow_succ',mul_mul_mul_comm]
      exact hy.mul h₁
    · rw [HighCol.cross_cons,Multiset.card_cons,pow_succ',mul_mul_mul_comm]
      exact hz.mul h₂
    · rw [HighCol.tangent_cons,mul_add,mul_left_comm (X^n)]
      exact (hy.mul h₃).add ((at_pow hn).mul h₂)
    rw [Multiset.card_cons,pow_succ']
    linear_combination p r*g y*hT

theorem lost_factor {V W T P : R[X]} {D : ℕ} {Y : R} (hp : Prime A)
    (hu : At P D (A^i * F)) (hn : F ≠ 0)
    (ht : At T D B) (he : A*B = A^i*G) (hg : ¬A ∣ G)
    (hv : At V j Y) (hy : ¬A ∣ Y) (hd : X^(D+j+1) ∣ P*W + T*V) : False := by
  have hm := ht.mul hv
  have hl : X^(D+j) ∣ P*W := by
    have hd' := dvd_trans (pow_dvd_pow X (Nat.le_succ _)) hd
    exact (dvd_add_left hm.dvd).mp hd'
  have hu' := hu.factor_dvd (mul_ne_zero (pow_ne_zero _ hp.ne_zero) hn) hl
  have hz := X_pow_dvd_iff.mp hd _ (Nat.lt_succ_self _)
  rw [coeff_add,hm.coeff] at hz
  have hdv : A^i ∣ B*Y := by
    apply (dvd_add_right (dvd_trans (dvd_mul_right _ _) hu')).mp
    rw [hz]
    exact dvd_zero _
  have hk := mul_dvd_mul_left A hdv
  rw [← mul_assoc A B,he,mul_comm A,mul_assoc (A^i) G] at hk
  exact ((hp.dvd_mul.mp ((mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)).mp hk)).elim hg hy)

theorem pole (q : Rows f L H w) (hl : ∃ t, L = b ::ₘ z' ::ₘ t)
    (hh : H = S+U) (hn : 0 < n)
    (hs : ∀ y ∈ S, d y ≤ n ∧ g y ≠ 0 ∧ pderiv r (g y) = 0 ∧
      At (f y-f b) (d y) (p r*g y) ∧ At (f y-f z') (d y) (p r*g y))
    (hi : invSum S d g n ≠ 0) (hu : ¬p r ∣ (cross f U z').trailingCoeff) : False := by
  obtain ⟨t,hl⟩ := hl
  obtain ⟨D,A,B,T,hA,_,hb,he,h₁,h₂,h₃,hT⟩ := divided_initial hs
  have hB : B ≠ 0 := by
    intro e
    rw [e,map_zero] at he
    exact mul_ne_zero (lift_ne hA) hi he.symm
  have hp : z' ∈ L := by rw [hl]; simp
  have ho := q.order z' hp
  have hq := q.nonzero z' hp
  rw [hh,HighCol.cross_add] at ho hq
  rw [natTrailingDegree_mul (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq),
    h₂.order (mul_ne_zero (pow_ne_zero _ (zp _).ne_zero) hA)] at ho
  have hd := q.divided b z' t hl
  have hd' : X^(n+w) ∣ X^n * tangent f H b z' := by
    rw [pow_add]
    exact mul_dvd_mul_left _ hd
  rw [hh,HighCol.tangent_add,mul_add,mul_left_comm (X^n),← mul_assoc (X^n),
    ← ho] at hd'
  exact lost_factor (zp r) h₁ hA h₃ hT (not_dvd_z hb hB)
    (HighCol.at_order _) hu (W := X^n * tangent f U b z')
    (dvd_trans (pow_dvd_pow _ (by omega)) hd')

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Match ===
section
/-! One pole of the divided difference excludes every repeated matched type.
This argument works equally for repeated occurrences of a single branch. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

theorem two_occurrences (hn : 1 < (l.map (kind k)).count (kind k x)) :
    ∃ y z t, l = y ::ₘ z ::ₘ t ∧ kind k y = kind k x ∧ kind k z = kind k x := by
  obtain ⟨y,hy,he⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp (Nat.zero_lt_of_lt hn))
  obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem hy
  rw [Multiset.map_cons,Multiset.count_cons,he,ite_eq_left rfl] at hn
  obtain ⟨z,hz,hz'⟩ := Multiset.mem_map.mp
    (Multiset.count_pos.mp (show 0 < (s.map (kind k)).count (kind k x) by omega))
  obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hz
  exact ⟨y,z,t,rfl,he,hz'⟩

variable (q : Mixed a m s c k l h u v)
include q

theorem Mixed.fixed_outside (hz : z ∈ l) (he : kind k z = kind k x)
    (hy : y ∈ outer h k x) :
    At (line a k y-line a k z) (contact k x y) (p (a-k)*principal k x y) := by
  obtain ⟨hy,hne⟩ := Multiset.mem_filter.mp hy
  have hd := q.outside (x:=z) (y:=y) (by simp [hz]) (by simp [hy]) (by rwa [he])
  rw [principal,ite_eq_right hne]
  unfold contact gamma at hd ⊢
  rwa [he] at hd

theorem Mixed.single (qr : Rows (line a k) l h w) (hx : x ∈ h) (hn : 0 < n)
    (hm : ∀ y ∈ h, kind k y ≠ kind k x → contact k x y ≤ n)
    (hi : invSum (outer h k x) (contact k x) (principal k x) n ≠ 0) :
    (l.map (kind k)).count (kind k x) ≤ 1 := by
  by_contra! h₂
  obtain ⟨b,z,t,hl,hb,hz⟩ := two_occurrences h₂
  have hb' : b ∈ l := by rw [hl]; simp
  have hz' : z ∈ l := by rw [hl]; simp
  refine pole (r:=a-k) qr ⟨t,hl⟩ (outer_add h k x).symm hn ?_ hi ?_
  · intro y hy
    obtain ⟨hy',hd⟩ := Multiset.mem_filter.mp hy
    refine ⟨hm y hy' hd,?_,?_,q.fixed_outside hb' hb hy,q.fixed_outside hz' hz hy⟩
    · rw [principal,ite_eq_right hd]
      exact gamma_ne hd
    have hlt := (q.contact_lt (x:=x) (y:=y) (by simp [hx]) (by simp [hy']) hd).trans
      (show k < a-k by have := q.half; omega)
    rw [principal,ite_eq_right hd,map_sub,gamma_pd _ hlt,gamma_pd _ hlt,sub_self]
  rw [HighCol.prime_cross_iff (zp _)]
  rintro ⟨y,hy,hd⟩
  obtain ⟨hy,he⟩ := Multiset.mem_filter.mp hy
  exact q.regular hz' hy (he.trans hz.symm) hd

theorem Mixed.simple (qr : Rows (line a k) l h w) (ql : Rows (line a k) h l w) :
    (l.map (kind k)).Nodup := by
  obtain ⟨n,hn,hm,x,hx,hi⟩ := critical (q.right_vary qr)
  apply Multiset.nodup_iff_count_le_one.mpr
  intro c
  by_cases hc : c ∈ l.map (kind k)
  · obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp (q.cover qr hc)
    rw [q.swap.same_count ql hy hx]
    exact q.single qr hx hn (hm x hx) hi
  rw [Multiset.count_eq_zero.mpr hc]
  exact Nat.zero_le _

theorem Mixed.matching : l.map (kind k) = h.map (kind k) ∧ (l.map (kind k)).Nodup := by
  obtain ⟨w,b⟩ := q.account
  obtain ⟨qr,ql⟩ := q.rows b
  have hl := q.simple qr ql
  have hh := q.swap.simple ql qr
  refine ⟨Multiset.ext.mpr ?_,hl⟩
  intro c
  by_cases hc : c ∈ l.map (kind k)
  · exact (Multiset.count_eq_one_of_mem hl hc).trans
      (Multiset.count_eq_one_of_mem hh (q.cover qr hc)).symm
  exact (Multiset.count_eq_zero.mpr hc).trans
    (Multiset.count_eq_zero.mpr (fun h => hc (q.swap.cover ql h))).symm

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Alignment ===
section
/-! Index the two lists by their distinct upper trees. The prime 1+z tests
whether the paired labels differ, so the test gives the same answer throughout. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

open Finset

theorem aligned_list (he : l.map (kind k) = h.map (kind k)) :
    ∃ t : Multiset (RTree × RTree), t.map Prod.fst = l ∧ t.map Prod.snd = h ∧
      ∀ z ∈ t, kind k z.1 = kind k z.2 := by
  induction l using Multiset.induction_on generalizing h with
  | empty =>
    have hh := congrArg Multiset.card he
    simp at hh
    exact ⟨0, by simp, by rw [Multiset.map_zero, (Multiset.card_eq_zero.mp hh.symm)], by simp⟩
  | @cons x l ih =>
    have hx : kind k x ∈ h.map (kind k) := by rw [← he]; simp
    obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.mp hx
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hy
    rw [Multiset.map_cons, Multiset.map_cons, hxy, Multiset.cons_inj_right] at he
    obtain ⟨t, hl, hs, ht⟩ := ih he
    refine ⟨(x,y) ::ₘ t, by simp [hl], by simp [hs], ?_⟩
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact hxy.symm
    exact ht z hz

structure Aligned (k : ℕ) (l h : Multiset RTree) (x y : Fin m → RTree) : Prop where
  left : univ.val.map x = l
  right : univ.val.map y = h
  same : ∀ i, kind k (y i) = kind k (x i)
  unique : Function.Injective (kind k ∘ x)

theorem Mixed.align (q : Mixed a m s c k l h u v) :
    ∃ x y : Fin m → RTree, Aligned k l h x y := by
  obtain ⟨he,hn⟩ := q.matching
  obtain ⟨t, h1, h2, ht⟩ := aligned_list he
  have hc : t.toList.length = m := by
    rw [Multiset.length_toList, ← Multiset.card_map Prod.fst, h1, q.lenL]
  clear q
  subst m
  let g := t.toList.get
  have hg : univ.val.map g = t := by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hl : univ.val.map (Prod.fst ∘ g) = l := by rw [← Multiset.map_map, hg, h1]
  have hr : univ.val.map (Prod.snd ∘ g) = h := by rw [← Multiset.map_map, hg, h2]
  refine ⟨Prod.fst ∘ g, Prod.snd ∘ g, hl, hr, ?_, ?_⟩
  · intro i
    exact (ht (g i) (by rw [← hg]; exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _)))).symm
  rw [← hl, Multiset.map_map] at hn
  exact fun i j => Multiset.inj_on_of_nodup_map hn i (mem_val.mpr (mem_univ _))
    j (mem_val.mpr (mem_univ _))

variable {x y : Fin m → RTree} {i j : Fin m}

theorem Aligned.swap (p : Aligned k l h x y) : Aligned k h l y x :=
  ⟨p.right,p.left,fun i => (p.same i).symm,fun i j e =>
    p.unique (by simpa only [Function.comp_apply,p.same] using e)⟩

theorem Aligned.mem_left (p : Aligned k l h x y) (i : Fin m) : x i ∈ l := by
  rw [← p.left]
  exact Multiset.mem_map_of_mem _ (mem_val.mpr (mem_univ _))

theorem Aligned.mem_right (p : Aligned k l h x y) (i : Fin m) : y i ∈ h := p.swap.mem_left i

theorem Aligned.off (p : Aligned k l h x y) (hne : j ≠ i) :
    kind k (y j) ≠ kind k (x i) := by rw [p.same]; exact p.unique.ne hne

theorem Aligned.cover_left (p : Aligned k l h x y) {z : RTree} (hz : z ∈ l) :
    ∃ i, x i = z := by
  rw [← p.left] at hz
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hz
  exact ⟨i,hi⟩

theorem Aligned.cover_right (p : Aligned k l h x y) {z : RTree} (hz : z ∈ h) :
    ∃ i, y i = z := p.swap.cover_left hz

def Same (k : ℕ) (x y : Fin m → RTree) := ∀ i, tag k (y i) = tag k (x i)
def Different (k : ℕ) (x y : Fin m → RTree) := ∀ i, tag k (y i) ≠ tag k (x i)

theorem Mixed.tag_test (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y) (i : Fin m) :
    1+p (a-k) ∣ (cross (line a k) h (x i)).trailingCoeff ↔ tag k (y i) ≠ tag k (x i) := by
  rw [HighCol.prime_cross_iff (op _)]
  constructor
  · rintro ⟨z,hz,hd⟩
    obtain ⟨he,hn⟩ := (q.tag_divides (p₀.mem_left i) hz).mp hd
    obtain ⟨j,rfl⟩ := p₀.cover_right hz
    rwa [show j = i by by_contra h; exact p₀.off h he] at hn
  exact fun hn => ⟨y i,p₀.mem_right i,(q.tag_divides (p₀.mem_left i) (p₀.mem_right i)).mpr
    ⟨p₀.same i,hn⟩⟩

theorem Mixed.dichotomy (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y) :
    Same k x y ∨ Different k x y := by
  obtain ⟨w,b⟩ := q.account
  by_cases ht : Same k x y
  · exact Or.inl ht
  unfold Same at ht
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  refine Or.inr (fun j => ?_)
  rw [← q.tag_test p₀ j,(q.rows b).1.common _ (p₀.mem_left j) _ (p₀.mem_left i),
    q.tag_test p₀ i]
  exact hi

end StanleyM3.Cross
end

-- === StanleyM3.Cross.RowOrder ===
section
/-! Restoring the original cost strictly increases every opposite row:
the paired contact stays unchanged and every other one increases. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset

variable {a m s c k w ε η : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j : Fin m} {A B F G : R}

theorem at_finset {α : Type} (s : Finset α) {f : α → R[X]} {d : α → ℕ} {g : α → R}
    (h : ∀ i ∈ s, At (f i) (d i) (g i)) :
    At (∏ i ∈ s, f i) (∑ i ∈ s, d i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp; exact ⟨by simp,by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem pd_finset {α : Type} (s : Finset α) {f : α → R} {r : ℕ}
    (h : ∀ i ∈ s, pderiv r (f i) = 0) : pderiv r (∏ i ∈ s, f i) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,pderiv_mul,h _ (mem_insert_self ..),
      ih (fun j hj => h j (mem_insert_of_mem hj)),zero_mul,mul_zero,add_zero]

theorem pure_finset {α : Type} (s : Finset α) {f : α → R} {d : α → ℕ}
    (h : ∀ i ∈ s, Pure (d i) (f i)) : Pure (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Pure]
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have hs := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [Pure,map_mul,h i (mem_insert_self ..),hs,map_mul,pow_add]
    ring

def rowSum (k : ℕ) (x : Fin m → RTree) (i : Fin m) :=
  ∑ j ∈ univ.erase i, contact k (x i) (x j)

def rowLead (k : ℕ) (x y : Fin m → RTree) (i : Fin m) : R :=
  -(∏ j, principal k (x i) (y j))

theorem Aligned.contact (p₀ : Aligned k l h x y) (i j : Fin m) :
    contact k (x i) (y j) = contact k (x i) (x j) := by rw [Cross.contact,p₀.same];rfl

theorem Aligned.cross_prod (p₀ : Aligned k l h x y) (f : RTree → R[X]) (i : Fin m) :
    cross f h (x i) = ∏ j, (f (y j)-f (x i)) := by
  rw [cross,← p₀.right,Multiset.map_map];rfl

theorem Aligned.rank_sum (p₀ : Aligned k l h x y) (i : Fin m) :
    (∑ j, rank k (x i) (y j)) = rho (x i) (y i) + rowSum k x i := by
  rw [← add_sum_erase _ _ (mem_univ i),rank,ite_eq_left (p₀.same i),rowSum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [rank,ite_eq_right (p₀.off (mem_erase.mp hj).1),p₀.contact]

variable (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
include q p₀

theorem sum_original (i : Fin m) : ∑ j, rho (x i) (y j) = gap l h u v := by
  rw [← q.row_sum (p₀.mem_left i),← p₀.right,Multiset.map_map]; rfl

theorem row_at (i : Fin m) :
    At (cross (line a k) h (x i)) (∑ j, rank k (x i) (y j))
      ((∏ j, multiplier a k (x i) (y j)) * ∏ j, principal k (x i) (y j)) := by
  rw [p₀.cross_prod,← prod_mul_distrib]
  exact at_finset _ fun j _ => q.factor (p₀.mem_left i) (p₀.mem_right j)

theorem lead_ne (i : Fin m) : rowLead k x y i ≠ 0 :=
  neg_ne_zero.mpr (prod_ne_zero_iff.mpr fun j _ => q.principal_ne (p₀.mem_left i) (p₀.mem_right j))

theorem lead_pd (i : Fin m) : pderiv (a-k) (rowLead k x y i) = 0 := by
  rw [rowLead,map_neg,pd_finset _ (fun j _ => q.principal_pd (p₀.mem_left i)
    (p₀.mem_right j)),neg_zero]

theorem row_weight (b : Book a m s k l h u v (rate a k) w 1 0) (i : Fin m) :
    ∑ j, rank k (x i) (y j) = w := by
  apply Eq.trans _ ((q.rows b).1.order _ (p₀.mem_left i))
  exact ((row_at q p₀ i).order (mul_ne_zero
    (prod_ne_zero_iff.mpr (fun j _ => multiplier_ne _ _ _ _))
    (neg_ne_zero.mp (lead_ne q p₀ i)))).symm

theorem row_sum (b : Book a m s k l h u v (rate a k) w 1 0) (i : Fin m) :
    rho (x i) (y i) + rowSum k x i = w :=
  (p₀.rank_sum i).symm.trans (row_weight q p₀ b i)

theorem row_bounds (i : Fin m) :
    rowSum k x i ≤ (m-1)*(k-1) ∧ (m-1)*k + rho (x i) (y i) ≤ gap l h u v := by
  have hb : (univ.erase i).card = m-1 := by simp
  constructor
  · calc
      _ ≤ ∑ _j ∈ univ.erase i, (k-1) := by
        apply sum_le_sum
        intro j hj
        have h := q.contact_lt (x:=x i) (y:=x j) (by simp [p₀.mem_left i])
          (by simp [p₀.mem_left j]) (p₀.unique.ne (mem_erase.mp hj).1)
        omega
      _ = _ := by rw [sum_const,hb,smul_eq_mul]
  rw [← sum_original q p₀ i,← sum_erase_add _ _ (mem_univ i)]
  exact Nat.add_le_add_right (by
    rw [← hb,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun j _ => q.row_min (p₀.mem_left i) (p₀.mem_right j) q.failure.pref) _

theorem gap_strict (b : Book a m s k l h u v (rate a k) w 1 0) : w < gap l h u v := by
  have hm := q.three
  let i : Fin m := ⟨0,by omega⟩
  obtain ⟨hr,hg⟩ := row_bounds q p₀ i
  have hk := q.positive
  have hh := row_sum q p₀ b i
  have ht := Nat.mul_lt_mul_of_pos_left (show k-1 < k by omega) (show 0 < m-1 by omega)
  omega

theorem lead_pure (b : Book a m s k l h u v (rate a k) w 1 0) (i : Fin m) :
    Pure w (rowLead k x y i) := by
  have hh : ∀ j, Pure (rank k (x i) (y j)) (principal k (x i) (y j)) := by
    intro j
    rw [rank,principal]
    split
    · exact layer_pure _ _
    rw [gamma,gamma,← layer_sub]
    exact layer_pure _ _
  have he := pure_finset univ (f := fun j => principal k (x i) (y j)) (d:=fun j =>
    rank k (x i) (y j)) (fun j _ => hh j)
  rw [row_weight q p₀ b i] at he
  rw [rowLead,Pure,map_neg,he,map_neg]; ring

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Lead ===
section
/-! The leading product at the genuine root. It belongs to the original
weight interval even when the two smaller forests are different. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset

variable {a m s c k w ε η : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j : Fin m} {A B F G : R}

def headTerm (a k w : ℕ) (l h : Multiset RTree) := part (rate a k) w (core l h)

theorem core_high (q : Pair a m s l h u v) :
    (wt (core l h)).natDegree ≤ m*a := by
  rw [core,map_sub]
  refine (natDegree_sub_le ..).trans (max_le ((forest_bound _).1.trans_eq ?_)
    ((forest_bound _).1.trans_eq ?_))
  · rw [total_equal q.left,q.lenL]
  rw [total_equal q.right,q.lenR]

theorem head_high (q : Pair a m s l h u v) (k w : ℕ) :
    (wt (headTerm a k w l h)).natDegree ≤ m*a :=
  part_upper _ _ (core_high q)

theorem minor_vanish (q : Mixed a m s c k l h u v) (hw : w < gap l h u v) :
    part (rate a k) w (minor u v) = 0 := by
  by_cases he : u=v
  · simp [he,part,minor]
  have hs := q.below he
  have h₁ : HFT.cut a (minor u v) = minor u v := by
    rw [minor,kept,kept,ite_eq_right he,ite_eq_right (Ne.symm he),
      map_sub,forest_cut (fun x hx => (q.smallL _ hx).le),
      forest_cut (fun x hx => (q.smallR _ hx).le)]
  have h₂ := q.minor_high.trans_lt hs
  rw [part,rate_price h₁,price_inactive (Connected.pderiv_of_degree
    (h₂.trans_le (Nat.sub_le _ _))) (Connected.pderiv_of_degree h₂)]
  rw [minor,kept,kept,ite_eq_right he,ite_eq_right (Ne.symm he)]
  exact layers_agree (q.gap_small he).2.1 hw

theorem head_low (q : Mixed a m s c k l h u v)
    (b : Book a m s k l h u v (rate a k) w 1 0) (hw : w < gap l h u v) :
    Agree ((m-1)*a+s+1) (headTerm a k w l h) 0 := by
  have he := b.equation
  rw [minor_vanish q hw,zero_mul,add_zero,show origin a k 0 = 1 by simp [origin],one_mul] at he
  rw [headTerm,← he]
  exact b.lower

theorem root_cross (q : Mixed a m s c k l h u v)
    (b : Book a m s k l h u v (rate a k) w 1 0) {z : RTree} (hz : z ∈ l) :
    subst a (-(1+p (a-k))) (headTerm a k w l h) =
      -(cross (line a k) h z).trailingCoeff := by
  have hb : (-line a k z).coeff 0 = -origin a k 1 := by
    rw [coeff_neg]
    exact congrArg Neg.neg (b.large z (by simp [hz]))
  have hd := b.signal.evaluate hb
  rw [part_evaluation b.free.x (show cost (rate a k) (-origin a k 1) = C (-origin a k 1) by
    rw [map_neg,b.free.fixed_origin,map_neg]),
    show origin a k 1 = 1+p (a-k) by simp [origin],
    core,map_sub,Polynomial.map_sub,HighCol.factor_image _ q.left,
    HighCol.factor_image _ q.right,eval_sub,line,HighCol.factors_eval,HighCol.factors_eval,
    HighCol.cross_zero _ hz,zero_sub] at hd
  have he := hd.coeff.symm
  rw [coeff_neg] at he
  rw [trailingCoeff,(q.rows b).1.order z hz]
  exact he

theorem multiplier_prod (p₀ : Aligned k l h x y) (a : ℕ) (i : Fin m) :
    ∏ j, multiplier a k (x i) (y j) =
      p (a-k)^(m-1) * if tag k (y i)=tag k (x i) then 1 else 1+p (a-k) := by
  rw [← prod_erase_mul _ _ (mem_univ i)]
  congr 1
  · calc
      _ = ∏ _j ∈ univ.erase i, p (a-k) := by
        exact prod_congr rfl fun j hj => by rw [multiplier,ite_eq_right (p₀.off (mem_erase.mp hj).1)]
      _ = _ := by simp [prod_const]
  rw [multiplier,ite_eq_left (p₀.same i)]

theorem root_head (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
    (b : Book a m s k l h u v (rate a k) w 1 0) (i : Fin m) :
    subst a (-(1+p (a-k))) (headTerm a k w l h) =
      rowLead k x y i * p (a-k)^(m-1) *
        if tag k (y i)=tag k (x i) then 1 else 1+p (a-k) := by
  rw [root_cross q b (p₀.mem_left i),(row_at q p₀ i).trail
    (mul_ne_zero (prod_ne_zero_iff.mpr (fun j _ => multiplier_ne _ _ _ _))
      (neg_ne_zero.mp (lead_ne q p₀ i))),multiplier_prod p₀,rowLead]
  ring

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Lift ===
section
/-! Lifting from x=−1−z in the same original interval. Below Nk the
unique lift uses xzᴺ. Above Nk the restricted expression lifts as it stands. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset

variable {a m s c k w ε η : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j : Fin m} {A B F G : R}

variable {n r : ℕ}

theorem pure_mul (h : Pure n A) (g : Pure r B) : Pure (n+r) (A*B) := by
  rw [Pure,map_mul,h,g,map_mul,pow_add]
  ring

theorem pure_mark (n r : ℕ) : Pure (n*r) (p r ^ n) := by
  rw [Pure,map_pow,wt_p,mul_pow,← pow_mul,mul_comm r,map_pow]

theorem pure_fixed (h : Pure n A) (hr : n < r) : pderiv r A = 0 := by
  apply Connected.pderiv_of_degree
  rw [h]
  exact (natDegree_C_mul_X_pow_le ..).trans_lt hr

theorem band_head (q : Mixed a m s c k l h u v)
    (b : Book a m s k l h u v (rate a k) w 1 0) (hw : w < gap l h u v) :
    Band ((m-1)*a) a (headTerm a k w l h) := by
  refine ⟨(head_low q b hw).mono (by omega),?_⟩
  rw [← Nat.succ_mul,show (m-1).succ = m by have := q.three;omega]
  exact head_high q.toPair _ _

theorem band_low (hm : 0 < m) (hk : m*k < a) (hA : Pure w A) (hw : w ≤ (m-1)*k) :
    Band ((m-1)*a) a (A*p (a-k)^(m-1)*p a) ∧
      Band ((m-1)*a) a (A*p (a-k)^(m-1)*p (a-k)) := by
  have h₀ : k < a := (Nat.le_mul_of_pos_left k hm).trans_lt hk
  have h₁ : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ = m by omega]
  have h₂ : (m-1)*(a-k)+(m-1)*k=(m-1)*a := by rw [← Nat.left_distrib,Nat.sub_add_cancel h₀.le]
  have ht := pure_mul hA (pure_mark (m-1) (a-k))
  exact ⟨Band.of_pure (pure_mul ht (wt_p a)) (by omega) (by omega),
    Band.of_pure (pure_mul ht (wt_p (a-k))) (by omega) (by omega)⟩

theorem band_high (hk : k < a) (hA : Pure w A) (hw : (m-1)*k < w) (hw' : w < a) :
    Band ((m-1)*a) a (A*p (a-k)^(m-1)) := by
  have h₂ : (m-1)*(a-k)+(m-1)*k=(m-1)*a := by rw [← Nat.left_distrib,Nat.sub_add_cancel hk.le]
  exact Band.of_pure (pure_mul hA (pure_mark (m-1) (a-k))) (by omega) (by omega)

variable (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
  (b : Book a m s k l h u v (rate a k) w 1 0)
include q p₀ b

theorem lift_low_same (i : Fin m) (ht : tag k (y i) = tag k (x i)) (hw : w ≤ (m-1)*k) :
    headTerm a k w l h =
      -(rowLead k x y i * p (a-k)^(m-1) * p a) -
        rowLead k x y i * p (a-k)^(m-1) * p (a-k) := by
  have hg := gap_strict q p₀ b
  have hh := q.half
  obtain ⟨h₁,h₂⟩ := band_low (by have := q.three;omega) q.narrow (lead_pure q p₀ b i) hw
  apply (band_head q b hg).unique (h₁.neg.sub h₂) (by omega : 0 < a-k) (by have := q.positive;omega)
  rw [root_head q p₀ b i,ite_eq_left ht,map_sub,map_neg,map_mul,map_mul,map_pow,
    HighCol.fixed (pure_fixed (lead_pure q p₀ b i) (hg.trans q.gap_lt)),
    subst_ne _ (show a-k ≠ a by have := q.positive;omega),subst_at,map_mul,map_mul,
    map_pow,HighCol.fixed (pure_fixed (lead_pure q p₀ b i) (hg.trans q.gap_lt)),
    subst_ne _ (show a-k ≠ a by have := q.positive;omega)]
  ring

theorem lift_low_different (i : Fin m) (ht : tag k (y i) ≠ tag k (x i)) (hw : w ≤ (m-1)*k) :
    headTerm a k w l h = -(rowLead k x y i * p (a-k)^(m-1) * p a) := by
  have hg := gap_strict q p₀ b
  have hh := q.half
  obtain ⟨h₁,_⟩ := band_low (by have := q.three;omega) q.narrow (lead_pure q p₀ b i) hw
  apply (band_head q b hg).unique h₁.neg (by omega : 0 < a-k) (by have := q.positive;omega)
  rw [root_head q p₀ b i,ite_eq_right ht,map_neg,map_mul,map_mul,map_pow,
    HighCol.fixed (pure_fixed (lead_pure q p₀ b i) (hg.trans q.gap_lt)),
    subst_ne _ (show a-k ≠ a by have := q.positive;omega),subst_at]
  ring

theorem lift_high_same (i : Fin m) (ht : tag k (y i) = tag k (x i)) (hw : (m-1)*k < w) :
    headTerm a k w l h = rowLead k x y i * p (a-k)^(m-1) := by
  have hg := gap_strict q p₀ b
  have hh := q.half
  have ha := hg.trans q.gap_lt
  have h₁ := band_high (by omega) (lead_pure q p₀ b i) hw ha
  apply (band_head q b hg).unique h₁ (by omega : 0 < a-k) (by have := q.positive;omega)
  rw [root_head q p₀ b i,ite_eq_left ht,map_mul,map_pow,
    HighCol.fixed (pure_fixed (lead_pure q p₀ b i) ha),
    subst_ne _ (show a-k ≠ a by have := q.positive;omega),mul_one]

theorem lift_high_different (i : Fin m) (ht : tag k (y i) ≠ tag k (x i)) (hw : (m-1)*k < w) :
    headTerm a k w l h = rowLead k x y i * p (a-k)^(m-1) +
      rowLead k x y i * p (a-k)^(m-1) * p (a-k) := by
  have hg := gap_strict q p₀ b
  have hh := q.half
  have ha := hg.trans q.gap_lt
  have hw' : w < m*k := by
    have h := row_sum q p₀ b i
    rw [q.tag_diff (p₀.mem_left i) (p₀.mem_right i) ht] at h
    have hr := (row_bounds q p₀ i).1
    have hn := Nat.mul_lt_mul_of_pos_left (show k-1 < k by have := q.positive;omega)
      (show 0 < m-1 by have := q.three;omega)
    have hc : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by have := q.three;omega]
    omega
  have hl := lead_pure q p₀ b i
  have h₁ := band_high (by omega) hl hw ha
  have h₂ : (m-1)*(a-k)+(m-1)*k=(m-1)*a := by rw [← Nat.left_distrib,Nat.sub_add_cancel (by omega)]
  have hc : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by have := q.three;omega]
  have h₃ := Band.of_pure (a:=a) (n:=(m-1)*a)
    (pure_mul (pure_mul hl (pure_mark (m-1) (a-k))) (wt_p (a-k))) (by omega) (by omega)
  apply (band_head q b hg).unique (h₁.add h₃) (by omega : 0 < a-k) (by have := q.positive;omega)
  rw [root_head q p₀ b i,ite_eq_right ht,map_add,map_mul,map_pow,
    HighCol.fixed (pure_fixed hl ha),subst_ne _ (show a-k ≠ a by have := q.positive;omega),
    map_mul,map_mul,map_pow,HighCol.fixed (pure_fixed hl ha),
    subst_ne _ (show a-k ≠ a by have := q.positive;omega)]
  ring

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Top ===
section
/-! Highest mark degree and the two low lifts. Pairing the slopes kills
every derivative of total order m in the equal-label case. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset

variable {a m s c k w ε η : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j : Fin m} {A B F G : R}

variable {n r d : ℕ}

theorem pd_part {D : ℕ → ℕ} (h : D r = 0) (n w : ℕ) (F : R) :
    pd r n (part D w F) = part D w (pd r n F) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pd_succ,ih,pd_succ,part,Pairing.cost_partial,h,ite_eq_left (Nat.zero_le w),Nat.sub_zero];rfl

theorem pd_pow (r n : ℕ) : pd r n (p r ^ n) = (n.factorial:R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change pd r n (pderiv r (p r ^ (n+1))) = _
    rw [MvPolynomial.pderiv_pow,p,pderiv_X_self,mul_one,Nat.add_sub_cancel,
      pd_const_mul (by simp),ih,Nat.factorial_succ,Nat.cast_mul]

theorem pd_higher (r n : ℕ) : pd r (n+1) (p r ^ n) = 0 := by
  rw [pd_succ,pd_pow]
  simp

theorem pd_cancel (hr : r ≠ a) (hA : pderiv r A = 0) (hm : 0 < m) :
    pd r m (-(A*p r^(m-1)*p a) - A*p r^(m-1)*p r) = -(A*m.factorial) := by
  rw [show -(A*p r^(m-1)*p a) = (-A*p a)*p r^(m-1) by ring,
    mul_assoc A _ (p r),← pow_succ,Nat.sub_add_cancel hm,pd_sub,
    pd_const_mul (show pderiv r (-A*p a) = 0 by
      rw [pderiv_mul,map_neg,hA,p,pderiv_X_of_ne hr.symm];simp),pd_const_mul hA,
    pd_pow,show pd r m (p r^(m-1)) = 0 from
      by simpa only [Nat.sub_add_cancel hm] using pd_higher r (m-1),mul_zero,zero_sub]

theorem same_slopes (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
    (ht : Same k x y) (i : Fin m) : slope (a-k) (y i) = slope (a-k) (x i) := by
  have hs := q.slope_sub (x:=x i) (y:=y i) (by simp [p₀.mem_left i]) (by simp [p₀.mem_right i])
  rw [p₀.same,ht i,sub_self,sub_self,add_zero] at hs
  exact sub_eq_zero.mp hs

theorem no_top (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
    (ht : Same k x y) (hd : d+n=m) : mix a (a-k) d n (core l h) = 0 := by
  have hb : a < 2*(a-k) := by have := q.half;omega
  rw [core,mix_sub,mix_top q.left hb (hd.trans q.lenL.symm),
    mix_top q.right hb (hd.trans q.lenR.symm),sel,sel,← p₀.left,← p₀.right,
    Multiset.map_map,Multiset.map_map]
  simp only [Function.comp_def,same_slopes q p₀ ht,sub_self]

theorem same_large (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
    (b : Book a m s k l h u v (rate a k) w 1 0) (ht : Same k x y) : (m-1)*k < w := by
  by_contra! hw
  have hm : 0 < m := by have := q.three;omega
  let i : Fin m := ⟨0,hm⟩
  have hh := congrArg (pd (a-k) m) (lift_low_same q p₀ b i (ht i) hw)
  have hz : pd (a-k) m (core l h) = 0 := no_top q p₀ ht (d:=0) (by omega)
  rw [headTerm,pd_part b.free.z,hz,show part (rate a k) w 0 = 0 by simp [part],
    pd_cancel (show a-k ≠ a by have := q.positive; have := q.half;omega) (lead_pd q p₀ i) hm] at hh
  exact neg_ne_zero.mpr (mul_ne_zero (lead_ne q p₀ i)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))) hh.symm

end StanleyM3.Cross
end

-- === StanleyM3.Cross.High ===
section
/-! Both high lifts have the same nonzero zᴺ coefficient and no x. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset

variable {a m s c k w ε η : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j : Fin m} {A B F G : R}

variable {n r d : ℕ}

structure High (a m k w : ℕ) (l h : Multiset RTree) : Prop where
  form : ∃ A B : R, Pure w A ∧ Pure w B ∧ A ≠ 0 ∧ pderiv (a-k) A = 0 ∧
    headTerm a k w l h = A*p (a-k)^(m-1) + B*p (a-k)^m

theorem high_lift (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
    (b : Book a m s k l h u v (rate a k) w 1 0) (hw : (m-1)*k < w) :
    High a m k w l h := by
  have hm : 0 < m := by have := q.three;omega
  let i : Fin m := ⟨0,hm⟩
  constructor
  by_cases ht : tag k (y i) = tag k (x i)
  · refine ⟨rowLead k x y i,0,lead_pure q p₀ b i,by simp [Pure],lead_ne q p₀ i,
      lead_pd q p₀ i,?_⟩
    rw [lift_high_same q p₀ b i ht hw,zero_mul,add_zero]
  refine ⟨rowLead k x y i,rowLead k x y i,lead_pure q p₀ b i,lead_pure q p₀ b i,
    lead_ne q p₀ i,lead_pd q p₀ i,?_⟩
  rw [lift_high_different q p₀ b i ht hw,mul_assoc _ _ (p (a-k)),← pow_succ,Nat.sub_add_cancel hm]

theorem layer_self (hh : Pure n F) : layer F n = F := by
  rw [layer,hh,coeff_C_mul_X_pow,ite_eq_left rfl]

theorem High.slice (g : High a m k w l h) (hm : 0 < m) (hk : k < a) :
    ∃ A, Pure w A ∧ A ≠ 0 ∧ pderiv (a-k) A = 0 ∧
      layer (headTerm a k w l h) (w+(m-1)*(a-k)) = A*p (a-k)^(m-1) := by
  obtain ⟨A,B,hA,hB,hn,hp,he⟩ := g.form
  refine ⟨A,hA,hn,hp,?_⟩
  have hh := Nat.mul_lt_mul_of_pos_right (show m-1 < m by omega) (show 0 < a-k by omega)
  rw [he,Connected.layer_add,layer_self (pure_mul hA (pure_mark _ _)),
    layer_pure_zero (pure_mul hB (pure_mark _ _)) (by omega),add_zero]

theorem High.pderiv_zero (g : High a m k w l h) (ha : w < a) (hk : 0 < k) :
    pderiv a (headTerm a k w l h) = 0 := by
  obtain ⟨A,B,hA,hB,_,_,he⟩ := g.form
  have hh (n : ℕ) : pderiv a (p (a-k)^n) = 0 := by
    rw [MvPolynomial.pderiv_pow,p,pderiv_X_of_ne (show a-k ≠ a by omega),mul_zero]
  rw [he,map_add,pderiv_mul,pderiv_mul,hh,hh,pure_fixed hA ha,pure_fixed hB ha]
  simp

theorem High.detect (g : High a m k w l h) (hm : 0 < m) (hk : k < a) :
    layer (pd (a-k) (m-1) (headTerm a k w l h)) w ≠ 0 := by
  obtain ⟨A,_,hn,hp,he⟩ := g.slice hm hk
  have hh := congrArg (pd (a-k) (m-1)) he
  rw [pd_layer,ite_eq_left (Nat.le_add_left _ _),Nat.add_sub_cancel,
    pd_const_mul hp,pd_pow] at hh
  exact hh.trans_ne (mul_ne_zero hn (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))

theorem High.lower (g : High a m k w l h) (q : Mixed a m s c k l h u v)
    (b : Book a m s k l h u v (rate a k) w 1 0) (hw : w < gap l h u v) :
    (m-1)*k+s < w := by
  have hk : k < a := by have := q.half;omega
  obtain ⟨A,_,hn,_,he⟩ := g.slice (by have := q.three;omega) hk
  have ht := head_low q b hw
  have h₂ : (m-1)*(a-k)+(m-1)*k=(m-1)*a := by rw [← Nat.left_distrib,Nat.sub_add_cancel hk.le]
  by_contra! hb
  exact (he.trans_ne (mul_ne_zero hn (pow_ne_zero _ (zp _).ne_zero)))
    (layers_agree ht (by omega))

theorem High.smaller (g : High a m k w l h) (q : Mixed a m s c k l h u v)
    (b : Book a m s k l h u v (rate a k) w 1 0) (hw : w < gap l h u v) : u = v := by
  by_contra he
  have := g.lower q b hw
  have := (q.gap_small he).1
  omega

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Precision ===
section
/-! Differentiating in either free coordinate preserves the precision of
the leading coefficient. The auxiliary costs on index 0 disappear on cut rows. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical

variable {a m s c k w i j n e r : ℕ} {l h u v t : Multiset RTree} {x y z : RTree}
variable {A B F G : R}

open HFT (cut)
open Pairing (CostLow)

theorem zero_cost_pd {d : ℕ → ℕ} (hd : d r = 0) (hn : CostLow d n F) (j : ℕ) :
    CostLow d n (pd r j F) := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    have he := ih.pd r
    rwa [pd_succ,← show n-d r=n by omega]

theorem next_cost {d : ℕ → ℕ} (hn : CostLow d n F) (he : part d n F = 0) :
    CostLow d (n+1) F := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hh
  · exact he
  exact X_pow_dvd_iff.mp hn i hh

theorem cut_pd (h : cut a F = F) (hp : 0 < r) (hr : r ≤ a) (n : ℕ) :
    cut a (pd r n F) = pd r n F := by
  induction n with
  | zero => exact h
  | succ n ih => rw [pd_succ,← deriv_cut _ hp hr,ih]

theorem cut_core (q : Pair a m s l h u v) : cut a (core l h) = core l h := by
  rw [core,map_sub,forest_cut (fun x hx => (q.left _ hx).le),
    forest_cut (fun x hx => (q.right _ hx).le)]

theorem price_original (hf : cut a F = F) (hn : CostLow (rate a k) n F) : Agree n F 0 := by
  have hh : CostLow (price a k 0) n F := by
    rw [CostLow,← rate_price hf]
    exact hn
  exact hh.original (price_le (Nat.zero_le _))

theorem part_detect {d : ℕ → ℕ} (he : layer (part d w F) i ≠ 0) : layer F i ≠ 0 := by
  intro hz
  apply he
  rw [part,(cost_graded d).comm,hz,map_zero,coeff_zero]

variable (q : Mixed a m s c k l h u v) (b : Book a m s k l h u v (rate a k) w 1 0)
include q b

theorem precision (i j : ℕ) : Agree w (mix a (a-k) i j (core l h)) 0 := by
  have hp : 0 < a-k := by have := q.half;omega
  exact price_original (cut_pd (cut_pd (cut_core q.toPair) q.pos le_rfl i) hp (Nat.sub_le _ _) j)
    (zero_cost_pd b.free.z (zero_cost_pd b.free.x b.big i) j)

theorem more (i : ℕ) (j : ℕ) (he : mix a (a-k) i j (headTerm a k w l h) = 0) :
    Agree (w+1) (mix a (a-k) i j (core l h)) 0 := by
  have hp : 0 < a-k := by have := q.half;omega
  rw [mix,headTerm,pd_part b.free.x,pd_part b.free.z] at he
  exact price_original (cut_pd (cut_pd (cut_core q.toPair) q.pos le_rfl i) hp (Nat.sub_le _ _) j)
    (next_cost (zero_cost_pd b.free.z (zero_cost_pd b.free.x b.big i) j) he)

theorem High.precision_x (g : High a m k w l h) (hw : w < a) (j : ℕ) :
    Agree (w+1) (mix a (a-k) 1 j (core l h)) 0 := by
  apply more q b
  change pd (a-k) j (pderiv a (headTerm a k w l h)) = 0
  rw [g.pderiv_zero hw q.positive,pd_zero_poly]

theorem High.precision_z (g : High a m k w l h) :
    Starts w (mix a (a-k) 0 (m-1) (core l h)) := by
  have hh := g.detect (by have := q.three;omega) (by have := q.half;omega)
  rw [headTerm,pd_part b.free.z] at hh
  exact ⟨precision q b _ _,part_detect hh⟩

theorem High.top_zero (g : High a m k w l h) (hw : w < gap l h u v) :
    mix a (a-k) 1 (m-1) (core l h) = 0 := by
  have hv := g.precision_x q b (hw.trans q.gap_lt) (m-1)
  apply hv.eq_of_bound _ (by simp)
  have hr : a < 2*(a-k) := by have := q.half;omega
  have hm : 1+(m-1) = m := by have := q.three;omega
  rw [core,mix_sub,mix_top q.left hr (hm.trans q.lenL.symm),mix_top q.right hr (hm.trans q.lenR.symm),
    map_sub,map_nsmul,map_nsmul]
  have ht (t : Multiset RTree) (h₀ : ∀ z ∈ t, z.order = a) :
      (wt (sel (slope (a-k)) t (m-1))).natDegree ≤ (m-1)*k :=
    sel_bound (fun x hx => (slope_bound (h₀ x hx) _).trans (by have := q.half;omega)) _
  have hl := g.lower q b hw
  apply (natDegree_sub_le ..).trans_lt
  apply max_lt_iff.mpr
  exact ⟨(natDegree_smul_le ..).trans_lt ((ht l q.left).trans_lt (by omega)),
    (natDegree_smul_le ..).trans_lt ((ht h q.right).trans_lt (by omega))⟩

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Window ===
section
/-! First completion. Earlier positions are common, hence their derivatives
are multiples of the top derivative. The mixed completion recurrence then
excludes the full intermediate interval through mk+s. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset

variable {a m s c k w ε η : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j : Fin m} {A B F G : R}

theorem prepared (q : Mixed a m s c k l h u v) : Prepared a (a-k) l h u v := by
  apply q.prepared q.failure.pref
  have hh := q.failure.before.marks
  rwa [Nat.sub_add_cancel q.positive] at hh

theorem full_mix (q : Pair a m s l h u v) (he : u = v) (hs : s < a-k) (d n : ℕ) :
    mix a (a-k) d n (delta l h u v) = mix a (a-k) d n (core l h)*forest u := by
  have h₀ (w) (hw : w ∈ u) := ((order_le_total hw).trans_eq q.totL).trans_lt hs
  rw [delta,← he,mix_sub,mix_forest h₀ (Nat.sub_le _ _),mix_forest h₀ (Nat.sub_le _ _),
    core,mix_sub,sub_mul]

theorem complete_weight (hm : 0 < m) (hk : k ≤ a) :
    (m-1)*(a-k)+(a-k)+m*k = m*a := by
  rw [← Nat.succ_mul,show (m-1).succ=m by omega,← Nat.left_distrib,Nat.sub_add_cancel hk]

variable (q : Mixed a m s c k l h u v) (p₀ : Aligned k l h x y)
  (b : Book a m s k l h u v (rate a k) w 1 0)
include q b

theorem High.small_total (g : High a m k w l h) (hw : w < gap l h u v) : s < a-k := by
  have hh := g.lower q b hw
  have hm := q.three
  have hk := Nat.le_mul_of_pos_left k (show 0 < m-1 by omega)
  have ha := hw.trans q.gap_lt
  omega

theorem High.full_start (g : High a m k w l h) (hw : w < gap l h u v) :
    Starts w (mix a (a-k) 0 (m-1) (delta l h u v)) := by
  rw [full_mix q.toPair (g.smaller q b hw) (g.small_total q b hw)]
  simpa only [add_zero] using (g.precision_z q b).mul (forest_start u)

theorem High.completed (g : High a m k w l h) (hw : w < gap l h u v) : m*k+s < w := by
  by_contra! hz
  have he := g.smaller q b hw
  have hs := g.small_total q b hw
  have hk := q.positive
  have hh := q.half
  have hc := complete_weight (by have := q.three;omega : 0 < m) (by omega : k ≤ a)
  have h₁ : mix a (a-k) (0+1) (m-1) (delta l h u v) = 0 := by
    rw [full_mix q.toPair he hs,g.top_zero q b hw,zero_mul]
  have hp := (prepared q).mix_prefix q.toPair (by omega) (by omega) (k:=w+1)
    (by rw [zero_mul];omega) h₁ (fun _ => by
      rw [full_mix q.toPair he hs]
      exact (g.precision_x q b (hw.trans q.gap_lt) _).vanish_left _)
  exact (g.full_start q b hw).2 (layers_agree hp (by omega))

include p₀

theorem same_window (ht : Same k x y) : u = v ∧ m*k+s+2 ≤ w := by
  have hw := gap_strict q p₀ b
  have g := high_lift q p₀ b (same_large q p₀ b ht)
  have he := g.smaller q b hw
  have hs := g.small_total q b hw
  refine ⟨he,?_⟩
  have hl := g.completed q b hw
  by_contra! hb
  have hm := q.three
  have hh := q.half
  have hv : pd (a-k) m (delta l h u v) = 0 := by
    change mix a (a-k) 0 m (delta l h u v) = 0
    rw [full_mix q.toPair he hs,no_top q p₀ ht (by omega),zero_mul]
  have hv' := pd_complete (delta l h u v) (show 0 < a-k by omega)
    (show m*(a-k) ≤ m*a+s+1 from (Nat.mul_le_mul_left m (Nat.sub_le _ _)).trans (by omega))
  rw [zero_delta q.toPair,pd_zero_poly,hv,show complete _ 0 = 0 by simp [complete,layer], add_zero,show m*a+s+1-m*(a-k) = w by
      rw [Nat.mul_sub]; have := Nat.mul_le_mul_left m (by omega : k ≤ a);omega,
    nsmul_eq_mul] at hv'
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega : m ≠ 0)) (g.full_start q b hw).2 hv'.symm

theorem different_window (ht : Different k x y) :
    w ≤ (m-1)*k ∧ ∀ i, headTerm a k w l h = -(rowLead k x y i * p (a-k)^(m-1) * p a) := by
  have hw : w ≤ (m-1)*k := by
    by_contra! hh
    have hv := (high_lift q p₀ b hh).completed q b (gap_strict q p₀ b)
    have hm := q.three
    let i : Fin m := ⟨0,by omega⟩
    have h₀ := row_sum q p₀ b i
    rw [q.tag_diff (p₀.mem_left i) (p₀.mem_right i) (ht i)] at h₀
    have h₁ := (row_bounds q p₀ i).1
    have h₂ := Nat.mul_le_mul_left (m-1) (Nat.sub_le k 1)
    have h₃ : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
    omega
  exact ⟨hw,fun i => lift_low_different q p₀ b i (ht i) hw⟩

theorem same_diagonal (ht : Same k x y) (i : Fin m) :
    k+s+m+1 ≤ rho (x i) (y i) ∧ rho (x i) (y i)+(m-1)*k < a := by
  have hw := (same_window q p₀ b ht).2
  have hm := q.three
  have hk := q.positive
  have h₁ := row_sum q p₀ b i
  obtain ⟨h₂,h₃⟩ := row_bounds q p₀ i
  have h₄ : (m-1)*(k-1)+(m-1) = (m-1)*k := by
    rw [← Nat.mul_succ,show (k-1).succ=k by omega]
  have h₅ : (m-1)*k+k=m*k := by rw [← Nat.succ_mul,show (m-1).succ=m by omega]
  have := q.gap_lt
  omega

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Power ===
section
/-! A weighted congruence on the original product gives all lower moments,
even after translation by an arbitrary common baseline. This also applies
before cancellation of the smaller forests. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset

variable {a m s c k w ε η : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j : Fin m} {A B F G : R}

open Pairing (CostLow)
open Moments (rootsPoly)
variable {n L d r j : ℕ} {D : ℕ → ℕ}

def reduced (D : ℕ → ℕ) (n : ℕ) : R →+* Jet n :=
  (Ideal.Quotient.mk (truncation n)).comp (cost D).toRingHom

theorem reduced_eq : reduced D n F = 0 ↔ CostLow D n F := by
  change Ideal.Quotient.mk (truncation n) (cost D F) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  rfl

theorem mark_zero (hd : D a = 0) (hh : CostLow D n F) :
    (mark a F).map (reduced D n) = 0 := by
  ext i
  rw [coeff_map,coeff_zero]
  exact reduced_eq.mpr ((cost_fit hd _).mp hh i)

theorem mark_forest {S : Type} [CommRing S] (π : R →+* S)
    (ho : ∀ z ∈ l, z.order = a) (hx : univ.val.map x = l) (B : R) :
    ((mark a (forest l)).map π).comp (X + C (π (p a-B))) =
      rootsPoly (fun i => π (B-(x i).Q)) := by
  have h : mark a (forest l) = ∏ i, (X + C (tailQ (x i))) := by
    rw [forest,map_multiset_prod,← hx,Multiset.map_map,Multiset.map_map]
    change (∏ i,mark a (x i).Q) = _
    apply prod_congr rfl
    intro i hi
    exact marked_Q (ho _ (by rw [← hx];exact Multiset.mem_map_of_mem _ (mem_val.mpr hi)))
  rw [h,Polynomial.map_prod,Polynomial.prod_comp]
  change _ = ∏ i, (X-C (π (B-(x i).Q)))
  apply prod_congr rfl
  intro i hi
  have ht := ho (x i) (by rw [← hx];exact Multiset.mem_map_of_mem _ (mem_val.mpr hi))
  rw [Polynomial.map_add,Polynomial.map_X,Polynomial.map_C,add_comp,X_comp,C_comp,
      tailQ,ht,map_sub,map_sub,map_sub,map_sub,map_sub,map_sub]
  ring

def centered (B : R) (x : RTree) : R := B-x.Q

theorem translated (q : Pair a m s l h u v) (p₀ : Aligned k l h x y)
    (hd : D a = 0) (hh : CostLow D n (core l h)) (B : R) :
    rootsPoly (fun i => reduced D n (centered B (x i))) =
      rootsPoly (fun i => reduced D n (centered B (y i))) := by
  have he := mark_zero hd hh
  rw [core,map_sub,Polynomial.map_sub,sub_eq_zero] at he
  unfold centered
  rw [← mark_forest _ q.left p₀.left,← mark_forest _ q.right p₀.right,he]

def sumDiff (x y : Fin m → RTree) (f : RTree → R) :=
  (∑ i, f (x i)) - ∑ i, f (y i)

theorem power_cost (q : Pair a m s l h u v) (p₀ : Aligned k l h x y)
    (hd : D a = 0) (hh : CostLow D n (core l h)) (B : R) (hj : j < m) :
    CostLow D n (sumDiff x y (fun z => (centered B z)^j)) := by
  rw [← reduced_eq,sumDiff,map_sub,map_sum,map_sum,sub_eq_zero]
  simp only [map_pow]
  exact Moments.powers_of_constant (x:=fun i => reduced D n (centered B (x i)))
    (y:=fun i => reduced D n (centered B (y i))) (a:=0) (by
    rw [translated q p₀ hd hh B,sub_self,map_zero]) hj

theorem power_precision (q : Pair a m s l h u v) (hd : D a = 0)
    (hc : ∀ x ∈ l, ∀ y ∈ h, CostLow D k (tailQ y - tailQ x)) :
    CostLow D (m*k) (core l h) := by
  obtain ⟨z,hz⟩ := q.exists_left
  have h₀ := dvd_eval (q.cost_delta D hz (hc z hz)) (cost D (p a))
  rw [transformed,cost_full] at h₀
  exact (q.cost_parts hd h₀).2

end StanleyM3.Cross
end

-- === StanleyM3.Cross.Differentiate ===
section
/-! Differentiating the moment congruences directly in the two marks
replaces polarization. Mutual exclusion makes both slope columns constant
in these variables, including at the reference row. -/
namespace StanleyM3.Cross
open Polynomial RTree M3 StanleyM3.Path
open HighCol (At Rows scaled cross tangent)
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
open scoped Classical
open Finset

variable {a m s c k w ε η : ℕ} {l h u v : Multiset RTree}
variable {x y : Fin m → RTree} {i j : Fin m} {A B F G : R}

open Pairing (CostLow)
variable {n L r d e t p' b j : ℕ} {D : ℕ → ℕ} {f g z : RTree → R}

theorem drop_const (he : 0 < b) (h : CostLow D n ((b:R)*F)) : CostLow D n F := by
  apply cancel_cost (g := C (b:R)) (by rw [coeff_C_zero];exact Nat.cast_ne_zero.mpr he.ne')
  rw [mul_comm]
  simpa only [CostLow,map_mul,map_natCast] using h

theorem replace_power (p₀ : Aligned k l h x y)
    (hf : ∀ z ∈ l+h, pderiv r (f z) = g z)
    (hz : ∀ w ∈ l+h, pderiv r (z w) = 0)
    (h₀ : CostLow D n (sumDiff x y (fun i => (f i)^(j+1)*z i))) :
    CostLow D (n-D r) (sumDiff x y (fun i => (f i)^j*(g i*z i))) := by
  have ha (i : RTree) (hi : i ∈ l+h) :
      pderiv r (f i ^(j+1)*z i) = ((j+1:ℕ):R)*(f i^j*(g i*z i)) := by
    rw [pderiv_mul,MvPolynomial.pderiv_pow,Nat.add_sub_cancel,hf _ hi,hz _ hi]
    ring
  have hh := h₀.pd r
  apply drop_const (show 0 < j+1 by omega)
  unfold sumDiff at *
  rw [map_sub,map_sum,map_sum] at hh
  rw [mul_sub,mul_sum,mul_sum,← show (∑ i,pderiv r (f (x i)^(j+1)*z (x i))) =
      ∑ i, ((j+1:ℕ):R)*(f (x i)^j*(g (x i)*z (x i))) from
        sum_congr rfl fun i _ => ha _ (by simp [p₀.mem_left i]),
    ← show (∑ i,pderiv r (f (y i)^(j+1)*z (y i))) =
      ∑ i, ((j+1:ℕ):R)*(f (y i)^j*(g (y i)*z (y i))) from
        sum_congr rfl fun i _ => ha _ (by simp [p₀.mem_right i])]
  exact hh

theorem replace_many (p₀ : Aligned k l h x y)
    (hf : ∀ z ∈ l+h, pderiv r (f z) = g z)
    (hg : ∀ z ∈ l+h, pderiv r (g z) = 0)
    (hz : ∀ w ∈ l+h, pderiv r (z w) = 0)
    (h₀ : CostLow D n (sumDiff x y (fun i => (f i)^(j+t)*z i))) :
    CostLow D (n-t*D r) (sumDiff x y (fun i => (f i)^j*(g i^t*z i))) := by
  induction t generalizing j with
  | zero => simpa using h₀
  | succ t ih =>
    rw [show j + (t+1)=j+1+t by omega] at h₀
    have hh := replace_power (z:=fun i => g i^t*z i) p₀ hf (by
      intro i hi
      rw [pderiv_mul,MvPolynomial.pderiv_pow,hg i hi,hz i hi,mul_zero,
        zero_mul,mul_zero,zero_add]) (ih h₀)
    rw [Nat.succ_mul,← Nat.sub_sub]
    simpa only [pow_succ',mul_assoc] using hh

def grad (b : RTree) (r : ℕ) (z : RTree) := slope r b - slope r z

theorem grad_pd (b : RTree) (r : ℕ) (z : RTree) :
    pderiv r (centered b.Q z) = grad b r z := by rw [centered,map_sub];rfl

theorem grad_const {b z : RTree} (hb : b.order = a) (hz : z.order = a) (hr : a < r+d) (hd : 0 < d) :
    pderiv d (grad b r z) = 0 := by
  rw [grad,map_sub,Connected.pderiv_of_degree ((slope_bound hb r).trans_lt (by omega)),
    Connected.pderiv_of_degree ((slope_bound hz r).trans_lt (by omega)),sub_self]

theorem weighted_moment (q : Pair a m s l h u v) (p₀ : Aligned k l h x y)
    {z : RTree} (hz : z.order = a) (hr : a < 2*r) (hd : a < 2*d)
    (hx : D a = 0) (h₀ : CostLow D n (core l h)) (hj : j+t+e < m) :
    CostLow D (n-t*D r-e*D d) (sumDiff x y (fun w =>
      (centered z.Q w)^j * ((grad z d w)^e*(grad z r w)^t))) := by
  apply replace_many (g:=grad z d) (z:=fun i => grad z r i ^ t) p₀ (fun i _ => grad_pd z d i)
    (fun _ hi => grad_const hz (q.maximal _ hi) (by omega) (by omega))
    (fun i hi => by rw [MvPolynomial.pderiv_pow,grad_const hz (q.maximal _ hi)
      (show a < r+d by omega) (by omega),mul_zero])
  have h₁ := power_cost q p₀ hx h₀ z.Q (show j+e+t < m by omega)
  have h₂ := replace_many (z:=fun _ => 1) (g:=grad z r) (j:=j+e) (t:=t) (n:=n) (D:=D)
    p₀ (fun i _ => grad_pd z r i)
    (fun _ hi => grad_const hz (q.maximal _ hi) (by omega) (by omega))
    (fun _ _ => MvPolynomial.pderiv_one) (by simpa using h₁)
  simpa only [mul_one] using h₂

theorem normal_moment (q : Pair a m s l h u v) (p₀ : Aligned k l h x y)
    {z : RTree} (hz : z.order = a) (hr : a < 2*r) (hd : a < 2*d)
    (hx : D a = 0) (hl : ∀ i, D i ≤ i)
    (h₀ : CostLow D n (core l h)) (hj : j+t+e < m) :
    Agree (n-t*D r-e*D d) (sumDiff x y (fun w =>
      (centered z.Q w)^j * ((grad z d w)^e*(grad z r w)^t))) 0 :=
  (weighted_moment q p₀ hz hr hd hx h₀ hj).original hl

end StanleyM3.Cross
end

end
