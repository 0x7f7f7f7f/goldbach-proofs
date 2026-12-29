import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Irreducible

/- Base -/
section

end

/- Jet -/
section
namespace LiuTriple
open PowerSeries
variable {k : Type} [Field k] {n r l : ℕ}
noncomputable def jet (a : Fin n → k) : PowerSeries k := ∑ i, C (a i) * X ^ i.val
def lead (a : Fin n → k) := ∃ i : Fin n, i.val = 0 ∧ a i ≠ 0
theorem coeff_jet (a : Fin n → k) (i : Fin n) : coeff i.val (jet a) = a i := by
  simp [jet,map_sum,Fin.val_inj]
theorem truncate (n : ℕ) (u : PowerSeries k) :
    ∃ a : Fin n → k,X ^ n ∣ u - jet a := by
  refine ⟨fun i => coeff i.val u,X_pow_dvd_iff.mpr ?_⟩
  intro m hm
  rw [map_sub,coeff_jet _ (⟨m,hm⟩ : Fin n),sub_self]
theorem match_jet (a b : Fin r → k) (h : n ≤ r) :
    X ^ n ∣ jet a - jet b ↔ ∀ i : Fin n,a (Fin.castLE h i) = b (Fin.castLE h i) := by
  rw [X_pow_dvd_iff]
  constructor
  · intro H i
    have h' := H i.val i.isLt
    erw [map_sub,coeff_jet a (Fin.castLE h i),coeff_jet _ (Fin.castLE h i),sub_eq_zero] at h'
    exact h'
  · intro H m hm
    let i := Fin.castLE h (⟨m,hm⟩ : Fin n)
    erw [map_sub,coeff_jet a i,coeff_jet _ i,sub_eq_zero]
    exact H ⟨m,hm⟩
theorem unique_jet (a b : Fin r → k) :
    X ^ r ∣ jet a - jet b ↔ a = b := by
  rw [match_jet a b le_rfl]
  exact funext_iff.symm
theorem unit_jet (a : Fin r → k) (hr : 0 < r) :
    IsUnit (jet a) ↔ lead a := by
  let i : Fin r := ⟨0,hr⟩
  rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,← coeff_zero_eq_constantCoeff,coeff_jet a i]
  refine ⟨fun h => ⟨i,rfl,h⟩,?_⟩
  rintro ⟨j,hj,h⟩
  exact (show j = i from Fin.ext hj) ▸ h
theorem shift (u : PowerSeries k) : X ^ r ∣ u * X ^ l ↔ X ^ (r-l) ∣ u := by
  rcases le_total l r with h|h
  · conv => lhs;lhs;rw [←Nat.sub_add_cancel h,pow_add]
    exact mul_dvd_mul_iff_right (pow_ne_zero l X_ne_zero)
  · rw [Nat.sub_eq_zero_of_le h,pow_zero]
    exact iff_of_true (dvd_mul_of_dvd_right (pow_dvd_pow X h) u) (one_dvd u)
end LiuTriple
end

/- Topo -/
section
namespace LiuTriple
open MvPolynomial
variable {k I Y : Type} [Field k] [IsAlgClosed k] [TopologicalSpace Y]
def poly (f : (I → k) → Y) :=
  ∀ D : Set Y, (IsClosed D → ∀ z, (f z ∉ D →
    ∃ P : MvPolynomial I k, MvPolynomial.eval z P ≠ 0 ∧
      ∀ x, (f x ∈ D → MvPolynomial.eval x P = 0)))
theorem common {P Q : MvPolynomial I k} (hp : P ≠ 0) (hq : Q ≠ 0) :
    ∃ x : I → k,eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply mul_ne_zero hp hq
  apply MvPolynomial.funext
  intro x
  rw [map_mul,map_zero]
  by_cases he : eval x P = 0
  · rw [he,zero_mul]
  · rw [h x he,mul_zero]
theorem nzpoly {P : MvPolynomial I k} {x : I → k} (h : eval x P ≠ 0) : P ≠ 0 := by
  rintro rfl
  exact h (map_zero _)
variable {f : (I → k) → Y}
theorem irred (h : poly f) : IsIrreducible (closure (Set.range f)) := by
  apply IsIrreducible.closure
  refine ⟨⟨f 0,0,rfl⟩,?_⟩
  rintro u v hu hv ⟨_,⟨a,rfl⟩,ha⟩ ⟨_,⟨b,rfl⟩,hb⟩
  obtain ⟨P,hp,ep⟩ := h _ hu.isClosed_compl a (by simpa using ha)
  obtain ⟨Q,hq,eq⟩ := h _ hv.isClosed_compl b (by simpa using hb)
  obtain ⟨x,px,qx⟩ := common (nzpoly hp) (nzpoly hq)
  exact ⟨f x,⟨x,rfl⟩,by by_contra hh;exact px (ep x hh),by by_contra hh;exact qx (eq x hh)⟩
theorem dense (h : poly f) (i : I) {D : Set Y} (hd : IsClosed D)
    (hi : ∀ x,x i ≠ 0 → f x ∈ D) : ∀ x,f x ∈ D := by
  intro x
  by_contra hx
  obtain ⟨P,hp,ep⟩ := h D hd x hx
  obtain ⟨y,py,hy⟩ := common (nzpoly hp) (show (X i : MvPolynomial I k) ≠ 0 from X_ne_zero i)
  rw [eval_X] at hy
  exact py (ep y (hi y hy))
end LiuTriple
end

/- Reg -/
section
namespace LiuTriple
open PowerSeries
variable {k K : Type} [Field k] [Field K] [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
noncomputable abbrev inc (k K : Type) [Field k] [Field K] [Algebra (PowerSeries k) K] :=
  algebraMap (PowerSeries k) K
noncomputable abbrev reg (k K : Type) [Field k] [Field K] [Algebra (PowerSeries k) K] :=
  (inc k K).range
noncomputable abbrev t (k K : Type) [Field k] [Field K] [Algebra (PowerSeries k) K] := inc k K X
theorem tn (k K : Type) [Field k] [Field K] [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K] :
    t k K ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries k) K)).mpr X_ne_zero
theorem regular (n : ℕ) (u : PowerSeries k) :
    inc k K u / t k K ^ n ∈ reg k K ↔ X ^ n ∣ u := by
  change (∃ a,inc k K a = _) ↔ _
  simp only [eq_div_iff (pow_ne_zero n (tn k K))]
  simp only [t,←map_pow,←map_mul,
    (IsFractionRing.injective (PowerSeries k) K).eq_iff]
  exact ⟨fun ⟨a,h⟩ => ⟨a,h.symm.trans (mul_comm _ _)⟩,
    fun ⟨a,h⟩ => ⟨a,(mul_comm _ _).trans h.symm⟩⟩
theorem pol {n : ℕ} (a : Fin n → k) :
    (∑ i,inc k K (C (a i)) * t k K ^ i.val) = inc k K (jet a) := by
  simp [jet,t]
theorem pole {r : ℕ} (a b : Fin r → k) :
    inc k K (jet a) / t k K ^ r - inc k K (jet b) / t k K ^ r ∈ reg k K ↔ a = b := by
  rw [←sub_div,←map_sub,regular,unique_jet]
theorem tailPole {r l : ℕ} (a b : Fin r → k) :
    (inc k K (jet a) / t k K ^ r - inc k K (jet b) / t k K ^ r) * t k K ^ l ∈ reg k K ↔
     ∀ i : Fin (r-l),a (Fin.castLE (Nat.sub_le r l) i) = b (Fin.castLE (Nat.sub_le r l) i) := by
  rw [←sub_div,div_mul_eq_mul_div,←map_sub,show t k K ^ l = inc k K (X^l) by rw [map_pow],
    ←map_mul,regular,shift,match_jet _ _ (Nat.sub_le r l)]
end LiuTriple
end

/- Lattice -/
section
namespace LiuTriple
variable {K : Type} [Field K] (S : Subring K) {T : K}
def low (L A B : K) : Set (Fin 3 → K) :=
  {v | v 0 / L ∈ S ∧ v 1 + A * v 0 ∈ S ∧ v 2 + A * v 1 + (A^2 + B) * v 0 ∈ S}
def high (T p : K) : Set (Fin 3 → K) :=
  {v | (v 0 + T*p*v 1 + (T*p)^2*v 2) / T^2 ∈ S ∧ T*v 1 ∈ S ∧ T*v 2 ∈ S}
theorem sublow {L A B D : K} (hl : L ≠ 0) (h : (D-B)*L ∈ S) : low S L A B ⊆ low S L A D := by
  rintro v ⟨h₀,h₁,h₂⟩
  refine ⟨h₀,h₁,?_⟩
  convert S.add_mem h₂ (S.mul_mem h h₀) using 1
  field_simp
  ring
theorem loweq {L A B C D : K} (hl : L ≠ 0) (hu : A-C ∈ S → A=C) :
    low S L A B = low S L C D ↔ A-C ∈ S ∧ (B-D)*L ∈ S := by
  constructor
  · intro h
    have hv : ![0,1,-C] ∈ low S L C D := by simp [low]
    rw [←h] at hv
    have hac : A-C ∈ S := by simpa [sub_eq_add_neg,add_comm] using hv.2.2
    obtain rfl := hu hac
    have hw : ![L,-(A*L),-(A * (-(A*L)) + (A^2+D)*L)] ∈ low S L A D := by
      refine ⟨by simp [hl],by simp,?_⟩
      change -(A * (-(A*L)) + (A^2+D)*L) + A * (-(A*L)) + (A^2+D)*L ∈ S
      convert S.zero_mem using 1
      ring
    rw [←h] at hw
    refine ⟨hac,?_⟩
    have hh := hw.2.2
    change -(A * (-(A*L)) + (A^2+D)*L) + A * (-(A*L)) + (A^2+B)*L ∈ S at hh
    convert hh using 1
    ring
  · rintro ⟨ha,hb⟩
    obtain rfl := hu ha
    exact Set.Subset.antisymm (sublow S hl (by rw [← neg_sub B D,neg_mul];exact S.neg_mem hb)) (sublow S hl hb)
theorem higheq {p q : K} (ht : T ≠ 0) (h : high S T p = high S T q) :
    (p-q)/T^2 ∈ S := by
  have hv : ![-q,T⁻¹,0] ∈ high S T q := by
    simp [high,mul_right_comm T q,ht]
  rw [←h] at hv
  simpa [mul_right_comm T p,ht,sub_eq_add_neg,add_comm] using hv.1
end LiuTriple
end

/- Move -/
section
namespace LiuTriple
variable {K : Type} [Field K] (S : Subring K) {T p u w : K}
set_option maxHeartbeats 1800000 in
theorem changeBasis (ht : T ≠ 0) (rt : T ∈ S) (hp : p ∈ S) (hu : u ∈ S) (hw : w ∈ S) :
    low S 1 (u/T) (w/T) = high S T p ↔ (1-p*u-T*p^2*w)/T^2 ∈ S := by
  constructor
  · intro h
    have hv : ![1,-(u/T),-(w/T)] ∈ low S 1 (u/T) (w/T) := by
      refine ⟨by simp,by simp,?_⟩
      change -(w/T)+(u/T)*(-(u/T))+((u/T)^2+w/T)*1 ∈ S
      convert S.zero_mem using 1
      ring
    rw [h] at hv
    have hm := hv.1
    change (1+T*p*(-(u/T))+(T*p)^2*(-(w/T)))/T^2 ∈ S at hm
    convert hm using 1
    field_simp
    ring
  · intro hc
    have hd : (1-p*u)/T ∈ S := by
      convert S.add_mem (S.mul_mem rt hc) (S.mul_mem (S.pow_mem hp 2) hw) using 1
      field_simp
      ring
    have he : (u-(u^2+T*w)*p)/T^2 ∈ S := by
      convert S.sub_mem (S.mul_mem hu hc) (S.mul_mem (S.mul_mem hw hp) hd) using 1
      field_simp
      ring
    apply Set.Subset.antisymm
    · rintro v ⟨a,b,c⟩
      rw [div_one] at a
      refine ⟨?_,?_,?_⟩
      · convert S.add_mem (S.add_mem (S.mul_mem hc a) (S.mul_mem (S.mul_mem hp hd) b))
          (S.mul_mem (S.pow_mem hp 2) c) using 1
        field_simp
        ring
      · convert S.sub_mem (S.mul_mem rt b) (S.mul_mem hu a) using 1
        field_simp
        ring
      · convert S.sub_mem (S.sub_mem (S.mul_mem rt c) (S.mul_mem hu b)) (S.mul_mem hw a) using 1
        field_simp
        ring
    · rintro v ⟨a,b,c⟩
      refine ⟨?_,?_,?_⟩
      · rw [div_one]
        convert S.sub_mem (S.sub_mem (S.mul_mem (S.pow_mem rt 2) a) (S.mul_mem hp b))
          (S.mul_mem (S.mul_mem rt (S.pow_mem hp 2)) c) using 1
        field_simp
        ring
      · convert S.sub_mem (S.add_mem (S.mul_mem (S.mul_mem rt hu) a) (S.mul_mem hd b))
          (S.mul_mem (S.mul_mem hu (S.pow_mem hp 2)) c) using 1
        field_simp
        ring
      · convert S.add_mem (S.add_mem (S.mul_mem (S.add_mem (S.pow_mem hu 2) (S.mul_mem rt hw)) a)
          (S.mul_mem he b)) (S.mul_mem (S.sub_mem (S.mul_mem hd (S.add_mem S.one_mem (S.mul_mem hp hu)))
          (S.mul_mem hw (S.pow_mem hp 2))) c) using 1
        field_simp
        ring
end LiuTriple
end

/- Unit -/
section
namespace LiuTriple
open PowerSeries
variable {k : Type} [Field k] {r : ℕ} {u w p : PowerSeries k}
theorem divisible_unit {n : ℕ} (D q : PowerSeries k) (hd : IsUnit D) :
    ∃ b : Fin n → k,X ^ n ∣ q - D * jet b := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hd
  obtain ⟨b,hb⟩ := truncate n (v*q)
  refine ⟨b,?_⟩
  convert dvd_mul_of_dvd_right hb D using 1
  rw [mul_sub,←mul_assoc,hv,one_mul]
theorem unit_solve (hr : 0 < r) (hu : IsUnit u) (w : PowerSeries k) :
    ∃ b : Fin (2*r) → k,X ^ (2*r) ∣ u - (u^2 + X^r*w) * jet b := by
  apply divisible_unit
  rw [isUnit_iff_constantCoeff] at *
  simpa [map_pow,zero_pow hr.ne'] using hu.pow 2
theorem reverse_solve (r : ℕ) (hp : IsUnit p) :
    ∃ a b : Fin r → k,X^(2*r) ∣ 1-p*jet a-X^r*p^2*jet b := by
  obtain ⟨a,q,h⟩ := divisible_unit (n:=r) p 1 hp
  obtain ⟨b,d,hd⟩ := divisible_unit (n:=r) (p^2) q (hp.pow 2)
  refine ⟨a,b,d,?_⟩
  rw [h,mul_assoc (X^r) (p^2),←mul_sub,hd,←mul_assoc,←pow_add,two_mul]
theorem unit_detect (hr : 0 < r) (h : X^(2*r) ∣ 1-p*u-X^r*p^2*w) : IsUnit u := by
  obtain ⟨d,h⟩ := h
  have he := congrArg constantCoeff h
  have h2 : 0 < 2*r := by omega
  simp [zero_pow hr.ne',zero_pow h2.ne'] at he
  rw [isUnit_iff_constantCoeff]
  exact isUnit_of_mul_isUnit_right (sub_eq_zero.mp he ▸ isUnit_one)
end LiuTriple
namespace LiuTriple
theorem relation {R : Type} [CommRing R] {T p u w : R} (hu : IsUnit u) :
    T^2 ∣ 1-p*u-T*p^2*w ↔ T^2 ∣ u-(u^2+T*w)*p := by
  constructor
  · rintro ⟨d,h⟩
    have he : 1-p*u = T*(T*d+p^2*w) := by linear_combination h
    refine ⟨u*d-w*p*(T*d+p^2*w),?_⟩
    linear_combination u*h-T*w*p*he
  · rintro ⟨d,h⟩
    obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
    have he : 1-p*u = T*(v*(T*d+w*p)) := by
      linear_combination v*h-(1-p*u)*hv
    refine ⟨p*d+(v*(T*d+w*p))^2,?_⟩
    linear_combination p*h + (1-p*u+T*(v*(T*d+w*p)))*he
end LiuTriple
end

/- Cells -/
section
namespace LiuTriple
open PowerSeries
abbrev J (r : ℕ) := Fin r ⊕ Fin r
variable {k : Type} [Field k] {r : ℕ}
def left (x : J r → k) (i : Fin r) := x (.inl i)
def right (x : J r → k) (i : Fin r) := x (.inr i)
def aff (l : ℕ) (x : J r → k) : Fin r ⊕ Fin (r-l) → k :=
  Sum.elim (left x) (fun i => right x (Fin.castLE (Nat.sub_le r l) i))
theorem aff_surj (l : ℕ) : Function.Surjective (aff (r:=r) (k:=k) l) := by
  intro f
  refine ⟨Sum.elim (fun i => f (.inl i)) (fun j =>
    if h : j.val < r-l then f (.inr ⟨j.val,h⟩) else 0),?_⟩
  funext i
  cases i with
  | inl => rfl
  | inr j => simp [aff,right]
variable (K : Type) [Field K] [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
noncomputable def val {n : ℕ} (a : Fin n → k) :=
  ∑ i,inc k K (C (a i)) * t k K ^ i.val
noncomputable def lo (l : ℕ) (x : J r → k) :=
  low (reg k K) (t k K ^ l) (val K (left x) / t k K ^ r) (val K (right x) / t k K ^ r)
noncomputable def hi (b : Fin (2*r) → k) :=
  let y := t k K^r * val K b
  {v : Fin 3 → K | (v 0+y*v 1+y^2*v 2)/t k K^(2*r) ∈ reg k K ∧
    t k K^r * v 1 ∈ reg k K ∧ t k K^r * v 2 ∈ reg k K}
theorem hi_eq (b : Fin (2*r) → k) : hi K b = high (reg k K) (t k K ^ r) (val K b) := by
  unfold hi high
  rw [show t k K^(2*r)=(t k K^r)^2 by rw [mul_comm 2 r,pow_mul]]
theorem lo_eq (l : ℕ) (x y : J r → k) : lo K l x = lo K l y ↔ aff l x = aff l y := by
  unfold lo val
  simp only [pol]
  rw [loweq _ (pow_ne_zero l (tn k K)) (fun h => by rw [(pole _ _).mp h]),
    pole,tailPole]
  constructor
  · rintro ⟨h,g⟩
    unfold aff
    rw [h]
    exact congrArg (Sum.elim (left y)) (funext g)
  · intro h
    exact ⟨funext fun i => congrFun h (.inl i),fun i => congrFun h (.inr i)⟩
theorem lo_inj : Function.Injective (lo (k:=k) (r:=r) K 0) := by
  intro x y h
  have he := (lo_eq K _ x y).mp h
  funext i
  cases i with
  | inl i => exact congrFun he (.inl i)
  | inr i => exact congrFun he (.inr i)
theorem hi_inj : Function.Injective (hi (k:=k) (r:=r) K) := by
  intro a b h
  rw [hi_eq,hi_eq] at h
  have H := higheq (reg k K) (pow_ne_zero r (tn k K)) h
  unfold val at H
  rw [pol,pol,←map_sub,←pow_mul,mul_comm r 2,regular,unique_jet] at H
  exact H
theorem chart (x : J r → k) (b : Fin (2*r) → k) :
    lo K 0 x = hi K b ↔ X^(2*r) ∣ 1-jet b*jet (left x)-X^r*jet b^2*jet (right x) := by
  rw [hi_eq]
  unfold lo val
  simp only [pol,pow_zero]
  rw [changeBasis (reg k K) (pow_ne_zero r (tn k K)) ⟨X^r,map_pow (inc k K) X r⟩
    ⟨jet b,rfl⟩ ⟨jet (left x),rfl⟩ ⟨jet (right x),rfl⟩,←regular (K:=K)]
  simp only [map_sub,map_one,map_mul,map_pow,t,show 2*r=r*2 by omega,pow_mul]
end LiuTriple
end

/- Glue -/
section
namespace LiuTriple
open PowerSeries
variable {k : Type} [Field k] {r : ℕ} (K : Type) [Field K] [Algebra (PowerSeries k) K] [IsFractionRing (PowerSeries k) K]
theorem doubleX (k : Type) [Field k] (r : ℕ) : (X : PowerSeries k)^(2*r)=(X^r)^2 := by rw [mul_comm 2 r,pow_mul]
theorem criterion [CharP K 2] (hr : 0 < r) (x : J r → k) (b : Fin (2*r) → k) :
    lo K 0 x = hi K b ↔ lead (left x) ∧
    ((val K (left x)^2 + t k K^r * val K (right x)) * val K b + val K (left x)) / t k K^(2*r) ∈ reg k K := by
  rw [chart,←unit_jet _ hr]
  have E : ((val K (left x)^2 + t k K^r * val K (right x)) * val K b + val K (left x)) =
      inc k K (jet (left x) - (jet (left x)^2+X^r*jet (right x))*jet b) := by
    unfold val
    simp only [pol,sub_eq_add_neg,CharTwo.neg_eq,map_add,map_neg,map_mul,map_pow,t]
    rw [add_comm]
  rw [E,regular,doubleX k r]
  constructor
  · intro h
    have hu := unit_detect hr (u:=jet (left x)) (w:=jet (right x)) (p:=jet b)
      (by rwa [doubleX k r])
    exact ⟨hu,(relation hu).mp h⟩
  · exact fun h => (relation h.1).mpr h.2
theorem toHigh (hr : 0 < r) (x : J r → k) (hx : lead (left x)) : ∃! b : Fin (2*r) → k,lo K 0 x = hi K b := by
  have hu := (unit_jet _ hr).mpr hx
  obtain ⟨b,h⟩ := unit_solve hr hu (jet (right x))
  rw [doubleX k r] at h
  have H : lo K 0 x = hi K b := by
    rw [chart,doubleX k r]
    exact (relation hu).mpr h
  exact ⟨b,H,fun y hy => hi_inj K (hy.symm.trans H)⟩
theorem toLow (hr : 0 < r) (b : Fin (2*r) → k) (hb : lead b) : ∃! x : J r → k,lo K 0 x = hi K b := by
  obtain ⟨a,c,h⟩ := reverse_solve r ((unit_jet _ (by omega : 0 < 2*r)).mpr hb)
  have H : lo K 0 (Sum.elim a c) = hi K b := (chart K (Sum.elim a c) b).mpr h
  exact ⟨_,H,fun y hy => lo_inj K (hy.trans H.symm)⟩
end LiuTriple
end
