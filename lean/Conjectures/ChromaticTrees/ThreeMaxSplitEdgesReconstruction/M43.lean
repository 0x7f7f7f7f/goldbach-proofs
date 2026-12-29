import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M24
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M26
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M27
import Conjectures.ChromaticTrees.ThreeMaxSplitEdgesReconstruction.M42

noncomputable section

-- === StanleyM3.Three.Levy ===
section
/-! Give the current mark either cost zero or cost one, keeping all
earlier distinguishable marks free. Changing this single cost raises
the cross order by one precisely for unequal current segments. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
open MvPolynomial (pderiv)
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


def levy (p : Record q) (e i : ℕ) : ℕ :=
  if i = a-p.b then e else if i ≤ a ∧ Old p (a-i) then 0 else i

theorem levy_current (p : Record q) (e : ℕ) : levy p e (a-p.b) = e := by
  rw [levy,ite_eq_left rfl]

theorem levy_old (p : Record q) (hi : Old p i) (e : ℕ) : levy p e (a-i) = 0 := by
  have hl := hi.1
  have hb := p.half
  rw [levy,ite_eq_right (by omega),ite_eq_left ⟨Nat.sub_le ..,by rwa [Nat.sub_sub_self (by omega)]⟩]

theorem levy_low (p : Record q) (e : ℕ) (hi : i ≤ p.b) : levy p e i = i := by
  have hb := p.half
  have hn : ¬(i ≤ a ∧ Old p (a-i)) := fun h => by have := h.2.1;omega
  rw [levy,ite_eq_right (by omega),ite_eq_right hn]

theorem levy_le (p : Record q) (he : e ≤ 1) (i : ℕ) : levy p e i ≤ i := by
  have hb := p.half
  unfold levy
  split_ifs <;> omega

theorem levy_agree (p : Record q) (he : e ≤ 1) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hc : CostLow (levy p e) n (y.Q-x.Q)) (i : ℕ) :
    Agree (n-levy p e (a-i)) (markRow i x) (markRow i y) := by
  have hh := (hc.pd (a-i)).original (levy_le p he)
  rw [map_sub,agree_sub,← E_eq (q.maximal _ hx),← E_eq (q.maximal _ hy)] at hh
  exact hh.symm

theorem levy_bound (p : Record q) (e : ℕ) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hn : n ≤ k) (ho : OldAgree p x y n)
    (hc : Agree (n-e) (markRow p.b x) (markRow p.b y)) :
    CostLow (levy p e) n (y.Q-x.Q) := by
  have ha := p.half
  apply CostLow.of_high (a := a) (L := p.b) _ _ (fun _ hi => levy_low p e hi)
  · intro i hi
    rw [map_sub,agree_sub]
    have he : i = a-p.b ∨ (i ≤ a ∧ Old p (a-i)) := by
      by_contra! h
      exact hi (by rw [levy,ite_eq_right h.1,ite_eq_right (fun b => h.2 b.1 b.2)])
    rcases he with rfl|⟨hu,hv⟩
    · rw [levy_current,Nat.sub_sub_self (by omega),
        ← E_eq (q.maximal _ hx),← E_eq (q.maximal _ hy)]
      exact ⟨le_rfl,hc.symm⟩
    have hm := (ho _ hv).symm.mono (Nat.sub_le n (levy p e i))
    rw [markRow,markRow,E_eq (q.maximal _ hy),E_eq (q.maximal _ hx),Nat.sub_sub_self hu] at hm
    exact ⟨hv.1.le,hm⟩
  · rw [agree_sub]
    exact (Layers.qagree q.toPair (by have := q.half;omega) q.failure.pref hy hx).mono hn
  rw [map_sub]
  exact (natDegree_sub_le ..).trans (max_le ((bounds y).1.trans_eq (q.maximal y hy))
    ((bounds x).1.trans_eq (q.maximal x hx)))

theorem levy_one (tr : Trail q true p) (hx : x ∈ l+h) (hy : y ∈ l+h) (e : ℕ) :
    CostLow (levy p e) 1 (y.Q-x.Q) := by
  exact levy_bound p e hx hy q.positive (fun _ hi => (hi.2 _ hx _ hy).mono
    (p.raw_pos.trans p.raw_lt)) ((mark_agree tr hx hy).mono ((Nat.sub_le ..).trans p.raw_pos))

end StanleyM3.Three
end

-- === StanleyM3.Three.ChargeOrder ===
section
/-! Proof of the change in cross order. The lower bound uses every
changed pderiv_zero. A single witnessing pderiv_zero proves sharpness. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


def charged (p : Record q) (e : ℕ) := HighCol.scaled (cost (levy p e))

def chargeOrder (p : Record q) (e : ℕ) (x y : RTree) :=
  (charged p e y - charged p e x).natTrailingDegree

theorem charge_diff (p : Record q) (hx : x ∈ l+h) (hy : y ∈ l+h) (e : ℕ) :
    charged p e y - charged p e x = cost (levy p e) (y.Q-x.Q) := by
  rw [charged,HighCol.scaled,HighCol.scaled,← map_sub,tailQ,tailQ,q.maximal _ hx,
    q.maximal _ hy,sub_sub_sub_cancel_right]

theorem charge_exact (p : Record q) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (h₁ : CostLow (levy p e) n (y.Q-x.Q))
    (h₂ : ¬ CostLow (levy p e) (n+1) (y.Q-x.Q)) :
    chargeOrder p e x y = n := by
  rw [chargeOrder,charge_diff p hx hy]
  have h : HighCol.At (cost (levy p e) (y.Q-x.Q)) n
      ((cost (levy p e) (y.Q-x.Q)).coeff n) := ⟨h₁,rfl⟩
  apply h.order
  intro hz
  apply h₂
  apply X_pow_dvd_iff.mpr
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with hh|hh
  · rw [hh,hz]
  exact X_pow_dvd_iff.mp h₁ i hh

theorem charge_same (tr : Trail q true p) (hb : k < p.b)
    (hx : x ∈ l) (hy : y ∈ h) (hs : p.seg x = p.seg y) (he : e ≤ 1) :
    chargeOrder p e x y = contact p x y := by
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  apply charge_exact p hx' hy'
  · exact levy_bound p e hx' hy' (contact_le p x y) (contact_spec p x y)
      ((contact_same tr hx' hy' hs).mono (Nat.sub_le ..))
  obtain ⟨i,hi,hn⟩ := contact_witness tr hb hx hy
  intro hv
  have hh := levy_agree p he hx' hy' hv i
  rw [levy_old p hi,Nat.sub_zero] at hh
  exact hn hh

theorem charge_different (tr : Trail q true p)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hs : p.seg x ≠ p.seg y) (he : e ≤ 1) :
    chargeOrder p e x y = first (markRow p.b x-markRow p.b y) + e := by
  have hn := distinct_early tr hx hy hs
  have hz : markRow p.b x-markRow p.b y ≠ 0 := by
    intro h
    exact hn (by rw [sub_eq_zero.mp h]; exact Agree.refl _ _)
  let r := first (markRow p.b x-markRow p.b y)
  have hh := starts hz
  have hr : r < p.d := lt_of_not_ge (fun h => hn (agree_sub.mp (hh.1.mono h)))
  apply charge_exact p hx hy
  · apply levy_bound p e hx hy (le_trans (show r+e ≤ p.d by omega) tr.small)
    · exact fun _ hi => (hi.2 x hx y hy).mono (by omega)
    rw [Nat.add_sub_cancel]
    exact agree_sub.mp hh.1
  intro hv
  have hh' := levy_agree p he hx hy hv p.b
  rw [levy_current] at hh'
  exact hh.2 (layers_agree (agree_sub.mpr hh') (by omega))

theorem charge_shift (tr : Trail q true p) (hb : k < p.b)
    (hx : x ∈ l) (hy : y ∈ h) :
    chargeOrder p 1 x y = chargeOrder p 0 x y + if p.seg x = p.seg y then 0 else 1 := by
  by_cases he : p.seg x = p.seg y
  · rw [ite_eq_left he,charge_same tr hb hx hy he (by decide),
      charge_same tr hb hx hy he (by decide),add_zero]
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  rw [ite_eq_right he,charge_different tr hx' hy' he (by decide),
    charge_different tr hx' hy' he (by decide),add_zero]

end StanleyM3.Three
end

-- === StanleyM3.Three.ChargeRows ===
section
/-! The sum of cross orders does not depend on the chosen row on
either side. Comparing the sums at costs zero and one counts all
opposite occurrences of the row's segment type. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


theorem cross_order (f : RTree → R[X]) (x : RTree) (h : Multiset RTree)
    (hn : HighCol.cross f h x ≠ 0) :
    (HighCol.cross f h x).natTrailingDegree =
      (h.map fun y => (f y-f x).natTrailingDegree).sum := by
  induction h using Multiset.induction_on with
  | empty => simp [HighCol.cross]
  | cons y h ih =>
    rw [HighCol.cross_cons] at hn
    rw [HighCol.cross_cons,natTrailingDegree_mul (left_ne_zero_of_mul hn)
      (right_ne_zero_of_mul hn),ih (right_ne_zero_of_mul hn),Multiset.map_cons,Multiset.sum_cons]

theorem charged_ne (p : Record q) (hx : x ∈ l) (hy : y ∈ h) (e : ℕ) :
    charged p e y ≠ charged p e x := by
  intro hh
  have he := congrArg (eval 1) hh
  rw [charged,HighCol.scaled,HighCol.scaled,cost_eval,cost_eval] at he
  have ht := (q.genuine hx).ne
  exact ht (Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨y,hy,sub_eq_zero.mpr he⟩))

theorem charge_rows (tr : Trail q true p) (e : ℕ) :
    ∃ w, (∀ x ∈ l, (h.map (chargeOrder p e x)).sum = w) ∧
      (∀ y ∈ h, (l.map fun x => chargeOrder p e x y).sum = w) := by
  obtain ⟨x,hx⟩ := q.exists_left
  have hx' : x ∈ l+h := by simp [hx]
  let b := (charged p e x).coeff 0
  have hb : layer b 0 ≠ 0 := (cost_constant (levy p e)
    (F := tailQ x) (by rw [tail_prefix (x := x) rfl _ x.order_pos,P_zero])).trans_ne one_ne_zero
  have he (y) (hy : y ∈ l+h) : (charged p e y).coeff 0 = b := by
    have h₀ := X_pow_dvd_iff.mp (levy_one tr hx' hy e) 0 (by decide)
    rw [← charge_diff p hx' hy,coeff_sub,sub_eq_zero] at h₀
    exact h₀
  obtain ⟨w,hl,hr⟩ := HighCol.rows_of_pair q.toPair (cost_graded (levy p e))
    (fun _ hx _ hy => charged_ne p hx hy e) hb he
  refine ⟨w,fun y hy => ?_,fun y hy => ?_⟩
  · exact (cross_order _ _ _ (hl.nonzero y hy)).symm.trans (hl.order y hy)
  have hh := (cross_order _ _ _ (hr.nonzero y hy)).symm.trans (hr.order y hy)
  rw [← hh]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro z _
  change (charged p e y - charged p e z).natTrailingDegree =
    (charged p e z-charged p e y).natTrailingDegree
  rw [← neg_sub,natTrailingDegree_neg]

theorem tally {S : Type} [DecidableEq S] (f : RTree → S) (F G : RTree → ℕ)
    (l : Multiset RTree) (b : S) (he : ∀ x ∈ l, G x = F x + if b = f x then 0 else 1) :
    (l.map G).sum + (l.map f).count b = (l.map F).sum + l.card := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons x l ih =>
    have h₀ := he x (Multiset.mem_cons_self ..)
    have h₁ := ih fun _ hz => he _ (Multiset.mem_cons_of_mem hz)
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.sum_cons,
      Multiset.count_cons,Multiset.card_cons,h₀]
    split <;> omega

theorem equal_count (tr : Trail q true p) (hb : k < p.b) :
    ∃ d, (∀ x ∈ l, (h.map p.seg).count (p.seg x) = d) ∧
      (∀ y ∈ h, (l.map p.seg).count (p.seg y) = d) := by
  obtain ⟨n,hl,hr⟩ := charge_rows tr 0
  obtain ⟨r,hl',hr'⟩ := charge_rows tr 1
  refine ⟨n+3-r,fun x hx => ?_,fun y hy => ?_⟩
  · have h₀ := tally p.seg (chargeOrder p 0 x) (chargeOrder p 1 x) h (p.seg x)
      (fun _ hy => charge_shift tr hb hx hy)
    rw [hl x hx,hl' x hx,q.lenR] at h₀
    omega
  have h₀ := tally p.seg (fun x => chargeOrder p 0 x y) (fun x => chargeOrder p 1 x y)
    l (p.seg y) (fun _ hx => by rw [charge_shift tr hb hx hy,eq_comm (a := p.seg y)])
  rw [hr y hy,hr' y hy,q.lenL] at h₀
  omega

end StanleyM3.Three
end

-- === StanleyM3.Three.Types ===
section
/-! Among three rows a nontrivial common multiplicity has to be one. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


theorem uniform_multiset {S : Type} [DecidableEq S] {A B : Multiset S}
    (hl : ∀ z ∈ A, B.count z = d) (hr : ∀ z ∈ B, A.count z = d) (hd : 0 < d) :
    A = B := by
  apply Multiset.ext.mpr
  intro z
  by_cases hz : z ∈ A
  · have hh : z ∈ B := Multiset.count_pos.mp (hd.trans_eq (hl z hz).symm)
    exact (hr _ hh).trans (hl _ hz).symm
  have hn : z ∉ B := fun h => hz (Multiset.count_pos.mp (hd.trans_eq (hr z h).symm))
  rw [Multiset.count_eq_zero_of_notMem hz,Multiset.count_eq_zero_of_notMem hn]

theorem uniform_three {S : Type} [DecidableEq S] {A : Multiset S}
    (ht : A.card = 3) (ha : ∀ z ∈ A, A.count z = d) : d = 1 ∨ d = 3 := by
  have he := Multiset.sum_count_eq_card (m := A) (s := A.toFinset)
    (fun z hz => Multiset.mem_toFinset.mpr hz)
  rw [Finset.sum_congr rfl (g := fun _ => d) (fun z hz => ha _ (Multiset.mem_toFinset.mp hz)),
    Finset.sum_const,smul_eq_mul,ht,mul_comm] at he
  exact (show Nat.Prime 3 by decide).eq_one_or_self_of_dvd _ ⟨_,he.symm⟩

theorem classify (tr : Trail q true p) (hb : k < p.b) : p.disjoint ∨ p.matched := by
  obtain ⟨d,hl,hr⟩ := equal_count tr hb
  have hl' (z) (hz : z ∈ l.map p.seg) : (h.map p.seg).count z = d := by
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    exact hl _ hx
  have hr' (z) (hz : z ∈ h.map p.seg) : (l.map p.seg).count z = d := by
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    exact hr _ hx
  by_cases he : d = 0
  · left
    intro x hx y hy hh
    exact (Multiset.count_eq_zero.mp ((hl x hx).trans he)) (Multiset.mem_map.mpr
      ⟨y,hy,hh.symm⟩)
  have hm := uniform_multiset hl' hr' (Nat.pos_of_ne_zero he)
  rw [← hm] at hr'
  have hc : (l.map p.seg).card = 3 := by rw [Multiset.card_map,q.lenL]
  rcases uniform_three hc hr' with h₁|h₃
  · exact .inr ⟨hm,Multiset.nodup_iff_count_eq_one.mpr fun z hz => (hr' z hz).trans h₁⟩
  exfalso
  apply p.vary
  have hv (z) (hz : z ∈ l+h) : p.seg z ∈ l.map p.seg := by
    rcases Multiset.mem_add.mp hz with e|e
    · exact Multiset.mem_map_of_mem _ e
    rw [hm];exact Multiset.mem_map_of_mem _ e
  intro x hx y hy
  exact Multiset.count_eq_card.mp ((hr' _ (hv _ hx)).trans (h₃.trans hc.symm)) _ (hv _ hy)

end StanleyM3.Three
end

-- === StanleyM3.Three.InverseMinor ===
section
/-! A determinant vanishing modulo the segment order would force
all inverse profile coefficients onto a line, violating HFT. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open HFT.Profiles
variable {z : RTree}

theorem reciprocal_det {S : Type} [CommRing S] {U V W A B F U' V' W' : S}
    (hu : U*U' = 1) (hv : V*V' = 1) (hw : W*W' = 1) :
    det U V W (A*U) (B*V) (F*W) * (U'*V'*W') =
      (A-F)*(V'-U') + (B-A)*(W'-U') := by
  rw [show det U V W (A*U) (B*V) (F*W) * (U'*V'*W') =
    (F-B)*(V*V')*(W*W')*U' + (A-F)*(U*U')*(W*W')*V' +
      (B-A)*(U*U')*(V*V')*W' by unfold det; ring,hu,hv,hw]
  ring

def inverseRow (x : RTree) := (↑(wt x.P) : PowerSeries R).invOfUnit 1

theorem inverse_relation (hd : X^d ∣ det (wt x.P) (wt y.P) (wt z.P)
    (C A*wt x.P) (C B*wt y.P) (C F*wt z.P)) (hi : i < d) :
    (A-F) * (PowerSeries.coeff i (inverseRow y) - PowerSeries.coeff i (inverseRow x)) +
    (B-A) * (PowerSeries.coeff i (inverseRow z) - PowerSeries.coeff i (inverseRow x)) = 0 := by
  let M := det (wt x.P) (wt y.P) (wt z.P) (C A*wt x.P) (C B*wt y.P) (C F*wt z.P)
  have hv : PowerSeries.X^d ∣ (M : PowerSeries R) := by
    obtain ⟨T,hT⟩ := hd
    exact ⟨(T : PowerSeries R),by rw [show M = _ from hT,coe_mul,coe_pow,coe_X]⟩
  have he := dvd_mul_of_dvd_left hv (inverseRow x * inverseRow y * inverseRow z)
  have hm :
      (M : PowerSeries R) * (inverseRow x * inverseRow y * inverseRow z) =
      PowerSeries.C (A-F)*(inverseRow y-inverseRow x) +
        PowerSeries.C (B-A)*(inverseRow z-inverseRow x) := by
    unfold M
    simp only [det,coe_sub,coe_mul,coe_C,map_sub]
    exact reciprocal_det (series_unit x) (series_unit y) (series_unit z)
  rw [hm] at he
  have hh := PowerSeries.X_pow_dvd_iff.mp he i hi
  rwa [map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,map_sub,map_sub] at hh

theorem inverse_obstruction (hx : x.order = d) (hy : y.order = d) (hz : z.order = d)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hn : ¬(A = F ∧ B = F))
    (hd : X^d ∣ det (wt x.P) (wt y.P) (wt z.P) (C A*wt x.P) (C B*wt y.P) (C F*wt z.P)) :
    False := by
  obtain ⟨i,j,he⟩ := nonzero_minor true hxy hxz hyz (hx.trans hy.symm) (hx.trans hz.symm)
  apply he
  apply HFT.IntegralTree.injective
  simp only [map_mul,map_sub,embed_entries]
  have hi := inverse_relation hd (i.2.2.trans_eq hx)
  have hj := inverse_relation hd (j.2.2.trans_eq hx)
  let P := fun t => PowerSeries.coeff t (inverseRow y) - PowerSeries.coeff t (inverseRow x)
  let Q := fun t => PowerSeries.coeff t (inverseRow z) - PowerSeries.coeff t (inverseRow x)
  change P i * Q j = Q i * P j
  change (A-F) * P i + (B-A) * Q i = 0 at hi
  change (A-F) * P j + (B-A) * Q j = 0 at hj
  by_cases h : A = F
  · apply mul_left_cancel₀ (sub_ne_zero.mpr (show B ≠ A from fun e => hn ⟨h,e.trans h⟩))
    linear_combination P i * hj - P j * hi
  apply mul_left_cancel₀ (sub_ne_zero.mpr h)
  linear_combination Q j * hi - Q i * hj

end StanleyM3.Three
end

-- === StanleyM3.Three.Against ===
section
/-! Linear equations on three indexed entries at finite precision. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset

abbrev Trio (S : Type) := Fin 3 → S
variable {K : Type} [CommRing K]
variable {w f g : Trio K[X]} {P : K[X]}

def Against (n : ℕ) (w f : Trio K[X]) := X^n ∣ ∑ i, f i * w i

namespace Against

theorem short (he : Against n w f) (hi : i ≤ n) : Against i w f := mono_dvd he hi

theorem same (he : Against n w f) (hc : ∀ i, Close n (g i) (f i)) : Against n w g :=
  (Close.sum _ (fun i _ => (hc i).mul_right (w i))).dvd he

theorem plus (he : Against n w f) (hf : Against n w g) :
    Against n w (fun i => f i+g i) := by
  simp only [Against,add_mul,sum_add_distrib]
  exact dvd_add he hf

theorem minus (he : Against n w f) (hf : Against n w g) :
    Against n w (fun i => f i-g i) := by
  simp only [Against,sub_mul,sum_sub_distrib]
  exact dvd_sub he hf

theorem scale (he : Against n w f) (P : K[X]) : Against n w (fun i => P*f i) := by
  simp only [Against,mul_assoc,← mul_sum]
  exact dvd_mul_of_dvd_right he _

theorem unscale [IsDomain K] (hp : P.coeff 0 ≠ 0)
    (he : Against n w (fun i => P*f i)) : Against n w f := by
  simp only [Against,mul_assoc,← mul_sum] at he
  have hh : Close n (P*(∑ i, f i*w i)) (P*0) := by
    rw [Close,mul_zero,sub_zero];exact he
  simpa only [Against,Close,sub_zero] using hh.cancel hp

theorem remove (ht : t ≤ n) (he : Against n w (fun i => X^t*f i)) :
    Against (n-t) w f := by
  simp only [Against,mul_assoc,← mul_sum] at he
  apply X_pow_dvd_iff.mpr
  intro j hj
  have hh := X_pow_dvd_iff.mp he (j+t) (by omega)
  rwa [coeff_X_pow_mul] at hh

theorem constant (he : Against n w (fun _ => 1)) (P : K[X]) :
    Against n w (fun _ => P) := by simpa only [mul_one] using he.scale P

theorem first (he : Against n w (fun _ => 1)) : X^n ∣ w 0 + w 1 + w 2 := by
  simpa only [Against,one_mul,Fin.sum_univ_three] using he

theorem three (he : Against n w f) : X^n ∣ f 0*w 0 + f 1*w 1 + f 2*w 2 := by
  simpa only [Against,Fin.sum_univ_three] using he

theorem determinant [IsDomain K] (hu : ∃ i, (w i).coeff 0 ≠ 0)
    (he : Against n w (fun _ => 1)) (hf : Against n w f) (hg : Against n w g) :
    X^n ∣ det (f 0) (f 1) (f 2) (g 0) (g 1) (g 2) := by
  let A := det (f 0) (f 1) (f 2) (g 0) (g 1) (g 2)
  have hx (i : Fin 3) : X^n ∣ w i*A := by
    obtain ⟨h₀,h₁,h₂⟩ := eliminate_all he.first hf.three hg.three
    fin_cases i
    · exact h₀
    · exact h₁
    exact h₂
  obtain ⟨i,hi⟩ := hu
  have he : Close n (w i*A) (w i*0) := by rw [Close,mul_zero,sub_zero];exact hx i
  simpa only [Close,sub_zero,A] using he.cancel hi

end Against
end StanleyM3.Three
end

-- === StanleyM3.Three.MatchedTrio ===
section
/-! The inverse-profile obstruction for three distinct matched
segments. Each of the two varying equations supplies one common
factor of the normalization power. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h} {w : Trio R[X]}

structure MatchedTrio (p : Record q) (D : Deck 3 l h) : Prop where
  paired : ∀ i, p.seg (D.left i) = p.seg (D.right i)
  distinct : Function.Injective (p.seg ∘ D.left)

theorem matched_trio (hp : p.matched) : ∃ D, MatchedTrio p D := by
  obtain ⟨D,hd⟩ := aligned q.lenL hp.1
  exact ⟨D,hd,aligned_unique D hp.2⟩

theorem det_scale {S : Type} [CommRing S] (A B U V W P Q T : S) :
    det (A+B*U) (A+B*V) (A+B*W) P Q T = B * det U V W P Q T := by
  unfold det;ring

theorem Against.portion (p : Record q) (D : Deck 3 l h)
    (h₀ : Against p.d w (fun _ => 1))
    (hr : Against p.d w (fun i => wt (segmentP p (D.left i)))) :
    Against (p.d-p.raw) w (fun i => Three.portion p (D.left i)) := by
  apply Against.remove p.raw_lt.le
  have he := hr.minus (h₀.constant (Three.base p (D.left 0)))
  apply he.same
  intro i
  rw [← base_common p (show D.left i ∈ l+h by simp [D.left_mem])
    (show D.left 0 ∈ l+h by simp [D.left_mem]),Three.base,segmentP,sub_sub_cancel]
  exact Close.refl _ _

theorem MatchedTrio.obstruction (hp : MatchedTrio p D)
    (hu : ∃ i, (w i).coeff 0 ≠ 0) (h₀ : Against p.d w (fun _ => 1))
    (hr : Against p.d w (fun i => wt (segmentP p (D.left i))))
    (hz : Against p.d w (fun i => X^p.raw * weighted p (D.left i))) : False := by
  have hh (i) : D.left i ∈ l+h := by simp [D.left_mem]
  have hd := Against.determinant hu (h₀.short (Nat.sub_le p.d p.raw)) (h₀.portion p D hr)
    (Against.remove p.raw_lt.le hz)
  have hc (i) : wt (p.seg (D.left i)).P =
      Three.base p (D.left 0) + X^p.raw * Three.portion p (D.left i) := by
    rw [← base_common p (hh i) (hh 0),Three.base,sub_add_cancel]
  have ht (i) : p.α (D.left i) = p.α (D.right i) :=
    congrArg (fun z : RTree => layer z.P p.raw) (hp.paired i)
  apply inverse_obstruction (p.order (hh 0)) (p.order (hh 1)) (p.order (hh 2))
    (hp.distinct.ne (by decide : (0 : Fin 3) ≠ 1))
    (hp.distinct.ne (by decide : (0 : Fin 3) ≠ 2))
    (hp.distinct.ne (by decide : (1 : Fin 3) ≠ 2)) (EndData.common_all D ht)
  change X^p.d ∣ det _ _ _ (weighted p (D.left 0))
    (weighted p (D.left 1)) (weighted p (D.left 2))
  rw [hc 0,hc 1,hc 2,det_scale]
  have he := mul_dvd_mul (dvd_refl ((X:R[X])^p.raw)) hd
  rwa [← pow_add,Nat.add_sub_of_le p.raw_lt.le] at he

end StanleyM3.Three
end

-- === StanleyM3.Three.MatchedWeights ===
section
/-! Detect the first paired difference of a normalized old mark.
Multiplication by any column agreeing across the pairs to order j
gives an equation on the left entries alone to the required order. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
open Obstruction (skipCost skipCost_coeff skipCost_restore)
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h} {w : Trio R[X]} {f g : RTree → R[X]}

def plusSide (D : Deck 3 l h) (f : RTree → R) (i : Fin 3) := wt (f (D.left i))

theorem close_wt (he : Agree n A B) : Close n (wt A) (wt B) := by
  rw [Close,← map_sub]
  exact agree_iff.mp he

theorem MatchedTrio.contra (hp : MatchedTrio p D) (hq : Quiet p G)
    (hu : ∃ i, (w i).coeff 0 ≠ 0) (h₀ : Against p.d w (fun _ => 1))
    (hr : Against p.d w (plusSide D (markRow p.b)))
    (hz : Against p.d w (plusSide D (followMark p))) : False := by
  let A := routeProduct (p.b-p.d) (D.left 0)
  have ha : (wt A).coeff 0 ≠ 0 := (route_zero _ _).trans_ne one_ne_zero
  have hh (i) : D.left i ∈ l+h := by simp [D.left_mem]
  apply hp.obstruction hu h₀
  · apply Against.unscale ha
    apply hr.same
    intro i
    rw [← map_mul]
    exact close_wt (mark_approx hq.trail (hh 0) (hh i)).symm
  apply Against.unscale ha
  apply ((hr.scale (wt G)).minus hz).same
  intro i
  have he := close_wt (hq.corrected_approx (hh 0) (hh i)).symm
  rw [corrected,map_sub,map_mul,map_mul,map_mul,alpha_weight] at he
  rw [weighted,plusSide,plusSide]
  convert he using 1
  unfold A segmentP
  ring

def jump (D : Deck 3 l h) (f : RTree → R[X]) (i : Fin 3) :=
  f (D.left i)-f (D.right i)

def weights (D : Deck 3 l h) (f : RTree → R[X]) (n : ℕ) (i : Fin 3) :=
  skipCost n (jump D f i)

theorem jump_sum (D : Deck 3 l h) (f : RTree → R[X]) :
    ∑ i, jump D f i = bracket l h f := by
  rw [bracket,list_sum D.listL,list_sum D.listR,← sum_sub_distrib]
  rfl

theorem weight_eq (he : ∀ i, X^n ∣ jump D f i) (i : Fin 3) :
    jump D f i = X^n * weights D f n i := (skipCost_restore (he i)).symm

theorem weighted_transfer (he : ∀ i, X^n ∣ jump D f i)
    (hg : ∀ i, X^(n+d) ∣ jump D g i)
    (hm : X^(n+d) ∣ bracket l h (fun z => f z * g z)) :
    Against d (weights D f n) (fun i => g (D.left i)) := by
  have hv : X^(n+d) ∣ ∑ i, jump D g i * f (D.right i) :=
    Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (hg i) _
  rw [← jump_sum] at hm
  have hh := dvd_sub hm hv
  rw [← sum_sub_distrib] at hh
  have hs (i) : jump D (fun z => f z*g z) i - jump D g i * f (D.right i) =
      X^n * (g (D.left i) * weights D f n i) := by
    rw [mul_left_comm,← weight_eq he i]
    unfold jump
    ring
  rw [Finset.sum_congr rfl (fun i _ => hs i),← mul_sum,pow_add,
    mul_dvd_mul_iff_left (pow_ne_zero n (X_ne_zero : (X:R[X]) ≠ 0))] at hh
  exact hh

theorem against_unit (he : ∀ i, X^n ∣ jump D f i)
    (hm : X^(n+d) ∣ bracket l h f) :
    Against d (weights D f n) (fun _ => 1) := by
  exact weighted_transfer (g := fun _ => 1) he (fun _ => by simp [jump]) (by simpa using hm)

end StanleyM3.Three
end

-- === StanleyM3.Three.RawMatched ===
section
/-! If the current types match, an old mark detecting the closest
paired difference provides a nonzero annihilating row. The inverse
minor excludes a further quiet step. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
open Obstruction (skipCost_coeff)
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {D : Deck 3 l h}

theorem aligned_weight (p : Record q) (f : RTree → R) (D : Deck 3 l h) {j : Fin 3}
    (h₀ : p.d ≤ n)
    (hl : ∀ i, Agree n (f (D.left i)) (f (D.right i)))
    (hs : ¬Agree (n+1) (f (D.left j)) (f (D.right j))) :
    (∀ i, X^(n-p.d) ∣ jump D (columnAt p.d f) i) ∧
      (weights D (columnAt p.d f) (n-p.d) j).coeff 0 ≠ 0 := by
  constructor
  · intro i
    exact tail_precision ((hl i).mono (by omega))
  intro he
  rw [weights,skipCost_coeff,Nat.add_zero,jump,coeff_sub,columnAt,columnAt,tail_coeff,
    tail_coeff,Nat.add_sub_of_le h₀,sub_eq_zero] at he
  apply hs
  intro i hi
  rcases (Nat.le_of_lt_succ hi).eq_or_lt with e|e
  · rw [e];exact he
  exact hl j i e

theorem weight_row (tr : Trail q true p) (hb : k < p.b) (D : Deck 3 l h) :
    ∃ w : Trio R[X], (∃ i, (w i).coeff 0 ≠ 0) ∧ Against p.d w (fun _ => 1) ∧
      ∀ F : RTree → R, Observable a k l h (columnAt 0 F) →
      (∀ i, Agree (contact p (D.left i) (D.right i)) (F (D.left i)) (F (D.right i))) →
      Against p.d w (plusSide D F) := by
  let μ := fun i => contact p (D.left i) (D.right i)
  obtain ⟨j,_,hj⟩ := univ.exists_min_image μ univ_nonempty
  have hl (i) : D.left i ∈ l+h := by simp [D.left_mem]
  have hr (i) : D.right i ∈ l+h := by simp [D.right_mem]
  obtain ⟨r,hOld,hne⟩ := contact_witness tr hb (D.left_mem j) (D.right_mem j)
  have h₀ : p.d ≤ μ j := contact_ge tr (hl j) (hr j)
  have hk : μ j ≤ k := contact_le ..
  have hs (i) : Agree (μ j) (markRow r (D.left i)) (markRow r (D.right i)) :=
    (contact_spec p _ _ r hOld).mono (hj i (mem_univ i))
  have hn : μ j - p.d + p.d ≤ k := by omega
  obtain ⟨hd,hu⟩ := aligned_weight p (markRow r) D h₀ hs hne
  have ho := Observable.mark q (i := r) (by have := hOld.1;have := p.half;omega) tr.small hOld.2
  refine ⟨_,⟨j,hu⟩,against_unit hd (mono_dvd (ho.first q) hn),?_⟩
  intro F hF he
  have ha : (fun z => wt (F z)) = columnAt 0 F := by
    funext z
    ext i : 2
    rw [columnAt,tail_coeff,zero_add]
    rfl
  apply weighted_transfer (g := fun z => wt (F z)) hd
  · intro i
    exact close_wt ((he i).mono ((show μ j - p.d+p.d ≤ μ j by omega).trans
      (hj i (mem_univ i))))
  rw [show (fun z => columnAt p.d (markRow r) z * wt (F z)) =
    (fun z => columnAt p.d (markRow r) z * columnAt 0 F z) from
      funext fun z => congrArg (columnAt p.d (markRow r) z * ·) (congrFun ha z)]
  exact mono_dvd (ho.joint q hF) hn

theorem advance_matched (tr : Trail q true p) (hb : k < p.b)
    (hp : p.matched) (ha : 2*(p.b+p.raw) < a) : Proceed p := by
  by_contra hn
  obtain ⟨G,hq⟩ := quiet tr ha hn
  obtain ⟨D,hD⟩ := matched_trio hp
  obtain ⟨w,hu,h₀,hw⟩ := weight_row tr hb D
  have hl (i) : D.left i ∈ l+h := by simp [D.left_mem]
  have hr (i) : D.right i ∈ l+h := by simp [D.right_mem]
  exact hD.contra hq hu h₀
    (hw _ (Observable.mark q p.half (Nat.zero_le _) (fun _ _ _ _ _ hi => by omega))
      (fun i => contact_same tr (hl i) (hr i) (hD.paired i)))
    (hw _ (Observable.mark q ha (Nat.zero_le _) (fun _ _ _ _ _ hi => by omega))
      (fun i => hq.contact_follow (hl i) (hr i) (hD.paired i)))

theorem rawmatched (tr : Trail q true p) (hb : k < p.b) :
    (p.disjoint ∨ p.matched) ∧ (p.matched → 2*(p.b+p.raw) < a → Proceed p) :=
  ⟨classify tr hb,advance_matched tr hb⟩

end StanleyM3.Three
end

-- === StanleyM3.Three.Source ===
section
/-! A pair of rows is traced back to its last differing segment.
After the second disjoint record that segment occurs strictly after k. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}


inductive Journey (q : Alpha a 3 s c k l h u v) : Record q → Prop
  | second {p : Record q} (old : Trail q true p) (later : k < p.b) (apart : p.disjoint) :
      Journey q p
  | step {p z : Record q} (old : Journey q p) (next : Step p z) : Journey q z

namespace Journey

theorem trail (w : Journey q p) : Trail q true p := by
  cases w with
  | second h _ _ => exact h
  | step _ h => exact h.trail

theorem later (w : Journey q p) : k < p.b := by
  cases w with
  | second _ h _ => exact h
  | step _ h => exact lt_of_le_of_lt (by exact Record.lower _) h.lt

end Journey

structure Source (p : Record q) (x y : RTree) (j d n : ℕ) (f : ℚ[X]) : Prop where
  late : k+d ≤ j
  upto : j ≤ p.b
  step : (j = p.b ∧ p.geo ≤ n) ∨ (j+p.d ≤ p.b ∧ p.d ≤ n)
  actual : Present x j
  changed : lastSeg j x ≠ lastSeg j y
  small : d ≤ k
  degree : n+2 ≤ d
  positive : 0 < n
  ne : f ≠ 0
  similar : ∀ i ≤ p.b, Similar n (route x i) (route y i)
  value : ∀ i ≤ p.b, Present x i →
    (pathProd x i).coeff n - (pathProd y i).coeff n = if j ≤ i then f else 0

theorem source_here (tr : Trail q true p) (hb : k < p.b)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hd : p.seg x ≠ p.seg y) :
    ∃ j d n f, Source p x y j d n f := by
  have hv := p.geo_diff hx hy hd
  rw [map_sub,X_pow_dvd_iff] at hv
  push Not at hv
  let n := Nat.find hv
  obtain ⟨hn,hne⟩ := Nat.find_spec hv
  change n < p.d-1 at hn
  let f := (p.Rseg x-p.Rseg y).coeff n
  have hl : Close n (p.Rseg x) (p.Rseg y) := X_pow_dvd_iff.mpr
    fun i hi => not_not.mp fun he => Nat.find_min hv hi ⟨hi.trans hn,he⟩
  have hg := p.geo_agree hx hy
  rw [map_sub] at hg
  have hn' : p.geo ≤ n := le_of_not_gt fun h => hne (X_pow_dvd_iff.mp hg _ h)
  have hd' := (tr.segment.resolve_left hb.ne').2
  refine ⟨p.b,p.d,n,f,hd',le_rfl,.inl ⟨rfl,hn'⟩,p.present hx,hd,tr.small,by omega,
    p.positive.trans_le hn',hne,?_,?_⟩
  · intro i hi
    rcases hi.eq_or_lt with e|e
    · rw [e,(p.segment_eq hx).1,(p.segment_eq hy).1]
      refine Similar.append ((tr.prior _ hx _ hy _ (p.cut _ hx).2.2.1).mono (by omega))
        (Similar.single ((p.order hx).trans (p.order hy).symm) hl)
    exact (tr.prior _ hx _ hy _ e).mono (by omega)
  intro i hi _
  rcases hi.eq_or_lt with e|e
  · have hh : Close p.d (pathProd x (p.b-p.d)) (pathProd y (p.b-p.d)) :=
      (tr.prior _ hx _ hy _ (p.cut _ hx).2.2.1).product
    rw [e,ite_eq_left le_rfl,p.current_path hx,p.current_path hy,
      (hh.mul_right (p.Rseg x)).coeff (by omega : n < p.d),← coeff_sub,← mul_sub,
      left_edge _ _ hl,path_zero,one_mul]
  have hh : Close p.d (pathProd x i) (pathProd y i) := (tr.prior _ hx _ hy _ e).product
  rw [ite_eq_right (not_le.mpr e),hh.coeff (by omega : n < p.d),sub_self]

end StanleyM3.Three
end

-- === StanleyM3.Three.Carry ===
section
/-! Carry the last distinguishing coefficient through an arbitrary
number of common intervening segments. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {f : ℚ[X]}

theorem Step.append_same (w : Step p z) (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hs : z.seg x = z.seg y) (hi : p.b < i) (hi' : i ≤ z.b) (hp : Present x i) :
    ∃ P, route x i = route x p.b ++ P ∧ route y i = route y p.b ++ P := by
  rcases hi'.eq_or_lt with e|e
  · obtain ⟨P,hP⟩ := w.bridge
    refine ⟨P ++ [z.seg y],?_,?_⟩
    · rw [e,(z.segment_eq hx).1,(hP x hx).1,hs,List.append_assoc]
    rw [e,(z.segment_eq hy).1,(hP y hy).1,List.append_assoc]
  have ha := z.half
  have hu : p.b+(i-p.b) = i := by omega
  have hv : Present y i := (show Present x i = Present y i from
    q.table.present q.maximal (by omega) x hx y hy).mp hp
  have hx' := (local_present (p.present hx) (j := i-p.b) (by rw [q.maximal _ hx];omega)).mpr
    (by rwa [hu])
  have hy' := (local_present (p.present hy) (j := i-p.b) (by rw [q.maximal _ hy];omega)).mpr
    (by rwa [hu])
  have he := (w.next.through hx hy).route_eq
    (show i-p.b ≤ z.b-p.b-1 by omega) (by rw [p.lower_order hx];omega)
  refine ⟨route (bottom p.b x) (i-p.b),?_,?_⟩
  · simpa only [hu,bottom] using (local_route (p.present hx) hx' (by rw [q.maximal _ hx];omega)).1
  rw [bottom,he]
  simpa only [hu] using (local_route (p.present hy) hy' (by rw [q.maximal _ hy];omega)).1

theorem Source.carry (r : Source p x y j d n f) (w : Step p z)
    (hx : x ∈ l+h) (hy : y ∈ l+h) (hs : z.seg x = z.seg y) : Source z x y j d n f := by
  have ha := z.half
  have hb := w.lt
  have hd := w.size
  have hh := w.descending
  have hj := r.upto
  have hn : z.d ≤ n := by
    have := p.raw_le
    have := p.geo_lt
    rcases r.step with h|h <;> omega
  refine ⟨r.late,by omega,.inr ⟨by omega,hn⟩,r.actual,r.changed,r.small,r.degree,r.positive,r.ne,?_,?_⟩
  · intro i hi
    rcases le_or_gt i p.b with he|he
    · exact r.similar i he
    by_cases hp : Present x i
    · obtain ⟨P,hx',hy'⟩ := w.append_same hx hy hs he hi hp
      rw [hx',hy']
      exact (r.similar _ le_rfl).append (.refl ..)
    have hv : ¬Present y i := by
      rwa [show Present y i = Present x i from q.table.present q.maximal (by omega) _ hy _ hx]
    simp only [route,dite_eq_right hp,dite_eq_right hv]
    exact .refl ..
  intro i hi hp
  rcases le_or_gt i p.b with he|he
  · exact r.value _ he hp
  obtain ⟨P,hx',hy'⟩ := w.append_same hx hy hs he hi hp
  have hv : Close n (pathProd x p.b) (pathProd y p.b) := (r.similar _ le_rfl).product
  have heq (x : RTree) (hx : route x i = route x p.b ++ P) :
      pathProd x i = pathProd x p.b * geom (off P) := by
    rw [pathProd,Path.product,hx,off_append,map_mul];rfl
  rw [heq _ hx',heq _ hy',hv.edge,geom_zero (off_zero _),mul_one,r.value _ le_rfl (p.present hx),
    ite_eq_left hj,ite_eq_left (by omega)]

theorem Journey.source (w : Journey q p) (hx : x ∈ l) (hy : y ∈ h) :
    ∃ j d n f, Source p x y j d n f := by
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  induction w with
  | second tr hb hd => exact source_here tr hb hx' hy' (hd _ hx _ hy)
  | @step p z old adj ih =>
    by_cases he : z.seg x = z.seg y
    · obtain ⟨j,d,n,f,hf⟩ := ih
      exact ⟨j,d,n,f,hf.carry adj hx' hy' he⟩
    exact source_here adj.trail (old.later.trans adj.lt) hx' hy' he

end StanleyM3.Three
end

-- === StanleyM3.Three.LastEdge ===
section
/-! At the first differing weight, the lower omitted slice varies by
the negative of the path coefficient. The upper attachment retains
that coefficient because all earlier completions have positive cost. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {f : ℚ[X]}

def event (x : RTree) (j : ℕ) (f : ℚ[X]) (i : ℕ) :=
  if j ≤ i ∧ Present x i then f else 0

def swing (x : RTree) (j n : ℕ) (f : ℚ[X]) (i : ℕ) :=
  event x j f i - event x j f (i-n)

theorem event_same (hp : Present x i) :
    event x j f i = if j ≤ i then f else 0 := by simp [event,hp]

theorem event_below (hi : i < j) : event x j f i = 0 := by
  rw [event,ite_eq_right (fun h => hi.not_ge h.1)]

namespace Source
variable (s₀ : Source p x y j d n f)
include s₀

theorem n_lt : n < k := by have := s₀.degree;have := s₀.small;omega
theorem j_pos : 0 < j := by have := s₀.late;have := q.positive;omega

omit s₀ in
theorem same_presence (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ≤ p.b) :
    Present x i = Present y i := q.table.present q.maximal (by have := p.half;omega) _ hx _ hy

theorem upper_lead (hx : x ∈ l+h) (hy : y ∈ l+h)
    (hi : i ≤ p.b) (hi' : 0 < i) (hp : Present x i) :
    (geom (upper x i).Q).coeff n - (geom (upper y i).Q).coeff n = event x j f i := by
  obtain ⟨r,hr⟩ := previous hp hi'
  have ha := p.half
  have ht := hr.2.2.1
  have hu := q.table.consecutive q.maximal (show 2*i < a by omega) hx hy hr
  have ho : (lastSeg i x).order = (lastSeg i y).order := by
    rw [(lastSeg_eq hr (by rw [q.maximal _ hx];omega)).2.2.1,
      (lastSeg_eq hu (by rw [q.maximal _ hy];omega)).2.2.1]
  have he := returns hx hy (j := r) (n := n) (by omega) hr.1
    (fun _ h => s₀.similar _ (by omega)) ho q
  have hh := he.coeff (Nat.lt_add_of_pos_left (lastSeg i x).order_pos)
  have h₁ : r+i ≤ x.order := by rw [q.maximal _ hx];omega
  have h₂ : r+i ≤ y.order := by rw [q.maximal _ hy];omega
  rw [returned,returned,← (lastSeg_eq hr h₁).2.2.2,← (lastSeg_eq hu h₂).2.2.2,
    ← path_step hr h₁,← path_step hu h₂,coeff_sub,coeff_sub] at hh
  rw [event_same hp,← s₀.value _ hi hp]
  linear_combination hh

theorem lower_lead (hx : x ∈ l+h) (hy : y ∈ l+h) (hi : i ≤ p.b) (hp : Present x i) :
    leafAt (Path.lower x i) n - leafAt (Path.lower y i) n = -event x j f i := by
  have ha := p.half
  have hk := q.half
  have hs : Close n (pathProd x i) (pathProd y i) := (s₀.similar i hi).product
  have hl := lower_close q hx hy (by omega) hp s₀.n_lt.le hs
  have hh (z) (hz : z ∈ l+h) (hu : Present z i) :
      Close k (geom z.P) (pathProd z i * geom (Path.lower z i).P) := by
    rw [pathProd,← map_mul]
    exact geom_close ((remove_path hu).mono (by rw [q.maximal _ hz];omega))
  have he := ((hh _ hx hp).symm.trans (geom_close
    (show Agree k x.P y.P from fun r hr => q.common r hr _ hx _ hy))).trans
      (hh _ hy ((same_presence hx hy hi).mp hp))
  have h₀ := hs.edge (geom (Path.lower x i).P)
  have h₁ := hl.edge (pathProd y i)
  rw [he.coeff s₀.n_lt,s₀.value i hi hp,geom_zero (P_zero _),mul_one] at h₀
  rw [mul_comm _ (pathProd y i),mul_comm _ (pathProd y i),path_zero,mul_one] at h₁
  rw [leafAt,leafAt,event_same hp]
  linear_combination -h₀ - h₁

end Source
end StanleyM3.Three
end

-- === StanleyM3.Three.LastD ===
section
/-! The coefficient change at position i is the indicator of an
actual position minus the same indicator n positions earlier. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
open Finset
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {f : ℚ[X]}

namespace Source
variable (s₀ : Source p x y j d n f)
include s₀

theorem one_piece (hx : x ∈ l+h) (hy : y ∈ l+h) (hb : b ≤ p.b)
    (hi : i ∈ Ico 1 b) :
    Close n (pieceAt x b i) (pieceAt y b i) ∧
    (pieceAt x b i).coeff n - (pieceAt y b i).coeff n =
      if b-i = n then -event x j f i else 0 := by
  obtain ⟨hp,hl⟩ := mem_Ico.mp hi
  have ha := p.half
  have hx' : b < x.order := by rw [q.maximal _ hx];omega
  have hy' : b < y.order := by rw [q.maximal _ hy];omega
  by_cases hh : n < b-i
  · have he := Close.of_dvd (pieceAt_cost x hl.le hx') (pieceAt_cost y hl.le hy')
    exact ⟨he.mono hh.le,by rw [ite_eq_right hh.ne',he.coeff hh,sub_self]⟩
  rw [pieceAt_eq x hl.le hx',pieceAt_eq y hl.le hy',← same_presence hx hy (hl.le.trans hb)]
  by_cases hv : Present x i
  · rw [ite_eq_left hv,ite_eq_left hv]
    rcases (not_lt.mp hh).eq_or_lt with e|e
    · rw [e,ite_eq_left rfl]
      refine ⟨Close.of_dvd (dvd_mul_of_dvd_right (dvd_mul_left ..) _)
        (dvd_mul_of_dvd_right (dvd_mul_left ..) _),?_⟩
      rw [← mul_assoc,← mul_assoc,coeff_mul_X_pow',coeff_mul_X_pow',ite_eq_left le_rfl,
        ite_eq_left le_rfl,Nat.sub_self,coeff_mul_C,coeff_mul_C,geom_zero (bounds _).2,
        geom_zero (bounds _).2,one_mul,one_mul,s₀.lower_lead hx hy (by omega) hv]
    have hu := common_upper hx hy (by omega) hv hp
      (fun t ht => s₀.similar t (by omega)) q
    have hd : Close n (pathProd x i) (pathProd y i) := (s₀.similar _ (by omega)).product
    have he := (lower_close q hx hy (by omega) hv s₀.n_lt.le hd).coeff e
    rw [leafAt,leafAt,he]
    have ht := hu.times (dvd_mul_left (X^(b-i)) (C ((geom (Path.lower y i).P).coeff (b-i))))
    exact ⟨ht.mono (by omega),by rw [ite_eq_right e.ne,ht.coeff (by omega : n<n+(b-i)),sub_self]⟩
  rw [ite_eq_right hv,ite_eq_right hv,sub_self,event,ite_eq_right (fun h : j ≤ i ∧ Present x i => hv h.2),neg_zero,
    ite_self]
  exact ⟨Close.refl _ _,rfl⟩

theorem lower_terms (hx : x ∈ l+h) (hy : y ∈ l+h) (hb : b ≤ p.b) :
    Close n (termAt x b) (termAt y b) ∧
    (termAt x b).coeff n - (termAt y b).coeff n = -event x j f (b-n) := by
  rw [termAt_eq,termAt_eq]
  refine ⟨Close.sum _ (fun _ hi => (s₀.one_piece hx hy hb hi).1),?_⟩
  rw [finsetSum_coeff,finsetSum_coeff,← sum_sub_distrib,
    sum_congr rfl (fun i hi => (s₀.one_piece hx hy hb hi).2)]
  have hp := s₀.positive
  by_cases hh : n < b
  · rw [sum_eq_single_of_mem (b-n) (mem_Ico.mpr (by omega)),Nat.sub_sub_self hh.le,
      ite_eq_left rfl]
    intro i hi hne
    have := mem_Ico.mp hi
    exact ite_eq_right (by omega)
  rw [event_below (by have := s₀.j_pos;omega : b-n<j),neg_zero]
  apply sum_eq_zero
  intro i hi
  have := mem_Ico.mp hi
  exact ite_eq_right (by omega)

theorem delta (hx : x ∈ l+h) (hy : y ∈ l+h) (hb : b ≤ p.b) :
    Close n (markAt x b) (markAt y b) ∧
    (markAt x b).coeff n - (markAt y b).coeff n = swing x j n f b := by
  have h₀ := s₀.j_pos
  rcases b.eq_zero_or_pos with rfl|hp
  · rw [markAt_zero,markAt_zero,swing,Nat.zero_sub,sub_self,sub_self]
    exact ⟨Close.refl _ _,rfl⟩
  obtain ⟨he,he'⟩ := s₀.lower_terms hx hy hb
  have ha := p.half
  have ht : Close (n+1) (C (leafAt x b)*X^b) (C (leafAt y b)*X^b) := by
    by_cases hl : b ≤ n
    · have hc : leafAt x b = leafAt y b := by
        rw [leafAt,leafAt,geom_coeff,geom_coeff]
        exact congrArg HFT.High.barR (q.common _ (hl.trans_lt s₀.n_lt) _ hx _ hy)
      rw [hc];exact Close.refl _ _
    exact Close.of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
      (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  rw [markAt_eq _ hp (by rw [q.maximal _ hx];omega),
    markAt_eq _ hp (by rw [q.maximal _ hy];omega),← same_presence hx hy hb]
  by_cases hv : Present x b
  · rw [ite_eq_left hv,ite_eq_left hv]
    refine ⟨(he.add (ht.mono (by omega))).add
      (common_upper hx hy (by omega) hv hp (fun t hh => s₀.similar t (by omega)) q),?_⟩
    rw [coeff_add,coeff_add,coeff_add,coeff_add,ht.coeff (by omega : n<n+1),swing]
    linear_combination he' + s₀.upper_lead hx hy hb hp hv
  rw [ite_eq_right hv,ite_eq_right hv,add_zero,add_zero]
  refine ⟨he.add (ht.mono (by omega)),?_⟩
  rw [coeff_add,coeff_add,ht.coeff (by omega : n<n+1),add_sub_add_right_eq_sub,swing,
    event,ite_eq_right (fun h => hv h.2),zero_sub,he']

end Source
end StanleyM3.Three
end

-- === StanleyM3.Three.Telescope ===
section
/-! The signed indicators telescope to a nonempty set of actual
positions. Pairwise cancellation under index complementation would
force the same sum to be zero. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open scoped Classical
open Finset
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {f : ℚ[X]}

theorem Source.telescope (s₀ : Source p x y j d n f) (hx : x ∈ l+h) :
    ∑ i ∈ range (p.b+1), swing x j n f i ≠ 0 := by
  have hj := s₀.upto
  have hn := s₀.n_lt
  have hb := p.lower
  have hn' := s₀.positive
  have he : ∑ i ∈ range (p.b+1), event x j f (i-n) =
      ∑ i ∈ range (p.b+1-n), event x j f i := by
    rw [show p.b+1=n+(p.b+1-n) by omega,sum_range_add,
      sum_eq_zero (fun i hi => event_below
        (by have := mem_range.mp hi; have := s₀.j_pos;omega : i-n<j)),zero_add,
      Nat.add_sub_cancel_left]
    simp only [Nat.add_sub_cancel_left]
  simp only [swing,sum_sub_distrib,he]
  rw [← sum_range_add_sum_Ico (event x j f) (show p.b+1-n ≤ p.b+1 by omega), add_sub_cancel_left]
  unfold event
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_ne_zero _ s₀.ne
  have hv : 0 < ((Ico (p.b+1-n) (p.b+1)).filter (fun i => j ≤ i ∧ Present x i)).card :=
    card_pos.mpr ⟨p.b,mem_filter.mpr ⟨mem_Ico.mpr (by omega),hj,p.present hx⟩⟩
  exact Nat.cast_ne_zero.mpr hv.ne'

theorem reflected_sum (M b : ℕ) (g : ℕ → ℚ[X])
    (h₀ : ∀ i ≤ b, g i ≠ 0 → i ≤ M ∧ M-i ≤ b)
    (he : ∀ i ≤ b, ∀ j ≤ b, i+j=M → g i + g j = 0) :
    ∑ i ∈ range (b+1), g i = 0 := by
  let S := (range (b+1)).filter (fun i => i ≤ M ∧ M-i ≤ b)
  have hm (i) : i ∈ S ↔ i ≤ b ∧ i ≤ M ∧ M-i ≤ b := by
    simp only [S,mem_filter,mem_range,Nat.lt_succ_iff]
  have hS : ∑ i ∈ S, g i = ∑ i ∈ range (b+1), g i := by
    apply sum_subset (filter_subset ..)
    intro i hi hn
    by_contra h
    have h₁ : i ≤ b := Nat.le_of_lt_succ (mem_range.mp hi)
    exact hn ((hm i).mpr ⟨h₁,h₀ i h₁ h⟩)
  have hh : ∑ i ∈ S, g (M-i) = ∑ i ∈ S, g i := by
    apply sum_bij (fun i _ => M-i)
    · intro i hi
      have := (hm _).mp hi
      rw [hm];omega
    · intro i hi j hj hij
      have := (hm _).mp hi
      have := (hm _).mp hj
      omega
    · intro i hi
      have := (hm _).mp hi
      exact ⟨M-i,(hm _).mpr (by omega),by omega⟩
    intro i _
    rfl
  rw [← hS]
  apply mul_left_cancel₀ (two_ne_zero : (2:ℚ[X]) ≠ 0)
  rw [two_mul,mul_zero]
  have ht : ∑ i ∈ S, (g i+g (M-i)) = 0 := by
    refine sum_eq_zero ?_
    intro i hi
    have := (hm _).mp hi
    exact he i this.1 _ this.2.2 (by omega)
  rwa [sum_add_distrib,hh] at ht

end StanleyM3.Three
end

-- === StanleyM3.Three.FullMarks ===
section
/-! Free all positions from zero through b. The paired factor is a
linear form, and both off-diagonal factors supply the current mark. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
open MvPolynomial (pderiv)
open HighCol (At)
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {f : ℚ[X]}

def window (a b : ℕ) := Icc (a-b) a
def tallyMark (a b i : ℕ) := if i ∈ window a b then 1 else 0

theorem earlier_window (a b : ℕ) : Earlier a b (window a b) :=
  ⟨mem_Icc.mpr ⟨le_rfl,Nat.sub_le ..⟩,fun _ hi => mem_Icc.mp hi⟩

theorem in_window (ha : 2*b < a) (hi : i ≤ b) : a-i ∈ window a b :=
  mem_Icc.mpr ⟨by omega,Nat.sub_le ..⟩

theorem all_tall (ha : 2*b < a) (hb : 0 < b) : Tall a (window a b) (tallyMark a b) := by
  refine ⟨((earlier_window a b).tall ha hb).tall,fun i hi => by simp [tallyMark,hi],?_,?_⟩
  · rw [tallyMark,ite_eq_right (by rw [window,mem_Icc];omega)]
  rw [tallyMark,ite_eq_right (by rw [window,mem_Icc];omega)]

def linearMarks (a b n : ℕ) (g : ℕ → ℚ[X]) :=
  ∑ i ∈ window a b, StanleyM3.p i * stamp n (g (a-i))

theorem marks_positive (a b n : ℕ) (g : ℕ → ℚ[X]) :
    High (tallyMark a b) 1 (linearMarks a b n g) := by
  rw [High,linearMarks,map_sum]
  apply dvd_sum
  intro i hi
  rw [map_mul,cost_p,tallyMark,ite_eq_left hi]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem Source.paired_factor (s₀ : Source p x y j d n f) (hx : x ∈ l+h) (hy : y ∈ l+h) :
    At (entries (window a p.b) x - entries (window a p.b) y) n
      (linearMarks a p.b n (swing x j n f)) := by
  have ha := p.half
  have hh : (wt (x.Q-y.Q)).natDegree ≤ a := by
    rw [map_sub]
    exact (natDegree_sub_le ..).trans (max_le ((bounds _).1.trans_eq (q.maximal _ hx))
      ((bounds _).1.trans_eq (q.maximal _ hy)))
  have h₀ : X^k ∣ Disjoint.base encode (x.Q-y.Q) := base_agree _
    (q.failure.pref.qagree q.toPair (by have := q.half;omega) hx hy)
  have ht (i) (hi : i ∈ window a p.b) :
      X^n ∣ geom (pderiv i (x.Q-y.Q)) ∧
      (geom (pderiv i (x.Q-y.Q))).coeff n = swing x j n f (a-i) := by
    have hv := mem_Icc.mp hi
    have he := s₀.delta hx hy (b := a-i) (by omega)
    rw [markAt,markAt,E_eq (q.maximal _ hx),E_eq (q.maximal _ hy),Nat.sub_sub_self hv.2] at he
    rw [map_sub,map_sub,coeff_sub];exact he
  rw [entries,HighCol.scaled,HighCol.scaled,← map_sub,tailQ,tailQ,q.maximal _ hx,
    q.maximal _ hy,sub_sub_sub_cancel_right,free_linear (all_tall ha p.b_pos).tall hh]
  constructor
  · exact dvd_add (mono_dvd h₀ s₀.n_lt.le)
      (dvd_sum fun i hi => dvd_mul_of_dvd_right (encode_order (ht i hi).1) _)
  rw [coeff_add,X_pow_dvd_iff.mp h₀ _ s₀.n_lt,zero_add,finsetSum_coeff,linearMarks]
  apply sum_congr rfl
  intro i hi
  rw [coeff_C_mul,encoded_layer,(ht _ hi).2]
  rfl

end StanleyM3.Three
end

-- === StanleyM3.Three.MatchedRow ===
section
/-! Before substituting a root, the first full polynomial layer is
the square of the current mark times the signed linear form, with
one common multiplier whose cleared value is nonzero. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
open HighCol (At)
variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {f : ℚ[X]} {w : ℕ}

structure CubicRow (a b n w : ℕ) (l h u v : Multiset RTree)
    (g : ℕ → ℚ[X]) (H : R) : Prop where
  half : 2*b < a
  pos : 0 < b
  ne : clearMarks H ≠ 0
  low : X^w ∣ free (window a b) (delta l h u v)
  value : (free (window a b) (delta l h u v)).coeff w =
    StanleyM3.p (a-b)^2 * (linearMarks a b n g * H)

theorem matched_other (hp : p.matched) (hx : x ∈ l) :
    ∃ y t, y ∈ h ∧ h = y ::ₘ t ∧ p.seg x = p.seg y ∧
      t.card = 2 ∧ ∀ z ∈ t, z ∈ l+h ∧ p.seg z ≠ p.seg x := by
  have he : p.seg x ∈ h.map p.seg := by rw [← hp.1];exact Multiset.mem_map_of_mem _ hx
  obtain ⟨y,hy,hs⟩ := Multiset.mem_map.mp he
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem hy
  have hn := hp.2
  rw [hp.1,congrArg (Multiset.map p.seg) ht,Multiset.map_cons,Multiset.nodup_cons] at hn
  have hc := q.lenR
  rw [ht,Multiset.card_cons] at hc
  refine ⟨y,t,hy,ht,hs.symm,by omega,?_⟩
  intro z hz
  exact ⟨Multiset.mem_add.mpr (.inr (by rw [ht];exact Multiset.mem_cons_of_mem hz)),
    fun e => hn.1 (Multiset.mem_map.mpr ⟨z,hz,e.trans hs.symm⟩)⟩

theorem leading_matched (q : Alpha a 3 s c k l h u v) (hx : x ∈ l) (ha : 2*b < a) (hb : 0 < b)
    {g : ℕ → ℚ[X]} {D : R}
    (he : At (array (window a b) h x) w
      (-(StanleyM3.p (a-b)^2*(linearMarks a b n g*D)))) :
    Leading a l h u v (window a b) w := by
  apply root_lift q hx (all_tall ha hb) he.dvd
  rw [he.coeff,High,map_neg]
  have hu (F:R[X]) (hf : X^3 ∣ F) : X^3 ∣ -F := dvd_neg.mpr hf
  refine hu _ ?_
  rw [map_mul,map_pow,cost_p,tallyMark,
    ite_eq_left (earlier_window a b).mem,pow_one,mul_pow,map_mul,
    show 3 = 2+1 by decide,pow_add]
  exact mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_of_dvd_left (marks_positive ..) _)

theorem matched_row (tr : Journey q p) (hp : p.matched) (hx : x ∈ l) :
    ∃ y j d n f w H, Source p x y j d n f ∧ y ∈ h ∧ p.seg x = p.seg y ∧
      w ≤ n+2*(p.d-2) ∧ CubicRow a p.b n w l h u v (swing x j n f) H := by
  obtain ⟨y,t,hy,ht,hs,hc,hv⟩ := matched_other hp hx
  obtain ⟨j,d,n,f,hf⟩ := tr.source hx hy
  have hx' : x ∈ l+h := by simp [hx]
  have hy' : y ∈ l+h := by simp [hy]
  obtain ⟨i,g,_,hi,hg,hg'⟩ := old_product tr.trail hx' hv
  rw [hc] at hi hg'
  let S := window a p.b
  let B := stamp i g
  let H := B * (free S (forest v)).coeff 0
  have he : At (array S h x) (n+i)
      (-(StanleyM3.p (a-p.b)^2*(linearMarks a p.b n (swing x j n f)*B))) := by
    have h₁ := hf.paired_factor hx' hy'
    have h₂ : At (entries S y - entries S x) n (-(linearMarks a p.b n (swing x j n f))) := by
      rw [← neg_sub]
      exact ⟨dvd_neg.mpr h₁.dvd,by rw [coeff_neg,h₁.coeff]⟩
    rw [congrArg (fun t => array S t x) ht,array,HighCol.cross_cons]
    convert h₂.mul (hg' S (earlier_window ..)) using 1
    unfold B;ring
  have hl := leading_matched (q := q) hx p.half p.b_pos he
  refine ⟨y,j,d,n,f,n+i,H,hf,hy,hs,by omega,p.half,p.b_pos,?_,hl.full_low,?_⟩
  · unfold H B S
    rw [map_mul,clear_stamp,clear_coeff ((earlier_window ..).above p.half p.b_pos),
      geom_zero (forest_bound v).2,mul_one]
    exact hg
  rw [hl.full_value q.toPair hx he.dvd,he.coeff,neg_neg]
  unfold H S;ring

end StanleyM3.Three
end

-- === StanleyM3.Three.CubicDerivative ===
section
/-! Extract the cubic layer from the full marked polynomial. A
repeated current mark gives an additional factor three. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_mul pderiv_comm pderiv_X_self pderiv_X_of_ne)
open Finset
variable {g : ℕ → ℚ[X]} {w : ℕ} {H : R}

theorem linear_zero (ha : 2*b<a) (hb : 0<b) (n : ℕ) (g : ℕ → ℚ[X]) :
    clearMarks (linearMarks a b n g) = 0 := by
  rw [linearMarks,map_sum]
  apply sum_eq_zero
  intro i hi
  rw [map_mul,clear_high ((earlier_window ..).above ha hb _ hi),zero_mul]

theorem linear_derivative (ha : 2*b<a) (hb : 0<b) (hi : i ∈ window a b)
    (n : ℕ) (g : ℕ → ℚ[X]) (H : R) :
    clearMarks (pderiv i (linearMarks a b n g * H)) = g (a-i) * clearMarks H := by
  rw [pderiv_mul,map_add,map_mul,map_mul,linear_zero ha hb,zero_mul,add_zero,
    linearMarks,map_sum,map_sum]
  congr 1
  rw [sum_eq_single_of_mem i hi]
  · rw [pderiv_mul,show pderiv i (p i) = 1 from pderiv_X_self i,one_mul,map_add,map_mul,
      clear_high ((earlier_window ..).above ha hb _ hi),zero_mul,add_zero,clear_stamp]
  intro j hj hne
  rw [pderiv_mul,show pderiv i (p j) = 0 from pderiv_X_of_ne hne,zero_mul,zero_add,
    map_mul,clear_high ((earlier_window ..).above ha hb _ hj),zero_mul]

theorem clear_next (hi : 1 < i) (F : R) (n : ℕ) :
    clearMarks (pd i (n+1) (p i^n * F)) =
      ((n+1).factorial : ℚ[X]) * clearMarks (pderiv i F) := by
  induction n with
  | zero => simp only [pow_zero,one_mul,pd_succ,pd_zero];norm_num
  | succ n ih =>
    rw [show p i^(n+1) * F = p i * (p i^n*F) by ring,
      pd_affine MvPolynomial.pderiv_one (show pderiv i (p i)=1 from pderiv_X_self i),
      map_add,map_mul,clear_high hi,zero_mul,zero_add,map_nsmul,Nat.add_sub_cancel,
      one_mul,ih,nsmul_eq_mul,Nat.factorial_succ (n+1),Nat.cast_mul,mul_assoc]

theorem cubic_clear (hi : 1 < i) (j : ℕ) (F : R) :
    clearMarks (pderiv j (pd i 2 (p i^2 * F))) =
      (if j = i then 6 else 2) * clearMarks (pderiv j F) := by
  by_cases h : j = i
  · subst j
    rw [← pd_succ,clear_next hi,ite_eq_left rfl]
    norm_num [Nat.factorial]
  have hd : pderiv j (p i ^ 2) = 0 := by
    rw [MvPolynomial.pderiv_pow,show pderiv j (p i) = 0 from pderiv_X_of_ne (Ne.symm h),mul_zero]
  rw [pd_comm,pderiv_mul,hd,zero_mul,zero_add,clear_pd hi,ite_eq_right h]
  norm_num [Nat.factorial]

theorem fewer (hi : 1 < i) (hj : j ≠ i) (hk : k ≠ i) (F : R) :
    clearMarks (pderiv j (pderiv k (pderiv i (p i^2*F)))) = 0 := by
  have hd (t) (ht : t ≠ i) (G : R) : pderiv t (p i^2 * G) = p i^2 * pderiv t G := by
    rw [pderiv_mul,MvPolynomial.pderiv_pow,show pderiv t (p i)=0 from pderiv_X_of_ne ht.symm,
      mul_zero,zero_mul,zero_add]
  rw [pderiv_comm k i,pderiv_comm j i,hd k hk,hd j hj]
  exact clear_lower hi _ 1

end StanleyM3.Three
end

-- === StanleyM3.Three.MixedCompletion ===
section
/-! Completion after two repeated marks and one further mark.
The identity allows all three indices to coincide. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_comm)
variable {w : ℕ}

def slice (w : ℕ) (F : R) := (geom F).coeff w

theorem completion_geo (hz : complete n F = 0)
    (hb : 0 < b) (hc : 0 < c) (hi : 0 < i)
    (hn : n = m*b+t*c+i+w) (hl : X^w ∣ geom (pderiv i (M3.mix b c m t F))) :
    (m:ℚ[X])*slice w (pderiv i (M3.mix b c (m-1) t F)) +
      (t:ℚ[X])*slice w (pderiv i (M3.mix b c m (t-1) F)) +
      slice w (M3.mix b c m t F) = 0 := by
  have he := congrArg (pderiv i) (mix_complete F hb hc (show n = m*b+t*c+(i+w) by omega))
  rw [hz,show M3.mix b c m t 0 = 0 by simp [M3.mix],map_zero,map_add,map_add,map_nsmul,map_nsmul,
    Connected.pderiv_layer,Connected.pderiv_layer,ite_eq_left (by omega),ite_eq_left (by omega),
    Connected.pderiv_complete _ hi (by omega),show i+w-i=w by omega] at he
  have h := congrArg (fun z => (geom z).coeff w) he
  rw [map_zero,coeff_zero,map_add,map_add,map_add,early_complete hl,add_zero,
    map_nsmul,map_nsmul,geom_layer,geom_layer,geom_layer,coeff_add,coeff_add,
    nsmul_eq_mul,nsmul_eq_mul,coeff_natCast_mul,coeff_natCast_mul,
    coeff_C_mul_X_pow,coeff_C_mul_X_pow,coeff_C_mul_X_pow,ite_eq_left rfl,
    ite_eq_left rfl,ite_eq_left rfl,eq_comm] at h
  exact h

theorem completion_two (hz : complete n F = 0)
    (hb : 0 < b) (hi : 0 < i) (hj : 0 < j)
    (hn : n = m*b+i+j+w) (hl : X^w ∣ geom (pderiv j (pderiv i (pd b m F)))) :
    (m:ℚ[X])*slice w (pderiv j (pderiv i (pd b (m-1) F))) +
      slice w (pderiv j (pd b m F)) + slice w (pderiv i (pd b m F)) = 0 := by
  have he := completion_geo (t := 1) hz hb hi hj (by omega : n = m*b+1*i+j+w)
    (by rw [M3.mix,pd_succ,pd_zero];exact hl)
  simpa only [M3.mix,pd_succ,pd_zero,Nat.sub_self,Nat.cast_one,one_mul] using he

theorem raw_vanish (hh : Agree n F 0)
    (hn : m*b+i+w < n) : slice w (pderiv i (pd b m F)) = 0 := by
  have hd := ((hh.iter b m).pd i)
  rw [pd_zero_poly,map_zero] at hd
  rw [slice,geom_coeff,layers_agree hd (by omega),map_zero]

end StanleyM3.Three
end

-- === StanleyM3.Three.Complement ===
section
/-! Complete the cubic monomials at complementary positions. When
one position is b its multiplicity changes both resulting terms by
the same factor. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open MvPolynomial (pderiv pderiv_comm)
variable {g : ℕ → ℚ[X]} {w : ℕ} {H : R}

namespace CubicRow
variable (r₀ : CubicRow a b n w l h u v g H)
include r₀

theorem above {j} (hi : j ∈ window a b) : 1 < j :=
  (earlier_window a b).above r₀.half r₀.pos _ hi

theorem main (hi : i ≤ b) :
    slice w (pderiv (a-i) (pd (a-b) 2 (delta l h u v))) =
      (if i = b then 6 else 2) * (g i * clearMarks H) := by
  have hb := r₀.half
  have hp := in_window hb hi
  rw [slice,pd_mixed_extract (earlier_window ..) hb r₀.pos hp,r₀.value,
    cubic_clear (r₀.above (in_window hb le_rfl)),linear_derivative hb r₀.pos hp,
    Nat.sub_sub_self (by omega)]
  simp only [show a-i=a-b ↔ i=b by omega]

theorem raw_limit (q : Alpha a 3 s c k l h u v) (hi : i ≤ b) (hg : g i ≠ 0) :
    2*a+s < 2*(a-b)+(a-i)+w := by
  by_contra! hn
  have hv := raw_vanish (m := 2) (b := a-b) (i := a-i) (w := w)
    (agree_sub.mpr q.interval) (by omega)
  rw [← delta,r₀.main hi] at hv
  exact mul_ne_zero (by split <;> norm_num) (mul_ne_zero hg r₀.ne) hv

theorem residual_low (hi : i ≤ b) (hj : j ≤ b) :
    X^w ∣ geom (pderiv (a-j) (pderiv (a-i) (pd (a-b) 2 (delta l h u v)))) := by
  have hi' := in_window r₀.half hi
  have hj' := in_window r₀.half hj
  have hb := in_window r₀.half le_rfl
  apply X_pow_dvd_iff.mpr
  intro t ht
  rw [← clear_coeff (S := window a b) (fun _ h => r₀.above h),
    ← free_pd hj' (r₀.above hj'),← free_pd hi' (r₀.above hi'),
    ← free_pd_iter hb (r₀.above hb),X_pow_dvd_iff.mp r₀.low t ht,
    pd_zero_poly,map_zero,map_zero,map_zero]

theorem remaining (hi : i ≤ b) (hj : j ≤ b) (hi' : i ≠ b) (hj' : j ≠ b) :
    slice w (pderiv (a-j) (pderiv (a-i) (pd (a-b) 1 (delta l h u v)))) = 0 := by
  have hi'' := in_window r₀.half hi
  have hj'' := in_window r₀.half hj
  have hb := in_window r₀.half le_rfl
  rw [slice,← clear_coeff (S := window a b) (fun _ h => r₀.above h),
    ← free_pd hj'' (r₀.above hj''),← free_pd hi'' (r₀.above hi''),
    ← free_pd_iter hb (r₀.above hb),r₀.value,pd_succ,pd_zero]
  exact fewer (r₀.above hb) (by have := r₀.half;omega) (by have := r₀.half;omega) _

theorem complement (q : Alpha a 3 s c k l h u v) (hi : i ≤ b) (hj : j ≤ b)
    (hn : 3*a+s+1 = 2*(a-b)+(a-i)+(a-j)+w) : g i+g j = 0 := by
  have hb := r₀.half
  have he := completion_two (zero_delta q.toPair)
    (by omega : 0 < a-b) (by omega : 0 < a-i) (by omega : 0 < a-j) hn
    (r₀.residual_low hi hj)
  apply mul_right_cancel₀ r₀.ne
  by_cases h₁ : i = b
  · subst i
    rw [← pd_succ,r₀.main hj,r₀.main le_rfl,ite_eq_left rfl,Nat.cast_ofNat] at he
    by_cases h₂ : j = b
    · subst j
      rw [ite_eq_left rfl] at he
      apply mul_left_cancel₀ (by norm_num : (12:ℚ[X]) ≠ 0)
      linear_combination he
    rw [ite_eq_right h₂] at he
    apply mul_left_cancel₀ (by norm_num : (6:ℚ[X]) ≠ 0)
    linear_combination he
  by_cases h₂ : j = b
  · subst j
    rw [pderiv_comm (a-b) (a-i),← pd_succ,r₀.main hi,r₀.main le_rfl,ite_eq_left rfl,
      ite_eq_right h₁,Nat.cast_ofNat] at he
    apply mul_left_cancel₀ (by norm_num : (6:ℚ[X]) ≠ 0)
    linear_combination he
  rw [r₀.remaining hi hj h₁ h₂,mul_zero,zero_add,r₀.main hi,r₀.main hj,
    ite_eq_right h₁,ite_eq_right h₂] at he
  apply mul_left_cancel₀ (two_ne_zero : (2:ℚ[X]) ≠ 0)
  linear_combination he

end CubicRow
end StanleyM3.Three
end

-- === StanleyM3.Three.AllComplete ===
section
/-! The strengthened spacing bound after a genuine matching. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {p z : Record q}

variable {f : ℚ[X]} {w : ℕ} {H : R}

theorem Source.first_change (s₀ : Source p x y j d n f) : swing x j n f j ≠ 0 := by
  have hj := s₀.j_pos
  have hn := s₀.positive
  rw [swing,event_below (show j-n<j by omega),sub_zero,event_same s₀.actual,ite_eq_left le_rfl]
  exact s₀.ne

theorem Source.budget (s₀ : Source p x y j d n f) (hx : x ∈ l+h)
    (hr : CubicRow a p.b n w l h u v (swing x j n f) H) :
    3*p.b+j+s+2 ≤ a+w := by
  let M := a+w-(2*p.b+s+1)
  have ha := p.half
  have hj := s₀.upto
  have hl := hr.raw_limit q hj s₀.first_change
  by_contra! h
  apply s₀.telescope hx
  apply reflected_sum M
  · intro i hi hv
    have he := hr.raw_limit q hi hv
    have hb : j ≤ i := by
      by_contra! ht
      rw [swing,event_below ht,event_below (show i-n<j by omega),sub_self] at hv
      exact hv rfl
    unfold M
    omega
  intro i hi r hr' he
  apply hr.complement q hi hr'
  unfold M at he
  omega

/-- At least one record strictly after k was disjoint, and spacing by
the original first weights was maintained. A current matching then
leaves room for all marks through b+k. -/
theorem allcomplete (tr : Journey q p) (hp : p.matched) : 2*p.b+2*k < a := by
  obtain ⟨x,hx⟩ := q.exists_left
  obtain ⟨y,j,d,n,f,w,H,hs,_,he,hw,hr⟩ := matched_row tr hp hx
  have hb := hs.budget (by simp [hx]) hr
  have hl := hs.late
  have hd := hs.degree
  have hp' := p.geo_le
  rcases hs.step with h|h
  · exfalso
    apply hs.changed
    rw [h.1];exact he
  omega

theorem matched_step (tr : Journey q p) (hp : p.matched) :
    ∃ z, Step p z ∧ z.raw < p.raw := by
  have ha := allcomplete tr hp
  have ht := below_k tr.trail
  obtain ⟨e,he,hv⟩ := advance_matched tr.trail tr.later hp (by omega)
  obtain ⟨z,hz,hd,_⟩ := hv.extend (by omega)
  have hs : Step p z := ⟨tr.trail,by rwa [hz,Nat.add_sub_cancel_left],by omega⟩
  exact ⟨z,hs,z.raw_lt.trans_le hs.descending⟩

end StanleyM3.Three
end

-- === StanleyM3.Three.Capacity ===
section
/-! A branch accommodates at most two marks of size at least r.
A mark of size at least z uses both places, since z+r>a. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
variable {z : ℕ} {S : Finset ℕ} {d' : ℕ → ℕ}

structure Band (a r z : ℕ) (S : Finset ℕ) : Prop where
  big : 1 < r
  high : z+r > a
  triple : 3*r > a
  ordered : r < z
  top : z ≤ a
  mem : r ∈ S
  prev : z ∈ S
  bounded : ∀ i ∈ S, r ≤ i ∧ i ≤ a

def charge (r z i : ℕ) := if i < r then 0 else if i < z then 1 else 2
def slots (r z i : ℕ) := if i < r then 0 else if i < z ∧ i < 2*r then 1 else 2

theorem slots_mono (hi : i ≤ j) : slots r z i ≤ slots r z j := by
  unfold slots;split_ifs <;> omega

theorem slots_step (ha : 3*r>a) (hz : z+r>a) (hi : i ≤ j) (hj : j ≤ a) :
    slots r z (j-i) + charge r z i ≤ slots r z j := by
  unfold slots charge;split_ifs <;> omega

theorem slots_bound (i : ℕ) : slots r z i ≤ 2 := by unfold slots;split_ifs <;> omega

namespace Band
variable (w : Band a r z S)
include w

theorem above (hi : i ∈ S) : 1 < i := w.big.trans_le (w.bounded _ hi).1

theorem free_sparse (hd : d' 0 = 0) (he : d' 1 = 0) (hd' : ∀ i, d' i ≤ charge r z i)
    (F : R) (hi : i ≤ a) : Sparse d' (slots r z i) (free S (layer F i)) := by
  induction F using MvPolynomial.induction_on generalizing i with
  | C x =>
    have hc : wt (MvPolynomial.C x : R) = C (MvPolynomial.C x) := by
      simp [wt,algebraMap_apply,MvPolynomial.algebraMap_eq]
    rw [layer,hc,coeff_C]
    split
    · have hn : free S (MvPolynomial.C x) = C (MvPolynomial.C x) := by
        simp [free,moved,algebraMap_apply,MvPolynomial.algebraMap_eq]
      rw [hn]
      exact Sparse.constant (by simp [Thin,cost,algebraMap_apply,MvPolynomial.algebraMap_eq])
    rw [map_zero];exact Sparse.zero _ _
  | add A B hA hB =>
    rw [Connected.layer_add,map_add]
    exact (hA hi).add (hB hi)
  | mul_X F j ih =>
    rw [layer_mul_p]
    split
    · next hj =>
      have hp : Sparse d' (charge r z j) (free S (StanleyM3.p j)) := by
        rw [free_p]
        apply Sparse.add
        · intro n
          rw [coeff_C_mul_X_pow]
          split
          · rw [Thin,cost_encoded hd he,natDegree_C];omega
          simp [Thin]
        split
        · exact Sparse.constant (by rw [Thin,cost_p];exact
            (natDegree_C_mul_X_pow_le ..).trans (hd' j))
        exact Sparse.zero _ _
      rw [map_mul]
      exact ((ih (by omega)).mul hp).mono (slots_step w.triple w.high hj hi)
    rw [map_zero];exact Sparse.zero _ _

theorem sparse (hd : d' 0 = 0) (he : d' 1 = 0) (hd' : ∀ i, d' i ≤ charge r z i)
    (hf : (wt F).natDegree ≤ a) :
    Sparse d' (slots r z (wt F).natDegree) (free S F) := by
  let n := (wt F).natDegree
  conv_rhs => rw [expand (Nat.lt_succ_self n : (wt F).natDegree < n+1),map_sum]
  apply Sparse.sum
  intro i hi
  have hl : i ≤ (wt F).natDegree := Nat.le_of_lt_succ (mem_range.mp hi)
  exact (w.free_sparse hd he hd' F (hl.trans hf)).mono (slots_mono hl)

end Band
end StanleyM3.Three
end

-- === StanleyM3.Three.Budgets ===
section
/-! Bounds on the columns of the three-factor product and on
the remaining degree after a prescribed power of a mark. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
open HighCol (factors)
open MvPolynomial (pderiv)
variable {z w : ℕ} {S : Finset ℕ} {d' : ℕ → ℕ}

theorem factor_slots {f : RTree → R[X]} (hf : ∀ x ∈ l, Sparse d' 2 (f x)) (i : ℕ) :
    Sparse d' (2*(l.card-i)) ((factors f l).coeff i) := by
  induction l using Multiset.induction_on generalizing i with
  | empty =>
    rw [HighCol.factors,Multiset.map_zero,Multiset.prod_zero,coeff_one]
    split
    · exact (Sparse.one d').mono (Nat.zero_le _)
    exact Sparse.zero _ _
  | cons x l ih =>
    have hx := hf x (by simp)
    have hh := ih (fun y hy => hf y (by simp [hy]))
    rw [HighCol.factors_cons,add_mul,coeff_add,coeff_C_mul,Multiset.card_cons]
    cases i with
    | zero =>
      rw [coeff_X_mul_zero,zero_add]
      exact (hx.mul (hh 0)).mono (by omega)
    | succ i =>
      rw [coeff_X_mul,Nat.add_sub_add_right]
      apply (hh i).add
      by_cases hi : i < l.card
      · exact (hx.mul (hh (i+1))).mono (by omega)
      have hd := degree_factors f l
      rw [coeff_eq_zero_of_natDegree_lt (by omega : (factors f l).natDegree < i+1),mul_zero]
      exact Sparse.zero _ _

theorem thin_cost (hi : charge r z i = n) : Thin (charge r z) n (p i) := by
  rw [Thin,cost_p,hi];exact natDegree_C_mul_X_pow_le ..

theorem thin_pd (h : Thin d' n F) (he : pderiv i F ≠ 0) :
    (cost d' (pderiv i F)).natDegree + d' i ≤ n := by
  have hx := leadingCoeff_ne_zero.mpr (nonzero_cost d' he)
  let w := (cost d' (pderiv i F)).natDegree
  have hv : (cost d' F).coeff (w+d' i) ≠ 0 := by
    intro e
    have hh := cost_partial d' F (w+d' i) i
    rw [e,map_zero,ite_eq_left (Nat.le_add_left ..),Nat.add_sub_cancel] at hh
    exact hx hh.symm
  exact (le_natDegree_of_ne_zero hv).trans h

theorem thin_limit (h : Thin d' n F) (hi : n < d' i) : pderiv i F = 0 := by
  by_contra he
  have := thin_pd h he
  omega

theorem thin_after (h : Thin d' n F) (i : ℕ) : Thin d' (n-d' i) (pderiv i F) := by
  by_cases he : pderiv i F = 0
  · simp [he,Thin]
  have := thin_pd h he
  rw [Thin];omega

theorem thin_extract (h : Thin d' n (p r ^ t * F)) :
    Thin d' (n-t*d' r) F := by
  by_cases hf : F = 0
  · simp [Thin,hf]
  have hp : p r ≠ 0 := MvPolynomial.X_ne_zero _
  have hc := nonzero_cost d' hp
  have he := nonzero_cost d' hf
  have hz : (cost d' (p r)).natDegree = d' r := by rw [cost_p,natDegree_C_mul_X_pow _ _ hp]
  rw [Thin,map_mul,map_pow,natDegree_mul (pow_ne_zero _ hc) he,natDegree_pow,hz] at h
  rw [Thin];omega

namespace Band
variable (w₀ : Band a r z S)
include w₀

theorem mark_price : charge r z r = 1 := by simp [charge,w₀.ordered]

theorem top_price : charge r z z = 2 := by simp [charge,not_lt.mpr w₀.ordered.le]

theorem minor (q : Alpha a m s c k l h u v) (hs : u ≠ v → s < z ∧ s < 2*r) :
    Sparse (Disjoint.indicator r) 1 (free S (forest u-forest v)) := by
  by_cases hu : u=v
  · rw [hu,sub_self,map_zero];exact Sparse.zero _ _
  obtain ⟨hs₁,hs₂⟩ := hs hu
  have hu' (t : Multiset RTree) (ht : total t = s) :
      Sparse (Disjoint.indicator r) 1 (free S (forest t)) := by
    have hh := (forest_bound t).1.trans_eq ht
    have hr := w₀.big
    have h₀ : Disjoint.indicator r 0 = 0 := ite_eq_right (by omega)
    have h₁ : Disjoint.indicator r 1 = 0 := ite_eq_right (by omega)
    have h₂ (i) : Disjoint.indicator r i ≤ charge r z i := by
      unfold Disjoint.indicator charge;split_ifs <;> omega
    apply (w₀.sparse h₀ h₁ h₂ (hh.trans (q.small_lt.trans q.smaller).le)).mono
    unfold slots;split_ifs <;> omega
  rw [map_sub]
  exact Sparse.sub (hu' u q.totL) (hu' v q.totR)

theorem columns (q : Pair a m s l h u v) (i : ℕ) :
    Sparse (charge r z) (2*(m-i)) ((Main S l h).coeff i) := by
  have hb := w₀.big
  have he (x : RTree) (hx : x.order = a) : Sparse (charge r z) 2 (entries S x) :=
    (w₀.sparse (by simp [charge,show 0 < r by omega]) (by simp [charge,hb])
      (fun _ => le_rfl) (Obstruction.tail_bound hx)).mono (slots_bound _)
  rw [Main,coeff_sub]
  apply Sparse.sub
  · rw [← q.lenL]
    exact factor_slots (fun _ hx => he _ (q.left _ hx)) i
  rw [← q.lenR]
  exact factor_slots (fun _ hx => he _ (q.right _ hx)) i

end Band
end StanleyM3.Three
end

-- === StanleyM3.Three.Dividing ===
section
/-! Extract an actual power of the cost-one variable from a vanishing
cost interval. This removes lower powers before evaluating the root. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

open Finset
open MvPolynomial (pderiv pderiv_mul pderiv_X_self pderiv_X_of_ne)
variable {w z : ℕ} {S : Finset ℕ}

theorem indicator_coeff (r : ℕ) (F : R) (i : ℕ) :
    p r ^ i ∣ (cost (Disjoint.indicator r) F).coeff i := by
  induction F using MvPolynomial.induction_on generalizing i with
  | C t =>
    have h : cost (Disjoint.indicator r) (MvPolynomial.C t) = C (MvPolynomial.C t) := by
      simp [cost,algebraMap_apply,MvPolynomial.algebraMap_eq]
    rw [h,coeff_C]
    split
    · next hi => rw [hi,pow_zero];exact one_dvd _
    exact dvd_zero _
  | add _ _ h₁ h₂ => rw [map_add,coeff_add];exact dvd_add (h₁ i) (h₂ i)
  | mul_X F j ih =>
    rw [cost_mul_p]
    by_cases hj : j = r
    · subst j
      rw [Disjoint.indicator,ite_eq_left rfl]
      split
      · next h =>
        conv_lhs => rw [← Nat.sub_add_cancel h,pow_succ]
        exact mul_dvd_mul (ih _) (dvd_refl _)
      exact dvd_zero _
    rw [Disjoint.indicator,ite_eq_right hj,ite_eq_left (Nat.zero_le _),Nat.sub_zero]
    exact dvd_mul_of_dvd_left (ih _) _

theorem factor_high (he : High (Disjoint.indicator r) n F) : p r ^ n ∣ F := by
  rw [← Pairing.cost_eval (Disjoint.indicator r) F,eval_eq_sum_range]
  apply dvd_sum
  intro i _
  by_cases hi : i < n
  · rw [X_pow_dvd_iff.mp he i hi,zero_mul];exact dvd_zero _
  exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (not_lt.mp hi)).trans (indicator_coeff _ _ i)) _

theorem high_power (r n : ℕ) (F : R) : High (Disjoint.indicator r) n (p r ^ n * F) := by
  rw [High,map_mul,map_pow,cost_p,Disjoint.indicator,ite_eq_left rfl,pow_one,mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_left ..) _

theorem pd_extra (hi : i ≠ r) (n : ℕ) (F : R) :
    pderiv i (p r^n*F) = p r^n * pderiv i F := by
  rw [pderiv_mul,MvPolynomial.pderiv_pow,show pderiv i (p r) = 0 from
    pderiv_X_of_ne hi.symm,mul_zero,zero_mul,zero_add]

theorem full_extraction (hS : ∀ i ∈ S, 1 < i) (hr : r ∈ S)
    (he : (free S F).coeff w = p r ^ n * G) :
    slice w (pd r n F) = (n.factorial:ℚ[X]) * clearMarks G := by
  rw [slice,← clear_coeff hS,← free_pd_iter hr (hS _ hr),he,clear_pd (hS _ hr)]

theorem marked_extraction (hS : ∀ i ∈ S, 1 < i) (hr : r ∈ S)
    (he : (free S F).coeff w = p r ^ n * G)
    (hi : i ∈ S) (hne : i ≠ r) :
    slice w (pderiv i (pd r n F)) = (n.factorial:ℚ[X]) * clearMarks (pderiv i G) := by
  rw [pd_comm]
  exact full_extraction hS hr (by rw [← free_pd hi (hS _ hi),he,pd_extra hne])

theorem lower_extraction (hS : ∀ i ∈ S, 1 < i) (hr : r ∈ S)
    (he : (free S F).coeff w = p r ^ n * G) (hn : 0 < n) :
    slice w (pd r (n-1) F) = 0 := by
  rw [slice,← clear_coeff hS,← free_pd_iter hr (hS _ hr),he]
  convert clear_lower (hS _ hr) G (n-1) using 1
  rw [Nat.sub_add_cancel hn]

end StanleyM3.Three
end

-- === StanleyM3.Three.Front ===
section
/-! At the first product order strip the smallest power of the new
mark. The remaining coefficients retain the original restrictions
on weight and on the number of available factors. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open Finset

def root (S : Finset ℕ) (x : RTree) := (-entries S x).coeff 0
def minor (S : Finset ℕ) (u : Multiset RTree) := (free S (forest u)).coeff 0

structure Front (q : Alpha a 3 s c k l h u v) (r z : ℕ) (S : Finset ℕ)
    (x : RTree) (w t : ℕ) (G : R) : Prop extends Band a r z S where
  left : x ∈ l
  positive : 0 < w
  power : 2 ≤ t
  small : u ≠ v → s < z ∧ s < 2*r
  start : HighCol.At (array S h x) w (-(p r ^ t * G))

namespace Front
variable (P : Front q r z S x w t G)
include P

theorem precision :
    ∀ i, X^w ∣ (transformed a l h u v (free S)).coeff i :=
  root_precision q.toPair P.left P.start.dvd

theorem full_low : X^w ∣ free S (delta l h u v) := by
  rw [← cost_full (free S) a]
  exact dvd_eval P.precision _

theorem small_equal : minor S u = minor S v := by
  have h := X_pow_dvd_iff.mp (P.precision 3) _ P.positive
  rwa [transformed_coeff,q.col_top,map_sub,coeff_sub,sub_eq_zero] at h

theorem at_root :
    (stage (transformed a l h u v (free S)) w).eval (root S x) =
      p r ^ t * G * minor S u := by
  rw [root,root_coeff q.toPair P.left P.start.dvd,P.start.coeff,neg_neg,P.small_equal]
  rfl

theorem high_full (i : ℕ) :
    High (Disjoint.indicator r) t ((free S (col a l h u v i)).coeff w) := by
  apply high_columns q.toPair (free_graded S) (root_constant S x)
  change High _ _ ((stage _ _).eval (root S x))
  rw [P.at_root,mul_assoc]
  exact high_power ..

theorem minor_vanish : (free S (forest u-forest v)).coeff w = 0 := by
  have hs := P.high_full 3
  rw [q.col_top] at hs
  exact (P.toBand.minor q P.small w).zero hs P.power

theorem full_column (i : ℕ) :
    (free S (col a l h u v i)).coeff w = ((Main S l h).coeff i).coeff w * minor S u :=
  remove_minor_at q.toPair (free_graded S) P.precision P.minor_vanish i

theorem high_main (i : ℕ) :
    High (Disjoint.indicator r) t (((Main S l h).coeff i).coeff w) := by
  have hh := P.high_full i
  rw [P.full_column,High,map_mul] at hh
  exact cancel_cost (graded_unit (free_graded S) _ _) hh

theorem main_eval :
    (stage (Main S l h) w).eval (root S x) = p r ^ t * G := by
  have he : stage (transformed a l h u v (free S)) w =
      stage (Main S l h) w * C (minor S u) := by
    ext i : 2
    rw [stage_coeff,transformed_coeff,P.full_column,coeff_mul_C,stage_coeff]
  have hh := P.at_root
  rw [he,eval_mul,eval_C] at hh
  exact mul_right_cancel₀ (HighCol.small_unit (free_graded S) u) hh

omit P in
theorem main_direct (q : Alpha a 3 s c k l h u v) (i : ℕ) :
    ((Main S l h).coeff i).coeff w =
      (free S ((mark a (M3.core l h)).coeff i)).coeff w := by
  have he : (mark a (M3.core l h)).map (free S).toRingHom = Main S l h := by
    rw [M3.core,map_sub,Polynomial.map_sub,HighCol.factor_image _ q.left,
      HighCol.factor_image _ q.right]
    rfl
  rw [← he,coeff_map];rfl

end Front
end StanleyM3.Three
end

-- === StanleyM3.Three.Stripped ===
section
/-! A quadratic polynomial in the root variable after removing the
lowest power of the new mark. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open Finset

def coreCol (a : ℕ) (l h : Multiset RTree) (i : ℕ) :=
  (mark a (M3.core l h)).coeff i

structure Stripped (q : Alpha a 3 s c k l h u v) (r z : ℕ) (S : Finset ℕ)
    (x : RTree) (w t : ℕ) (G : R) (N : ℕ → R) : Prop extends Front q r z S x w t G where
  column : ∀ i, ((Main S l h).coeff i).coeff w = p r ^ t * N i

theorem Front.strip (P : Front q r z S x w t G) :
    ∃ N, Stripped q r z S x w t G N := by
  choose N hN using fun i => factor_high (P.high_main i)
  exact ⟨N,P,hN⟩

theorem main_degree (q : Alpha a 3 s c k l h u v) (w : ℕ) (S : Finset ℕ) :
    (stage (Main S l h) w).natDegree < 4 := by
  have hd : (Main S l h).natDegree ≤ 3 :=
    (natDegree_sub_le ..).trans (max_le ((degree_factors ..).trans_eq q.lenL)
      ((degree_factors ..).trans_eq q.lenR))
  apply Nat.lt_succ_of_le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [stage_coeff,coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi),coeff_zero]

namespace Stripped
variable (P : Stripped q r z S x w t G N)
include P

theorem core (i : ℕ) :
    (free S (coreCol a l h i)).coeff w = p r ^ t * N i := by
  rw [coreCol,← Front.main_direct q,P.column]

theorem whole (i : ℕ) :
    (free S (col a l h u v i)).coeff w = p r ^ t * (N i*minor S u) := by
  rw [P.full_column,P.column,mul_assoc]

theorem bound (i : ℕ) : Thin (charge r z) (2*(3-i)-t) (N i) := by
  have he := P.columns q.toPair i w
  rw [P.column] at he
  have hh := thin_extract he
  rwa [P.mark_price,mul_one] at hh

theorem weight (hi : 2*(3-i) < t) : N i = 0 := by
  have he := P.columns q.toPair i w
  rw [P.column] at he
  have hh : High (charge r z) t (p r ^ t * N i) := by
    rw [High,map_mul,map_pow,cost_p,P.mark_price,pow_one,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  exact (mul_eq_zero.mp (he.zero hh hi)).resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero _))

theorem equation : N 0 + N 1 * root S x + N 2 * (root S x)^2 = G := by
  have he := P.main_eval
  rw [eval_eq_sum_range' (main_degree q w S)] at he
  simp only [sum_range_succ,sum_range_zero,stage_coeff,P.column,
    P.weight (show 2*(3-3)<t by have := P.power;omega),mul_zero,zero_mul,add_zero,zero_add,
    pow_zero,pow_one,mul_one] at he
  apply mul_left_cancel₀ (pow_ne_zero t (MvPolynomial.X_ne_zero r : p r ≠ 0))
  rw [← he]
  ring

end Stripped
end StanleyM3.Three
end

-- === StanleyM3.Three.Read ===
section
/-! First and second readings at zero increments. They remember
ordered derivatives, including repeated indices. -/
namespace StanleyM3.Three
open Polynomial RTree M3 Pairing StanleyM3.Path StanleyM3.Disjoint
variable {a m s c k j i n d b r t e : ℕ} {l h u v : Multiset RTree} {x y : RTree}
variable {A B F G : R}

variable {q : Alpha a 3 s c k l h u v} {z w : ℕ} {S : Finset ℕ}
variable {N : ℕ → R}

open MvPolynomial (pderiv pderiv_mul pderiv_comm pderiv_X_self pderiv_X_of_ne)

def read (i : ℕ) (F : R) := clearMarks (pderiv i F)
def read2 (i j : ℕ) (F : R) := read i (pderiv j F)

theorem read_mul (i : ℕ) (F G : R) :
    read i (F*G) = read i F * clearMarks G + clearMarks F * read i G := by
  rw [read,read,read,pderiv_mul,map_add,map_mul,map_mul]

theorem read2_mul (i j : ℕ) (F G : R) :
    read2 i j (F*G) = read2 i j F * clearMarks G + read j F * read i G +
      (read i F * read j G + clearMarks F * read2 i j G) := by
  simp only [read2,read,pderiv_mul,map_add,map_mul]

theorem read_add (i : ℕ) (F G : R) : read i (F+G) = read i F + read i G := by
  rw [read,map_add,map_add];rfl

theorem read2_add (i j : ℕ) (F G : R) : read2 i j (F+G) = read2 i j F + read2 i j G := by
  rw [read2,map_add,read_add];rfl

theorem read_sq (i : ℕ) (F : R) :
    read i (F^2) = 2*read i F*clearMarks F := by rw [sq,read_mul];ring

theorem read_p (i j : ℕ) : read i (p j) = if i=j then 1 else 0 := by
  by_cases h : i=j
  · rw [read,h,ite_eq_left rfl,show pderiv j (p j) = 1 from pderiv_X_self j,map_one]
  rw [read,ite_eq_right h,show pderiv i (p j) = 0 from pderiv_X_of_ne (Ne.symm h),map_zero]

theorem read_thin {d : ℕ → ℕ} (ht : Thin d n F) (hi : n < d i) : read i F = 0 := by
  rw [read,thin_limit ht hi,map_zero]

theorem read2_thin {d : ℕ → ℕ} (ht : Thin d n F) (hi : n < d i + d j) :
    read2 i j F = 0 := by
  by_cases he : n < d j
  · rw [read2,read,thin_limit ht he,map_zero,map_zero]
  exact read_thin (thin_after ht j) (by omega)

theorem read_free (hS : ∀ t ∈ S, 1 < t) (hi : i ∈ S) (F : R) (n : ℕ) :
    read i ((free S F).coeff n) = slice n (pderiv i F) := by
  rw [read,free_pd hi (hS _ hi),clear_coeff hS,slice]

theorem read2_free (hS : ∀ t ∈ S, 1 < t) (hi : i ∈ S) (hj : j ∈ S) (F : R) (n : ℕ) :
    read2 i j ((free S F).coeff n) = slice n (pderiv i (pderiv j F)) := by
  rw [read2,free_pd hj (hS _ hj),read_free hS hi]

theorem clear_minor (hS : ∀ t ∈ S, 1 < t) (u : Multiset RTree) : clearMarks (minor S u) = 1 := by
  rw [minor,clear_coeff hS,geom_zero (forest_bound _).2]

theorem clear_root (hS : ∀ t ∈ S, 1 < t) (x : RTree) : clearMarks (root S x) = -1 := by
  rw [root,coeff_neg,map_neg,entries,HighCol.scaled,clear_coeff hS,
    geom_zero (by rw [tail_prefix (x := x) rfl _ x.order_pos,P_zero])]

theorem read_root (hS : ∀ t ∈ S, 1 < t) (hi : i ∈ S) (hx : x.order = a)
    (ha : i < a) : read i (root S x) = -(deriv i x).coeff 0 := by
  rw [root,coeff_neg,entries,HighCol.scaled,read,map_neg,map_neg,
    free_pd hi (hS _ hi),clear_coeff hS,slope_tail hx ha]
  rfl

end StanleyM3.Three
end

end
