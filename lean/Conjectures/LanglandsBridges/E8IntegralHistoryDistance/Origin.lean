import Conjectures.LanglandsBridges.E8IntegralHistoryDistance.Chevalley
import Conjectures.LanglandsBridges.E8IntegralHistoryDistance.Words

noncomputable section
namespace Hist
open MX8 AffO

variable {k : Type} [Field k]
abbrev F (k : Type) [Field k] := LaurentSeries k
def t (k : Type) [Field k] : F k := HahnSeries.single 1 1
def reg (x : F k) : Prop := ∀ i : ℤ, i < 0 → x.coeff i = 0
def Tor (k : Type) [Field k] (d : D) : EndM (F k) :=
  LinearMap.prod (LinearMap.fst _ _ _) (LinearMap.pi fun v : R =>
    (t k ^ (b d v.1)) • cf v.1)

def word (w : List (D × F k)) : EndM (F k) :=
  (w.map (fun p => T p.1 p.2)).prod

def Acts (A : EndM (F k)) := ∃ w : List (D × F k),
  (∀ p ∈ w, root p.1) ∧ word w = A
def Origin (A : EndM (F k)) := ∃ w : List (D × F k),
  (∀ p ∈ w, root p.1 ∧ reg p.2) ∧ word w = A
def Dom (d : D) := ∀ i, 0 ≤ b d (e i)
def Bound (n : ℕ) (A : EndM (F k)) :=
  ∃ U V d, Origin U ∧ Origin V ∧ Dom d ∧ (∀ i, d i ≤ (n : ℤ) * θ i) ∧ A = U * Tor k d * V
def Good (x : M (F k)) := (∀ i, reg (x.1 i)) ∧ ∀ v, reg (x.2 v)
def Integral (a : M (F k)) (A : EndM (F k)) := Acts A ∧ ∃ x, Good x ∧ A x = a

inductive Steps : ℕ → D → Prop
  | zero : Steps 0 0
  | add {n : ℕ} {d u : D} : Steps n d → (root u ∨ u = 0) → Steps (n+1) (d+u)

inductive Cost : ℕ → EndM (F k) → Prop
  | origin {A : EndM (F k)} : Origin A → Cost 0 A
  | affine : Cost 1 (N θ (t k))
  | mul {n m : ℕ} {A B : EndM (F k)} : Cost n A → Cost m B → Cost (n+m) (A*B)

def Initial (a : M (F k)) : Prop :=
  a.1 = 0 ∧ (∀ v : R, reg (a.2 v)) ∧
    ∀ v : R, (a.2 v).coeff 0 = if ht v.1 = -1 then 1 else 0

end Hist
end

namespace Hist
open MX8 AffO
variable {k : Type} [Field k] {r : D} {x y : F k}

lemma t_ne (k : Type) [Field k] : t k ≠ 0 := by simp [t]
lemma t_order (k : Type) [Field k] : (t k).order = 1 := HahnSeries.order_single one_ne_zero

lemma Tor_apply (d : D) (x : M (F k)) : Tor k d x = (x.1, fun v => t k ^ b d v.1 * x.2 v) := by
  refine Prod.ext rfl ?_
  funext v
  change t k ^ b d v.1 * cf v.1 x = _
  rw [cf_apply _ v.2]

lemma Tor_H (k : Type) [Field k] (d u : D) : Tor k d (H u) = H u := by
  ext <;> simp [Tor_apply,H]

lemma Tor_E (k : Type) [Field k] (d u : D) : Tor k d (E u) = t k ^ b d u • E u := by
  refine Prod.ext ?_ ?_
  · simp [Tor_apply,E]
  · funext v
    by_cases he : v.1 = u <;> simp [Tor_apply,E,he]

lemma Tor_zero (k : Type) [Field k] : Tor k 0 = 1 := by
  apply root_ext
  · intro u
    rw [Tor_H]
    rfl
  · intro u _
    rw [Tor_E,b_zero_left,zpow_zero,one_smul]
    rfl

lemma Tor_add (d u : D) : Tor k (d+u) = Tor k d * Tor k u := by
  apply root_ext
  · intro v
    rw [mul_apply_eq_comp,Tor_H,Tor_H,Tor_H]
  · intro v _
    rw [mul_apply_eq_comp,Tor_E,Tor_E,map_smul,Tor_E,← mul_smul,b_add_left,zpow_add₀ (t_ne k),mul_comm]

lemma N_Tor (hr : root r) (hx : x ≠ 0) (d : D) :
    N r x * Tor k d = Tor k (σ r d) * N r x := by
  apply root_ext
  · intro v
    rw [mul_apply_eq_comp,mul_apply_eq_comp,Tor_H,N_H hr hx,Tor_H]
  · intro v hv
    rw [mul_apply_eq_comp,mul_apply_eq_comp,Tor_E,N_E hr hv hx,map_smul,N_E hr hv hx,
      map_smul,Tor_E,σ_isometry hr,smul_comm]

lemma N_scale (hr : root r) (hx : x ≠ 0) (hy : y ≠ 0) (d : ℤ) (he : x = t k ^ d * y) :
    N r x = Tor k (d • r) * N r y := by
  apply root_ext
  · intro v
    rw [mul_apply_eq_comp,N_H hr hx,N_H hr hy,Tor_H]
  · intro v hv
    rw [mul_apply_eq_comp,N_E hr hv hx,N_E hr hv hy,map_smul,Tor_E,← mul_smul,
      b_smul_left,σ_pair hr,zpow_mul,he,mul_zpow]
    congr 1
    ring

lemma N_t (k : Type) [Field k] (hr : root r) : N r (t k) = Tor k r * N r 1 := by
  simpa only [one_smul] using N_scale hr (t_ne k) one_ne_zero 1 (by simp)

end Hist

namespace Hist
open MX8 AffO
variable {k : Type} [Field k] {r : D} {x y : F k} {A B : EndM (F k)}

lemma reg_iff (x : F k) : reg x ↔ 0 ≤ x.order := by
  constructor
  · intro h
    by_contra! hn
    have h0 := h _ hn
    rw [HahnSeries.coeff_order_eq_zero] at h0
    simp [h0] at hn
  · intro h i hi
    by_contra hn
    exact not_le.mpr hi (h.trans (HahnSeries.order_le_of_coeff_ne_zero hn))

lemma reg_neg (hx : reg x) : reg (-x) := by rwa [reg_iff,HahnSeries.order_neg,←reg_iff]

lemma Origin.one : Origin (1 : EndM (F k)) := ⟨[],by simp,rfl⟩
lemma Origin.gen (hr : root r) (hx : reg x) : Origin (T r x) := by
  refine ⟨[(r,x)],?_,?_⟩
  · simpa using And.intro hr hx
  · simp [word]

lemma Origin.mul (ha : Origin A) (hb : Origin B) : Origin (A*B) := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  refine ⟨u++v,?_,by simp [word]⟩
  intro p hp
  exact (List.mem_append.mp hp).elim (hu p) (hv p)

lemma Origin.N (hr : root r) (hx : x ≠ 0) (ho : x.order = 0) : Origin (AffO.N r x) := by
  have h := Origin.gen hr ((reg_iff x).mpr ho.ge)
  exact (h.mul (Origin.gen ((root_neg_iff _).mpr hr)
    ((reg_iff _).mpr (by rw [bn_ord_inv hx,ho,neg_zero])))).mul h

lemma N_reg (hr : root r) (hx : x ≠ 0) (hy : y ≠ 0) (ho : x.order = y.order) :
    Origin (N r x * N r y) := by
  have he : N r x * N r y = N r (x/y) * N r (1 : F k) := by
    apply root_ext
    · intro v
      rw [mul_apply_eq_comp,mul_apply_eq_comp,N_H hr hy,N_H hr hx,N_H hr one_ne_zero,
        N_H hr (div_ne_zero hx hy)]
    · intro v hv
      rw [mul_apply_eq_comp,mul_apply_eq_comp,N_E hr hv hy,N_E hr hv one_ne_zero,
        map_smul,map_smul,N_E hr (σ_root hr hv) hx,N_E hr (σ_root hr hv) (div_ne_zero hx hy),
        σ_pair hr,neg_neg,one_zpow,div_zpow,zpow_neg,div_eq_mul_inv,←mul_smul,←mul_smul]
      congr 1
      ring
  rw [he]
  exact (Origin.N hr (div_ne_zero hx hy) (by rw [bn_ord_div hx hy,ho,sub_self])).mul
    (Origin.N hr one_ne_zero HahnSeries.order_one)

lemma origin_pos (hu : Pos false A) : Origin A := by
  induction hu with
  | one => exact .one
  | mul _ _ ha hb => exact ha.mul hb
  | gen hr _ hg =>
    apply Origin.gen hr.1
    rw [reg_iff]
    have := rt_ht hr
    norm_num [period] at this hg
    omega
  | diag hr hx hy ho => exact N_reg hr.1 hx hy ho

end Hist

namespace Hist
open AffO MX8
variable {k : Type} [Field k] {x y : F k} {A : EndM (F k)} {u v : M (F k)}

lemma reg.zero : reg (0 : F k) := by simp [reg]
lemma reg.one : reg (1 : F k) := by simp [reg_iff]
lemma reg.add (hx : reg x) (hy : reg y) : reg (x+y) := by
  intro i hi
  rw [HahnSeries.coeff_add,hx i hi,hy i hi,add_zero]

lemma reg.mul (hx : reg x) (hy : reg y) : reg (x*y) := by
  by_cases h : x = 0 ∨ y = 0
  · rw [mul_eq_zero.mpr h]; exact .zero
  push Not at h
  rw [reg_iff,HahnSeries.order_mul h.1 h.2]
  exact add_nonneg ((reg_iff _).mp hx) ((reg_iff _).mp hy)

lemma reg.intCast (m : ℤ) : reg (m : F k) := by
  rw [← mul_one (m : F k),← zsmul_eq_mul]
  intro i hi
  rw [HahnSeries.coeff_smul,reg.one i hi,smul_zero]

lemma reg.sum {ι : Type} {s : Finset ι} {f : ι → F k} (h : ∀ i, reg (f i)) :
    reg (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma Good.add (hu : Good u) (hv : Good v) : Good (u+v) :=
  ⟨fun i => (hu.1 i).add (hv.1 i),fun i => (hu.2 i).add (hv.2 i)⟩

lemma Good.smul (hu : Good u) (hx : reg x) : Good (x • u) :=
  ⟨fun i => hx.mul (hu.1 i),fun i => hx.mul (hu.2 i)⟩

lemma Good.cf (hu : Good u) (r : D) : reg (MX8.cf r u) := by
  by_cases hr : root r
  · rw [cf_apply _ hr]; exact hu.2 _
  rw [cf_nonroot _ hr]; exact .zero

lemma good_E (k : Type) [Field k] (r : D) : Good (E r : M (F k)) := by
  refine ⟨fun _ => .zero,?_⟩
  intro v
  change reg (if v.1 = r then (1 : F k) else 0)
  split
  · exact .one
  exact .zero

lemma Good.ad (hu : Good u) (r : D) : Good (adE r u) := by
  constructor
  · intro i
    rw [adE_fst]
    exact (hu.cf _).mul (reg_neg (reg.intCast _))
  intro v
  rw [← cf_apply _ v.2,cf_adE _ _ v.2]
  apply reg.add
  · unfold sg
    split
    · exact reg.one.mul (hu.cf _)
    exact (reg_neg reg.one).mul (hu.cf _)
  split
  · rw [pair_apply]
    exact reg_neg (reg.sum (fun i => (reg.intCast _).mul (hu.1 i)))
  exact .zero

lemma good_T (r : D) (hx : reg x) (hu : Good u) : Good (T r x u) := by
  rw [T_apply,sq]
  exact (hu.add ((hu.ad r).smul hx)).add ((good_E k r).smul ((hx.mul hx).mul (hu.cf _)))

lemma good_origin {A : EndM (F k)} {x : M (F k)} (ha : Origin A) (hx : Good x) : Good (A x) := by
  obtain ⟨w,hw,rfl⟩ := ha
  induction w with
  | nil => exact hx
  | cons p w ih =>
    change Good (T p.1 p.2 (word w x))
    exact good_T _ (hw p (by simp)).2 (ih (fun q hq => hw q (by simp [hq])))

end Hist

namespace Hist
open MX8 AffO

variable {d u v : D} {n : ℕ}

lemma Dom.nonneg (hd : Dom d) (hv : 0 ≤ v) : 0 ≤ b d v := by
  rw [b_symm,b]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (by rw [← b_e_right]; exact hd i)

lemma dom_root (hu : root u) (hd : Dom u) : u = θ := by
  by_contra h
  have hm : u ≤ θ := fun i => (root_bound_sharp hu i).2
  have hh := hd.nonneg (sub_nonneg.mpr hm)
  rw [b_sub_right,show b u u = 2 from hu] at hh
  have := b_le_one hu root_theta h
  omega

lemma Steps.bound (h : Steps n d) (i : Fin 8) : d i ≤ (n : ℤ) * θ i := by
  induction h with
  | zero => simp
  | @add n d u _ hu ih =>
    have hl : u i ≤ θ i := by
      rcases hu with h|rfl
      · exact (root_bound_sharp h i).2
      · change 0 ≤ θ i
        fin_cases i <;> decide
    rw [Pi.add_apply,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih hl

lemma Steps.reflect (hd : Steps n d) (hu : root u) : Steps n (σ u d) := by
  have hz : σ u 0 = 0 := by simp [σ,b_zero_right]
  induction hd with
  | zero => rw [hz]; exact .zero
  | @add n d v _ hv ih =>
    rw [σ_add]
    apply ih.add
    rcases hv with h|rfl
    · exact .inl (σ_root hu h)
    · exact .inr hz

lemma Steps.height (hd : Steps n d) : ht d ≤ (n : ℤ) * 29 := by
  rw [← ht_theta, ht, ht, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hd.bound i

end Hist

noncomputable section
namespace Hist
open MX8 AffO

variable {k : Type} [Field k] {u : D}

private lemma root_move (k : Type) [Field k] (hdom : ∀ {u : D}, root u → Dom u → u = θ)
    (j : ℕ) (hu : root u) (h : 29 - ht u ≤ j) :
    ∃ A B, Origin A ∧ Origin B ∧ Tor k u = A * Tor k θ * B := by
  induction j using Nat.strong_induction_on generalizing u with
  | ind j ih =>
    by_cases hd : Dom u
    · rw [hdom hu hd]
      exact ⟨1,1,.one,.one,by simp⟩
    unfold Dom at hd
    push Not at hd
    obtain ⟨i,hi⟩ := hd
    let v := σ (e i) u
    have hre := root_e i
    have hv : root v := σ_root hre hu
    have hj : ht u < ht v := by
      have he (a : ℤ) : ht (a • e i) = a * ht (e i) := by
        simp only [ht,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Finset.mul_sum]
      rw [show v = u - b (e i) u • e i from rfl,ht_sub,he,ht_e,b_symm]
      omega
    have hh : ht v ≤ 29 := by
      rw [← ht_theta]
      exact Finset.sum_le_sum fun l _ => (root_bound_sharp hv l).2
    obtain ⟨A,B,hA,hB,he⟩ := ih (29-ht v).toNat (by omega) hv (by omega)
    have hp : Origin (N (e i) (1 : F k)) := Origin.N hre one_ne_zero HahnSeries.order_one
    have hn : Origin (N (e i) (-1 : F k)) :=
      Origin.N hre (neg_ne_zero.mpr one_ne_zero) (by simp)
    refine ⟨N (e i) 1 * A,B*N (e i) (-1),hp.mul hA,hB.mul hn,?_⟩
    calc
      Tor k u = N (e i) 1 * Tor k v * N (e i) (-1) := by
        rw [N_Tor hre one_ne_zero, show σ (e i) v = u from σ_inv hre u,mul_assoc,
          bn_N_inv (ids _) hre,mul_one]
      _ = _ := by rw [he]; simp only [mul_assoc]

theorem tor_cost (k : Type) [Field k] (hu : root u) : Cost 1 (Tor k u) := by
  obtain ⟨A,B,hA,hB,he⟩ := root_move k dom_root (29-ht u).toNat hu (by omega)
  have hN : Origin (N θ (-1 : F k)) :=
    Origin.N root_theta (neg_ne_zero.mpr one_ne_zero) (by simp)
  have ht : Cost 1 (Tor k θ) := by
    have hw : Cost (1+0) (N θ (t k) * N θ (-1)) := Cost.affine.mul (.origin hN)
    rwa [N_t k root_theta,mul_assoc,bn_N_inv (ids _) root_theta,mul_one] at hw
  rw [he]
  exact ((Cost.origin hA).mul ht).mul (.origin hB)

theorem tor_bound (k : Type) [Field k] (hu : root u) : Bound 1 (Tor k u) := by
  obtain ⟨A,B,hA,hB,he⟩ := root_move k dom_root (29-ht u).toNat hu (by omega)
  refine ⟨A,B,θ,hA,hB,?_,fun _ => by simp,he⟩
  intro i
  rw [b_symm,b_theta]
  simp [e]
  split <;> decide

end Hist
end

namespace Hist
open MX8 AffO
variable {k : Type} [Field k]

lemma Origin.inv {A : EndM (F k)} (ha : Origin A) :
    ∃ B, Origin B ∧ A*B=1 ∧ B*A=1 := by
  obtain ⟨w,hw,rfl⟩ := ha
  induction w with
  | nil => exact ⟨1,.one,one_mul _,one_mul _⟩
  | cons p w ih =>
    obtain ⟨r,x⟩ := p
    obtain ⟨hr,hx⟩ := hw (r,x) (List.mem_cons_self ..)
    obtain ⟨B,hB,h₁,h₂⟩ := ih (fun q hq => hw q (List.mem_cons_of_mem _ hq))
    have hw' : word ((r,x)::w) = T r x * word w := by simp [word]
    rw [hw']
    have h := ids (F k)
    refine ⟨B * T r (-x),hB.mul (.gen hr (reg_neg hx)),?_,?_⟩
    · rw [mul_assoc,←mul_assoc (word w),h₁,one_mul,h.add hr,add_neg_cancel,h.zero]
    · rw [mul_assoc,←mul_assoc (T r (-x)),h.add hr,neg_add_cancel,h.zero,one_mul,h₂]

lemma Origin.acts {A : EndM (F k)} (ha : Origin A) : Acts A := by
  obtain ⟨w,hw,h⟩ := ha
  exact ⟨w,fun p hp => (hw p hp).1,h⟩

lemma Acts.mul {A B : EndM (F k)} (ha : Acts A) (hb : Acts B) : Acts (A*B) := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  refine ⟨u++v,?_,by simp [word]⟩
  intro p hp
  exact (List.mem_append.mp hp).elim (hu p) (hv p)

private lemma acts_gen {r : D} (hr : root r) (x : F k) : Acts (T r x) :=
  ⟨[(r,x)],by simpa using hr,by simp [word]⟩

private lemma acts_N {r : D} (hr : root r) (x : F k) : Acts (N r x) :=
  ((acts_gen hr x).mul (acts_gen ((root_neg_iff _).mpr hr) x⁻¹)).mul (acts_gen hr x)

lemma tor_acts (k : Type) [Field k] (d : D) : Acts (Tor k d) := by
  have he : d = ∑ i, d i • e i := by
    funext j
    simp [Finset.sum_apply,e]
  rw [he]
  suffices h : ∀ S : Finset (Fin 8), Acts (Tor k (∑ i ∈ S, d i • e i)) from h _
  intro S
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Tor_zero]; exact Origin.one.acts
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Tor_add]
    apply Acts.mul _ ih
    have hn := N_scale (root_e i) (zpow_ne_zero (d i) (t_ne k)) one_ne_zero (d i)
      (mul_one _).symm
    have h := (acts_N (root_e i) (t k ^ d i)).mul (acts_N (root_e i) (-1))
    rwa [hn,mul_assoc,bn_N_inv (ids _) (root_e i),mul_one] at h

lemma bound_middle {A B : EndM (F k)} {u : D} (ha : Origin A) (hb : Origin B)
    (hu : root u ∨ u = 0) : Bound 1 (A * Tor k u * B) := by
  rcases hu with hu|rfl
  · obtain ⟨U,V,d,hU,hV,hd,hb',he⟩ := tor_bound k hu
    exact ⟨A*U,V*B,d,ha.mul hU,hV.mul hb,hd,hb',by rw [he]; simp only [mul_assoc]⟩
  · refine ⟨A,B,0,ha,hb,?_,?_,rfl⟩
    · intro i
      rw [b_zero_left]
    · intro i
      fin_cases i <;> decide

end Hist
