import Mathlib.Data.Rat.Cast.Order
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Orbit
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.HighestWeight
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Reflections
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Conjugacy

/- 主子式的次数估计、极端射线与布吕阿分解。 -/

namespace LiuWeyl

noncomputable section
namespace WG
open WY WN WC Polynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w v : Fin n → ℤ}
    {u z : M k n} {f : P k n}

variable {ι : Type} {l : P k n} {m : ℤ}

theorem power_product (c : kˣ) (m r : ℤ) (he : r ≤ m) :
    ((c^m : kˣ) : k) = ((c^r : kˣ) : k) * (c:k)^(m-r).toNat := by
  rw [← Units.val_pow_eq_pow_val,← zpow_natCast,Int.toNat_of_nonneg (by omega),
      ← Units.val_mul,← zpow_add,add_sub_cancel]

def regularAt (G : Set (M k n)) (v : Fin n → ℤ) (l : P k n) (m : ℤ) (strict : Prop) :=
  ∀ x ∈ G, ∃ q : k[X], (strict → q.eval 0 = 0) ∧
    ∀ c : kˣ, ev (x*pt v c) l = ((c^m : kˣ) : k) * q.eval (c:k)

theorem packet_bound [Infinite k] (h : GroupData G) (hv : co G v)
    {strict : Prop} (hl : regularAt G v l m strict)
    (p : ι → P k n) (s : Finset ι) (d : ι → ℤ) (hd : ∀ i, ofWeight (p i) (d i) v)
    (hs : agrees G l (∑ i ∈ s, p i)) (hm : ∀ t ⊆ s, agrees G l (∑ i ∈ t,p i) → t = s)
    (i : ι) (hi : i ∈ s) : m ≤ d i ∧ (strict → m < d i) := by
  classical
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image s d ⟨i,hi⟩
  by_cases he : m ≤ d a ∧ (strict → m < d a)
  · exact ⟨le_trans he.1 (hmin _ hi),fun ht => lt_of_lt_of_le (he.2 ht) (hmin _ hi)⟩
  have hle : d a ≤ m := le_of_not_gt fun e => he ⟨e.le,fun _ => e⟩
  let t := s.filter (fun i => d i = d a)
  have hsub : t ⊆ s := Finset.filter_subset _ _
  have hat : a ∈ t := Finset.mem_filter.mpr ⟨ha,rfl⟩
  have ee : agrees G l (∑ i ∈ s \ t,p i) := by
    intro x hx
    obtain ⟨q,hq,hq'⟩ := hl x hx
    obtain ⟨r,hr,hr'⟩ := lead_part (G:=G) s p d _ hd hmin x hx
    have e : r = X^(m-d a).toNat * q := by
      apply poly_units
      intro c
      apply mul_left_cancel₀ (c^(d a)).ne_zero
      rw [← hr',← hs _ (prodG h hx (hv c)),hq',power_product c m _ hle,eval_mul,
        eval_pow,eval_X,mul_assoc]
    have ht : ev x (∑ i ∈ t,p i) = 0 := by
      change ev x (bottomPart s p d (d a)) = 0
      rw [← hr,e,eval_mul,eval_pow,eval_X]
      rcases hle.eq_or_lt with h'|h'
      · rw [hq (by by_contra hn;exact he ⟨h'.symm.le,fun hh => (hn hh).elim⟩),mul_zero]
      rw [zero_pow (by omega : (m - d a).toNat ≠ 0),zero_mul]
    have e' := congrArg (ev x) (Finset.sum_sdiff hsub (f:=p))
    rw [map_add,ht,add_zero] at e'
    exact (hs _ hx).trans e'.symm
  have e := hm _ Finset.sdiff_subset ee
  exact ((Finset.mem_sdiff.mp (show a ∈ s \ t by rw [e];exact ha)).2 hat).elim

end WG
end

noncomputable section
namespace WG
open WY WN WC Polynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w v : Fin n → ℤ}
    {u z : M k n} {f : P k n}

theorem prod_powers {ι : Type} (c : kˣ) (f : ι → ℤ) (s : Finset ι) :
    (∏ i ∈ s, ((c^f i : kˣ) : k)) = ((c^(∑ i ∈ s, f i) : kˣ) : k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add,Units.val_mul]

theorem minor_power (w v : Fin n → ℤ) :
    ∃ m : ℤ, ofWeight (cellPoly w (1 : M k n)) m v := by
  let a := fun i => ∑ j : Cut w i, v j.val
  refine ⟨∑ i, a i,fun x c => ?_⟩
  have he : minor w (pt v c) = ((c^(∑ i, a i) : kˣ) : k) := by
    rw [minor,← prod_powers c a Finset.univ]
    refine Finset.prod_congr rfl fun i _ => ?_
    have ed : principal w i (pt v c) =
        Matrix.diagonal (fun j : Cut w i => ((c^v j.val : kˣ) : k)) := by
      ext r s
      change pt v c r.val s.val = _
      simp [pt,Matrix.diagonal_apply,Subtype.val_inj]
    rw [ed,Matrix.det_diagonal]
    exact prod_powers c (fun j : Cut w i => v j.val) _
  rw [minor_ev,minor_ev,minor_right (diag_high (pt_diag _ _) _),he,mul_comm]

theorem minor_weight {m : ℤ} (hv : ofWeight (cellPoly w (1 : M k n)) m v) (c : kˣ) :
    minor w (pt v c) = ((c^m : kˣ) : k) := by
  have he := hv 1 c
  rwa [Matrix.one_mul,minor_ev,minor_ev,minor_one,mul_one] at he

end WG
end

noncomputable section
namespace WG
open WY WN WC Polynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w v : Fin n → ℤ}
    {u z : M k n} {f : P k n}

variable {m r a b : ℤ}

theorem ofWeight.mix (hv : ofWeight f m v) (hw : ofWeight f r w) (a b : ℤ) :
    ofWeight f (a*m+b*r) (a • v + b • w) := by
  intro x c
  rw [pt_add,pt_zsmul,pt_zsmul,← Matrix.mul_assoc,hw,hv,zpow_add,zpow_mul,zpow_mul,
    Units.val_mul,mul_left_comm,← mul_assoc]

theorem regularAt.mix [Infinite k] (h : GroupData G) (hv : co G v) (hw : co G w)
    (lv : regularAt G v f m False) (lw : regularAt G w f r True)
    (ha : 0 < a) (hb : 0 < b) : regularAt G (a • v + b • w) f (a*m+b*r) True := by
  obtain ⟨ι,p,s,hp,hs,hm⟩ := min_packet (agrees G f) (l:=f) (fun _ _ => rfl)
  choose d hd using fun i => hp i v
  choose e he using fun i => hp i w
  have hmin (i : ι) (hi : i ∈ s) : a*m+b*r < a*d i+b*e i :=
    by
      have h₁ := mul_le_mul_of_nonneg_left (packet_bound h hv lv p s d hd hs hm i hi).1 ha.le
      have h₂ := mul_lt_mul_of_pos_left ((packet_bound h hw lw p s e he hs hm i hi).2 trivial) hb
      omega
  let t := fun i => a*d i+b*e i
  have ht (i) : ofWeight (p i) (t i) (a • v + b • w) := (hd i).mix (he i) a b
  have hg := h.co_add (h.co_zsmul a hv) (h.co_zsmul b hw)
  intro x hx
  obtain ⟨q,hq,hq'⟩ := lead_part (G:=G) s p t (a*m+b*r) ht (fun i hi => (hmin i hi).le) x hx
  refine ⟨q,?_,fun c => (hs _ (prodG h hx (hg c))).trans (hq' c)⟩
  intro _
  have h0 : s.filter (fun i => t i = a*m+b*r) = ∅ :=
    Finset.filter_eq_empty_iff.mpr (fun i hi => (hmin i hi).ne')
  rw [hq,bottomPart,h0,Finset.sum_empty,map_zero]

end WG
end

noncomputable section
namespace WG
open WY WN WC Polynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w v : Fin n → ℤ}
    {u z : M k n} {f : P k n}

variable {m : ℤ}

def minorDelta (w : Fin n → ℤ) (u : M k n) : P k n :=
  MvPolynomial.bind₁ (right u) (cellPoly w 1) - cellPoly w 1

theorem delta_eval (w : Fin n → ℤ) (u x : M k n) :
    ev x (minorDelta w u) = minor w (x*u) - minor w x := by
  rw [minorDelta,map_sub,right_eval,show u.map (algebraMap k k) = u from rfl,minor_ev,minor_ev]

def controlled (G : Set (M k n)) (w v : Fin n → ℤ) (u : M k n) :=
  ∀ x ∈ G, ∃ q : k[X], ∀ c : kˣ,
    minor w (x*(pt v c*u)) = minor w (pt v c) * q.eval (c:k)

theorem controlled.delta (h : controlled G w v u)
    (hv : ofWeight (cellPoly w (1 : M k n)) m v) :
    regularAt G v (minorDelta w u) m False := by
  intro x hx
  obtain ⟨q,hq⟩ := h x hx
  refine ⟨q-C (minor w x),False.elim,fun c => ?_⟩
  rw [delta_eval,Matrix.mul_assoc,hq,minor_right (diag_high (pt_diag v c) _),minor_weight hv,
    eval_sub,eval_C,mul_sub,mul_comm (minor w x)]

theorem delta_curve (h : GroupData G) (hv : co G v)
    (he : ofWeight (cellPoly w (1 : M k n)) m v) (hu : High v 0 u)
    (x : M k n) :
    ∃ q : k[X], q.eval 0 = minor w (x*ray v u 0) - minor w x ∧
    ∀ c : kˣ, ev (x*pt v c) (minorDelta w u) = ((c^m : kˣ) : k) * q.eval (c:k) := by
  obtain ⟨q,hq⟩ := ray_poly v u (MvPolynomial.bind₁ (left x) (cellPoly w 1))
  have eq (t : k) : q.eval t = minor w (x*ray v u t) := by
    rw [hq,left_eval,show x.map (algebraMap k k) = x from rfl,minor_ev]
  refine ⟨q-C (minor w x),by rw [eval_sub,eval_C,eq],fun c => ?_⟩
  have e : x * pt v c * u = x * ray v u c * pt v c := by
    rw [ray_co hu,← pt_inverse, Matrix.mul_assoc x _ (pt v c),
      Matrix.nonsing_inv_mul_cancel_right _ _ (h.det (hv c)), Matrix.mul_assoc]
  rw [delta_eval,e,minor_right (diag_high (pt_diag v c) _),
    minor_right (diag_high (pt_diag v c) _) x,minor_weight he,eval_sub,eval_C,eq,mul_sub,
    mul_comm _ (minor w (x*ray v u c)),mul_comm _ (minor w x)]

theorem delta_pos (h : GroupData G) (hw : co G w)
    (he : ofWeight (cellPoly w (1 : M k n)) m w) (hu : High w 1 (u-1)) :
    regularAt G w (minorDelta w u) m True := by
  intro x _
  obtain ⟨q,hq,hq'⟩ := delta_curve h hw he (contract_high hu) x
  exact ⟨q,fun _ => by rw [hq,ray_one hu,Matrix.mul_one,sub_self],hq'⟩

theorem delta_zero [Infinite k] (h : GroupData G) (hv : co G v)
    (he : ofWeight (cellPoly w (1 : M k n)) m v) (hu : High v 0 u)
    (hr : regularAt G v (minorDelta w u) m True) :
    ∀ x ∈ G, minor w (x*ray v u 0) = minor w x := by
  intro x hx
  obtain ⟨q,hq,hq'⟩ := delta_curve h hv he hu x
  obtain ⟨p,hp,hp'⟩ := hr x hx
  have e : q = p := poly_units fun c => mul_left_cancel₀ (c^m).ne_zero
    ((hq' c).symm.trans (hp' c))
  exact sub_eq_zero.mp (by rw [← hq,e,hp trivial])

end WG
end

noncomputable section
namespace WC
open WY WN WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
    {v w : Fin n → ℤ} {x : M k n} {i j : Fin n}

theorem first_step (h : High w 1 (x-1)) (hne : x ≠ 1) (v : Fin n → ℤ) :
    ∃ a b : ℤ, 0 < a ∧ High (a • v + b • w) 0 x ∧
      ∃ i j, (x-1) i j ≠ 0 ∧ (a • v + b • w) i = (a • v + b • w) j := by
  classical
  let s := Finset.univ.filter fun p : Fin n × Fin n => (x-1) p.1 p.2 ≠ 0
  have hne' : s.Nonempty := by
    by_contra hs
    apply hne
    ext i j
    by_contra hij
    exact hs ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub_ne_zero.mpr hij⟩⟩
  have hp (i j : Fin n) (hn : (x-1) i j ≠ 0) : 0 < w i - w j :=
    by have : 1 ≤ w i - w j := le_of_not_gt (fun ht => hn (h i j ht)); omega
  let f := fun p : Fin n × Fin n => ((v p.1 - v p.2 : ℤ) : ℚ) / ((w p.1 - w p.2 : ℤ) : ℚ)
  obtain ⟨⟨i,j⟩,hm,hmin⟩ := Finset.exists_min_image s f hne'
  have hij : (x-1) i j ≠ 0 := (Finset.mem_filter.mp hm).2
  have hpos := hp _ _ hij
  refine ⟨w i - w j, -(v i - v j), hpos, ?_, i, j, hij, ?_⟩
  · intro r t hrs
    by_contra hx
    have hr : r ≠ t := by intro e;subst t;omega
    have hrt : (x-1) r t ≠ 0 := by rwa [Matrix.sub_apply,Matrix.one_apply_ne hr,sub_zero]
    have hs := hmin (r,t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt⟩)
    have hh := hp r t hrt
    have he : (v i - v j) * (w r - w t) ≤ (v r - v t) * (w i - w j) := by
      have hq := (div_le_div_iff₀ (by exact_mod_cast hpos : 0 < ((w i-w j:ℤ):ℚ))
        (by exact_mod_cast hh : 0 < ((w r-w t:ℤ):ℚ))).mp hs
      exact_mod_cast hq
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hrs
    apply (not_lt.mpr ?_) hrs
    linear_combination he
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring

theorem moving_entry (hu : High w 1 (x-1)) (hij : (x-1) i j ≠ 0) :
    w j < w i ∧ i ≠ j ∧ x i j ≠ 0 := by
  have hlt : w j < w i := lt_of_not_ge (fun h => hij (hu i j (by omega)))
  have hne : i ≠ j := fun he => hlt.ne' (congrArg w he)
  exact ⟨hlt,hne,by rwa [Matrix.sub_apply,Matrix.one_apply_ne hne,sub_zero] at hij⟩

theorem positive_step {u : M k n} (hu : High w 1 (u-1)) (hij : u i j ≠ 0)
    (hv : v i < v j) :
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ High (m • v + n • w) 0 u ∧
      ∃ r s, r ≠ s ∧ u r s ≠ 0 ∧ (m • v + n • w) r = (m • v + n • w) s := by
  have hi : i ≠ j := fun e => hv.ne (congrArg v e)
  have hn : (u-1) i j ≠ 0 := by rwa [Matrix.sub_apply,Matrix.one_apply_ne hi,sub_zero]
  have hne : u ≠ 1 := by intro e;rw [e,sub_self,Matrix.zero_apply] at hn; exact hn rfl
  obtain ⟨a,b,ha,hstep,r,s,hrs,he⟩ := first_step hu hne v
  obtain ⟨_,hr,hx⟩ := moving_entry hu hrs
  refine ⟨a,b,ha,?_,hstep,r,s,hr,hx,he⟩
  by_contra! hb
  apply hij
  apply hstep
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have h₁ := mul_neg_of_pos_of_neg ha (sub_neg.mpr hv)
  have h₂ := mul_nonpos_of_nonpos_of_nonneg hb (sub_nonneg.mpr (moving_entry hu hn).1.le)
  linear_combination h₁ + h₂

end WC
end

noncomputable section
namespace WC
open WY WN WG

variable {k : Type} [Field k] {n : ℕ} {G S : Set (M k n)}
    {v w : Fin n → ℤ} {x : M k n} {i j : Fin n}

def moves (x : M k n) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter (fun p => (x-1) p.1 p.2 ≠ 0)

theorem mem_moves : (i,j) ∈ moves x ↔ (x-1) i j ≠ 0 := by
  classical
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem ray_entry (h : High v 0 x) (i j : Fin n) :
    (ray v x 0 - 1) i j = if v i = v j then (x-1) i j else 0 := by
  rw [Matrix.sub_apply,ray,Matrix.of_apply]
  by_cases he : v i = v j
  · simp [he]
  have hne : i ≠ j := fun e => he (congrArg v e)
  rw [Matrix.one_apply_ne hne,sub_zero,ite_eq_right he]
  rcases lt_or_gt_of_ne he with hl | hl
  · rw [h _ _ (sub_neg.mpr hl),zero_mul]
  rw [zero_pow (by omega : (v i-v j).toNat ≠ 0),mul_zero]

theorem moves_ray (h : High v 0 x) : moves (ray v x 0) ⊆ moves x := by
  rintro ⟨i,j⟩ hij
  rw [mem_moves,ray_entry h] at hij
  rw [mem_moves]
  intro he
  exact hij (by simp [he])

theorem support_block [Infinite k] (h : GroupData S) (hc : closed S) (hw : co S w)
    (hx : x ∈ S) (hu : High w 1 (x-1)) (hn : x ≠ 1)
    (hmin : ∀ y ∈ S, High w 1 (y-1) → y ≠ 1 → (moves x).card ≤ (moves y).card)
    (hij : (x-1) i j ≠ 0) (hv : co S v) (he : v i = v j) : block v x := by
  obtain ⟨a,b,ha,hh,r,s,hrs,hab⟩ := first_step hu hn v
  let d := a • v + b • w
  have hd : co S d := h.co_add (h.co_zsmul a hv) (h.co_zsmul b hw)
  have hg := ray_limit h hc hd hx hh
  have hy : High w 1 (ray d x 0 - 1) := by
    intro r s hlt
    rw [ray_entry hh,hu r s hlt,ite_self]
  have hne : ray d x 0 ≠ 1 := by
    intro e
    have hz := ray_entry hh r s
    rw [ite_eq_left hab] at hz
    change (ray d x 0 - 1) r s = _ at hz
    rw [e,sub_self,Matrix.zero_apply] at hz
    exact hrs hz.symm
  have heq : moves (ray d x 0) = moves x :=
    Finset.eq_of_subset_of_card_le (moves_ray hh) (hmin _ hg hy hne)
  have hfix (r s : Fin n) (hz : (x-1) r s ≠ 0) : d r = d s := by
    have hmem : (r,s) ∈ moves (ray d x 0) := by rw [heq];exact mem_moves.mpr hz
    have hm := mem_moves.mp hmem
    rw [ray_entry hh] at hm
    by_contra he'
    exact hm (ite_eq_right he')
  have h0 := hfix _ _ hij
  simp only [d,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,add_right_inj] at h0
  have hb : b = 0 := by
    by_contra hb
    exact (moving_entry hu hij).1.ne' (mul_left_cancel₀ hb h0)
  intro p q hpq
  by_contra hnz
  have hp : p ≠ q := fun e => hpq (congrArg v e)
  have hz : (x-1) p q ≠ 0 := by rwa [Matrix.sub_apply,Matrix.one_apply_ne hp,sub_zero]
  have e := hfix p q hz
  simp only [d,hb,zero_smul,add_zero,Pi.smul_apply,smul_eq_mul] at e
  exact hpq (mul_left_cancel₀ ha.ne' e)

theorem support_ray [Infinite k] (h : GroupData S) (hc : closed S) (hs : S ⊆ G)
    (hco : ∀ v, co G v → co S v) (hw : co G w)
    (hx : x ∈ S) (hu : High w 1 (x-1)) (hn : x ≠ 1) :
    ∃ i j, w j < w i ∧ ∃ y ∈ S, Ray G w i j y ∧ y ≠ 1 := by
  classical
  have hex : ∃ m : ℕ, ∃ y ∈ S, High w 1 (y-1) ∧ y ≠ 1 ∧ (moves y).card = m :=
    ⟨_,x,hx,hu,hn,rfl⟩
  obtain ⟨y,hy,hyu,hyn,hcard⟩ := Nat.find_spec hex
  have hm (z) (hz : z ∈ S) (hzu : High w 1 (z-1)) (hzn : z ≠ 1) :
      (moves y).card ≤ (moves z).card := by
    rw [hcard]
    exact Nat.find_min' hex ⟨z,hz,hzu,hzn,rfl⟩
  have hnz : ∃ i j, (y-1) i j ≠ 0 := by
    by_contra! he
    apply hyn
    ext r s
    exact sub_eq_zero.mp (he r s)
  obtain ⟨i,j,hij⟩ := hnz
  refine ⟨i,j,(moving_entry hyu hij).1,y,hy,⟨hs hy,?_,hyu⟩,hyn⟩
  intro v hv
  exact support_block h hc (hco w hw) hy hyu hyn hm hij (hco _ hv.1) hv.2

end WC
end

noncomputable section
namespace WC
open WY WN WG

variable {k : Type} [Field k] [Infinite k] {n : ℕ} {G : Set (M k n)}
    {w : Fin n → ℤ} {u : M k n}

theorem stab_unipotent (h : GroupData G) (hc : closed G) (hr : RankOne G)
    (hw : General G w) (hs : u ∈ Stabilizer G (cellPoly w (1 : M k n)))
    (hu : High w 1 (u-1)) : u = 1 := by
  by_contra hn
  have hf : BiWeight G w (cellPoly w 1) := minor_bi w
  have hco (v) (hv : co G v) : co (Stabilizer G (cellPoly w 1)) v :=
    fun c => ⟨hv c,hf.right _ (hv c) (diag_high (pt_diag v c) _)⟩
  obtain ⟨i,j,hij,y,hy,hy',hne⟩ := support_ray (stab_group h hf) (stab_closed hc _)
    (fun _ hh => hh.1) hco hw.1 hs hu hn
  obtain ⟨z,hz,hfix,hcell⟩ := hr w hw.1 hw.2 i j hij ⟨y,hy',hne⟩
  have hzi := h.norm_inv hz
  have heq := hy.2 _ hzi.1
  rw [minor_ev,minor_ev,minor_ev] at heq
  have hminor : minor w z⁻¹ ≠ 0 :=
    left_ne_zero_of_mul (ne_of_eq_of_ne heq.symm (minor_ne.mpr (hcell _ hy' hne)))
  have hb := normal_hi_block h hw.1 hzi hminor
  have hfixed : fixed {w} z⁻¹ := fun _ hh => (Set.mem_singleton_iff.mp hh).symm ▸ hb
  have hb' := fix_inv hfixed (h.det hzi.1)
  rw [Matrix.nonsing_inv_nonsing_inv _ (h.det hz.1)] at hb'
  exact hij.ne' ((hfix w hw.1).mp (WY.Cycle.block_pt.mp (hb' w rfl)))

theorem stab_trivial (h : GroupData G) (hc : closed G) (hr : RankOne G)
    (hw : General G w) (hg : u ∈ G) (hu : High w 1 (u-1))
    (hs : ∀ x ∈ G, minor w (x*u) = minor w x) : u = 1 := by
  refine stab_unipotent h hc hr hw ⟨hg,fun x hx => ?_⟩ hu
  have h1 := hs _ h.one
  rw [Matrix.one_mul,minor_one] at h1
  rw [minor_ev,minor_ev,minor_ev,hs _ hx,h1,mul_one]

end WC
end

noncomputable section
namespace WG
open WY WN WC Polynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w v : Fin n → ℤ}
    {u z : M k n} {f : P k n}

theorem controlled.positive [Infinite k] (h : GroupData G) (hc : closed G)
    (hr : RankOne G) (hw : General G w) (hv : co G v) (hg : u ∈ G)
    (hu : High w 1 (u-1)) (hl : controlled G w v u) : High v 0 u := by
  intro i j hij
  by_contra hne
  obtain ⟨a,b,ha,hb,hh,r,s,hrs,hne',he⟩ := positive_step hu hne (sub_neg.mp hij)
  let t := a • v + b • w
  have ht : co G t := h.co_add (h.co_zsmul a hv) (h.co_zsmul b hw.1)
  obtain ⟨d,hd⟩ := minor_power (k:=k) w v
  obtain ⟨e,he'⟩ := minor_power (k:=k) w w
  have hmix := regularAt.mix h hv hw.1 (hl.delta hd) (delta_pos h hw.1 he' hu) ha hb
  have hfix := delta_zero h ht (hd.mix he' a b) hh hmix
  have hu' : High w 1 (ray t u 0 - 1) := by
    intro l m he
    rw [ray_entry hh,hu l m he,ite_self]
  have eq := stab_trivial h hc hr hw (ray_limit h hc ht hg hh) hu' hfix
  have h0 := congrArg (fun x : M k n => x r s) eq
  change u r s * 0 ^ (t r - t s).toNat = (1 : M k n) r s at h0
  rw [show t r = t s from he,sub_self,Int.toNat_zero,pow_zero,mul_one,
    Matrix.one_apply_ne hrs] at h0
  exact hne' h0

theorem controlled.extend {p : M k n} (hl : controlled G w v u)
    (hp : High (-w) 0 p) : controlled G w v (u*p) := by
  intro x hx
  obtain ⟨q,hq⟩ := hl _ hx
  refine ⟨q * C (minor w p),fun c => ?_⟩
  rw [← Matrix.mul_assoc (pt v c),← Matrix.mul_assoc,minor_right hp,hq,
    eval_mul,eval_C,mul_assoc]

theorem controlled.high [Infinite k] (h : GroupData G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hr : RankOne G)
    (hw : General G w) (hv : co G v) (hg : u ∈ G)
    (hu : High w 0 u) (hl : controlled G w v u) : High v 0 u := by
  let p := ray w u 0
  have hp : T G p := ray_diag h hc ht hm hw.1 hw.2 hg hu
  have hp' : T G p⁻¹ := ((tor_group h).group _ hp).2.1
  have hn : High w 1 (u*p⁻¹-1) := by
    intro i j hij
    rw [Matrix.sub_apply,← Matrix.mul_nonsing_inv _ (h.det hp.1),sub_eq_zero]
    have he : u i j = p i j := by
      change _ = u i j * (0:k)^(w i - w j).toNat
      rw [Int.toNat_eq_zero.mpr (by omega),pow_zero,mul_one]
    rw [diag_eq hp'.2,Matrix.mul_diagonal, Matrix.mul_diagonal,he]
  have hh := controlled.positive h hc hr hw hv (prodG h hg hp'.1) hn
    (hl.extend (diag_high hp'.2 _))
  have e := hh.mul (diag_high hp.2 v)
  rwa [Matrix.nonsing_inv_mul_cancel_right _ _ (h.det hp.1)] at e

end WG
end

noncomputable section
namespace WG
open WY WN WC Polynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w v : Fin n → ℤ}
    {u z : M k n} {f : P k n}

theorem normal_co (h : GroupData G) (hz : normal G z) (hw : co G w) :
    ∃ v, co G v ∧ ∀ c : kˣ, ad z (pt w c) = pt v c := by
  let a : Co G := ⟨w,hw⟩
  let g : Norm G := ⟨z,hz⟩
  let σ : ↥(WY.WG h) := ⟨onT h g,⟨g,rfl⟩⟩
  exact ⟨(act σ a).val,(act σ a).property,coord_pt σ a⟩

theorem gauss_controlled (h : GroupData G) (hz : normal G z)
    {g p : M k n} (he : z*g = p*u) (hl : Lower w u)
    (hv : ∀ c : kˣ, ad z (pt (-w) c) = pt v c)
    (had : adapted G (-w) (cellPoly w 1) g z) : controlled G w v p := by
  intro x hx
  obtain ⟨q,hq⟩ := had _ (prodG h hx hz.1)
  refine ⟨q,fun c => ?_⟩
  have eq : x*z*(pt (-w) c*g) = x*(pt v c*p)*u := by
    rw [Matrix.mul_assoc x,← Matrix.mul_assoc z,ad_swap h hz.1,hv, Matrix.mul_assoc _ z,
      he,← Matrix.mul_assoc (pt v c),← Matrix.mul_assoc x]
  have e := hq c
  rwa [eq,hv,minor_ev,minor_ev,minor_right (lower_high hl),hl.minor_eq_one,mul_one] at e

theorem bruhat_neg [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hT : ToriConj G) (hr : RankOne G)
    (hw : General G w) : Bruhat G (-w) := by
  intro g hg
  obtain ⟨z,hz,hne,had⟩ := winner h hi hc ht hT hw.1 (minor_bi w) (h.co_neg hw.1) hg
  rw [minor_ev] at hne
  obtain ⟨p,u,hp,hu,hh,hl,he⟩ := gauss h hc hw.1 (prodG h hz.1 hg) (minor_ne.mp hne)
  obtain ⟨v,hv,hv'⟩ := normal_co h hz (h.co_neg hw.1)
  have hl' := gauss_controlled h hz he hl hv' had
  have hvp := hl'.high h hc ht hm hr hw hv hp hh
  have hz' := h.norm_inv hz
  refine ⟨z⁻¹*p*z,u,z⁻¹,prodG h (prodG h hz'.1 hp) hz.1,hu,
    high_conj (h.det hz.1) hv' hvp,lower_high hl,hz',?_⟩
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hz.1),Matrix.mul_assoc,← he,
    Matrix.nonsing_inv_mul_cancel_left _ _ (h.det hz.1)]

theorem bruhat [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hr : RankOne G) (w) (hw : co G w) :
    Bruhat G w := by
  refine bruhat_of_general h (fun v hv => ?_) hw
  simpa only [neg_neg] using bruhat_neg h hi hc ht hm (tori_conj h hi hc ht hm) hr
    (general_neg h hv)

theorem rank_one_of_reductive [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (hred : Reductive G) (ht : torusParam G) (hm : maxT G) : RankOne G := by
  have hT := tori_conj h hi hc ht hm
  exact rank_one h hc ht hm (extreme_detection h hi hc hred ht hm hT)
    (ray_limit_of_tori h hi hc ht hT)

end WG
end

end LiuWeyl
