import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Valuations
import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Blocks
import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Coordinates

noncomputable section
namespace RankOne

section

variable {K : Type} [Field K] {r : K}

def unipCell (s : Split r) (b : Bool) (x : K) : Cell K :=
  (b,s.h (s.h x),s.z (s.h x),s.z x)

lemma image_unipCell (s : Split r) (b : Bool) (x : K) :
    image r (unipCell s b x) = if b then down x else up x := by
  have h : s.z x ^ 2 + r*(s.z (s.h x) ^ 2 + r*s.h (s.h x) ^ 2)^2 = x := by
    rw [← s.expand (s.h x), ← s.expand x]
  cases b
  · change up (s.z x ^ 2 + r*(s.z (s.h x) ^ 2 + r*s.h (s.h x) ^ 2)^2) = up x
    rw [h]
  · change down (s.z x ^ 2 + r*(s.z (s.h x) ^ 2 + r*s.h (s.h x) ^ 2)^2) = down x
    rw [h]

def threeCell (s : Split r) (x : K) : List (Cell K) :=
  [unipCell s false x, unipCell s true x⁻¹, unipCell s false x]

variable [CharP K 2]

lemma proj_threeCell (s : Split r) (x : K) (hx : x ≠ 0) :
    proj r (threeCell s x) = !![0,x;x⁻¹,0] := by
  simp [threeCell,proj,image_unipCell]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [up,down,Matrix.mul_apply,Fin.sum_univ_two,hx,CharTwo.add_self_eq_zero]

lemma proj_threeCell_one (s : Split r) : proj r (threeCell s 1) = ref K := by
  rw [proj_threeCell _ _ one_ne_zero,inv_one]
  rfl

lemma diag_lift (s : Split r) (u : K) (hu : u ≠ 0) :
    ∃ w, proj r w = diag u := by
  refine ⟨threeCell s u ++ threeCell s 1, ?_⟩
  rw [proj_append,proj_threeCell s _ hu,proj_threeCell_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag,ref,Matrix.mul_apply,Fin.sum_univ_two]

end

variable {k : Type} [Field k] {r : F k}

private lemma allPole_append {u v : W (F k)} (hu : ∀ p ∈ u, pole k 0 p.2)
    (hv : ∀ p ∈ v, pole k 0 p.2) : ∀ p ∈ u ++ v, pole k 0 p.2 :=
  fun p hp => (List.mem_append.mp hp).elim (hu p) (hv p)

private lemma integral_unipCell (s : Split r) (hr : pole k 0 r)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    (b : Bool) {x : F k} (hx : pole k 0 x) :
    integral (cell r (unipCell s b x)) := by
  obtain ⟨hz,hh⟩ := (hs x).mp hx
  obtain ⟨hy,hx'⟩ := (hs _).mp hh
  have hs' : ∀ p ∈ sw (F k), pole k 0 p.2 := by
    simp [sw,pole0_one]
  have hu : ∀ p ∈ upper r (s.h (s.h x)) (s.z (s.h x)) (s.z x), pole k 0 p.2 := by
    simp only [upper,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨hx',pole0_mul hr hx',pole0_mul hr hx',hy,hy,pole0_mul hr hy,hz⟩
  intro p hp
  refine ⟨valid_cell _ _ p hp, ?_⟩
  cases b
  · exact hu p hp
  · exact allPole_append (allPole_append hs' hu) hs' p hp

lemma intMat_lift [CharP k 2] (s : Split r) (hr : pole k 0 r)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    {U : Mat (F k)} (hU : intMat U) : ∃ w, proj r w = U ∧ integral (w.flatMap (cell r)) := by
  apply hU (fun U => ∃ w, proj r w = U ∧ integral (w.flatMap (cell r)))
  · exact ⟨[],by simp [proj],by simp [integral]⟩
  · intro x hx
    refine ⟨[unipCell s false x], by simp [proj,image_unipCell], ?_⟩
    simpa using integral_unipCell s hr hs false hx
  · refine ⟨threeCell s 1,proj_threeCell_one s,?_⟩
    intro p hp
    obtain ⟨y,hy,hp⟩ := List.mem_flatMap.mp hp
    simp [threeCell] at hy
    rcases hy with rfl | rfl | rfl <;> exact integral_unipCell s hr hs _ pole0_one p hp
  · rintro A B ⟨v,hv,hiv⟩ ⟨w,hw,hiw⟩
    refine ⟨v ++ w, by rw [proj_append,hv,hw],?_⟩
    rw [List.flatMap_append]
    exact fun p hp => (List.mem_append.mp hp).elim (hiv p) (hiw p)

end RankOne
end

noncomputable section
namespace RankOne
open QME

section
variable {K : Type} [Field K] {r : K} [CharP K 2]

def crossing (s : Split r) (b : Bool) : List (Cell K) :=
  if b then threeCell s 1 else []

def crossed (K : Type) [Field K] (b : Bool) : Mat K :=
  if b then ref K else 1

lemma crossed_proj (s : Split r) (b : Bool) : proj r (crossing s b) = crossed K b := by
  cases b
  · rfl
  · exact proj_threeCell_one s

lemma crossed_sq (K : Type) [Field K] [CharP K 2] (b : Bool) :
    crossed K b * crossed K b = 1 := by
  cases b
  · exact one_mul _
  · change ref K * ref K = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ref,Matrix.mul_apply,Fin.sum_univ_two]

lemma up_sq (t : K) : up t * up t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [up,Matrix.mul_apply,Fin.sum_univ_two,CharTwo.add_self_eq_zero]

lemma crossed_action (s : Split r) (b : Bool) :
    G r (crossing s b) = act (if b then sw K else []) := by
  cases b
  · rfl
  · change G r (crossing s true) = act (sw K)
    apply agree (g_preserves _ _) (act_preserves _ valid_sw) r
    intro i q
    rw [g_vec s,sw_vec,crossed_proj,show crossed K true = ref K from rfl]
    have he := s.lift_ref 1 (Matrix.det_one) q
    rw [mul_one,s.lift_one] at he
    rw [he]

def unipotent (x y z : K) : List (Cell K) := [(false,x,y,z)]

omit [CharP K 2] in
lemma unipotent_proj (r x y z : K) :
    proj r (unipotent x y z) = up (enc r x y z) := by
  change image r (false,x,y,z) * 1 = _
  rw [mul_one]
  rfl

omit [CharP K 2] in
lemma unipotent_action (r x y z : K) :
    G r (unipotent x y z) = act (upper r x y z) := by
  unfold G
  rw [show (unipotent x y z).flatMap (cell r) = upper r x y z by
    simp [unipotent,cell]]

lemma chart_action (s : Split r) (x y z : K) (b : Bool) (X : M K) :
    G r (crossing s b ++ unipotent x y z) X =
      act ((if b then sw K else []) ++ upper r x y z) X := by
  rw [g_append,crossed_action,unipotent_action,act_append]

lemma chart_factor (s : Split r) (w : List (Cell K)) (x y z : K) (b : Bool)
    (d : K) (hd : d ≠ 0)
    (h1 : (crossed K b * proj r w) 1 1 = d)
    (h0 : (crossed K b * proj r w) 0 1 * d⁻¹ = enc r x y z) :
    G r w (E (-θ)) = d • act ((if b then sw K else []) ++ upper r x y z) (E (-θ)) := by
  let l := unipotent x y z ++ (crossing s b ++ w)
  have hh : proj r l = up (enc r x y z) * (crossed K b * proj r w) := by
    unfold l
    rw [proj_append,proj_append,unipotent_proj,crossed_proj]
  have h01 : proj r l 0 1 = 0 := by
    rw [hh,Matrix.mul_apply,Fin.sum_univ_two,h1,← h0]
    simp [up,hd,CharTwo.add_self_eq_zero]
  have h11 : proj r l 1 1 = d := by
    rw [hh,Matrix.mul_apply,Fin.sum_univ_two,h1]
    simp [up]
  have hq : proj r ((crossing s b ++ unipotent x y z) ++ l) = proj r w := by
    rw [proj_append,proj_append,unipotent_proj,crossed_proj,hh,
      mul_assoc,← mul_assoc (up _),up_sq,one_mul,← mul_assoc,crossed_sq,one_mul]
  rw [← g_equal s _ w hq,g_append,g_line s l h01,h11,map_smul,chart_action]

end

variable {k : Type} [Field k] {r : F k} [CharP k 2]

omit [CharP k 2] in
lemma crossed_integral (k : Type) [Field k] (b : Bool) : intMat (crossed (F k) b) := by
  cases b
  · exact intMat.one
  · exact intMat.ref

theorem g_charts (s : Split r) (hr : pole k 0 r) (x y z : F k) (b : Bool)
    (hx : pole k 0 x) (hy : pole k 0 y) (hz : pole k 0 z) :
    ∃ w, intMat (proj r w) ∧
      G r w (E (-θ)) = act ((if b then sw (F k) else []) ++ upper r x y z) (E (-θ)) := by
  refine ⟨crossing s b ++ unipotent x y z,?_,chart_action s _ _ _ _ _⟩
  rw [proj_append,crossed_proj,unipotent_proj]
  apply (crossed_integral k b).mul
  exact intMat.up (pole0_add (pole0_pow hz 2)
    (pole0_mul hr (pole0_pow (pole0_add (pole0_pow hy 2) (pole0_mul hr (pole0_pow hx 2))) 2)))

lemma orbit_pivot (A : Mat (F k)) (hA : intMat A) (ha : A.det = 1) :
    ∃ b : Bool, (crossed (F k) b * A) 1 1 ≠ 0 ∧
      pole k 0 ((crossed (F k) b * A) 1 1)⁻¹ := by
  choose f hf using hA.inverse_pair.1
  simp only [pow_zero,one_mul] at hf
  have hu : IsUnit (f 1 1) ∨ IsUnit (f 0 1) := by
    by_contra! h
    rw [Matrix.det_fin_two] at ha
    have hp : f 0 0 * f 1 1 - f 0 1 * f 1 0 = 1 := by
      apply val_inj
      rw [map_sub,map_mul,map_mul,map_one,← hf,← hf,← hf,← hf,ha]
    have hh := congrArg PowerSeries.constantCoeff hp
    simp only [PowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,ne_eq,not_not] at h
    simp [h.1,h.2] at hh
  have hh : ∀ i, IsUnit (f i 1) → A i 1 ≠ 0 ∧ pole k 0 (A i 1)⁻¹ := by
    intro i hi
    rw [hf]
    obtain ⟨p,hp⟩ := hi.exists_right_inv
    have hn := (hi.map (ι k)).ne_zero
    refine ⟨hn,p,?_⟩
    rw [pow_zero,one_mul]
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn,← map_mul,hp,map_one]
  rcases hu with hu|hu
  · refine ⟨false,?_⟩
    simpa [crossed] using hh 1 hu
  · refine ⟨true,?_⟩
    simpa [crossed,ref,Matrix.mul_apply,Fin.sum_univ_two] using hh 0 hu

theorem g_orbit_unit (s : Split r) (_hr : pole k 0 r)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    {w : List (Cell (F k))} (hw : intMat (proj r w)) :
    ∃ (x y z d : F k) (b : Bool), pole k 0 x ∧ pole k 0 y ∧ pole k 0 z ∧
      pole k 0 d ∧ pole k 0 d⁻¹ ∧ d ≠ 0 ∧
      G r w (E (-θ)) = d • act ((if b then sw (F k) else []) ++ upper r x y z) (E (-θ)) := by
  obtain ⟨b,hd,hi⟩ := orbit_pivot _ hw (det_proj r w)
  have hm := ((crossed_integral k b).mul hw).inverse_pair.1
  let d := (crossed (F k) b * proj r w) 1 1
  let u := (crossed (F k) b * proj r w) 0 1 * d⁻¹
  have hu : pole k 0 u := pole0_mul (hm 0 1) hi
  obtain ⟨hz,hv⟩ := (hs u).mp hu
  obtain ⟨hy,hx⟩ := (hs _).mp hv
  refine ⟨s.h (s.h u),s.z (s.h u),s.z u,d,b,hx,hy,hz,hm 1 1,hi,hd,
    chart_factor s w _ _ _ _ _ hd rfl ?_⟩
  unfold enc
  rw [← s.expand (s.h u),← s.expand u]

theorem g_orbit (s : Split r) (hr : pole k 0 r)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    {w : List (Cell (F k))} (hw : intMat (proj r w)) :
    ∃ (x y z d : F k) (b : Bool), pole k 0 x ∧ pole k 0 y ∧ pole k 0 z ∧
      pole k 0 d ∧ pole k 0 d⁻¹ ∧
      G r w (E (-θ)) = d • act ((if b then sw (F k) else []) ++ upper r x y z) (E (-θ)) := by
  obtain ⟨x,y,z,d,b,hx,hy,hz,hd,hi,_,he⟩ := g_orbit_unit s hr hs hw
  exact ⟨x,y,z,d,b,hx,hy,hz,hd,hi,he⟩

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {k : Type} [Field k]
  {f g h : M (F k) → M (F k)}

lemma same.refl (f : M (F k) → M (F k)) : same f f := rfl

lemma same.symm (h : same f g) : same g f := Eq.symm h

lemma same.trans (hfg : same f g) (hgh : same g h) : same f h := Eq.trans hfg hgh

lemma same.left (hfg : same f g) (p : M (F k) → M (F k)) : same (p ∘ f) (p ∘ g) := by
  unfold same at *
  rw [Set.image_comp,Set.image_comp,hfg]

lemma same.right (hfg : same f g) (hh : same h id) : same (f ∘ h) (g ∘ h) := by
  unfold same at *
  rw [Set.image_comp,Set.image_comp,hh,Set.image_id]
  exact hfg

lemma same.act_right [CharP k 2] (f : M (F k) → M (F k)) {u} (hu : integral (k := k) u) :
    same (f ∘ act u) f := by
  rw [same,Set.image_comp,act_base hu]

lemma same.act_id [CharP k 2] {u} (hu : integral (k := k) u) : same (act u) id := by
  rw [same,act_base hu,Set.image_id]

lemma pole0_zpow {p : F k} (hp : pole k 0 p) (hi : pole k 0 p⁻¹) (d : ℤ) :
    pole k 0 (p^d) := by
  cases d with
  | ofNat n => simpa using pole0_pow hp n
  | negSucc n => rw [zpow_negSucc,← inv_pow]; exact pole0_pow hi _

section
variable {K : Type} [Field K]

lemma cf_tor (p : K) (m : ℕ) (X : M K) (r : D) :
    cf r (tor p m X) = p^(shift m r)*cf r X := by
  by_cases hr : root r
  · rw [cf_apply _ hr, cf_apply _ hr]; rfl
  · rw [cf_nonroot _ hr,cf_nonroot _ hr,mul_zero]

lemma tor_mirror (p : K) (m : ℕ) {X : M K} (h : Mirror X X) :
    Mirror (tor p m X) (tor p m X) := by
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,fun s => ?_⟩
  rw [cf_tor,cf_tor,h.2.2.2.2.2.2 s]
  rfl

lemma tor_mul (p q : K) (m : ℕ) (X : M K) :
    tor p m (tor q m X) = tor (p*q) m X := by
  refine M_ext rfl (fun r _ => ?_)
  rw [cf_tor,cf_tor,cf_tor,mul_zpow,mul_assoc]

lemma tor_zero (p : K) (X : M K) : tor p 0 X = X := by
  refine M_ext rfl (fun r _ => ?_)
  simp [cf_tor,shift]

end

lemma tor_mem_base {p : F k} (hp : pole k 0 p) (hi : pole k 0 p⁻¹)
    (m : ℕ) {X : M (F k)} (hX : X ∈ base k) : tor p m X ∈ base k := by
  refine ⟨tor_mirror _ _ hX.1, hX.2.1, fun r => ?_⟩
  rw [cf_tor]
  exact pole0_mul (pole0_zpow hp hi _) (hX.2.2 _)

private lemma tor_subset {p q : F k} (h : pole k 0 (p/q)) (hi : pole k 0 (q/p))
    (hq : q ≠ 0) (m : ℕ) : tor p m '' base k ⊆ tor q m '' base k := by
  rintro _ ⟨X,hX,rfl⟩
  refine ⟨tor (p/q) m X, tor_mem_base h (by rw [inv_div]; exact hi) m hX, ?_⟩
  rw [tor_mul,mul_div_cancel₀ _ hq]

lemma same_tor (p : F k) (hp1 : pole k 0 (p/t k)) (hp2 : pole k 0 (t k/p))
    (hp : p ≠ 0) (m : ℕ) : same (tor p m) (tor (t k) m) :=
  Set.Subset.antisymm (tor_subset hp1 hp2 val_t_ne m) (tor_subset hp2 hp1 hp m)

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {k : Type} [Field k]

lemma regular_scale {X : M (F k)} {x : F k} (hx : pole k 0 x) (hX : regular X) :
    regular (x • X) := by
  constructor
  · intro i
    exact pole0_mul hx (hX.1 i)
  · intro s
    rw [map_smul,smul_eq_mul]
    exact pole0_mul hx (hX.2 s)

lemma shift_theta (m : ℕ) : shift m θ = m := by
  have h0 : θ 0 = 3 := rfl
  have h1 : θ 1 = 2 := rfl
  rw [shift,h0,h1]
  split <;> omega

lemma shift_two (s : D) : shift 2 s = s 1 := by simp [shift]

lemma regular_two_tor {X : M (F k)} (hX : regular X) :
    regular ((t k)^2 • tor (t k) 2 X) := by
  have ht : pole k 0 (t k) := pole0_ι _
  constructor
  · intro i
    exact pole0_mul (pole0_pow ht _) (hX.1 i)
  · intro s
    by_cases hs : root s
    · have hl : -2 ≤ s 1 := (root_bound hs 1).1
      obtain ⟨d,hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (↑(2:ℕ) : ℤ) + s 1 by omega)
      rw [map_smul,smul_eq_mul,cf_tor, shift_two,← mul_assoc,← zpow_natCast,
        ← zpow_add₀ val_t_ne,hd,zpow_natCast]
      exact pole0_mul (pole0_pow ht _) (hX.2 s)
    · rw [cf_nonroot _ hs]
      exact pole0_zero

lemma negTheta_mem_base (k : Type) [Field k] : (E (-θ) : M (F k)) ∈ base k := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,fun s => ?_⟩,fun i => pole0_zero,fun r => ?_⟩
  · by_cases hs : root s
    · rw [cf_E _ _ hs, cf_E _ _ ((pFlipRoot _).mpr hs)]
      have he : flip s = -θ ↔ s = -θ := by
        have hf : flip (-θ) = -θ := by rw [pFlipNeg]; rfl
        exact (congrArg (fun t => flip s = t) hf).symm.to_iff.trans
          (Function.LeftInverse.injective pFlipInv).eq_iff
      simp only [he]
    · rw [cf_nonroot _ hs, cf_nonroot _ (mt (pFlipRoot s).mp hs)]
  · by_cases hr : root r
    · rw [cf_E _ _ hr]
      split
      · exact pole0_one
      · exact pole0_zero
    · rw [cf_nonroot _ hr]
      exact pole0_zero

lemma regular_image_two {g : M (F k) → M (F k)} (h : same g id ∨ pos g 2)
    {Y : M (F k)} (hY : Y ∈ g '' base k) : regular (t k ^ 2 • Y) := by
  rcases h with h | ⟨w,hw,h⟩
  · rw [show g '' base k = id '' base k from h,Set.image_id] at hY
    exact regular_scale (pole0_pow (pole0_ι _) _) hY.2
  · rw [show g '' base k = (act w ∘ tor (t k) 2) '' base k from h] at hY
    obtain ⟨X,hX,rfl⟩ := hY
    rw [Function.comp_apply,← map_smul]
    exact act_regular hw (regular_two_tor hX.2)

variable [CharP k 2]

lemma pos_bound {g : M (F k) → M (F k)} {m : ℕ} (h : pos g m) :
    (same g id ∨ pos g 2) ↔ m ≤ 2 := by
  obtain ⟨w,hw,he⟩ := h
  constructor
  · intro h
    have hy : act w (tor (t k) m (E (-θ))) ∈ g '' base k := by
      rw [show g '' base k = (act w ∘ tor (t k) m) '' base k from he]
      exact ⟨E (-θ),negTheta_mem_base k,rfl⟩
    have hreg := act_regular (integral_reverse hw) (regular_image_two h hy)
    rw [map_smul,act_inv hw.valid] at hreg
    have hc := hreg.2 (-θ)
    rw [map_smul,smul_eq_mul,cf_tor,cf_E _ _ root_nTheta,ite_eq_left rfl,mul_one,
      shift_neg,shift_theta,zpow_neg,zpow_natCast] at hc
    exact pole_mono_inv _ (pole_scale_iff.mpr hc)
  · intro hm
    interval_cases m
    · left
      have h0 : act w ∘ tor (t k) 0 = act w := by
        funext X
        rw [Function.comp_apply,tor_zero]
      rw [h0] at he
      exact he.trans (same.act_id hw)
    · right
      refine ⟨w ++ sr (F k), integral_append hw (integral_sr k), ?_⟩
      have h1 : act w ∘ tor (t k) 1 =
          (act (w ++ sr (F k)) ∘ tor (t k) 2) ∘ act (sr (F k)) := by
        funext X
        simp only [Function.comp_apply,sr_tor (val_t_ne (k := k)),act_append]
      rw [h1] at he
      exact he.trans (same.act_right _ (integral_sr k))
    · exact Or.inr ⟨w,hw,he⟩

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {k : Type} [Field k]

lemma base_zero (k : Type) [Field k] : (0 : M (F k)) ∈ base k := by
  refine ⟨?_,fun _ => pole0_zero,fun _ => ?_⟩
  · simp [Mirror]
  · rw [map_zero]
    exact pole0_zero

lemma base_smul {a : F k} {X : M (F k)} (ha : pole k 0 a) (hx : X ∈ base k) :
    a • X ∈ base k := by
  refine ⟨?_,regular_scale ha hx.2⟩
  obtain ⟨_,_,h2,h3,h4,h5,h⟩ := hx.1
  simp only [Mirror,Prod.smul_fst, Pi.smul_apply,map_smul]
  exact ⟨trivial,trivial,congrArg _ h2,congrArg _ h3,congrArg _ h4,congrArg _ h5,
    fun r => congrArg _ (h r)⟩

lemma base_add {X Y : M (F k)} (hx : X ∈ base k) (hy : Y ∈ base k) :
    X + Y ∈ base k := by
  refine ⟨?_,fun i => pole0_add (hx.2.1 i) (hy.2.1 i),fun r => ?_⟩
  · obtain ⟨_,_,x2,x3,x4,x5,h⟩ := hx.1
    obtain ⟨_,_,y2,y3,y4,y5,g⟩ := hy.1
    simp only [Mirror,Prod.fst_add,Pi.add_apply,map_add]
    exact ⟨trivial,trivial,congrArg₂ (· + ·) x2 y2,congrArg₂ (· + ·) x3 y3,
      congrArg₂ (· + ·) x4 y4,congrArg₂ (· + ·) x5 y5,
      fun r => congrArg₂ (· + ·) (h r) (g r)⟩
  · rw [map_add]
    exact pole0_add (hx.2.2 r) (hy.2.2 r)

lemma base_sub {X Y : M (F k)} (hx : X ∈ base k) (hy : Y ∈ base k) :
    X - Y ∈ base k := by
  have hm : pole k 0 (-1) := ⟨-1,by simp⟩
  simpa only [neg_one_smul,sub_eq_add_neg] using base_add hx (base_smul hm hy)

lemma pole0_reduce {x : F k} (hx : pole k 0 x) :
    ∃ z : k, ∃ y : F k, pole k 0 y ∧ x = c k z + t k * y := by
  obtain ⟨p,hp⟩ := hx
  rw [pow_zero,one_mul] at hp
  obtain ⟨q,hq⟩ := PowerSeries.X_dvd_iff.mpr
    (show PowerSeries.constantCoeff (p - PowerSeries.C (PowerSeries.constantCoeff p)) = 0 by
      rw [map_sub,PowerSeries.constantCoeff_C,sub_self])
  refine ⟨PowerSeries.constantCoeff p, ι k q,pole0_ι _,?_⟩
  rw [hp]
  change ι k p = ι k (PowerSeries.C (PowerSeries.constantCoeff p)) + ι k PowerSeries.X * ι k q
  rw [← map_mul,← map_add,← hq,add_sub_cancel]

lemma const_divisible {z : k} {y : F k} (hy : pole k 0 y) (he : c k z = t k*y) : z = 0 := by
  obtain ⟨p,hp⟩ := hy
  rw [pow_zero,one_mul] at hp
  rw [hp] at he
  change ι k (PowerSeries.C z) = ι k PowerSeries.X * ι k p at he
  rw [← map_mul] at he
  simpa using congrArg PowerSeries.constantCoeff (val_inj he)

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {k : Type} [Field k]

private lemma keep_mirror {X : M (F k)} (h : Mirror X X) (u : F k) :
    Mirror (u • X) (u • X) := by
  obtain ⟨_,_,h2,h3,h4,h5,h⟩ := h
  simp only [Mirror,Prod.smul_fst,Pi.smul_apply,map_smul]
  exact ⟨trivial,trivial,congrArg _ h2,congrArg _ h3,congrArg _ h4,congrArg _ h5,
    fun s => congrArg _ (h s)⟩

lemma tor_two_red {X : M (F k)} (hX : X ∈ base k) :
    ∃ d : k, ∃ Y ∈ base k, (t k)^2 • tor (t k) 2 X = c k d • E (-θ) + t k • Y := by
  obtain ⟨d,z,hz,hd⟩ := pole0_reduce (hX.2.2 (-θ))
  let Y := (t k)^2 • tor (t k) 2 X - c k d • E (-θ)
  have hy : Y ∈ base k :=
    base_sub ⟨keep_mirror (tor_mirror _ _ hX.1) _, regular_two_tor hX.2⟩
      (base_smul (pole0_c d) (negTheta_mem_base k))
  have ht : pole k 0 (t k) := pole0_ι _
  refine ⟨d,(t k)⁻¹ • Y, ⟨keep_mirror hy.1 _, ?_, ?_⟩, ?_⟩
  · intro i
    change pole k 0 ((t k)⁻¹ * (t k^2 * X.1 i - c k d * 0))
    rw [mul_zero,sub_zero,← mul_assoc,sq,← mul_assoc,inv_mul_cancel₀ val_t_ne,one_mul]
    exact pole0_mul ht (hX.2.1 i)
  · intro s
    by_cases hs : root s
    · dsimp only [Y]
      rw [map_smul,map_sub,map_smul,cf_tor,map_smul,cf_E _ _ hs]
      simp only [smul_eq_mul]
      by_cases he : s = -θ
      · subst s
        rw [ite_eq_left rfl,mul_one,shift_neg,shift_theta,zpow_neg,zpow_natCast,
          mul_inv_cancel_left₀ (pow_ne_zero _ val_t_ne),hd,add_sub_cancel_left,
          inv_mul_cancel_left₀ val_t_ne]
        exact hz
      · have hl := neg_one_le_b hs root_theta he
        rw [b_theta] at hl
        obtain ⟨d,hd⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ 1+s 1 by omega)
        rw [ite_eq_right he,mul_zero,sub_zero,← mul_assoc,sq,
          inv_mul_cancel_left₀ val_t_ne,← mul_assoc,shift_two,
          show t k * t k ^ s 1 = (t k)^d by
            rw [← zpow_natCast,← hd,zpow_add₀ val_t_ne,zpow_one]]
        exact pole0_mul (pole0_pow ht _) (hX.2.2 s)
    · rw [cf_nonroot _ hs]
      exact pole0_zero
  · rw [smul_inv_smul₀ val_t_ne]
    exact (add_sub_cancel _ _).symm

variable [CharP k 2]

private lemma leading_not_zero {v : W (F k)} (hv : integral v)
    {Y : M (F k)} (hY : Y ∈ base k) (he : act v (E (-θ)) = t k • Y) : False := by
  have hi := act_mem_base (integral_reverse hv) hY
  have h := congrArg (act v.reverse) he
  rw [act_inv hv.valid,map_smul] at h
  have h' := congrArg (cf (-θ)) h
  rw [cf_E _ _ root_nTheta,ite_eq_left rfl,map_smul,smul_eq_mul] at h'
  exact one_ne_zero (const_divisible (z := (1:k)) (hi.2.2 _)
    (by rw [map_one]; exact h'))

lemma same_flag {u v : W (F k)} {X : M (F k)} (hu : integral u) (hv : integral v)
    (hs : same (act u ∘ tor (t k) 2) (act v ∘ tor (t k) 2))
    (hx : ∃ z : k, z ≠ 0 ∧ ∃ h ∈ base k, act u (E (-θ)) = c k z • X + t k • h) :
    ∃ z : k, z ≠ 0 ∧ ∃ h ∈ base k, act v (E (-θ)) = c k z • X + t k • h := by
  have hm : act v (tor (t k) 2 (E (-θ))) ∈ (act u ∘ tor (t k) 2) '' base k := by
    unfold same at hs
    rw [hs]
    exact ⟨E (-θ),negTheta_mem_base k,rfl⟩
  obtain ⟨Z,hZ,he⟩ := hm
  obtain ⟨d,Y,hY,hred⟩ := tor_two_red hZ
  have hd : act v (E (-θ)) = c k d • act u (E (-θ)) + t k • act u Y := by
    have h := congrArg (fun x : M (F k) => (t k)^2 • x) he
    dsimp only [Function.comp_apply] at h
    rw [← map_smul, hred, map_add,map_smul,map_smul,← map_smul (act v),
      tor_E,shift_neg,shift_theta,zpow_neg,zpow_natCast,
      smul_inv_smul₀ (pow_ne_zero _ val_t_ne)] at h
    exact h.symm
  have hdn : d ≠ 0 := by
    intro h0
    rw [h0,map_zero,zero_smul,zero_add] at hd
    exact leading_not_zero hv (act_mem_base hu hY) hd
  obtain ⟨z,hz,Q,hQ,h⟩ := hx
  refine ⟨d*z,mul_ne_zero hdn hz,c k d • Q + act u Y,
    base_add (base_smul (pole0_c d) hQ) (act_mem_base hu hY), ?_⟩
  rw [hd,h,map_mul,mul_smul,smul_add,smul_add,smul_comm (c k d) (t k),add_assoc]

end RankOne
end
