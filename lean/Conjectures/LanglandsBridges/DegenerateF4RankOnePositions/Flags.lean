import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Lattices
import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Valuations
import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Blocks
import Conjectures.LanglandsBridges.DegenerateF4RankOnePositions.Orbits

noncomputable section
namespace RankOne
open QME
variable {K : Type} [Field K]

def oneVec (x y : K) : M K := x • E (-(a 13)) + y • E (a 0)

lemma oneActStay {s : D} (hs : root s) (hp : 0 ≤ b s (-a 13)) (hq : 0 ≤ b s (a 0))
    (z x y : K) : T s z (oneVec x y) = oneVec x y := by
  rw [oneVec,map_add,map_smul,map_smul,turn_stay hs (by decide +kernel) hp,
    turn_stay hs (by decide +kernel) hq]

lemma oneTheta (z x y : K) : T θ z (oneVec x y) = oneVec x (y+x*z) := by
  have h1 : T θ z (E (-(a 13))) = E (-a 13) + z • E (a 0) :=
    turn_shift root_theta (by decide +kernel) (by decide +kernel) (by decide +kernel) z
  have h2 : T θ z (E (a 0)) = E (a 0) :=
    turn_stay root_theta (by decide +kernel) (by decide +kernel) z
  rw [oneVec,map_add,map_smul,map_smul,h1,h2,oneVec,smul_add,smul_smul,add_smul]
  abel

lemma oneNegTheta (z x y : K) : T (-θ) z (oneVec x y) = oneVec (x+y*z) y := by
  have h1 : T (-θ) z (E (a 0)) = E (a 0) + z • E (-(a 13)) :=
    turn_shift (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) z
  have h2 : T (-θ) z (E (-(a 13))) = E (-(a 13)) :=
    turn_stay (by decide +kernel) (by decide +kernel) (by decide +kernel) z
  rw [oneVec,map_add,map_smul,map_smul,h1,h2,oneVec,smul_add,smul_smul,add_smul]
  abel

lemma one_zero (s : D) (x : M K) : T s 0 x = x := by simp [T_apply]

lemma oneUpper (u v z x y : K) : act (upper 0 u v z) (oneVec x y) = oneVec x (y+x*z) := by
  rw [upper_exp,oneTheta,zero_mul,zero_mul,one_zero,one_zero,one_zero,one_zero]
  rw [oneActStay (s:=a 4) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    oneActStay (s:=flip (a 4)) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    oneActStay (s:=a 3) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    oneActStay (s:=a 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)]

variable [CharP K 2]

lemma oneSw (x y : K) : act (sw K) (oneVec x y) = oneVec y x := by
  rw [sw_exp,oneTheta,oneNegTheta,oneTheta]
  rw [mul_one,mul_one,mul_one,show x+(y+x)=y by
    rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]]
  rw [add_comm y x,add_assoc,CharTwo.add_self_eq_zero,add_zero]

omit [CharP K 2] in
lemma oneGCons (p : Cell K) (w : List (Cell K)) (X : M K) :
    G 0 (p::w) X = act (cell 0 p) (G 0 w X) := by rw [G,List.flatMap_cons,act_append];rfl

lemma oneCell (p : Cell K) (x y : K) :
    act (cell 0 p) (oneVec x y) =
      if p.1 then oneVec (x+y*p.2.2.2) y else oneVec x (y+x*p.2.2.2) := by
  rcases p with ⟨b,u,v,z⟩
  cases b
  · exact oneUpper _ _ _ _ _
  · rw [show cell (0 : K) (true,u,v,z) = sw K ++ upper 0 u v z ++ sw K from rfl,
      act_append,act_append,oneSw,oneUpper,oneSw]
    simp

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {k : Type} [Field k]

lemma one_vec_coeff (x y : k) (s : D) :
    cf s (oneVec (c k x) (c k y)) = c k ((if s = -a 13 then x else 0) +
      (if s = a 0 then y else 0)) := by
  by_cases hs : root s
  · simp only [oneVec,map_add,map_smul,cf_E _ _ hs,smul_eq_mul]
    split_ifs <;> simp
  · have h1 : s ≠ -a 13 := fun h => hs (h.symm ▸ (show root (-a 13) by decide +kernel))
    have h2 : s ≠ a 0 := fun h => hs (h.symm ▸ (show root (a 0) by decide +kernel))
    rw [cf_nonroot _ hs,ite_eq_right h1,ite_eq_right h2,add_zero,map_zero]

lemma one_vec_constant (x y : k) (hn : x ≠ 0 ∨ y ≠ 0) :
    constant (oneVec (c k x) (c k y)) := by
  have hf : (oneVec (c k x) (c k y)).1 = 0 := by
    simp only [oneVec,Prod.fst_add,Prod.smul_fst,E,smul_zero,add_zero]
  refine ⟨?_,?_,fun i => ⟨0,by rw [hf,map_zero];rfl⟩,fun s => ⟨_,(one_vec_coeff x y s).symm⟩⟩
  · simp only [Mirror,hf,Pi.zero_apply,true_and,one_vec_coeff]
    intro s
    have he (d : D) (h : flip d = d) : flip s = d ↔ s = d := by
      have he' : flip s = flip d ↔ s = d := (Function.LeftInverse.injective pFlipInv).eq_iff
      rwa [h] at he'
    simp only [he _ (show flip (-(a 13)) = -(a 13) by decide +kernel),
      he _ (show flip (a 0) = a 0 by decide +kernel)]
  · intro h
    have h0 (r : D) : (if r = -a 13 then x else 0) + (if r = a 0 then y else 0) = 0 := by
      apply (c k).injective
      rw [← one_vec_coeff,h,map_zero,map_zero]
    rcases hn with hx | hy
    · exact hx (by simpa [show (-a 13) ≠ a 0 by decide +kernel] using h0 (-a 13))
    · exact hy (by simpa [show a 0 ≠ -a 13 by decide +kernel] using h0 (a 0))

lemma one_special (k : Type) [Field k] : oneVec (c k 1) (c k 0) = E (-a 13) := by
  simp [oneVec]

lemma one_neg_mem (k : Type) [Field k] : (E (-a 13) : M (F k)) ∈ base k := by
  have h := one_vec_constant (k:=k) 1 0 (.inl one_ne_zero)
  rw [one_special] at h
  refine ⟨h.1, fun i => ?_, fun s => ?_⟩
  · obtain ⟨x,hx⟩ := h.2.2.1 i
    rw [← hx]; exact pole0_c x
  · obtain ⟨x,hx⟩ := h.2.2.2 s
    rw [← hx]; exact pole0_c x

lemma one_scale (x y z : k) :
    c k z • oneVec (c k x) (c k y) = oneVec (c k (z*x)) (c k (z*y)) := by
  rw [oneVec,smul_add,smul_smul,smul_smul,oneVec,map_mul,map_mul]

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {k : Type} [Field k] [CharP k 2]

lemma orbitOne (v : List (Cell k)) :
    ∃ x y : k, (x ≠ 0 ∨ y ≠ 0) ∧
    G 0 (v.map (fun p => (p.1,c k p.2.1,c k p.2.2.1,c k p.2.2.2))) (E (-a 13)) =
      oneVec (c k x) (c k y) := by
  induction v with
  | nil =>
    exact ⟨1,0,Or.inl one_ne_zero,(one_special k).symm⟩
  | cons p v ih =>
    obtain ⟨x,y,hxy,he⟩ := ih
    rw [List.map_cons,oneGCons,he,oneCell]
    rcases p with ⟨b,u,w,z⟩
    cases b
    · refine ⟨x,y+x*z,?_,?_⟩
      · by_cases hx : x = 0
        · exact Or.inr (by simpa [hx] using hxy.resolve_left (not_not.mpr hx))
        · exact Or.inl hx
      · rw [map_add,map_mul]; rfl
    · refine ⟨x+y*z,y,?_,?_⟩
      · by_cases hy : y = 0
        · exact Or.inl (by simpa [hy] using hxy.resolve_right (not_not.mpr hy))
        · exact Or.inr hy
      · rw [map_add,map_mul]; rfl

lemma attainOne (x y : k) (hn : x ≠ 0 ∨ y ≠ 0) :
    ∃ (v : List (Cell k)) (z : k), z ≠ 0 ∧
      G 0 (v.map (fun p => (p.1,c k p.2.1,c k p.2.2.1,c k p.2.2.2))) (E (-a 13)) =
        c k z • oneVec (c k x) (c k y) := by
  by_cases hx : x = 0
  · have hy := hn.resolve_left (not_not.mpr hx)
    refine ⟨[(true,0,0,1),(false,0,0,1)],y⁻¹,inv_ne_zero hy,?_⟩
    rw [one_scale,hx,mul_zero,inv_mul_cancel₀ hy,List.map_cons,List.map_cons,List.map_nil,
      oneGCons,oneGCons,show G (0:F k) [] (E (-a 13)) = oneVec (c k 1) (c k 0)
        from (one_special k).symm,oneCell]
    simp [oneCell,CharTwo.add_self_eq_zero]
  · refine ⟨[(false,0,0,x⁻¹*y)],x⁻¹,inv_ne_zero hx,?_⟩
    rw [one_scale,inv_mul_cancel₀ hx,List.map_cons,List.map_nil,oneGCons,
      show G (0:F k) [] (E (-a 13)) = oneVec (c k 1) (c k 0)
        from (one_special k).symm,oneCell]
    simp

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {k : Type} [Field k]

lemma one_base_add {x y : M (F k)} (hx : x ∈ base k) (hy : y ∈ base k) :
    x+y ∈ base k := by
  obtain ⟨⟨_,_,h2,h3,h4,h5,hc⟩,h1,h0⟩ := hx
  obtain ⟨⟨_,_,h2',h3',h4',h5',hc'⟩,h1',h0'⟩ := hy
  refine ⟨?_,fun i => pole0_add (h1 i) (h1' i),fun s => ?_⟩
  · simp only [Mirror,Prod.fst_add,Pi.add_apply,map_add,h2',h3',hc',h2,h3,hc,true_and,
      implies_true]
  · rw [map_add]; exact pole0_add (h0 s) (h0' s)

variable [CharP k 2] {r : F k}

lemma one_combine {x y h g : M (F k)} (hh : h ∈ base k) (hg : g ∈ base k)
    (heq : x + t k • h = y + t k • g) :
    ∃ u ∈ base k, x = y + t k • u := by
  refine ⟨g+h, one_base_add hg hh, ?_⟩
  rw [smul_add,← add_assoc,← heq,add_assoc,double0,add_zero]

omit [CharP k 2] in
lemma one_line_rescale (v : M (F k)) (α x y z : k) (hn : x ≠ 0 ∨ y ≠ 0) (hz : z ≠ 0)
    (he : act (lin (c k α)) (oneVec (c k x) (c k y)) = c k z • v) :
    ∃ x y : k, (x ≠ 0 ∨ y ≠ 0) ∧ v = act (lin (c k α)) (oneVec (c k x) (c k y)) := by
  refine ⟨z⁻¹*x,z⁻¹*y,hn.imp (mul_ne_zero (inv_ne_zero hz)) (mul_ne_zero (inv_ne_zero hz)),?_⟩
  rw [← one_scale,map_smul,he,smul_smul,← map_mul,inv_mul_cancel₀ hz,map_one,one_smul]

lemma one_conjugate (s : Split r) (α : k) (hr : pole k 0 r)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v)) (v : M (F k)) :
    (∃ w : List (Cell (F k)), intMat (proj r w) ∧
      ∃ z : k, z ≠ 0 ∧ ∃ h ∈ base k, G r w (act (lin (c k α)) (E (-a 13))) =
        c k z • v + t k • h) ↔
      ∃ w : List (Cell (F k)), intMat (proj (r+(c k α)^2) w) ∧
        ∃ z : k, z ≠ 0 ∧ ∃ h ∈ base k, act (lin (c k α)) (G (r+(c k α)^2) w (E (-a 13))) =
          c k z • v + t k • h := by
  have hα := pole0_c α
  have hp := pole0_add hr (pole0_pow hα 2)
  constructor
  · rintro ⟨w,hw,z,hz,h,hh,he⟩
    obtain ⟨u,hu,_⟩ := intMat_lift (s.adjust _) hp (s.adjust_pole hα hs) hw
    refine ⟨u,by rw [hu];exact hw,z,hz,h,hh,?_⟩
    rw [← g_conj s _ w u hu.symm,he]
  · rintro ⟨w,hw,z,hz,h,hh,he⟩
    obtain ⟨u,hu,_⟩ := intMat_lift s hr hs hw
    refine ⟨u,by rw [hu];exact hw,z,hz,h,hh,?_⟩
    rw [g_conj s _ u w hu,he]

end RankOne
end

noncomputable section
namespace RankOne
open QME

variable {k : Type} [Field k] [CharP k 2] {r : F k}

theorem flag_one (s : Split r) (α : k) (hr : pole k 0 r)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    (hp : pole k 0 ((r + (c k α)^2) / t k)) (v : M (F k)) (hv : constant v) :
    (∃ w : List (Cell (F k)), intMat (proj r w) ∧
      ∃ z : k, z ≠ 0 ∧ ∃ h ∈ base k, G r w (act (lin (c k α)) (E (-a 13))) =
        c k z • v + t k • h) ↔
    ∃ x y : k, (x ≠ 0 ∨ y ≠ 0) ∧
      v = act (lin (c k α)) (c k x • E (-a 13) + c k y • E (a 0)) := by
  have hfold (x y : F k) : x • E (-a 13) + y • E (a 0) = oneVec x y := rfl
  simp only [hfold]
  rw [one_conjugate s α hr hs v]
  have hα := pole0_c α
  have hlin := integral_lin hα
  have hreg := pole0_add hr (pole0_pow hα 2)
  have hred : pole k 0 (((r + (c k α)^2) + 0) / t k) := by rwa [add_zero]
  have hl : ∀ p ∈ lin (c k α), p.2 ∈ Set.range (c k) := fun p h => (lev_lin α p h).2.2.2
  constructor
  · rintro ⟨w,hw,z,hz,h,hh,he⟩
    obtain ⟨w',g,hg,hact⟩ := G_reduce (s.adjust (c k α)) hreg (s.adjust_pole hα hs)
      pole0_zero hred hw (one_neg_mem k)
    obtain ⟨x,y,hxy,horb⟩ := orbitOne w'
    change G 0 (w'.map (mapCell k)) (E (-a 13)) = _ at horb
    rw [hact,horb,map_add,map_smul] at he
    have hc := constant_act (valid_lin _) hl (one_vec_constant x y hxy)
    have heq := constant_mod hc (constant_smul hz hv)
      (one_combine (act_mem_base hlin hg) hh he)
    obtain ⟨x',y',hxy',he'⟩ := one_line_rescale v α x y z hxy hz heq
    exact ⟨x',y',hxy',he'⟩
  · rintro ⟨x,y,hxy,heq⟩
    obtain ⟨w,z,hz,horb⟩ := attainOne x y hxy
    change G 0 (w.map (mapCell k)) (E (-a 13)) = _ at horb
    obtain ⟨hint,g,hg,hact⟩ := G_lift hreg pole0_zero hred w (one_neg_mem k)
    refine ⟨_,hint,z,hz,_,act_mem_base hlin hg,?_⟩
    rw [hact,horb,map_add,map_smul,map_smul,heq]

end RankOne
end

noncomputable section
namespace RankOne
open QME
variable {k : Type} [Field k]

lemma unit_residue {d : F k} {a : k} (hd : congrT d (c k a)) (hi : pole k 0 d⁻¹)
    (hne : d ≠ 0) : a ≠ 0 := by
  intro he
  have h := hd.mul (congrT.refl hi)
  rw [mul_inv_cancel₀ hne, he, map_zero, zero_mul] at h
  exact one_ne_zero (h.eq ⟨1,map_one _⟩ ⟨0,map_zero _⟩)

lemma constant_negTheta (k : Type) [Field k] : constant (E (-θ) : M (F k)) := by
  have ht := (root_neg_iff _).mpr root_theta
  refine ⟨(negTheta_mem_base k).1, ?_, fun _ => ⟨0, map_zero _⟩, ?_⟩
  · intro he
    have h := cf_E (-θ) (-θ) ht (k := F k)
    rw [he, map_zero, ite_eq_left rfl] at h
    exact zero_ne_one h
  · intro s
    by_cases hs : root s
    · rw [cf_E _ _ hs]
      split
      · exact ⟨1, map_one _⟩
      · exact ⟨0, map_zero _⟩
    · rw [cf_nonroot _ hs]; exact ⟨0, map_zero _⟩

def cross (b : Bool) (r x y z : F k) : W (F k) :=
  (if b then sw (F k) else []) ++ upper r x y z

lemma valid_cross (b : Bool) (r x y z : F k) : valid (cross b r x y z) :=
  valid_append (by
    cases b
    · exact fun _ h => by simp at h
    · exact valid_sw) (valid_upper _ _ _ _)

variable [CharP k 2]

lemma constant_cross (b : Bool) (r x y z : k) :
    constant (act (cross b (c k r) (c k x) (c k y) (c k z)) (E (-θ))) := by
  refine constant_act (valid_cross _ _ _ _ _) ?_ (constant_negTheta k)
  cases b <;> simp [cross, upper, sw, ← map_mul]
  exact ⟨1, map_one _⟩

lemma cross_reduce (b : Bool) {r r' x y z : F k} {x' y' z' : k}
    (hr : congrT r r') (hx : congrT x (c k x')) (hy : congrT y (c k y'))
    (hz : congrT z (c k z')) :
    ∃ X ∈ base k, act (cross b r x y z) (E (-θ)) =
      act (cross b r' (c k x') (c k y') (c k z')) (E (-θ)) + t k • X := by
  have h : parallel (cross b r x y z) (cross b r' (c k x') (c k y') (c k z')) :=
    parallel.join (parallel.integral (by cases b; exact integral_nil; exact integral_sw k))
      (upper_congr hr hx hy hz)
  have he := negTheta_mem_base k
  exact (h _ _ (agreeT.refl he)).output (act_mirror (valid_cross _ _ _ _ _) he.1)
    (act_mirror (valid_cross _ _ _ _ _) he.1)

omit [CharP k 2] in
lemma scaled_eq {X Y V U : M (F k)} {z d : k} {a : F k}
    (hY : constant Y) (hV : constant V) (hz : z ≠ 0) (hd : d ≠ 0)
    (ha : congrT a (c k d)) (hU : U ∈ base k) (hX : X = Y + t k • U)
    (hh : ∃ H ∈ base k, a • X = c k z • V + t k • H) :
    V = c k (z⁻¹ * d) • Y := by
  obtain ⟨H,hH,he⟩ := hh
  have hai := ha.left
  obtain ⟨_,p,hp,ha'⟩ := ha
  have h : c k z • V = c k d • Y := by
    apply constant_mod (constant_smul hz hV) (constant_smul hd hY)
    refine ⟨p • Y + a • U - H, base_sub (base_add (base_smul hp (constant_base hY))
      (base_smul hai hU)) hH, ?_⟩
    rw [hX, smul_add] at he
    calc
      _ = a • Y + a • (t k • U) - t k • H := by rw [he, add_sub_cancel_right]
      _ = _ := by
        rw [ha', add_smul, mul_smul, smul_sub, smul_add, smul_comm (c k d + t k * p) (t k)]
        abel
  have hn : c k z ≠ 0 := (map_ne_zero_iff _ (c k).injective).mpr hz
  rw [map_mul, map_inv₀, mul_smul, ← h, inv_smul_smul₀ hn]

end RankOne
end

noncomputable section
namespace RankOne
open QME
variable {k : Type} [Field k] [CharP k 2] {r : F k}

theorem flag_two (s : Split r) (r₀ : k) (hr : pole k 0 r)
    (hs : ∀ v, pole k 0 v ↔ pole k 0 (s.z v) ∧ pole k 0 (s.h v))
    (hp : pole k 0 ((r + c k r₀) / t k)) (v : M (F k)) (hv : constant v) :
    (∃ w : List (Cell (F k)), intMat (proj r w) ∧
      ∃ z : k, z ≠ 0 ∧ ∃ h ∈ base k, G r w (E (-θ)) = c k z • v + t k • h) ↔
      ∃ (x y z d : k) (b : Bool), d ≠ 0 ∧
        v = c k d • act ((if b then sw (F k) else []) ++ upper (c k r₀) (c k x) (c k y) (c k z))
          (E (-θ)) := by
  have ht := congrT.from_param (pole0_c _) hp
  constructor
  · rintro ⟨w,hw,w₀,hw₀,H,hH,he⟩
    obtain ⟨x,y,z,d,b,hx,hy,hz,hd,hi,hn,hg⟩ := g_orbit_unit s hr hs hw
    obtain ⟨x₀,hx₀⟩ := congrT.reduce hx
    obtain ⟨y₀,hy₀⟩ := congrT.reduce hy
    obtain ⟨z₀,hz₀⟩ := congrT.reduce hz
    obtain ⟨d₀,hd₀⟩ := congrT.reduce hd
    obtain ⟨U,hU,hcross⟩ := cross_reduce b ht hx₀ hy₀ hz₀
    have hd' := unit_residue hd₀ hi hn
    rw [hg] at he
    refine ⟨x₀,y₀,z₀,w₀⁻¹ * d₀,b,mul_ne_zero (inv_ne_zero hw₀) hd',?_⟩
    exact scaled_eq (constant_cross b r₀ x₀ y₀ z₀) hv hw₀ hd' hd₀ hU hcross ⟨H,hH,he⟩
  · rintro ⟨x,y,z,d,b,hd,hv'⟩
    obtain ⟨w,hw,he⟩ := g_charts s hr (c k x) (c k y) (c k z) b
      (pole0_c x) (pole0_c y) (pole0_c z)
    obtain ⟨h,hh,hc⟩ := cross_reduce b ht (congrT.refl (pole0_c x)) (congrT.refl (pole0_c y))
      (congrT.refl (pole0_c z))
    refine ⟨w,hw,d⁻¹,inv_ne_zero hd,h,hh,?_⟩
    rw [he, hv', map_inv₀, inv_smul_smul₀ ((map_ne_zero_iff _ (c k).injective).mpr hd)]
    exact hc

end RankOne
end

namespace RankOne
open QME

theorem internal (k : Type) [Field k] [IsAlgClosed k] [CharP k 2]
    (r₀ : O k) (hr : PowerSeries.coeff 1 r₀ ≠ 0) :
    let r := ι k r₀
    let r' := ct k r₀
    (∀ (w : List (Cell (F k))) (m : ℕ), dist (proj r w) m →
      pos (G r w) m ∧ ((same (G r w) id ∨ pos (G r w) 2) ↔ m ≤ 2)) ∧
    (∀ v : M (F k), constant v →
      (flag r 2 v ↔ ∃ (x y z d : k) (b : Bool), d ≠ 0 ∧
        v = c k d • act ((if b then sw (F k) else []) ++ upper r' (c k x) (c k y) (c k z))
          (E (-θ)))) ∧
    ∃ u : W (F k), lev u ∧ (∀ v : M (F k), Mirror v v → ψ r' (act u v) = ψ 0 v) ∧
      ∀ v : M (F k), constant v →
        (flag r 1 v ↔ ∃ x y : k, (x ≠ 0 ∨ y ≠ 0) ∧
          v = act u (c k x • E (-a 13) + c k y • E (a 0))) := by
  intro r r'
  obtain ⟨s, hs⟩ := splitting r₀ hr
  obtain ⟨-, hp₁, hp₂⟩ := pole_one r₀ hr
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (PowerSeries.constantCoeff r₀) zero_lt_two
  have he : (c k α)^2 = r' := by rw [← map_pow, hα]; rfl
  have h₀ : pole k 0 r := pole0_ι _
  have h₁ : pole k 0 ((r + (c k α)^2) / t k) := by rw [he]; exact hp₁
  have h₂ : pole k 0 (t k / (r + (c k α)^2)) := by rw [he]; exact hp₂
  have hf := g_flag s (c k α) hs h₀ (pole0_c α) h₁ h₂
  refine ⟨?_, ?_, lin (c k α), lev_lin α, ?_, ?_⟩
  · intro w m hd
    have hpos := g_pos s (c k α) hs h₀ (pole0_c α) h₁ h₂ w m hd
    exact ⟨hpos,pos_bound hpos⟩
  · intro v hv
    rw [hf 2 (Or.inr rfl) v, ite_eq_right (by decide : ¬(2 : ℕ) = 1)]
    exact flag_two s (PowerSeries.constantCoeff r₀) h₀ hs hp₁ v hv
  · intro v hv
    rw [← he]
    exact lev_psi _ _ hv
  · intro v hv
    rw [hf 1 (Or.inl rfl) v, ite_eq_left rfl]
    exact flag_one s α h₀ hs h₁ v hv

end RankOne
