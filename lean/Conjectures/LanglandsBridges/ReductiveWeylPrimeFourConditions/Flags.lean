import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Polynomial.Expand
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.OpenCell
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.MatrixGroup
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Curves
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Polarization
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Bruhat
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Reflections
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.HighestWeight
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Orbit

/- 最优余特征、旗的唯一性和正则余特征的中心化子。 -/

namespace LiuWeyl

noncomputable section
namespace WN.Opt

open Matrix

abbrev Q (n : ℕ) := Fin n → ℚ
variable {n : ℕ}

def energy (x : Q n) : ℚ := x ⬝ᵥ x

theorem energy_nonneg (x : Q n) : 0 ≤ energy x := by
  change 0 ≤ ∑ i, x i * x i
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem energy_pos {x : Q n} (hx : x ≠ 0) : 0 < energy x :=
  lt_of_le_of_ne (energy_nonneg x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

def pair (V : Submodule ℚ (Q n)) : Q n →ₗ[ℚ] Module.Dual ℚ V where
  toFun x := {
    toFun y := x ⬝ᵥ y.val
    map_add' _ _ := dotProduct_add _ _ _
    map_smul' c y := dotProduct_smul c x y.val }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact add_dotProduct x y z.val
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    exact smul_dotProduct c x y.val

theorem affine_minimum (V : Submodule ℚ (Q n)) (x : Q n) :
    ∃ y : Q n, y-x ∈ V ∧ ∀ z, z-x ∈ V → energy y ≤ energy z := by
  let f := (pair V).comp V.subtype
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have he : u.val ⬝ᵥ u.val = 0 := DFunLike.congr_fun hu u
    exact Subtype.ext (dotProduct_self_eq_zero.mp he)
  have hs : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mp hinj
  obtain ⟨u,hu⟩ := hs (pair V x)
  let y := x-u.val
  have hy : y-x ∈ V := by
    rw [show y - x = -u.val from sub_right_comm _ _ _ |>.trans (by simp)]
    exact V.neg_mem u.property
  refine ⟨y,hy,fun z hz => ?_⟩
  let v : V := ⟨z-y,by simpa only [sub_sub_sub_cancel_right] using V.sub_mem hz hy⟩
  have hv : u.val ⬝ᵥ v.val = x ⬝ᵥ v.val := DFunLike.congr_fun hu v
  have he : y ⬝ᵥ v.val = 0 := by
    rw [show y = x-u.val from rfl,sub_dotProduct,hv,sub_self]
  have he' : v.val ⬝ᵥ y = 0 := (dotProduct_comm _ _).trans he
  calc
    energy y ≤ energy y + energy v.val := le_add_of_nonneg_right (energy_nonneg _)
    _ = energy (y+v.val) := by
      simp only [energy,add_dotProduct,dotProduct_add,he,he',add_zero,zero_add]
    _ = energy z := by rw [show y + v.val = z from add_sub_cancel _ _]

def blend (t : ℚ) (x y : Q n) := (1-t) • x + t • y

theorem blend_energy (t : ℚ) (x y : Q n) :
    energy (blend t x y) =
      (1-t)*energy x + t*energy y - t*(1-t)*energy (x-y) := by
  simp only [blend,energy,add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

theorem blend_le {t : ℚ} {x y : Q n} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hxy : energy x ≤ energy y) : energy (blend t x y) ≤ energy y := by
  rw [blend_energy]
  have hh := mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr h1)
  have he := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (energy_nonneg (x-y))
  linarith

theorem blend_lt {t : ℚ} {x y : Q n} (h0 : 0 < t) (h1 : t < 1)
    (hxy : energy x = energy y) (hne : x ≠ y) : energy (blend t x y) < energy x := by
  rw [blend_energy, ← hxy]
  have he := mul_pos (mul_pos h0 (sub_pos.mpr h1)) (energy_pos (sub_ne_zero.mpr hne))
  linarith

theorem blend_mem {V : Submodule ℚ (Q n)} {x y z : Q n} (hx : x-z ∈ V) (hy : y-z ∈ V)
    (t : ℚ) : blend t x y - z ∈ V := by
  have e : blend t x y - z = (1-t) • (x-z) + t • (y-z) := by
    ext i
    simp only [blend,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [e]
  exact V.add_mem (V.smul_mem _ hx) (V.smul_mem _ hy)

theorem minimum_union {ι : Type} [Finite ι] (P : ι → Q n → Prop)
    (h : ∀ i, (∃ x, P i x) → ∃ x, P i x ∧ ∀ y, P i y → energy x ≤ energy y)
    (hne : ∃ i x, P i x) :
    ∃ i x, P i x ∧ ∀ j y, P j y → energy x ≤ energy y := by
  classical
  let J := {i // ∃ x, P i x}
  have hJ : Nonempty J := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  let _ := Fintype.ofFinite J
  choose u hu using fun i : J => h i.val i.property
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => energy (u j))
    Finset.univ_nonempty
  refine ⟨i.val,u i,(hu i).1,fun j y hy => ?_⟩
  let r : J := ⟨j,y,hy⟩
  exact (hi r (Finset.mem_univ r)).trans ((hu r).2 y hy)

end WN.Opt
end

namespace WN.Opt

variable {n : ℕ} {I : Type} (F : I → Module.Dual ℚ (Q n))

def Feasible (s : Finset I) (x : Q n) : Prop := ∀ i ∈ s, 1 ≤ F i x

theorem value_blend (i : I) (x y : Q n) (t : ℚ) :
    F i (blend t x y) = F i x + t*(F i y - F i x) := by
  rw [blend,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem crossing (s : Finset I) {x y : Q n} (hx : ¬ Feasible F s x) (hy : Feasible F s y) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ Feasible F s (blend t x y) ∧
      ∃ i ∈ s, F i x < 1 ∧ F i (blend t x y) = 1 := by
  classical
  let B := s.filter fun i => F i x < 1
  let r := fun i => (1 - F i x) / (F i y - F i x)
  have hn : B.Nonempty := by
    unfold Feasible at hx
    push Not at hx
    obtain ⟨i,hi,hlt⟩ := hx
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,hlt⟩⟩
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image B r hn
  obtain ⟨his,hix⟩ := Finset.mem_filter.mp hi
  have hip : 0 < F i y - F i x := sub_pos.mpr (lt_of_lt_of_le hix (hy i his))
  have h0 : 0 ≤ r i := div_nonneg (sub_nonneg.mpr hix.le) hip.le
  have h1 : r i ≤ 1 := (div_le_iff₀ hip).mpr (by rw [one_mul];exact sub_le_sub (hy i his) le_rfl)
  refine ⟨r i,h0,h1,?_,i,his,hix,?_⟩
  · intro j hj
    rw [value_blend]
    by_cases hm : F j x < 1
    · have hp := sub_pos.mpr (lt_of_lt_of_le hm (hy j hj))
      have e := (div_le_iff₀ hp).mp (hmax j (Finset.mem_filter.mpr ⟨hj,hm⟩))
      linarith
    · have ho := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr (not_lt.mp hm))
      have he := mul_nonneg h0 (sub_nonneg.mpr (hy j hj))
      linarith
  · rw [value_blend]
    dsimp only [r]
    rw [div_mul_cancel₀ _ hip.ne']
    ring

theorem minimize [Finite I] (s : Finset I) (V : Submodule ℚ (Q n)) (x : Q n)
    (hne : ∃ z, z-x ∈ V ∧ Feasible F s z) :
    ∃ y, y-x ∈ V ∧ Feasible F s y ∧
      ∀ z, z-x ∈ V → Feasible F s z → energy y ≤ energy z := by
  classical
  induction s using Finset.strongInduction generalizing V x with
  | H s ih =>
    obtain ⟨u,hu,hmin⟩ := affine_minimum V x
    by_cases hfu : Feasible F s u
    · exact ⟨u,hu,hfu,fun z hz _ => hmin z hz⟩
    let B (i : I) (z : Q n) := i ∈ s ∧ z-x ∈ V ∧ Feasible F s z ∧ F i z = 1
    have hbound (z) (hz : z-x ∈ V) (hf : Feasible F s z) :
        ∃ i y, B i y ∧ energy y ≤ energy z := by
      obtain ⟨t,h0,h1,hy,i,hi,_,he⟩ := crossing F s hfu hf
      exact ⟨i,_,⟨hi,blend_mem hu hz t,hy,he⟩,blend_le h0 h1 (hmin z hz)⟩
    have hne' : ∃ i z, B i z := by
      obtain ⟨z,hz,hf⟩ := hne
      obtain ⟨i,y,hy,_⟩ := hbound z hz hf
      exact ⟨i,y,hy⟩
    have opt (i) (hne : ∃ y, B i y) : ∃ y, B i y ∧ ∀ z, B i z → energy y ≤ energy z := by
      obtain ⟨y,hi,hy,hfy,he⟩ := hne
      let D := V ⊓ LinearMap.ker (F i)
      have hiff (z : Q n) : B i z ↔ z-y ∈ D ∧ Feasible F (s.erase i) z := by
        rw [show D = V ⊓ LinearMap.ker (F i) from rfl,Submodule.mem_inf]
        constructor
        · rintro ⟨_,hz,hf,he'⟩
          refine ⟨⟨?_,?_⟩, fun j hj => hf j (Finset.mem_of_mem_erase hj)⟩
          · simpa only [sub_sub_sub_cancel_right] using V.sub_mem hz hy
          · rw [LinearMap.mem_ker,map_sub,he',he,sub_self]
        · rintro ⟨⟨hz,ht⟩,hf⟩
          rw [LinearMap.mem_ker,map_sub,sub_eq_zero,he] at ht
          refine ⟨hi,?_,?_,ht⟩
          · simpa only [sub_add_sub_cancel] using V.add_mem hz hy
          · intro j hj
            by_cases h : j = i
            · rw [h,ht]
            exact hf j (Finset.mem_erase.mpr ⟨h,hj⟩)
      obtain ⟨r,hr,hfr,hmin'⟩ := ih _ (Finset.erase_ssubset hi) D y
        ⟨y,(hiff y).mp ⟨hi,hy,hfy,he⟩⟩
      exact ⟨r,(hiff _).mpr ⟨hr,hfr⟩,fun z hz =>
        hmin' z ((hiff z).mp hz).1 ((hiff z).mp hz).2⟩
    obtain ⟨i,y,hy,hy'⟩ := minimum_union B opt hne'
    refine ⟨y,hy.2.1,hy.2.2.1,fun z hz hf => ?_⟩
    obtain ⟨j,r,hr,hr'⟩ := hbound z hz hf
    exact (hy' j r hr).trans hr'

end WN.Opt

namespace WN

open WY

variable {k K E : Type} [Field k] [Field K] [Field E] {n : ℕ}
    {G : Set (M k n)} {w : Fin n → ℤ} {c : ℤ}

def Moves (G : Set (M k n)) (a : k →+* E) (x : M E n) (w : Fin n → ℤ) (c : ℤ)
    (t : M E n) : Prop :=
  pts G a t ∧ High w c (t*x*t⁻¹)

/-- A geometric destabilizing flag with parabolic uniqueness and
infinitesimal transversality on the opposite cell. -/
structure Flag (G : Set (M k n)) (a : k →+* E) (x : M E n) (w : Fin n → ℤ)
    (c : ℤ) : Prop where
  exists_move : ∃ t, Moves G a x w c t
  unique : ∀ t s, Moves G a x w c t → Moves G a x w c s → High w 0 (t*s⁻¹)
  tangent : ∀ t, Moves G a x w c t →
    ∀ y : M E n, TangentAt G a 1 y → Negative w y →
      High w c (y*(t*x*t⁻¹) - (t*x*t⁻¹)*y) → y = 0

theorem conj_mul (t u x : M E n) : (t*u)*x*(t*u)⁻¹ = t*(u*x*u⁻¹)*t⁻¹ := by
  simp only [Matrix.mul_inv_rev,Matrix.mul_assoc]

theorem conj_right {t s u : M E n} (hu : IsUnit u) :
    (t*u)*(s*u)⁻¹ = t*s⁻¹ := by
  rw [Matrix.mul_inv_rev, ← Matrix.mul_assoc, Matrix.mul_assoc t,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one]

theorem Flag.translate {a : k →+* E} {x b : M E n} (h : GroupData G)
    (hf : Flag G a x w c) (hb : pts G a b) : Flag G a (b*x*b⁻¹) w c := by
  have pull (t : M E n) (ht : Moves G a (b*x*b⁻¹) w c t) : Moves G a x w c (t*b) :=
    ⟨pts.mul h ht.1 hb, by rw [conj_mul]; exact ht.2⟩
  constructor
  · obtain ⟨t,ht⟩ := hf.exists_move
    refine ⟨t*b⁻¹,pts.mul h ht.1 (pts.inv h hb),?_⟩
    rw [← conj_mul, Matrix.mul_assoc t, Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp hb.1), Matrix.mul_one]
    exact ht.2
  · intro t s ht hs
    have he := hf.unique _ _ (pull t ht) (pull s hs)
    rwa [conj_right hb.1] at he
  · intro t ht y hy hn hh
    refine hf.tangent _ (pull t ht) y hy hn ?_
    rwa [conj_mul]

theorem Flag.lower [Infinite k] {a : k →+* E} {x : M E n} (h : GroupData G)
    (hw : co G w) (hf : Flag G a x w c) :
    ∃ b ∈ G, ∃ u : M E n, Lower w u ∧
      Moves G a (b.map a * x * (b.map a)⁻¹) w c u := by
  let _ := a.toAlgebra
  obtain ⟨g,hg⟩ := hf.exists_move
  obtain ⟨z,hz,hz'⟩ := move_open (E := E) h w g hg.1.2 hg.1.1
  have hzE := pts.base h hz a
  have hgz := pts.mul h hg.1 hzE
  obtain ⟨q,u,hq,hu,he,hq',hu',_,hu''⟩ :=
    big_cell (E := E) h hw (g*z.map a) hgz.2 hgz.1 hz'
  refine ⟨z⁻¹, (h.group _ hz).2.1, u, hu, ⟨hu',hu''⟩, ?_⟩
  rw [← conj_mul, ← he, Matrix.mul_assoc q, Matrix.mul_assoc g, ← Matrix.map_mul,
    Matrix.mul_nonsing_inv _ (h.det hz), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_one, conj_mul]
  exact hg.2.conj hq hq'

variable [Algebra k K] [Algebra K E] [IsAlgClosed E] [Infinite k]

/-- Descent of an adapted geometric flag, without any perfection
or separability hypothesis on the field K. -/
theorem descend_flag (h : GroupData G) (hw : co G w) (x : M K n)
    (hf : Flag G ((algebraMap K E).comp (algebraMap k K)) (x.map (algebraMap K E)) w c) :
    ∃ g : M K n, pts G (algebraMap k K) g ∧ High w c (g*x*g⁻¹) := by
  let a := algebraMap K E
  let b := algebraMap k K
  obtain ⟨z,hz,u,hu,hm⟩ := hf.lower h hw
  have hzK := pts.base h hz b
  let x' := z.map b * x * (z.map b)⁻¹
  have he : x'.map a = z.map (a.comp b) * x.map a * (z.map (a.comp b))⁻¹ := by
    dsimp only [x']
    rw [Matrix.map_mul, Matrix.map_mul, matrix_map_inv hzK.1]
    rfl
  have hf' := hf.translate h (pts.base h hz (a.comp b))
  rw [← he] at hm hf'
  have huniq (t : M E n) (ht : pts G (a.comp b) t)
      (hh : High w c (t*x'.map a*t⁻¹)) : High w 0 (t*u⁻¹) :=
    hf'.unique t u ⟨ht,hh⟩ hm
  obtain ⟨v,hv,_,hv'⟩ := local_descent (x := x') h hm.1 hu hm.2 huniq (hf'.tangent u hm)
  refine ⟨v*z.map b,pts.mul h hv hzK,?_⟩
  rw [conj_mul]
  exact hv'

theorem nil_of_flag (h : GroupData G) (hw : co G w) (hc : 0 < c) (x : M K n)
    (hf : Flag G ((algebraMap K E).comp (algebraMap k K)) (x.map (algebraMap K E)) w c) :
    ∃ (w : Fin n → ℤ) (g : M K n), co G w ∧ pts G (algebraMap k K) g ∧
      ∀ i j, w i ≤ w j → (g*x*g⁻¹) i j = 0 := by
  obtain ⟨g,hg,hh⟩ := descend_flag h hw x hf
  exact ⟨w,g,hw,hg,fun i j hij => hh i j (by omega)⟩

end WN

noncomputable section
namespace WN.Opt

open WY

variable {k E : Type} [Field k] [Field E] {n : ℕ}
    {G : Set (M k n)} {a : k →+* E} {x : M E n} {w : Fin n → ℤ} {c : ℤ}

def frac (w : Fin n → ℤ) (c : ℤ) : Q n := fun i => (w i : ℚ) / (c : ℚ)

def pool (h : GroupData G) : Submodule ℚ (Q n) := by
  let S : Set (Q n) := {x | ∃ (w : Fin n → ℤ) (c : ℤ), co G w ∧ 0 < c ∧ frac w c = x}
  have hzero : (0 : Q n) ∈ S := ⟨0,1,h.co_zero,by decide,by ext i; simp [frac]⟩
  have plus : ∀ x y : Q n, x ∈ S → y ∈ S → x+y ∈ S := by
    rintro _ _ ⟨v,d,hv,hd,rfl⟩ ⟨w,c,hw,hc,rfl⟩
    refine ⟨c • v + d • w,d*c,h.co_add (h.co_zsmul _ hv) (h.co_zsmul _ hw),
      mul_pos hd hc,?_⟩
    funext i
    simp only [frac,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_mul]
    have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp
  have scale : ∀ t : ℚ, ∀ x : Q n, x ∈ S → t • x ∈ S := by
    rintro t _ ⟨w,c,hw,hc,rfl⟩
    refine ⟨t.num • w,(t.den:ℤ)*c,h.co_zsmul _ hw,mul_pos (by exact_mod_cast t.den_pos) hc,?_⟩
    funext i
    simp only [frac,Pi.smul_apply,Int.cast_mul,
      Int.cast_natCast,smul_eq_mul]
    rw [mul_div_mul_comm,Rat.num_div_den]

  exact Submodule.ofLinearComb S ⟨0,hzero⟩
    (fun x hx y hy a b => plus _ _ (scale a x hx) (scale b y hy))

theorem mem_pool (h : GroupData G) (hw : co G w) (hc : 0 < c) : frac w c ∈ pool h :=
  ⟨w,c,hw,hc,rfl⟩

def diff (a : Fin n × Fin n) : Module.Dual ℚ (Q n) where
  toFun u := u a.1 - u a.2
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp [mul_sub]

def support (y : M E n) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun i => y i.1 i.2 ≠ 0

def Fit (y : M E n) (u : Q n) : Prop :=
  ∀ i j, y i j ≠ 0 → 1 ≤ u i - u j

theorem feasible_iff {y : M E n} {u : Q n} : Feasible diff (support y) u ↔ Fit y u := by
  constructor
  · intro h i j hij
    exact h (i,j) (by simp [support,hij])
  · rintro h ⟨i,j⟩ hij
    exact h i j (by simpa [support] using hij)

theorem fit_iff {y : M E n} (hc : 0 < c) : Fit y (frac w c) ↔ High w c y := by
  have hc' : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
  have hd (i j : Fin n) : 1 ≤ frac w c i - frac w c j ↔ c ≤ w i - w j := by
    rw [frac, frac, ← sub_div, le_div_iff₀ hc',one_mul]
    exact_mod_cast Iff.rfl
  constructor
  · intro h i j hij
    by_contra hne
    exact (not_le.mpr hij) ((hd _ _).mp (h i j hne))
  · intro h i j hne
    exact (hd _ _).mpr (not_lt.mp fun e => hne (h i j e))

def Best (h : GroupData G) (a : k →+* E) (x : M E n) (w : Fin n → ℤ) (c : ℤ) : Prop :=
  ∀ s : M E n, pts G a s → ∀ u ∈ pool h, Fit (s*x*s⁻¹) u → energy (frac w c) ≤ energy u

theorem choose_best (h : GroupData G) (hw : co G w) (hc : 0 < c)
    {t : M E n} (ht : Moves G a x w c t) :
    ∃ w' c' t', co G w' ∧ 0 < c' ∧ Moves G a x w' c' t' ∧ Best h a x w' c' := by
  let Good (S : Finset (Fin n × Fin n)) (u : Q n) :=
    (∃ z : M E n, pts G a z ∧ S = support (z*x*z⁻¹)) ∧ u ∈ pool h ∧ Feasible diff S u
  have opt (S) (hne : ∃ u, Good S u) : ∃ u, Good S u ∧ ∀ v, Good S v → energy u ≤ energy v := by
    obtain ⟨u,hS,hu,hfu⟩ := hne
    obtain ⟨v,hv,hfv,hmin⟩ := minimize diff S (pool h) 0 ⟨u,by rwa [sub_zero],hfu⟩
    rw [sub_zero] at hv
    exact ⟨v,⟨hS,hv,hfv⟩,fun z hz => hmin z (by rw [sub_zero]; exact hz.2.1) hz.2.2⟩
  have hne : ∃ S u, Good S u :=
    ⟨support (t*x*t⁻¹),frac w c,⟨t,ht.1,rfl⟩,mem_pool h hw hc,
      feasible_iff.mpr ((fit_iff hc).mpr ht.2)⟩
  obtain ⟨S,u,⟨⟨z,hz,rfl⟩,⟨v,d,hv,hd,rfl⟩,hfit⟩,hmin⟩ := minimum_union Good opt hne
  refine ⟨v,d,z,hv,hd,⟨hz,(fit_iff hd).mp (feasible_iff.mp hfit)⟩,?_⟩
  intro s hs u hu hfit'
  exact hmin (support (s*x*s⁻¹)) u ⟨⟨s,hs,rfl⟩,hu,feasible_iff.mpr hfit'⟩

end WN.Opt
end

namespace WN.Opt

open WY

variable {n : ℕ} {I : Type}

theorem feasible_perturb (F : I → Module.Dual ℚ (Q n)) (s : Finset I) {u v : Q n}
    (hu : Feasible F s u) (ha : ∀ i ∈ s, F i u = 1 → 1 ≤ F i v) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧ Feasible F s (blend t v u) := by
  by_cases hv : Feasible F s v
  · refine ⟨1/2,by norm_num,by norm_num,fun i hi => ?_⟩
    rw [value_blend]
    linarith [hv i hi,hu i hi]
  obtain ⟨t,h0,h1,ht,i,hi,hv',he⟩ := crossing F s hv hu
  have ht0 : t ≠ 0 := by
    intro ez
    apply hv
    simpa [ez,blend] using ht
  have ht1 : t ≠ 1 := by
    intro ez
    exact (not_le.mpr hv') (ha i hi (by simpa [ez,blend] using he))
  exact ⟨t,lt_of_le_of_ne h0 (Ne.symm ht0),lt_of_le_of_ne h1 ht1,ht⟩

theorem feasible_unique (F : I → Module.Dual ℚ (Q n)) (s : Finset I)
    (D : Submodule ℚ (Q n)) {u v : Q n} (hu : u ∈ D) (hv : v ∈ D)
    (hf : Feasible F s u) (ha : ∀ i ∈ s, F i u = 1 → 1 ≤ F i v)
    (he : energy v = energy u)
    (hmin : ∀ z ∈ D, Feasible F s z → energy u ≤ energy z) : v = u := by
  by_contra hne
  obtain ⟨t,h0,h1,ht⟩ := feasible_perturb F s hf ha
  have hb : blend t v u ∈ D := D.add_mem (D.smul_mem _ hv) (D.smul_mem _ hu)
  exact (not_le.mpr ((blend_lt h0 h1 he hne).trans_eq he)) (hmin _ hb ht)

variable {k E : Type} [Field k] [Field E]
    {G : Set (M k n)} {h : GroupData G} {a : k →+* E} {x : M E n}
    {w : Fin n → ℤ} {c : ℤ}

theorem Best.rigid (hb : Best h a x w c) (hw : co G w) (hc : 0 < c)
    {s : M E n} (hs : Moves G a x w c s) (σ : Equiv.Perm (Fin n))
    (hv : co G (w ∘ σ))
    (ha : ∀ i j, (s*x*s⁻¹) i j ≠ 0 → w i - w j = c → c ≤ w (σ i) - w (σ j)) :
    w ∘ σ = w := by
  let u := frac w c
  let v := frac (w ∘ σ) c
  let S := support (s*x*s⁻¹)
  have he : energy v = energy u :=
    Equiv.sum_comp σ (fun i => u i * u i)
  have hf : Feasible diff S u := feasible_iff.mpr ((fit_iff hc).mpr hs.2)
  have hactive : ∀ i ∈ S, diff i u = 1 → 1 ≤ diff i v := by
    rintro ⟨i,j⟩ hij he'
    have hc' : (0 : ℚ) < (c : ℚ) := by exact_mod_cast hc
    change (w i : ℚ)/c - (w j : ℚ)/c = 1 at he'
    rw [← sub_div, div_eq_iff hc'.ne', one_mul] at he'
    have he'' : w i - w j = c := by exact_mod_cast he'
    change 1 ≤ (w (σ i) : ℚ)/c - (w (σ j) : ℚ)/c
    rw [← sub_div,le_div_iff₀ hc',one_mul]
    exact_mod_cast ha i j (by simpa [S,support] using hij) he''
  have hmin (z) (hz : z ∈ pool h) (hfit : Feasible diff S z) :=
    hb s hs.1 _ hz (feasible_iff.mp hfit)
  have hEq : v = u := feasible_unique diff S (pool h) (mem_pool h hw hc)
    (mem_pool h hv hc) hf hactive he hmin
  funext i
  have e : ((w ∘ σ) i : ℚ) / c = (w i : ℚ) / c := congrFun hEq i
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
  exact_mod_cast (div_left_inj₀ hc').mp e

end WN.Opt

namespace WN

open WY

variable {k E : Type} [Field k] [Field E] {n : ℕ} {G : Set (M k n)}
    {w v : Fin n → ℤ}

def Rel (w v : Fin n → ℤ) (t : M E n) : Prop :=
  ∀ i j, t i j ≠ 0 → w i = v j

theorem Rel.high {t : M E n} (h : Rel w w t) : High w 0 t := by
  intro i j hij
  by_contra hne
  exact (ne_of_lt (sub_neg.mp hij)) (h _ _ hne)

theorem Rel.map {t : M k n} (h : Rel w v t) (a : k →+* E) : Rel w v (t.map a) := by
  intro i j hne
  apply h i j
  intro hz
  exact hne ((congrArg a hz).trans (map_zero a))

theorem Rel.transfer {r t y : M E n} {c : ℤ} (hr : Rel w v r) (ht : Rel v w t)
    (hy : High v c y) : High w c (r*y*t) := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : t s j = 0
  · rw [hs,mul_zero]
  suffices h : (r*y) i s = 0 by rw [h,zero_mul]
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : r i b = 0
  · rw [hb,zero_mul]
  rw [hy b s (by rwa [← hr _ _ hb,ht _ _ hs]),mul_zero]

theorem rel_of_diag [Infinite k] {t : M k n}
    (h : ∀ d : kˣ, pt w d * t = t * pt v d) : Rel w v t := by
  intro i j hij
  apply zpow_eq_ext (k := k)
  intro d
  have e := congrArg (fun z : M k n => z i j) (h d)
  change (pt w d * t) i j = (t * pt v d) i j at e
  rw [pt,pt,Matrix.diagonal_mul,Matrix.mul_diagonal,mul_comm (t i j)] at e
  exact mul_right_cancel₀ hij e

theorem change_weights [Infinite k] (h : GroupData G) (hw : co G w)
    {z : M k n} (hz : normal G z) :
    ∃ σ : Equiv.Perm (Fin n), co G (w ∘ σ) ∧ Rel w (w ∘ σ) z ∧ Rel (w ∘ σ) w z⁻¹ := by
  let x : Norm G := ⟨z⁻¹,h.norm_inv hz⟩
  obtain ⟨σ,hσ⟩ := nz_perm z⁻¹ (h.det x.property.1)
  have hd (t : kˣ) : z⁻¹ * pt w t * z = pt (w ∘ σ) t := by
    apply diag_ext (hz.2.2 _ (coPt (G := G) ⟨w,hw⟩ t).property).2 (pt_diag _ _)
    intro i
    have e := normal_entry h x (coPt (G := G) ⟨w,hw⟩ t) (hσ i)
    change (z⁻¹ * pt w t * z⁻¹⁻¹) i i = pt w t (σ i) (σ i) at e
    rw [Matrix.nonsing_inv_nonsing_inv _ (h.det hz.1)] at e
    change (z⁻¹ * pt w t * z) i i = _
    rw [e]
    simp [pt]
  refine ⟨σ,fun t => ?_,rel_of_diag ?_,rel_of_diag ?_⟩
  · rw [← hd]
    exact (hz.2.2 _ ⟨hw t,pt_diag _ _⟩).1
  · intro t
    rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (h.det hz.1),
      Matrix.one_mul]
  · intro t
    rw [← hd, Matrix.mul_assoc _ z, Matrix.mul_nonsing_inv _ (h.det hz.1), Matrix.mul_one]

end WN

namespace WN

open WY

variable {k E : Type} [Field k] [Field E] {n : ℕ}
    {G : Set (M k n)} {h : GroupData G} {a : k →+* E}
    {x : M E n} {w v : Fin n → ℤ} {c : ℤ}

def Split (G : Set (M k n)) (a : k →+* E) (w : Fin n → ℤ) : Prop :=
  ∀ g : M E n, pts G a g → ∃ p q : M E n, ∃ z : M k n,
    pts G a p ∧ pts G a q ∧ High w 0 p ∧ High w 0 q ∧
    normal G z ∧ g = p * z.map a * q

theorem conj_cancel {g : M E n} (hg : IsUnit g) (x : M E n) :
    g⁻¹ * (g*x*g⁻¹) * g = x := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hg
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hd,
    Matrix.one_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hd,Matrix.mul_one]

theorem High.unconj {g : M E n} (hx : High w c (g*x*g⁻¹)) (hg : High w 0 g)
    (hu : IsUnit g) : High w c x := by
  have he := hx.conj (hg.inv hu) (Matrix.isUnit_nonsing_inv_iff.mpr hu)
  rwa [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    conj_cancel hu] at he

theorem transfer_conj {g : M E n} (hg : IsUnit g) (h1 : Rel w v g)
    (h2 : Rel v w g⁻¹) (hx : High w c (g*x*g⁻¹)) : High v c x := by
  have he := h2.transfer h1 hx
  rwa [conj_cancel hg] at he

/-- For an adapted weight, even a change of basis preserving the
bound on the leading term must preserve the filtration. -/
theorem Opt.Best.parabolic [Infinite k] (hb : Opt.Best h a x w c) (hw : co G w)
    (hc : 0 < c) (hs : Split G a w) {t : M E n} (ht : Moves G a x w c t)
    {y g : M E n} (hy : High w (c+1) (t*x*t⁻¹ - y))
    (hg : pts G a g) (hm : High w c (g*y*g⁻¹)) : High w 0 g := by
  obtain ⟨p,q,z,hp,hq,hp',hq',hz,rfl⟩ := hs g hg
  obtain ⟨σ,hv,hr,hr'⟩ := change_weights h hw hz
  have hzu := (pts.base h hz.1 a).1
  have hrr := hr'.map a
  rw [matrix_map_inv (h.group _ hz.1).1] at hrr
  rw [conj_mul,conj_mul] at hm
  have hh := transfer_conj hzu (hr.map a) hrr (hm.unconj hp' hp.1)
  have hmove : Moves G a x w c (q*t) := by
    refine ⟨pts.mul h hq ht.1,?_⟩
    rw [conj_mul]
    exact ht.2.conj hq' hq.1
  have heq : w ∘ σ = w := by
    refine hb.rigid hw hc hmove σ hv ?_
    intro i j hij he
    have he' := hy.conj hq' hq.1 i j (by omega)
    rw [Matrix.mul_sub,Matrix.sub_mul, Matrix.sub_apply, sub_eq_zero, ← conj_mul] at he'
    by_contra! hlt
    exact hij (he'.trans (hh _ _ hlt))
  rw [heq] at hr
  exact (hp'.mul (hr.map a).high).mul hq'

theorem Opt.Best.unique [Infinite k] (hb : Opt.Best h a x w c) (hw : co G w)
    (hc : 0 < c) (hs : Split G a w) {t s : M E n} (ht : Moves G a x w c t)
    (hu : Moves G a x w c s) : High w 0 (t*s⁻¹) := by
  refine hb.parabolic hw hc hs hu (y := s*x*s⁻¹) ?_ (pts.mul h ht.1 (pts.inv h hu.1)) ?_
  · rw [sub_self]
    exact fun _ _ _ => rfl
  · rw [conj_mul, Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu.1.1),
      conj_cancel hu.1.1]
    exact ht.2

end WN

noncomputable section
namespace WN

open WY

variable {k E : Type} [Field k] [Field E] {n : ℕ}
    {G : Set (M k n)} {a : k →+* E} {x y : M E n}

theorem TangentAt.linear (hx : TangentAt G a 1 x) (hy : TangentAt G a 1 y)
    (c : E) : TangentAt G a 1 (x+c • y) := by
  have he (t : M E n) (f : WG.P k n) :
      first (WG.coords (1 : M E n)) (WG.coords t) (MvPolynomial.map a f) =
      (MvPolynomial.eval₂ (Polynomial.C.comp a) (WG.coords (line 1 t)) f).coeff 1 := by
    rw [first,MvPolynomial.eval₂_map]
    rfl
  intro f hf
  rw [← he]
  have hcoord : WG.coords (x+c • y) = WG.coords x + c • WG.coords y := rfl
  rw [hcoord, WG.first_linear, he, he,hx _ hf,hy _ hf,mul_zero,add_zero]

theorem tangent_zero (h : GroupData G) (a : k →+* E) :
    TangentAt G a (1 : M E n) 0 := by
  have hp := (pts.base h h.one a).2
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at hp
  have he : line (1 : M E n) 0 = (1 : M E n).map Polynomial.C := by
    ext i j
    simp [line]
  intro f hf
  rw [he,(hp.map Polynomial.C) f hf,Polynomial.coeff_zero]

def tangents (h : GroupData G) (a : k →+* E) : Submodule E (M E n) := by
  have sm (x : M E n) (hx : TangentAt G a 1 x) (c : E) : TangentAt G a 1 (c • x) := by
    simpa only [zero_add] using TangentAt.linear (tangent_zero h a) hx c
  exact Submodule.ofLinearComb {x | TangentAt G a 1 x} ⟨0,tangent_zero h a⟩
    (fun x hx _ hy c d => TangentAt.linear (sm x hx c) hy d)

theorem mul_line (v u d : M E n) :
    v.map Polynomial.C * line u d = line (v*u) (v*d) := by
  have hl (x y : M E n) :
      line x y = x.map Polynomial.C + (Polynomial.X : Polynomial E) • y.map Polynomial.C := by
    ext i j
    simp [line]
  rw [hl, hl, Matrix.mul_add, Matrix.mul_smul, Matrix.map_mul, Matrix.map_mul]

theorem TangentAt.conj (h : GroupData G) {g : M E n} (hg : pts G a g)
    (hy : TangentAt G a 1 y) : TangentAt G a 1 (g*y*g⁻¹) := by
  have h1 := (pts.base h h.one a).2
  rw [Matrix.map_one _ (map_zero _) (map_one _)] at h1
  let φ := (WG.jet E 2).toRingHom
  have hj := On.mul h (On.mul h ((hg.2.map Polynomial.C).map φ)
    ((tangent_jet h1 _).mp hy)) ((((pts.inv h hg).2).map Polynomial.C).map φ)
  rw [← Matrix.map_mul, ← Matrix.map_mul,mul_line,line_mul, Matrix.mul_one,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hg.1)] at hj
  exact (tangent_jet h1 _).mpr hj

def piece (w : Fin n → ℤ) (d : ℤ) (y : M E n) : M E n :=
  Matrix.of fun i j => if w i - w j = d then y i j else 0

theorem pt_inv (w : Fin n → ℤ) (c : kˣ) : (pt w c)⁻¹ = pt w (c⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [pt,pt,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases he : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq,inv_zpow,← Units.val_mul,mul_inv_cancel,
      Units.val_one,Matrix.one_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ he,Matrix.one_apply_ne he]

theorem TangentAt.piece [Infinite k] (h : GroupData G) {w : Fin n → ℤ} (hw : co G w)
    (hy : TangentAt G a 1 y) (d : ℤ) : TangentAt G a 1 (WN.piece w d y) := by
  let _ := a.toAlgebra
  let make : (WG.IX n → E) →ₗ[E] M E n := {
    toFun z := Matrix.of fun i j => z (i,j)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  let L := (tangents h a).comap make
  let v : WG.IX n → ℤ := fun j => w j.1 - w j.2
  have hm (z) (hz : z ∈ L) (t : kˣ) :
      (fun i => algebraMap k E (↑(t ^ v i) : k) * z i) ∈ L := by
    have hg := pts.base h (hw t) a
    have ht := TangentAt.conj h hg (show TangentAt G a 1 (make z) from hz)
    rw [← matrix_map_inv (h.group _ (hw t)).1,pt_inv] at ht
    have he : (pt w t).map a * make z * (pt w t⁻¹).map a =
        make (fun i => a (↑(t ^ v i) : k) * z i) := by
      ext i j
      have ma (v : WG.IX n → E) (i j : Fin n) : make v i j = v (i,j) := rfl
      simp only [pt,Matrix.diagonal_map (map_zero a),Matrix.mul_diagonal,
        Matrix.diagonal_mul,ma,
        v,zpow_sub,inv_zpow,Units.val_mul,map_mul]
      ring
    rw [he] at ht
    exact ht
  exact level_mem_of_torus (k := k) v L hm d (WG.coords y) hy

end WN
end

namespace WN

open WY

variable {k E : Type} [Field k] [Field E] {n : ℕ} {G : Set (M k n)}
    {h : GroupData G} {a : k →+* E} {x y : M E n} {w : Fin n → ℤ} {c d : ℤ}

theorem High.piece_mul (hx : High w c x) (hy : High w d y) :
    piece w c x * piece w d y = piece w (c+d) (x*y) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases he : w i - w j = c+d
  · change _ = (if w i - w j = c+d then (x*y) i j else 0)
    rw [ite_eq_left he,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [piece,piece,Matrix.of_apply,Matrix.of_apply]
    split <;> split
    · rfl
    · omega
    · omega
    · by_cases h : w i - w r < c
      · rw [hx i r h,zero_mul,zero_mul]
      · rw [hy r j (by omega),mul_zero,mul_zero]
  · change _ = (if w i - w j = c+d then (x*y) i j else 0)
    rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun r _ => ?_
    simp only [piece,Matrix.of_apply]
    split <;> split
    · omega
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]

theorem High.tail (hx : High w c x) : High w (c+1) (x-piece w c x) := by
  intro i j hij
  rw [Matrix.sub_apply,piece,Matrix.of_apply]
  split
  · exact sub_self _
  · rw [hx i j (by omega),sub_zero]

theorem High.head (_hx : High w c x) : High w c (piece w c x) := by
  intro i j hij
  simp [piece,ne_of_lt hij]

theorem leading_commute (hx : High w c x) (hy : High w d y) (hd : d < 0)
    (hh : High w c (y*x - x*y)) : Commute (piece w d y) (piece w c x) := by
  show piece w d y * piece w c x = piece w c x * piece w d y
  rw [hy.piece_mul hx,hx.piece_mul hy,add_comm d]
  ext i j
  simp only [piece,Matrix.of_apply]
  split
  · have h := hh i j (by omega)
    rwa [Matrix.sub_apply,sub_eq_zero] at h
  · rfl

theorem minimum_weight (w : Fin n → ℤ) (hy : y ≠ 0) :
    ∃ i j, y i j ≠ 0 ∧ High w (w i-w j) y := by
  classical
  let S := Finset.univ.filter fun i : Fin n × Fin n => y i.1 i.2 ≠ 0
  have hn : S.Nonempty := by
    by_contra he
    apply hy
    ext i j
    by_contra h'
    exact he ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩⟩
  obtain ⟨⟨i,j⟩,hi,hm⟩ := Finset.exists_min_image S (fun i => w i.1 - w i.2) hn
  refine ⟨i,j,(Finset.mem_filter.mp hi).2,fun r s hrs => ?_⟩
  by_contra he
  exact (not_le.mpr hrs) (hm (r,s) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))

/-- The infinitesimal consequence of centralizer smoothness needed for
rationality of an adapted flag. -/
def LiftCentral (G : Set (M k n)) (a : k →+* E) : Prop :=
  ∀ z : M E n, TangentAt G a 1 z → ∀ y : M E n, TangentAt G a 1 y → Commute y z →
    ∀ i j, (∀ g : M E n, pts G a g → Commute g z → g i j = 0) → y i j = 0

theorem Opt.Best.flag [Infinite k] (hb : Opt.Best h a x w c)
    (hw : co G w) (hc : 0 < c) (hs : Split G a w) (hl : LiftCentral G a)
    (hx : TangentAt G a 1 x) {u : M E n} (hu : Moves G a x w c u) :
    Flag G a x w c := by
  refine ⟨⟨u,hu⟩,fun _ _ ht hs' => hb.unique hw hc hs ht hs',?_⟩
  intro t ht y hy hn hh
  by_contra hne
  obtain ⟨i,j,hij,hle⟩ := minimum_weight w hne
  have hneg : w i < w j := lt_of_not_ge fun h' => hij (hn _ _ h')
  let z := piece w c (t*x*t⁻¹)
  have hz : TangentAt G a 1 z := (hx.conj h ht.1).piece h hw c
  have hcomm := leading_commute ht.2 hle (sub_neg.mpr hneg) hh
  have hkill (g : M E n) (hg : pts G a g) (he : Commute g z) : g i j = 0 := by
    refine hb.parabolic hw hc hs ht ht.2.tail hg ?_ i j (sub_neg.mpr hneg)
    change High w c (g*z*g⁻¹)
    rw [he.eq, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hg.1),Matrix.mul_one]
    exact ht.2.head
  have e := hl z hz _ (hy.piece h hw (w i-w j)) hcomm _ _ hkill
  exact hij (by simpa [piece] using e)

end WN

noncomputable section
namespace WC
open WY WN WG Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
    {w v : Fin n → ℤ} {u y : M k n} {d : ℕ}

theorem lie_at_order {F : M k[X] n} (hf : point G F) (hd : 0 < d)
    (he : F.map (jet k (d+1)) =
      ((WG.line y).map (expand k d)).map (jet k (d+1))) : lie G y := by
  intro f hz
  have hh := point_map hf (jet k (d+1)) f hz
  rw [he,← ev_map,← ev_map,jet_zero,X_pow_dvd_iff] at hh
  have hcoeff := hh (1*d) (by omega)
  rw [coeff_expand_mul hd] at hcoeff
  exact hcoeff

theorem curve_point [Infinite k] (h : GroupData G) (hv : co G v)
    (hu : u ∈ G) (hl : Lower v u) : point G (WN.curve v u) := by
  intro f hf
  apply Polynomial.funext
  intro c
  rw [eval_zero]
  change aeval c (ev (WN.curve v u) f) = 0
  have he : (WN.curve v u).map (aeval c) = scaled v u c := curve_eval v u c
  rw [ev_map,he]
  exact scaled_point h hv hl (rational_point hu) c f hf

theorem lower_block_one [Infinite k] (h : GroupData G) (hv : co G v)
    (hd : ∀ y, leviLie G w y → diag y) (hu : u ∈ G) (hl : Lower v u)
    (hb : block w u) : u = 1 := by
  by_contra hn
  obtain ⟨i,j,hij,hh⟩ := minimum_weight (-v) (sub_ne_zero.mpr hn)
  have hvij : v i < v j := lt_of_not_ge fun hle => hij (sub_eq_zero.mpr (hl i j hle))
  have hne : i ≠ j := fun he => hvij.ne (congrArg v he)
  let d := (v j - v i).toNat
  have hpos : 0 < d := by unfold d;omega
  let y : M k n := Matrix.of fun r s => if v s - v r = v j - v i then u r s else 0
  have hy : block w y := by
    intro r s he
    simp [y,hb _ _ he]
  have hlie : lie G y := by
    apply lie_at_order (curve_point h hv hu hl) hpos
    apply eq_jet.mpr
    intro r s l hlt
    simp only [WN.curve,WG.line,Matrix.of_apply,Matrix.map_apply,map_add,map_mul,
      expand_C,expand_X,y]
    by_cases hrs : r = s
    · subst s
      simp [hl r r le_rfl,(sub_pos.mpr hvij).ne]
    rw [Matrix.one_apply_ne hrs,map_zero,zero_add]
    by_cases he : v s - v r = v j - v i
    · rw [ite_eq_left he,he]
    rw [ite_eq_right he,map_zero,zero_mul,coeff_zero,coeff_C_mul_X_pow]
    by_cases hlow : v s - v r < v j - v i
    · have hzero := hh r s (by simp only [Pi.neg_apply];omega)
      rw [Matrix.sub_apply,Matrix.one_apply_ne hrs,sub_zero] at hzero
      simp [hzero]
    unfold d at hlt
    exact ite_eq_right (by omega)
  have hz := hd y ⟨hlie,hy⟩ i j hne
  simp only [y,Matrix.of_apply,ite_true] at hz
  exact hij (by rw [Matrix.sub_apply,Matrix.one_apply_ne hne,hz,sub_self])

end WC
end

noncomputable section
namespace WC
open WY WN WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
    {w v : Fin n → ℤ} {u z : M k n}

theorem lower_refine [Infinite k] (h : GroupData G) (hc : closed G)
    (hw : co G w) (hv : co G v) (hlt : ∀ i j, w i < w j → v i < v j)
    (hd : ∀ y, leviLie G w y → diag y) (hu : u ∈ G) (hl : Lower v u) :
    Lower w u := by
  have hh : High (-w) 0 u := by
    intro i j he
    simp only [Pi.neg_apply] at he
    exact hl.tri (hlt j i (by omega))
  have ht := ray_limit h hc (h.co_neg hw) hu hh
  have htl : Lower v (ray (-w) u 0) := by
    intro i j hij
    apply sub_eq_zero.mp
    rw [← Matrix.sub_apply,ray_entry hh,Matrix.sub_apply,hl _ _ hij,sub_self,ite_self]
  have hb : block w (ray (-w) u 0) := by
    intro i j he
    have hne : (-w) i ≠ (-w) j := fun e => he (neg_injective e)
    have hi : i ≠ j := fun e => he (congrArg w e)
    have eq := ray_entry hh i j
    rwa [Matrix.sub_apply,Matrix.one_apply_ne hi,sub_zero,ite_eq_right hne] at eq
  have he := lower_block_one h hv hd ht htl hb
  intro i j hij
  rcases hij.eq_or_lt with eq | hle
  · have e : (-w) i = (-w) j := congrArg Neg.neg eq.symm
    have hh' := ray_entry hh i j
    rw [he,sub_self,Matrix.zero_apply,ite_eq_left e,Matrix.sub_apply] at hh'
    exact sub_eq_zero.mp hh'.symm
  exact hl _ _ (hlt _ _ hle).le

theorem lower_conj_block (hz : IsUnit z) (hb : block w z) (hl : Lower w u) :
    Lower w (z⁻¹*u*z) := by
  have hh : High (-w) 0 z := by
    intro i j he
    exact hb i j (by simp only [Pi.neg_apply] at he;omega)
  have hu : High (-w) 1 (u-1) := negLower.mp (by rw [neg_neg];exact hl)
  have he := hu.conj (hh.inv hz) (Matrix.isUnit_nonsing_inv_iff.mpr hz)
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hz
  rw [Matrix.nonsing_inv_nonsing_inv _ hd,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
    Matrix.nonsing_inv_mul _ hd] at he
  simpa only [neg_neg] using negLower.mpr he

theorem lower_unrefine (hlt : ∀ i j, w i < w j → v i < v j) (hl : Lower w u) :
    Lower v u := by
  intro i j hij
  exact hl i j (le_of_not_gt (fun he => (not_lt.mpr hij) (hlt i j he)))

end WC
end

noncomputable section
namespace WC
open WY WN WG

variable {k : Type} [Field k] [Infinite k] {n : ℕ} {G : Set (M k n)}
    {v : Fin n → ℤ} {z : M k n}

theorem minor_of_lower (h : GroupData G) (hi : irred G) (hc : closed G)
    (hv : co G v) (hz : z ∈ G)
    (hconj : ∀ u ∈ G, Lower v u → Lower v (z⁻¹*u*z)) : minor v z ≠ 0 := by
  intro he
  have hp : ¬zero G (cellPoly v 1) := by
    intro hp
    have h0 := hp _ h.one
    rw [← ev_self,minor_ev,minor_one] at h0
    exact one_ne_zero h0
  let q := MvPolynomial.bind₁ (right z) (cellPoly v (1 : M k n))
  have heq (x : M k n) : MvPolynomial.eval (coords x) q = minor v (x*z) := by
    unfold q
    rw [← ev_self,right_eval,minor_ev]
    rfl
  have hq : zero G q := by
    apply irr_cut hi hp
    intro x hx
    have hm := hx.2
    rw [minor_ev] at hm
    obtain ⟨p,u,hp,hu,hph,hl,rfl⟩ := gauss h hc hv hx.1 (minor_ne.mp hm)
    have hzu : u*z = z*(z⁻¹*u*z) := by
      rw [← Matrix.mul_assoc z,Matrix.mul_nonsing_inv_cancel_left _ _ (h.det hz)]
    rw [heq,Matrix.mul_assoc,hph.minor_mul,hzu,minor_right (lower_high (hconj u hu hl)),
      he,zero_mul,mul_zero]
  have hzero := hq _ (h.group _ hz).2.1
  rw [heq,Matrix.nonsing_inv_mul _ (h.det hz),minor_one] at hzero
  exact one_ne_zero hzero

theorem regular_central (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) : RegularCentral G := by
  intro w hw hd z hz hb
  obtain ⟨v,hv,hlt⟩ := refine_order h hw
  have hu (u) (hug : u ∈ G) (hl : Lower v u) : Lower v (z⁻¹*u*z) := by
    have hlw := lower_refine h hc hw hv.1 hlt hd hug hl
    exact lower_unrefine hlt (lower_conj_block (h.group _ hz.1).1 hb hlw)
  have hz' := normal_hi_block h hv.1 hz (minor_of_lower h hi hc hv.1 hz.1 hu)
  apply (fixed_co_iff_diag ht hm hz.1).mp
  intro a ha i j hne
  exact hz' i j (fun e => hne (hv.2 i j e a ha))

end WC
end

end LiuWeyl
