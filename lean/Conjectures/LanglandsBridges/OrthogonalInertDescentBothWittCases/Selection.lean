import Mathlib.Tactic.Abel
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Frames
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Witt
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Averages
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Flags
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Modulus

/- 非平凡字符对双陪集的筛选和稳定子的交换关系。 -/

namespace LiuInert

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {y v : P k n}

def E (hn : 2 ≤ n) := e (pre (lastP hn))
def F (hn : 2 ≤ n) := f (pre (lastP hn))

theorem elev (hn : 2 ≤ n) : lev n (E hn) = n-1 := lev_pre _
theorem flev (hn : 2 ≤ n) : lev n (F hn) = n+1 := by
  rw [F,lev_pre_f];dsimp [lastP];omega

theorem mid_off (hy : mid y = y) {i : I n} (hi : lev n i ≠ n) : y i = 0 :=
  (IW.mid_eq y).mp hy i hi

theorem orth_off {i : I n} (hi : lev n i ≠ n) (hy : mid y = y) :
    pol y (std i) = 0 := by
  rw [IW.pol_eq,IW.polar_swap,← IW.pol_eq]
  rcases i with j|j|⟨⟩
  · change pol (Pi.single (e j) 1) y = _
    rw [epol]
    apply mid_off hy
    have h := IW.lev_axis n (e j)
    change lev n (e j) + lev n (f j) = _ at h
    change lev n (e j) ≠ n at hi
    omega
  · change pol (Pi.single (f j) 1) y = _
    rw [fpol]
    apply mid_off hy
    have h := IW.lev_axis n (e j)
    change lev n (e j) + lev n (f j) = _ at h
    change lev n (f j) ≠ n at hi
    omega
  exact (hi rfl).elim

def radMap (hn : 2 ≤ n) (y : P k n) : P k n →ₗ[k] P k n where
  toFun x := x + x (F hn) • y - (pol y x + x (F hn) * Q y) • std (E hn)
  map_add' x v := by
    simp only [Pi.add_apply,IW.pol_eq,map_add,add_mul,add_smul]
    abel
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,IW.pol_eq,map_smul,RingHom.id_apply,
      smul_sub,smul_add,smul_smul,mul_add,mul_assoc]

def rad (hn : 2 ≤ n) (y : P k n) : M k n :=
  Matrix.of fun i j => radMap hn y (std j) i

theorem rad_apply (hn : 2 ≤ n) (y x : P k n) :
    (rad hn y).mulVec x = x + x (F hn) • y - (pol y x + x (F hn)*Q y) • std (E hn) := by
  change (rad hn y).mulVec x = radMap hn y x
  rw [← expand_std x,Matrix.mulVec_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.mulVec_smul,map_smul]
  exact congrArg (x i • ·) (funext fun j => mul_std (rad hn y) j i)

theorem rad_entry (hn : 2 ≤ n) (y : P k n) (i j : I n) :
    rad hn y i j = std j i + std j (F hn)*y i -
      (pol y (std j) + std j (F hn)*Q y) * std (E hn) i := rfl

theorem rad_U (hn : 2 ≤ n) (hy : mid y=y) : IFreq.Minor.Upper (lev n) (rad hn y) := by
  intro j i h
  rw [rad_entry]
  have hv : std (k:=k) j (F hn) * y i = 0 := by
    by_cases hj : F hn = j
    · subst j;rw [mid_off hy (by rw [flev] at h;omega),mul_zero]
    rw [std_ap,ite_eq_right hj,zero_mul]
  rw [hv,add_zero]
  by_cases hi : i=E hn
  · subst i
    rw [elev] at h
    have hf : F hn ≠ j := by intro he;rw [← he,flev] at h;omega
    rw [orth_off (by omega) hy,std_ap j (F hn),ite_eq_right hf,zero_mul,zero_add,zero_mul,
      sub_zero,std_ap]
  rw [std_ap (E hn),ite_eq_right hi,mul_zero,sub_zero,std_ap]

theorem rad_tri (hn : 2 ≤ n) {p : I n → ℕ} (hp : Axis p n)
    (hy : Low p (p (F hn)) y) : (rad hn y).BlockTriangular p := by
  intro i j h
  rw [rad_entry]
  have he := hp (E hn)
  change p (E hn) + p (F hn) = 2*n at he
  have hv : std (k:=k) j (F hn) * y i = 0 := by
    by_cases hj : F hn = j
    · subst j;rw [hy i h,mul_zero]
    rw [std_ap,ite_eq_right hj,zero_mul]
  rw [hv,std_ap j i,ite_eq_right (by rintro rfl;omega),add_zero]
  by_cases hi : i=E hn
  · subst i
    have hz : std (k:=k) j (F hn)*Q y = 0 := by
      by_cases hj : F hn = j
      · subst j; rw [Q_low hp (by omega) hy,mul_zero]
      rw [std_ap,ite_eq_right hj,zero_mul]
    rw [hz,pol_low hp (by omega) hy (std_low p j),zero_add,zero_mul,sub_zero]
  rw [std_ap (E hn),ite_eq_right hi,mul_zero,sub_zero]

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {y v : P k n}

theorem frame_zero (hn : 2 ≤ n) (hy : mid y = y) : y (F hn) = 0 :=
  mid_off hy (by rw [flev];omega)

theorem epol_last (hn : 2 ≤ n) (x : P k n) : pol (std (E hn)) x = x (F hn) :=
  epol x _

theorem rad_f (hn : 2 ≤ n) (hy : mid y=y) (x : P k n) :
    (rad hn y).mulVec x (F hn) = x (F hn) := by
  rw [rad_apply,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,frame_zero hn hy,smul_zero,add_zero,Pi.smul_apply,std_ap,ite_eq_right (by simp [E,F,e,f]),smul_zero,sub_zero]

theorem minus_E (hn : 2 ≤ n) (c : k) (x : P k n) :
    Q (x-c • std (E hn)) = Q x - c * x (F hn) := by
  rw [sub_eq_add_neg,← neg_smul,Qsum,Qscalar,Qstd,ite_eq_right (by simp [E,e,z]),mul_zero,add_zero,IW.pol_eq,IW.polar_swap,map_smul,LinearMap.smul_apply,← IW.pol_eq,epol_last,
    smul_eq_mul,neg_mul,sub_eq_add_neg]

theorem rad_q (hn : 2 ≤ n) (hy : mid y=y) (x : P k n) : Q ((rad hn y).mulVec x) = Q x := by
  rw [rad_apply,minus_E,Qsum,Qscalar,Pi.add_apply,Pi.smul_apply,frame_zero hn hy,smul_zero,add_zero,
    IW.pol_eq,IW.polar_swap,map_smul,LinearMap.smul_apply,← IW.pol_eq,smul_eq_mul]
  ring

theorem rad_prod (hn : 2 ≤ n) (hy : mid y=y) (hv : mid v=v) :
    rad hn (y+v) = rad hn y * rad hn v := by
  apply Matrix.mulVec_injective
  funext x
  have h (a : k) : pol y (x + x (F hn) • v - a • std (E hn)) =
      pol y x + x (F hn) * pol y v := by
    rw [IW.pol_eq,map_sub,map_add,map_smul,map_smul,← IW.pol_eq,← IW.pol_eq,← IW.pol_eq,
      orth_off (by rw [elev];omega) hy,smul_zero,sub_zero,smul_eq_mul]
  rw [← Matrix.mulVec_mulVec,rad_apply,rad_apply hn y,rad_f hn hv,rad_apply,h,
    Qsum,IW.pol_eq,map_add,LinearMap.add_apply,← IW.pol_eq,← IW.pol_eq]
  simp only [mul_add,smul_add,add_smul]
  abel

theorem rad_zero (hn : 2 ≤ n) : rad (k:=k) hn 0 = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [rad_apply,Matrix.one_mulVec]
  simp [IW.pol_eq,Q]

def pushN (hn : 2 ≤ n) (hg : model g) (hy : mid y=y) : G :=
  ((hg _).mpr ⟨(rad_U hn hy).det,rad_q hn hy⟩).choose

theorem gpushN (hn : 2 ≤ n) (hg : model g) (hy : mid y=y) : g (pushN hn hg hy) = rad hn y :=
  ((hg _).mpr ⟨(rad_U hn hy).det,rad_q hn hy⟩).choose_spec

theorem pushN_mem (hn : 2 ≤ n) (hg : model g) (hy : mid y=y) : U g (pushN hn hg hy) := by
  intro i j h
  rw [gpushN]
  exact rad_U hn hy j i h

theorem pushN_tri (hn : 2 ≤ n) (hg : model g) (hy : mid y=y) {p : I n → ℕ}
    (hp : Axis p n) (hl : Low p (p (F hn)) y) :
    (g (pushN hn hg hy)).BlockTriangular p := by
  rw [gpushN];exact rad_tri hn hp hl

theorem pushN_e (hn : 2 ≤ n) (hg : model g) (hy : mid y=y) (i : Fin n) :
    (g (pushN hn hg hy)).mulVec (std (e (pre i))) = std (e (pre i)) := by
  rw [gpushN,rad_apply,orth_off (by rw [lev_pre];exact i.isLt.ne) hy,std_ap,
    ite_eq_right (by simp [e,f,F]),zero_smul,add_zero,zero_mul,zero_add,zero_smul,sub_zero]

theorem pushN_F (hn : 2 ≤ n) (hg : model g) (hy : mid y=y) :
    (g (pushN hn hg hy)).mulVec (std (F hn)) =
      std (F hn) + y - Q y • std (E hn) := by
  rw [gpushN,rad_apply,orth_off (by rw [flev];omega) hy,std_ap,ite_eq_left rfl,
    one_smul,one_mul,zero_add]

end Inert
end

noncomputable section
namespace Inert
open IW

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a u : G} {y : P k n}

def ea (i : Fin (n-1)) := e (pre (skip i))
def eb (i : Fin (n-1)) := e (pre (nextP i))

theorem ea_lev (i : Fin (n-1)) : lev n (ea i) = i.val := lev_pre _
theorem eb_lev (i : Fin (n-1)) : lev n (eb i) = i.val+1 := lev_pre _
theorem ea_ne (i : Fin (n-1)) : lev n (ea i) ≠ n := by rw [ea_lev];omega
theorem eb_ne (i : Fin (n-1)) : lev n (eb i) ≠ n := by rw [eb_lev];omega
theorem F_ne (hn : 2 ≤ n) : lev n (F hn) ≠ n := by rw [flev];omega
theorem E_ne (hn : 2 ≤ n) : lev n (E hn) ≠ n := by rw [elev];omega

theorem mid_smul (b : k) (x : P k n) : mid (b • x) = b • mid x := by
  funext i;by_cases he : grade n n i = n <;> simp [mid,he]

theorem mid_std {l : I n} (h : lev n l = n) : mid (std (k:=k) l) = std l := by
  apply (IW.mid_eq _).mpr
  intro j hj
  rw [std_ap,ite_eq_right (by rintro rfl; exact hj h)]

theorem mid_out {l : I n} (h : lev n l ≠ n) : mid (std (k:=k) l) = 0 := by
  funext j
  by_cases hl : j=l
  · subst j;exact ite_eq_right h
  simp [mid,std_ap,hl]

theorem diag_mid_map (ha : Diag g a) (x : P k n) :
    mid ((g a).mulVec x) = (g a).mulVec (mid x) := by
  funext i
  by_cases hi : lev n i = n
  · rw [show mid ((g a).mulVec x) i = (g a).mulVec x i from ite_eq_left hi]
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : lev n j = n
    · rw [show mid x j = x j from ite_eq_left hj]
    rw [ha i j (fun h => hj (h.symm.trans hi)),zero_mul,zero_mul]
  rw [ha.row hi,show mid x i = 0 from ite_eq_right hi,mul_zero]
  exact ite_eq_right hi

theorem diag_conj_col (ha : Diag g a) {i : I n} (hi : lev n i ≠ n) (u : G) :
    (g (a⁻¹*u*a)).mulVec (std i) =
      g a i i • (g a⁻¹).mulVec ((g u).mulVec (std i)) := by
  rw [map_mul,← Matrix.mulVec_mulVec,ha.col hi,Matrix.mulVec_smul,map_mul,← Matrix.mulVec_mulVec]

def lastRow (hn : 2 ≤ n) (g : G →* M k n) (u : G) := mid ((g u).mulVec (std (F hn)))

theorem freq (hn : 2 ≤ n) (hg : model g) (ha : Diag g a)
    (ψ : k → ℂ) (L : P k n →ₗ[k] k) (c : A k n) (u : G) :
    ζ hn g ψ L c (a⁻¹*u*a) = ψ ((∑ i : Fin (n-1),
      c i * (g a (eb i) (eb i) * (g a⁻¹ (ea i) (ea i) * g u (ea i) (eb i)))) +
      g a (F hn) (F hn) * L ((g a⁻¹).mulVec (lastRow hn g u))) := by
  have h : ζ hn g ψ L c (a⁻¹*u*a) = ψ ((∑ i : Fin (n-1),
      c i * g (a⁻¹*u*a) (ea i) (eb i)) + L (lastRow hn g (a⁻¹*u*a))) := by
    unfold lastRow std
    rw [Matrix.mulVec_single_one]
    rfl
  rw [h,lastRow,diag_conj_col ha (F_ne hn),mid_smul,diag_mid_map (ha.inv hg),
    map_smul,smul_eq_mul]
  apply congrArg ψ
  apply congrArg (· + _)
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_std (g (a⁻¹*u*a)),diag_conj_col ha (eb_ne i),Pi.smul_apply,smul_eq_mul,
    (ha.inv hg).row (ea_ne i),mul_std]

theorem push_last (hn : 2 ≤ n) (hg : model g) (hy : mid y=y) :
    lastRow hn g (pushN hn hg hy) = y := by
  rw [lastRow,pushN_F,IW.mid_sub,IW.mid_add,mid_smul,mid_out (F_ne hn),mid_out (E_ne hn),hy,
    zero_add,smul_zero,sub_zero]

theorem push_char (hn : 2 ≤ n) (hg : model g) (ha : Diag g a)
    (ψ : k → ℂ) (L : P k n →ₗ[k] k) (c : A k n) (hy : mid y=y) :
    ζ hn g ψ L c (a⁻¹*pushN hn hg hy*a) =
      ψ (g a (F hn) (F hn) * L ((g a⁻¹).mulVec y)) := by
  have he (i : Fin (n-1)) : g (pushN hn hg hy) (ea i) (eb i) = 0 := by
    have h : ea i ≠ eb i := by
      intro h
      have := congrArg (lev n) h
      rw [ea_lev,eb_lev] at this
      omega
    rw [← mul_std (g (pushN hn hg hy)),eb,pushN_e,std_ap]
    exact ite_eq_right h
  simp only [freq hn hg ha,push_last,he,mul_zero,Finset.sum_const_zero,zero_add]

end Inert
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n m : ℕ}
    {p : I n → ℕ} {g : G →* M k n} {a b : G} {A : M k n}

def blocks (p : I n → ℕ) (A : M k n) : M k n :=
  Matrix.of fun i j => if p i = p j then A i j else 0

theorem blocks_eq {i j : I n} (h : p i = p j) : blocks p A i j = A i j := ite_eq_left h

theorem blocks_zero {i j : I n} (h : p i ≠ p j) : blocks p A i j = 0 := ite_eq_right h

theorem blocks_one (p : I n → ℕ) : blocks p (1 : M k n) = 1 := by
  ext i j
  by_cases h : p i = p j
  · exact blocks_eq h
  rw [blocks_zero h,Matrix.one_apply,ite_eq_right (fun e => h (congrArg p e))]

theorem blocks_det (ha : A.BlockTriangular p) : (blocks p A).det = A.det := by
  have hb : (blocks p A).BlockTriangular p := fun _ _ h => blocks_zero h.ne'
  rw [hb.det,ha.det]
  apply Finset.prod_congr rfl
  intro d _
  apply congrArg Matrix.det
  ext i j
  exact blocks_eq (i.property.trans j.property.symm)

theorem blocks_half (hp : Axis p m) (ha : A.BlockTriangular p) (i j : I n) :
    half ((blocks p A).mulVec (std i)) ((blocks p A).mulVec (std j)) =
      if p i + p j = 2*m then half (A.mulVec (std i)) (A.mulVec (std j)) else 0 := by
  have h (r : I n) :
      blocks p A r i * blocks p A (bar r) j =
        if p i + p j = 2*m then A r i * A (bar r) j else 0 := by
    have := hp r
    by_cases he : p i + p j = 2*m
    · rw [ite_eq_left he]
      by_cases e : p r = p i
      · rw [blocks_eq e,blocks_eq (show p (bar r) = p j by omega)]
      rw [blocks_zero e,zero_mul]
      rcases lt_or_gt_of_ne e with he'|he'
      · rw [ha (show p j < p (bar r) by omega),mul_zero]
      rw [ha he',zero_mul]
    rw [ite_eq_right he]
    by_cases e : p r = p i
    · rw [blocks_zero (show p (bar r) ≠ p j by omega),mul_zero]
    rw [blocks_zero e,zero_mul]
  change (∑ t : J n, (blocks p A).mulVec (std i) (e t) * (blocks p A).mulVec (std j) (f t)) +
    (blocks p A).mulVec (std i) z * (blocks p A).mulVec (std j) z =
    if p i + p j = 2*m then
      (∑ t : J n, A.mulVec (std i) (e t) * A.mulVec (std j) (f t)) +
        A.mulVec (std i) z * A.mulVec (std j) z else 0
  simp only [mul_std]
  have h1 (t : J n) : blocks p A (e t) i * blocks p A (f t) j =
      if p i + p j = 2*m then A (e t) i * A (f t) j else 0 := h (e t)
  have h2 : blocks p A z i * blocks p A z j =
      if p i + p j = 2*m then A z i * A z j else 0 := h z
  by_cases he : p i + p j = 2*m <;> simp [h1,h2,he]

theorem blocks_Q (hp : Axis p m) (ha : A.BlockTriangular p) (i : I n) :
    Q ((blocks p A).mulVec (std i)) =
      if p i + p i = 2*m then Q (A.mulVec (std i)) else 0 := by
  rw [← half_diag,blocks_half hp ha,half_diag]

theorem blocks_pol (hp : Axis p m) (ha : A.BlockTriangular p) (i j : I n) :
    pol ((blocks p A).mulVec (std i)) ((blocks p A).mulVec (std j)) =
      if p i + p j = 2*m then pol (A.mulVec (std i)) (A.mulVec (std j)) else 0 := by
  rw [pol_eq,pol_eq,polar_apply,polar_apply,blocks_half hp ha,blocks_half hp ha]
  rw [add_comm (p j) (p i)]
  split <;> simp

theorem blocks_lift (hg : model g) (hp : Axis p m) (ha : (g a).BlockTriangular p) :
    ∃ b, g b = blocks p (g a) := by
  apply (hg _).mpr
  refine ⟨(blocks_det ha).trans (md hg a),gram _ ?_ ?_⟩
  · intro i
    have h := blocks_Q hp (A:=(1 : M k n)) Matrix.blockTriangular_one i
    rw [blocks_one,Matrix.one_mulVec] at h
    rw [blocks_Q hp ha,mq hg]
    exact h.symm
  intro i j
  have h := blocks_pol hp (A:=(1 : M k n)) Matrix.blockTriangular_one i j
  rw [blocks_one,Matrix.one_mulVec,Matrix.one_mulVec] at h
  rw [blocks_pol hp ha,ppol hg]
  exact h.symm

theorem factor_lev (hg : model g) (ha : (g a).BlockTriangular (lev n)) :
    ∃ b u, Diag g b ∧ U g u ∧ a=b*u := by
  obtain ⟨b,hb⟩ := blocks_lift hg (lev_axis n) ha
  have hd : Diag g b := fun i j h => by rw [hb,blocks_zero h]
  refine ⟨b,b⁻¹*a,hd,?_,(mul_inv_cancel_left b a).symm⟩
  intro i j hij
  change lev n j ≤ lev n i at hij
  have he : (g b⁻¹ * g a) i j = (g b⁻¹ * g b) i j := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro l _
    by_cases h : lev n i = lev n l
    · rw [hb]
      rcases lt_or_eq_of_le (hij.trans_eq h) with h'|h'
      · rw [ha h',blocks_zero h'.ne']
      rw [blocks_eq h'.symm]
    rw [hd.inv hg i l h,zero_mul,zero_mul]
  rw [map_mul,he,← map_mul,inv_mul_cancel,map_one,Matrix.one_apply]

end IW
end

noncomputable section
namespace Inert
open IW

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a b c r u : G} {ord : k → ℤ} {π : k}
    {hn : 2 ≤ n} {α : J n → ℂ} {X : Submodule ℂ (G → ℂ)}
    {s : Scale k q ord π} {ξ : G → ℂ}

def Live (g : G →* M k n) (s : Scale k q ord π) (ξ : G → ℂ)
    (X : Submodule ℂ (G → ℂ)) (b : G) :=
  ∀ m : ℕ, ∃ x : ↥X, x.val b ≠ 0 ∧ ∀ a ∈ IT.stage g s m, ∀ y, x.val (y*a) = ξ a*x.val y

theorem live_of_average (R : ℕ → (↥X →ₗ[ℂ] ↥X))
    (hr : ∀ m, IT.Average ξ X (IT.stage g s m) (R m)) (x : ↥X)
    {N : ℕ} (hx : ∀ m ≥ N, (R m x).val b ≠ 0) : Live g s ξ X b := by
  intro m
  exact ⟨R (max N m) x,hx _ (le_max_left _ _),fun a ha =>
    (hr _).eigen x a (IT.stage_mono g s (le_max_right N m) ha)⟩

theorem Live.left (hc : Covariant g ord q hn α X) (hl : Live g s ξ X (a*b))
    (ha : Par g a) : Live g s ξ X b := by
  intro m
  obtain ⟨x,hx,he⟩ := hl m
  exact ⟨x,hc.nonzero x a ha b hx,he⟩

theorem Live.right (hl : Live g s ξ X (b*u)) (hu : U g u) : Live g s ξ X b := by
  obtain ⟨j,hj⟩ := (IT.stage_cover g s u).mp hu
  intro m
  obtain ⟨x,hx,he⟩ := hl (max j m)
  refine ⟨x,?_,fun a ha => he _ (IT.stage_mono g s (le_max_right j m) ha)⟩
  intro h
  apply hx
  rw [he _ (IT.stage_mono g s (le_max_left j m) hj),h,mul_zero]

def Pass (g : G →* M k n) (ξ : G → ℂ) (p : I n → ℕ) (a : G) :=
  ∀ u : G, U g u → (g u).BlockTriangular p → ξ (a⁻¹*u*a) = 1

theorem Live.test (hg : model g) (hc : Covariant g ord q hn α X)
    {w : Equiv.Perm (I n)} (hr : MonoRep g w r)
    (ha : Diag g a) (hl : Live g s ξ X (r*a)) : Pass g ξ (level n ∘ w) a := by
  intro u hu hP
  have ht := normalize_U hg (ha.inv hg).tri hu
  rw [inv_inv] at ht
  obtain ⟨j,hj⟩ := (IT.stage_cover g s _).mp ht
  obtain ⟨x,hx,hx'⟩ := hl j
  apply mul_right_cancel₀ hx
  rw [one_mul,← hx' _ hj,← mul_assoc,← mul_assoc,mul_inv_cancel_right,
    hr.invariant s hc x hu hP]

theorem Live.reduce (hg : model g) (hc : Covariant g ord q hn α X)
    (hl : Live g s ξ X b) :
    ∃ (w : Equiv.Perm (I n)) (r l a u : G),
      Signed w ∧ MonoRep g w r ∧ Par g l ∧ Diag g a ∧ U g u ∧
      b = l*(r*a)*u ∧ Live g s ξ X (r*a) ∧ Pass g ξ (level n ∘ w) a := by
  obtain ⟨w,r,l,c,hw,hr,hb,ht,rfl⟩ := bruhat hg b
  obtain ⟨a,u,ha,hu,rfl⟩ := IW.factor_lev hg (b_lev ht)
  have h : Live g s ξ X (r*a) := by
    rw [← mul_assoc, mul_assoc l] at hl
    exact (hl.right hu).left hc (bpar hb)
  exact ⟨w,r,l,a,u,hw,hr,bpar hb,ha,hu,by simp only [mul_assoc],h,h.test hg hc hr ha⟩

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a : G} {p : I n → ℕ} {ψ : k → ℂ} {L : P k n →ₗ[k] k}
    {c : A k n}

theorem ij_ne (i : Fin (n-1)) : pre (skip i) ≠ pre (nextP i) := by
  intro h
  have := congrArg Fin.val h
  change i.val = i.val+1 at this
  omega

def simpleU (hg : model g) (i : Fin (n-1)) (t : k) := she hg (ij_ne i) t

theorem simple_off (hg : model g) (i : Fin (n-1)) (t : k) (l j : I n)
    (h1 : l=ea i → j≠eb i) (h2 : l=bar (eb i) → j≠bar (ea i)) :
    g (simpleU hg i t) l j = std j l := by
  rw [simpleU,gshe,← mul_std (step _ _ _)]
  rcases l with r|r|⟨⟩
  · change (step _ _ _).mulVec _ (e r) = std j (e r)
    rw [step_e]
    split
    next he =>
      subst r
      rw [std_ap _ (e (pre (nextP i))),ite_eq_right (show e (pre (nextP i)) ≠ j from Ne.symm (h1 rfl)),mul_zero,add_zero]
    rw [add_zero]
  · change (step _ _ _).mulVec _ (f r) = std j (f r)
    rw [step_f]
    split
    next he =>
      subst r
      rw [std_ap _ (f (pre (skip i))),ite_eq_right (show f (pre (skip i)) ≠ j from Ne.symm (h2 rfl)),mul_zero,add_zero]
    rw [add_zero]
  exact step_z _ _

theorem simple_mem (hg : model g) (i : Fin (n-1)) (t : k) : U g (simpleU hg i t) := by
  intro l j h
  change lev n j ≤ lev n l at h
  rw [simple_off hg i t l j _ _,std_ap]
  · rintro rfl rfl
    rw [ea_lev,eb_lev] at h
    omega
  rintro rfl rfl
  have h1 := IW.lev_axis n (ea i)
  have h2 := IW.lev_axis n (eb i)
  rw [ea_lev] at h1
  rw [eb_lev] at h2
  omega

theorem simple_tri (hg : model g) (hp : Axis p n) (i : Fin (n-1)) (t : k)
    (hij : p (ea i) ≤ p (eb i)) : (g (simpleU hg i t)).BlockTriangular p := by
  intro l j h
  rw [simple_off hg i t l j _ _,std_ap,ite_eq_right (by rintro rfl;omega)]
  · rintro rfl rfl;omega
  rintro rfl rfl;have := hp (ea i);have := hp (eb i);omega

theorem simple_last (hn : 2 ≤ n) (hg : model g) (i : Fin (n-1)) (t : k) :
    lastRow hn g (simpleU hg i t) = 0 := by
  funext l
  by_cases hl : lev n l=n
  · have h1 : l ≠ ea i := fun h => ea_ne i (h ▸ hl)
    have h2 : l ≠ bar (eb i) := by
      rintro rfl; have hx := IW.lev_axis n (eb i)
      rw [eb_lev] at hx
      omega
    have h3 : l ≠ F hn := fun h => F_ne hn (h ▸ hl)
    change mid ((g (simpleU hg i t)).mulVec (std (F hn))) l = 0
    rw [mid,ite_eq_left hl,mul_std,simple_off hg i t _ _ (fun h => (h1 h).elim)
      (fun h => (h2 h).elim),std_ap,ite_eq_right h3]
  exact ite_eq_right hl

theorem simple_entry (hg : model g) (i j : Fin (n-1)) (t : k) :
    g (simpleU hg i t) (ea j) (eb j) = if j=i then t else 0 := by
  rw [simpleU,gshe,ea,eb,← mul_std (step _ _ _),step_e]
  have eq : pre (skip j) = pre (skip i) ↔ j=i :=
    ⟨fun h => Fin.ext (congrArg (fun l : J n => l.val) h),fun h => congrArg _ (congrArg _ h)⟩
  by_cases h : j=i
  · subst j;simp [std_ap,e,ij_ne]
  simp [std_ap,e,ij_ne,h,eq]

theorem pass_descends (hn : 2 ≤ n) (hg : model g) (ha : IW.Diag g a)
    (hne : ∃ x, ψ x ≠ 1) (hc : ∀ i, c i ≠ 0) (hp : Axis p n)
    (ht : Pass g (ζ hn g ψ L c) p a) (i : Fin (n-1)) : p (eb i) < p (ea i) := by
  by_contra! h
  obtain ⟨x,hx⟩ := hne
  let d := c i * (g a (eb i) (eb i) * g a⁻¹ (ea i) (ea i))
  have hd : d ≠ 0 := mul_ne_zero (hc i) (mul_ne_zero (ha.diag_ne (eb_ne i))
    ((ha.inv hg).diag_ne (ea_ne i)))
  have he := ht _ (simple_mem hg i (x/d)) (simple_tri hg hp i _ h)
  rw [freq hn hg ha,simple_last,Matrix.mulVec_zero,map_zero,mul_zero,add_zero,
    Finset.sum_eq_single i] at he
  · rw [simple_entry,ite_eq_left rfl,← mul_assoc (g a _ _),← mul_assoc,
      mul_div_cancel₀ x hd] at he
    exact hx he
  · intro j _ hj
    rw [simple_entry,ite_eq_right hj,mul_zero,mul_zero,mul_zero]
  simp

end Inert
end

noncomputable section
namespace Inert
variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a b r : G} {p : I n → ℕ} {ψ : k → ℂ} {L : P k n →ₗ[k] k}
    {c : A k n} {ord : k → ℤ} {π : k} {s : Scale k q ord π}
    {α : J n → ℂ} {X : Submodule ℂ (G → ℂ)}

theorem pass_middle (hn : 2 ≤ n) (hg : model g) (ha : IW.Diag g a)
    (hne : ∃ x, ψ x ≠ 1) (hp : Axis p n) (ht : Pass g (ζ hn g ψ L c) p a)
    (i : I n) (hi : lev n i=n) (hl : p i ≤ p (F hn)) :
    L ((g a⁻¹).mulVec (std i)) = 0 := by
  by_contra h
  obtain ⟨x,hx⟩ := hne
  let d := g a (F hn) (F hn) * L ((g a⁻¹).mulVec (std i))
  have hd : d ≠ 0 := mul_ne_zero (ha.diag_ne (F_ne hn)) h
  let y := (x/d) • (std i : P k n)
  have hy : mid y=y := by unfold y; rw [mid_smul,mid_std hi]
  have hb : Low p (p (F hn)) y := by
    intro j hj
    rw [show y=(x/d) • (std i : P k n) from rfl,Pi.smul_apply,std_low p i j (hl.trans_lt hj),
      smul_zero]
  have he := ht _ (pushN_mem hn hg hy) (pushN_tri hn hg hy hp hb)
  rw [push_char hn hg ha ψ L c hy] at he
  dsimp only [y] at he
  rw [Matrix.mulVec_smul,map_smul,smul_eq_mul,mul_left_comm,div_mul_cancel₀ x hd] at he
  exact hx he

theorem decreasing_rigid (hn : 2 ≤ n) (u : Fin n → ℕ) (hb : ∀i, u i ≤ 2*n)
    (hl : n < u (lastP hn)) (hd : ∀ i : Fin (n-1), u (nextP i) < u (skip i)) :
    ∀ i, u i = 2*n-i.val := by
  have hstep (j : ℕ) (hj : j<n) : ∀ i : Fin n, i.val ≤ j → u ⟨j,hj⟩ + j ≤ u i + i.val := by
    induction j with
    | zero =>
      intro i hi
      have he : i=⟨0,hj⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
      subst i;exact le_rfl
    | succ j ih =>
      intro i hi
      by_cases he : i.val=j+1
      · have he' : i=⟨j+1,hj⟩ := Fin.ext he
        subst i;exact le_rfl
      have hq := ih (by omega) i (by omega)
      have hv : u ⟨j+1,hj⟩ < u ⟨j,by omega⟩ := hd ⟨j,by omega⟩
      omega
  intro i
  have h0 := hstep i.val i.isLt ⟨0,by omega⟩ (Nat.zero_le _)
  have he := hstep (n-1) (by omega) i (by omega)
  have ht := hb ⟨0,by omega⟩
  change n < u ⟨n-1,by omega⟩ at hl
  change u i + i.val ≤ u ⟨0,by omega⟩ + 0 at h0
  omega

theorem pass_first (hn : 2 ≤ n) (hg : model g) (ha : IW.Diag g a)
    (hne : ∃ x, ψ x ≠ 1) (hc : ∀ i, c i ≠ 0)
    (hL : ∃ x, mid x=x ∧ L x ≠ 0)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hp : Axis p n) (ht : Pass g (ζ hn g ψ L c) p a) :
    ∀ i : Fin n, p (e (pre i)) = 2*n-i.val := by
  apply decreasing_rigid hn (fun i => p (e (pre i))) ?_ ?_
    (fun i => pass_descends hn hg ha hne hc hp ht i)
  · intro i;have := hp (e (pre i));omega
  change n < p (E hn)
  obtain ⟨j,hj,hj',he⟩ := IW.covector hg hL hZ (ha.inv hg) hp
  by_contra! hh
  have hh' : p (E hn)+p (F hn)=2*n := hp (E hn)
  exact he (pass_middle hn hg ha hne hp ht _ hj (by omega))

def Admissible (g : G →* M k n) (L : P k n →ₗ[k] k) (a : G) :=
  IW.Diag g a ∧ ∀ i : Fin (n-1), L (IW.frame g a i) = 0

theorem Live.selected (hn : 2 ≤ n) (hg : model g) (hr : MonoRep g (wStd hn) r)
    (hcov : Covariant g ord q hn α X)
    (hne : ∃ x, ψ x ≠ 1) (hc : ∀ i, c i ≠ 0)
    (hL : ∃ x, mid x=x ∧ L x ≠ 0)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hl : Live g s (ζ hn g ψ L c) X b) :
    ∃ l ∈ parSub hg, ∃ a : G, Admissible g L a ∧ ∃ u ∈ IT.unip g, b=l*(r*a)*u := by
  obtain ⟨w,v,l,a,u,hw,hv,hp,ha,hu,he,hva,hpass⟩ := hl.reduce hg hcov
  have hh := pass_first hn hg ha hne hc hL hZ ((level_axis n).comp hw) hpass
  obtain ⟨p,d,hp',hd,rfl⟩ := IW.align hn hg hw hv hr hh
  have hd' := hd.mul ha
  simp only [mul_assoc] at hva
  have hat := (hva.left hcov hp').test hg hcov hr hd'
  rw [level_w hn] at hat
  refine ⟨l*p,tri_mul hp hp',d*a,⟨hd',?_⟩,u,hu,by simp only [he,mul_assoc]⟩
  intro i
  apply pass_middle hn hg hd' hne (tau_axis n) hat _ (lev_tail i)
  rw [tau_tail,F,tau_pre_f]
  dsimp [lastP];omega

end Inert
end

noncomputable section
namespace IW
open Inert

variable {k : Type} [Field k] {n : ℕ}

def last (hn : 2 ≤ n) : J n := ⟨2*n-1,by omega⟩
def lead (hn : 2 ≤ n) (i : Fin (n-1)) : J n := ⟨n+i.val,by omega⟩

theorem lead_inj (hn : 2 ≤ n) : Function.Injective (lead hn) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem lead_ne (hn : 2 ≤ n) (i : Fin (n-1)) : lead hn i ≠ last hn := by
  intro he
  have e := congrArg Fin.val he
  simp only [lead,last] at e
  omega

theorem lead_or_last (hn : 2 ≤ n) (j : J n) (hj : n ≤ j.val) :
    j = last hn ∨ ∃ i, j = lead hn i := by
  by_cases h : j.val = 2*n-1
  · exact Or.inl (Fin.ext h)
  exact Or.inr ⟨⟨j.val-n,by omega⟩,Fin.ext (by simp only [lead];omega)⟩

def tail (hn : 2 ≤ n) (x : Vec k 3) : P k n :=
  x 0 • Pi.single (e (last hn)) 1 + x 1 • Pi.single (f (last hn)) 1 +
    x 2 • Pi.single z 1

def front (hn : 2 ≤ n) : A k n →ₗ[k] P k n :=
  Fintype.linearCombination k (fun i => Pi.single (e (lead hn i)) 1)

theorem front_e (hn : 2 ≤ n) (u : A k n) (j : Fin (n-1)) :
    front hn u (e (lead hn j)) = u j := by
  simp [front,Fintype.linearCombination_apply,Finset.sum_apply,e,Pi.single_apply,
    (lead_inj hn).eq_iff]

theorem front_e_zero (hn : 2 ≤ n) (u : A k n) (j : J n)
    (hj : ∀ i, j ≠ lead hn i) : front hn u (e j) = 0 := by
  simp [front,Fintype.linearCombination_apply,Finset.sum_apply,e,hj]

theorem front_f (hn : 2 ≤ n) (u : A k n) (j : J n) : front hn u (f j) = 0 := by
  simp [front,Fintype.linearCombination_apply,Finset.sum_apply,e,f]

theorem front_z (hn : 2 ≤ n) (u : A k n) : front hn u z = 0 := by
  simp [front,Fintype.linearCombination_apply,Finset.sum_apply,e,z]

theorem front_injective (hn : 2 ≤ n) :
    Function.Injective (front (k:=k) hn) := by
  intro x y he
  funext i
  rw [← front_e hn x i,← front_e hn y i,he]

theorem front_Q (hn : 2 ≤ n) (u : A k n) : Q (front hn u) = 0 := by
  simp [Q,front_f,front_z]

theorem front_pol (hn : 2 ≤ n) (x : P k n) (i : Fin (n-1)) :
    polar half x (front hn (Pi.single i 1)) = x (f (lead hn i)) := by
  rw [front,Fintype.linearCombination_apply_single,one_smul]
  simp [polar_apply,half,e,f,z,Pi.single_apply]

theorem front_mem (hn : 2 ≤ n) {L : P k n →ₗ[k] k}
    (hE : ∀ i : J n, n ≤ i.val → i.val + 1 < 2*n → L (Pi.single (e i) 1) = 0)
    (x : A k n) : front hn x ∈ space L := by
  rw [front,Fintype.linearCombination_apply]
  refine Submodule.sum_mem _ fun i _ => (space L).smul_mem _ ?_
  have hg : grade n n (e (lead hn i)) = n := by
    simp [grade,e,lead]
  refine ⟨(mid_eq _).mpr ?_,hE _ (by simp [lead]) (by simp only [lead];omega)⟩
  intro j hj
  have hne : j ≠ e (lead hn i) := fun h => hj (h.symm ▸ hg)
  exact Pi.single_eq_of_ne hne _

theorem tail_decompose (hn : 2 ≤ n) {x : P k n} (hx : mid x = x)
    (hf : ∀ v, polar half x (front hn v) = 0) :
    ∃ u t, x = front hn u + tail hn t := by
  let u : A k n := fun i => x (e (lead hn i))
  let t : Vec k 3 := ![x (e (last hn)),x (f (last hn)),x z]
  refine ⟨u,t,?_⟩
  funext j
  rcases j with j | j | j
  · change x (e j) = front hn u (e j) + tail hn t (e j)
    by_cases hj : n ≤ j.val
    · rcases lead_or_last hn j hj with rfl | ⟨i,rfl⟩
      · rw [front_e_zero hn _ _ (fun i => (lead_ne hn i).symm)]
        simp [tail,t,e,f,z]
      rw [front_e]
      simp [u,tail,e,f,z,lead_ne]
    have he : j ≠ last hn := fun h => by subst j;simp only [last] at hj;omega
    have hi : ∀ i, j ≠ lead hn i := fun i h => by subst j;simp only [lead] at hj;omega
    rw [(mid_eq _).mp hx (e j) (by simp [grade,e,hj]),front_e_zero hn _ _ hi]
    simp [tail,e,f,z,he]
  · change x (f j) = front hn u (f j) + tail hn t (f j)
    rw [front_f,zero_add]
    by_cases hj : n ≤ j.val
    · rcases lead_or_last hn j hj with rfl | ⟨i,rfl⟩
      · simp [tail,t,e,f,z]
      have he := hf (Pi.single i 1)
      rw [front_pol] at he
      rw [he]
      simp [tail,e,f,z,lead_ne]
    have he : j ≠ last hn := fun h => by subst j;simp only [last] at hj;omega
    rw [(mid_eq _).mp hx (f j) (by simp only [grade,f,Sum.elim_inr,Sum.elim_inl];omega)]
    simp [tail,e,f,z,he]
  cases j
  change x z = front hn u z + tail hn t z
  rw [front_z]
  simp [tail,t,e,f,z]

end IW
end

noncomputable section
namespace IFreq
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {u : G}

namespace Cells

theorem row_zero (hn : 2 ≤ n) (hg : model g) (hu : u ∈ Szero hg)
    {l : I n} (hl : ∀ j, l ≠ e (tail j)) :
    lastRow hn g u l = 0 := by
  rw [lastRow,mid,mul_std]
  split
  · next h =>
    have hs : ¬slot l (F hn) := by
      rintro ⟨t,⟨he,_⟩|⟨_,hf⟩⟩
      · exact hl _ he
      exact pre_tail_ne _ _ (Sum.inl.inj (Sum.inr.inj hf))
    have hn' : l ≠ F hn := by
      rintro rfl
      exact F_ne hn h
    rw [rigid hn hg hu _ _ hs,Matrix.one_apply,ite_eq_right hn']
  rfl

theorem column_fix (hn : 2 ≤ n) (hg : model g) (hu : u ∈ Szero hg)
    {y : P k n} (hp : ∀ i, y (f (pre i)) = 0) (ht : ∀ j, y (f (tail j)) = 0) :
    (g u).mulVec y = y := by
  conv_rhs => rw [← Matrix.one_mulVec y]
  funext l
  change (∑ j, g u l j * y j) = ∑ j, (1 : M k n) l j * y j
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : slot l j
  · rcases h with ⟨t,⟨_,rfl⟩|⟨_,rfl⟩⟩
    · rw [hp,mul_zero,mul_zero]
    rw [ht,mul_zero,mul_zero]
  rw [rigid hn hg hu _ _ h]

theorem frow_fix (hn : 2 ≤ n) (hg : model g) (hu : u ∈ Szero hg) (x : P k n) :
    (g u).mulVec x (F hn) = x (F hn) := by
  conv_rhs => rw [← Matrix.one_mulVec x]
  change (∑ j, g u (F hn) j * x j) = ∑ j, (1 : M k n) (F hn) j * x j
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rigid hn hg hu _ _ (by simp [slot,F,e,f])]

end Cells
open Cells

theorem stab_char (hn : 2 ≤ n) (hg : model g) {a : G} (ha : IW.Diag g a)
    (ψ : k → ℂ) (h0 : ψ 0=1) (L : P k n →ₗ[k] k) (c : A k n)
    (hf : ∀ i,L (IW.frame g a i)=0) {u : G} (hu : u ∈ Szero hg) :
    ζ hn g ψ L c (a⁻¹*u*a) = 1 := by
  have he (i : Fin (n-1)) : g u (ea i) (eb i) = 0 := by
    have hne : ea i ≠ eb i := by
      intro e
      have hl := congrArg (lev n) e
      rw [ea_lev,eb_lev] at hl
      omega
    rw [rigid hn hg hu _ _ (by simp [slot,ea,eb,e,f]),Matrix.one_apply,ite_eq_right hne]
  have hz : L ((g a⁻¹).mulVec (lastRow hn g u)) = 0 := by
    rw [← expand_std (lastRow hn g u),Matrix.mulVec_sum,map_sum]
    apply Finset.sum_eq_zero
    intro l _
    rw [Matrix.mulVec_smul,map_smul]
    by_cases hl : ∃ j, l = e (tail j)
    · obtain ⟨j,rfl⟩ := hl
      have hj : L ((g a⁻¹).mulVec (std (e (tail j)))) = 0 := hf j
      rw [hj,smul_zero]
    rw [row_zero hn hg hu (fun j h => hl ⟨j,h⟩),zero_smul]
  simp only [freq hn hg ha,he,hz,mul_zero,Finset.sum_const_zero,zero_add,h0]

theorem stab_comm (hn : 2 ≤ n) (gi : Function.Injective g) (hg : model g)
    {u : G} (hu : u ∈ Szero hg) {y : P k n} (hy : mid y=y)
    (ht : ∀ i : I n, i ≠ e (hi hn) → i ≠ f (hi hn) → i ≠ z → y i=0) :
    pushN hn hg hy * u = u * pushN hn hg hy := by
  have hE : (g u).mulVec (std (E hn)) = std (E hn) :=
    column_fix hn hg hu (fun _ => by simp [std,E,e,f]) (fun _ => by simp [std,E,e,f])
  have hY : (g u).mulVec y = y := by
    apply column_fix hn hg hu
    · intro i
      exact mid_off hy (by rw [lev_pre_f];omega)
    intro j
    apply ht
    · simp [e,f]
    · exact fun h => IW.lead_ne hn j (Sum.inl.inj (Sum.inr.inj h))
    simp [z,f]
  apply gi
  rw [map_mul,map_mul,gpushN]
  apply Matrix.mulVec_injective
  funext x
  have hp := ppol hg u y x
  rw [hY] at hp
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,rad_apply,rad_apply,
    Matrix.mulVec_sub,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
    hY,hE,hp,frow_fix hn hg hu]

end IFreq
end

end LiuInert
