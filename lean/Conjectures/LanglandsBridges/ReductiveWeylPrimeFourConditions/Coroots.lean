import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Reflections
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.MatrixGroup
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Polarization
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.OpenCell

/- 余根的构造、李括号与不变型的非退化性。 -/

namespace LiuWeyl

noncomputable section
namespace WY
open WG WN Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {x y : M k n} {i j : Fin n}

theorem poly_eq_units [Infinite k] {p q : k[X]} (he : ∀ c : kˣ, eval (c:k) p = eval (c:k) q) :
    p = q := by
  apply sub_eq_zero.mp
  apply Polynomial.eq_zero_of_infinite_isRoot
  refine (Set.infinite_univ.sdiff (Set.finite_singleton (0:k))).mono ?_
  intro a ha
  change eval a (p-q) = 0
  rw [eval_sub,sub_eq_zero]
  exact he (Units.mk0 a ha.2)

theorem non_isolated [IsAlgClosed k] (f : k → k → k)
    (hp : ∀ s, ∃ p : k[X], ∀ t, eval t p = f s t)
    (hq : ∀ t, ∃ q : k[X], ∀ s, eval s q = f s t)
    (h0 : f 0 0 = 0) (h1 : f 0 1 ≠ 0) (hs : ∀ s : kˣ, f s 0 ≠ 0) :
    ∃ (s : k) (c : kˣ), f s c = 0 := by
  by_contra! hn
  obtain ⟨q,hq0⟩ := hq 0
  obtain ⟨r,hq1⟩ := hq 1
  have eq : q = r := by
    apply poly_eq_units
    intro s
    obtain ⟨p,he⟩ := hp s
    have hd : p.degree = 0 := by
      by_contra hd
      obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p hd
      have hst : f s t = 0 := (he _).symm.trans ht
      by_cases h : t = 0
      · exact hs s (h ▸ hst)
      · exact hn s (Units.mk0 t h) hst
    rw [hq0,hq1,← he,← he,eq_C_of_degree_eq_zero hd,eval_C,eval_C]
  exact h1 (by rw [← hq1,← eq,hq0,h0])

namespace RankLine

variable [IsAlgClosed k] (R : RankLine G x i j)

theorem cancel_ray (hy : Ray G R.w i j y) (hn : y ≠ 1) :
    ∃ (s : k) (c : kˣ), R.u s * scaled (-R.w) y (c:k) = 1 := by
  let f := fun s t => minor R.w (R.z⁻¹ * (R.u s * scaled (-R.w) y t))
  have hp (s : k) : ∃ p : k[X], ∀ t, eval t p = f s t := by
    refine ⟨minor R.w ((R.z⁻¹ * R.u s).map C * curve (-R.w) y),fun t => ?_⟩
    change evalRingHom t (minor _ _) = _
    rw [map_minor,Matrix.map_mul,curve_eval]
    have he (m : M k n) : (m.map C).map (evalRingHom t) = m := by ext; simp
    rw [he,Matrix.mul_assoc]
  have hq (t : k) : ∃ q : k[X], ∀ s, eval s q = f s t := by
    let a := scaled (-R.w) y t
    refine ⟨minor R.w ((R.z⁻¹).map C * (R.F * a.map C)),fun s => ?_⟩
    change evalRingHom s (minor _ _) = _
    rw [map_minor,Matrix.map_mul,Matrix.map_mul]
    have he (m : M k n) : (m.map C).map (evalRingHom s) = m := by ext; simp
    rw [he,he]
    rfl
  have h0 : f 0 0 = 0 := by
    dsimp only [f]
    rw [R.u_zero,scaled_zero hy.lower,Matrix.one_mul,Matrix.mul_one,R.minor_zero]
  have h1 : f 0 1 ≠ 0 := by
    have he : scaled (-R.w) y 1 = y := by ext; simp [scaled]
    dsimp only [f]
    rw [R.u_zero,Matrix.one_mul,he]
    exact minor_ne.mpr (R.cell _ hy hn)
  have hs (s : kˣ) : f s 0 ≠ 0 := by
    dsimp only [f]
    rw [scaled_zero hy.lower,Matrix.mul_one]
    exact minor_ne.mpr (R.cell _ (R.ray _) (R.u_nz s.ne_zero))
  obtain ⟨s,c,he⟩ := non_isolated f hp hq h0 h1 hs
  exact ⟨s,c,(R.minor_iff ((R.ray s).mul R.group
    (hy.scale R.group R.cls R.cw c))).mp he⟩

theorem surj (hy : Ray G R.w i j y) : ∃ s, R.u s = y := by
  by_cases hn : y⁻¹ = 1
  · have he : y = 1 := by
      have e := Matrix.mul_nonsing_inv _ (R.group.det hy.1)
      rwa [hn,Matrix.mul_one] at e
    exact ⟨0,R.u_zero.trans he.symm⟩
  obtain ⟨s,c,he⟩ := R.cancel_ray (hy.inv R.group) hn
  rw [(hy.inv R.group).conj,← Matrix.mul_assoc,← Matrix.mul_assoc] at he
  let t := pt R.w c
  have ht := R.group.det (R.cw c)
  have hty : R.u s * t = t * y := by
    have e := congrArg (fun a : M k n => a*t*y) he
    change R.u s * t * y⁻¹ * t⁻¹ * t * y = 1 * t * y at e
    rwa [Matrix.nonsing_inv_mul_cancel_right _ _ ht,
      Matrix.nonsing_inv_mul_cancel_right _ _ (R.group.det hy.1),Matrix.one_mul] at e
  have hh : pt (-R.w) c = t⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    exact (pt_add R.w (-R.w) c).symm.trans (by rw [add_neg_cancel,pt_zero])
  have hsc := R.u_scale (R.group.co_neg R.cw) c s
  rw [hh,Matrix.nonsing_inv_nonsing_inv _ ht, Matrix.mul_assoc,hty,
    Matrix.nonsing_inv_mul_cancel_left _ _ ht] at hsc
  exact ⟨_,hsc.symm⟩

theorem u_add (s t : k) : R.u (s+t) = R.u s * R.u t := by
  obtain ⟨v,hv⟩ := R.surj ((R.ray s).mul R.group (R.ray t))
  have hh := (R.u_high s).mul (R.u_high t) i j
    (show R.w i - R.w j < WG.wt i j R.w + WG.wt i j R.w from
      lt_add_of_pos_right _ R.d_pos)
  have hij : i ≠ j := fun e => R.pos.ne' (congrArg R.w e)
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,← hv,
    Matrix.sub_apply,Matrix.sub_apply,Matrix.sub_apply,Matrix.one_apply_ne hij,
    R.u_coord,R.u_coord,R.u_coord] at hh
  have e : v = s+t := by
    apply mul_left_cancel₀ R.nz
    rw [mul_add]
    rw [sub_zero,sub_eq_zero,sub_eq_iff_eq_add'] at hh
    exact hh
  rw [← e,hv]

theorem u_inv (s : k) : (R.u s)⁻¹ = R.u (-s) := by
  apply Matrix.inv_eq_right_inv
  rw [← R.u_add,add_neg_cancel,R.u_zero]

end RankLine
end WY
end

noncomputable section
namespace WY
open WG WN

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {x y : M k n} {i j : Fin n}

theorem mul_witness {A B : M k n} (h : (A*B) i j ≠ 0) :
    ∃ l, A i l ≠ 0 ∧ B l j ≠ 0 := by
  by_contra! he
  apply h
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_zero fun l _ => by
    by_cases hz : A i l = 0
    · rw [hz,zero_mul]
    rw [he l hz,mul_zero]

namespace RankLine

variable (R : RankLine G x i j)

def zi : Norm G := ⟨R.z⁻¹,R.group.norm_inv R.norm⟩
def rev (v : Co G) : Co G := act (weyl R.group R.zi) v
def wr : Fin n → ℤ := (R.rev ⟨R.w,R.cw⟩).val

theorem cwr : co G R.wr := (R.rev ⟨R.w,R.cw⟩).property

theorem rev_pt (v : Co G) (c : kˣ) :
    R.z⁻¹ * pt v.val c * R.z = pt (R.rev v).val c := by
  have e := congrArg Subtype.val (act_coPt (weyl R.group R.zi) v c)
  change R.z⁻¹ * pt v.val c * (R.z⁻¹)⁻¹ = pt (R.rev v).val c at e
  rwa [Matrix.nonsing_inv_nonsing_inv _ R.detZ] at e

theorem rev_comm (v : Co G) (c : kˣ) :
    R.z * pt (R.rev v).val c = pt v.val c * R.z := by
  rw [← R.rev_pt v c,Matrix.mul_assoc R.z⁻¹,Matrix.mul_nonsing_inv_cancel_left _ _ R.detZ]

theorem rev_comm_inv (v : Co G) (c : kˣ) :
    R.z⁻¹ * pt v.val c = pt (R.rev v).val c * R.z⁻¹ := by
  rw [← R.rev_pt v c,Matrix.mul_nonsing_inv_cancel_right _ _ R.detZ]

variable [Infinite k]

theorem z_fix : fixed {v | co G v ∧ v i = v j} R.z :=
  fun _ hv => Cycle.block_pt.mpr ((R.refl _ hv.1).mpr hv.2)

theorem zi_fix : fixed {v | co G v ∧ v i = v j} R.z⁻¹ := fix_inv R.z_fix R.detZ

theorem rev_diff (v : Co G) :
    WG.wt i j (R.rev v).val = -WG.wt i j v.val := by
  apply linear_reflection (weyl R.group R.zi) (Cycle.diff R.group i j) _ (⟨v.val,v.property⟩)
  intro u
  change act (weyl R.group R.zi) ⟨u.val,u.property⟩ = ⟨u.val,u.property⟩ ↔ u.val i-u.val j = 0
  rw [act_fixed_iff,sub_eq_zero]
  constructor
  · intro hu
    have hf : fixed {u.val} R.z⁻¹ := by
      intro v hv
      rw [Set.mem_singleton_iff.mp hv]
      exact Cycle.block_pt.mpr hu
    have hi := fix_inv hf (R.group.det R.zi.property.1)
    change fixed {u.val} (R.z⁻¹)⁻¹ at hi
    rw [Matrix.nonsing_inv_nonsing_inv _ R.detZ] at hi
    exact (R.refl _ u.property).mp (Cycle.block_pt.mp (hi _ rfl))
  · intro hu
    exact Cycle.block_pt.mp (R.zi_fix u.val ⟨u.property,hu⟩)

theorem rev_rev (v : Co G) : R.rev (R.rev v) = v := by
  let t : Co G := ⟨v.val+(R.rev v).val,R.group.co_add v.property (R.rev v).property⟩
  have e : t.val i = t.val j := by
    have hd := R.rev_diff v
    simp only [WG.wt] at hd
    simp only [t,Pi.add_apply]
    omega
  have hf : R.rev t = t := (act_fixed_iff R.group R.zi t).mpr
    (Cycle.block_pt.mp (R.zi_fix _ ⟨t.property,e⟩))
  apply Subtype.ext
  funext a
  have he : (R.rev v).val a + (R.rev (R.rev v)).val a = v.val a + (R.rev v).val a :=
    congrArg (fun u : Co G => u.val a) hf
  exact add_left_cancel (he.trans (add_comm _ _))

theorem wr_diff : R.wr i - R.wr j = -(R.w i - R.w j) := R.rev_diff ⟨R.w,R.cw⟩

theorem link {a b : Fin n} (hn : R.z a b ≠ 0) (v : Co G) : v.val a = (R.rev v).val b := by
  apply zpow_eq_ext (k:=k)
  intro c
  have e := congrArg (fun m : M k n => m a b) (R.rev_comm v c)
  simp only [pt,Matrix.mul_diagonal,Matrix.diagonal_mul] at e
  exact mul_right_cancel₀ hn (e.symm.trans (mul_comm _ _))

theorem link_inv {a b : Fin n} (hn : R.z⁻¹ a b ≠ 0) (v : Co G) :
    (R.rev v).val a = v.val b := by
  apply zpow_eq_ext (k:=k)
  intro c
  have e := congrArg (fun m : M k n => m a b) (R.rev_comm_inv v c)
  simp only [pt,Matrix.mul_diagonal,Matrix.diagonal_mul] at e
  exact mul_right_cancel₀ hn (e.symm.trans (mul_comm _ _))

theorem flip_high (hf : fixed {v | co G v ∧ v i = v j} y) (hl : Lower R.w y) :
    High R.w 1 (R.z*y*R.z⁻¹-1) := by
  have e : R.z*y*R.z⁻¹-1 = R.z*(y-1)*R.z⁻¹ := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_nonsing_inv _ R.detZ]
  rw [e]
  intro a b hab
  by_contra hn
  obtain ⟨t,ht,hb⟩ := mul_witness hn
  obtain ⟨s,ha,hs⟩ := mul_witness ht
  have hwa : R.w a = R.wr s := R.link ha ⟨R.w,R.cw⟩
  have hwb : R.wr t = R.w b := R.link_inv hb ⟨R.w,R.cw⟩
  have hwt : R.w s < R.w t := by
    by_contra! he
    exact hs (sub_eq_zero.mpr (hl _ _ he))
  have hs' : y s t ≠ 0 := by
    have hne : s ≠ t := fun e => hwt.ne (congrArg R.w e)
    rwa [Matrix.sub_apply,Matrix.one_apply_ne hne,sub_zero] at hs
  have hv : R.w s + R.wr s = R.w t + R.wr t := by
    by_contra hv
    have hw : (R.w+R.wr) i = (R.w+R.wr) j := by
      simp only [Pi.add_apply]
      have := R.wr_diff
      omega
    exact hs' (hf _ ⟨R.group.co_add R.cw R.cwr,hw⟩ _ _ hv)
  omega

theorem flip_ray (hy : y ∈ G) (hf : fixed {v | co G v ∧ v i = v j} y) (hl : Lower R.w y) :
    Ray G R.w i j (R.z*y*R.z⁻¹) :=
  ⟨(R.group.group _ ((R.group.group _ R.norm.1).2.2 _ hy)).2.2 _ R.zi.property.1,
    fix_mul (fix_mul R.z_fix hf) R.zi_fix,R.flip_high hf hl⟩

end RankLine
end WY
end

noncomputable section
namespace WY
open WG WN

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {x y : M k n} {i j : Fin n}

theorem factor_fixed [Infinite k] {w : Fin n → ℤ} {g q : M k n}
    (h : GroupData G) (hg : g ∈ G)
    (hq : High w 0 q) (hl : Lower w y) (he : q*g = y) (hu : IsUnit q)
    {v : Fin n → ℤ} (hv : co G v) (hf : block v g) : block v y := by
  apply Cycle.block_pt.mpr
  intro c
  let t := pt v c
  have ht := (h.group _ (hv c)).1
  have hd := h.det (hv c)
  have hh : High w 0 t := fun a b hab => pt_diag _ _ _ _ (fun e => by subst b; omega)
  have heq : y*t⁻¹*y⁻¹ = q*t⁻¹*q⁻¹ := by
    have hco : Commute g t⁻¹ := by
      have hv' : t⁻¹ = pt (-v) c := by
        apply Matrix.inv_eq_right_inv
        rw [show t = pt v c from rfl,← pt_add,add_neg_cancel,pt_zero]
      rw [hv']
      exact Cycle.block_pt.mp (show block (-v) g from fun a b hn =>
        hf a b (fun e => hn (congrArg Neg.neg e))) c
    rw [← he,Matrix.mul_inv_rev,Matrix.mul_assoc q g,hco.eq,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hg)]
  have hl' : Lower w (t*y*t⁻¹) := by
    intro a b hab
    rw [show t = pt v c from rfl,Cycle.tor_conj_entry,hl a b hab]
    by_cases e : a = b
    · subst b
      simp
    rw [Matrix.one_apply_ne e,mul_zero]
  have hye : t*y*t⁻¹ = y := by
    refine hl'.unique hl ?_
    rw [Matrix.mul_assoc t y, Matrix.mul_assoc, heq]
    exact hh.mul ((hh.inv ht).conj hq hu)
  change y*t = t*y
  exact (congrArg (fun a => a*t) hye.symm).trans
    (Matrix.nonsing_inv_mul_cancel_right _ _ hd)

namespace RankLine

variable (R : RankLine G x i j)

def opp (s : k) : M k n := R.z⁻¹ * R.u s * R.z

theorem opp_zero : R.opp 0 = 1 := by
  rw [opp,R.u_zero,Matrix.mul_one,Matrix.nonsing_inv_mul _ R.detZ]

theorem opp_mem (s : k) : R.opp s ∈ G :=
  (R.group.group _ ((R.group.group _ R.zi.property.1).2.2 _ (R.u_mem s))).2.2 _ R.norm.1

theorem opp_scale [Infinite k] (v : Co G) (c : kˣ) (s : k) :
    pt v.val c * R.opp s * (pt v.val c)⁻¹ =
    R.opp (((c ^ (-WG.wt i j v.val) : kˣ) : k) * s) := by
  have he : pt v.val c * R.z⁻¹ = R.z⁻¹ * pt (R.rev v).val c := by
    rw [R.rev_comm_inv (R.rev v),R.rev_rev]
  have he' : R.z * (pt v.val c)⁻¹ = (pt (R.rev v).val c)⁻¹ * R.z := by
    have hz : IsUnit (pt v.val c).det := R.group.det (v.property c)
    have hz' := R.group.det ((R.rev v).property c)
    have hz'' : pt (R.rev v).val c * R.z = R.z * pt v.val c := by
      rw [← R.rev_comm (R.rev v),R.rev_rev]
    calc
      _ = (pt (R.rev v).val c)⁻¹ * (pt (R.rev v).val c * R.z) * (pt v.val c)⁻¹ := by
        rw [Matrix.nonsing_inv_mul_cancel_left _ _ hz']
      _ = _ := by rw [hz'', Matrix.mul_assoc (pt (R.rev v).val c)⁻¹,
        Matrix.mul_nonsing_inv_cancel_right _ _ hz]
  rw [opp,opp,← R.rev_diff v, ← R.u_scale (R.rev v).property,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,he,Matrix.mul_assoc _ R.z,
    he']
  simp only [Matrix.mul_assoc]

variable [IsAlgClosed k]

theorem opp_add (s t : k) : R.opp (s+t) = R.opp s * R.opp t := by
  rw [opp,opp,opp,R.u_add, Matrix.mul_assoc _ R.z (_ * R.z),← Matrix.mul_assoc R.z,
    Matrix.mul_nonsing_inv_cancel_left _ _ R.detZ]
  simp only [Matrix.mul_assoc]

theorem opp_inv (s : k) : (R.opp s)⁻¹ = R.opp (-s) := by
  apply Matrix.inv_eq_right_inv
  rw [← R.opp_add,add_neg_cancel,R.opp_zero]

theorem factor : ∃ (b : k) (q : M k n), IsUnit q ∧ High R.w 0 q ∧
    q * (R.z⁻¹ * R.u 1) = R.opp b := by
  have hg := (R.group.group _ R.zi.property.1).2.2 _ (R.u_mem 1)
  obtain ⟨q,y,hq,hl,he,hu,hy,_,hp⟩ := big_cell R.group R.cw _ (rational_point hg)
    (R.group.group _ hg).1 (R.cell _ (R.ray 1) (R.u_nz one_ne_zero))
  have hym := R.cls y hy hp
  have hf : fixed {v | co G v ∧ v i = v j} y := fun v hv =>
    factor_fixed R.group hg hq hl he hu hv.1 (fix_mul R.zi_fix (R.u_fixed 1) v hv)
  obtain ⟨b,hb⟩ := R.surj (R.flip_ray hym hf hl)
  refine ⟨b,q,hu,hq,?_⟩
  change q * (R.z⁻¹ * R.u 1) = y at he
  rw [he,opp,hb,Matrix.mul_assoc R.z y,Matrix.nonsing_inv_mul_cancel_left _ _ R.detZ,
    Matrix.nonsing_inv_mul_cancel_right _ _ R.detZ]

end RankLine
end WY
end

noncomputable section
namespace WY
open WG Polynomial

variable {k : Type} [Field k] {n : ℕ}

def Special (f : kˣ → k) (a : Jet k 2) : Prop :=
  ∃ (m : ℕ) (p : k[X]), (∀ c : kˣ, eval (c:k) p = (c:k)^m * f c) ∧
    aeval (↑(infinitesimal k) : Jet k 2) p = (↑(infinitesimal k) : Jet k 2)^m * a

namespace Special

variable {f g : kˣ → k} {a b : Jet k 2}

theorem const (x : k) : Special (fun _ => x) (algebraMap k (Jet k 2) x) :=
  ⟨0,C x,fun _ => by simp,by simp⟩

theorem power (m : ℤ) :
    Special (fun c : kˣ => ((c^m : kˣ) : k))
      ((infinitesimal k ^ m : (Jet k 2)ˣ) : Jet k 2) := by
  have he {A : Type} [CommRing A] (c : Aˣ) :
      (c:A)^m.toNat = (c:A)^(-m).toNat * ((c^m : Aˣ) : A) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,← Units.val_mul,
      ← zpow_natCast,← zpow_natCast,← zpow_add,show ((-m).toNat : ℤ)+m = m.toNat by omega]
  exact ⟨(-m).toNat,X^m.toNat,fun c => by rw [eval_pow, eval_X,he],
    by rw [map_pow,aeval_X,he]⟩

theorem var : Special (fun c : kˣ => (c : k)) (1 + delta k) := by
  have h := power (k:=k) 1
  simp only [zpow_one] at h
  exact h

theorem inv : Special (fun c : kˣ => ((c⁻¹ : kˣ) : k)) (1 - delta k) := by
  have h := power (k:=k) (-1)
  simp only [zpow_neg_one] at h
  exact h

theorem add (hf : Special f a) (hg : Special g b) :
    Special (fun c => f c + g c) (a+b) := by
  obtain ⟨m,p,hp,he⟩ := hf
  obtain ⟨r,q,hq,hd⟩ := hg
  refine ⟨m+r, X^r*p+X^m*q,fun c => ?_,?_⟩
  · rw [eval_add,eval_mul,eval_mul,eval_pow,eval_pow,eval_X,hp,hq,pow_add]
    ring
  · rw [map_add,map_mul,map_mul,map_pow,map_pow,aeval_X,he,hd,pow_add]
    ring

theorem mul (hf : Special f a) (hg : Special g b) :
    Special (fun c => f c * g c) (a*b) := by
  obtain ⟨m,p,hp,he⟩ := hf
  obtain ⟨r,q,hq,hd⟩ := hg
  exact ⟨m+r,p*q,fun c => by rw [eval_mul,hp,hq,pow_add,mul_mul_mul_comm],
    by rw [map_mul,he,hd,pow_add,mul_mul_mul_comm]⟩

theorem neg (hf : Special f a) : Special (fun c => -f c) (-a) := by
  obtain ⟨m,p,hp,he⟩ := hf
  refine ⟨m,-p,fun c => ?_,?_⟩
  · rw [eval_neg,hp,mul_neg]
  · rw [map_neg,he]
    exact (mul_neg ((infinitesimal k : Jet k 2)^m) a).symm

theorem sub (hf : Special f a) (hg : Special g b) :
    Special (fun c => f c - g c) (a-b) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem pow (hf : Special f a) (r : ℕ) : Special (fun c => f c ^ r) (a ^ r) := by
  induction r with
  | zero => simpa only [pow_zero,map_one] using const (1:k)
  | succ r ih => simpa only [pow_succ] using ih.mul hf

theorem poly (hf : Special f a) (p : k[X]) :
    Special (fun c => eval (f c) p) (aeval a p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add,map_add] using hp.add hq
  | monomial r x =>
    rw [← C_mul_X_pow_eq_monomial]
    simp only [eval_mul,eval_C,eval_pow,eval_X,map_mul,map_pow,aeval_C,aeval_X]
    exact (const x).mul (hf.pow r)

theorem sum {ι : Type} (s : Finset ι) {F : ι → kˣ → k} {v : ι → Jet k 2}
    (h : ∀ i, Special (F i) (v i)) :
    Special (fun c => ∑ i ∈ s, F i c) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,map_zero] using const (0:k)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem eq [Infinite k] (hf : Special f a) (hg : Special g b) (he : ∀ c, f c = g c) : a = b := by
  obtain ⟨m,p,hp,ha⟩ := hf.sub hg
  have hz : p = 0 := poly_eq_units fun c => by simp only [hp,he,sub_self,mul_zero,eval_zero]
  rw [hz,map_zero] at ha
  exact sub_eq_zero.mp (((infinitesimal k).isUnit.pow m).mul_right_eq_zero.mp ha.symm)

end Special

def SpecialM (F : kˣ → M k n) (A : M (Jet k 2) n) : Prop :=
  ∀ i j, Special (fun c => F c i j) (A i j)

namespace SpecialM

theorem const (x : M k n) : SpecialM (fun _ => x) (x.map (algebraMap k (Jet k 2))) :=
  fun _ _ => Special.const _

theorem mul {F H : kˣ → M k n} {A B : M (Jet k 2) n}
    (hf : SpecialM F A) (hh : SpecialM H B) :
    SpecialM (fun c => F c * H c) (A*B) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Special.sum _ (F:=fun l c => F c i l * H c l j) (fun l => (hf i l).mul (hh l j))

end SpecialM

end WY
end

noncomputable section
namespace WY
open WG Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {x : M k n} {i j : Fin n}

theorem tiny_conjugate {B : Type} [CommRing B] [Algebra k B] (a : B)
    (g : M k n) (hg : IsUnit g.det) (x : M k n) :
    g.map (algebraMap k B) * tiny a x * (g⁻¹).map (algebraMap k B) = tiny a (g*x*g⁻¹) := by
  rw [tiny,tiny,mul_add,mul_one,add_mul,← Matrix.map_mul,
    Matrix.mul_nonsing_inv _ hg,Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.mul_smul,Matrix.smul_mul,Matrix.map_mul,Matrix.map_mul]

theorem firstJet_conjugate (g : M k n) (hg : IsUnit g.det) (x : M k n) :
    g.map (algebraMap k (Jet k 2)) * firstJet x * (g⁻¹).map (algebraMap k (Jet k 2)) =
      firstJet (g*x*g⁻¹) := by
  rw [firstJet_eq,firstJet_eq]
  exact tiny_conjugate (delta k) g hg x

theorem firstJet_prod (x y : M k n) : firstJet x * firstJet y = firstJet (x+y) := by
  rw [firstJet_eq,firstJet_eq,firstJet_eq,add_mul,one_mul,mul_add,mul_one,delta_mul,
    Matrix.map_add _ (map_add _),smul_add]
  abel

theorem delta_eq {a b : k} (he : delta k * algebraMap k (Jet k 2) a =
    delta k * algebraMap k (Jet k 2) b) : a = b := by
  apply sub_eq_zero.mp
  apply delta_const
  rw [map_sub,mul_sub,he,sub_self]

namespace RankLine

variable (R : RankLine G x i j)

def oppX (b : k) := R.z⁻¹ * (b • x) * R.z

theorem opp_lie (b : k) : lie G (R.oppX b) := by
  have e := lie_conj R.group (lie_scale R.group R.lx b) (R.group.group _ R.norm.1).2.1
  rwa [Matrix.nonsing_inv_nonsing_inv _ R.detZ] at e

theorem opp_pure [Infinite k] (b : k) : OnWeight G (-WG.wt i j) (R.oppX b) := by
  intro r t hn v hv
  obtain ⟨a,ha,ht⟩ := mul_witness hn
  obtain ⟨l,hl,hx⟩ := mul_witness ha
  let u : Co G := ⟨v,hv⟩
  have h1 := R.link_inv hl (R.rev u)
  have h2 := R.link ht (R.rev u)
  rw [R.rev_rev] at h1 h2
  change u.val r - u.val t = -WG.wt i j u.val
  rw [h1,← h2,← R.rev_diff]
  exact R.pureX _ _ (fun e => hx (by rw [Matrix.smul_apply,e,smul_zero])) _ (R.rev u).property

theorem u_jet (a : k) :
    R.F.map (aeval (algebraMap k (Jet k 2) a * delta k)) = firstJet (a • x) := by
  have hjet : (jet k 2) = aeval (delta k) := by
    ext
    rw [aeval_X]
    rfl
  let L := R.F.map (fun p => p.comp (C a * X))
  have he : R.F.map (aeval (algebraMap k (Jet k 2) a * delta k)) = L.map (jet k 2) := by
    ext i j
    simp only [hjet,L,Matrix.map_apply,aeval_comp,map_mul,aeval_C,aeval_X]
  rw [he,firstJet]
  apply eq_jet.mpr
  intro r t m hm
  dsimp only [L,Matrix.map_apply]
  rw [comp_C_mul_X_coeff]
  rcases (by omega : m = 0 ∨ m = 1) with rfl|rfl
  · rw [pow_zero,mul_one,line,Matrix.of_apply,coeff_add,coeff_C_zero,
      coeff_mul_X_zero,add_zero,coeff_zero_eq_eval_zero]
    exact congrArg (fun y : M k n => y r t) R.start
  · simp [line,R.lin,mul_comm]

theorem spec_u {f : kˣ → k} {a : k} (hf : Special f (algebraMap k (Jet k 2) a * delta k)) :
    SpecialM (fun c => R.u (f c)) (firstJet (a • x)) := by
  rw [← R.u_jet]
  exact fun i j => hf.poly (R.F i j)

theorem spec_opp {f : kˣ → k} {a : k} (hf : Special f (algebraMap k (Jet k 2) a * delta k)) :
    SpecialM (fun c => R.opp (f c)) (firstJet (R.oppX a)) := by
  have e := ((SpecialM.const R.z⁻¹).mul (R.spec_u hf)).mul (SpecialM.const R.z)
  have he := firstJet_conjugate R.z⁻¹ (R.group.det (R.group.group _ R.norm.1).2.1) (a • x)
  rw [Matrix.nonsing_inv_nonsing_inv _ R.detZ] at he
  rw [he] at e
  exact e

end RankLine
end WY
end

noncomputable section
namespace WY
open WG WN

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {x : M k n} {i j : Fin n}

theorem pt_inv_arg (w : Fin n → ℤ) (c : kˣ) : pt w c⁻¹ = (pt w c)⁻¹ := by
  have he : pt w c⁻¹ = pt (-w) c := by
    simp only [pt,Pi.neg_apply,inv_zpow,zpow_neg]
  rw [he]
  symm
  apply Matrix.inv_eq_right_inv
  rw [← pt_add,add_neg_cancel,pt_zero]

theorem mat_ad_mul {t : M k n} (ht : IsUnit t.det) (a b : M k n) :
    t * (a*b) * t⁻¹ = (t*a*t⁻¹) * (t*b*t⁻¹) := by
  rw [Matrix.mul_assoc _ t⁻¹ (t*b*t⁻¹),← Matrix.mul_assoc t⁻¹,
    Matrix.nonsing_inv_mul_cancel_left _ _ ht]
  simp only [Matrix.mul_assoc]

namespace RankLine

variable [IsAlgClosed k] (R : RankLine G x i j)

def loop (b : k) (s : kˣ) : M k n :=
  R.opp (((s⁻¹ : kˣ):k)*b) * R.u (1-(s:k)) * (R.opp b)⁻¹

theorem scaled_factor (c : kˣ) {q : M k n} {b : k} (he : q * (R.z⁻¹ * R.u 1) = R.opp b) :
    pt R.w c * q * (pt R.wr c)⁻¹ =
      R.opp ((((c ^ WG.wt i j R.w)⁻¹ : kˣ) : k) * b) *
        R.u (-((c ^ WG.wt i j R.w : kˣ) : k)) * R.z := by
  let v : Co G := ⟨R.w,R.cw⟩
  have hq : q = R.opp b * R.u (-1) * R.z := by
    rw [← he,Matrix.mul_assoc q,Matrix.mul_assoc R.z⁻¹,← R.u_add,add_neg_cancel,
      R.u_zero,Matrix.mul_one, Matrix.nonsing_inv_mul_cancel_right _ _ R.detZ]
  have hlink : R.z * (pt R.wr c)⁻¹ = (pt R.w c)⁻¹ * R.z := by
    rw [← pt_inv_arg,← pt_inv_arg]
    exact R.rev_comm v c⁻¹
  have hs : pt R.w c * R.opp b * (pt R.w c)⁻¹ =
      R.opp ((((c ^ WG.wt i j R.w)⁻¹ : kˣ) : k)*b) := by
    rw [← zpow_neg]
    exact R.opp_scale v c b
  rw [hq,← Matrix.mul_assoc,Matrix.mul_assoc _ R.z,hlink,← Matrix.mul_assoc,
    mat_ad_mul (R.group.det (R.cw c)),hs,R.u_scale R.cw,mul_neg_one]

theorem loop_eq (c : kˣ) {q : M k n} {b : k}
    (he : q * (R.z⁻¹ * R.u 1) = R.opp b) :
    R.loop b (c ^ WG.wt i j R.w) =
      pt R.w c * q * (pt R.wr c)⁻¹ * q⁻¹ := by
  let a := ((c^WG.wt i j R.w : kˣ):k)
  have hq : q⁻¹ = R.z⁻¹ * R.u 1 * (R.opp b)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc,he,Matrix.mul_nonsing_inv _ (R.group.det (R.opp_mem b))]
  rw [R.scaled_factor c he,hq,Matrix.mul_assoc _ R.z (R.z⁻¹ * R.u 1 * _),
    ← Matrix.mul_assoc R.z,Matrix.mul_nonsing_inv_cancel_left _ _ R.detZ,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (R.u (-a)),← R.u_add,
    neg_add_eq_sub]
  rfl

theorem loop_diag {q : M k n} {b : k} (hu : IsUnit q) (hh : High R.w 0 q)
    (he : q * (R.z⁻¹ * R.u 1) = R.opp b) (r : Fin n) (c : kˣ) :
    R.loop b (c ^ WG.wt i j R.w) r r = ((c ^ (R.w r - R.wr r) : kˣ):k) := by
  have hsame (a b) (ha : R.w a = R.w b) :
      pt R.wr c⁻¹ a a = pt R.wr c⁻¹ b b := by
    simp only [pt,Matrix.diagonal_apply_eq,R.sep a b ha _ R.cwr]
  have ht := high_diag_conj (pt_diag R.wr c⁻¹) hsame hh (hh.inv hu)
    (Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu)) r r rfl
  rw [R.loop_eq c he,← pt_inv_arg, Matrix.mul_assoc (pt R.w c) q,
    Matrix.mul_assoc (pt R.w c),pt,Matrix.diagonal_mul,ht]
  simp only [pt,Matrix.diagonal_apply_eq,zpow_sub,Units.val_mul,inv_zpow]

end RankLine
end WY
end

noncomputable section
namespace WY
open WG Polynomial

variable {k : Type} [Field k]

theorem unit_root [IsAlgClosed k] {d : ℤ} (hd : 0 < d) (c : kˣ) :
    ∃ u : kˣ, u ^ d = c := by
  have hn : 0 < d.toNat := by omega
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (c:k) hn
  have hne : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact c.ne_zero hz.symm
  refine ⟨Units.mk0 z hne,?_⟩
  rw [← Int.toNat_of_nonneg hd.le,zpow_natCast]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact hz

theorem poly_power [Infinite k] (p : k[X]) {d t : ℤ} (hd : 0 < d)
    (he : ∀ c : kˣ, p.eval ((c^d : kˣ) : k) = ((c^t : kˣ) : k)) :
    t = d * p.natDegree := by
  have h : p.comp (X^d.toNat) * X^(-t).toNat = X^t.toNat := by
    apply poly_eq_units
    intro c
    rw [eval_mul,eval_comp,eval_pow,eval_pow,eval_pow,eval_X,← Units.val_pow_eq_pow_val,
      ← zpow_natCast,Int.toNat_of_nonneg hd.le,he,← Units.val_pow_eq_pow_val,
      ← Units.val_mul,← zpow_natCast,← zpow_add,show t+((-t).toNat : ℤ) = t.toNat by omega,
      zpow_natCast,Units.val_pow_eq_pow_val]
  have hn : p.comp (X^d.toNat) * X^(-t).toNat ≠ 0 := by rw [h]; exact pow_ne_zero _ X_ne_zero
  have e := congrArg Polynomial.natDegree h
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),natDegree_comp,
    natDegree_X_pow,natDegree_X_pow,natDegree_X_pow,mul_comm] at e
  have eq := congrArg (fun n : ℕ => (n : ℤ)) e
  simp only [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg hd.le] at eq
  omega

theorem Special.at_power [IsAlgClosed k] {f : kˣ → k} {a : Jet k 2}
    (hf : Special f a) {d e : ℤ} (hd : 0 < d)
    (he : ∀ c : kˣ, f (c^d) = ((c^e : kˣ) : k)) :
    ∃ m : ℤ, e = d*m ∧ a = 1 + delta k * algebraMap k (Jet k 2) (m : k) := by
  have hf' := hf
  obtain ⟨r,p,hp,_⟩ := hf'
  have h : d*r + e = d*p.natDegree := by
    apply poly_power p hd
    intro c
    rw [hp,he,zpow_add,zpow_mul,zpow_natCast,Units.val_mul,Units.val_pow_eq_pow_val]
  let m := (p.natDegree:ℤ) - r
  have hm : e = d*m := by
    dsimp only [m]
    rw [mul_sub]
    omega
  refine ⟨m,hm,?_⟩
  rw [← inf_pow]
  apply hf.eq (Special.power m)
  intro c
  obtain ⟨u,rfl⟩ := unit_root hd c
  rw [he,hm,zpow_mul]

end WY
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {x : M k n} {i j : Fin n}

theorem ad_inv_mat {t : M k n} (ht : IsUnit t.det) (x : M k n) :
    t * x⁻¹ * t⁻¹ = (t*x*t⁻¹)⁻¹ := by
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ ht,
    Matrix.mul_assoc]

namespace RankLine

variable [IsAlgClosed k] (R : RankLine G x i j)

omit [IsAlgClosed k] in
theorem oppX_neg (b : k) : R.oppX (-b) = -R.oppX b := by
  rw [oppX,oppX,neg_smul,Matrix.mul_neg,Matrix.neg_mul]

omit [IsAlgClosed k] in
include R in
theorem x_diag (r : Fin n) : x r r = 0 := by
  by_contra hn
  exact R.d_pos.ne' ((R.pureX r r hn R.w R.cw).symm.trans (sub_self _))

theorem oppX_diag (b : k) (r : Fin n) : R.oppX b r r = 0 := by
  by_contra hn
  have h := R.opp_pure b r r hn R.w R.cw
  rw [Pi.neg_apply,sub_self] at h
  exact R.d_pos.ne' (neg_eq_zero.mp h.symm)

theorem slope (b t : k) (r : Fin n) :
    (R.opp (t*b) * x * (R.opp (t*b))⁻¹) r r =
      t * (R.opp b * x * (R.opp b)⁻¹) r r := by
  by_cases hn : t = 0
  · rw [hn,zero_mul,zero_mul,R.opp_zero,Matrix.one_mul,inv_one,Matrix.mul_one,R.x_diag]
  let s := Units.mk0 t hn
  obtain ⟨c,hc⟩ := unit_root R.d_pos s⁻¹
  have hu := R.group.det (R.cw c)
  have he := Cycle.tor_conj_entry R.w c (R.opp b * x * (R.opp b)⁻¹) r r
  have ho : pt R.w c * R.opp b * (pt R.w c)⁻¹ = R.opp (t*b) := by
    have h := R.opp_scale ⟨R.w,R.cw⟩ c b
    change _ = R.opp ((↑(c ^ (-WG.wt i j R.w) : kˣ) : k)*b) at h
    rw [zpow_neg,hc,inv_inv] at h
    exact h
  rw [sub_self,zpow_zero,Units.val_one,one_mul,mat_ad_mul hu,mat_ad_mul hu,ad_inv_mat hu,ho,
    R.pureX.conj R.cw,hc,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul] at he
  change _ = (s:k) * _
  rw [← he,← mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,one_mul]

omit [IsAlgClosed k] in
theorem slope_spec (b : k) :
    Special (fun c : kˣ => ((c:k)-1)*b) (algebraMap k (Jet k 2) b * delta k) := by
  have h := ((Special.var (k:=k)).sub (Special.const 1)).mul (Special.const b)
  rw [map_one,add_sub_cancel_left,mul_comm] at h
  exact h

theorem slope_deriv (b : k) (r : Fin n) :
    (R.oppX b*x - x*R.oppX b) r r = (R.opp b*x*(R.opp b)⁻¹) r r := by
  let f := fun c : kˣ => ((c:k)-1)*b
  have hs : Special f (algebraMap k (Jet k 2) b * delta k) := slope_spec b
  have hn : Special (fun c => -f c) (algebraMap k (Jet k 2) (-b) * delta k) := by
    rw [map_neg]
    have eq := neg_mul (algebraMap k (Jet k 2) b) (delta k)
    rw [eq]
    exact hs.neg
  have h := ((R.spec_opp hs).mul (SpecialM.const x)).mul (R.spec_opp hn) r r
  rw [R.oppX_neg,← firstJet_inverse,jet_conj,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
    Matrix.map_apply,R.x_diag,map_zero,zero_add,smul_eq_mul] at h
  let d := (R.opp b*x*(R.opp b)⁻¹) r r
  have hh := ((Special.var (k:=k)).sub (Special.const 1)).mul (Special.const d)
  rw [map_one,add_sub_cancel_left] at hh
  apply delta_eq
  apply h.eq hh
  intro c
  change (R.opp (f c) * x * R.opp (-f c)) r r = ((c:k)-1)*d
  rw [← R.opp_inv]
  exact R.slope b ((c:k)-1) r

end RankLine
end WY
end

noncomputable section
namespace WY.RankLine
open WG WN

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    {G : Set (M k n)} {x : M k n} {i j : Fin n} (R : RankLine G x i j)

theorem spec_loop (b : k) :
    SpecialM (R.loop b) (firstJet (-(R.oppX b) + R.opp b * (-x) * (R.opp b)⁻¹)) := by
  let f := fun c : kˣ => (((c⁻¹ : kˣ):k) - 1)*b
  let g := fun c : kˣ => 1-(c:k)
  have hf : Special f (algebraMap k (Jet k 2) (-b) * delta k) := by
    have he := ((Special.inv (k:=k)).sub (Special.const 1)).mul (Special.const b)
    rw [map_one,show (1-delta k-1)*algebraMap k (Jet k 2) b =
      algebraMap k (Jet k 2) (-b)*delta k from by rw [map_neg]; ring] at he
    exact he
  have hg : Special g (algebraMap k (Jet k 2) (-1) * delta k) := by
    have he := (Special.const (1:k)).sub Special.var
    rw [map_one,show 1-(1+delta k) = algebraMap k (Jet k 2) (-1)*delta k from by
      rw [map_neg,map_one]; ring] at he
    exact he
  have hu := R.spec_u hg
  rw [neg_one_smul] at hu
  have ha := ((SpecialM.const (R.opp b)).mul hu).mul (SpecialM.const ((R.opp b)⁻¹))
  rw [firstJet_conjugate _ (R.group.det (R.opp_mem b))] at ha
  have h := (R.spec_opp hf).mul ha
  rw [R.oppX_neg,firstJet_prod] at h
  have e : R.loop b = fun c => R.opp (f c) * (R.opp b * R.u (g c) * (R.opp b)⁻¹) := by
    funext c
    rw [loop,← Matrix.mul_assoc,← Matrix.mul_assoc,← R.opp_add]
    dsimp only [f,g]
    rw [sub_mul,one_mul,sub_add_cancel]
  rw [e]
  exact h

theorem coroot_coord {q : M k n} {b : k} (hu : IsUnit q) (hh : High R.w 0 q)
    (he : q * (R.z⁻¹ * R.u 1) = R.opp b) (r : Fin n) :
    ∃ m : ℤ, R.w r - R.wr r = WG.wt i j R.w * m ∧
      (x*R.oppX b - R.oppX b*x) r r = (m : k) := by
  obtain ⟨m,hm,hj⟩ := (R.spec_loop b r r).at_power R.d_pos (R.loop_diag hu hh he r)
  refine ⟨m,hm,?_⟩
  rw [firstJet_eq,Matrix.add_apply,Matrix.one_apply_eq,Matrix.smul_apply,Matrix.map_apply,
    smul_eq_mul,add_right_inj] at hj
  have hh' := delta_eq hj
  rw [Matrix.add_apply,Matrix.neg_apply,R.oppX_diag,neg_zero,zero_add,Matrix.mul_neg,
    Matrix.neg_mul,Matrix.neg_apply,← R.slope_deriv,← Matrix.neg_apply,neg_sub] at hh'
  exact hh'

theorem coroot :
    ∃ (b : k) (v : Co G), v.val i - v.val j = 2 ∧
      ∀ r, (x*R.oppX b - R.oppX b*x) r r = (v.val r : k) := by
  obtain ⟨b,q,hu,hh,he⟩ := R.factor
  choose v hv hl using R.coroot_coord hu hh he
  have hc : co G v := by
    apply co_sat R.group R.d_pos.ne'
    have eq : WG.wt i j R.w • v = R.w + -R.wr := by
      ext r
      rw [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.neg_apply,← sub_eq_add_neg,← hv]
    rw [eq]
    exact R.group.co_add R.cw (R.group.co_neg R.cwr)
  refine ⟨b,⟨v,hc⟩,?_,hl⟩
  change v i-v j=2
  apply mul_left_cancel₀ R.d_pos.ne'
  rw [mul_sub,← hv,← hv]
  have h := R.wr_diff
  rw [WG.wt]
  omega

end WY.RankLine
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} {G : Set (M k n)}

theorem rank_bracket (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hr : RankOne G)
    {x : M k n} {i j : Fin n} (hx : lie G x) (hw : OnWeight G (WG.wt i j) x)
    (hij : i ≠ j) (hn : x i j ≠ 0) :
    ∃ (y : M k n) (v : Co G), lie G y ∧ OnWeight G (-WG.wt i j) y ∧
      v.val i - v.val j = 2 ∧ x*y-y*x = Matrix.diagonal (coVec v) := by
  obtain ⟨R⟩ := rank_line h hi hc ht hm hr hx hw hij hn
  obtain ⟨b,v,he,hd⟩ := R.coroot
  refine ⟨_,v,R.opp_lie b,R.opp_pure b,he,?_⟩
  have hx' := bracket_lie h hx (R.opp_lie b)
  have hdiag := central_lie_diag h hi hc ht hm hx' (hw.opposite_block (R.opp_pure b))
  apply diag_ext hdiag (diagonal_diag _)
  intro r
  rw [Matrix.diagonal_apply_eq]
  exact hd r

omit [IsAlgClosed k] in
theorem two_diff {i j : Fin n} {v : Co G} (he : v.val i - v.val j = 2) :
    coVec v i - coVec v j = 2 := by
  rw [coVec,coVec,← Int.cast_sub,he,Int.cast_ofNat]

omit [IsAlgClosed k] in
theorem two_char {p : ℕ} [Fact p.Prime] [CharP k p] (he : (2:k)=0) : p=2 := by
  exact (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp
    ((CharP.cast_eq_zero_iff k p 2).mp (by simpa using he))

theorem rank_singular {p : ℕ} [Fact p.Prime] [CharP k p]
    (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hr : RankOne G) : SingularBracket G := by
  intro a ha i j hij hn hz
  obtain ⟨x,hx,hw,hn'⟩ := onWeight_pick h ha hn
  obtain ⟨y,v,hy,_,he,hxy⟩ := rank_bracket h hi hc ht hm hr hx hw hij hn'
  refine ⟨x,y,hx,hy,hw,by rw [hxy]; exact diagonal_diag _,?_⟩
  rw [hxy]
  intro hd
  have hcast : (2:k) = 0 := (two_diff he).symm.trans (sub_eq_zero.mpr (hz _ v.property))
  have h2 : p = 2 := two_char hcast
  subst p
  have hzero : Cycle.liftVec h ⟨v.val,v.property⟩ = 0 := by
    apply Cycle.space_zero
    exact hd
  obtain ⟨u,hu⟩ := Cycle.divisible_vec (Fact.out : Nat.Prime 2) _ hzero
  have e (r) : v.val r = (2:ℕ) • u.val r :=
    congrArg (fun t : coSubmodule h => t.val r) hu
  rw [e,e,nsmul_eq_mul,nsmul_eq_mul] at he
  have hs : u.val i - u.val j = 1 := by
    rw [Nat.cast_ofNat] at he
    omega
  have hs' := congrArg (fun t : ℤ => (t:k)) hs
  rw [Int.cast_sub,Int.cast_one,hz _ u.property,sub_self] at hs'
  exact zero_ne_one hs'

theorem rank_nonzero {p : ℕ} [Fact p.Prime] [CharP k p]
    (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hr : RankOne G)
    (hp : ¬ p ∣ Nat.card ↥(W G)) : RootNonzero G := by
  intro a ha i j hij hn
  obtain ⟨x,hx,hw,hn'⟩ := onWeight_pick h ha hn
  obtain ⟨_,v,_,_,he,_⟩ := rank_bracket h hi hc ht hm hr hx hw hij hn'
  refine ⟨_,v.property,fun hz => ?_⟩
  have hcast : (2:k) = 0 := (two_diff he).symm.trans (sub_eq_zero.mpr hz)
  have h2 : p = 2 := two_char hcast
  subst p
  exact hn (lie_diag_two h hi hc ht hm hp (rank_reflection h hi hc ht hm hr) a ha i j hij)

end WY
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {b : Coeff k n}
    {x y : M k n} {i j : Fin n}

def KillsLie (G : Set (M k n)) (b : Coeff k n) (x : M k n) :=
  lie G x ∧ ∀ t, lie G t → pair b x t = 0

theorem KillsLie.linear (hx : KillsLie G b x) (hy : KillsLie G b y) (a : k) :
    KillsLie G b (x + a • y) := by
  refine ⟨lie_linear _ _ hx.1 hy.1 _,fun t ht => ?_⟩
  rw [pair_add_left,Cycle.pair_smul_left,hx.2 _ ht,hy.2 _ ht,mul_zero,add_zero]

theorem KillsLie.conj (h : GroupData G) (hb : InvPair G b)
    (hx : KillsLie G b x) {g : M k n} (hg : g ∈ G) :
    KillsLie G b (g*x*g⁻¹) := by
  refine ⟨lie_conj h hx.1 hg,fun t ht => ?_⟩
  have hy := lie_conj h ht (h.group _ hg).2.1
  rw [Matrix.nonsing_inv_nonsing_inv _ (h.det hg)] at hy
  have he := (hb _ _ hx.1 hy).2 _ hg
  rw [hx.2 _ hy,Matrix.mul_assoc g⁻¹,Matrix.mul_nonsing_inv_cancel_left _ _ (h.det hg),
    Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hg)] at he
  exact he

theorem KillsLie.weight [Infinite k] (h : GroupData G) (hb : InvPair G b)
    (hx : KillsLie G b x) (hn : x i j ≠ 0) :
    ∃ z, KillsLie G b z ∧ OnWeight G (WG.wt i j) z ∧ z i j ≠ 0 := by
  have aux (s : Finset (Fin n × Fin n)) :
      ∃ z, KillsLie G b z ∧ z i j ≠ 0 ∧ ∀ a ∈ s, z a.1 a.2 ≠ 0 →
        ∀ w, co G w → w a.1 - w a.2 = w i - w j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨x,hx,hn,by simp⟩
    | @insert a s _ ih =>
      obtain ⟨z,hz,hij,hs⟩ := ih
      by_cases he : ∀ w, co G w → w a.1 - w a.2 = w i - w j
      · refine ⟨z,hz,hij,fun r hr hne => ?_⟩
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact he
        · exact hs _ hr hne
      push Not at he
      obtain ⟨w,hw,hneq⟩ := he
      have ht : ∃ t : kˣ, ((t ^ (w i-w j) : kˣ) : k) ≠ ((t ^ (w a.1-w a.2) : kˣ) : k) := by
        by_contra! hh
        exact hneq (zpow_eq_ext (k:=k) hh).symm
      obtain ⟨t,ht⟩ := ht
      let c := ((t ^ (w a.1-w a.2) : kˣ) : k)
      let u := pt w t * z * (pt w t)⁻¹ + (-c) • z
      have he' (r l) : u r l = (((t ^ (w r-w l) : kˣ) : k) - c) * z r l := by
        unfold u
        rw [Matrix.add_apply,Cycle.tor_conj_entry,Matrix.smul_apply,smul_eq_mul,
          neg_mul,sub_mul,← sub_eq_add_neg]
      refine ⟨u,(hz.conj h hb (hw t)).linear hz _,?_,fun r hr hne => ?_⟩
      · rw [he']
        exact mul_ne_zero (sub_ne_zero.mpr ht) hij
      · rw [he'] at hne
        rcases Finset.mem_insert.mp hr with rfl | hr
        · exact (hne ((congrArg (fun v : k => v * z r.1 r.2) (sub_self c)).trans (zero_mul _))).elim
        · exact hs _ hr (mul_ne_zero_iff.mp hne).2
  obtain ⟨z,hz,hn',hs⟩ := aux Finset.univ
  exact ⟨z,hz,fun a t => hs (a,t) (Finset.mem_univ _),hn'⟩

theorem KillsLie.bracket_zero (h : GroupData G) (hb : InvPair G b) (hp : Perfect b (torLie G))
    (hx : KillsLie G b x) (hy : lie G y) (hd : diag (x*y-y*x)) :
    x*y-y*x = 0 := by
  have hd' : diag (y*x-x*y) := by
    rw [← neg_sub]
    exact fun i j hne => by rw [Matrix.neg_apply,hd i j hne,neg_zero]
  have he : y*x-x*y = 0 := by
    apply hp _ ⟨bracket_lie h hy hx.1,hd'⟩
    intro t ht
    rw [pair_bracket h hb hy hx.1 ht.1,hx.2 _ (bracket_lie h ht.1 hy)]
  rw [← neg_sub,he,neg_zero]

end WY
end

noncomputable section
namespace WY
open WG

variable {k : Type} [Field k] [IsAlgClosed k] {n : ℕ} {G : Set (M k n)}
    {p : ℕ} [Fact p.Prime] [CharP k p]

def HasForm (G : Set (M k n)) :=
  ∃ b : Coeff k n, InvPair G b ∧ Perfect b (lie G) ∧ ∀ w, co G w → Perfect b (centerLie G w)

theorem rank_perfect (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hr : RankOne G) (hp : ¬ p ∣ Nat.card ↥(W G))
    {b : Coeff k n} (hb : InvPair G b) (htp : Perfect b (torLie G)) :
    Perfect b (lie G) := by
  intro a ha hk
  have hd : diag a := by
    intro i j hij
    by_contra hn
    obtain ⟨x,hx,hw,hne⟩ := KillsLie.weight h hb ⟨ha,hk⟩ hn
    obtain ⟨y,v,hy,_,he,hxy⟩ := rank_bracket h hi hc ht hm hr hx.1 hw hij hne
    have hz := hx.bracket_zero h hb htp hy (by rw [hxy]; exact diagonal_diag _)
    rw [hxy] at hz
    have hz' (r) : coVec v r = 0 := by
      have eq := congrArg (fun a : M k n => a r r) hz
      rwa [Matrix.diagonal_apply_eq,Matrix.zero_apply] at eq
    have htwo := two_diff he
    rw [hz',hz',sub_zero] at htwo
    have heq : p = 2 := two_char htwo.symm
    subst p
    exact hn (lie_diag_two h hi hc ht hm hp (rank_reflection h hi hc ht hm hr) a ha i j hij)
  exact htp a ⟨ha,hd⟩ (fun y hy => hk y hy.1)

theorem rank_form (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hr : RankOne G) (hp : ¬ p ∣ Nat.card ↥(W G))
    (hs : Restrict G) : HasForm G := by
  have hrr := rank_reflection h hi hc ht hm hr
  have hn := rank_nonzero h hi hc ht hm hr hp
  obtain ⟨b,hb,hb'⟩ := lie_form_of_reflection h hi hc ht hm hp hrr hs
  exact ⟨b,hb,rank_perfect h hi hc ht hm hr hp hb hb',
    fun w _ => center_perfect h hi hc ht hm hp hn hrr hb hb' w⟩

theorem rank_not_dvd (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hr : RankOne G) (hreg : RegularCentral G)
    (hf : HasForm G) : ¬ p ∣ Nat.card ↥(W G) := by
  obtain ⟨_,hb,hb',hz⟩ := hf
  exact not_dvd_of_form h hi hc ht hm (rank_singular (p:=p) h hi hc ht hm hr) hreg hb hb' hz

theorem rank_iff_form (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (hr : RankOne G) (hreg : RegularCentral G)
    (hs : ¬ p ∣ Nat.card ↥(W G) → Restrict G) :
    (¬ p ∣ Nat.card ↥(W G)) ↔ HasForm G :=
  ⟨fun hp => rank_form h hi hc ht hm hr hp (hs hp),rank_not_dvd h hi hc ht hm hr hreg⟩

end WY
end

end LiuWeyl
