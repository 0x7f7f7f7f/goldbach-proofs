import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.HighestWeight
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.OpenCell
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Conjugacy
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Restriction
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Reflections

/- 双边半不变多项式、正规化子与秩一分解。 -/

namespace LiuWeyl

noncomputable section
namespace WG
open WY MvPolynomial
variable {k : Type} [Field k] {n : ℕ}

theorem finite_test {ι B : Type} [CommRing B] [IsNoetherianRing B] (v : ι → B) :
    ∃ (s : Finset ι), ∀ (e : B →+* k), (∀ i ∈ s, e (v i) = 0) → ∀ i, e (v i) = 0 := by
  classical
  obtain ⟨s,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R:=B)
    (Set.range v)).mp (IsNoetherian.noetherian _)
  choose p hp using (fun a : ↥s => hs a.property)
  refine ⟨Finset.univ.image p,?_⟩
  intro e h i
  have hl : Submodule.span B (Set.range v) ≤ RingHom.ker e := by
    rw [he,Submodule.span_le]
    intro a ha
    let j : ↥s := ⟨a,ha⟩
    exact RingHom.mem_ker.mpr ((congrArg e (hp j).symm).trans
      (h _ (Finset.mem_image_of_mem p (Finset.mem_univ j))))
  exact RingHom.mem_ker.mp (hl (Submodule.subset_span (Set.mem_range_self i)))

theorem finite_probes (G : Set (M k n)) (f l : P k n) :
    ∃ s : Finset ↥G, ∀ (g t : M k n) (a b : k),
      (∀ x ∈ s, a * ev (x.val*g) f = b * ev (x.val*t) l) →
      ∀ x ∈ G, a * ev (x*g) f = b * ev (x*t) l := by
  let ι := Bool × Option (IX n)
  let B := MvPolynomial ι k
  let Y (i : Bool) : M B n := Matrix.of fun r j => X (i,some (r,j))
  let p (x : M k n) : B := X (true,none) * ev (x.map (algebraMap k B) * Y true) f -
    X (false,none) * ev (x.map (algebraMap k B) * Y false) l
  obtain ⟨s,hs⟩ := finite_test (k:=k) (fun x : ↥G => p x.val)
  refine ⟨s,?_⟩
  intro g t a b h x hx
  let w : ι → k
    | (true,none) => a
    | (false,none) => b
    | (true,some j) => coords g j
    | (false,some j) => coords t j
  let e : B →ₐ[k] k := aeval w
  have h1 : (Y true).map e = g := Matrix.ext fun i j => aeval_X w (true,some (i,j))
  have h2 : (Y false).map e = t := Matrix.ext fun i j => aeval_X w (false,some (i,j))
  have he (z : M k n) : e (p z) = 0 ↔ a * ev (z*g) f = b * ev (z*t) l := by
    unfold p
    rw [map_sub,map_mul,map_mul,ev_map,ev_map,Matrix.map_mul,Matrix.map_mul,h1,h2,
      map_base,show z.map (algebraMap k k) = z from rfl,sub_eq_zero]
    rw [show e (X (true,none)) = a from aeval_X w (true,none),
      show e (X (false,none)) = b from aeval_X w (false,none)]
  exact (he x).mp (hs e.toRingHom (fun i hi => (he _).mpr (h i hi)) ⟨x,hx⟩)

end WG
end

noncomputable section
namespace WG
open WY MvPolynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {ι : Type} {f l : P k n}

def values (f : P k n) (x : ι → ↥G) (s : ↥G × k) (i : ι) := s.2 * ev ((x i).val * s.1.val) f

theorem values_eq (f : P k n) (x : ι → ↥G) :
    values f x = WC.polyCone G (fun i => bind₁ (left (x i).val) f) := by
  funext s i
  rw [values,WC.polyCone,left_eval]
  rfl

def specializes (G : Set (M k n)) (f l : P k n) : Prop :=
  ∀ (ι : Type) [Fintype ι] (x : ι → ↥G) (p : MvPolynomial ι k),
    van (values f x) p → van (values l x) p

theorem nonzero_line [Infinite k] (x : ι → k) {p : MvPolynomial ι k}
    (a : k) (ha : eval (fun i => a*x i) p ≠ 0) :
    ∃ b : k, b ≠ 0 ∧ eval (fun i => b*x i) p ≠ 0 := by
  by_contra! hn
  have h : aeval (fun i => Polynomial.X * Polynomial.C (x i)) p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply ((Set.infinite_univ (α:=k)).sdiff (Set.finite_singleton 0)).mono
    intro t ht
    exact (WC.line_eval x p t).trans (hn t ht.2)
  apply ha
  exact (WC.line_eval x p a).symm.trans (by rw [h,Polynomial.eval_zero])

theorem double_specialize [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (hf : specializes G f l) (hl : specializes G l f) :
    ∃ g ∈ G, ∃ a : k, ∀ x ∈ G, ev x l = a * ev (x*g) f := by
  obtain ⟨s,hs⟩ := finite_probes G f l
  let x : ↥s → ↥G := Subtype.val
  have hp : WC.Param G (values f x) := ⟨_,by rw [values_eq]⟩
  obtain ⟨p,hp',ho⟩ := hp.open h hi hc
  have hn : ¬van (values l x) p := fun hz => hp' (hl _ x p hz)
  unfold van at hn
  push Not at hn
  obtain ⟨⟨t,c⟩,ht⟩ := hn
  obtain ⟨b,hb,he⟩ := nonzero_line (fun i => ev ((x i).val*t.val) l) (p:=p) c ht
  have hlim : limitOf (values f x) (values l x (t,b)) := fun q hq => hf _ x q hq _
  obtain ⟨⟨g,a⟩,e⟩ := ho _ hlim he
  have hall := hs g.val t.val a b (fun r hr => congrFun e ⟨r,hr⟩)
  refine ⟨t.val⁻¹*g.val,(h.group _ (h.group _ t.property).2.1).2.2 _ g.property,
    b⁻¹*a,?_⟩
  intro z hz
  have hz' := hall (z*t.val⁻¹) ((h.group _ hz).2.2 _ (h.group _ t.property).2.1)
  rw [Matrix.nonsing_inv_mul_cancel_right _ _ (h.det t.property),Matrix.mul_assoc] at hz'
  rw [mul_assoc,hz',inv_mul_cancel_left₀ hb]

end WG
end

noncomputable section
namespace WG
open WY WN
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ}
variable {f l : P k n}

theorem lower_high {u : M k n} (hu : Lower w u) : High (-w) 0 u := by
  intro i j hs
  simp only [Pi.neg_apply] at hs
  rw [hu i j (by omega),Matrix.one_apply_ne (fun e => by subst j;omega)]

theorem diag_high {t : M k n} (ht : diag t) (w : Fin n → ℤ) : High w 0 t :=
  fun i j hij => ht i j (fun e => by subst j;omega)

theorem minor_right {p : M k n} (hp : High (-w) 0 p) (x : M k n) :
    minor w (x*p) = minor w x * minor w p := by
  have ht : High w 0 p.transpose := by
    intro i j hij
    exact hp j i (by simp only [Pi.neg_apply];omega)
  have he (y : M k n) : minor w y.transpose = minor w y := by
    unfold minor
    exact Finset.prod_congr rfl fun _ _ => Matrix.det_transpose _
  rw [← he (x*p),Matrix.transpose_mul,ht.minor_mul,he,he,mul_comm]

theorem minor_ev (w : Fin n → ℤ) (x : M k n) :
    ev x (cellPoly w (1:M k n)) = minor w x := by
  rw [ev_self,cellPoly_eval,Matrix.one_mul,minor]

theorem minor_bi (w : Fin n → ℤ) : BiWeight G w (cellPoly w 1) := by
  refine ⟨by rw [minor_ev,minor_one],?_,?_⟩
  · intro p _ hp x _
    rw [minor_ev,minor_ev,minor_ev,hp.minor_mul]
  · intro p _ hp x _
    rw [minor_ev,minor_ev,minor_ev,minor_right hp]

theorem BiWeight.mul (hf : BiWeight G w f) (hl : BiWeight G w l) : BiWeight G w (f*l) := by
  refine ⟨by rw [map_mul,hf.one,hl.one,one_mul],?_,?_⟩
  · intro p hp h x hx
    rw [map_mul,hf.left _ hp h _ hx,hl.left _ hp h _ hx,map_mul,map_mul,mul_mul_mul_comm]
  · intro p hp h x hx
    rw [map_mul,hf.right _ hp h _ hx,hl.right _ hp h _ hx,map_mul,map_mul,mul_mul_mul_comm]

theorem BiWeight.nonzero (hf : BiWeight G w f) (h : GroupData G)
    {p : M k n} (hp : p ∈ G) (hu : High w 0 p) : ev p f ≠ 0 := by
  have e := hf.left _ hp hu _ (h.group _ hp).2.1
  rw [Matrix.mul_nonsing_inv _ (h.det hp),hf.one] at e
  exact left_ne_zero_of_mul ((ne_of_eq_of_ne e.symm one_ne_zero))

theorem BiWeight.lower_one [Infinite k] (hf : BiWeight G w f) (h : GroupData G)
    (hw : co G w) {u : M k n} (hu : Lower w u) (hg : u ∈ G) : ev u f = 1 := by
  have he (c : kˣ) : ev (scaled w u (c:k)) f = ev u f := by
    have h₁ := diag_high (pt_diag w c⁻¹) w
    have h₂ := diag_high (pt_diag w c) (-w)
    have ht : pt w c⁻¹ * pt w c = 1 := by
      rw [← WC.pt_inverse,Matrix.nonsing_inv_mul _ (h.det (hw c))]
    have e := hf.left _ (hw c⁻¹) h₁ _ (hw c)
    rw [ht,hf.one] at e
    have ev' : scaled w u (c:k) = pt w c⁻¹ * u * pt w c := scaled_base hu c
    rw [ev',hf.right _ (hw c) h₂ _ ((h.group _ (hw c⁻¹)).2.2 _ hg),
      hf.left _ (hw c⁻¹) h₁ _ hg,mul_right_comm,← e,one_mul]
  let p := ev (curve w u) f - Polynomial.C (ev u f)
  have hp (t : k) : Polynomial.aeval t p = ev (scaled w u t) f - ev u f := by
    unfold p
    rw [map_sub,ev_map,Polynomial.aeval_C,Algebra.algebraMap_self_apply,← curve_eval]
    rfl
  have hz : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply ((Set.infinite_univ (α:=k)).sdiff (Set.finite_singleton 0)).mono
    intro t ht
    let c := Units.mk0 t (show t ≠ 0 from ht.2)
    exact (hp t).trans (sub_eq_zero.mpr (he c))
  have h0 := hp 0
  rw [hz,map_zero,scaled_zero hu,hf.one,eq_comm,sub_eq_zero] at h0
  exact h0.symm

end WG
end

noncomputable section
namespace WG
open WY WN MvPolynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ} {f l : P k n}

theorem specialized_left (h : GroupData G) (hf : BiWeight G w f)
    (hs : specializes G f l) {p : M k n} (hp : p ∈ G) (hu : High w 0 p)
    {x : M k n} (hx : x ∈ G) : ev (p*x) l = ev p f * ev x l := by
  let r : Bool → ↥G := fun i => if i then ⟨p*x,(h.group _ hp).2.2 _ hx⟩ else ⟨x,hx⟩
  let q : MvPolynomial Bool k := X true - C (ev p f) * X false
  have hv : van (values f r) q := by
    intro s
    unfold q
    rw [map_sub,map_mul,eval_C,eval_X,eval_X]
    change s.2 * ev (p*x*s.1.val) f - ev p f * (s.2 * ev (x*s.1.val) f) = 0
    rw [Matrix.mul_assoc,hf.left _ hp hu _ ((h.group _ hx).2.2 _ s.1.property),mul_left_comm,
      sub_self]
  have e := hs Bool r q hv (⟨1,h.one⟩,1)
  unfold q at e
  rw [map_sub,map_mul,eval_C,eval_X,eval_X,sub_eq_zero] at e
  change 1 * ev (p*x*1) l = ev p f * (1 * ev (x*1) l) at e
  simpa using e

theorem on_cells (h : GroupData G) (hi : irred G) {ι : Type} [Fintype ι] (w : Fin n → ℤ)
    (x : ι → ↥G) (p : MvPolynomial ι k)
    (hall : ∀ g ∈ G, (∀ i, OpenCell w ((x i).val*g)) → ∀ b : k,
      eval (fun i => b * ev ((x i).val*g) f) p = 0) :
    van (values f x) p := by
  have hn : ¬ zero G (∏ i, cellPoly w (x i).val) := by
    apply irr_prod hi _ _ ⟨1,h.one⟩
    intro i _ hz
    exact (cell_open w _ _).mpr
      (by rw [Matrix.mul_nonsing_inv _ (h.det (x i).property)]; exact open_cell_one w)
      (hz _ (h.group _ (x i).property).2.1)
  rintro ⟨g,b⟩
  let q : P k n := aeval (fun i => C b * bind₁ (left (x i).val) f) p
  have he (z : M k n) : eval (coords z) q = eval (fun i => b * ev ((x i).val*z) f) p := by
    unfold q
    rw [← ev_self,WG.eval_map]
    congr 2
    funext i
    rw [map_mul,left_eval]
    have he' : ev z (C b) = b := by simp [ev]
    rw [he']
    rfl
  change eval (fun i => b * ev ((x i).val*g.val) f) p = 0
  rw [← he]
  refine irr_cut hi hn (g:=q) ?_ _ g.property
  intro z hz
  rw [he]
  apply hall z hz.1
  have hm := hz.2
  rw [ev_self,map_prod,Finset.prod_ne_zero_iff] at hm
  exact fun i => (cell_open w _ _).mp (hm i (Finset.mem_univ _))

theorem gauss [Infinite k] (h : GroupData G) (hc : closed G) (hw : co G w)
    {x : M k n} (hx : x ∈ G) (he : OpenCell w x) :
    ∃ p u, p ∈ G ∧ u ∈ G ∧ High w 0 p ∧ Lower w u ∧ x = p*u := by
  obtain ⟨q,u,hq,hu,e,hq',hu',hqg,hug⟩ := big_cell h hw x (rational_point hx)
    (h.group _ hx).1 he
  have hg := hc q hq' hqg
  exact ⟨q⁻¹,u,(h.group _ hg).2.1,hc u hu' hug,hq.inv hq',hu,
    by rw [← e,Matrix.nonsing_inv_mul_cancel_left _ _ (h.det hg)]⟩

end WG
end

noncomputable section
namespace WG
open WY WN Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ} {f l : P k n}

theorem prodG (h : GroupData G) {x y : M k n} (hx : x ∈ G) (hy : y ∈ G) : x*y ∈ G :=
  (h.group _ hx).2.2 _ hy

theorem back_curve [Infinite k] (h : GroupData G) (hc : closed G) (hw : co G w)
    (hf : BiWeight G w f) (hs : specializes G f l) {z : M k n} (hz : z ∈ G)
    {x : M k n} (hx : x ∈ G) (he : OpenCell w x) :
    ∃ q : k[X], q.eval 0 = ev x f * ev z l ∧
      ∀ t : kˣ, ev (x*(pt w t*z)) l = ev (pt w t) f * q.eval (t:k) := by
  obtain ⟨p,u,hp,hg,hp',hu,rfl⟩ := gauss h hc hw hx he
  let q := C (ev p f) * ev (curve w u * z.map (algebraMap k k[X])) l
  have eq (a : k) : q.eval a = ev p f * ev (scaled w u a * z) l := by
    change aeval a q = _
    unfold q
    rw [map_mul,aeval_C,Algebra.algebraMap_self_apply,ev_map,Matrix.map_mul,map_base,← curve_eval]
    rfl
  refine ⟨q,?_,?_⟩
  · rw [eq,scaled_zero hu,Matrix.one_mul,hf.left _ hp hp' _ hg,hf.lower_one h hw hu hg,mul_one]
  intro t
  have e (t : kˣ) : scaled w u (t:k) = pt w t⁻¹ * u * pt w t := scaled_base hu t
  have hy := prodG h (prodG h (prodG h (hw t⁻¹) hg) (hw t)) hz
  have het : p*u*(pt w t*z) = p*pt w t * (pt w t⁻¹*u*pt w t*z) := by
    rw [← WC.pt_inverse]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ (h.det (hw t))]
  rw [eq,e,het,specialized_left h hf hs (prodG h hp (hw t))
    (hp'.mul (diag_high (pt_diag _ _) w)) hy,hf.left _ hp hp' _ (hw t)]
  ring

theorem back_specializes [Infinite k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (hw : co G w) (hf : BiWeight G w f) (hs : specializes G f l)
    {z : M k n} (hz : z ∈ G) (hn : ev z l ≠ 0) : specializes G l f := by
  intro ι _ x p hp
  apply on_cells h hi w
  intro g hg ho b
  choose q hq he using fun i => back_curve h hc hw hf hs hz
    (prodG h (x i).property hg) (ho i)
  let a : ι → k[X] := fun i => C (b * (ev z l)⁻¹) * q i
  have ha : ∀ t : kˣ, limitOf (values l x) (fun i => (a i).eval (t:k)) := by
    intro t
    let c := b * (ev z l)⁻¹ * (ev (pt w t) f)⁻¹
    let y : ↥G := ⟨g*(pt w t*z),prodG h hg (prodG h (hw t) hz)⟩
    have hall : (fun i => (a i).eval (t:k)) = values l x (y,c) := by
      funext i
      have ht := hf.nonzero h (hw t) (diag_high (pt_diag _ _) w)
      change (C _ * q i).eval _ = c * ev ((x i).val*(g*(pt w t*z))) l
      rw [eval_mul,eval_C,← Matrix.mul_assoc,he i t]
      unfold c
      rw [mul_assoc _ (ev (pt w t) f)⁻¹,inv_mul_cancel_left₀ ht]
    rw [hall]
    exact WC.limit_self _ _
  have hh : (fun i => (a i).eval 0) = fun i => b * ev ((x i).val*g) f := by
    funext i
    simp only [a,eval_mul,eval_C,hq]
    rw [mul_comm (ev ((x i).val*g) f),← mul_assoc,mul_assoc b,inv_mul_cancel₀ hn,mul_one]
  rw [← hh]
  exact WC.limit_zero a ha p hp

theorem closed_line [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (hw : co G w) (hf : BiWeight G w f) (hs : specializes G f l)
    (hn : ¬zero G l) :
    ∃ g ∈ G, ∃ a : k, a ≠ 0 ∧ ∀ x ∈ G, ev x l = a * ev (x*g) f := by
  unfold zero at hn
  push Not at hn
  obtain ⟨z,hz,he⟩ := hn
  rw [← ev_self] at he
  obtain ⟨g,hg,a,ha⟩ := double_specialize h hi hc hs (back_specializes h hi hc hw hf hs hz he)
  exact ⟨g,hg,a,fun e => he (by rw [ha _ hz,e,zero_mul]),ha⟩

end WG
end

noncomputable section
namespace WG
open WY WN
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w : Fin n → ℤ} {f l : P k n}

def Stabilizer (G : Set (M k n)) (f : P k n) :=
  {s | s ∈ G ∧ ∀ x ∈ G, ev (x*s) f = ev x f * ev s f}

theorem stab_nz (h : GroupData G) (hf : BiWeight G w f) {s : M k n}
    (hs : s ∈ Stabilizer G f) : ev s f ≠ 0 := by
  have e := hs.2 _ (h.group _ hs.1).2.1
  rw [Matrix.nonsing_inv_mul _ (h.det hs.1),hf.one] at e
  exact right_ne_zero_of_mul (ne_of_eq_of_ne e.symm one_ne_zero)

theorem stab_group (h : GroupData G) (hf : BiWeight G w f) : GroupData (Stabilizer G f) := by
  constructor
  · exact ⟨h.one,fun _ _ => by rw [Matrix.mul_one,hf.one,mul_one]⟩
  intro s hs
  obtain ⟨hu,hi,hm⟩ := h.group _ hs.1
  refine ⟨hu,⟨hi,?_⟩,?_⟩
  · intro x hx
    have e := hs.2 _ (prodG h hx hi)
    have e' := hs.2 _ hi
    rw [Matrix.nonsing_inv_mul _ (h.det hs.1),hf.one] at e'
    apply mul_right_cancel₀ (stab_nz h hf hs)
    rw [← e,Matrix.nonsing_inv_mul_cancel_right _ _ (h.det hs.1),mul_assoc,← e',mul_one]
  · intro t ht
    refine ⟨hm _ ht.1,fun x hx => ?_⟩
    rw [← Matrix.mul_assoc,ht.2 _ (prodG h hx hs.1),ht.2 _ hs.1,hs.2 _ hx,mul_assoc]

theorem stab_closed (hc : closed G) (f : P k n) : closed (Stabilizer G f) := by
  intro s hu hp
  refine ⟨hc s hu (fun q hq => hp _ fun _ hx => hq _ hx.1),?_⟩
  intro x hx
  let p := MvPolynomial.bind₁ (left x) f - MvPolynomial.C (ev x f) * f
  have he (y : M k n) : ev y p = ev (x*y) f - ev x f * ev y f := by
    unfold p
    rw [map_sub,map_mul,left_eval,show x.map (algebraMap k k) = x from rfl]
    simp [ev]
  apply sub_eq_zero.mp
  rw [← he]
  apply hp
  intro y hy
  rw [← ev_self,he,hy.2 x hx,sub_self]

def eigen (G : Set (M k n)) (l : P k n) (t : M k n) :=
  ∃ a : k, ∀ x ∈ G, ev (x*t) l = a * ev x l

theorem eigen_normal [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (hT : ToriConj G) (hw : co G w) (hf : BiWeight G w f) (hs : specializes G f l)
    (hn : ¬zero G l) (ht : ∀ t, T G t → eigen G l t) :
    ∃ z, normal G z ∧ ev z l ≠ 0 := by
  obtain ⟨g,hg,a,ha,he⟩ := closed_line h hi hc hw hf hs hn
  have hgi := (h.group _ hg).2.1
  have hgT (t : M k n) (ht' : T G t) : g⁻¹*t*g ∈ Stabilizer G f := by
    obtain ⟨b,hb⟩ := ht t ht'
    have hbx (x) (hx : x ∈ G) : ev (x*(g⁻¹*t*g)) f = ev x f * b := by
      have e := hb _ (prodG h hx hgi)
      rw [he _ (prodG h (prodG h hx hgi) ht'.1),he _ (prodG h hx hgi),
        Matrix.nonsing_inv_mul_cancel_right _ _ (h.det hg),
        Matrix.mul_assoc x g⁻¹ t,Matrix.mul_assoc x,
        mul_left_comm b,mul_comm b] at e
      exact mul_left_cancel₀ ha e
    refine ⟨prodG h (prodG h hgi ht'.1) hg,fun x hx => ?_⟩
    have e := hbx _ h.one
    rw [Matrix.one_mul,hf.one,one_mul] at e
    rw [hbx _ hx,e]
  obtain ⟨s,hs,hz⟩ := hT (Stabilizer G f) (fun _ h => h.1) (stab_group h hf)
    (stab_closed hc f) (fun t ht' => ⟨ht'.1,hf.right _ ht'.1 (diag_high ht'.2 _)⟩)
    _ hg hgT
  have hi' := h.norm_inv hz
  refine ⟨_,hi',?_⟩
  have hst := (stab_group h hf).group _ hs
  rw [he _ hi'.1,Matrix.mul_inv_rev,Matrix.nonsing_inv_mul_cancel_right _ _ (h.det hg)]
  exact mul_ne_zero ha (stab_nz h hf hst.2.1)

end WG
end

noncomputable section
namespace WG
open WY MvPolynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {f l : P k n}

def ofWeight (p : P k n) (m : ℤ) (w : Fin n → ℤ) : Prop :=
  ∀ (x : M k n) (c : kˣ), ev (x*pt w c) p = ((c^m : kˣ) : k) * ev x p

def pureWeight (p : P k n) := ∀ w, ∃ m, ofWeight p m w

theorem pure_expansion (l : P k n) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → P k n), l = ∑ i, p i ∧ ∀ i, pureWeight (p i) := by
  classical
  induction l using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Unit,inferInstance,fun _ => C a,by simp,fun _ _ => ⟨0,?_⟩⟩
    intro x c
    simp [ev]
  | add f g hf hg =>
    obtain ⟨ι,_,p,hp,hp'⟩ := hf
    obtain ⟨κ,_,q,hq,hq'⟩ := hg
    refine ⟨ι ⊕ κ,inferInstance,Sum.elim p q,?_,?_⟩
    · rw [Fintype.sum_sum_type,hp,hq]
      rfl
    · rintro (i|i)
      · exact hp' i
      · exact hq' i
  | mul_X f j hf =>
    obtain ⟨ι,_,p,hp,hp'⟩ := hf
    refine ⟨ι,inferInstance,fun i => p i * X j,by rw [hp,Finset.sum_mul],?_⟩
    intro i w
    obtain ⟨m,hm⟩ := hp' i w
    refine ⟨m+w j.2,fun x c => ?_⟩
    have he (z : M k n) : ev (k:=k) z (X j) = z j.1 j.2 := aeval_X (coords z) j
    rw [map_mul,hm x c,map_mul,he,he,pt,Matrix.mul_diagonal,zpow_add,Units.val_mul]
    ring

theorem specializes.congr (h : GroupData G) (hs : specializes G f l)
    {r : P k n} (e : ∀ x ∈ G, ev x r = ev x l) : specializes G f r := by
  intro ι _ x q hv s
  have he : values r x s = values l x s :=
    funext fun i => congrArg (s.2 * ·) (e _ (prodG h (x i).property s.1.property))
  rw [he]
  exact hs ι x q hv s

theorem specializes.trans (h₁ : specializes G f l) {q : P k n} (h₂ : specializes G l q) :
    specializes G f q := fun ι _ x p h => h₂ ι x p (h₁ ι x p h)

theorem spec_self (G : Set (M k n)) (f : P k n) : specializes G f f :=
  fun _ _ _ _ h => h

theorem spec_shift (h : GroupData G) (f : P k n) {g : M k n} (hg : g ∈ G) :
    specializes G f (bind₁ (right g) f) := by
  intro ι _ x p hp s
  let t : ↥G × k := (⟨s.1.val*g,prodG h s.1.property hg⟩,s.2)
  have he : values (bind₁ (right g) f) x s = values f x t := by
    funext i
    rw [values,right_eval,show g.map (algebraMap k k) = g from rfl,Matrix.mul_assoc]
    rfl
  rw [he]
  exact hp t

end WG
end

noncomputable section
namespace WG
open WY Polynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {v : Fin n → ℤ}
    {f l : P k n} {m : ℤ} {ι : Type}

def leadAt (G : Set (M k n)) (v : Fin n → ℤ) (l : P k n) (m : ℤ) (r : P k n) :=
  ∀ x ∈ G, ∃ q : k[X], q.eval 0 = ev x r ∧
    ∀ c : kˣ, ev (x*pt v c) l = ((c^m : kˣ) : k) * q.eval (c:k)

def bottomPart (s : Finset ι) (p : ι → P k n) (d : ι → ℤ) (m : ℤ) :=
  ∑ i ∈ s.filter (fun i => d i = m), p i

theorem bottom_weight (s : Finset ι) (p : ι → P k n) (d : ι → ℤ) (m : ℤ)
    (hp : ∀ i, ofWeight (p i) (d i) v) : ofWeight (bottomPart s p d m) m v := by
  intro x c
  rw [bottomPart,map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [hp i x c,(Finset.mem_filter.mp hi).2]

theorem lead_part (s : Finset ι) (p : ι → P k n) (d : ι → ℤ) (m : ℤ)
    (hp : ∀ i, ofWeight (p i) (d i) v) (hd : ∀ i ∈ s, m ≤ d i) :
    leadAt G v (∑ i ∈ s, p i) m (bottomPart s p d m) := by
  intro x _
  refine ⟨∑ i ∈ s, C (ev x (p i)) * X^(d i - m).toNat,?_,?_⟩
  · rw [eval_finsetSum,bottomPart,map_sum,Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [eval_mul,eval_C,eval_pow,eval_X]
    by_cases h : d i = m
    · simp [h]
    · have := hd i hi
      rw [zero_pow (by omega : (d i - m).toNat ≠ 0),mul_zero,ite_eq_right h]
  intro c
  rw [map_sum,eval_finsetSum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hp i x c,eval_mul,eval_C,eval_pow,eval_X,← Units.val_pow_eq_pow_val,← zpow_natCast,
    Int.toNat_of_nonneg (sub_nonneg.mpr (hd i hi)),mul_comm (ev x _),← mul_assoc,
    ← Units.val_mul,← zpow_add,add_sub_cancel]

theorem leadAt.specialize [Infinite k] (h : GroupData G) (hv : co G v)
    {r : P k n} (he : leadAt G v l m r) : specializes G l r := by
  intro ξ _ x p hp s
  choose q hq hc using fun i => he _ (prodG h (x i).property s.1.property)
  let a := fun i => C s.2 * q i
  have h0 : values r x s = fun i => (a i).eval 0 := by
    funext i
    simp only [values,a,eval_mul,eval_C,hq]
  rw [h0]
  refine WC.limit_zero a ?_ p hp
  intro c
  let b : k := ((c^m : kˣ) : k)
  let t : ↥G × k := (⟨s.1.val*pt v c,prodG h s.1.property (hv c)⟩,s.2*b⁻¹)
  have e : (fun i => (a i).eval (c:k)) = values l x t := by
    funext i
    change (C s.2 * q i).eval _ = s.2*b⁻¹ * ev ((x i).val*(s.1.val*pt v c)) l
    rw [eval_mul,eval_C,← Matrix.mul_assoc,hc,mul_assoc,inv_mul_cancel_left₀
      (show b ≠ 0 from (c^m).ne_zero)]
  rw [e]
  exact WC.limit_self _ _

end WG
end

noncomputable section
namespace WG
open WY
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {v : Fin n → ℤ}
    {l f : P k n} {ι : Type}

def agrees (G : Set (M k n)) (f g : P k n) := ∀ x ∈ G, ev x f = ev x g

theorem min_packet (Q : P k n → Prop) (hl : Q l) :
    ∃ (ι : Type) (p : ι → P k n) (s : Finset ι),
      (∀ i, pureWeight (p i)) ∧ Q (∑ i ∈ s, p i) ∧
      ∀ t ⊆ s, Q (∑ i ∈ t, p i) → t = s := by
  classical
  obtain ⟨ι,_,p,rfl,hp⟩ := pure_expansion l
  let F := (Finset.univ : Finset ι).powerset.filter fun s => Q (∑ i ∈ s,p i)
  obtain ⟨s,hs,hm⟩ := Finset.exists_min_image F Finset.card
    ⟨Finset.univ,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl,hl⟩⟩
  refine ⟨ι,p,s,hp,(Finset.mem_filter.mp hs).2,?_⟩
  intro t ht hq
  exact Finset.eq_of_subset_of_card_le ht (hm t (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),hq⟩))

theorem min_weight (Q : P k n → Prop)
    (hq : ∀ a b, agrees G a b → Q a → Q b)
    (hn : ∀ a, Q a → ¬zero G a)
    (p : ι → P k n) (s : Finset ι) (hp : ∀ i, pureWeight (p i))
    (hs : Q (∑ i ∈ s, p i)) (hm : ∀ t ⊆ s, Q (∑ i ∈ t, p i) → t = s)
    (v : Fin n → ℤ) :
    ∃ (m : ℤ) (r : P k n), leadAt G v (∑ i ∈ s, p i) m r ∧
      ofWeight r m v ∧ ¬zero G r ∧ (Q r → r = ∑ i ∈ s, p i) := by
  classical
  have hne : s.Nonempty := by
    by_contra! he
    exact hn _ hs (fun _ _ => by rw [he, Finset.sum_empty, map_zero])
  choose d hd using fun i => hp i v
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image s d hne
  let t := s.filter (fun i => d i = d a)
  have hsub : t ⊆ s := Finset.filter_subset _ _
  have hat : a ∈ t := Finset.mem_filter.mpr ⟨ha,rfl⟩
  refine ⟨d a,bottomPart s p d (d a),lead_part s p d _ hd hmin,bottom_weight s p d _ hd,?_,?_⟩
  · intro hz
    have he : agrees G (∑ i ∈ s,p i) (∑ i ∈ s \ t,p i) := by
      intro x hx
      have ht : ev x (∑ i ∈ t,p i) = 0 := (ev_self _ _).trans (hz x hx)
      have e := congrArg (ev x) (Finset.sum_sdiff hsub (f:=p))
      rwa [map_add,ht,add_zero,eq_comm] at e
    have ee := hm (s \ t) Finset.sdiff_subset (hq _ _ he hs)
    exact (Finset.mem_sdiff.mp (show a ∈ s \ t by rw [ee];exact ha)).2 hat
  · intro hr
    exact congrArg (fun b => ∑ i ∈ b,p i) (hm t hsub hr)

theorem lead_nonzero (hl : ¬zero G l) (v : Fin n → ℤ)
    (h : GroupData G) (hv : co G v) :
    ∃ (m : ℤ) (r : P k n), leadAt G v l m r ∧ ofWeight r m v ∧ ¬zero G r := by
  obtain ⟨ι,p,s,hp,hs,hm⟩ := min_packet (agrees G l) (l:=l) (fun _ _ => rfl)
  obtain ⟨m,r,he,hv',hn,_⟩ := min_weight (G:=G) (agrees G l)
    (fun _ _ e h x hx => (h _ hx).trans (e x hx))
    (fun _ h hz => hl (fun x hx => (ev_self _ _).symm.trans
      ((h x hx).trans ((ev_self _ _).trans (hz x hx))))) p s hp hs hm v
  refine ⟨m,r,?_,hv',hn⟩
  intro x hx
  obtain ⟨q,hq,hq'⟩ := he x hx
  exact ⟨q,hq,fun c => (hs _ (prodG h hx (hv c))).trans (hq' c)⟩

end WG
end

noncomputable section
namespace WG
open WY WC Polynomial

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {v w : Fin n → ℤ}
    {l f r : P k n} {m : ℤ}

theorem tor_eigen (h : GroupData G) (ht : torusParam G)
    (he : ∀ w, co G w → ∃ m, ofWeight l m w) {t : M k n} (hu : T G t) : eigen G l t := by
  obtain ⟨d,a,z,hz,hz'⟩ := ht _ hu
  let g (s : Finset (Fin d)) := Matrix.diagonal (fun i => ∏ j ∈ s, ((a j ^ z j i : kˣ) : k))
  have step (s : Finset (Fin d)) : g s ∈ G ∧ eigen G l (g s) := by
    induction s using Finset.induction_on with
    | empty =>
      have ho : g ∅ = 1 := by simp [g]
      rw [ho]
      exact ⟨h.one,1,fun _ _ => by rw [Matrix.mul_one,one_mul]⟩
    | @insert i s hi ih =>
      obtain ⟨hg,b,hb⟩ := ih
      obtain ⟨m,hm⟩ := he _ (hz i)
      have hi' : g (insert i s) = pt (z i) (a i) * g s := by
        simp only [g,pt,Matrix.diagonal_mul_diagonal,Finset.prod_insert hi]
      rw [hi']
      refine ⟨prodG h (hz i _) hg,b * ((a i^m : kˣ) : k),fun x hx => ?_⟩
      rw [← Matrix.mul_assoc,hb _ (prodG h hx (hz i _)),hm,mul_assoc]
  have e : t = g Finset.univ := by
    rw [diag_eq hu.2]
    simp only [hz',g]
  rw [e]
  exact (step _).2

theorem leadAt.normal_zero [Infinite k] (h : GroupData G) (hv : co G v)
    (he : leadAt G v l m r) (hz : ∀ z, normal G z → ev z l = 0) :
    ∀ z, normal G z → ev z r = 0 := by
  intro z hn
  obtain ⟨p,hp,hp'⟩ := he _ hn.1
  have h0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply ((Set.infinite_univ (α:=k)).sdiff (Set.finite_singleton 0)).mono
    intro t ht
    let a := Units.mk0 t (show t ≠ 0 from ht.2)
    have e := hp' a
    rw [hz _ (h.norm_mul hn (T_normal h ⟨hv a,pt_diag _ _⟩)),eq_comm] at e
    exact (mul_eq_zero.mp e).resolve_left (a^m).ne_zero
  rw [← hp,h0,eval_zero]

theorem normal_test [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hT : ToriConj G) (hw : co G w) (hf : BiWeight G w f)
    (hl : specializes G f l) (hn : ¬zero G l) : ∃ z, normal G z ∧ ev z l ≠ 0 := by
  by_contra! hz
  let Q := fun a => specializes G f a ∧ ¬zero G a ∧ ∀ z, normal G z → ev z a = 0
  obtain ⟨ι,p,s,hp,hs,hmin⟩ := min_packet Q (l:=l) ⟨hl,hn,hz⟩
  have he (a b) (e : agrees G a b) (ha : Q a) : Q b := by
    refine ⟨specializes.congr h ha.1 (fun x hx => (e x hx).symm),?_,?_⟩
    · intro hb
      exact ha.2.1 (fun x hx => (ev_self _ _).symm.trans ((e x hx).trans
        ((ev_self _ _).trans (hb x hx))))
    · intro z hZ
      rw [← e z hZ.1,ha.2.2 _ hZ]
  have htor : ∀ t, T G t → eigen G (∑ i ∈ s,p i) t := by
    intro t ht'
    refine tor_eigen h ht ?_ ht'
    intro v hv
    obtain ⟨m,r,hr,hr',hrn,hm⟩ := min_weight Q he (fun _ ha => ha.2.1) p s hp hs hmin v
    have e := hm ⟨hs.1.trans (hr.specialize h hv),hrn,hr.normal_zero h hv hs.2.2⟩
    exact ⟨m,e ▸ hr'⟩
  obtain ⟨z,hz',hne⟩ := eigen_normal h hi hc hT hw hf hs.1 hs.2.1 htor
  exact hne (hs.2.2 z hz')

end WG
end

noncomputable section
namespace WG
open WY WC Polynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {v w : Fin n → ℤ}
    {f : P k n}

def adapted (G : Set (M k n)) (v : Fin n → ℤ) (f : P k n) (g z : M k n) :=
  ∀ x ∈ G, ∃ p : k[X], ∀ c : kˣ,
    ev (x*(pt v c*g)) f = ev (ad z (pt v c)) f * p.eval (c:k)

theorem ad_swap (h : GroupData G) {z : M k n} (hz : z ∈ G) (t : M k n) :
    z*t = ad z t * z := by
  rw [ad,Matrix.nonsing_inv_mul_cancel_right _ _ (h.det hz)]

theorem winner [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hT : ToriConj G) (hw : co G w) (hf : BiWeight G w f)
    (hv : co G v) {g : M k n} (hg : g ∈ G) :
    ∃ z, normal G z ∧ ev (z*g) f ≠ 0 ∧ adapted G v f g z := by
  let l := MvPolynomial.bind₁ (right g) f
  have he (x : M k n) : ev x l = ev (x*g) f := by unfold l;rw [right_eval];rfl
  have hn : ¬zero G l := by
    intro hz
    have e := hz _ (h.group _ hg).2.1
    rw [← ev_self,he,Matrix.nonsing_inv_mul _ (h.det hg),hf.one] at e
    exact one_ne_zero e
  obtain ⟨m,r,hr,hrw,hrn⟩ := lead_nonzero hn v h hv
  have hs : specializes G f r := (spec_shift h f hg).trans (hr.specialize h hv)
  obtain ⟨z,hz,hnz⟩ := normal_test h hi hc ht hT hw hf hs hrn
  have hzT (c : kˣ) : T G (ad z (pt v c)) := hz.2.1 _ ⟨hv c,pt_diag _ _⟩
  have eq (c : kˣ) : ((c^m : kˣ) : k) = ev (ad z (pt v c)) f := by
    apply mul_right_cancel₀ hnz
    rw [← hrw z c,ad_swap h hz.1,specialized_left h hf hs (hzT c).1
      (diag_high (hzT c).2 _) hz.1]
  refine ⟨z,hz,?_,?_⟩
  · obtain ⟨p,hp,hp'⟩ := hr _ hz.1
    intro he'
    have h0 : p = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      apply ((Set.infinite_univ (α:=k)).sdiff (Set.finite_singleton (0:k))).mono
      intro t ht'
      let c := Units.mk0 t (show t ≠ 0 from ht'.2)
      have e := hp' c
      rw [he,ad_swap h hz.1,Matrix.mul_assoc,
        hf.left _ (hzT c).1 (diag_high (hzT c).2 _) _ (prodG h hz.1 hg),
        he',mul_zero,eq_comm] at e
      exact (mul_eq_zero.mp e).resolve_left (c^m).ne_zero
    exact hnz (by rw [← hp,h0,eval_zero])
  · intro x hx
    obtain ⟨p,_,hp⟩ := hr _ hx
    refine ⟨p,fun c => ?_⟩
    rw [← Matrix.mul_assoc,← he,hp,eq]

end WG
end

noncomputable section
namespace WG
open WY WN WC Polynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w v : Fin n → ℤ}
    {u z : M k n} {f : P k n}

theorem General.coord (hw : General G w) (ht : torusParam G)
    {t : M k n} (hT : T G t) (i j : Fin n) (he : w i = w j) : t i i = t j j := by
  obtain ⟨r,a,v,hv,e⟩ := ht t hT
  rw [e,e]
  exact Finset.prod_congr rfl fun l _ => by rw [hw.2 i j he _ (hv l)]

theorem open_comm [Infinite k] (h : GroupData G) (hc : closed G)
    (ht : torusParam G) (hw : General G w) (hz : normal G z) (hu : u ∈ G)
    (he : OpenCell w (z*u)) {t : M k n} (hT : T G t) (hut : Commute u t) :
    Commute z t := by
  obtain ⟨p,l,hp,hl,hp',hl',e⟩ := gauss h hc hw.1 (prodG h hz.1 hu) he
  have hT' : T G (ad z t) := hz.2.1 _ hT
  have hr : p*l*t = ad z t * (p*l) := by
    rw [← e,Matrix.mul_assoc,hut.eq,← Matrix.mul_assoc,ad_swap h hz.1,Matrix.mul_assoc]
  have eq : l*t*l⁻¹ = p⁻¹*ad z t*p := by
    have hr' := congrArg (fun a => p⁻¹*a*l⁻¹) hr
    simp only [Matrix.mul_assoc] at hr'
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ (h.det hp),
      Matrix.mul_nonsing_inv _ (h.det hl), Matrix.mul_one] at hr'
    simpa only [Matrix.mul_assoc] using hr'
  have et : t = ad z t := by
    apply diag_ext hT.2 hT'.2
    intro i
    have hll := lower_high hl'
    rw [← high_diag_conj hT.2 (fun a b (e : (-w) a = (-w) b) =>
      hw.coord ht hT a b (neg_injective e)) hll (hll.inv (h.group _ hl).1)
      (Matrix.mul_nonsing_inv _ (h.det hl)) i i rfl,eq]
    exact high_diag_conj hT'.2 (hw.coord ht hT') (hp'.inv (h.group _ hp).1) hp'
      (Matrix.nonsing_inv_mul _ (h.det hp)) _ _ rfl
  exact (ad_swap h hz.1 t).trans (congrArg (fun a => a*z) et.symm)

theorem open_fixed [Infinite k] (h : GroupData G) (hc : closed G)
    (ht : torusParam G) (hw : General G w) (hz : normal G z) (hu : u ∈ G)
    (he : OpenCell w (z*u)) (hv : co G v) (hb : block v u) : block v z⁻¹ := by
  have hz' : block v z := block_commute.mpr fun c =>
    open_comm h hc ht hw hz hu he ⟨hv c,pt_diag _ _⟩ (block_commute.mp hb c)
  exact ((levi_group h v).group _ ⟨hz.1,hz'⟩).2.1.2

end WG
end

noncomputable section
namespace WG
open WY WN Polynomial

variable {k : Type} [Field k] {n : ℕ} {v : Fin n → ℤ} {u : M k n}

theorem poly_units [Infinite k] {p q : k[X]}
    (h : ∀ c : kˣ, p.eval (c:k) = q.eval (c:k)) : p = q := by
  apply eq_of_infinite_eval_eq
  apply ((Set.infinite_univ (α:=k)).sdiff (Set.finite_singleton 0)).mono
  exact fun _ ht => h (Units.mk0 _ ht.2)

theorem bounded_poly [Infinite k] (p q : k[X])
    (h : ∀ c : kˣ, p.eval (c:k)⁻¹ = q.eval (c:k)) : p.natDegree = 0 := by
  by_contra hn
  have he : Polynomial.reflect p.natDegree p = X^p.natDegree * q := by
    apply poly_units
    intro c
    rw [WC.reflect_eval _ _ le_rfl c,h c,eval_mul,eval_pow,eval_X]
  have hp : p ≠ 0 := fun e => hn (by rw [e,natDegree_zero])
  have hc := congrArg (fun f : k[X] => f.eval 0) he
  change eval 0 _ = eval 0 _ at hc
  rw [eval_mul,eval_pow,eval_X,zero_pow hn,zero_mul,← coeff_zero_eq_eval_zero,
    coeff_reflect,revAt_zero] at hc
  exact (leadingCoeff_ne_zero.mpr hp) hc

theorem bounded_factor [Infinite k] (p q r : k[X]) (hp : p.eval 0 ≠ 0)
    (h : ∀ c : kˣ, (p*q).eval (c:k)⁻¹ = r.eval (c:k)) : q.eval 1 = q.eval 0 := by
  have hh := bounded_poly (p*q) r h
  have hp' : p ≠ 0 := fun e => hp (by rw [e,eval_zero])
  by_cases he : q = 0
  · rw [he,eval_zero,eval_zero]
  rw [natDegree_mul hp' he] at hh
  rw [eq_C_of_natDegree_le_zero (show q.natDegree ≤ 0 by omega),eval_C,eval_C]

theorem high_lower {a : Fin n → ℤ} (hu : High a 1 (u-1)) : Lower (-a) u := by
  intro i j hij
  simp only [Pi.neg_apply] at hij
  exact sub_eq_zero.mp (hu i j (by omega))

def on_curve (v : Fin n → ℤ) (x u : M k n) (f : P k n) :=
  ev (x.map (algebraMap k k[X]) * curve v u) f

theorem on_curve_eval (v : Fin n → ℤ) (x u : M k n) (f : P k n) (a : k) :
    (on_curve v x u f).eval a = ev (x * scaled v u a) f := by
  change aeval a _ = _
  unfold on_curve
  rw [ev_map,Matrix.map_mul,map_base,← curve_eval]
  rfl

theorem on_curve_zero (hu : Lower v u) (x : M k n) (f : P k n) :
    (on_curve v x u f).eval 0 = ev x f := by
  rw [on_curve_eval,scaled_zero hu,Matrix.mul_one]

theorem on_curve_one (v : Fin n → ℤ) (x u : M k n) (f : P k n) :
    (on_curve v x u f).eval 1 = ev (x*u) f := by
  have he : scaled v u 1 = u := by ext i j; simp [scaled]
  rw [on_curve_eval,he]

end WG
end

noncomputable section
namespace WG
open WY WN WC Polynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w v : Fin n → ℤ}
    {u z : M k n} {f : P k n}

theorem adapted_diag (h : GroupData G) (hf : BiWeight G w f)
    (hv : co G v) (hu : u ∈ G) (hl : Lower v u) (hz : T G z)
    (ha : adapted G v f u z) {x : M k n} (hx : x ∈ G) :
    ∃ p : k[X], ∀ c : kˣ, ev (x * scaled v u (c:k)⁻¹) f = p.eval (c:k) := by
  obtain ⟨p,hp⟩ := ha x hx
  refine ⟨p,fun c => ?_⟩
  have he : ad z (pt v c) = pt v c := by
    have hct : Commute z (pt v c) := by
      rw [diag_eq hz.2]
      exact commute_diagonal _ _
    rw [ad,hct.eq,Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hz.1)]
  have hsc : scaled v u (c:k)⁻¹ = pt v c * u * pt v c⁻¹ := by
    have hh : scaled v u ((c⁻¹:kˣ):k) = pt v (c⁻¹)⁻¹ * u * pt v c⁻¹ := scaled_base hl c⁻¹
    rwa [inv_inv,Units.val_inv_eq_inv_val] at hh
  have e := hf.left _ (hv c) (diag_high (pt_diag _ _) _) _ (hv c⁻¹)
  rw [← pt_inverse,Matrix.mul_nonsing_inv _ (h.det (hv c)),hf.one,pt_inverse] at e
  rw [hsc,← Matrix.mul_assoc,hf.right _ (hv c⁻¹) (diag_high (pt_diag _ _) _)
    _ (prodG h hx (prodG h (hv c) hu)),hp,he,mul_right_comm,← e,one_mul]

theorem adapted_moves [Infinite k] (h : GroupData G) (hi : irred G) (hf : BiWeight G w f)
    (hv : co G v) (hu : u ∈ G) (hl : Lower v u) (hz : normal G z)
    (ha : adapted G v (cellPoly w 1*f) u z)
    (hm : ∃ x ∈ G, ev (x*u) f ≠ ev x f) : ¬diag z := by
  intro hd
  let d := cellPoly w (1 : M k n)
  let q := MvPolynomial.bind₁ (right u) f - f
  have he (x : M k n) : MvPolynomial.eval (coords x) q = ev (x*u) f - ev x f := by
    unfold q
    rw [← ev_self,map_sub,right_eval]
    rfl
  have hn : ¬zero G d := by
    intro hz'
    have e := hz' _ h.one
    unfold d at e
    rw [← ev_self,minor_ev,minor_one] at e
    exact one_ne_zero e
  obtain ⟨x,hx,hne⟩ := hm
  apply hne
  rw [← sub_eq_zero,← he]
  refine irr_cut hi hn (g:=q) ?_ x hx
  intro y hy
  rw [he,sub_eq_zero,← on_curve_one v y u f,← on_curve_zero hl y f]
  obtain ⟨p,hp⟩ := adapted_diag h ((minor_bi w).mul hf) hv hu hl ⟨hz.1,hd⟩ ha hy.1
  refine bounded_factor (on_curve v y u d) _ p (by rw [on_curve_zero hl];exact hy.2) ?_
  intro c
  rw [eval_mul,on_curve_eval,on_curve_eval,← map_mul]
  exact hp c

end WG
end

namespace WG
open WY WN

def RayLimit {k : Type} [Field k] {n : ℕ} (G : Set (M k n)) :=
  ∀ w, General G w → ∀ f, BiWeight G w f → ∀ a, co G a →
    ∀ i j, a j < a i → ∀ u, Ray G a i j u → (∃ x ∈ G, ev (x*u) f ≠ ev x f) →
      ∃ z, normal G z ∧ ¬diag z ∧ fixed {v | co G v ∧ v i = v j} z ∧ OpenCell w (z⁻¹ * u)

end WG

noncomputable section
namespace WG
open WY WN WC Polynomial
variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)} {w v : Fin n → ℤ}
    {u z : M k n} {f : P k n}

theorem ray_limit_of_tori [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hT : ToriConj G) : RayLimit G := by
  intro w hw f hf a ha i j _ u hu hm
  obtain ⟨z,hz,he,had⟩ := winner h hi hc ht hT hw.1 ((minor_bi w).mul hf) (h.co_neg ha) hu.1
  rw [map_mul,minor_ev] at he
  have ho := minor_ne.mp (left_ne_zero_of_mul he)
  refine ⟨z⁻¹,h.norm_inv hz,?_,?_,by rw [Matrix.nonsing_inv_nonsing_inv _ (h.det hz.1)];exact ho⟩
  · intro hd
    have hzd : T G (z⁻¹)⁻¹ := ((tor_group h).group _ ⟨(h.norm_inv hz).1,hd⟩).2.1
    rw [Matrix.nonsing_inv_nonsing_inv _ (h.det hz.1)] at hzd
    exact adapted_moves h hi hf (h.co_neg ha) hu.1 (high_lower hu.2.2) hz had hm hzd.2
  · intro v hv
    exact open_fixed h hc ht hw hz hu.1 ho hv.1 (hu.2.1 v hv)

end WG
end

noncomputable section
namespace WC
open WY WN WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
    {i j r s : Fin n} {a w : Fin n → ℤ} {x : M k n}

theorem ray_ratio (h : GroupData G) (ha : co G a) (hw : co G w)
    (hx : fixed {v | co G v ∧ v i = v j} x) (he : x r s ≠ 0) :
    (a i - a j) * (w r - w s) = (w i - w j) * (a r - a s) := by
  let v := (a i - a j) • w + (-(w i - w j)) • a
  have hv : co G v := h.co_add (h.co_zsmul _ hw) (h.co_zsmul _ ha)
  have hij : v i = v j := by
    simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have eq : v r = v s := Classical.byContradiction fun hn => he (hx v ⟨hv,hij⟩ r s hn)
  simp only [v,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at eq
  linear_combination eq

theorem ray_direction [Infinite k] (h : GroupData G) (ha : co G a) (hij : a j < a i)
    (hx : Ray G a i j x) (hw : General G w) {f : P k n} (hf : BiWeight G w f)
    (hm : ∃ y ∈ G, ev (y*x) f ≠ ev y f) : w j < w i := by
  by_contra! hn
  have hne : w i ≠ w j := fun e => hij.ne' (hw.2 i j e a ha)
  have hl : Lower w x := by
    intro r s hrs
    by_cases hs : a s < a r
    · have hz : x r s = 0 := by
        by_contra he
        have heq := ray_ratio h ha hw.1 hx.2.1 he
        have h₁ := mul_nonneg (sub_nonneg.mpr hij.le) (sub_nonneg.mpr hrs)
        have h₂ := mul_neg_of_neg_of_pos (sub_neg.mpr (lt_of_le_of_ne hn hne)) (sub_pos.mpr hs)
        exact (not_lt.mpr h₁) (heq.symm ▸ h₂)
      rw [hz,Matrix.one_apply_ne (fun e => hs.ne' (congrArg a e))]
    exact sub_eq_zero.mp (hx.2.2 r s (by omega))
  obtain ⟨y,hy,hm⟩ := hm
  exact hm (by rw [hf.right _ hx.1 (lower_high hl) _ hy,hf.lower_one h hw.1 hl hx.1,mul_one])

theorem ray_commute [Infinite k] (h : GroupData G) (ht : torusParam G) (hm : maxT G)
    (hg : x ∈ G) (hd : ¬ diag x) (hx : fixed {v | co G v ∧ v i = v j} x)
    (hw : co G w) : (∀ c : kˣ, Commute x (pt w c)) ↔ w i = w j := by
  rw [← WY.Cycle.block_pt]
  refine ⟨fun hb => ?_, fun he => hx _ ⟨hw,he⟩⟩
  by_contra hn
  apply hd
  apply (fixed_co_iff_diag ht hm hg).mp
  intro v hv r s hrs
  by_contra he
  have eq := ray_ratio h hw hv hx he
  have hws : w r = w s := Classical.byContradiction fun hne => he (hb _ _ hne)
  rw [hws,sub_self,mul_zero] at eq
  exact mul_ne_zero (sub_ne_zero.mpr hn) (sub_ne_zero.mpr hrs) eq

end WC
end

noncomputable section
namespace WC
open WY WN WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
    {i j : Fin n} {a : Fin n → ℤ} {x y : M k n}

theorem weyl_product (h : GroupData G) (hx : normal G x) (hy : normal G y) :
    weyl h ⟨x*y,h.norm_mul hx hy⟩ = weyl h ⟨x,hx⟩ * weyl h ⟨y,hy⟩ := by
  apply Subtype.ext
  change onT h ⟨x*y,h.norm_mul hx hy⟩ = onT h ⟨x,hx⟩ * onT h ⟨y,hy⟩
  apply Equiv.ext
  intro t
  apply Subtype.ext
  simp only [onT_apply,Equiv.Perm.mul_apply,Matrix.mul_inv_rev,mul_assoc]

theorem ray_flip [Infinite k] (h : GroupData G) (ht : torusParam G) (hm : maxT G)
    (hx : normal G x) (hd : ¬ diag x) (hf : fixed {v | co G v ∧ v i = v j} x)
    (u : coSubmodule h) :
    WY.Cycle.diff h i j (actLinear (weyl h ⟨x,hx⟩) u) = -WY.Cycle.diff h i j u := by
  refine linear_reflection _ _ (fun v => ?_) u
  exact (act_fixed_iff h ⟨x,hx⟩ v).trans
    ((ray_commute h ht hm hx.1 hd hf v.property).trans sub_eq_zero.symm)

theorem ray_same [Infinite k] (h : GroupData G) (ht : torusParam G) (hm : maxT G)
    (ha : co G a) (hij : a j < a i)
    (hx : normal G x) (hdx : ¬ diag x) (hfx : fixed {v | co G v ∧ v i = v j} x)
    (hy : normal G y) (hdy : ¬ diag y) (hfy : fixed {v | co G v ∧ v i = v j} y) :
    diag (x⁻¹*y) := by
  have hinv : ¬ diag x⁻¹ := by
    intro hd
    apply hdx
    have hd' : diag x⁻¹⁻¹ := by
      intro r s hrs
      rw [diag_eq hd,Matrix.inv_diagonal,Matrix.diagonal_apply_ne _ hrs]
    rwa [Matrix.nonsing_inv_nonsing_inv _ (h.det hx.1)] at hd'
  have hfi := fix_inv hfx (h.det hx.1)
  by_contra hn
  let u : coSubmodule h := ⟨a,ha⟩
  have he := ray_flip h ht hm (h.norm_mul (h.norm_inv hx) hy) hn (fix_mul hfi hfy) u
  have hcomp (σ τ : ↥(WY.WG h)) : actLinear (σ*τ) u = actLinear σ (actLinear τ u) :=
    act_mul σ τ u
  rw [weyl_product h (h.norm_inv hx) hy,hcomp,ray_flip h ht hm (h.norm_inv hx) hinv hfi,
    ray_flip h ht hm hy hdy hfy,neg_neg] at he
  change a i - a j = -(a i - a j) at he
  omega

end WC
end

noncomputable section
namespace WC
open WY WN WG

variable {k : Type} [Field k] {n : ℕ} {G : Set (M k n)}
    {v w : Fin n → ℤ} {p u : M k n}

theorem block_gauss [Infinite k] (h : GroupData G) (hv : co G v)
    (hp : p ∈ G) (hu : u ∈ G) (hph : High w 0 p) (hul : Lower w u)
    (hx : block v (p*u)) : block v u := by
  apply WY.Cycle.block_pt.mpr
  intro c
  let t : M k n := pt v c
  have ht : IsUnit t.det := h.det (hv c)
  have hti : High w 0 t⁻¹ := by
    unfold t
    rw [pt_inverse]
    exact diag_high (pt_diag v c⁻¹) w
  have htq : p*u*t⁻¹ = t⁻¹*(p*u) := by
    unfold t
    rw [pt_inverse]
    exact (WY.Cycle.block_pt.mp hx c⁻¹).eq
  have hl : Lower w (t*u*t⁻¹) := by
    intro r s hrs
    unfold t
    rw [WY.Cycle.tor_conj_entry,hul _ _ hrs]
    by_cases he : r = s
    · subst s
      simp
    rw [Matrix.one_apply_ne he,mul_zero]
  have heq : t*u*t⁻¹*u⁻¹ = t*(p⁻¹*t⁻¹*p) := by
    have hpu : u*t⁻¹ = p⁻¹*t⁻¹*(p*u) := by
      rw [Matrix.mul_assoc,← htq,Matrix.mul_assoc p,Matrix.nonsing_inv_mul_cancel_left _ _
        (h.det hp)]
    rw [Matrix.mul_assoc t u,hpu,← Matrix.mul_assoc (p⁻¹*t⁻¹),← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_right _ _ (h.det hu)]
  have hh : High w 0 (t*u*t⁻¹*u⁻¹) := by
    rw [heq]
    exact (diag_high (pt_diag v c) w).mul (((hph.inv (h.group _ hp).1).mul hti).mul hph)
  have he := hl.unique hul hh
  change u*t = t*u
  calc
    _ = (t*u*t⁻¹)*t := congrArg (fun y => y*t) he.symm
    _ = _ := Matrix.nonsing_inv_mul_cancel_right _ _ ht

theorem fixed_gauss [Infinite k] (h : GroupData G)
    {D : Set (Fin n → ℤ)} (hd : ∀ v ∈ D, co G v)
    (hp : p ∈ G) (hu : u ∈ G) (hph : High w 0 p) (hul : Lower w u)
    (hx : fixed D (p*u)) : fixed D p ∧ fixed D u := by
  have hfu : fixed D u := fun v hv => block_gauss h (hd v hv) hp hu hph hul (hx v hv)
  have hfp := fix_mul hx (fix_inv hfu (h.det hu))
  rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (h.det hu),Matrix.mul_one] at hfp
  exact ⟨hfp,hfu⟩

end WC
end

noncomputable section
namespace WC
open WY WN WG

variable {k : Type} [Field k] [Infinite k] {n : ℕ} {G : Set (M k n)}
    {i j : Fin n} {a w : Fin n → ℤ} {x : M k n}

theorem ray_cell (h : GroupData G) (hc : closed G) (ha : co G a) (hw : co G w)
    (hij : a j < a i) (hwi : w j < w i) (hg : x ∈ G)
    (hx : fixed {v | co G v ∧ v i = v j} x) (ho : OpenCell w x) :
    OpenCell a x := by
  obtain ⟨p,u,hp,hu,hph,hul,rfl⟩ := gauss h hc hw hg ho
  obtain ⟨hpf,huf⟩ := fixed_gauss h (D := {v | co G v ∧ v i = v j})
    (fun _ hv => hv.1) hp hu hph hul hx
  have hp' : High a 0 p := by
    intro r s hrs
    by_contra he
    have eq := ray_ratio h ha hw hpf he
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hwi) hrs
    have hwrs : w r - w s < 0 := by
      by_contra! hnn
      exact (not_lt.mpr (mul_nonneg (sub_nonneg.mpr hij.le) hnn)) (eq.symm ▸ hneg)
    exact he (hph _ _ hwrs)
  have hu' : Lower a u := by
    intro r s hrs
    by_cases he : u r s = 0
    · rw [he,Matrix.one_apply_ne]
      intro e
      subst s
      rw [hul _ _ le_rfl,Matrix.one_apply_eq] at he
      exact one_ne_zero he
    apply hul
    by_contra! hn
    have eq := ray_ratio h ha hw huf he
    have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hij) (sub_neg.mpr hn)
    exact (not_lt.mpr (mul_nonneg (sub_nonneg.mpr hwi.le)
      (sub_nonneg.mpr hrs))) (eq ▸ hneg)
  apply minor_ne.mp
  rw [hp'.minor_mul,hu'.minor_eq_one,mul_one]
  exact hp'.minor_unit (h.group _ hp).1

theorem ray_representative (h : GroupData G) (hc : closed G)
    (hd : ExtremeDetection G) (hr : RayLimit G) (ha : co G a) (hij : a j < a i)
    (hx : Ray G a i j x) (hn : x ≠ 1) :
    ∃ z, normal G z ∧ ¬diag z ∧ fixed {v | co G v ∧ v i = v j} z ∧ OpenCell a (z⁻¹*x) := by
  obtain ⟨w,f,hw,hf,hm⟩ := hd a ha x hx.1 hx.2.2 hn
  have hwi := ray_direction h ha hij hx hw hf hm
  obtain ⟨z,hz,hnd,hzf,ho⟩ := hr w hw f hf a ha i j hij x hx hm
  exact ⟨z,hz,hnd,hzf,ray_cell h hc ha hw.1 hij hwi
    ((h.group _ (h.norm_inv hz).1).2.2 _ hx.1)
    (fix_mul (fix_inv hzf (h.det hz.1)) hx.2.1) ho⟩

theorem rank_one (h : GroupData G) (hc : closed G) (ht : torusParam G) (hm : maxT G)
    (hd : ExtremeDetection G) (hr : RayLimit G) : RankOne G := by
  rintro a ha _ i j hij ⟨x,hx,hn⟩
  obtain ⟨z,hz,hnd,hzf,_⟩ := ray_representative h hc hd hr ha hij hx hn
  refine ⟨z,hz,fun _ hv => ray_commute h ht hm hz.1 hnd hzf hv,?_⟩
  intro u hu hne
  obtain ⟨y,hy,hdy,hyf,ho⟩ := ray_representative h hc hd hr ha hij hu hne
  have he := ray_same h ht hm ha hij hz hnd hzf hy hdy hyf
  have hp := diag_high he a
  have hunit := (h.group _ (h.norm_mul (h.norm_inv hz) hy).1).1
  have hopen : OpenCell a (z⁻¹*y*(y⁻¹*u)) := by
    apply minor_ne.mp
    rw [hp.minor_mul]
    exact mul_ne_zero (hp.minor_unit hunit) (minor_ne.mpr ho)
  rwa [Matrix.mul_assoc z⁻¹ y,Matrix.mul_nonsing_inv_cancel_left _ _ (h.det hy.1)] at hopen

end WC
end

end LiuWeyl
