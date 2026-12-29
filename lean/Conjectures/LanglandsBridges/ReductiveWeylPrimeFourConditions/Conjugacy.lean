import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.MatrixGroup
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Curves
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Restriction

/- 含环面的闭子群中共轭的开集和环面共轭。 -/

namespace LiuWeyl

namespace WG
open WY

def ToriConj {k : Type} [Field k] {n : ℕ} (G : Set (M k n)) :=
  ∀ S : Set (M k n), S ⊆ G → GroupData S → WG.closed S →
  (∀ t, T G t → t ∈ S) → ∀ g ∈ G, (∀ t, T G t → g⁻¹*t*g ∈ S) →
    ∃ s ∈ S, normal G (g*s)

end WG

noncomputable section
namespace WG
open WY WC

variable {k : Type} [Field k] {n : ℕ} {G H : Set (M k n)}

def rational (f : M k n → k) : Prop :=
  ∃ d : ℕ, ∃ q : P k n, ∀ x : M k n, IsUnit x.det → ev x q = x.det^d * f x

theorem rat_const (c : k) : rational (fun _ : M k n => c) :=
  ⟨0,MvPolynomial.C c,fun x _ => by simp [ev]⟩

theorem rat_entry (i j : Fin n) : rational (fun x : M k n => x i j) :=
  ⟨0,MvPolynomial.X (i,j),fun x _ => by simp [ev,coords]⟩

theorem rat_inv (i j : Fin n) : rational (fun x : M k n => x⁻¹ i j) := by
  obtain ⟨d,q,hq⟩ := clear_inv (MvPolynomial.X (i,j) : P k n)
  refine ⟨d,q,fun x hx => ?_⟩
  rw [hq k x hx,ev,MvPolynomial.aeval_X]
  rfl

theorem rational.add {f g : M k n → k} (hf : rational f) (hg : rational g) :
    rational (fun x => f x + g x) := by
  obtain ⟨d,p,hp⟩ := hf
  obtain ⟨m,q,hq⟩ := hg
  refine ⟨d+m,detPoly k n ^ m * p + detPoly k n ^ d * q,fun x hx => ?_⟩
  rw [map_add,map_mul,map_mul,map_pow,map_pow,ev_detPoly,hp x hx,hq x hx,pow_add]
  ring

theorem rational.mul {f g : M k n → k} (hf : rational f) (hg : rational g) :
    rational (fun x => f x * g x) := by
  obtain ⟨d,p,hp⟩ := hf
  obtain ⟨m,q,hq⟩ := hg
  refine ⟨d+m,p*q,fun x hx => ?_⟩
  rw [map_mul,hp x hx,hq x hx,pow_add]
  ring

theorem rat_sum {ι : Type} (s : Finset ι) (f : ι → M k n → k)
    (h : ∀ i, rational (f i)) : rational (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (rat_const (n:=n) (0:k))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

def ratMat (F : M k n → M k n) := ∀ i j, rational (fun x => F x i j)

theorem ratMat.mul {F Y : M k n → M k n} (hF : ratMat F) (hY : ratMat Y) :
    ratMat (fun x => F x * Y x) :=
  fun i j => rat_sum Finset.univ (fun l x => F x i l * Y x l j) (fun l => (hF i l).mul (hY l j))

theorem ratMat.const (z : M k n) : ratMat (fun _ => z) := fun i j => rat_const (z i j)

theorem ratMat.id : ratMat (fun x : M k n => x) := rat_entry

theorem ratMat.inv : ratMat (fun x : M k n => x⁻¹) := rat_inv

theorem ratMat.ev {F : M k n → M k n} (hF : ratMat F) (f : P k n) :
    rational (fun x => WG.ev (F x) f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [WG.ev,MvPolynomial.aeval_C,Algebra.algebraMap_self_apply]
    exact rat_const a
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul]
    exact hf.mul (by simp only [WG.ev,MvPolynomial.aeval_X];exact hF i.1 i.2)

theorem irred_rational (hi : irred G) (hu : ∀ x ∈ G, IsUnit x.det)
    {f g : M k n → k} (hf : rational f) (hg : rational g)
    (hz : ∀ x ∈ G, f x * g x = 0) :
    (∀ x ∈ G, f x = 0) ∨ ∀ x ∈ G, g x = 0 := by
  obtain ⟨d,p,hp⟩ := hf
  obtain ⟨m,q,hq⟩ := hg
  have he : zero G (p*q) := by
    intro x hx
    rw [← ev_self,map_mul,hp x (hu x hx),hq x (hu x hx),mul_mul_mul_comm,hz x hx,mul_zero]
  rcases hi p q he with h|h
  · left
    intro x hx
    have h' := h x hx
    rw [← ev_self,hp x (hu x hx)] at h'
    exact ((hu x hx).pow d).mul_right_eq_zero.mp h'
  · right
    intro x hx
    have h' := h x hx
    rw [← ev_self,hq x (hu x hx)] at h'
    exact ((hu x hx).pow m).mul_right_eq_zero.mp h'

end WG
end

noncomputable section
namespace WG
open WY WC
variable {k : Type} [Field k] {n : ℕ} {G H : Set (M k n)}

def units (G : Set (M k n)) := ∀ x ∈ G, IsUnit x.det

def sweep (G H : Set (M k n)) (F : M k n → M k n → M k n) :=
  {z | ∃ x ∈ G, ∃ y ∈ H, F x y = z}

theorem irr_image (hi : irred G) (hu : units G) {F : M k n → M k n}
    (hf : ratMat F) : irred (F '' G) := by
  intro p q hz
  have h := irred_rational hi hu (hf.ev p) (hf.ev q) (fun x hx => by
    rw [← map_mul,ev_self]; exact hz _ ⟨x,hx,rfl⟩)
  simpa only [zero,Set.forall_mem_image,ev_self] using h

theorem irr_sweep (hi : irred G) (hu : units G) (hj : irred H) (hv : units H)
    {F : M k n → M k n → M k n} (hf : ∀ x, ratMat (F x))
    (hg : ∀ y, ratMat fun x => F x y) : irred (sweep G H F) := by
  intro p q hz
  have one (x) (hx : x ∈ G) :=
    irred_rational hj hv ((hf x).ev p) ((hf x).ev q) (fun y hy => by
      rw [← map_mul,ev_self];exact hz _ ⟨x,hx,y,hy,rfl⟩)
  by_cases he : zero (sweep G H F) p
  · exact Or.inl he
  right
  unfold zero at he
  push Not at he
  obtain ⟨_,⟨x₀,hx₀,y₀,hy₀,rfl⟩,hne⟩ := he
  rintro _ ⟨x,hx,y,hy,rfl⟩
  have he (z) (hz : z ∈ G) : ev (F z y₀) p * ev (F z y) q = 0 := by
    rcases one z hz with h|h
    · rw [h y₀ hy₀,zero_mul]
    · rw [h y hy,mul_zero]
  rw [← ev_self]
  exact (irred_rational hi hu ((hg y₀).ev p) ((hg y).ev q) he).resolve_left
    (fun h => hne ((ev_self _ _).symm.trans (h x₀ hx₀))) x hx

theorem irr_mul (hi : irred G) (hu : units G) (hj : irred H) (hv : units H) :
    irred (sweep G H (· * ·)) :=
  irr_sweep hi hu hj hv (fun x => (ratMat.const x).mul ratMat.id)
    (fun y => ratMat.id.mul (ratMat.const y))

theorem irr_conj (hi : irred G) (hu : units G) (hj : irred H) (hv : units H) :
    irred (sweep G H ad) :=
  irr_sweep hi hu hj hv (fun x => ((ratMat.const x).mul ratMat.id).mul (ratMat.const x⁻¹))
    (fun y => (ratMat.id.mul (ratMat.const y)).mul ratMat.inv)

theorem irr_ad (hi : irred G) (hu : units G) (a : M k n) : irred (ad a '' G) :=
  irr_image hi hu (((ratMat.const a).mul ratMat.id).mul (ratMat.const a⁻¹))

theorem irr_pt [Infinite k] (w : Fin n → ℤ) : irred (Set.range (pt (k:=k) w)) := by
  intro f g hz
  obtain ⟨d,p,hp⟩ := co_poly w f
  obtain ⟨m,q,hq⟩ := co_poly w g
  have h : p*q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ (α:=k)).sdiff (Set.finite_singleton (0:k)) |>.mono
    intro z hne
    let a := Units.mk0 z (show z ≠ 0 from hne.2)
    have e : Polynomial.aeval z (p*q) = 0 := by
      rw [map_mul,show z = (a : k) from rfl,← hp k a,← hq k a,
        mul_mul_mul_comm,← map_mul,ev_self,show ptB w a = pt w a from rfl,hz _ ⟨a,rfl⟩,mul_zero]
    simpa [Polynomial.IsRoot] using e
  rcases mul_eq_zero.mp h with h|h
  · left
    rintro _ ⟨c,rfl⟩
    have e := hp k c
    rw [h,map_zero] at e
    rw [← ev_self]
    exact (c.isUnit.pow _).mul_right_eq_zero.mp e
  · right
    rintro _ ⟨c,rfl⟩
    have e := hq k c
    rw [h,map_zero] at e
    rw [← ev_self]
    exact (c.isUnit.pow _).mul_right_eq_zero.mp e

end WG
end

noncomputable section
namespace WG
open WY WC
variable {k : Type} [Field k] {n : ℕ} {G H : Set (M k n)}

def component (G : Set (M k n)) : Set (M k n) :=
  {x | ∃ S ⊆ G, irred S ∧ 1 ∈ S ∧ x ∈ S}

theorem comp_sub : component G ⊆ G := by
  rintro _ ⟨S,hs,_,_,hx⟩
  exact hs hx

theorem units_sub (h : GroupData G) (hs : H ⊆ G) : units H :=
  fun _ hx => h.det (hs hx)

theorem comp_sweep (h : GroupData G) {R S : Set (M k n)}
    (hr : R ⊆ G) (hs : S ⊆ G) (hi : irred R) (hj : irred S) (ho : 1 ∈ R) (hp : 1 ∈ S) :
    sweep R S (· * ·) ⊆ G ∧ irred (sweep R S (· * ·)) ∧ 1 ∈ sweep R S (· * ·) := by
  refine ⟨?_,irr_mul hi (units_sub h hr) hj (units_sub h hs),1,ho,1,hp,one_mul _⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact (h.group _ (hr hx)).2.2 _ (hs hy)

theorem comp_group (h : GroupData G) : GroupData (component G) := by
  constructor
  · refine ⟨{1},Set.singleton_subset_iff.mpr h.one,?_,rfl,rfl⟩
    intro p q he
    simpa [zero] using he
  · rintro x ⟨R,hr,hi,ho,hx⟩
    refine ⟨(h.group _ (hr hx)).1,?_,?_⟩
    · refine ⟨(fun x => x⁻¹) '' R,?_,irr_image hi (units_sub h hr) ratMat.inv,
        ⟨1,ho,inv_one⟩,⟨x,hx,rfl⟩⟩
      rintro _ ⟨y,hy,rfl⟩
      exact (h.group _ (hr hy)).2.1
    · rintro y ⟨S,hs,hj,hp,hy⟩
      obtain ⟨hl,hi',h1⟩ := comp_sweep h hr hs hi hj ho hp
      exact ⟨_,hl,hi',h1,x,hx,y,hy,rfl⟩

theorem comp_irred (h : GroupData G) : irred (component G) := by
  intro p q hpq
  by_contra! he
  obtain ⟨hf,hg⟩ := he
  unfold zero at hf hg
  push Not at hf hg
  obtain ⟨x,⟨R,hr,hi,ho,hx⟩,hn⟩ := hf
  obtain ⟨y,⟨S,hs,hj,hp,hy⟩,hm⟩ := hg
  obtain ⟨hl,hi',h1⟩ := comp_sweep h hr hs hi hj ho hp
  rcases hi' p q (fun z hz => hpq _ ⟨_,hl,hi',h1,hz⟩) with he|he
  · exact hn (he _ ⟨x,hx,1,hp,mul_one _⟩)
  · exact hm (he _ ⟨1,ho,y,hy,one_mul _⟩)

theorem tor_group (h : GroupData G) : GroupData {x | T G x} := by
  constructor
  · exact ⟨h.one,fun i j he => Matrix.one_apply_ne he⟩
  · intro x hx
    obtain ⟨hu,hi,hm⟩ := h.group _ hx.1
    refine ⟨hu,⟨hi,?_⟩,fun y hy => ⟨hm _ hy.1,?_⟩⟩
    · intro i j he
      rw [diag_eq hx.2,Matrix.inv_diagonal,Matrix.diagonal_apply_ne _ he]
    · intro i j he
      rw [diag_eq hx.2,diag_eq hy.2,Matrix.diagonal_mul_diagonal,Matrix.diagonal_apply_ne _ he]

theorem irr_torus [Infinite k] (h : GroupData G) (ht : torusParam G) :
    irred {t | T G t} := by
  let S := {t | T G t}
  have hT := tor_group h
  have e : S = component S := by
    apply Set.Subset.antisymm _ comp_sub
    intro t ht'
    obtain ⟨r,a,w,hw,he⟩ := ht _ ht'
    have hp (s : Finset (Fin r)) :
        Matrix.diagonal (fun i => ∏ j ∈ s, ((a j ^ w j i : kˣ) : k)) ∈ component S := by
      induction s using Finset.induction_on with
      | empty => simpa using (comp_group hT).one
      | @insert j s hj ih =>
        have hj' : pt (w j) (a j) ∈ component S := by
          refine ⟨_,?_,irr_pt (w j),⟨1,?_⟩,Set.mem_range_self _⟩
          · rintro _ ⟨b,rfl⟩
            exact ⟨hw j b,pt_diag _ _⟩
          · simp [pt]
        have e := ((comp_group hT).group _ hj').2.2 _ ih
        simpa only [pt,Matrix.diagonal_mul_diagonal,Finset.prod_insert hj] using e
    rw [diag_eq ht'.2]
    simp only [he]
    exact hp Finset.univ
  change irred S
  rw [e]
  exact comp_irred hT

end WG
end

noncomputable section
namespace WG
open WY WC
variable {k : Type} [Field k] {n : ℕ} {G H : Set (M k n)}

def adjDiff (t y : M k n) := t⁻¹*y*t - y

theorem adjDiff_lie (h : GroupData H) {t y : M k n} (ht : t ∈ H) (hy : lie H y) :
    lie H (adjDiff t y) := by
  have he := lie_conj h hy (h.group _ ht).2.1
  rw [Matrix.nonsing_inv_nonsing_inv _ (h.det ht)] at he
  simpa only [neg_smul,one_smul,adjDiff,sub_eq_add_neg] using lie_linear _ _ he hy (-1)

theorem adjDiff_mul {t : M k n} (hu : IsUnit t.det) (y : M k n) :
    t * adjDiff t y = y*t - t*y := by
  rw [adjDiff,Matrix.mul_sub,← Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ hu]

theorem adjDiff_entry (h : GroupData G) {t : M k n} (ht : T G t)
    (y : M k n) (i j : Fin n) :
    adjDiff t y i j = (t⁻¹ i i * t j j - 1) * y i j := by
  have hd := ((tor_group h).group _ ht).2.1.2
  have e (u : M k n) : (t⁻¹*u) i j = t⁻¹ i i * u i j := by
    conv_lhs => rw [diag_eq hd, Matrix.diagonal_mul]
  have e' (u : M k n) : (u*t) i j = u i j * t j j := by
    conv_lhs => rw [diag_eq ht.2,Matrix.mul_diagonal]
  rw [adjDiff,Matrix.sub_apply,e',e]
  ring

theorem adjDiff_nz (h : GroupData G) {t : M k n} (ht : T G t) {i j : Fin n}
    (hne : t i i ≠ t j j) : t⁻¹ i i * t j j - 1 ≠ 0 := by
  have e : t i i * t⁻¹ i i = 1 := by
    have he := congrArg (fun z : M k n => z i i) (Matrix.mul_nonsing_inv _ (h.det ht.1))
    change (t*t⁻¹) i i = (1:M k n) i i at he
    have e' (u : M k n) : (t*u) i i = t i i * u i i := by
      conv_lhs => rw [diag_eq ht.2,Matrix.diagonal_mul]
    rw [e',Matrix.one_apply_eq] at he
    exact he
  intro h0
  apply hne
  calc
    _ = t i i * (t⁻¹ i i * t j j) := by rw [sub_eq_zero.mp h0,mul_one]
    _ = _ := by rw [← mul_assoc,e,one_mul]

theorem adj_decomp (h : GroupData G) (s : GroupData H) (hs : H ⊆ G)
    {t : M k n} (ht : T G t) (hT : t ∈ H) (hr : Cartan t G) {v : M k n} (hv : lie H v) :
    ∃ y, lie H y ∧ ∃ u, lie H u ∧ WY.diag u ∧ t*v = y*t-t*y+t*u := by
  have step (S : Finset (IX n)) :
      ∃ y, lie H y ∧ ∃ u, lie H u ∧ v = adjDiff t y + u ∧
      ∀ b ∈ S, b.1 ≠ b.2 → u b.1 b.2 = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨0,lie_0 s,v,hv,by simp [adjDiff],by simp⟩
    | @insert b S _ ih =>
      obtain ⟨y,hy,u,hu,he,hl⟩ := ih
      by_cases hb : b.1 ≠ b.2 → u b.1 b.2 = 0
      · refine ⟨y,hy,u,hu,he,?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact hb
        exact hl _ hj
      push Not at hb
      have hn := adjDiff_nz h ht (hr u (lie_mono hs hu) _ _ hb.1 hb.2)
      let c := (t⁻¹ b.1 b.1 * t b.2 b.2 - 1)⁻¹
      refine ⟨y+c • u,lie_linear _ _ hy hu c,u+(-c) • adjDiff t u,
        lie_linear _ _ hu (adjDiff_lie s hT hu) (-c),?_,?_⟩
      · rw [he]
        simp only [adjDiff,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,neg_smul,smul_sub]
        abel
      · intro j hj hij
        rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, adjDiff_entry h ht]
        rcases Finset.mem_insert.mp hj with rfl|hj
        · rw [neg_mul,← mul_assoc,inv_mul_cancel₀ hn,one_mul,add_neg_cancel]
        · rw [hl _ hj hij,mul_zero,mul_zero,add_zero]
  obtain ⟨y,hy,u,hu,he,hl⟩ := step Finset.univ
  refine ⟨y,hy,u,hu,fun i j hne => hl (i,j) (Finset.mem_univ _) hne,?_⟩
  rw [he,Matrix.mul_add,adjDiff_mul (h.det ht.1)]

end WG
end

noncomputable section
namespace WG
open WY WC
variable {k : Type} [Field k] {n : ℕ} {G H : Set (M k n)}

theorem clear_ad (a : M k n) (f : P k n) :
    ∃ (d : ℕ) (q : P k n), ∀ (B : Type) [CommRing B] [Algebra k B] (x : M B n),
      IsUnit x.det → ev x q = x.det ^ d * ev (ad x (a.map (algebraMap k B))) f := by
  let Y := genericMatrix k n
  have hdet {B : Type} [CommRing B] [Algebra k B] (x : M B n) :
      ev x Y.det = x.det := by
    rw [AlgHom.map_det, generic_eval]
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, MvPolynomial.C c, ?_⟩
    intro B _ _ x hx
    simp only [ev, MvPolynomial.aeval_C, pow_zero, one_mul]
  | add f g hf hg =>
    obtain ⟨d,q,hq⟩ := hf
    obtain ⟨m,r,hr⟩ := hg
    refine ⟨d+m, Y.det^m * q + Y.det^d * r, ?_⟩
    intro B _ _ x hx
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hdet, hq _ x hx, hr _ x hx,
      pow_add, map_add]
    ring
  | mul_X f i hf =>
    obtain ⟨d,q,hq⟩ := hf
    let Z := Y * a.map (algebraMap k (P k n)) * Y.adjugate
    refine ⟨d+1,q * Z i.1 i.2,?_⟩
    intro B _ _ x hx
    have hadj : x.adjugate = x.det • x⁻¹ := by
      rw [x.nonsing_inv_apply hx, smul_smul, mul_comm, hx.val_inv_mul, one_smul]
    have hZ : (ev x).mapMatrix Z = x.det • ad x (a.map (algebraMap k B)) := by
      unfold Z Y
      rw [map_mul,map_mul,AlgHom.map_adjugate,generic_eval,hadj,Matrix.mul_smul]
      change x.det • (x * (a.map _).map (ev x) * x⁻¹) = _
      rw [map_base]
      rfl
    have hij : ev x (Z i.1 i.2) = x.det * (ad x (a.map (algebraMap k B)) i.1 i.2) := by
      change (ev x).mapMatrix Z i.1 i.2 = _
      rw [hZ,Matrix.smul_apply,smul_eq_mul]
    have hx' : ev (k := k) (ad x (a.map (algebraMap k B))) (MvPolynomial.X i) = ad x (a.map (algebraMap k B)) i.1 i.2 :=
      MvPolynomial.aeval_X (coords (ad x (a.map (algebraMap k B)))) i
    rw [map_mul, hq _ x hx, hij, map_mul, hx', pow_succ]
    ring


variable {B : Type} [CommRing B] [Algebra k B]

theorem point_ad (h : GroupData H) {x t : M B n} (hx : point H x) (hu : IsUnit x.det)
    (ht : point G t) : point (sweep H G ad) (ad x t) := by
  intro f hf
  let Y : M (MvPolynomial (IX n) B) n := Matrix.of fun i j => MvPolynomial.X (i,j)
  let c := (MvPolynomial.C : B →+* MvPolynomial (IX n) B)
  let p := ev (x.map c * Y * x⁻¹.map c) f
  have e (z : M B n) : MvPolynomial.eval (coords z) p = ev (ad x z) f := by
    let φ := (MvPolynomial.aeval (coords z) :
      MvPolynomial (IX n) B →ₐ[B] B).restrictScalars k
    have h1 (x : M B n) : (x.map c).map φ = x := Matrix.ext fun i j =>
      MvPolynomial.aeval_C (coords z) (x i j)
    have h2 : Y.map φ = z := Matrix.ext fun i j => MvPolynomial.aeval_X (coords z) (i,j)
    change φ (ev _ f) = _
    rw [ev_map,Matrix.map_mul,Matrix.map_mul,h1,h1,h2,ad]
  rw [← e t]
  refine WN.extend_vanishing G t ht p fun a ha => ?_
  rw [e]
  obtain ⟨d,q,hq⟩ := clear_ad a f
  have hz : zero H q := by
    intro g hg
    rw [← ev_self,hq k g (h.det hg),show a.map (algebraMap k k) = a from rfl,ev_self,
      hf _ ⟨g,hg,a,ha,rfl⟩,mul_zero]
  exact (hu.pow d).mul_right_eq_zero.mp ((hq B x hu).symm.trans (hx q hz))

end WG
end

noncomputable section
namespace WG
open WY WC MvPolynomial

variable {k : Type} [Field k] {n : ℕ} {G H : Set (M k n)}

theorem irr_cut (hi : irred G) {f : P k n} (hf : ¬ zero G f)
    {g : P k n} (hg : zero {x | x ∈ G ∧ ev x f ≠ 0} g) : zero G g := by
  apply (hi f g ?_).resolve_left hf
  intro x hx
  rw [map_mul,← ev_self x f]
  by_cases h : ev x f = 0
  · rw [h,zero_mul]
  rw [hg _ ⟨hx,h⟩,mul_zero]

theorem irr_prod (hi : irred G) {ι : Type} (s : Finset ι) (f : ι → P k n)
    (he : G.Nonempty) (hf : ∀ i ∈ s, ¬zero G (f i)) : ¬zero G (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro h
    have hz := h _ he.choose_spec
    simp at hz
  | @insert i s h ih =>
    rw [Finset.prod_insert h]
    exact fun he => ih (fun j hj => hf _ (Finset.mem_insert_of_mem hj))
      ((hi _ _ he).resolve_left (hf _ (Finset.mem_insert_self _ _)))

def regTor (G : Set (M k n)) := {t | T G t ∧ ev t (discr G) ≠ 0}

theorem discr_tor [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) : ¬zero {t | T G t} (discr G) := by
  apply irr_prod (irr_torus h ht) _ _ ⟨1,(tor_group h).one⟩
  intro b hb he
  obtain ⟨hne,y,hy,hb⟩ := mem_active.mp hb
  obtain ⟨w,hw,hneq⟩ := wt_nonzero h hi hc ht hm hy hne hb
  apply hneq
  apply sub_eq_zero.mpr
  apply zpow_eq_ext (k:=k)
  intro c
  have e := he (pt w c) ⟨hw c,pt_diag _ _⟩
  simpa only [map_sub,eval_X,coords,pt,Matrix.diagonal_apply_eq,sub_eq_zero] using e

theorem regTor_ne [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) : (regTor G).Nonempty := by
  have hd := discr_tor h hi hc ht hm
  unfold zero at hd
  push Not at hd
  obtain ⟨x,hx,he⟩ := hd
  exact ⟨x,hx,by rw [ev_self]; exact he⟩

theorem zero_regTor [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) {f : P k n}
    (hf : zero (regTor G) f) : zero {t | T G t} f :=
  irr_cut (irr_torus h ht) (discr_tor h hi hc ht hm) hf

theorem irr_regTor [Infinite k] (h : GroupData G) (ht : torusParam G) : irred (regTor G) := by
  intro f g hfg
  by_cases hz : zero {t | T G t} (discr G)
  · left
    exact fun x hx => (hx.2 ((ev_self _ _).trans (hz _ hx.1))).elim
  exact ((irr_torus h ht) _ _ (irr_cut (irr_torus h ht) hz hfg)).imp
    (fun hf x hx => hf x hx.1) (fun hg x hx => hg x hx.1)

theorem regTor_open [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (s : GroupData H) (sj : irred H)
    (hT : ∀ t, T G t → t ∈ H) :
    (sweep H (regTor G) ad).Nonempty ∧ sweep H (regTor G) ad ⊆ H ∧
      irred (sweep H (regTor G) ad) := by
    obtain ⟨t,ht'⟩ := regTor_ne h hi hc ht hm
    refine ⟨⟨t,1,s.one,t,ht',ad_one _⟩,?_,
      irr_conj sj (units_sub s (Set.Subset.refl _)) (irr_regTor h ht) (fun _ hu => h.det hu.1.1)⟩
    rintro _ ⟨g,hg,y,hy,rfl⟩
    exact (s.group _ ((s.group _ hg).2.2 _ (hT y hy.1))).2.2 _ (s.group _ hg).2.1

end WG
end

noncomputable section
namespace WG
open WY WC
variable {k : Type} [Field k] {n : ℕ} {G H : Set (M k n)}

theorem path_back (s : GroupData H) {g t v : M k n} (hg : g ∈ H) (ht : t ∈ H)
    (hv : point H (path (ad g t) v)) :
    lie H (t⁻¹*ad g⁻¹ v) := by
  have hu := s.det hg
  have hp := point_left s (s.group _ ht).2.1
    (point_right s hg (point_left s (s.group _ hg).2.1 hv))
  simp only [← path_zero,path_mul,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero] at hp
  have he : g⁻¹*ad g t*g = t := by
    simpa only [ad,Matrix.nonsing_inv_nonsing_inv _ hu] using ad_left hu t
  rw [he,Matrix.nonsing_inv_mul _ (s.det ht)] at hp
  have he' : ad g⁻¹ v = g⁻¹*v*g := by rw [ad,Matrix.nonsing_inv_nonsing_inv _ hu]
  rw [lie_jet s.one,he']
  have e (z : M k n) : firstJet z = path 1 z := by
    ext i j
    exact (jet2_eq _ _).symm
  rw [e]
  exact hp

theorem reg_full [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (s : GroupData H) (hs : H ⊆ G)
    (hT : ∀ t, T G t → t ∈ H)
    {x : M k n} (hx : x ∈ sweep H (regTor G) ad) :
    fullPath H (sweep H (regTor G) ad) x := by
  obtain ⟨g,hg,t,ht',rfl⟩ := hx
  intro v hv
  have hTH := hT t ht'.1
  obtain ⟨y,hy,u,hu,hd,e⟩ := adj_decomp h s hs ht'.1 hTH (discr_Cartan ht'.2)
    (path_back s hg hTH hv)
  rw [Matrix.mul_nonsing_inv_cancel_left _ _ (s.det hTH)] at e
  have hu' := (lie_T_iff h hi hc ht hm u).mpr ⟨lie_mono hs hu,hd⟩
  have htj : point (regTor G) (path t (t*u)) :=
    fun _ hf => path_point (tor_group h) ht'.1 hu' _ (zero_regTor h hi hc ht hm hf)
  have hp := point_ad s (path_point s hg hy) (path_unit (s.det hg) _) htj
  unfold ad at hp
  rw [path_conj (s.det hg),← e] at hp
  have hgv : g*ad g⁻¹ v*g⁻¹ = v := ad_right (s.det hg) v
  rw [hgv] at hp
  exact hp

theorem dense_regular [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (s : GroupData H) (sj : irred H) (hs : H ⊆ G)
    (hT : ∀ t, T G t → t ∈ H) (f : P k n) :
    zero (sweep H (regTor G) ad) f → zero H f := by
  obtain ⟨hne,hsub,hir⟩ := regTor_open h hi hc ht hm s sj hT
  apply path_dense hne hsub sj hir _ f
  intro p hp
  unfold zero at hp
  push Not at hp
  obtain ⟨x,hx,hn⟩ := hp
  exact ⟨x,hx,by rw [ev_self];exact hn,reg_full h hi hc ht hm s hs hT hx⟩

end WG
end

noncomputable section
namespace WG
open WY WC
variable {k B S : Type} [Field k] [CommRing B] [Algebra k B] {n : ℕ}
    {u : S → B →ₐ[k] k} {G : Set (M k n)}

theorem mat_coords {ι : Type} [Finite ι] (w : ι → S → M k n) (f : S → k) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra k B) (_ : Algebra.FiniteType k B)
      (u : S → B →ₐ[k] k) (X : ι → M B n) (b : B),
      separating u ∧ (∀ s i, (X i).map (u s) = w i s) ∧ ∀ s, u s b = f s := by
  let v : Option (ι × IX n) → S → k
    | none => f
    | some (i,j) => fun s => coords (w i s) j
  obtain ⟨R,_,_,_,e,x,he,hx⟩ := finite_coords v
  refine ⟨R,inferInstance,inferInstance,inferInstance,e,
    fun i => Matrix.of fun a b => x (some (i,a,b)),x none,he,?_,fun s => hx s none⟩
  intro s i
  exact Matrix.ext fun a b => hx s (some (i,a,b))

theorem separating.eq (hu : separating u) {a b : B} (he : ∀ s, u s a = u s b) : a = b :=
  sub_eq_zero.mp (hu _ fun s => by rw [map_sub,he s,sub_self])

theorem separating.mat (hu : separating u) {x y : M B n}
    (he : ∀ s, x.map (u s) = y.map (u s)) : x = y :=
  Matrix.ext fun i j => hu.eq fun s => congrArg (fun z : M k n => z i j) (he s)

theorem separating.pt (hu : separating u) {x : M B n}
    (he : ∀ s, x.map (u s) ∈ G) : point G x :=
  fun f hf => hu _ fun s => by rw [ev_map,ev_self]; exact hf _ (he s)

theorem separating.unit (hu : separating u) {x y : M B n}
    (he : ∀ s, x.map (u s) * y.map (u s) = 1) : IsUnit x.det := by
  have e : x*y = 1 := hu.mat (fun s => by
    rw [Matrix.map_mul,he s,Matrix.map_one _ (map_zero _) (map_one _)])
  have hd : x.det * y.det = 1 := by rw [← Matrix.det_mul,e,Matrix.det_one]
  exact ⟨⟨x.det,y.det,hd,(mul_comm _ _).trans hd⟩,rfl⟩

theorem map_unit {x : M B n} (hx : IsUnit x.det) (e : B →ₐ[k] k) : IsUnit (x.map e) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (show IsUnit (e.mapMatrix x).det from
    by rw [← AlgHom.map_det];exact hx.map _)

theorem separating.open_sweep [IsAlgClosed k] [Algebra.FiniteType k B] [Nonempty S]
    (hu : separating u) (x : M B n) (hs : Set.range (fun s => x.map (u s)) = G)
    (hi : irred G) :
    ∃ f : P k n, ¬zero G f ∧ ∀ y : M k n, point G y → ev y f ≠ 0 → ∃ e : B →ₐ[k] k, x.map e = y := by
  have he (s i) : u s (coords x i) = coords (x.map (u s)) i := rfl
  have eq (f) : van (fun s i => u s (coords x i)) f ↔ zero G f := by
    rw [← hs]
    simp only [van,he,zero,Set.forall_mem_range]
  have hpr : primeRange (fun s i => u s (coords x i)) := by
    intro a b hab
    rw [eq,eq]
    exact hi _ _ ((eq _).mp hab)
  obtain ⟨f,hf,h⟩ := open_image u hu (coords x) hpr
  refine ⟨f,fun hz => hf ((eq _).mpr hz),?_⟩
  intro y hy hn
  rw [ev_self] at hn
  obtain ⟨e,hv⟩ := h (coords y) (fun r hr => (ev_self _ _).symm.trans (hy _ ((eq r).mp hr))) hn
  exact ⟨e,Matrix.ext fun i j => hv (i,j)⟩

end WG
end

noncomputable section
namespace WG
open WY WC
variable {k : Type} [Field k] {n : ℕ} {G H S : Set (M k n)}

theorem tor_closed (hc : closed G) : closed {t | T G t} := by
  intro t hu hp
  refine ⟨hc t hu (fun f hf => hp f (fun _ hy => hf _ hy.1)),?_⟩
  intro i j he
  have hz : zero {t | T G t} (MvPolynomial.X (i,j)) := by
    intro y hy
    rw [MvPolynomial.eval_X]
    exact hy.2 i j he
  exact (MvPolynomial.aeval_X (coords t) (i,j)).symm.trans (hp _ hz)

theorem regular_open [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) (s : GroupData H) (sj : irred H) (hs : H ⊆ G)
    (hT : ∀ t, T G t → t ∈ H) (hS : H ⊆ S) (sc : closed S) :
    ∃ f : P k n, ¬zero H f ∧ ∀ x ∈ H, ev x f ≠ 0 → x ∈ sweep S (regTor G) ad := by
  obtain ⟨hne,hsub,hir⟩ := regTor_open h hi hc ht hm s sj hT
  let D := ↥H × ↥(regTor G)
  have : Nonempty D := ⟨(⟨1,s.one⟩,⟨(regTor_ne h hi hc ht hm).choose,
    (regTor_ne h hi hc ht hm).choose_spec⟩)⟩
  let z (i : Bool × Bool) (d : D) : M k n :=
    if i.1 then (if i.2 then d.1.val else d.1.val⁻¹)
    else (if i.2 then d.2.val else d.2.val⁻¹)
  obtain ⟨B,_,_,_,u,X,b,hu,he,hb⟩ := mat_coords z (fun d => (ev d.2.val (discr G))⁻¹)
  let g := X (true,true)
  let t := X (false,true)
  have hg (d : D) : g.map (u d) = d.1.val := he d (true,true)
  have ha (d : D) : t.map (u d) = d.2.val := he d (false,true)
  have hgu : IsUnit g.det := hu.unit (y := X (true,false)) (by
    intro d
    rw [hg,he]
    exact Matrix.mul_nonsing_inv _ (s.det d.1.property))
  have htu : IsUnit t.det := hu.unit (y := X (false,false)) (by
    intro d
    rw [ha,he]
    exact Matrix.mul_nonsing_inv _ (h.det d.2.property.1.1))
  have hp : point S g := hu.pt fun d => by rw [hg]; exact hS d.1.property
  have hq : point {t | T G t} t := hu.pt fun d => by rw [ha]; exact d.2.property.1
  have hreg : ev t (discr G) * b = 1 := hu.eq fun d => by
    rw [map_mul,hb,ev_map,ha,map_one,mul_inv_cancel₀ d.2.property.2]
  have heq : Set.range (fun d => (ad g t).map (u d)) = sweep H (regTor G) ad := by
    ext y
    simp only [ad_map hgu,hg,ha,Set.mem_range]
    constructor
    · rintro ⟨d,rfl⟩
      exact ⟨_,d.1.property,_,d.2.property,rfl⟩
    · rintro ⟨x,hx,a,ha,rfl⟩
      exact ⟨(⟨x,hx⟩,⟨a,ha⟩),rfl⟩
  obtain ⟨f,hf,hopen⟩ := hu.open_sweep (ad g t) heq hir
  refine ⟨f,fun hz => hf (fun _ hx => hz _ (hsub hx)),?_⟩
  intro x hx he'
  have hpt : point (sweep H (regTor G) ad) x :=
    fun p hz => rational_point hx p (dense_regular h hi hc ht hm s sj hs hT p hz)
  obtain ⟨e,he⟩ := hopen x hpt he'
  have htreg : ev (t.map e) (discr G) ≠ 0 := by
    intro hn
    have hh := congrArg e hreg
    rw [map_mul,ev_map,hn,zero_mul,map_one] at hh
    exact zero_ne_one hh
  exact ⟨g.map e,sc _ (map_unit hgu e) (point_map hp e),
    t.map e,⟨tor_closed hc _ (map_unit htu e) (point_map hq e),htreg⟩,
    (ad_map hgu _ _).symm.trans he⟩

end WG
end

noncomputable section
namespace WG
open WY WC
variable {k : Type} [Field k] {n : ℕ} {G H : Set (M k n)}

theorem ad_product {g : M k n} (hu : IsUnit g.det) (x y : M k n) :
    ad g (x*y) = ad g x * ad g y := by
  simp only [ad,Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu]

theorem ad_group (h : GroupData H) {g : M k n} (hg : IsUnit g.det) :
    GroupData (ad g '' H) := by
  constructor
  · exact ⟨1,h.one,by rw [ad,Matrix.mul_one,Matrix.mul_nonsing_inv _ hg]⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hu := (Matrix.isUnit_iff_isUnit_det g).mpr hg
    refine ⟨(hu.mul (h.group _ hx).1).mul (Matrix.isUnit_nonsing_inv_iff.mpr hu),?_,?_⟩
    · exact ⟨x⁻¹,(h.group _ hx).2.1,by simp only [ad,Matrix.mul_inv_rev,
        Matrix.nonsing_inv_nonsing_inv _ hg,Matrix.mul_assoc]⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨_,(h.group _ hx).2.2 _ hy,ad_product hg x y⟩

theorem tori_conj [IsAlgClosed k] (h : GroupData G) (hi : irred G) (hc : closed G)
    (ht : torusParam G) (hm : maxT G) : ToriConj G := by
  intro S hs s sc hT g hg hgT
  let H := component S
  let J := ad g '' H
  have hu := h.det hg
  have sH : GroupData H := comp_group s
  have hH : H ⊆ G := comp_sub.trans hs
  have hTH : ∀ t, T G t → t ∈ H :=
    fun t ht' => ⟨_,fun _ h => hT _ h,irr_torus h ht,(tor_group h).one,ht'⟩
  have sJ : GroupData J := ad_group sH hu
  have hJ : J ⊆ G := by
    rintro _ ⟨a,ha,rfl⟩
    exact (h.group _ ((h.group _ hg).2.2 _ (hH ha))).2.2 _ (h.group _ hg).2.1
  have hTJ : ∀ t, T G t → t ∈ J := by
    intro t ht'
    refine ⟨ad g⁻¹ t,?_,ad_right hu t⟩
    refine ⟨ad g⁻¹ '' {t | T G t},?_,irr_ad (irr_torus h ht)
      (units_sub (tor_group h) (Set.Subset.refl _)) _,?_,⟨t,ht',rfl⟩⟩
    · rintro _ ⟨a,ha,rfl⟩
      rw [ad,Matrix.nonsing_inv_nonsing_inv _ hu]
      exact hgT a ha
    · exact ⟨1,(tor_group h).one,by
        rw [ad,Matrix.nonsing_inv_nonsing_inv _ hu,Matrix.mul_one,Matrix.nonsing_inv_mul _ hu]⟩
  have hj : irred J := irr_ad (comp_irred s) (units_sub sH (Set.Subset.refl _)) g
  obtain ⟨f,hf,ho⟩ := regular_open h hi hc ht hm sH (comp_irred s) hH hTH comp_sub sc
  have hz : ¬ zero (sweep J (regTor G) ad) (conj g⁻¹ f) := by
    intro hz
    have hd := dense_regular h hi hc ht hm sJ hj hJ hTJ _ hz
    apply hf
    intro a ha
    have e := hd _ ⟨a,ha,rfl⟩
    rwa [← ev_self,conj_eval,ad_left hu,ev_self] at e
  unfold zero at hz
  push Not at hz
  obtain ⟨_,⟨_,⟨a,ha,rfl⟩,r,hr,rfl⟩,hn⟩ := hz
  rw [← ev_self,conj_eval] at hn
  have hy : ad (ad g a) r ∈ J :=
    (sJ.group _ ((sJ.group _ ⟨a,ha,rfl⟩).2.2 _ (hTJ r hr.1))).2.2 _
      (sJ.group _ ⟨a,ha,rfl⟩).2.1
  have hx : ad g⁻¹ (ad (ad g a) r) ∈ H := by
    obtain ⟨b,hb,e⟩ := hy
    rw [← e,ad_left hu]
    exact hb
  obtain ⟨b,hb,t,ht',he⟩ := ho _ hx hn
  have hab : ad (g*(a⁻¹*b)) t = r := by
    have he' : g*(a⁻¹*b) = (ad g a)⁻¹*(g*b) := by
      rw [ad,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv _ hu]
      simp only [Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu]
    rw [he',ad_mul,ad_mul g b,he,ad_right hu,ad_left (sJ.det ⟨a,ha,rfl⟩)]
  have habS := (s.group _ (s.group _ (comp_sub ha)).2.1).2.2 _ hb
  refine ⟨a⁻¹*b,habS,regular_normal h ht hm ((h.group _ hg).2.2 _ (hs habS))
    ht'.1.2 (discr_Cartan ht'.2) ?_ ?_⟩
  · rw [hab]
    exact hr.1.2
  · rw [hab]
    exact discr_Cartan hr.2

end WG
end

end LiuWeyl
