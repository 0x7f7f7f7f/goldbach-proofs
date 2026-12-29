import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Selection
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Flags
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Witt
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Frequency
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Frames
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Integration
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Spherical
import Conjectures.LanglandsBridges.OrthogonalInertDescentBothWittCases.Averages

/- 三维坐标、生成元的有限和关系及分裂情形的消失。 -/

namespace LiuInert

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a r : G} {hn : 2 ≤ n} {w : Equiv.Perm (I n)}

def flipEnd (hn : 2 ≤ n) : Equiv.Perm (I n) := Equiv.swap (e (lo hn)) (f (lo hn))
def auxW (hn : 2 ≤ n) : Equiv.Perm (I n) := (wStd hn).trans (flipEnd hn)

theorem end_signed (hn : 2 ≤ n) : Signed (flipEnd hn) := by
  intro i
  by_cases he : i=e (lo hn)
  · subst i
    change Equiv.swap _ _ (f (lo hn)) = bar (Equiv.swap (e (lo hn)) (f (lo hn)) (e (lo hn)))
    rw [Equiv.swap_apply_left,Equiv.swap_apply_right];rfl
  by_cases hf : i=f (lo hn)
  · subst i
    change Equiv.swap _ _ (e (lo hn)) = bar (Equiv.swap (e (lo hn)) (f (lo hn)) (f (lo hn)))
    rw [Equiv.swap_apply_right,Equiv.swap_apply_left];rfl
  have h1 : bar i ≠ e (lo hn) := fun h => hf (bar_inj h)
  have h2 : bar i ≠ f (lo hn) := fun h => he (bar_inj h)
  rw [flipEnd,Equiv.swap_apply_of_ne_of_ne he hf,Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem aux_signed (hn : 2 ≤ n) : Signed (auxW hn) := by
  intro i
  change flipEnd hn (wStd hn (bar i)) = _
  rw [signed_std hn i,end_signed hn]
  rfl

theorem aux_hi (hn : 2 ≤ n) : auxW hn (e (hi hn)) = e (hi hn) := by
  have h : hi hn ≠ lo hn := by intro he;have := congrArg Fin.val he;dsimp [lo,hi] at this;omega
  change flipEnd hn (wStd hn (e (hi hn))) = _
  rw [wStd_hi,flipEnd,Equiv.swap_apply_of_ne_of_ne (by simpa [e] using h) (by simp [e,f])]

theorem aux_hi_f (hn : 2 ≤ n) : auxW hn (f (hi hn)) = f (hi hn) := by
  change auxW hn (bar (e (hi hn))) = _
  rw [aux_signed hn,aux_hi];rfl

theorem wStd_F (hn : 2 ≤ n) : wStd hn (F hn) = e (lo hn) := by
  change wStd hn (bar (e (pre (lastP hn)))) = _
  rw [signed_std hn,wStd_pre,first_last];rfl

theorem aux_F (hn : 2 ≤ n) : auxW hn (F hn) = f (lo hn) := by
  change flipEnd hn (wStd hn (F hn)) = _
  rw [wStd_F,flipEnd,Equiv.swap_apply_left]

theorem aux_E (hn : 2 ≤ n) : auxW hn (E hn) = e (lo hn) := by
  change flipEnd hn (wStd hn (e (pre (lastP hn)))) = _
  rw [wStd_pre,first_last,flipEnd,Equiv.swap_apply_right]

theorem MonoRep.unit (hr : MonoRep g w r) {i : I n} (hi : i ≠ z) :
    (g r).mulVec (std i) = std (w i) := by
  obtain ⟨c,_,hc,h⟩ := hr i
  rw [hc hi] at h
  exact h

theorem MonoRep.symunit (hr : MonoRep g w r) {i j : I n} (hi : i ≠ z) (h : w i=j) :
    (g r⁻¹).mulVec (std j) = std i := by
  rw [← h,← hr.unit hi,Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec]

theorem MonoRep.forward_mid (hr : MonoRep g w r) (x : P k n) {i : I n} (hi : w i=i) :
    (g r).mulVec x i = coeff g w r i * x i := by
  have h := hr.apply x i
  rwa [hi] at h

end Inert
end

noncomputable section
namespace IW
open Module

variable {k X : Type} [Field k] [AddCommGroup X] [Module k X] {m n : ℕ}
    (B : X →ₗ[k] X →ₗ[k] k)

theorem extra_vector (hm : m < n)
    (E : Vec k n →ₗ[k] X) (hi : Function.Injective E) (he : ∀ v, B (E v) (E v) = 0)
    (F : Vec k m →ₗ[k] X) :
    ∃ x, B x x = 0 ∧ (∀ v, polar B x (F v) = 0) ∧ x ∉ LinearMap.range F := by
  let T := F.dualMap.comp ((polar B).comp E)
  let K := LinearMap.ker T
  let U := (LinearMap.range T).dualCoannihilator
  by_contra! h
  have hl : LinearMap.range (E.comp K.subtype) ≤ LinearMap.range (F.comp U.subtype) := by
    rintro _ ⟨x,rfl⟩
    have hx : T x.val = 0 := x.property
    obtain ⟨y,hy⟩ := h (E x.val) (he x.val) (fun v => DFunLike.congr_fun hx v)
    have hu : y ∈ U := by
      rw [show U = (LinearMap.range T).dualCoannihilator from rfl,
        Submodule.mem_dualCoannihilator]
      rintro _ ⟨z,rfl⟩
      change polar B (E z) (F y) = 0
      rw [hy,polar_isotropic B E he]
    exact ⟨⟨y,hu⟩,hy⟩
  have hr := (Submodule.finrank_mono hl).trans (F.comp U.subtype).finrank_range_le
  have hinj : Function.Injective (E.comp K.subtype) := hi.comp K.injective_subtype
  rw [LinearMap.finrank_range_of_inj hinj] at hr
  have he₁ := T.finrank_range_add_finrank_ker
  have he₂ := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range T)
  simp only [Vec,finrank_fintype_fun_eq_card,Fintype.card_fin] at he₁ he₂
  exact hm.not_ge (he₁.symm.trans_le ((Nat.add_le_add_left hr _).trans_eq he₂))

theorem extra_pair (hs : Function.Surjective (polar B)) (hm : m < n)
    (E : Vec k n →ₗ[k] X) (hi : Function.Injective E) (he : ∀ v, B (E v) (E v) = 0)
    (F : Vec k m →ₗ[k] X) :
    ∃ x y, B x x = 0 ∧ B y y = 0 ∧ polar B x y ≠ 0 ∧
      (∀ v, polar B x (F v) = 0) ∧ ∀ v, polar B y (F v) = 0 := by
  obtain ⟨x,hx,hf,hn⟩ := extra_vector B hm E hi he F
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hn
  push Not at hn
  obtain ⟨l,hl,hlx⟩ := hn
  obtain ⟨y,hy⟩ := hs l
  have hne : polar B y x ≠ 0 := by rwa [hy]
  let d := B y y / polar B y x
  refine ⟨x,y-d • x,hx,?_,?_,hf,fun v => ?_⟩
  · rw [diag_sub,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,hx,
      mul_zero,mul_zero,add_zero,map_smul,smul_eq_mul,show d * polar B y x = B y y from
        div_mul_cancel₀ _ hne,sub_self]
  · have hxx : polar B x x = 0 := by rw [polar_apply,hx,zero_add]
    rwa [map_sub,map_smul,smul_eq_mul,hxx,mul_zero,sub_zero,polar_swap]
  rw [map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,hf,smul_zero,sub_zero,hy]
  exact (Submodule.mem_dualAnnihilator _).mp hl (F v) ⟨v,rfl⟩

end IW
end

noncomputable section
namespace IW
open Inert

variable {k : Type} [Field k] {n : ℕ}

theorem tail_nonzero (hn : 2 ≤ n) (L : P k n →ₗ[k] k)
    (hL : ∃ x, mid x = x ∧ L x ≠ 0)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hE : ∀ i : J n, n ≤ i.val → i.val + 1 < 2*n → L (Pi.single (e i) 1) = 0) :
    ∃ x, L (tail hn x) ≠ 0 := by
  obtain ⟨x,hx,hnx⟩ := hL
  let F := (front hn).codRestrict (space L) (front_mem hn hE)
  have hi : Function.Injective F := by
    intro a b hab
    exact front_injective hn (congrArg Subtype.val hab)
  have ht := (LinearMap.dualMap_surjective_of_injective hi).comp (form_onto hZ)
  obtain ⟨a,ha⟩ := ht ((front hn).dualMap (polar half x))
  have hmid : mid (x-a.val) = x-a.val := by rw [mid_sub,hx,(mem_space.mp a.property).1]
  have hpol (v) : polar half (x-a.val) (front hn v) = 0 := by
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
    exact (DFunLike.congr_fun ha v).symm
  obtain ⟨p,u,hu⟩ := tail_decompose hn hmid hpol
  refine ⟨u,fun hz => hnx ?_⟩
  have he := congrArg L hu
  rwa [map_sub,map_add,(mem_space.mp a.property).2,(mem_space.mp (front_mem hn hE p)).2,
    hz,sub_zero,add_zero] at he

theorem hyper_frame {L : P k n →ₗ[k] k} (hs : hyper L) :
    ∃ E : Vec k n →ₗ[k] space L, Function.Injective E ∧
      ∀ x, form L (E x) (E x) = 0 := by
  obtain ⟨D,hi,hr,hq⟩ := hs
  let E := D.comp (LinearMap.inl k (Vec k n) (Vec k n))
  have he (x) : E x ∈ space L := mem_space.mpr (hr ▸ ⟨(x,0),rfl⟩)
  refine ⟨E.codRestrict (space L) he,fun x y h => ?_,fun x => ?_⟩
  · have eq : D (x,0) = D (y,0) := congrArg Subtype.val h
    exact congrArg Prod.fst (hi eq)
  rw [form_diag]
  change Q (D (x,0)) = _
  simp [hq]

theorem split_tail (hn : 2 ≤ n) (L : P k n →ₗ[k] k)
    (hL : ∃ x, mid x = x ∧ L x ≠ 0)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0) (hs : hyper L)
    (hE : ∀ i : J n, n ≤ i.val → i.val + 1 < 2*n → L (Pi.single (e i) 1) = 0) :
    let d := (⟨2*n-1,by omega⟩ : J n)
    let T := fun x : Fin 3 → k =>
      x 0 • Pi.single (e d) 1 + x 1 • Pi.single (f d) 1 + x 2 • (Pi.single z 1 : P k n)
    (∃ x, L (T x) ≠ 0) ∧ (∃ x y, Q (T x) = 0 ∧ Q (T y) = 0 ∧
      Q (T x + T y) ≠ 0 ∧ L (T x) = 0 ∧ L (T y) = 0) := by
  refine ⟨tail_nonzero hn L hL hZ hE,?_⟩
  change ∃ u v, Q (tail hn u : P k n) = 0 ∧ Q (tail hn v) = 0 ∧
    Q (tail hn u + tail hn v) ≠ 0 ∧ L (tail hn u) = 0 ∧ L (tail hn v) = 0
  obtain ⟨E,hi,he⟩ := hyper_frame hs
  let F := (front hn).codRestrict (space L) (front_mem hn hE)
  obtain ⟨x,y,hx,hy,hxy,hpx,hpy⟩ :=
    extra_pair (form L) (form_onto hZ) (by omega : n-1 < n) E hi he F
  have hx' : ∀ v, polar half x.val (front hn v) = 0 := hpx
  have hy' : ∀ v, polar half y.val (front hn v) = 0 := hpy
  have hq : Q (x.val+y.val) ≠ 0 := by
    have he := (form_polar x y).symm.trans_ne hxy
    rw [form_diag] at hx hy
    rwa [pol,hx,hy,sub_zero,sub_zero] at he
  obtain ⟨p,u,hu⟩ := tail_decompose hn (mem_space.mp x.property).1 hx'
  obtain ⟨q,v,hv⟩ := tail_decompose hn (mem_space.mp y.property).1 hy'
  have eu : tail hn u = x.val - front hn p := by rw [hu,add_sub_cancel_left]
  have ev : tail hn v = y.val - front hn q := by rw [hv,add_sub_cancel_left]
  have hu' : L (front hn p) = 0 := (mem_space.mp (front_mem hn hE p)).2
  have hv' : L (front hn q) = 0 := (mem_space.mp (front_mem hn hE q)).2
  rw [form_diag] at hx hy
  refine ⟨u,v,?_,?_,?_,?_,?_⟩
  · rw [eu,Q_sub,hx,front_Q,pol_eq,hx',zero_add,sub_self]
  · rw [ev,Q_sub,hy,front_Q,pol_eq,hy',zero_add,sub_self]
  · rwa [eu,ev,sub_add_sub_comm,← map_add,Q_sub,front_Q,pol_add,pol_eq,pol_eq,hx',hy',
      zero_add,add_zero,sub_zero]
  · rw [eu,map_sub,(mem_space.mp x.property).2,hu',sub_self]
  rw [ev,map_sub,(mem_space.mp y.property).2,hv',sub_self]

end IW
end

noncomputable section
namespace IW
open Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a : G} {L : P k n →ₗ[k] k} {c : k}

def changed (g : G →* M k n) (L : P k n →ₗ[k] k) (a : G) (c : k) : P k n →ₗ[k] k :=
  c • L.comp (g a⁻¹).mulVecLin

theorem changed_apply (g : G →* M k n) (L : P k n →ₗ[k] k) (a : G) (c : k)
    (x : P k n) : changed g L a c x = c * L ((g a⁻¹).mulVec x) := rfl

theorem changed_act (g : G →* M k n) (L : P k n →ₗ[k] k) (a : G) (c : k)
    (x : P k n) : changed g L a c ((g a).mulVec x) = c * L x := by
  rw [changed_apply,Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,map_one,Matrix.one_mulVec]

theorem changed_mem (ha : Diag g a) {x : P k n} (hx : x ∈ Z L) (c : k) :
    (g a).mulVec x ∈ Z (changed g L a c) := by
  refine ⟨ha.mid hx.1,?_⟩
  rw [changed_act,hx.2,mul_zero]

theorem changed_back (hg : model g) (ha : Diag g a) (hc : c ≠ 0) {x : P k n}
    (hx : x ∈ Z (changed g L a c)) : (g a⁻¹).mulVec x ∈ Z L := by
  refine ⟨(ha.inv hg).mid hx.1,?_⟩
  exact (mul_eq_zero.mp (show c * L ((g a⁻¹).mulVec x) = 0 from hx.2)).resolve_left hc

theorem changed_hyper (hg : model g)
    (hL : ∃ x, mid x = x ∧ L x ≠ 0)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0) (hs : hyper L)
    (ha : Diag g a) (hc : c ≠ 0) :
    (∃ x, mid x = x ∧ changed g L a c x ≠ 0) ∧
    (∀ x ∈ Z (changed g L a c), (∀ y ∈ Z (changed g L a c), pol x y = 0) → x = 0) ∧
      hyper (changed g L a c) := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,hx,hl⟩ := hL
    exact ⟨_,ha.mid hx,by rw [changed_act];exact mul_ne_zero hc hl⟩
  · intro x hx hp
    have he := hZ _ (changed_back hg ha hc hx) (by
      intro y hy
      rw [← ppol hg a,Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,Matrix.one_mulVec]
      exact hp _ (changed_mem ha hy c))
    have ht := congrArg (g a).mulVec he
    rwa [Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,Matrix.one_mulVec,Matrix.mulVec_zero] at ht
  obtain ⟨D,hi,hr,hq⟩ := hs
  refine ⟨(g a).mulVecLin.comp D,?_,?_,fun x => (mq hg a _).trans (hq x)⟩
  · exact (Matrix.mulVec_injective_of_isUnit ((Group.isUnit a).map g)).comp hi
  apply Set.Subset.antisymm
  · rintro _ ⟨y,rfl⟩
    exact changed_mem ha (hr ▸ Set.mem_range_self y) c
  intro x hx
  have he := changed_back hg ha hc hx
  rw [← hr] at he
  obtain ⟨y,hy⟩ := he
  refine ⟨y,?_⟩
  change (g a).mulVec (D y) = x
  rw [hy,Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,Matrix.one_mulVec]

end IW
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}

def triV (hn : 2 ≤ n) : IFreq.Triple k →ₗ[k] P k n where
  toFun x := x 0 • std (e (hi hn)) + x 1 • std (f (hi hn)) + x 2 • std z
  map_add' x y := by simp only [Pi.add_apply,add_smul];abel
  map_smul' a x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,smul_add,smul_smul]

def ternary (hn : 2 ≤ n) (x : P k n) :=
  ∀ i : I n, i ≠ e (hi hn) → i ≠ f (hi hn) → i ≠ z → x i = 0

theorem ternary.low {hn : 2 ≤ n} {x : P k n} (hx : ternary hn x) : mid x = x := by
  apply (IW.mid_eq _).mpr
  intro i hi
  exact hx i (by rintro rfl;exact hi (lev_hi hn))
    (by rintro rfl;exact hi (lev_hi_f hn)) (by rintro rfl;exact hi rfl)

theorem triV_support (hn : 2 ≤ n) (x : IFreq.Triple k) : ternary hn (triV hn x) := by
  intro i he hf hz
  simp [triV,std_ap,he,hf,hz]

theorem triV_Q (hn : 2 ≤ n) (x : IFreq.Triple k) : Q (triV hn x) = IFreq.Q x := by
  have he (i : J n) :
      triV hn x (e i) * triV hn x (f i) = if i=hi hn then x 0*x 1 else 0 := by
    by_cases h : i=hi hn <;> simp [triV,std_ap,e,f,z,h]
  rw [Q]
  simp only [he,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp [IFreq.Q,triV,std_ap,e,f,z]

theorem triV_surj (hn : 2 ≤ n) {x : P k n} (hx : ternary hn x) :
    ∃ t : IFreq.Triple k, triV hn t = x := by
  refine ⟨![x (e (hi hn)),x (f (hi hn)),x z],?_⟩
  funext l
  by_cases he : l=e (hi hn)
  · subst l;simp [triV,e,f,z,std_ap]
  by_cases hf : l=f (hi hn)
  · subst l;simp [triV,e,f,z,std_ap]
  by_cases hz : l=z
  · subst l;simp [triV,e,f,z,std_ap]
  exact (triV_support hn _ l he hf hz).trans (hx l he hf hz).symm

def keepsThree (hn : 2 ≤ n) (g : G →* M k n) (r : G) :=
  ∀ x : P k n, ternary hn x → ternary hn ((g r).mulVec x)

def coor (hn : 2 ≤ n) (g : G →* M k n) (r : G) : IFreq.Triple k →ₗ[k] P k n :=
  -((g r⁻¹).mulVecLin.comp (triV hn))

theorem coor_at (hn : 2 ≤ n) (g : G →* M k n) (r : G) (x : IFreq.Triple k) :
    coor hn g r x = -((g r⁻¹).mulVec (triV hn x)) := rfl

variable {g : G →* M k n} {r : G} {hn : 2 ≤ n}

theorem ternary.neg {x : P k n} (hx : ternary hn x) : ternary hn (-x) :=
  fun i a b c => by rw [Pi.neg_apply,hx _ a b c,neg_zero]

theorem coor_support (hr : keepsThree hn g r⁻¹) (x : IFreq.Triple k) :
    ternary hn (coor hn g r x) := (hr _ (triV_support hn x)).neg

theorem coor_surj (hr : keepsThree hn g r) {x : P k n} (hx : ternary hn x) :
    ∃ t : IFreq.Triple k, coor hn g r t = x := by
  obtain ⟨y,hy⟩ := triV_surj hn (hr x hx).neg
  refine ⟨y,?_⟩
  rw [coor_at,hy,Matrix.mulVec_neg,neg_neg,Matrix.mulVec_mulVec,← map_mul,inv_mul_cancel,
    map_one,Matrix.one_mulVec]

theorem coor_Q (hg : model g) (hn : 2 ≤ n) (r : G) (x : IFreq.Triple k) :
    Q (coor hn g r x) = IFreq.Q x := by
  rw [coor_at,← neg_one_smul k,Qscalar,neg_sq,one_pow,one_mul,mq hg,triV_Q]

theorem coor_move (hn : 2 ≤ n) (g : G →* M k n) (r : G) (x : IFreq.Triple k) :
    (g r).mulVec (coor hn g r x) = -(triV hn x) := by
  rw [coor_at,Matrix.mulVec_neg,Matrix.mulVec_mulVec,← map_mul,mul_inv_cancel,map_one,
    Matrix.one_mulVec]

theorem coor_split (hg : model g) (hr : keepsThree hn g r) (L : P k n →ₗ[k] k)
    (hl : ∃ x, mid x=x ∧ L x ≠ 0)
    (hz : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hs : hyper L)
    (he : ∀ i : J n, n ≤ i.val → i.val+1<2*n → L (Pi.single (e i) 1) = 0) :
    L.comp (coor hn g r) ≠ 0 ∧ IFreq.Split (L.comp (coor hn g r)) := by
  obtain ⟨hf,hxy⟩ := IW.split_tail hn L hl hz hs he
  change ∃ x, L (triV hn x) ≠ 0 at hf
  change ∃ x y, Q (triV hn x) = 0 ∧ Q (triV hn y) = 0 ∧ Q (triV hn x+triV hn y) ≠ 0 ∧
    L (triV hn x) = 0 ∧ L (triV hn y) = 0 at hxy
  obtain ⟨t,ht⟩ := hf
  obtain ⟨x,y,hx,hy,hxy,hlx,hly⟩ := hxy
  obtain ⟨u,hu⟩ := coor_surj hr (triV_support hn x)
  obtain ⟨v,hv⟩ := coor_surj hr (triV_support hn y)
  obtain ⟨z,hz⟩ := coor_surj hr (triV_support hn t)
  rw [← hu] at hx hlx
  rw [← hv] at hy hly
  rw [← hu,← hv,← map_add,coor_Q hg] at hxy
  rw [coor_Q hg] at hx hy
  refine ⟨?_,u,v,hx,hy,hxy,hlx,hly⟩
  intro h
  apply ht
  rw [← hz]
  exact DFunLike.congr_fun h z

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}
    {g : G →* M k n} {a r : G} {hn : 2 ≤ n}

theorem auxKeeps (ha : MonoRep g (auxW hn) a) : keepsThree hn g a := by
  intro x hx i h1 h2 hz
  obtain ⟨l,rfl⟩ := (auxW hn).surjective i
  rw [ha.apply,hx l (by rintro rfl;exact h1 (aux_hi hn))
    (by rintro rfl;exact h2 (aux_hi_f hn)) (by rintro rfl;exact hz (aux_signed hn).z),mul_zero]

theorem auxInv (ha : MonoRep g (auxW hn) a) : keepsThree hn g a⁻¹ := by
  intro x hx i h1 h2 hz
  rw [ha.back,hx _ (fun h => h1 ((auxW hn).injective (h.trans (aux_hi hn).symm)))
    (fun h => h2 ((auxW hn).injective (h.trans (aux_hi_f hn).symm)))
    (fun h => hz ((auxW hn).injective (h.trans (aux_signed hn).z.symm))),mul_zero]

def push3 (hg : model g) (ha : MonoRep g (auxW hn) a) (x : IFreq.Triple k) :=
  pushN hn hg (coor_support (auxInv ha) x).low

theorem push3_U (hg : model g) (ha : MonoRep g (auxW hn) a) (x : IFreq.Triple k) :
    U g (push3 hg ha x) := pushN_mem _ _ _

theorem push3_g (hg : model g) (ha : MonoRep g (auxW hn) a) (x : IFreq.Triple k) :
    g (push3 hg ha x) = rad hn (coor hn g a x) := gpushN _ _ _

theorem push3_add (gi : Function.Injective g) (hg : model g) (ha : MonoRep g (auxW hn) a)
    (x y : IFreq.Triple k) : push3 hg ha (x+y) = push3 hg ha x * push3 hg ha y := by
  apply gi
  rw [push3_g,map_add,map_mul,push3_g,push3_g,rad_prod hn (coor_support (auxInv ha) x).low
    (coor_support (auxInv ha) y).low]

theorem push3_zero (gi : Function.Injective g) (hg : model g) (ha : MonoRep g (auxW hn) a) :
    push3 hg ha 0 = 1 := by
  apply gi
  rw [push3_g,map_zero,rad_zero,map_one]

theorem push3_neg (gi : Function.Injective g) (hg : model g) (ha : MonoRep g (auxW hn) a)
    (x : IFreq.Triple k) : (push3 hg ha x)⁻¹ = push3 hg ha (-x) := by
  apply inv_eq_of_mul_eq_one_right
  rw [← push3_add gi,add_neg_cancel,push3_zero gi]

theorem tri_nfix (hn : 2 ≤ n) {y : P k n} (hy : ternary hn y) {i : I n}
    (hF : i ≠ F hn) (he : i ≠ e (hi hn)) (hf : i ≠ f (hi hn)) (hz : i ≠ z) :
    (rad hn y).mulVec (std i) = std i := by
  have hpol : pol y (std i) = 0 := by
    rw [IW.pol_eq,IW.polar_swap,← IW.pol_eq]
    rcases i with l|l|⟨⟩
    · change pol (Pi.single (e l) 1) y = _
      rw [epol]
      exact hy _ (by simp [e,f]) (by simpa [e,f] using he) (by simp [f,z])
    · change pol (Pi.single (f l) 1) y = _
      rw [fpol]
      exact hy _ (by simpa [e,f] using hf) (by simp [e,f]) (by simp [e,z])
    exact (hz rfl).elim
  rw [rad_apply,hpol,std_ap,ite_eq_right hF.symm,zero_smul,add_zero,zero_mul,add_zero,
    zero_smul,sub_zero]

def chartT (hg : model g) (r : G) (ha : MonoRep g (auxW hn) a) (x : IFreq.Triple k) :=
  r * push3 hg ha x * a⁻¹

theorem chart_lo (gi : Function.Injective g) (hg : model g)
    (hr : MonoRep g (wStd hn) r) (ha : MonoRep g (auxW hn) a) (x : IFreq.Triple k) :
    (g (chartT hg r ha x)⁻¹).mulVec (std (e (lo hn))) =
      std (f (lo hn)) + triV hn x - IFreq.Q x • std (e (lo hn)) := by
  have hy := (coor_support (auxInv ha) (-x)).low
  have h0 : (g a).mulVec (std (F hn)) = std (f (lo hn)) := by
    rw [ha.unit (by simp [F,f,z]),aux_F]
  have h1 : (g a).mulVec (std (E hn)) = std (e (lo hn)) := by
    rw [ha.unit (by simp [E,e,z]),aux_E]
  have h2 := coor_Q hg hn a (-x)
  have h3 : IFreq.Q (-x) = IFreq.Q x := by simp [IFreq.Q]
  have h4 : triV hn (-x) = -triV hn x := map_neg _ _
  rw [chartT,mul_inv_rev,inv_inv,mul_inv_rev,map_mul,map_mul,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,hr.symunit (by simp [F,f,z]) (wStd_F hn),push3_neg gi]
  change (g a).mulVec ((g (pushN hn hg hy)).mulVec (std (F hn))) = _
  rw [pushN_F,Matrix.mulVec_sub,Matrix.mulVec_add,Matrix.mulVec_smul,h0,h1,coor_move,
    h2,h3,h4,neg_neg]

theorem chart_early (gi : Function.Injective g) (hg : model g)
    (hr : MonoRep g (wStd hn) r) (ha : MonoRep g (auxW hn) a) (x : IFreq.Triple k)
    (l : J n) (hl : l.val < (lo hn).val) :
    (g (chartT hg r ha x)⁻¹).mulVec (std (e l)) = std (e l) := by
  let i := (wStd hn).symm (e l)
  have hw : wStd hn i = e l := (wStd hn).apply_symm_apply _
  have hl' : l ≠ lo hn := fun h => hl.ne (congrArg Fin.val h)
  have hh : l ≠ hi hn := by
    intro he;subst l;dsimp [hi,lo] at hl;omega
  have hf : i ≠ F hn := by
    intro h;rw [h,wStd_F] at hw
    exact hl' (by simpa [e] using hw.symm)
  have he : i ≠ e (hi hn) := by
    intro h;rw [h,wStd_hi] at hw
    exact hh (by simpa [e] using hw.symm)
  have hj : i ≠ f (hi hn) := by
    intro h
    have H : wStd hn (f (hi hn)) = f (hi hn) := by
      change wStd hn (bar (e (hi hn))) = _
      rw [signed_std hn,wStd_hi];rfl
    rw [h,H] at hw
    simp [e,f] at hw
  have hz : i ≠ z := by intro h;rw [h,(signed_std hn).z] at hw;simp [e,z] at hw
  have haux : auxW hn i = e l := by
    change flipEnd hn (wStd hn i) = _
    rw [hw,flipEnd,Equiv.swap_apply_of_ne_of_ne (by simpa [e] using hl') (by simp [e,f])]
  rw [chartT,mul_inv_rev,inv_inv,mul_inv_rev,map_mul,map_mul,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,hr.symunit hz hw,push3_neg gi,push3_g,
    tri_nfix hn (coor_support (auxInv ha) _) hf he hj hz,ha.unit hz,haux]

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a b d r : G} {hn : 2 ≤ n} {ψ : k → ℂ} {L : P k n →ₗ[k] k}
    {c : A k n} {ord : k → ℤ} {π : k} {α : J n → ℂ}
    {X : Submodule ℂ (G → ℂ)} {R : ℕ → (↥X →ₗ[ℂ] ↥X)}

def path3 (hg : model g) (ha : MonoRep g (auxW hn) a) (d : G) (Y : IFreq.Triple k) :=
  d⁻¹ * push3 hg ha Y * d

theorem path3_add (gi : Function.Injective g) (hg : model g)
    (ha : MonoRep g (auxW hn) a) (d : G) (Y T : IFreq.Triple k) :
    path3 hg ha d (Y+T) = path3 hg ha d Y * path3 hg ha d T := by
  simp only [path3,push3_add gi,mul_assoc,mul_inv_cancel_left]

def Dthree (gi : Function.Injective g) (hg : model g) (ha : MonoRep g (auxW hn) a)
    (d : G) : Subgroup G where
  carrier := Set.range (path3 hg ha d)
  one_mem' := ⟨0,by simp only [path3,push3_zero gi,mul_one,inv_mul_cancel]⟩
  mul_mem' := by
    rintro _ _ ⟨Y,rfl⟩ ⟨T,rfl⟩
    exact ⟨Y+T,path3_add gi hg ha d Y T⟩
  inv_mem' := by
    rintro _ ⟨Y,rfl⟩
    exact ⟨-Y,by simp only [path3,mul_inv_rev,inv_inv,push3_neg gi,mul_assoc]⟩

theorem Dthree_le (gi : Function.Injective g) (hg : model g)
    (ha : MonoRep g (auxW hn) a) (hd : IW.Diag g d) :
    Dthree gi hg ha d ≤ IT.unip g := by
  rintro _ ⟨Y,rfl⟩
  have h := normalize_U hg (hd.inv hg).tri (push3_U hg ha Y)
  rw [inv_inv] at h
  exact h

theorem Dthree_comm (gi : Function.Injective g) (hg : model g)
    (ha : MonoRep g (auxW hn) a) (d : G) :
    ∀ b ∈ Dthree gi hg ha d, ∀ t ∈ IT.pull d (Szero hg), b*t=t*b := by
  rintro _ ⟨Y,rfl⟩ t ht
  have he : push3 hg ha Y * (d*t*d⁻¹) = (d*t*d⁻¹) * push3 hg ha Y :=
    IFreq.stab_comm hn gi hg (IT.mem_pull.mp ht) (coor_support (auxInv ha) Y).low
      (coor_support (auxInv ha) Y)
  have e := congrArg (fun b => d⁻¹*b*d) he
  simpa only [path3,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using e

def char3 (_ha : MonoRep g (auxW hn) a) (L : P k n →ₗ[k] k) (d : G) :=
  (IW.changed g L d (g d (F hn) (F hn))).comp (coor hn g a)

theorem path3_char (hg : model g) (ha : MonoRep g (auxW hn) a) (hd : IW.Diag g d)
    (ψ : k → ℂ) (L : P k n →ₗ[k] k) (c : A k n) (Y : IFreq.Triple k) :
    ζ hn g ψ L c (path3 hg ha d Y) = ψ (char3 ha L d Y) :=
  push_char hn hg hd ψ L c (coor_support (auxInv ha) Y).low

theorem char3_split (hg : model g) (ha : MonoRep g (auxW hn) a)
    (hL : ∃ x, mid x=x ∧ L x ≠ 0)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hs : hyper L) (hd : Admissible g L d) :
    char3 ha L d ≠ 0 ∧ IFreq.Split (char3 ha L d) := by
  obtain ⟨hz,hl,ht⟩ := IW.changed_hyper hg hL hZ hs hd.1 (hd.1.diag_ne (F_ne hn))
  apply coor_split hg (auxKeeps ha) _ hz hl ht
  intro i hi hj
  let j : Fin (n-1) := ⟨i.val-n,by omega⟩
  have he : i=tail j := by apply Fin.ext;dsimp [j,tail];omega
  rw [he,IW.changed_apply]
  change _ * L (IW.frame g d j) = 0
  rw [hd.2,mul_zero]

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a b d r : G} {hn : 2 ≤ n} {ψ : k → ℂ} {L : P k n →ₗ[k] k}
    {c : A k n} {ord : k → ℤ} {π : k} {α : J n → ℂ}
    {X : Submodule ℂ (G → ℂ)} {R : ℕ → (↥X →ₗ[ℂ] ↥X)}

theorem has_profile (s : Scale k q ord π) :
    ∃ φ : IFreq.Triple k → ℂ, IFreq.Profile q φ := by
  choose f hf using s.ds.size_power
  refine ⟨fun X => (-(q:ℂ)⁻¹)^(f X),fun X m h => ?_⟩
  have he : f X = m := (pow_right_strictMono₀ s.ds.big).injective ((hf X).symm.trans h)
  exact congrArg (fun j : ℕ => (-(q:ℂ)⁻¹)^j) he

theorem kill_generator (s : Scale k q ord π) (hreps : IFreq.Reps k q)
    (gi : Function.Injective g) (hg : model g) (h : BK g) (p : Parameters hn α)
    (hr : MonoRep g (wStd hn) r) (ha : MonoRep g (auxW hn) a)
    (h0 : ψ 0=1) (hne : ∃ x, ψ x ≠ 1) (c : A k n)
    (hL : ∃ x, mid x=x ∧ L x ≠ 0)
    (hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0)
    (hs : hyper L) (hd : Admissible g L d) (b : G) :
    IT.Annihilates (r*d) (Dthree gi hg ha d) (ζ hn g ψ L c)
      (fun x => phi h ord (par q hn α) (x*b)) := by
  obtain ⟨C,A,z,μ,hμ,hA,hφ⟩ := IFreq.sphere s hg h (par q hn α) (lo hn) (hi hn)
    (by dsimp [lo];omega) (by dsimp [hi];omega) (par_end s.qnz p).1 (par_end s.qnz p).2
    (chartT hg r ha) (chart_early gi hg hr ha) (chart_lo gi hg hr ha) (a*(d*b))
  obtain ⟨φ,hf⟩ := has_profile s
  have he (Y) : phi h ord (par q hn α) (r*d*path3 hg ha d Y*b) = C*φ (z+A Y) := by
    obtain ⟨m,hm⟩ := s.ds.size_power (z+A Y)
    rw [hf _ _ hm,← hφ Y m hm]
    simp only [chartT,path3,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left]
  obtain ⟨hn3,hs3⟩ := char3_split hg ha hL hZ hs hd
  obtain ⟨m,u,t,hm,hu,ht,hsum⟩ := IFreq.terminal_affine q ord π ψ s.ds.large s.ds.na
    s.hp s.ho s.hn hreps hne φ hf _ hn3 hs3 A μ hμ hA
  refine ⟨m,fun i => path3 hg ha d (u i),path3 hg ha d t,hm,fun i => ⟨⟨_,rfl⟩,?_⟩,
    ⟨_,rfl⟩,?_,?_⟩
  · rw [path3_char hg ha hd.1,hu,h0]
  · rwa [path3_char hg ha hd.1]
  rintro _ ⟨Y,rfl⟩
  simp only [← path3_add gi,he,map_add,← add_assoc,← Finset.mul_sum,hsum]

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a b d r : G} {hn : 2 ≤ n} {ψ : k → ℂ} {L : P k n →ₗ[k] k}
    {c : A k n} {ord : k → ℤ} {π : k} {α : J n → ℂ}
    {X : Submodule ℂ (G → ℂ)} {R : ℕ → (↥X →ₗ[ℂ] ↥X)}
    {s : Scale k q ord π} {H : Subgroup G} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : G →* Module.End ℂ V} {J₀ : ↥X →ₗ[ℂ] V}

structure Scene (s : Scale k q ord π) (g : G →* M k n) (hn : 2 ≤ n) (α : J n → ℂ)
    (ψ : k → ℂ) (L : P k n →ₗ[k] k) (c : A k n) (r : G) (X : Submodule ℂ (G → ℂ))
    (R : ℕ → (↥X →ₗ[ℂ] ↥X)) : Prop where
  gi : Function.Injective g
  hg : model g
  hr : MonoRep g (wStd hn) r
  h : BK g
  p : Parameters hn α
  reps : IFreq.Reps k q
  add : ∀ x y, ψ (x+y) = ψ x*ψ y
  h0 : ψ 0=1
  hne : ∃ x, ψ x ≠ 1
  eps : ∃ ε : ℝ, 0 < ε ∧ ∀ x : k, ‖x‖ < ε → ψ x = 1
  hc : ∀ i, c i ≠ 0
  hL : ∃ x, mid x=x ∧ L x ≠ 0
  hZ : ∀ x ∈ Z L, (∀ y ∈ Z L, pol x y = 0) → x = 0
  span : X = Submodule.span ℂ (Set.range fun b x => phi h ord (par q hn α) (x*b))
  cov : Covariant g ord q hn α X
  smooth : ∀ x : ↥X, ∃ ε : ℝ, 0 < ε ∧ ∀ h : G, (∀ i j, ‖(g h - 1) i j‖ < ε) →
      ∀ a, x.val (a*h) = x.val a
  shift : IT.TranslationStable X
  avg : ∀ i, IT.Average (ζ hn g ψ L c) X (IT.stage g s i) (R i)

theorem stabilizer_at (hg : model g) (hr : MonoRep g (wStd hn) r) (hd : IW.Diag g d)
    (u : G) : u ∈ IT.pull d (Szero hg) ↔
    u ∈ IT.unip g ∧ r*d*u*(r*d)⁻¹ ∈ parSub hg := by
  change U g (d*u*d⁻¹) ∧ (g (d*u*d⁻¹)).BlockTriangular (τ n) ↔ U g u ∧ Par g _
  rw [left_u_iff hg hd.tri,← level_w hn,← hr.ftri]
  simp only [mul_inv_rev,mul_assoc,Par]

variable [LocallyCompactSpace k] (D : Scene s g hn α ψ L c r X R)
include D

theorem Scene.data (hd : Admissible g L d) :
    IT.IntegralData (r*d) (IT.unip g) (IT.pull d (Szero D.hg)) (ζ hn g ψ L c) X
      (IT.stage g s) R := by
  have hm := IT.zeta_mul hn g ψ L c D.add
  refine ⟨IT.stage_mono g s,IT.stage_le g s,IT.stage_idx g s D.hg,D.shift,
    IT.zeta_one hn g ψ L c D.h0,hm,?_,?_,D.avg⟩
  · intro x u hu
    have hu' := IT.mem_pull.mp hu
    have he := IFreq.stab_char hn D.hg hd.1 ψ D.h0 L c hd.2 hu'
    have hv := D.hr.invariant s D.cov x (show U g (d*u*d⁻¹) from hu'.1)
      (by rw [level_w];exact hu'.2) d
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] at he hv
    rw [he,one_mul,mul_assoc,hv]
  intro i
  exact IT.finite_twist g _ _ (IT.stage_compact g s D.hg i)
    (fun a ha b hb => hm a ha.1 b hb.1)
    (IT.zeta_open hn g ψ L c D.add D.h0 D.eps) X D.smooth

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a b d r : G} {hn : 2 ≤ n} {ψ : k → ℂ} {L : P k n →ₗ[k] k}
    {c : A k n} {ord : k → ℤ} {π : k} {α : J n → ℂ}
    {X : Submodule ℂ (G → ℂ)} {R : ℕ → (↥X →ₗ[ℂ] ↥X)}
    {s : Scale k q ord π} {H : Subgroup G} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : G →* Module.End ℂ V} {J₀ : ↥X →ₗ[ℂ] V}

variable (D : Scene s g hn α ψ L c r X R)
include D

theorem Scene.factorPK (x : G) :
    ∃ b ∈ parSub D.hg, ∃ l ∈ {y | K g y}, x=b*l := by
  obtain ⟨b,hb,hk⟩ := D.h x
  exact ⟨b,bpar hb,b⁻¹*x,hk,(mul_inv_cancel_left b x).symm⟩

variable [LocallyCompactSpace k] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (emb : Topology.IsClosedEmbedding g)
include emb

theorem Scene.bounded (hd : IW.Diag g d) (x : ↥X)
    (hb : b ∈ IT.orbit (parSub D.hg) (IT.unip g) (r*d))
    (hz : ∀ y ∈ closure (IT.orbit (parSub D.hg) (IT.unip g) b) \
      IT.orbit (parSub D.hg) (IT.unip g) b, x.val y = 0) :
    IT.BoundedAt (r*d) (IT.unip g) (IT.pull d (Szero D.hg)) (IT.stage g s) x := by
  exact IT.bounded_at_rep (parSub D.hg) (IT.unip g) _ _ _ (r*d) x
    (triClosed D.hg emb.continuous _) (Kcompact D.hg emb) D.factorPK
    (fun m => emb.isEmbedding.isInducing.isCompact_iff.mpr (IT.stage_compact g s D.hg m))
    (IT.stage_mono g s) (IT.stage_le g s) (fun u => (IT.stage_cover g s u).mp)
    (cell_local D.hg emb.continuous _) (stabilizer_at D.hg D.hr hd)
    (closed_support emb.continuous (D.smooth x)) (D.cov.zeros x) hb hz

variable [T2Space G] [SecondCountableTopology G]

theorem Scene.detect (x : ↥X) {T : Set G}
    (hT : IsClosed T) (hst : IT.Stable (parSub D.hg) (IT.unip g) T)
    (hne : ∀ m, ∃ y ∈ T, (R m x).val y ≠ 0) :
    ∃ l ∈ parSub D.hg, ∃ d : G, Admissible g L d ∧ ∃ u ∈ IT.unip g,
      l*(r*d)*u ∈ T ∧ ∃ N : ℕ, (∀ m ≥ N, (R m x).val (l*(r*d)*u) ≠ 0) ∧
      IT.BoundedAt (r*d) (IT.unip g) (IT.pull d (Szero D.hg)) (IT.stage g s) (R N x) := by
  obtain ⟨y,hy,N,he⟩ := IT.detect_average (parSub D.hg) (IT.unip g) _ T _ x R D.avg
    (triClosed D.hg emb.continuous _) (Kcompact D.hg emb) D.factorPK
    (fun m => emb.isEmbedding.isInducing.isCompact_iff.mpr (IT.stage_compact g s D.hg m))
    (IT.stage_mono g s) (IT.stage_le g s) (fun u => (IT.stage_cover g s u).mp)
    (cell_local D.hg emb.continuous) (fun z => closed_support emb.continuous (D.smooth z))
    D.cov.zeros hT hst hne
  have hl := live_of_average R D.avg x (N:=N) (b:=y) (fun m hm => (he m hm).1)
  obtain ⟨l,hp,d,hd,u,hu,rfl⟩ := hl.selected hn D.hg D.hr D.cov D.hne D.hc D.hL D.hZ
  exact ⟨l,hp,d,hd,u,hu,hy,N,fun m hm => (he m hm).1,
    D.bounded emb hd.1 _ (b:=l*(r*d)*u) ⟨l,hp,u,hu,rfl⟩ (he N le_rfl).2⟩

end Inert
end

noncomputable section
namespace Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n q : ℕ}
    {g : G →* M k n} {a b d r : G} {hn : 2 ≤ n} {ψ : k → ℂ} {L : P k n →ₗ[k] k}
    {c : A k n} {ord : k → ℤ} {π : k} {α : J n → ℂ}
    {X : Submodule ℂ (G → ℂ)} {R : ℕ → (↥X →ₗ[ℂ] ↥X)}
    {s : Scale k q ord π} {H : Subgroup G} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : G →* Module.End ℂ V} {J₀ : ↥X →ₗ[ℂ] V}

structure Presents (ρ : G →* Module.End ℂ V) (J₀ : ↥X →ₗ[ℂ] V) : Prop where
  onto : Function.Surjective J₀
  act : ∀ x : ↥X, ∀ a : G, ∃ y : ↥X, (∀ z, y.val z = x.val (z*a)) ∧ J₀ y = ρ a (J₀ x)

variable [LocallyCompactSpace k] (D : Scene s g hn α ψ L c r X R)
include D

theorem Scene.detect_class (hJ : Presents ρ J₀) (x : ↥X)
    (hx : J₀ x ∉ IT.relations ρ (IT.unip g) (ζ hn g ψ L c)) :
    ∃ l ∈ parSub D.hg, ∃ d : G, Admissible g L d ∧ ∃ u ∈ IT.unip g,
      ∃ N : ℕ, (∀ m ≥ N, (R m x).val (l*(r*d)*u) ≠ 0) ∧
      IT.BoundedAt (r*d) (IT.unip g) (IT.pull d (Szero D.hg)) (IT.stage g s) (R N x) := by
  let _ : TopologicalSpace G := TopologicalSpace.induced g inferInstance
  obtain ⟨ht,h2,hlc,hsc,emb⟩ := model_topology D.gi D.hg
  have hne (m : ℕ) : ∃ y ∈ (Set.univ : Set G), (R m x).val y ≠ 0 := by
    by_contra! h
    have he : R m x = 0 := Subtype.ext (funext fun y => h y (Set.mem_univ _))
    have hm := (D.avg m).modulo ρ J₀ hJ.act (IT.stage_le g s m) x
    rw [he,map_zero,zero_sub,Submodule.neg_mem_iff] at hm
    exact hx hm
  obtain ⟨l,hp,d,hd,u,hu,_,hz⟩ := D.detect emb x isClosed_univ
    (fun _ _ _ _ _ _ => Set.mem_univ _) hne
  exact ⟨l,hp,d,hd,u,hu,hz⟩

theorem Scene.hyper_top (hJ : Presents ρ J₀) (hs : hyper L) :
    IT.relations ρ (IT.unip g) (ζ hn g ψ L c) = ⊤ := by
  apply top_unique
  intro v _
  obtain ⟨x,rfl⟩ := hJ.onto v
  by_contra hx
  obtain ⟨l,hp,d,hd,u,hu,N,hN,hb⟩ := D.detect_class hJ x hx
  obtain ⟨a,ha⟩ := IW.represent g D.hg (auxW hn) (aux_signed hn)
  have ha' : MonoRep g (auxW hn) a := ha
  obtain ⟨k,hk⟩ := IT.terminal (D.data hd) (Dthree D.gi D.hg ha' d)
    (Dthree_le D.gi D.hg ha' hd.1) (Dthree_comm D.gi D.hg ha' d)
    (fun u => (IT.stage_cover g s u).mp) _ D.span (by
      rintro _ ⟨b,rfl⟩
      exact kill_generator s D.reps D.gi D.hg D.h D.p D.hr ha' D.h0 D.hne c
        D.hL D.hZ hs hd b) (R N x) hb
  obtain ⟨j,hj⟩ := (IT.stage_cover g s u).mp hu
  let m := max (max N j) k
  have hm : N ≤ m := (le_max_left _ _).trans (le_max_left _ _)
  have hm' : j ≤ m := (le_max_right _ _).trans (le_max_left _ _)
  have he := hk m (le_max_right _ _)
  rw [(D.avg m).absorb (D.avg N) (IT.stage_mono g s hm)] at he
  apply hN m hm
  rw [(D.avg m).eigen x u (IT.stage_mono g s hm' hj),D.cov.zeros _ l hp _ he,mul_zero]

end Inert
end

end LiuInert
