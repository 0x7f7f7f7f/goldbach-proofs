import Mathlib
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Obstruction
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.ProfiniteGroups

section WLH2Geom

noncomputable section
open scoped Classical
namespace WL

/-! The characteristic-p scalar calculation uses Artin–Schreier theory.
Over geometric function fields in characteristic zero, use the community
Tsen and crossed-product theorems through PL.geometric_split. The signs
are those of the relative lifting equations in WLDiscStep. -/

theorem h2_congr {G G' : Type} [Group G] [Group G'] [TopologicalSpace G]
    [TopologicalSpace G'] (p : ℕ) (e : G ≃ₜ* G')
    (h : H2Pull p (MonoidHom.id G')) : H2Pull p (MonoidHom.id G) := by
  intro c hl hc
  let z := fun x y => c (e.symm x) (e.symm y)
  have lz : IsLocallyConstant (Function.uncurry z) :=
    hl.comp_continuous ((e.symm.continuous.comp continuous_fst).prodMk
      (e.symm.continuous.comp continuous_snd))
  have cz : ∀ x y w, z x y + z (x*y) w = z y w + z x (y*w) := by
    intro x y w
    unfold z
    rw [map_mul,map_mul,hc]
  obtain ⟨d,ld,hd⟩ := h z lz cz
  refine ⟨d ∘ e, ld.comp_continuous e.continuous,fun x y => ?_⟩
  simp only [Function.comp_apply, map_mul, hd, MonoidHom.id_apply, z, e.symm_apply_apply]

theorem h2_char (p : ℕ) [Fact p.Prime] (F L : Type) [Field F] [Field L]
    [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] [CharP F p] :
    H2Pull p (MonoidHom.id Gal(L/F)) := by
  apply h2_congr p (PL.sep_equiv F L)
  let S := separableClosure F L
  have : IsSepClosed S := PL.sep_closed F L
  have : CharP S p := (Algebra.charP_iff F S p).mp inferInstance
  intro c hl hc
  have hc' (x y z) : c x (y*z) + c y z = c (x*y) z + c x y := by
    rw [add_comm, ← hc, add_comm]
  obtain ⟨d,ld,hd⟩ := ArtinSchreierTheory.exists_zmod_primitive_of_two_cocycle p c hc' hl
  refine ⟨-d,ld.neg,fun x y => ?_⟩
  simp only [MonoidHom.id_apply, Pi.neg_apply, ← hd x y]
  abel

def muEquiv (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharZero L] :
    ZMod p ≃+ Additive (rootsOfUnity p L) := by
  have : NeZero p := ⟨(Fact.out : Nat.Prime p).ne_zero⟩
  have : NeZero (p : L) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne p)⟩
  exact addEquivOfPrimeCardEq (by rw [Nat.card_eq_fintype_card,ZMod.card])
    (HasEnoughRootsOfUnity.natCard_rootsOfUnity L p)

def mu (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharZero L]
    (a : ZMod p) : Lˣ := (muEquiv p L a).toMul

theorem mu_inj (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharZero L] :
    Function.Injective (mu p L) :=
  Subtype.val_injective.comp (Additive.toMul.injective.comp (muEquiv p L).injective)

theorem mu_add {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharZero L]
    (a b : ZMod p) : mu p L (a+b) = mu p L a * mu p L b := by
  unfold mu
  rw [map_add]
  rfl

theorem mu_pow {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharZero L]
    (a : ZMod p) : mu p L a ^ p = 1 :=
  (mem_rootsOfUnity _ _).mp (muEquiv p L a).toMul.property

theorem mu_inv {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [IsAlgClosed L] [CharZero L]
    (x : Lˣ) (h : x ^ p = 1) : mu p L (Function.invFun (mu p L) x) = x := by
  apply Function.invFun_eq
  let y : rootsOfUnity p L := ⟨x,(mem_rootsOfUnity _ _).mpr h⟩
  refine ⟨(muEquiv p L).symm (Additive.ofMul y),?_⟩
  unfold mu
  rw [AddEquiv.apply_symm_apply]
  rfl

theorem h2_geom (p : ℕ) [Fact p.Prime] (C F L : Type) [Field C] [IsAlgClosed C]
    [Field F] [Algebra C F] [Field L] [CharZero L] [Algebra F L]
    [IsGalois F L] [IsAlgClosed L]
    (ht : Algebra.trdeg C F ≤ 1)
    (hm : ∀ x : L, x ^ p = 1 → ∃ y : F, algebraMap F L y = x) :
    H2Pull p (MonoidHom.id Gal(L/F)) := by
  have : IsQuasiAlgClosed F := IsQuasiAlgClosed.of_trdeg_le_one C ht
  have hv : PL.Geo.Vanish F L := fun _ f hf =>
    IsQuasiAlgClosed.exists_eq_of_isCocycle f hf
  have hf : PL.Geo.Factor F L := by
    intro Y _ _ _ z hz
    exact GaloisCohomology.exists_finiteGalois_factor_continuous_pair z hz
  intro c hl hc
  let z := fun x y => mu p L (c x y)
  have hz (x y w) : z y w * z x (y*w) = z (x*y) w * z x y := by
    dsimp only [z]
    rw [← mu_add, ← mu_add, ← hc, add_comm]
  obtain ⟨d,ld,hd,hp⟩ := PL.geometric_split hv hf p
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hm z
    (hl.comp (mu p L)) hz (fun a b => mu_pow _)
  refine ⟨Function.invFun (mu p L) ∘ d, ld.comp _,fun x y => ?_⟩
  apply mu_inj p L
  simp only [Function.comp_apply, MonoidHom.id_apply, mu_add,
    mu_inv _ (hp _)]
  exact hd x y

end WL

end

end WLH2Geom

section WLFrobCyclic

noncomputable section
open scoped Classical
namespace WL

/-! A continuous scalar splitting over the geometric kernel that commutes
with one lift of Frobenius extends to the whole arithmetic group. We keep
the coefficients in ZMod p by remembering a sufficiently long period. -/

variable {G : Type} [Group G] {p : ℕ}

structure FrobQuot [TopologicalSpace G] (H : Subgroup G) (t : G) : Prop where
  normal : H.Normal
  closed : IsClosed (H : Set G)
  approx : ∀ (U : Subgroup G) [U.Normal], IsOpen (U : Set G) →
    ∀ x : G, ∃ (h : H) (m : ℕ), QuotientGroup.mk' U x =
      QuotientGroup.mk' U ((h : G) * t ^ m)
  period : ∀ n : ℕ, 0 < n → ∃ V : Subgroup G, V.Normal ∧ IsOpen (V : Set G) ∧
    ∀ (h k : H) (i j : ℕ), ((h : G) * t ^ i)⁻¹ * ((k : G) * t ^ j) ∈ V →
      Nat.ModEq n i j

namespace FrobQuot

def track (c : G → G → ZMod p) (t : G) : ℕ → ZMod p
  | 0 => - c 1 1
  | n + 1 => track c t n + c (t^n) t

theorem track_period [Fact p.Prime] {Q : Type} [Group Q] [Finite Q] (π : G →* Q)
    (c : G → G → ZMod p) (t : G)
    (hc : ∀ x y : G, π x = π y → c x t = c y t) :
    ∃ n : ℕ, 0 < n ∧ ∀ i j, Nat.ModEq n i j →
      π (t ^ i) = π (t ^ j) ∧ track c t i = track c t j := by
  let d := orderOf (π t)
  have hπ (m : ℕ) : π (t ^ (m+d)) = π (t ^ m) := by
    rw [map_pow,pow_add,pow_orderOf_eq_one,mul_one,map_pow]
  let b := track c t d - track c t 0
  have hb (m : ℕ) : track c t (m+d) = track c t m + b := by
    induction m with
    | zero => simp [b]
    | succ m ih =>
      rw [Nat.succ_add, track, ih, track,hc _ _ (hπ m)]
      abel
  have hb' (m k : ℕ) : track c t (m+d*k) = track c t m + k • b := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc,hb,ih,succ_nsmul,add_assoc]
  have hp (m : ℕ) : track c t (m+d*p) = track c t m := by
    rw [hb',nsmul_eq_mul,ZMod.natCast_self,zero_mul,add_zero]
  have hmod (m : ℕ) : track c t m = track c t (m % (d*p)) := by
    have aux (r k : ℕ) : track c t (r+(d*p)*k) = track c t r := by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ,← Nat.add_assoc,hp,ih]
    simpa only [Nat.mod_add_div] using aux (m % (d*p)) (m / (d*p))
  refine ⟨d*p,mul_pos (orderOf_pos _) (Fact.out : Nat.Prime p).pos,fun i j he => ⟨?_,?_⟩⟩
  · rw [map_pow,map_pow]
    exact pow_eq_pow_of_modEq (he.of_dvd (dvd_mul_right d p)) (pow_orderOf_eq_one _)
  · exact (hmod i).trans ((congrArg (track c t) he).trans (hmod j).symm)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G]

theorem section_data [Fact p.Prime] {H : Subgroup G} {t : G} (q : FrobQuot H t)
    (c : G → G → ZMod p) (hc : Cocycle c) (b : H → ZMod p) (hb : IsLocallyConstant b) :
    ∃ B : G → ZMod p, IsLocallyConstant B ∧
      (∀ (h : H) (m : ℕ), B ((h : G) * t ^ m) =
        b h + track c t m + c h (t^m)) ∧
      ∀ x y : G, ∃ (h k : H) (i j : ℕ),
        B (x*y) = B (((h : G) * t^i) * ((k : G) * t^j)) ∧
        B x = B ((h : G) * t^i) ∧ B y = B ((k : G) * t^j) ∧
        c x y = c ((h : G) * t^i) ((k : G) * t^j) := by
  obtain ⟨U,hnu,hou,hu,hbu⟩ := PL.locally_constant_pair H q.closed c hc.1 b hb
  have : Finite (G ⧸ U) := U.quotient_finite_of_isOpen hou
  let π := QuotientGroup.mk' U
  have cf (x y u v : G) (h : π x = π u) (h' : π y = π v) : c x y = c u v := by
    obtain ⟨a,ha,rfl⟩ := (QuotientGroup.mk'_eq_mk' U).mp h
    obtain ⟨b',hb',rfl⟩ := (QuotientGroup.mk'_eq_mk' U).mp h'
    exact (hu x y a b' ha hb').symm
  have bf (x y : H) (h : π x = π y) : b x = b y := by
    have hxy : ↑(x⁻¹ * y) ∈ U := QuotientGroup.eq.mp h
    simpa only [inv_mul_cancel_left,mul_inv_cancel_left] using (hbu x (x⁻¹*y) hxy).symm
  obtain ⟨n,hn,hper⟩ := track_period π c t (fun x y e => cf x t y t e rfl)
  obtain ⟨V,hnv,hov,hv⟩ := q.period n hn
  let W := U ⊓ V
  have how : IsOpen (W : Set G) := hou.inter hov
  have : DiscreteTopology (G ⧸ W) := QuotientGroup.discreteTopology how
  let α := QuotientGroup.mk' W
  have hp (x y : G) (he : α x = α y) : π x = π y :=
    QuotientGroup.eq.mpr (show x⁻¹ * y ∈ W from QuotientGroup.eq.mp he).1
  have rep (z : G ⧸ W) : ∃ (h : H) (m : ℕ), z = α ((h : G) * t^m) := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective W z
    exact q.approx W how x
  choose r m hr using rep
  let B' := fun z => b (r z) + track c t (m z) + c (r z) (t ^ m z)
  have hcont : Continuous α := QuotientGroup.continuous_mk
  refine ⟨B' ∘ α, ((IsLocallyConstant.iff_continuous α).mpr hcont).comp B',?_,?_⟩
  · intro h i
    let z := α ((h : G) * t^i)
    have hmem : ((h : G) * t^i)⁻¹ * ((r z : G) * t ^ m z) ∈ W :=
      QuotientGroup.eq.mp (hr z)
    obtain ⟨hpow,hq⟩ := hper i (m z) (hv h (r z) i (m z) hmem.2)
    have hπ : π ((h : G) * t^i) = π ((r z : G) * t ^ m z) := QuotientGroup.eq.mpr hmem.1
    rw [map_mul,map_mul,hpow] at hπ
    have he := mul_right_cancel hπ
    change B' z = _
    unfold B'
    rw [bf h _ he,hq,cf h _ _ _ he hpow]
  · intro x y
    obtain ⟨h,i,hx⟩ := q.approx W how x
    obtain ⟨k,j,hy⟩ := q.approx W how y
    simp only [Function.comp_apply]
    refine ⟨h,k,i,j,?_,congrArg B' hx,congrArg B' hy,cf _ _ _ _ (hp _ _ hx) (hp _ _ hy)⟩
    rw [map_mul,hx,hy,← map_mul]

end FrobQuot

end WL

end

end WLFrobCyclic

section WLFrobSplit

noncomputable section
open scoped Classical
namespace WL

/-! Extension over a procyclic quotient and computation of the geometric
character measuring the failure of Frobenius compatibility. -/

variable {G : Type} [Group G] [TopologicalSpace G] {p : ℕ}

theorem Cocycle.right_one {c : G → G → ZMod p} (hc : Cocycle c) (g : G) :
    c g 1 = c 1 1 := by
  have h := hc.2 g 1 1
  simp only [mul_one] at h
  exact add_right_cancel h

namespace FrobQuot

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

theorem split [Fact p.Prime] {H : Subgroup G} {t : G} (q : FrobQuot H t)
    (c : G → G → ZMod p) (hc : Cocycle c) (b : H → ZMod p) (hlb : IsLocallyConstant b)
    (hb : ∀ h k : H, b (h*k) = b h + b k + c h k)
    (hcon : ∀ h k : H, t * (h : G) = (k : G) * t → b h + c t h = b k + c k t) :
    Splits (MonoidHom.id G) c := by
  obtain ⟨B,lB,hr,approx⟩ := section_data q c hc b hlb
  have h0 (h : H) : B (h : G) = b h := by
    simpa only [pow_zero,mul_one,track,hc.right_one,add_assoc,neg_add_cancel,add_zero] using hr h 0
  have hrT (h : H) (m : ℕ) :
      B ((h : G) * t ^ m * t) = B ((h : G) * t ^ m) + c ((h : G) * t ^ m) t := by
    rw [mul_assoc,← pow_succ,hr,hr,track,pow_succ]
    linear_combination -(hc.2 h (t^m) t)
  have hH (a h : H) (m : ℕ) :
      B ((a : G) * ((h : G) * t ^ m)) = B (a : G) + B ((h : G) * t ^ m) +
        c a ((h : G) * t^m) := by
    rw [← mul_assoc,← Subgroup.coe_mul,hr,hr,h0,hb,Subgroup.coe_mul]
    linear_combination hc.2 a h (t^m)
  have hT (h : H) (m : ℕ) :
      B (t * ((h : G) * t ^ m)) = B ((h : G) * t ^ m) + c t ((h : G) * t ^ m) := by
    let k : H := ⟨t * (h : G) * t⁻¹, q.normal.conj_mem _ h.property t⟩
    have e : t * (h : G) = (k : G) * t := (inv_mul_cancel_right _ _).symm
    have he := hc.2 t h (t^m)
    rw [e] at he
    have he' := hc.2 k t (t^m)
    rw [← pow_succ'] at he'
    rw [← mul_assoc,e,mul_assoc,← pow_succ',hr,hr,track]
    have symm (n : ℕ) : c (t^n) t = c t (t^n) := by
      induction n with
      | zero =>
        have ez := hc.2 1 1 t
        rw [pow_zero,hc.right_one]
        simp only [one_mul] at ez
        exact (add_right_cancel ez).symm
      | succ n ih =>
        have et := hc.2 t (t^n) t
        rw [← pow_succ,← pow_succ',ih] at et
        exact add_left_cancel et
    rw [symm]
    linear_combination he - he' - hcon h k e
  have step (h : H) (i : ℕ) (k : H) (j : ℕ) :
      B (((h : G) * t ^ i) * ((k : G) * t ^ j)) =
        B ((h : G) * t ^ i) + B ((k : G) * t ^ j) +
        c ((h : G) * t ^ i) ((k : G) * t ^ j) := by
    induction i generalizing k j with
    | zero => rw [pow_zero, mul_one, hH]
    | succ i ih =>
      let k' : H := ⟨t * (k : G) * t⁻¹, q.normal.conj_mem _ k.property t⟩
      have e : t * (k : G) = (k' : G) * t := (inv_mul_cancel_right _ _).symm
      have ed : t * ((k : G) * t ^ j) = (k' : G) * t^(j+1) := by
        rw [← mul_assoc,e,mul_assoc,← pow_succ']
      rw [pow_succ,← mul_assoc (h : G),mul_assoc ((h : G)*t^i),ed,ih,← ed,hT,hrT]
      linear_combination -(hc.2 ((h : G)*t^i) t ((k : G)*t^j))
  refine ⟨B,lB,fun x y => ?_⟩
  obtain ⟨h,k,i,j,hxy,hx,hy,he⟩ := approx x y
  rw [MonoidHom.id_apply,MonoidHom.id_apply,hxy,hx,hy,he,step]

end FrobQuot

end WL

end

end WLFrobSplit

section WLArithmeticDefect

noncomputable section
open scoped Classical
namespace WL

/-! After splitting over the geometric kernel there is a single
additive character to correct. The defect is independent of the choice
of the arithmetic lift of the given Frobenius. -/

structure CharMod (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] where
  val : G → ZMod p
  loc : IsLocallyConstant val
  mul : ∀ x y, val (x*y) = val x + val y

instance {G : Type} [Group G] [TopologicalSpace G] {p : ℕ} :
    CoeFun (CharMod p G) (fun _ => G → ZMod p) := ⟨CharMod.val⟩

namespace FrobQuot

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {p : ℕ} {H : Subgroup G} {t : G}

theorem defect (q : FrobQuot H t) (c : G → G → ZMod p) (hc : Cocycle c)
    (b : H → ZMod p) (hl : IsLocallyConstant b)
    (hb : ∀ x y : H, b (x*y) = b x + b y + c x y) :
    ∃ D : CharMod p H, ∀ s : G, s * t⁻¹ ∈ H →
      ∀ x y : H, s * (x:G) = (y:G) * s →
        b x + c s x - (b y + c y s) = D x := by
  let φ : H →* H := MonoidHom.mk' (fun x =>
    ⟨t * (x : G) * t⁻¹, q.normal.conj_mem _ x.property t⟩) (by
      intro x y
      apply Subtype.ext
      simp only [Subgroup.coe_mul]
      group)
  have he (x : H) : t * (x:G) = (φ x : G) * t := (inv_mul_cancel_right _ _).symm
  have hφ : Continuous φ :=
    (continuous_const.mul continuous_subtype_val |>.mul continuous_const).subtype_mk _
  let D := fun x : H => b x + c t x - (b (φ x) + c (φ x) t)
  have hlD : IsLocallyConstant D :=
    (hl.add (hc.1.comp_continuous (continuous_const.prodMk continuous_subtype_val))).sub
      ((hl.comp_continuous hφ).add (hc.1.comp_continuous
        ((continuous_subtype_val.comp hφ).prodMk continuous_const)))
  have hmD (x y : H) : D (x*y) = D x + D y := by
    have h1 := hc.2 t x y
    have h2 := hc.2 (φ x) t y
    have h3 := hc.2 (φ x) (φ y) t
    rw [he] at h1
    rw [he] at h2
    dsimp only [D]
    rw [hb,map_mul,hb,Subgroup.coe_mul,Subgroup.coe_mul]
    linear_combination -h1 + h2 - h3
  refine ⟨⟨D,hlD,hmD⟩,fun s hs x y h => ?_⟩
  let a : H := ⟨s*t⁻¹,hs⟩
  have e : s = (a : G) * t := (inv_mul_cancel_right _ _).symm
  have ee : a * φ x = y * a := by
    apply Subtype.ext
    apply mul_right_cancel (b := t)
    rw [Subgroup.coe_mul,Subgroup.coe_mul,mul_assoc,← he,
      ← mul_assoc,← e,mul_assoc,← e,h]
  have bxy : b (a * φ x) = b (y * a) := congrArg b ee
  rw [hb,hb] at bxy
  have h1 := hc.2 a t x
  have h2 := hc.2 a (φ x) t
  have h3 := hc.2 y a t
  rw [he] at h1
  rw [← Subgroup.coe_mul,ee,Subgroup.coe_mul] at h2
  change b x + c s x - (b y + c y s) = D x
  rw [e]
  unfold D
  linear_combination h1 - h2 + h3 + bxy

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [Fact p.Prime]

theorem reduce (q : FrobQuot H t) (geo : H2Pull p (MonoidHom.id H))
    (c : G → G → ZMod p) (hc : Cocycle c) :
    ∃ D : CharMod p H, ∀ (a : G →* G) (ha : ∀ x ∈ H, a x ∈ H), Continuous a →
      a t * t⁻¹ ∈ H → ∀ χ : CharMod p H,
      (∀ x y : H, t * (x:G) = (y:G) * t →
        χ y - χ x = D (onSubgroup a H ha x)) → Splits a c := by
  have hloc : IsLocallyConstant (Function.uncurry (fun x y : H => c x y)) :=
    hc.1.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  obtain ⟨b,hl,hb⟩ := geo (fun x y : H => c x y) hloc (fun x y z => hc.2 x y z)
  simp only [MonoidHom.id_apply] at hb
  obtain ⟨D,hD⟩ := q.defect c hc b hl hb
  refine ⟨D,fun a ha l ha' χ hχ => ?_⟩
  let u := onSubgroup a H ha
  have hcu : Continuous u := (l.comp continuous_subtype_val).subtype_mk _
  let f := fun x y => c (a x) (a y)
  have hf : Cocycle f := by
    refine ⟨hc.1.comp_continuous ((l.comp continuous_fst).prodMk
      (l.comp continuous_snd)), fun x y z => ?_⟩
    unfold f
    rw [map_mul,map_mul,hc.2]
  apply q.split f hf (fun x => b (u x) + χ x) ((hl.comp_continuous hcu).add χ.loc)
  · intro x y
    rw [map_mul,hb,χ.mul]
    change b (u x) + b (u y) + c (u x) (u y) + (χ x + χ y) =
      b (u x) + χ x + (b (u y) + χ y) + c (u x) (u y)
    abel
  · intro x y e
    have h := congrArg a e
    rw [map_mul,map_mul] at h
    have hval : b (u x) + f t x - (b (u y) + f y t) = χ y - χ x :=
      (hD _ ha' (u x) (u y) h).trans (hχ x y e).symm
    linear_combination hval

end FrobQuot

end WL

end

end WLArithmeticDefect

section WLKummer

noncomputable section
open scoped Classical
namespace WL

/-! The character of the geometric group may be recorded by a single
rational function modulo p-th powers. We use the eigenvector lemma
PL.Kum.eigenchar of ProjectiveLiftsAndSelfTwists.Kummer. -/

variable {F L : Type} [Field F] [Field L] [CharZero L] [IsAlgClosed L]
    [Algebra F L] {p : ℕ} [Fact p.Prime] {H : Subgroup Gal(L/F)}

theorem mu_one (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharZero L] :
    mu p L 0 = 1 := by
  unfold mu
  rw [map_zero]
  rfl

theorem mu_val (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [IsAlgClosed L] [CharZero L]
    (x : ZMod p) : (mu p L x : L)^p = 1 := by
  rw [← Units.val_pow_eq_pow_val,mu_pow,Units.val_one]

theorem CharMod.eigen (D : CharMod p H)
    (hμ : ∀ g : H, ∀ x : L, x^p = 1 → (g:Gal(L/F)) x = x) :
    ∃ a : L, a ≠ 0 ∧ (∀ g : H, (g:Gal(L/F)) (a^p) = a^p) ∧
      ∀ g : H, (g:Gal(L/F)) a = (mu p L (D g) : L) * a := by
  let δ : H →* Lˣ := MonoidHom.mk' (fun g => mu p L (D g))
    (fun x y => by rw [D.mul,mu_add])
  have hd : IsLocallyConstant δ := D.loc.comp (mu p L)
  obtain ⟨a,ha,he⟩ := PL.Kum.eigenchar δ hd (fun g h => hμ g _ (mu_val p L (D h)))
  refine ⟨a,ha,fun g => ?_,he⟩
  rw [map_pow,he,mul_pow,show (δ g : L)^p = 1 from mu_val p L (D g),one_mul]

theorem char_of_radical [Algebra.IsAlgebraic F L]
    (hμ : ∀ g : H, ∀ x : L, x^p = 1 → (g:Gal(L/F)) x = x)
    (b : L) (hb : b ≠ 0) (he : ∀ h : H, (h:Gal(L/F)) (b^p) = b^p) :
    ∃ χ : CharMod p H, ∀ g : H, (g:Gal(L/F)) b = (mu p L (χ g) : L) * b := by
  let f := fun g : H => (g:Gal(L/F)) b / b
  have hu (g : H) : f g ≠ 0 :=
    div_ne_zero ((map_ne_zero_iff _ (g:Gal(L/F)).injective).mpr hb) hb
  let d := fun g : H => Function.invFun (mu p L) (Units.mk0 (f g) (hu g))
  have hd (g : H) : (mu p L (d g) : L) = f g := by
    have hpow : Units.mk0 (f g) (hu g) ^ p = 1 := by
      apply Units.ext
      change f g ^ p = 1
      unfold f
      rw [div_pow, ← map_pow, he,div_self (pow_ne_zero _ hb)]
    unfold d
    rw [mu_inv _ hpow]
    rfl
  have hd' (g : H) : (g:Gal(L/F)) b = (mu p L (d g) : L) * b := by
    rw [hd,show f g = (g:Gal(L/F)) b / b from rfl,div_mul_cancel₀ _ hb]
  have hm (x y : H) : d (x*y) = d x + d y := by
    apply mu_inj p L
    apply Units.ext
    apply mul_right_cancel₀ hb
    rw [← hd',mu_add, Units.val_mul, Subgroup.coe_mul,AlgEquiv.mul_apply,hd' y,
      map_mul,hμ _ _ (mu_val p L _),hd' x]
    ac_rfl
  have hl : IsLocallyConstant d := by
    let e (x : L) := if h : x ≠ 0 then Units.mk0 x h else 1
    have ef (g : H) : e (f g) = Units.mk0 (f g) (hu g) := dite_eq_left (hu g)
    have hloc : IsLocallyConstant f := (PL.Kum.locally_const H b).comp (· / b)
    have eq : d = (Function.invFun (mu p L) ∘ e) ∘ f := by
      funext g
      simp only [Function.comp_apply, ef, d]
    rw [eq]
    exact hloc.comp _
  exact ⟨⟨d,hl,hm⟩,hd'⟩

end WL

end

end WLKummer

section WLDifference

noncomputable section
open scoped Classical
namespace WL

/-! An arithmetic coboundary modulo p-th powers.
This condition is formulated in the geometric rational subfield. -/

variable {L : Type} [Field L] {p : ℕ} {R : Subfield L} {t : L ≃+* L}

def Difference (p : ℕ) (R : Subfield L) (t : L ≃+* L) (x : L) : Prop :=
  ∃ b ∈ R, ∃ z ∈ R, b ≠ 0 ∧ z ≠ 0 ∧ x = b^p * z / t z

namespace Difference

theorem nonzero {x : L} (h : Difference p R t x) : x ≠ 0 := by
  obtain ⟨b,_,z,_,hb,hz,rfl⟩ := h
  exact div_ne_zero (mul_ne_zero (pow_ne_zero p hb) hz) ((map_ne_zero_iff t t.injective).mpr hz)

theorem power {x : L} (h : x ∈ R) (hx : x ≠ 0) : Difference p R t (x^p) :=
  ⟨x,h,1,R.one_mem,hx,one_ne_zero,by simp⟩

theorem unit : Difference p R t 1 := by
  simpa using (power (p := p) (t := t) R.one_mem one_ne_zero)

theorem ratio {x : L} (h : x ∈ R) (hx : x ≠ 0) : Difference p R t (x / t x) :=
  ⟨1,R.one_mem,x,h,one_ne_zero,hx,by simp⟩

theorem mul {x y : L} (h : Difference p R t x) (k : Difference p R t y) :
    Difference p R t (x*y) := by
  obtain ⟨b,hb,z,hz,hb0,hz0,rfl⟩ := h
  obtain ⟨a,ha,w,hw,ha0,hw0,rfl⟩ := k
  refine ⟨b*a,R.mul_mem hb ha,z*w,R.mul_mem hz hw,mul_ne_zero hb0 ha0,mul_ne_zero hz0 hw0,?_⟩
  rw [div_mul_div_comm,map_mul,mul_pow,mul_mul_mul_comm]

theorem inv {x : L} (h : Difference p R t x) : Difference p R t x⁻¹ := by
  obtain ⟨b,hb,z,hz,hb0,hz0,rfl⟩ := h
  refine ⟨b⁻¹,R.inv_mem hb,z⁻¹,R.inv_mem hz,inv_ne_zero hb0,inv_ne_zero hz0,?_⟩
  rw [inv_pow,map_inv₀,← mul_inv,inv_div,inv_div_inv]

theorem div {x y : L} (h : Difference p R t x) (k : Difference p R t y) :
    Difference p R t (x/y) := by
  rw [div_eq_mul_inv]
  exact h.mul k.inv

theorem pow {x : L} (h : Difference p R t x) (m : ℕ) : Difference p R t (x^m) := by
  induction m with
  | zero => rw [pow_zero]; exact unit
  | succ m ih => rw [pow_succ]; exact ih.mul h

theorem of_dvd {x : L} (h : x ∈ R) (hx : x ≠ 0) {n : ℕ} (hn : p ∣ n) :
    Difference p R t (x^n) := by
  obtain ⟨m,rfl⟩ := hn
  rw [pow_mul]
  exact (power h hx).pow m

theorem prod {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ a ∈ s, Difference p R t (f a)) :
    Difference p R t (∏ a ∈ s, f a) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact unit
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem map {x : L} (h : Difference p R t x) (S : L ≃+* L)
    (hR : ∀ y ∈ R, S y ∈ R) (ht : ∀ y ∈ R, S (t y) = t (S y)) :
    Difference p R t (S x) := by
  obtain ⟨b,hb,z,hz,hb0,hz0,rfl⟩ := h
  exact ⟨S b,hR b hb,S z,hR z hz,(map_ne_zero_iff _ S.injective).mpr hb0,
    (map_ne_zero_iff _ S.injective).mpr hz0, by rw [map_div₀,map_mul,map_pow,ht z hz]⟩

end Difference

end WL

end

end WLDifference

section WLCorrect

noncomputable section
open scoped Classical
namespace WL

/-! Make a splitting Frobenius-compatible after a rational change of
coordinate. Only the image of the corresponding Kummer class matters. -/

variable {F L : Type} [Field F] [Field L] [CharZero L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] {p : ℕ} [Fact p.Prime]
  {H : Subgroup Gal(L/F)} {t : Gal(L/F)} {R : Subfield L}

theorem difference_correction (hμ : ∀ g : Gal(L/F), ∀ x : L, x^p = 1 → g x = x)
    (hR : ∀ x : L, x ∈ R ↔ ∀ g : H, (g:Gal(L/F)) x = x)
    (hRt : ∀ x ∈ R, t x ∈ R)
    (D : CharMod p H) (a : L) (ha : a ≠ 0)
    (he : ∀ g : H, (g:Gal(L/F)) a = (mu p L (D g) : L) * a)
    (S : L ≃+* L) (hS : ∀ x : L, x^p = 1 → S x = x)
    (A : Gal(L/F) →* Gal(L/F)) (hA : ∀ g ∈ H, A g ∈ H)
    (hSA : ∀ (g : Gal(L/F)) x, g (S x) = S (A g x))
    (h : Difference p R t.toRingEquiv (S (a^p))) :
    ∃ χ : CharMod p H, ∀ x y : H, t * (x:Gal(L/F)) = (y:Gal(L/F)) * t →
      χ y - χ x = D (onSubgroup A H hA x) := by
  obtain ⟨r,hr,z,hz,hr0,hz0,hSval⟩ := h
  change S (a^p) = r^p * z / t z at hSval
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq z (Fact.out : p.Prime).pos
  have hb0 : b ≠ 0 := by
    rintro e
    rw [e,zero_pow (Fact.out : p.Prime).ne_zero] at hb
    exact hz0 hb.symm
  have htb : t b ≠ 0 := (map_ne_zero_iff _ t.injective).mpr hb0
  have htfix (g : H) : (g:Gal(L/F)) ((t b)^p) = (t b)^p := by
    rw [← map_pow,hb]
    exact (hR _).mp (hRt z hz) g
  obtain ⟨χ,hχ⟩ := char_of_radical (p := p) (fun g => hμ g) (t b) htb htfix
  let e := (S a * t b) / (r * b)
  have hp : e ^ p = 1 := by
    unfold e
    rw [div_pow, mul_pow, ← map_pow, hSval, ← map_pow, hb,
      div_mul_cancel₀ _ ((map_ne_zero_iff _ t.injective).mpr hz0), mul_pow,hb]
    exact div_self (mul_ne_zero (pow_ne_zero _ hr0) hz0)
  have heq : S a * t b = e * (r * b) := (div_mul_cancel₀ _ (mul_ne_zero hr0 hb0)).symm
  refine ⟨χ,fun x y hxy => ?_⟩
  have hxb : (x:Gal(L/F)) b = (mu p L (χ y) : L) * b := by
    apply t.injective
    have h0 := DFunLike.congr_fun hxy b
    rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,hχ] at h0
    rw [h0,map_mul,hμ t _ (mu_val p L _)]
  have hxa : (x:Gal(L/F)) (S a) = (mu p L (D (onSubgroup A H hA x)) : L) * S a := by
    rw [hSA,show A x a = _ from he (onSubgroup A H hA x),map_mul,hS _ (mu_val p L _)]
  have hcalc := congrArg (fun u => (x:Gal(L/F)) u) heq
  simp only [map_mul,hxa,hχ,hμ _ _ hp,(hR _).mp hr x,hxb] at hcalc
  apply sub_eq_iff_eq_add.mpr
  apply mu_inj p L
  apply Units.ext
  rw [mu_add,Units.val_mul]
  apply mul_right_cancel₀ (mul_ne_zero ((map_ne_zero_iff _ S.injective).mpr ha) htb)
  calc
    _ = (mu p L (χ y) : L) * (e * (r*b)) := by rw [← heq]
    _ = e * (r * ((mu p L (χ y) : L) * b)) := by ac_rfl
    _ = _ := by rw [← hcalc]; ac_rfl

theorem scalar_obstruction [IsGalois F L]
    (q : FrobQuot H t) (geo : H2Pull p (MonoidHom.id H))
    (hμ : ∀ g : Gal(L/F), ∀ x : L, x^p = 1 → g x = x)
    (hR : ∀ x : L, x ∈ R ↔ ∀ g : H, (g:Gal(L/F)) x = x)
    (hRt : ∀ x ∈ R, t x ∈ R)
    (c : Gal(L/F) → Gal(L/F) → ZMod p) (hc : Cocycle c) :
    ∃ u ∈ R, u ≠ 0 ∧ ∀ (S : L ≃+* L), (∀ x : L, x^p = 1 → S x = x) →
      ∀ (A : Gal(L/F) →* Gal(L/F)), (∀ g ∈ H, A g ∈ H) → Continuous A → A t * t⁻¹ ∈ H →
        (∀ (g : Gal(L/F)) x, g (S x) = S (A g x)) →
        Difference p R t.toRingEquiv (S u) → Splits A c := by
  obtain ⟨D,hD⟩ := q.reduce geo c hc
  obtain ⟨a,ha,hp,he⟩ := D.eigen (fun g => hμ g)
  refine ⟨a^p,(hR _).mpr hp,pow_ne_zero _ ha,fun S hS A hA hcont ht hSA hv => ?_⟩
  obtain ⟨χ,hχ⟩ := difference_correction hμ hR hRt D a ha he S hS A hA hSA hv
  exact hD _ hA hcont ht χ hχ

end WL

end

end WLCorrect
