import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Diagonal
import Conjectures.LanglandsBridges.AdjointTorusBracketQuotientGrowth.Coordinates

/- The toral space need only embed into a conjugate of the standard
   Cartan. No classification of all Cartan subalgebras is needed. -/
noncomputable section
open scoped Classical
open ACG EIC
namespace ATQ.Geometry

variable {K : Type} [Field K] [CharZero K] {f : V8 K →ₗ[K] Space K}

theorem nil_span (hf : Model K f) : ⊤ ≤ Submodule.span K (NilLetters K (V8 K)) := by
  let B := rootBasis hf
  let u : Letter → standards Std 1 := fun i => ⟨[i],rfl,by simp [standard]⟩
  have hu : Function.Injective u := fun _ _ e => List.cons.inj (congrArg Subtype.val e) |>.1
  have hl := ((rootBasis_ok hf).1 1).comp u hu
  have hli : LinearIndependent K (ax B (X8 K)) := by
    have he : (fun w : standards Std 1 => mon (ax B (X8 K)) w.val) ∘ u = ax B (X8 K) := by
      funext i v
      change ax B (X8 K) i v * 1 = _
      rw [mul_one]
    rw [← he]
    exact hl
  intro v _
  by_contra hv
  obtain ⟨p,hp,hk⟩ := Submodule.exists_le_ker_of_notMem hv
  have he : ∑ i, p (B i) • ax B (X8 K) i = 0 := by
    funext y
    have hy : p y.val = 0 := hk (Submodule.subset_span y.property.2)
    have hh := congrArg p (B.sum_repr y.val)
    rw [map_sum,hy] at hh
    simp only [map_smul,smul_eq_mul] at hh
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ax,mul_comm,Pi.zero_apply] using hh
  have hz := Fintype.linearIndependent_iff.mp hli _ he
  apply hp
  rw [← B.sum_repr v,map_sum]
  simp [hz]

def toral (f : V8 K →ₗ[K] Space K) : Submodule K (V8 K) :=
  LinearMap.ker ((LinearMap.snd K _ _).comp f)

def rootForm (f : V8 K →ₗ[K] Space K) (a : Root) : Module.Dual K (V8 K) where
  toFun v := charge a.val (f v).1
  map_add' u v := by simp
  map_smul' c v := by simp

def Regular (f : V8 K →ₗ[K] Space K) (v : V8 K) : Prop := ∀ a, rootForm f a v ≠ 0

omit [CharZero K] in
theorem toral_eq {v : V8 K} (hv : v ∈ toral f) : f v = cart (f v).1 :=
  Prod.ext rfl hv

theorem has_regular (hf : Model K f) : ∃ x ∈ toral f, Regular f x := by
  let P : Root → Submodule K (toral f) := fun a =>
    LinearMap.ker ((rootForm f a).comp (toral f).subtype)
  have hp (a : Root) : P a ≠ ⊤ := by
    intro he
    obtain ⟨v,hv⟩ := (model_bijective hf).2 (cor K a.val)
    have hm : v ∈ toral f := by
      change (f v).2 = 0
      rw [hv]
      rfl
    have hz : (⟨v,hm⟩ : toral f) ∈ P a := he.symm ▸ Submodule.mem_top
    change charge a.val (f v).1 = 0 at hz
    rw [hv,charge_cor,ip_self a.property] at hz
    norm_num at hz
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top P hp
  exact ⟨x.val,x.property,hx⟩

theorem regular_full (hf : Model K f) {v : V8 K} (hv : v ∈ toral f) (hr : Regular f v) :
    Full (toral f) v := by
  intro y
  obtain ⟨z,hz⟩ := (model_bijective hf).2 (cart (f y).1)
  obtain ⟨w,hw⟩ := (model_bijective hf).2
    (0,fun a => (f y).2 a / rootForm f a v)
  refine ⟨z,show (f z).2 = 0 by rw [hz]; rfl,w,(model_bijective hf).1 ?_⟩
  rw [map_add,hf.2.2.2,hz,hw,toral_eq hv,ad_cart]
  refine Prod.ext ?_ ?_
  · simp [cart,torOp]
  · funext a
    change (f y).2 a = 0 + rootForm f a v * ((f y).2 a / rootForm f a v)
    rw [zero_add,mul_div_cancel₀ _ (hr a)]

omit [CharZero K] in
theorem central_regular (hf : Model K f) {v y : V8 K}
    (hv : v ∈ toral f) (hr : Regular f v) (hy : ⁅v,y⁆ = 0) : y ∈ toral f := by
  have he := congrArg f hy
  rw [hf.2.2.2,toral_eq hv,ad_cart,map_zero] at he
  change (f y).2 = 0
  funext a
  exact (mul_eq_zero.mp (show rootForm f a v * (f y).2 a = 0 from
    congrArg (fun z : Space K => z.2 a) he)).resolve_left (hr a)

omit [CharZero K] in
theorem regular_open {v : V8 K} (hr : Regular f v) (z : Letter → V8 K) :
    ∃ P : MvPolynomial Letter K, P ≠ 0 ∧
      ∀ t, MvPolynomial.eval t P ≠ 0 → Regular f (slice v z t) := by
  choose q hq _ using fun a => (Jet.linear (K := K) z v).2 (rootForm f a)
  refine ⟨∏ a, q a,?_,?_⟩
  · refine Finset.prod_ne_zero_iff.mpr fun a _ ha => hr a ?_
    have hh := hq a 0
    simpa [ha] using hh.symm
  intro t ht a
  rw [map_prod] at ht
  exact (hq a t).symm ▸ (Finset.prod_ne_zero_iff.mp ht) a (Finset.mem_univ a)

theorem cartan [IsAlgClosed K] (hf : Model K f) (C : Submodule K (V8 K))
    (hc : ∀ x ∈ C, ∀ y ∈ C, ⁅x,y⁆ = 0)
    (hd : ∀ x ∈ C, Submodule.span K {y : V8 K | ∃ c : K, ⁅x,y⁆ = c • y} = ⊤) :
    ∃ g : V8 K ≃ₗ⁅K⁆ V8 K, ∀ x ∈ C, g x ∈ toral f := by
  let _ := Module.Finite.of_basis (rootBasis hf)
  obtain ⟨x,hx,hr⟩ := has_regular hf
  obtain ⟨y,hy,hy'⟩ := full_central C hc hd
  obtain ⟨u,hu,hr',g,hg⟩ := common (rootBasis hf) (nil_span hf)
    hx hy (regular_full hf hx hr) hy' (Regular f) (fun z _ => regular_open hr z)
  refine ⟨g.symm,fun t ht => central_regular hf hu hr' ?_⟩
  apply g.injective
  change g ⁅u,g.symm t⁆ = g 0
  rw [LieEquiv.map_lie,g.apply_symm_apply,map_zero,← lie_skew,mem_central.mp hg t ht,neg_zero]

end ATQ.Geometry
