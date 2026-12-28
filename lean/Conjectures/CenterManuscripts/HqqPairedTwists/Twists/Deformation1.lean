import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Series
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Cover2
import Conjectures.CenterManuscripts.HqqPairedTwists.Twists.Theta
import Mathlib

-- Twists.Pic.ScalarRing
section

/-! The algebra of functions on the open modular curve, with the
derivation (E₄ E₆/Δ)·q d/dq. It is unnecessary to localize this algebra. -/

namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM ModularForm Derivative Curve
open scoped Manifold MatrixGroups LaurentSeries

noncomputable section

variable {N : ℕ} {f g : ℍ → ℂ} {k : ℤ}

theorem weak_zero
    (hinv : ∀ γ : SL(2,ℤ), HqqTwin.CM.red N γ = 1 → ∀ z, f (γ • z) = f z)
    (hexp : ∀ γ : SL(2,ℤ), ∃ F : QSeriesFunction N, ∀ z : ℍ, f (γ • z) = F z) :
    Weak N 0 f := by
  constructor
  · simpa only [zpow_zero,one_mul] using hinv
  simpa only [zpow_zero,one_mul] using hexp

theorem weak_add (hf : Weak N k f) (hg : Weak N k g) : Weak N k (f+g) := by
  constructor
  · intro γ hγ z
    rw [Pi.add_apply,hf.invariant γ hγ,hg.invariant γ hγ,Pi.add_apply,mul_add]
  intro γ
  obtain ⟨F,hF⟩ := hf.expansion γ
  obtain ⟨G,hG⟩ := hg.expansion γ
  refine ⟨F+G,fun z => ?_⟩
  rw [Pi.add_apply,hF,hG,map_add,Pi.add_apply,mul_add]

theorem weak_constant (N : ℕ) (c : ℂ) : Weak N 0 (fun _ => c) :=
  weak_zero (fun _ _ _ => rfl) (fun _ => ⟨algebraMap ℂ _ c,fun _ => rfl⟩)

def functions (N : ℕ) : Subalgebra ℂ (ℍ → ℂ) :=
  { carrier := {f | Weak N 0 f}, add_mem' := weak_add
    mul_mem' := fun hf hg => Weak.mul hf hg
    algebraMap_mem' := weak_constant N }

theorem mem_functions : f ∈ functions N ↔ Weak N 0 f := Iff.rfl

theorem weak_scalar {F : QSeriesFunction N} (hf : ScalarMod k F) : Weak N k F :=
  ⟨fun γ _ z => hf γ z,fun γ => ⟨F,hf γ⟩⟩

variable [NeZero N]

theorem functions_no_zero (hf : f ∈ functions N) (hg : g ∈ functions N)
    (hfn : f ≠ 0) (hgn : g ≠ 0) : f*g ≠ 0 := by
  obtain ⟨F,rfl⟩ := (mem_functions.mp hf).series
  obtain ⟨G,rfl⟩ := (mem_functions.mp hg).series
  have hn : F ≠ 0 := fun e => hfn (by rw [e,map_zero])
  have hn' : G ≠ 0 := fun e => hgn (by rw [e,map_zero])
  intro e
  apply mul_ne_zero hn hn'
  apply QSeriesFunction.ext
  intro z
  rw [map_mul,map_zero,e]

theorem functions_j (N : ℕ) [NeZero N] : jInvariant ∈ functions N := by
  have h : ScalarMod 0 (jFunction N) := monomial_modular N 3 0 (-1) (by norm_num)
  rw [← coe_jFunction N]
  exact weak_scalar h

theorem weak_differential_rule (hf : MDiff f) (γ : SL(2,ℤ))
    (he : ∀ z, f (γ • z) = g z) (z : ℍ) :
    normalizedDerivOfComplex f (γ • z) = denom γ z ^ (2:ℤ) * normalizedDerivOfComplex g z := by
  have e := normalizedDerivOfComplex_SL_slash (k := 0) (γ := γ) hf
  have slash : f ∣[(0:ℤ)] γ = g := by
    funext w
    rw [SL_slash_apply,he,neg_zero,zpow_zero,mul_one]
  rw [slash] at e
  have p := congrFun e z
  simp only [Pi.sub_apply,SL_slash_apply,Int.cast_zero,zero_mul,sub_zero,zero_add] at p
  rw [p,mul_left_comm,← zpow_add₀ (denom_ne_zero γ z),add_neg_cancel,zpow_zero,mul_one]

theorem weak_differential (hf : Weak N 0 f) : Weak N 2 (normalizedDerivOfComplex f) := by
  constructor
  · intro γ hγ
    exact weak_differential_rule hf.mdifferentiable γ
      (by simpa only [zpow_zero,one_mul] using hf.invariant γ hγ)
  intro γ
  obtain ⟨F,hF⟩ := hf.expansion γ
  refine ⟨differential F,fun z => ?_⟩
  rw [differential_eq]
  exact weak_differential_rule hf.mdifferentiable γ
    (by simpa only [zpow_zero,one_mul] using hF) z

def multiplier : ℍ → ℂ := levelOneMonomial 1 1 1 (-1)

theorem multiplier_eq (N : ℕ) [NeZero N] :
    multiplier = (levelOneMonomial N 1 1 (-1)).toFun := by
  funext z
  rw [multiplier,levelOneMonomial_apply,levelOneMonomial_apply]

theorem weak_multiplier (N : ℕ) [NeZero N] : Weak N (-2) multiplier := by
  rw [multiplier_eq N]
  exact weak_scalar (monomial_modular N 1 1 (-1) (by norm_num))

def delta (f : ℍ → ℂ) : ℍ → ℂ := multiplier * normalizedDerivOfComplex f

theorem delta_mem (hf : f ∈ functions N) : delta f ∈ functions N :=
  (weak_multiplier N).mul (weak_differential (mem_functions.mp hf))

theorem delta_add (hf : MDiff f) (hg : MDiff g) : delta (f+g) = delta f + delta g := by
  rw [delta,normalizedDerivOfComplex_add _ _ hf hg,mul_add]
  rfl

theorem delta_mul (hf : MDiff f) (hg : MDiff g) :
    delta (f*g) = delta f * g + f * delta g := by
  unfold delta
  rw [normalizedDerivOfComplex_mul _ _ hf hg]
  ring

theorem delta_const (c : ℂ) : delta (fun _ => c) = 0 := by
  rw [delta,normalizedDerivOfComplex_const,mul_zero]

theorem delta_smul (hf : MDiff f) (c : ℂ) : delta (c • f) = c • delta f := by
  rw [delta,normalizedDerivOfComplex_smul c f hf]
  funext z
  simp only [Pi.smul_apply,delta,Pi.mul_apply,smul_eq_mul,mul_left_comm]

def derivation (N : ℕ) [NeZero N] : functions N →ₗ[ℂ] functions N where
  toFun f := ⟨delta f.val,delta_mem f.prop⟩
  map_add' f g := Subtype.ext <|
    delta_add (mem_functions.mp f.prop).mdifferentiable (mem_functions.mp g.prop).mdifferentiable
  map_smul' c f := Subtype.ext <| delta_smul (mem_functions.mp f.prop).mdifferentiable c

end
end HqqPT.Pic

end

-- Twists.Pic.Window
section

/-! A uniform lower bound for the initial exponent at all cusps,
and division by a function with fixed leading term there. -/

namespace HqqPT.Pic
open Modular Modular.HqqCM LaurentSeries UpperHalfPlane Curve
open scoped LaurentSeries MatrixGroups Manifold

noncomputable section

variable {N : ℕ} {a b : ℤ} {f g h : ℍ → ℂ}

def Window (N : ℕ) (a : ℤ) : Submodule ℂ (ℍ → ℂ) :=
  { carrier := {f | f ∈ functions N ∧ ∀ γ : SL(2,ℤ), ∃ F : QSeriesFunction N,
      (∀ z : ℍ, f (γ • z) = F z) ∧ a ≤ F.series.orderTop}
    zero_mem' := ⟨zero_mem _,fun _ => ⟨0,by simp,by simp⟩⟩, add_mem' := by
      rintro f g ⟨hf,ef⟩ ⟨hg,eg⟩
      refine ⟨add_mem hf hg,fun γ => ?_⟩
      obtain ⟨F,hF,oF⟩ := ef γ
      obtain ⟨G,hG,oG⟩ := eg γ
      exact ⟨F+G,fun z => by rw [Pi.add_apply,hF,hG,map_add,Pi.add_apply],
        by rw [map_add]; exact le_orderTop_add oF oG⟩
    smul_mem' := by
      rintro c f ⟨hf,ef⟩
      refine ⟨Subalgebra.smul_mem _ hf c,fun γ => ?_⟩
      obtain ⟨F,hF,oF⟩ := ef γ
      exact ⟨c • F,fun z => by rw [Pi.smul_apply,hF,map_smul,Pi.smul_apply],
        by rw [QSeriesFunction.series_smul]; exact le_orderTop_smul oF c⟩ }

theorem window_mono (e : a ≤ b) : Window N b ≤ Window N a := by
  intro f hf
  refine ⟨hf.1,fun γ => ?_⟩
  obtain ⟨F,hF,o⟩ := hf.2 γ
  exact ⟨F,hF,le_orderTop_mono o e⟩

theorem window_mul (hf : f ∈ Window N a) (hg : g ∈ Window N b) :
    f*g ∈ Window N (a+b) := by
  refine ⟨mul_mem hf.1 hg.1,fun γ => ?_⟩
  obtain ⟨F,hF,oF⟩ := hf.2 γ
  obtain ⟨G,hG,oG⟩ := hg.2 γ
  exact ⟨F*G,fun z => by rw [Pi.mul_apply,hF,hG,map_mul,Pi.mul_apply],
    by rw [map_mul]; exact le_orderTop_mul oF oG (le_refl _)⟩

structure MonicAt (N : ℕ) (a : ℤ) (f : ℍ → ℂ) : Prop where
  weak : f ∈ functions N
  leading : ∀ γ : SL(2,ℤ), ∃ F : QSeriesFunction N, (∀ z, f (γ • z) = F z) ∧
     StartsWith F.series a 1

theorem MonicAt.mem (hf : MonicAt N a f) : f ∈ Window N a := by
  refine ⟨hf.weak,fun γ => ?_⟩
  obtain ⟨F,hF,l⟩ := hf.leading γ
  exact ⟨F,hF,l.le⟩

theorem MonicAt.mul (hf : MonicAt N a f) (hg : MonicAt N b g) :
    MonicAt N (a+b) (f*g) := by
  refine ⟨mul_mem hf.weak hg.weak,fun γ => ?_⟩
  obtain ⟨F,hF,oF⟩ := hf.leading γ
  obtain ⟨G,hG,oG⟩ := hg.leading γ
  exact ⟨F*G,fun z => by rw [Pi.mul_apply,hF,hG,map_mul,Pi.mul_apply],
    by rw [map_mul]; simpa only [mul_one] using oF.mul oG⟩

theorem MonicAt.pow (hf : MonicAt N a f) (m : ℕ) : MonicAt N (m*a) (f^m) := by
  refine ⟨pow_mem hf.weak _,fun γ => ?_⟩
  obtain ⟨F,hF,oF⟩ := hf.leading γ
  exact ⟨F^m,fun z => by rw [Pi.pow_apply,hF,map_pow,Pi.pow_apply],
    by rw [map_pow]; simpa only [one_pow] using oF.pow m⟩

theorem window_reflect {F G : QSeriesFunction N}
    (hf : StartsWith F.series a 1) (ho : (a+b) ≤ (F*G).series.orderTop) :
    b ≤ G.series.orderTop := by
  have e : G.series = F.series⁻¹ * (F*G).series := by
    rw [map_mul,inv_mul_cancel_left₀ (hf.ne_zero one_ne_zero)]
  rw [e]
  exact le_orderTop_mul (hf.inv one_ne_zero).le ho (by change b ≤ -a+(a+b); omega)

variable [NeZero N]

theorem MonicAt.ne (hf : MonicAt N a f) : f ≠ 0 := by
  obtain ⟨F,hF,o⟩ := hf.leading 1
  intro e
  have hz : F = 0 := QSeriesFunction.ext fun z => by simpa [e] using (hF z).symm
  exact o.ne_zero one_ne_zero (by rw [hz,map_zero])

theorem MonicAt.cancel (hf : MonicAt N a f) (hg : MDiff g) (hh : MDiff h)
    (he : f*g = f*h) : g = h := by
  apply sub_eq_zero.mp
  have he' : f*(g-h) = 0 := by rw [mul_sub,he,sub_self]
  exact ((UpperHalfPlane.mul_eq_zero_iff (mem_functions.mp hf.weak).mdifferentiable
    (hg.sub hh)).mp he').resolve_left hf.ne

theorem MonicAt.reflect (hf : MonicAt N a f) (hg : MDiff g)
    (hu : f*g ∈ Window N (a+b)) : g ∈ Window N b := by
  have h (γ : SL(2,ℤ)) :
      ∃ G : QSeriesFunction N, (∀ z, g (γ • z) = G z) ∧ b ≤ G.series.orderTop := by
    obtain ⟨F,hF,l⟩ := hf.leading γ
    obtain ⟨H,hH,o⟩ := hu.2 γ
    let g' : ℍ → ℂ := fun z => g (γ • z)
    have eq : H.toFun = g' * F.toFun := by
      funext z
      rw [← hH,Pi.mul_apply,Pi.mul_apply,← hF,mul_comm]
    obtain ⟨G,e⟩ := QSeriesFunction.dvd_of_coe_eq_mul (hg.comp_smul γ)
      (l.ne_zero one_ne_zero) eq
    have em : g' = G.toFun := by
      apply F.hasQExpansion.mul_right_cancel (l.ne_zero one_ne_zero)
        (hg.comp_smul γ) G.mdifferentiable
      rw [← eq,e,map_mul,mul_comm]
    refine ⟨G,congrFun em,window_reflect l ?_⟩
    rwa [← e]
  refine ⟨weak_zero ?_ (fun γ => (h γ).imp fun _ e => e.1),h⟩
  intro γ hγ
  have e : f*(fun z : ℍ => g (γ • z)) = f*g := by
    funext z
    have u := (mem_functions.mp hu.1).invariant γ hγ z
    simpa only [Pi.mul_apply,(mem_functions.mp hf.weak).invariant γ hγ,zpow_zero,one_mul] using u
  exact congrFun (hf.cancel (hg.comp_smul γ) hg e)

theorem MonicAt.divide (hf : MonicAt N a f) (hg : g ∈ Window N (a+b))
    (h : ∀ z, orderAt f z ≤ orderAt g z) :
    ∃ k ∈ Window N b, g = f*k := by
  obtain ⟨k,hk,e⟩ := exists_eq_mul_of_orderAt_le
    (mem_functions.mp hg.1).mdifferentiable (mem_functions.mp hf.weak).mdifferentiable h
  exact ⟨k,hf.reflect hk (e ▸ hg),e⟩

end
end HqqPT.Pic

end

-- Twists.Pic.Vanishing
section

/-! The first order correction used to improve a principal part at the
base point. No convergence assertion for an infinite correction is used. -/

namespace HqqPT.Pic
open Modular UpperHalfPlane ModularForm Derivative Curve Filter Topology
open scoped Manifold

noncomputable section

variable {f g t : ℍ → ℂ} {z : ℍ} {m n : ℕ}

def Vanishes (z : ℍ) (n : ℕ) (f : ℍ → ℂ) : Prop := (n : ℕ∞) ≤ orderAt f z

theorem Vanishes.add (h : Vanishes z n f) (k : Vanishes z n g) : Vanishes z n (f+g) :=
  le_trans (le_min h k) (le_analyticOrderAt_add
    (f := fun w => f (ofComplex w)) (g := fun w => g (ofComplex w)) (z₀ := (z:ℂ)))

theorem Vanishes.neg (h : Vanishes z n f) : Vanishes z n (-f) := by
  change (n:ℕ∞) ≤ analyticOrderAt (-(fun w => f (ofComplex w))) (z:ℂ)
  rw [analyticOrderAt_neg]
  exact h

theorem Vanishes.sub (h : Vanishes z n f) (k : Vanishes z n g) : Vanishes z n (f-g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem vanishes_zero (z : ℍ) (n : ℕ) : Vanishes z n 0 := by
  rw [Vanishes, show orderAt (0 : ℍ → ℂ) z = ⊤ from orderAt_eq_top.mpr (by rfl)]
  exact le_top

theorem vanishes_nil (z : ℍ) (f : ℍ → ℂ) : Vanishes z 0 f := by
  simp [Vanishes]

theorem Vanishes.weaken (h : Vanishes z n f) (e : m ≤ n) : Vanishes z m f :=
  (Nat.cast_le.mpr e).trans h

theorem Vanishes.mul (h : Vanishes z n f) (k : Vanishes z m g)
    (hf : MDiff f) (hg : MDiff g) : Vanishes z (n+m) (f*g) := by
  rw [Vanishes,Nat.cast_add,order_mul hf hg]
  exact add_le_add h k

theorem Vanishes.scale (h : Vanishes z n f) (hf : MDiff f) (hg : MDiff g) :
    Vanishes z n (g*f) := by
  simpa only [zero_add] using (vanishes_nil z g).mul h hg hf

theorem vanishes_one (hf : MDiff f) : Vanishes z 1 f ↔ f z = 0 := by
  rw [Vanishes,Nat.cast_one,Order.one_le_iff_ne_zero,ne_eq,
    (hf.contMDiff z).orderAt_eq_zero_iff,not_not]

theorem Vanishes.at_point (h : Vanishes z (n+1) f) (hf : MDiff f) : f z = 0 :=
  (vanishes_one hf).mp (h.weaken (by omega))

theorem delta_md (hf : MDiff f) : MDiff (delta f) :=
  (weak_multiplier 1).mdifferentiable.mul (normalizedDerivOfComplex_mdifferentiable hf)

theorem delta_sub (hf : MDiff f) (hg : MDiff g) : delta (f-g) = delta f - delta g := by
  rw [delta,normalizedDerivOfComplex_sub _ _ hf hg,mul_sub]
  rfl

theorem order_delta (hz : multiplier z ≠ 0) (hf : MDiff f) :
    orderAt (delta f) z = analyticOrderAt (deriv (fun w => f (ofComplex w))) (z:ℂ) := by
  rw [delta,order_mul (weak_multiplier 1).mdifferentiable
    (normalizedDerivOfComplex_mdifferentiable hf),orderAt_of_ne_zero hz,zero_add,order_eq]
  let c := (2 * (Real.pi:ℂ) * Complex.I)⁻¹
  have hc : c ≠ 0 := by
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hp) Complex.I_ne_zero)
  let F := fun w => f (ofComplex w)
  have eq : (fun w => normalizedDerivOfComplex f (ofComplex w)) =ᶠ[𝓝 (z:ℂ)]
      (fun _ => c) * deriv F := by
    filter_upwards [(Complex.continuous_im.continuousAt (x := (z:ℂ))).preimage_mem_nhds (Ioi_mem_nhds z.im_pos)] with w hw
    change 0 < w.im at hw
    simp only [normalizedDerivOfComplex,Pi.mul_apply,ofComplex_apply_of_im_pos hw]
    rfl
  rw [analyticOrderAt_congr eq,analyticOrderAt_const_mul
    (analyticAt_ofComplex hf z).deriv,ite_eq_right hc]

theorem vanishes_succ (hz : multiplier z ≠ 0) (hf : MDiff f) :
    Vanishes z (n+1) f ↔ f z = 0 ∧ Vanishes z n (delta f) := by
  have e (h0 : f z = 0) : Vanishes z n (delta f) ↔ Vanishes z (n+1) f := by
    rw [Vanishes,Vanishes,order_delta hz hf,order_eq,Nat.cast_succ]
    exact analyticOrderAt_deriv_ge_iff (analyticAt_ofComplex hf z) (by simpa using h0)
  exact ⟨fun h => ⟨h.at_point hf,(e (h.at_point hf)).mpr h⟩,fun h => (e h.1).mp h.2⟩

def improve (n : ℕ) (t f : ℍ → ℂ) := (n:ℂ) • (delta t * f) - t * delta f

theorem improve_step (ht : MDiff t) (hf : MDiff f) (n : ℕ) :
    delta (improve (n+1) t f) = improve n t (delta f) +
      ((fun _ => ((n+1:ℕ):ℂ)) * delta (delta t)) * f := by
  unfold improve
  rw [delta_sub (MDifferentiable.const_smul ((n+1:ℕ):ℂ) ((delta_md ht).mul hf)) (ht.mul (delta_md hf)),
    delta_smul ((delta_md ht).mul hf),delta_mul (delta_md ht) hf,delta_mul ht (delta_md hf)]
  funext x
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,Nat.cast_add,
    Nat.cast_one]
  ring

theorem improve_vanishes (hz : multiplier z ≠ 0) (ht : MDiff t) (htz : t z = 0)
    (hf : MDiff f) (h : Vanishes z n f) : Vanishes z (n+1) (improve n t f) := by
  induction n generalizing f with
  | zero =>
    have e := ((vanishes_one ht).mpr htz).mul (vanishes_nil z (delta f)) ht (delta_md hf)
    simpa [improve] using e.neg
  | succ n ih =>
    have hi : MDiff (improve (n+1) t f) :=
      (MDifferentiable.const_smul ((n+1:ℕ):ℂ) ((delta_md ht).mul hf)).sub (ht.mul (delta_md hf))
    rw [vanishes_succ hz hi, improve_step ht hf]
    refine ⟨?_,(ih (delta_md hf) ((vanishes_succ hz hf).mp h).2).add
      (h.scale hf (mdifferentiable_const.mul (delta_md (delta_md ht))))⟩
    simp [improve,htz,h.at_point hf]

end
end HqqPT.Pic

end

-- Twists.Pic.Roots
section

/-! The complete fibres used to clear the denominators of a moving
divisor. Their pole order at every cusp is independent of the parameter. -/

namespace HqqPT.Pic
open Curve UpperHalfPlane Modular Modular.HqqCM LaurentSeries Finset
open scoped LaurentSeries MatrixGroups Manifold Classical

noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type} {s : Finset ι} {v : ι → ℂ} {z : ℍ}

def line (N : ℕ) [NeZero N] (c : ℂ) : QSeriesFunction N :=
  jFunction N - algebraMap ℂ _ c

theorem line_apply (N : ℕ) [NeZero N] (c : ℂ) (z : ℍ) :
    line N c z = jInvariant z - c := by
  rw [line,map_sub,Pi.sub_apply,coe_jFunction]
  rfl

def roots (N : ℕ) [NeZero N] (v : ι → ℂ) (s : Finset ι) : QSeriesFunction N :=
  ∏ i ∈ s, line N (v i)

def polynomial (v : ι → ℂ) (s : Finset ι) (z : ℍ) : ℂ :=
  ∏ i ∈ s, (jInvariant z - v i)

def degreeBound (N : ℕ) (s : Finset ι) : ℤ := s.card * (-(N:ℤ))

theorem roots_apply (N : ℕ) [NeZero N] (v : ι → ℂ) (s : Finset ι) :
    (roots N v s).toFun = polynomial v s := by
  funext z
  simp only [roots,map_prod,Finset.prod_apply,line_apply,polynomial]

theorem polynomial_invariant (v : ι → ℂ) (s : Finset ι) (γ : SL(2,ℤ)) (z : ℍ) :
    polynomial v s (γ • z) = polynomial v s z := by simp only [polynomial,jInvariant_smul]

theorem roots_modular (N : ℕ) [NeZero N] (v : ι → ℂ) (s : Finset ι) :
    ScalarMod 0 (roots N v s) := by
  intro γ w
  rw [roots_apply,polynomial_invariant,zpow_zero,one_mul]

theorem roots_start (N : ℕ) [NeZero N] (v : ι → ℂ) (s : Finset ι) :
    StartsWith (roots N v s).series (degreeBound N s) 1 := by
  rw [roots,map_prod]
  have e := StartsWith.prod (s := s) (φ := fun i => (line N (v i)).series)
    (n := fun _ => -(N:ℤ)) (c := fun _ => (1:ℂ))
    (fun i _ => startsWith_jFunction_sub N (v i))
  simpa only [degreeBound,prod_const_one,sum_const,nsmul_eq_mul] using e

theorem polynomial_monic (N : ℕ) [NeZero N] (v : ι → ℂ) (s : Finset ι) :
    MonicAt N (degreeBound N s) (polynomial v s) := by
  refine ⟨?_,fun γ => ⟨roots N v s,fun w => ?_,roots_start N v s⟩⟩
  · rw [← roots_apply N]
    exact weak_scalar (roots_modular N v s)
  rw [roots_apply,polynomial_invariant]

theorem polynomial_md (v : ι → ℂ) (s : Finset ι) : MDiff (polynomial v s) :=
  (mem_functions.mp (polynomial_monic 1 v s).weak).mdifferentiable

theorem polynomial_zero : polynomial v s z = 0 ↔ ∃ i ∈ s, jInvariant z = v i := by
  unfold polynomial
  rw [Finset.prod_eq_zero_iff]
  simp only [sub_eq_zero]

theorem polynomial_factor {i : ι} (hi : i ∈ s) :
    polynomial v s = (jInvariant - fun _ => v i) * polynomial v (s.erase i) := by
  funext x
  exact (mul_prod_erase s (fun j => jInvariant x - v j) hi).symm

theorem polynomial_erase_ne (hv : Function.Injective v) {i : ι} (hz : jInvariant z = v i) :
    polynomial v (s.erase i) z ≠ 0 := by
  rw [ne_eq,polynomial_zero]
  rintro ⟨j,hj,he⟩
  exact (mem_erase.mp hj).1 (hv (he.symm.trans hz))

theorem polynomial_order (hv : Function.Injective v) {i : ι}
    (hi : i ∈ s) (hz : jInvariant z = v i) (hj : delta jInvariant z ≠ 0) :
    orderAt (polynomial v s) z = 1 := by
  rw [polynomial_factor hi,order_congr_unit (mdifferentiable_jInvariant.sub
    mdifferentiable_const) (polynomial_md _ _) (polynomial_erase_ne hv hz),order_eq]
  have hn : deriv (jInvariant ∘ ofComplex) (z:ℂ) ≠ 0 := by
    intro e
    exact hj (by simp [delta,Derivative.normalizedDerivOfComplex,e])
  have h := analyticAt_ofComplex mdifferentiable_jInvariant z
  have e := h.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hn
  simpa only [Pi.sub_apply,Function.comp_apply,ofComplex_apply,hz] using e

theorem polynomial_delta {i : ι} (hi : i ∈ s) (hz : jInvariant z = v i) :
    delta (polynomial v s) z = delta jInvariant z * polynomial v (s.erase i) z := by
  rw [polynomial_factor hi,delta_mul (mdifferentiable_jInvariant.sub mdifferentiable_const)
    (polynomial_md _ _),delta_sub mdifferentiable_jInvariant mdifferentiable_const,
    delta_const,sub_zero,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,Pi.sub_apply,hz,sub_self,
    zero_mul,add_zero]

end
end HqqPT.Pic

end

-- Twists.Pic.Chart
section

/-! Marked, unramified fibres. Each point over the selected j-values
is accounted for exactly once modulo principal congruence. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Theta Finset
open scoped MatrixGroups Classical Manifold

noncomputable section

variable {ι β : Type} {N : ℕ} [NeZero N] {f : Family N} {x y : ℍ}

theorem value_invariant {u : ℍ → ℂ} (hu : u ∈ functions N) (h : SameLevel N x y) :
    u y = u x := by
  obtain ⟨γ,hγ,rfl⟩ := h
  simpa only [zpow_zero,one_mul] using (mem_functions.mp hu).invariant γ hγ x

theorem order_invariant {u : ℍ → ℂ} (hu : u ∈ functions N) (h : SameLevel N x y) :
    orderAt u y = orderAt u x := by
  obtain ⟨γ,hγ,rfl⟩ := h
  have he : (fun z : ℍ => u (γ • z)) = u :=
    funext fun z => value_invariant hu ⟨γ,hγ,rfl⟩
  rw [← order_smul (mem_functions.mp hu).mdifferentiable,he]

theorem sourceMark.one (hf : sourceMark N x f) : f 1 x = 1 := by
  simpa [different] using hf.2 1

theorem sourceMark.zero (hf : sourceMark N x f) (he : jInvariant y = jInvariant x)
    (hn : ¬SameLevel N x y) : f 1 y = 0 := by
  obtain ⟨γ,hγ⟩ := jInvariant_eq_iff.mp he
  let B := sheetSL N γ
  have hd : different B := by
    rintro (h|h)
    · have he' : (γ : Sheets N) = 1 := Subtype.ext h
      exact hn ⟨γ⁻¹,(red_eq _).mpr (by rw [sl_inv_mod,he',inv_one]),by
        rw [← hγ,inv_smul_smul]⟩
    have he' : ((-γ : SL(2,ℤ)) : Sheets N) = 1 := by
      apply Subtype.ext
      change reduce N (-γ.val) = 1
      change reduce N γ.val = -1 at h
      rw [map_neg,h,neg_neg]
    exact hn ⟨(-γ)⁻¹,(red_eq _).mpr (by rw [sl_inv_mod,he',inv_one]),by
      rw [← hγ,← ModularGroup.SL_neg_smul γ y,inv_smul_smul]⟩
  have h := mem_forms_zero.mp hf.1 γ 1 y
  change f (reduce N γ * 1) (γ • y) = f 1 y at h
  rw [mul_one,hγ] at h
  rw [← h]
  exact (hf.2 B).trans (if_pos hd)

structure Chart (N : ℕ) (p : ι × β → ℍ) (v : ι → ℂ) : Prop where
  base_value : ∀ r, jInvariant (p r) = v r.1
  inj : Function.Injective v
  reg : ∀ r, delta jInvariant (p r) ≠ 0
  distinct : ∀ r t, SameLevel N (p r) (p t) → r = t
  complete : ∀ y, (∃ i, jInvariant y = v i) → ∃ r, SameLevel N (p r) y

variable {p : ι × β → ℍ} {v : ι → ℂ}

theorem Chart.regular (h : Chart N p v) (r) : RegularAt N (p r) := by
  have he : multiplier (p r) ≠ 0 :=
    left_ne_zero_of_mul (show multiplier (p r) * _ ≠ 0 from h.reg r)
  rw [multiplier_eq N] at he
  exact he

theorem Chart.off (h : Chart N p v) {r t : ι × β}
    (hf : sourceMark N (p r) f) (he : r.1=t.1) (hn : r ≠ t) : f 1 (p t) = 0 :=
  hf.zero (by rw [h.base_value,h.base_value,he]) (fun hs => hn (h.distinct _ _ hs))

variable [Fintype ι]

theorem Chart.simple (h : Chart N p v) (r) :
    orderAt (polynomial v univ) (p r) = 1 :=
  polynomial_order h.inj (mem_univ _) (h.base_value r) (h.reg r)

theorem Chart.zero (h : Chart N p v) (r) : polynomial v univ (p r) = 0 :=
  polynomial_zero.mpr ⟨r.1,mem_univ _,h.base_value r⟩

theorem Chart.roots (h : Chart N p v) (y : ℍ) (hy : polynomial v univ y = 0) :
    ∃ r, SameLevel N (p r) y := by
  obtain ⟨i,-,e⟩ := polynomial_zero.mp hy
  exact h.complete _ ⟨i,e⟩

theorem Chart.check (h : Chart N p v) {u : ℍ → ℂ} (hu : u ∈ functions N) {d : ℕ}
    (hv : ∀ r, Vanishes (p r) d u) (y : ℍ) :
    orderAt (polynomial v univ ^ d) y ≤ orderAt u y := by
  by_cases hy : polynomial v univ y = 0
  · obtain ⟨r,he⟩ := h.roots _ hy
    rw [order_invariant (pow_mem (polynomial_monic N v univ).weak d) he,
      order_invariant hu he]
    have eq : orderAt (polynomial v univ ^ d) (p r) = d := by
      clear hv
      induction d with
      | zero =>
        rw [pow_zero,orderAt_of_ne_zero (by simp),Nat.cast_zero]
      | succ n ih =>
        rw [pow_succ,order_mul ((polynomial_md _ _).pow n) (polynomial_md _ _),
          ih,h.simple,Nat.cast_succ]
    rw [eq]
    exact hv r
  rw [orderAt_of_ne_zero (by rw [Pi.pow_apply];exact pow_ne_zero _ hy)]
  exact zero_le

end
end HqqPT.Pic

end

-- Twists.Pic.Bounded
section

/-! Finite dimensionality and the degree-zero case for the connected
modular curve. Use the full set of determinant-one sheets only. -/

namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Theta Finset LaurentSeries
open scoped MatrixGroups LaurentSeries

noncomputable section

variable {N : ℕ} [NeZero N] {a : ℤ} {f : ℍ → ℂ}

theorem periodic_functions (hf : f ∈ functions N) : Curve.Periodic N f := by
  intro γ he z
  simpa only [zpow_zero,one_mul] using (mem_functions.mp hf).invariant γ he z

theorem window_family (hf : f ∈ Window N a) :
    ∃ F ∈ space N (Sheets N) 0 a, ∀ i : Sheets N, ∀ z, F i z = sheet f i⁻¹ z := by
  choose F he ho using fun i : Sheets N => hf.2 (lift i⁻¹)
  have hs (i : Sheets N) (z : ℍ) : F i z = sheet f i⁻¹ z := (he i z).symm
  refine ⟨F,⟨mem_forms_zero.mpr ?_,ho⟩,hs⟩
  intro γ i z
  change F ((γ : Sheets N) * i) (γ • z) = F i z
  rw [hs,hs,(periodic_functions hf.1).sheet_smul,mul_inv_rev,inv_mul_cancel_right]

def principalValue (N : ℕ) [NeZero N] (a : ℤ) :
    space N (Sheets N) 0 a →ₗ[ℂ] ℍ → ℂ where
  toFun f := f.val 1
  map_add' f g := map_add QSeriesFunction.toFun _ _
  map_smul' c f := map_smul QSeriesFunction.toFun _ _

theorem window_finite (N : ℕ) [NeZero N] (a : ℤ) : FiniteDimensional ℂ (Window N a) := by
  letI : FiniteDimensional ℂ (space N (Sheets N) 0 a) := space_finite le_rfl _
  have hs : Window N a ≤ LinearMap.range (principalValue N a) := by
    intro f hf
    obtain ⟨F,hF,e⟩ := window_family hf
    refine ⟨⟨F,hF⟩,funext fun z => ?_⟩
    change F 1 z = _
    rw [e,inv_one,(periodic_functions hf.1).sheet_one]
  exact Submodule.finiteDimensional_of_le hs

instance : FiniteDimensional ℂ (Window N a) := window_finite _ _

theorem constant_mem (N : ℕ) [NeZero N] (c : ℂ) :
    (fun _ => c) ∈ Window N 0 := by
  refine ⟨weak_constant N c,fun _ => ⟨algebraMap ℂ _ c,fun _ => rfl,?_⟩⟩
  rw [QSeriesFunction.series_algebraMap,HahnSeries.C_apply]
  exact (startsWith_single ..).le

theorem window_vanish (hf : f ∈ Window N 0) {z : ℍ} (hz : f z = 0) : f = 0 := by
  obtain ⟨F,hF,e⟩ := window_family hf
  let P := ∏ i, F i
  have hp : ∀ (γ : SL(2,ℤ)) (w : ℍ), P (γ • w) = P w := by
    intro γ w
    simp only [P,map_prod,Finset.prod_apply]
    refine Fintype.prod_equiv (Equiv.mulLeft (γ : Sheets N)).symm _ _ fun i => ?_
    have hi := mem_forms_zero.mp hF.1 γ ((γ : Sheets N)⁻¹*i) w
    change F ((γ : Sheets N) * ((γ : Sheets N)⁻¹*i)) (γ • w) =
      F ((γ : Sheets N)⁻¹*i) w at hi
    rw [mul_inv_cancel_left] at hi
    exact hi
  have ho : (0:ℤ) ≤ P.series.orderTop := by
    rw [show P=∏ i, F i from rfl,map_prod]
    exact le_orderTop_prod (k := fun _ => 0) (fun i _ => hF.2 i) (by simp)
  obtain ⟨c,hc⟩ := exists_eq_algebraMap_of_zero_le_orderTop hp ho
  have he : P z = 0 := by
    simp only [P,map_prod,Finset.prod_apply]
    exact prod_eq_zero (mem_univ (1 : Sheets N))
      (by rw [e,inv_one,(periodic_functions hf.1).sheet_one,hz])
  have hc0 : c = 0 := by rw [hc] at he; exact he
  rw [hc0,map_zero] at hc
  obtain ⟨i,-,hi⟩ := Finset.prod_eq_zero_iff.mp (show (∏ i, F i) = 0 from hc)
  funext w
  have hu := e i ((lift i⁻¹)⁻¹ • w)
  rw [hi,map_zero, sheet,smul_inv_smul] at hu
  exact hu.symm

theorem window_constant (hf : f ∈ Window N 0) : ∃ c : ℂ, f = fun _ => c := by
  let c := f UpperHalfPlane.I
  refine ⟨c,sub_eq_zero.mp ?_⟩
  exact window_vanish (sub_mem hf (constant_mem N c))
    (z := UpperHalfPlane.I) (sub_self c)

end
end HqqPT.Pic

end

-- Twists.Pic.Sections
section

/-!
Finite dimensional sections over a ring of scalar functions.
In particular, sections can be recovered from any separating family
of evaluations, without having to fix a preferred basis.
-/

namespace HqqPT.Pic
open Module Finset

noncomputable section

variable {X V W U : Type} {R : Subalgebra ℂ (X → ℂ)}
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable [AddCommGroup U] [Module ℂ U]

def SectionOver (R : Subalgebra ℂ (X → ℂ)) (s : X → V) : Prop :=
  ∀ l : Module.Dual ℂ V, (fun x => l (s x)) ∈ R

def Operates (R : Subalgebra ℂ (X → ℂ)) (A : X → V →ₗ[ℂ] W) : Prop :=
  ∀ {s : X → V}, SectionOver R s → SectionOver R (fun x => A x (s x))

variable {s t : X → V} {a : X → ℂ} {A : X → V →ₗ[ℂ] W}

theorem section_const (v : V) : SectionOver R (fun _ => v) :=
  fun l => R.algebraMap_mem (l v)

theorem section_scalar : SectionOver R a ↔ a ∈ R := by
  refine ⟨fun h => h LinearMap.id, fun h l => ?_⟩
  simpa only [Pi.mul_def,smul_eq_mul,
    show ∀ c : ℂ, c * l 1 = l c from fun c => by
      exact (by simpa only [smul_eq_mul,mul_one] using (map_smul l c 1).symm)] using
    (show (a * (fun _ => l 1)) ∈ R from R.mul_mem h (R.algebraMap_mem _))

theorem SectionOver.transfer (hs : SectionOver R s) (f : V →ₗ[ℂ] W) :
    SectionOver R (fun x => f (s x)) := fun l => hs (l.comp f)

theorem SectionOver.add (hs : SectionOver R s) (ht : SectionOver R t) :
    SectionOver R (fun x => s x + t x) := by
  intro l
  simp only [map_add]
  exact R.add_mem (hs l) (ht l)

theorem SectionOver.sub (hs : SectionOver R s) (ht : SectionOver R t) :
    SectionOver R (fun x => s x - t x) := by
  intro l
  simp only [map_sub]
  exact R.sub_mem (hs l) (ht l)

theorem SectionOver.smul (hs : SectionOver R s) (ha : a ∈ R) :
    SectionOver R (fun x => a x • s x) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact R.mul_mem ha (hs l)

theorem section_sum {ι : Type} {s : ι → X → V} (u : Finset ι)
    (h : ∀ i ∈ u, SectionOver R (s i)) :
    SectionOver R (fun x => ∑ i ∈ u, s i x) := by
  intro l
  simp only [map_sum]
  have he : (fun x => ∑ i ∈ u, l (s i x)) = ∑ i ∈ u, fun x => l (s i x) :=
    by funext x; rw [Finset.sum_apply]
  rw [he]
  exact R.sum_mem fun i hi => h i hi l

theorem section_pi {ι : Type} [Fintype ι] {v : X → ι → ℂ}
    (h : ∀ i, (fun x => v x i) ∈ R) : SectionOver R v := by
  classical
  have e : v = fun x => ∑ i, v x i • (Pi.single i (1:ℂ) : ι → ℂ) := by
    funext x i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [e]
  exact section_sum _ fun i _ => (section_const _).smul (h i)

theorem operates_of_constant [FiniteDimensional ℂ V]
    (h : ∀ v, SectionOver R (fun x => A x v)) : Operates R A := by
  intro s hs
  let b := finBasis ℂ V
  have e : (fun x => A x (s x)) =
      fun x => ∑ i, b.coord i (s x) • A x (b i) := by
    funext x
    simp only [← map_smul,← map_sum,Basis.coord_apply,b.sum_repr]
  rw [e]
  exact section_sum _ fun i _ => (h _).smul (hs (b.coord i))

theorem section_of_embedding {L : V →ₗ[ℂ] W} (hinj : Function.Injective L)
    (h : SectionOver R (fun x => L (s x))) : SectionOver R s := by
  obtain ⟨M,hM⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have eq (v) : M (L v) = v := LinearMap.congr_fun hM v
  simpa only [eq] using h.transfer M

theorem section_bilinear [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] W →ₗ[ℂ] U)
    {u : X → W} (hs : SectionOver R s) (hu : SectionOver R u) :
    SectionOver R (fun x => f (s x) (u x)) := by
  exact operates_of_constant (A := fun x => f.flip (u x))
    (fun v => hu.transfer (f v)) hs

end
end HqqPT.Pic

end

-- Twists.Pic.Sampling
section

/-! A uniform denominator for a pointwise division with quotients in
a known finite-dimensional space. The denominator is a product of
finitely many scalar evaluations away from the indicated fibre. -/

namespace HqqPT.Pic
open Module Submodule Finset

noncomputable section

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem span_probes (e : ι → Module.Dual ℂ V)
    (h : ∀ v, (∀ i, e i v = 0) → v = 0) :
    span ℂ (Set.range e) = ⊤ := by
  by_contra hn
  obtain ⟨l,hl⟩ : ∃ l, l ∉ span ℂ (Set.range e) := by
    by_contra! htop
    exact hn (eq_top_iff.mpr fun l _ => htop l)
  obtain ⟨φ,hφ,hp⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hl inferInstance
  let v := (Module.evalEquiv ℂ V).symm φ
  have hv : v = 0 := by
    apply h
    intro i
    unfold v
    rw [Module.apply_evalEquiv_symm_apply]
    have hker : span ℂ (Set.range e) ≤ LinearMap.ker φ :=
      Submodule.map_le_iff_le_comap.mp hp.le
    exact hker (Submodule.subset_span (Set.mem_range_self i))
  apply hφ
  rw [← Module.apply_evalEquiv_symm_apply,show (Module.evalEquiv ℂ V).symm φ = 0 from hv,
    map_zero]

theorem sampling (e : ι → Module.Dual ℂ V) (h : ∀ v, (∀ i, e i v = 0) → v = 0) :
    ∃ (n : ℕ) (i : Fin n → ι) (T : (Fin n → ℂ) →ₗ[ℂ] V),
      ∀ v : V, T (fun j => e (i j) v) = v := by
  classical
  obtain ⟨s,hs,-,he,-⟩ := exists_finset_span_eq_linearIndepOn ℂ (Set.range e)
  rw [span_probes e h] at he
  let r := Fintype.equivFin (↥s)
  choose t ht using fun j : ↥s => hs j.property
  let i := fun k => t (r.symm k)
  let L := LinearMap.pi (fun k => e (i k))
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    have hu : span ℂ (s : Set (Module.Dual ℂ V)) ≤
        LinearMap.ker ((Module.evalEquiv ℂ V) v) := by
      refine Submodule.span_le.mpr fun l hl => ?_
      let j : ↥s := ⟨l,hl⟩
      have e' : e (i (r j)) = l := by simp only [i,r.symm_apply_apply,ht]; rfl
      have m : e (i (r j)) v = 0 := congrFun hv (r j)
      rw [e'] at m
      exact m
    rw [he] at hu
    exact h v (fun a => hu (show e a ∈ (⊤ : Submodule ℂ (Module.Dual ℂ V)) from trivial))
  obtain ⟨T,hT⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨_,i,T,fun v => LinearMap.congr_fun hT v⟩

variable {X Y : Type} {R : Subalgebra ℂ (X → ℂ)}
variable {U : Submodule ℂ (Y → ℂ)} [FiniteDimensional ℂ U]

def atPoint (U : Submodule ℂ (Y → ℂ)) (y : Y) : Module.Dual ℂ U :=
  (LinearMap.proj y).comp U.subtype

theorem values_section {s : X → U} (h : ∀ y, (fun x => (s x).val y) ∈ R) :
    SectionOver R s := by
  obtain ⟨n,i,T,e⟩ := sampling (atPoint U) (fun v hv => Subtype.ext (funext hv))
  have hv : SectionOver R (fun x j => (s x).val (i j)) := section_pi fun j => h _
  have eq : s = fun x => T (fun j => (s x).val (i j)) := funext fun x => (e _).symm
  rw [eq]
  exact hv.transfer T

theorem values_mem {s : X → U} (h : SectionOver R s) (y : Y) :
    (fun x => (s x).val y) ∈ R := h (atPoint U y)

theorem division_section (a b : X → Y → ℂ) (x₀ : X)
    (ha : ∀ y, (fun x => a x y) ∈ R) (hb : ∀ y, (fun x => b x y) ∈ R)
    (h0 : ∀ v : U, a x₀ * v.val = 0 → v = 0) :
    ∃ (c : X → ℂ) (s : X → U), c ∈ R ∧ c x₀ ≠ 0 ∧ SectionOver R s ∧
      ∀ x (v : U), a x * v.val = b x → s x = c x • v := by
  classical
  let I := {y // a x₀ y ≠ 0}
  have sep (v : U) (hv : ∀ y : I, v.val y.val = 0) : v = 0 := by
    apply h0
    funext y
    by_cases he : a x₀ y = 0
    · exact mul_eq_zero.mpr (Or.inl he)
    exact mul_eq_zero.mpr (Or.inr (hv ⟨y,he⟩))
  obtain ⟨n,i,T,e⟩ := sampling (fun y : I => atPoint U y.val) sep
  let A : Fin n → X → ℂ := fun j x => a x (i j).val
  let B : Fin n → X → ℂ := fun j x => b x (i j).val
  let c := ∏ j, A j
  let d := fun j => (∏ k ∈ univ.erase j, A k) * B j
  have hc : c ∈ R := R.prod_mem fun j _ => ha _
  have hn : c x₀ ≠ 0 := by
    rw [show c = ∏ j, A j from rfl,Finset.prod_apply]
    exact prod_ne_zero_iff.mpr fun j _ => (i j).property
  have hd (j : Fin n) : d j ∈ R := R.mul_mem (R.prod_mem fun _ _ => ha _) (hb _)
  refine ⟨c,fun x => T (fun j => d j x),hc,hn,(section_pi (v := fun x j => d j x) hd).transfer T,?_⟩
  intro x v hv
  have eq : (fun j => d j x) = c x • (fun j => atPoint U (i j).val v) := by
    funext j
    have hval : B j x = A j x * v.val (i j).val := congrFun hv.symm _
    change (∏ k ∈ univ.erase j, A k) x * B j x = c x * v.val (i j).val
    rw [hval,← mul_assoc,← Pi.mul_apply,prod_erase_mul _ _ (mem_univ j)]
  change T (fun j => d j x) = _
  rw [eq,map_smul,e]

end
end HqqPT.Pic

end

-- Twists.Pic.Typical
section

/-! A codiscrete set of source parameters suffices for all the
interpolation identities, including after finitely many changes of sheet. -/

namespace HqqPT.Pic
open Modular Modular.HqqCM UpperHalfPlane Curve Filter Topology
open scoped Manifold MatrixGroups

noncomputable section

variable {f g : ℍ → ℂ} {P : ℍ → Prop}

theorem typical_ne (hf : MDiff f) (hn : f ≠ 0) :
    ∀ᶠ z in codiscrete ℍ, f z ≠ 0 := by
  rw [eventually_codiscrete_iff_forall_eventually_nhdsNE]
  intro z
  rcases (analyticAt_ofComplex hf z).eventually_eq_zero_or_eventually_ne_zero with h|h
  · exact False.elim (order_finite hf hn z ((order_eq _ _).trans
      (analyticOrderAt_eq_top.mpr h)))
  have hm : map UpperHalfPlane.coe (𝓝[≠] z) = 𝓝[≠] (z:ℂ) :=
    (chartAt ℂ z).map_nhdsNE (mem_chart_source ℂ z)
  rw [← hm,eventually_map] at h
  simpa only [Function.comp_apply,ofComplex_apply] using h

theorem typical_separate (hf : MDiff f) (hg : MDiff g) (h : f ≠ g) :
    ∀ᶠ z in codiscrete ℍ, f z ≠ g z := by
  simpa only [Pi.sub_apply,ne_eq,sub_eq_zero] using
    typical_ne (hf.sub hg) (sub_ne_zero.mpr h)

theorem typical_eq (hf : MDiff f) (hg : MDiff g)
    (e : ∀ᶠ z in codiscrete ℍ, f z = g z) : f = g := by
  by_contra hn
  have h := (e.and (typical_separate hf hg hn)).filter_mono
    (nhdsNE_le_codiscrete UpperHalfPlane.I)
  exact h.exists.elim fun _ h => h.2 h.1

theorem typical_exists (h : ∀ᶠ z in codiscrete ℍ, P z) : ∃ z, P z :=
  (h.filter_mono (nhdsNE_le_codiscrete UpperHalfPlane.I)).exists

theorem typical_preimage (h : ∀ᶠ z in codiscrete ℍ, P z) {p : ℍ → ℍ}
    (hp : Continuous p) (hi : Function.Injective p) : ∀ᶠ z in codiscrete ℍ, P (p z) := by
  rw [eventually_codiscrete_iff_forall_eventually_nhdsNE]
  intro z
  have ht : Tendsto p (𝓝[≠] z) (𝓝[≠] p z) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hp.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun he => hx (hi he)
  exact ht.eventually (h.filter_mono (nhdsNE_le_codiscrete _))

theorem typical_sl (h : ∀ᶠ z in codiscrete ℍ, P z) (γ : SL(2,ℤ)) :
    ∀ᶠ z in codiscrete ℍ, P (γ • z) :=
  typical_preimage h (mdifferentiable_smul (g := γ) (by simp)).continuous
    (MulAction.injective γ)

theorem multiplier_nonzero : multiplier ≠ 0 := by
  intro he
  have e : levelOneMonomial 1 1 1 (-1) = 0 :=
    QSeriesFunction.ext fun z => by rw [← multiplier_eq,he,map_zero]
  exact (startsWith_levelOneMonomial 1 1 1 (-1)).ne_zero one_ne_zero
    (by rw [e,map_zero])

theorem dj_nonzero : delta jInvariant ≠ 0 := by
  have hn : Derivative.normalizedDerivOfComplex jInvariant ≠ 0 := by
    intro h
    have e : differential (jFunction 1) = 0 :=
      QSeriesFunction.ext fun z => by rw [differential_eq,coe_jFunction,h,map_zero]
    exact (dj_leading 1).ne_zero (by norm_num) (by rw [e,map_zero])
  exact fun h => hn (((UpperHalfPlane.mul_eq_zero_iff (weak_multiplier 1).mdifferentiable
    (Derivative.normalizedDerivOfComplex_mdifferentiable mdifferentiable_jInvariant)).mp h).resolve_left
      multiplier_nonzero)

theorem typical_dj : ∀ᶠ z in codiscrete ℍ, delta jInvariant z ≠ 0 :=
  typical_ne (delta_md mdifferentiable_jInvariant) dj_nonzero

theorem ordinary {z : ℍ} (h : delta jInvariant z ≠ 0) : multiplier z ≠ 0 :=
  fun e => h (by rw [delta,Pi.mul_apply,e,zero_mul])

theorem local_parameter (N : ℕ) [NeZero N] {z : ℍ} (hz : delta jInvariant z ≠ 0) :
    ∃ t ∈ functions N, t z = 0 ∧ delta t z ≠ 0 := by
  let c := jInvariant z
  refine ⟨jInvariant - fun _ => c,
    (functions N).sub_mem (functions_j N) ((functions N).algebraMap_mem c),sub_self c,?_⟩
  rw [delta_sub mdifferentiable_jInvariant mdifferentiable_const,delta_const,sub_zero]
  exact hz

end
end HqqPT.Pic

end

-- Twists.Pic.Jets
section

/-! Derivatives of a product at a moving zero. Only the bottom two
nontrivial rows of the product rule will be needed. -/
namespace HqqPT.Pic
open Modular UpperHalfPlane ModularForm Derivative
open scoped Manifold

noncomputable section

variable {N : ℕ} [NeZero N] {f g : ℍ → ℂ} {z : ℍ} {n : ℕ}

def jet (n : ℕ) (f : ℍ → ℂ) : ℍ → ℂ := delta^[n] f

theorem jet_zero (f : ℍ → ℂ) : jet 0 f = f := rfl

theorem jet_next (n : ℕ) (f : ℍ → ℂ) : jet (n+1) f = jet n (delta f) :=
  Function.iterate_succ_apply ..

theorem jet_delta (n : ℕ) (f : ℍ → ℂ) : jet (n+1) f = delta (jet n f) :=
  Function.iterate_succ_apply' ..

theorem jet_md (hf : MDiff f) (n : ℕ) : MDiff (jet n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [jet_delta]; exact delta_md ih

theorem jet_mem (hf : f ∈ functions N) (n : ℕ) : jet n f ∈ functions N := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [jet_delta]; exact delta_mem ih

theorem jet_add (hf : MDiff f) (hg : MDiff g) (n : ℕ) :
    jet n (f+g) = jet n f + jet n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [jet_delta,ih,delta_add (jet_md hf n) (jet_md hg n),jet_delta,jet_delta]

theorem jet_smul (hf : MDiff f) (c : ℂ) (n : ℕ) :
    jet n (c • f) = c • jet n f := by
  induction n with
  | zero => rfl
  | succ n ih => rw [jet_delta,ih,delta_smul (jet_md hf n),jet_delta]

theorem vanish_jets (hz : multiplier z ≠ 0) (hf : MDiff f) :
    Vanishes z n f ↔ ∀ k < n, jet k f z = 0 := by
  induction n generalizing f with
  | zero => exact iff_of_true (vanishes_nil ..) (fun k hk => by omega)
  | succ n ih =>
    rw [vanishes_succ hz hf,ih (delta_md hf)]
    constructor
    · rintro ⟨h0,h⟩ (_|k) hk
      · exact h0
      rw [jet_next]
      exact h k (by omega)
    intro h
    refine ⟨h 0 (by omega),fun k hk => ?_⟩
    rw [← jet_next]
    exact h _ (by omega)

theorem jet_leading (hz : multiplier z ≠ 0) (hf : MDiff f) (hg : MDiff g)
    (hv : Vanishes z n g) :
    jet n (f*g) z = f z * jet n g z := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [jet_next,delta_mul hf hg,jet_add ((delta_md hf).mul hg) (hf.mul (delta_md hg)),
      Pi.add_apply,ih (delta_md hf) hg (hv.weaken (Nat.le_succ _)),
      (vanish_jets hz hg).mp hv n (Nat.lt_succ_self n),mul_zero,zero_add,jet_next]
    exact ih hf (delta_md hg) ((vanishes_succ hz hg).mp hv).2

theorem jet_simple (hz : multiplier z ≠ 0) (hf : MDiff f) (hg : MDiff g)
    (h : f z = 0) (hv : Vanishes z n g) :
    jet (n+1) (f*g) z = ((n+1:ℕ):ℂ) * delta f z * jet n g z := by
  induction n generalizing g with
  | zero =>
    rw [jet_next,jet_zero,jet_zero,delta_mul hf hg]
    simp [h]
  | succ n ih =>
    rw [jet_next,delta_mul hf hg,jet_add ((delta_md hf).mul hg) (hf.mul (delta_md hg)),
      Pi.add_apply,jet_leading hz (delta_md hf) hg hv,
      ih (delta_md hg) ((vanishes_succ hz hg).mp hv).2,← jet_next]
    push_cast
    ring

theorem vanish_extend (hz : multiplier z ≠ 0) (hf : MDiff f)
    (h : Vanishes z n f) (e : jet n f z = 0) : Vanishes z (n+1) f := by
  rw [vanish_jets hz hf]
  intro k hk
  rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with rfl|h'
  · exact e
  exact (vanish_jets hz hf).mp h k h'

theorem jet_connection {d E W : ℍ → ℂ}
    (hz : multiplier z ≠ 0) (hW : MDiff W) (hE : MDiff E)
    (hf : MDiff f) (hd : MDiff d) (hw : W z = 0)
    (hv : Vanishes z (n+1) f) (hu : Vanishes z n d)
    (he : ((n+1:ℕ):ℂ)*delta W z*jet n d z + E z*jet (n+1) f z = 0) :
    Vanishes z (n+1+1) (W*d + E*f) := by
  apply vanish_extend hz ((hW.mul hd).add (hE.mul hf))
  · have v := ((vanishes_one hW).mpr hw).mul hu hW hd
    rw [add_comm] at v
    exact v.add (hv.scale hf hE)
  rw [jet_add (hW.mul hd) (hE.mul hf),Pi.add_apply,
    jet_simple hz hW hd hw hu,jet_leading hz hE hf hv,he]

theorem delta_cross {p : ℍ → ℍ} (hp : MDiff p) (hf : MDiff f) (hg : MDiff g) (x : ℍ) :
    delta (f ∘ p) x * delta g (p x) = delta (g ∘ p) x * delta f (p x) := by
  let a := fun w => (p (ofComplex w) : ℂ)
  have ha : DifferentiableAt ℂ a (x:ℂ) :=
    (analyticAt_ofComplex (UpperHalfPlane.mdifferentiable_coe.comp hp) x).differentiableAt
  have hx : a x = (p x:ℂ) := by simp [a]
  have e {F : ℍ → ℂ} (h : MDiff F) :
      deriv ((F ∘ p) ∘ ofComplex) (x:ℂ) =
        deriv (F ∘ ofComplex) (p x:ℂ) * deriv a (x:ℂ) := by
    have h₀ : DifferentiableAt ℂ (F ∘ ofComplex) (a x) := by
      rw [hx]
      exact (analyticAt_ofComplex h _).differentiableAt
    have eq : ((F ∘ p) ∘ ofComplex) = (F ∘ ofComplex) ∘ a := by
      funext w
      simp [a]
    rw [eq,deriv_comp _ h₀ ha,hx]
  simp only [delta,Pi.mul_apply,normalizedDerivOfComplex,e hf,e hg]
  ring

end
end HqqPT.Pic

end

-- Twists.Pic.Motion
section

/-! A finite moving collection of complete fibres at level N, parametrized
by points at level L. The index ι labels the fibres, β their sheets. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Theta Filter Topology Finset Module
open scoped MatrixGroups Manifold Classical

noncomputable section

structure Motion (N L : ℕ) (ι β : Type) where
  p : ℍ → ι × β → ℍ
  v : ℍ → ι → ℂ
  md : ∀ r, MDiff (fun x => p x r)
  level : ∀ r, ∀ f ∈ functions N, (fun x => f (p x r)) ∈ functions L
  regular : ∀ᶠ x in codiscrete ℍ, Chart N (p x) (v x)
  all_v : ∀ i, (fun x => v x i) ∈ functions L
  moving : ∀ i c, (fun x => v x i) ≠ fun _ => c

variable {ι β : Type} [Fintype ι] [Fintype β] {N L : ℕ} [NeZero N] [NeZero L]
variable {a b : ℤ} (M : Motion N L ι β)

abbrev depth (N : ℕ) (ι : Type) [Fintype ι] : ℤ := degreeBound N (univ : Finset ι)

def unrelated (v u : ι → ℂ) : Prop := ∀ i j, v i ≠ u j

theorem Motion.away (w : ℍ) :
    ∀ᶠ x in codiscrete ℍ, Chart N (M.p x) (M.v x) ∧ unrelated (M.v x) (M.v w) := by
  apply M.regular.and
  unfold unrelated
  simp only [Filter.eventually_all]
  exact fun i j => typical_separate (mem_functions.mp (M.all_v i)).mdifferentiable
    mdifferentiable_const (M.moving i (M.v w j))

theorem Motion.base_value (x : ℍ) (r : ι × β) : jInvariant (M.p x r) = M.v x r.1 := by
  have e : (fun y => jInvariant (M.p y r)) = (fun y => M.v y r.1) :=
    typical_eq (mdifferentiable_jInvariant.comp (M.md r))
      (mem_functions.mp (M.all_v r.1)).mdifferentiable (M.regular.mono fun _ h => h.base_value r)
  exact congrFun e x

theorem motion_product {κ : Type} (s : Finset κ) (f : κ → ℍ → ℂ)
    (h : ∀ i ∈ s, f i ∈ functions L) :
    (fun x => ∏ i ∈ s, f i x) ∈ functions L := by
  have e : (fun x => ∏ i ∈ s, f i x) = ∏ i ∈ s, f i := by
    funext x
    rw [Finset.prod_apply]
  rw [e]
  exact prod_mem h

theorem Motion.polynomial_mem (s : Finset ι) (w : ℍ) :
    (fun x => polynomial (M.v x) s w) ∈ functions L :=
  motion_product s (fun i x => jInvariant w - M.v x i)
    fun i _ => (functions L).sub_mem ((functions L).algebraMap_mem (jInvariant w)) (M.all_v i)

theorem Motion.polynomial_at (s : Finset ι) (r : ι × β) :
    (fun x => polynomial (M.v x) s (M.p x r)) ∈ functions L :=
  motion_product s (fun i x => jInvariant (M.p x r) - M.v x i)
    fun i _ => (functions L).sub_mem (M.level r _ (functions_j N)) (M.all_v i)

def Motion.denominator (x : ℍ) : Window N (depth N ι) :=
  ⟨_,(polynomial_monic N (M.v x) univ).mem⟩

theorem Motion.denominator_section : SectionOver (functions L) M.denominator :=
  values_section (M.polynomial_mem univ)

def multiply (N : ℕ) (a b : ℤ) :
    Window N a →ₗ[ℂ] Window N b →ₗ[ℂ] Window N (a+b) where
  toFun f := {
    toFun := fun g => ⟨_,window_mul f.prop g.prop⟩
    map_add' := fun g h => Subtype.ext (mul_add f.val g.val h.val)
    map_smul' := fun c g => Subtype.ext (mul_smul_comm c f.val g.val) }
  map_add' f g := LinearMap.ext fun h => Subtype.ext (add_mul f.val g.val h.val)
  map_smul' c f := LinearMap.ext fun g => Subtype.ext (smul_mul_assoc c f.val g.val)

def smaller (N : ℕ) (a b : ℤ) : Submodule ℂ (Window N a) :=
  (Window N b).comap (Window N a).subtype

theorem mul_operates {u : ℍ → Window N a} (hu : SectionOver (functions L) u) :
    Operates (functions L) (fun x => multiply N a b (u x)) :=
  fun {_} hv => section_bilinear (multiply N _ _) hu hv

def jetAt (N : ℕ) [NeZero N] (a : ℤ) (k : ℕ) (w : ℍ) : Module.Dual ℂ (Window N a) where
  toFun f := jet k f.val w
  map_add' f g := congrFun (jet_add (mem_functions.mp f.prop.1).mdifferentiable
    (mem_functions.mp g.prop.1).mdifferentiable k) w
  map_smul' c f := congrFun (jet_smul (mem_functions.mp f.prop.1).mdifferentiable c k) w

theorem Motion.jet_values (r : ι × β) (k : ℕ) (f : Window N a) :
    (fun x => jetAt N a k (M.p x r) f) ∈ functions L :=
  M.level r _ (jet_mem f.prop.1 k)

theorem Motion.jet_section (r : ι × β) (k : ℕ) (a : ℤ) :
    SectionOver (functions L) (fun x => jetAt N a k (M.p x r)) := by
  intro l
  let v := (Module.evalEquiv ℂ (Window N a)).symm l
  have e (x) : l (jetAt N a k (M.p x r)) = jetAt N a k (M.p x r) v :=
    (Module.apply_evalEquiv_symm_apply ..).symm
  simp only [e]
  exact M.jet_values r k v

abbrev Rows {κ : Type} (m : κ → ℕ) := (Σ r, Fin (m r)) → ℂ

def jetRows {κ : Type} (N : ℕ) [NeZero N] (a : ℤ) (m : κ → ℕ) (p : κ → ℍ) :
    Window N a →ₗ[ℂ] Rows m := LinearMap.pi fun r => jetAt N a r.2.val (p r.1)

theorem jetRows_eq_zero {κ : Type} {m : κ → ℕ} {p : κ → ℍ} {f : Window N a}
    (h : ∀ i, multiplier (p i) ≠ 0) :
    jetRows N a m p f = 0 ↔ ∀ i, Vanishes (p i) (m i) f.val := by
  have hf := (mem_functions.mp f.prop.1).mdifferentiable
  constructor
  · intro e i
    exact (vanish_jets (h i) hf).mpr fun k hk => congrFun e ⟨i,⟨k,hk⟩⟩
  intro he
  funext i
  exact (vanish_jets (h i.1) hf).mp (he i.1) _ i.2.isLt

theorem Motion.rows_operate (a : ℤ) (m : ι × β → ℕ) :
    Operates (functions L) (fun x => jetRows N a m (M.p x)) :=
  operates_of_constant fun f => section_pi fun r => M.jet_values r.1 r.2.val f

def Motion.constraints (a : ℤ) (m m' : ι × β → ℕ) (w x : ℍ) :
    Window N a →ₗ[ℂ] Rows m × Rows m' :=
  (jetRows N a m (M.p x)).prod (jetRows N a m' (M.p w))

theorem Motion.constraints_operate (a : ℤ) (m m' : ι × β → ℕ) (w : ℍ) :
    Operates (functions L) (M.constraints a m m' w) := by
  intro s hs
  have hm := (M.rows_operate a m hs).transfer (LinearMap.inl ℂ (Rows m) (Rows m'))
  have hn := hs.transfer ((LinearMap.inr ℂ (Rows m) (Rows m')).comp (jetRows N a m' (M.p w)))
  have e : (fun x => M.constraints a m m' w x (s x)) = fun x =>
      LinearMap.inl ℂ (Rows m) (Rows m') (jetRows N a m (M.p x) (s x)) +
      LinearMap.inr ℂ (Rows m) (Rows m') (jetRows N a m' (M.p w) (s x)) := by
    funext x
    simp [Motion.constraints]
  rw [e]
  exact hm.add hn

end
end HqqPT.Pic

end

-- Twists.Pic.Lift
section

/-! Clearing the finite poles with one factor per j-value gives
a bounded interpolation problem at every generic source point. -/
namespace HqqPT.Pic
open Curve Theta Modular Modular.HqqCM UpperHalfPlane LaurentSeries Finset SetLike
open scoped MatrixGroups LaurentSeries Classical

noncomputable section

variable {N : ℕ} [NeZero N] {a : ℤ} {F : Family N}

theorem window_of_expansions (hf : F ∈ forms N (MatMod N) 0)
    (h : ∀ Y : Sheet N, a ≤ (F Y).series.orderTop) : (F 1).toFun ∈ Window N a := by
  refine ⟨weak_of_mem_forms hf 1,fun γ => ?_⟩
  let B := (sheetSL N γ)⁻¹
  refine ⟨F B,fun z => ?_,h B⟩
  have e := mem_forms_zero.mp hf γ B.val z
  change F ((sheetSL N γ).val * B.val) (γ • z) = _ at e
  rwa [show (sheetSL N γ).val * B.val = 1 from Units.mul_inv _] at e

variable {ι β : Type} [Fintype ι] [Fintype β]

def rootFamily (N : ℕ) [NeZero N] (v : ι → ℂ) (s : Finset ι) : Family N :=
  fun _ => roots N v s

theorem rootFamily_mem (N : ℕ) [NeZero N] (v : ι → ℂ) (s : Finset ι) :
    rootFamily N v s ∈ forms N (MatMod N) 0 := fun γ _ z => roots_modular N v s γ z

variable {p : ι × β → ℍ} {v : ι → ℂ} {H : ι × β → Family N}

def cleared (p : ι × β → ℍ) (v : ι → ℂ) (c : ι × β → ℂ)
    (H : ι × β → Family N) (F : Family N) : Family N :=
  (∑ r, (c r * differential (jFunction N) (p r)) •
    (H r * rootFamily N v (univ.erase r.1))) - F * rootFamily N v univ

theorem form_zero_mul {G : Family N} (h : F ∈ forms N (MatMod N) 0)
    (k : G ∈ forms N (MatMod N) 0) : F*G ∈ forms N (MatMod N) 0 := by
  have he := mul_mem_graded h k
  rw [zero_add] at he
  exact he

theorem cleared_modular (hH : ∀ r, sourceMark N (p r) (H r))
    (hf : F ∈ forms N (MatMod N) 0) (v : ι → ℂ) (c : ι × β → ℂ) :
    cleared p v c H F ∈ forms N (MatMod N) 0 := by
  unfold cleared
  apply sub_mem _ (form_zero_mul hf (rootFamily_mem N v univ))
  exact sum_mem fun r _ => Submodule.smul_mem _ _
    (form_zero_mul (hH r).1 (rootFamily_mem N v (univ.erase r.1)))

theorem cleared_piece (h : Chart N p v) (r : ι × β) (A : Sheet N) (H : Family N) :
    ((H * rootFamily N v (univ.erase r.1)) A).series =
      polarSeries (p r) H A * (roots N v univ).series := by
  rw [polarSeries]
  have e : roots N v univ = line N (v r.1) * roots N v (univ.erase r.1) :=
    (mul_prod_erase _ _ (mem_univ _)).symm
  rw [Pi.mul_apply,map_mul,e,map_mul,rootFamily,h.base_value,← mul_assoc,
      show (line N (v r.1)).series = linearFactor N (v r.1) from rfl,
      div_mul_cancel₀ _ (linear_factor_ne N _)]

theorem cleared_series (h : Chart N p v) (c : ι × β → ℂ) (H : ι × β → Family N)
    (F : Family N) (A : Sheet N) :
    (cleared p v c H F A).series =
      (principalSum p c H - seriesOn F) A * (roots N v univ).series := by
  have mul (x y : ℂ⸨X⸩) (a : ℂ) : (a • x)*y = a • (x*y) := by
    rw [LaurentSeries.smul_eq_algebraMap_mul,LaurentSeries.smul_eq_algebraMap_mul,mul_assoc]
  simp only [cleared,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,map_sub,map_sum,
    QSeriesFunction.series_smul,principalSum,sub_mul,sum_mul,mul]
  simp_rw [cleared_piece h]
  rw [Pi.mul_apply,map_mul]
  rfl

theorem cleared_window (h : Chart N p v) {c : ι × β → ℂ}
    (hH : ∀ r, sourceMark N (p r) (H r)) (hf : F ∈ forms N (MatMod N) 0)
    (he : principalSum p c H - seriesOn F ∈ clean (Sheet N)) :
    (cleared p v c H F 1).toFun ∈ Window N (degreeBound N (univ : Finset ι)) := by
  refine window_of_expansions (cleared_modular hH hf v c) fun A => ?_
  rw [cleared_series h]
  exact le_orderTop_mul (he A) (roots_start N v univ).le (by rw [zero_add])

theorem cleared_value (h : Chart N p v) (c : ι × β → ℂ)
    (hH : ∀ r, sourceMark N (p r) (H r)) (F : Family N) (r : ι × β) :
    cleared p v c H F 1 (p r) =
      c r * differential (jFunction N) (p r) * polynomial v (univ.erase r.1) (p r) := by
  simp only [cleared,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,
    rootFamily,map_sum,map_sub,map_smul,map_mul,roots_apply,smul_eq_mul,h.zero,mul_zero,sub_zero]
  rw [sum_eq_single r]
  · rw [(hH r).one,one_mul]
  · intro t _ ht
    by_cases he : t.1 = r.1
    · rw [h.off (hH t) he ht,zero_mul,mul_zero]
    have eq : polynomial v (univ.erase t.1) (p r) = 0 :=
      polynomial_zero.mpr ⟨r.1,mem_erase.mpr ⟨Ne.symm he,mem_univ _⟩,h.base_value r⟩
    rw [eq,mul_zero,mul_zero]
  simp

theorem interpolate_poles (h : Chart N p v) (c : ι × β → ℂ)
    (ho : ∀ g : positive N, (∑ r, c r * g.val 1 (p r)) = 0) :
    ∃ e ∈ Window N (degreeBound N (univ : Finset ι)), ∀ r,
      e (p r) = c r * differential (jFunction N) (p r) *
        polynomial v (univ.erase r.1) (p r) := by
  obtain ⟨H,F,hH,hf,he⟩ := logarithm p c h.regular ho
  exact ⟨_,cleared_window h hH hf he,cleared_value h c hH F⟩

end
end HqqPT.Pic

end

-- Twists.Pic.Modulo
section

/-! Vanishing of a section modulo a constant subspace. A linear family
injective on the quotient at the base point detects this vanishing. -/

namespace HqqPT.Pic
open Module Finset UpperHalfPlane
open scoped Manifold

noncomputable section

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
variable {z : ℍ} {n m N : ℕ} {U : Submodule ℂ V} {B : Submodule ℂ W} {s t : ℍ → V}

def VanMod (U : Submodule ℂ V) (z : ℍ) (n : ℕ) (s : ℍ → V) : Prop :=
  ∀ l : Module.Dual ℂ V, (∀ v ∈ U, l v = 0) → Vanishes z n (fun x => l (s x))

theorem vanMod_zero (U : Submodule ℂ V) (z : ℍ) (s : ℍ → V) : VanMod U z 0 s :=
  fun _ _ => vanishes_nil ..

theorem VanMod.weaken (h : VanMod U z n s) (e : m ≤ n) : VanMod U z m s :=
  fun l k => (h l k).weaken e

theorem VanMod.add (h : VanMod U z n s) (g : VanMod U z n t) :
    VanMod U z n (fun x => s x + t x) := by
  intro l hl
  simp only [map_add]
  exact (h l hl).add (g l hl)

theorem vanishes_sum {ι : Type} (u : Finset ι) (f : ι → ℍ → ℂ)
    (h : ∀ i ∈ u, Vanishes z n (f i)) : Vanishes z n (∑ i ∈ u, f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => rw [sum_empty]; exact vanishes_zero ..
  | @insert i u hi ih =>
    rw [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

theorem projection (U : Submodule ℂ V) :
    ∃ P : V →ₗ[ℂ] V, (∀ v ∈ U, P v = 0) ∧ ∀ v, v - P v ∈ U := by
  obtain ⟨f,hf⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  refine ⟨LinearMap.id - U.subtype.comp f,fun v hv => ?_,fun v => ?_⟩
  · have h : f v = (⟨v,hv⟩ : U) := LinearMap.congr_fun hf ⟨v,hv⟩
    change v - (f v).val = 0
    rw [h,sub_self]
  change v - (v - (f v).val) ∈ U
  rw [sub_sub_cancel]
  exact (f v).property

theorem factor_modulo (L : V →ₗ[ℂ] W) (h : ∀ v, L v ∈ B → v ∈ U)
    {l : Module.Dual ℂ V} (hl : ∀ v ∈ U, l v = 0) :
    ∃ k : Module.Dual ℂ W, (∀ w ∈ B, k w = 0) ∧ ∀ v, k (L v) = l v := by
  let P := B.mkQ.comp L
  obtain ⟨f,hf⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  obtain ⟨g,hg⟩ := P.range.subtype.exists_leftInverse_of_injective P.range.ker_subtype
  refine ⟨l.comp (f.comp (g.comp B.mkQ)),fun w hw => ?_,fun v => ?_⟩
  · change l (f (g (B.mkQ w))) = _
    rw [show B.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero B).mpr hw,map_zero,map_zero,map_zero]
  have hv : g (P v) = P.rangeRestrict v := LinearMap.congr_fun hg (P.rangeRestrict v)
  change l (f (g (P v))) = _
  rw [hv,← sub_eq_zero,← map_sub]
  apply hl
  apply h
  have he : P (f (P.rangeRestrict v)) = P v :=
    congrArg Subtype.val (LinearMap.congr_fun hf (P.rangeRestrict v))
  exact (Submodule.Quotient.mk_eq_zero B).mp
    (show P (f (P.rangeRestrict v) - v) = 0 by rw [map_sub,he,sub_self])

variable [NeZero N] [FiniteDimensional ℂ V]

theorem VanMod.pair (h : VanMod U z n s) (hs : SectionOver (functions N) s)
    (l : ℍ → Module.Dual ℂ V)
    (hr : ∀ v, (fun x => l x v) ∈ functions N)
    (hl : ∀ x v, v ∈ U → l x v = 0) (hm : ∀ v, Vanishes z m (fun x => l x v)) :
    Vanishes z (n+m) (fun x => l x (s x)) := by
  obtain ⟨P,hP,hP'⟩ := projection U
  let b := finBasis ℂ V
  let a := fun i x => b.coord i (P (s x))
  have eq : (fun x => l x (s x)) = ∑ i, fun x => a i x * l x (b i) := by
    funext x
    have e : l x (s x) = l x (P (s x)) :=
      sub_eq_zero.mp (by rw [← map_sub]; exact hl x _ (hP' _))
    rw [e,Finset.sum_apply]
    have aux := congrArg (l x) (b.sum_repr (P (s x)))
    simpa only [a,Basis.coord_apply,map_sum,map_smul,smul_eq_mul] using aux.symm
  rw [eq]
  refine vanishes_sum _ _ fun i _ => ?_
  have hi : Vanishes z n (a i) := h ((b.coord i).comp P) (fun v hv => by
    rw [LinearMap.comp_apply,hP v hv,map_zero])
  exact hi.mul (hm (b i)) (mem_functions.mp (hs ((b.coord i).comp P))).mdifferentiable
    (mem_functions.mp (hr (b i))).mdifferentiable

variable {A : ℍ → V →ₗ[ℂ] W}

theorem VanMod.transport (h : VanMod U z n s) (hs : SectionOver (functions N) s)
    (ha : Operates (functions N) A) (hu : ∀ x v, v ∈ U → A x v ∈ B) :
    VanMod B z n (fun x => A x (s x)) := by
  intro l hl
  exact h.pair (m := 0) hs (fun x => l.comp (A x))
    (fun v => ha (section_const v) l) (fun x v hv => hl _ (hu x v hv))
    (fun _ => vanishes_nil ..)

theorem VanMod.reflect (ha : Operates (functions N) A)
    (hu : ∀ x v, v ∈ U → A x v ∈ B) (hi : ∀ v, A z v ∈ B → v ∈ U)
    (hs : SectionOver (functions N) s)
    (h : VanMod B z n (fun x => A x (s x))) : VanMod U z n s := by
  induction n with
  | zero => exact vanMod_zero U z s
  | succ n ih =>
    have hpre := ih (h.weaken (Nat.le_succ _))
    intro l hl
    obtain ⟨k,hk,e⟩ := factor_modulo (A z) hi hl
    let b := fun x => l - k.comp (A x)
    have hr (v : V) : (fun x => b x v) ∈ functions N :=
      (functions N).sub_mem ((functions N).algebraMap_mem (l v)) (ha (section_const v) k)
    have hb (v : V) : Vanishes z 1 (fun x => b x v) :=
      (vanishes_one (mem_functions.mp (hr v)).mdifferentiable).mpr (sub_eq_zero.mpr (e v).symm)
    have hv := hpre.pair hs b hr (fun x v hv =>
      sub_eq_zero.mpr ((hl v hv).trans (hk _ (hu x v hv)).symm)) hb
    have eq : (fun x => l (s x)) =
        (fun x => b x (s x)) + (fun x => k (A x (s x))) := by
      funext x
      exact (sub_add_cancel _ _).symm
    rw [eq]
    exact hv.add (h k hk)

end
end HqqPT.Pic

end

-- Twists.Pic.Pivot
section

/-!
Elimination with scalar functions. No inverses of functions and no
specialization of a matrix over a fraction field are needed. The
annihilated constant vectors increase strictly at each pivot.
-/

namespace HqqPT.Pic
open Module

noncomputable section

variable {X V W : Type} {R : Subalgebra ℂ (X → ℂ)}
variable [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

def DomainValues (R : Subalgebra ℂ (X → ℂ)) : Prop :=
  ∀ {a b : X → ℂ}, a ∈ R → b ∈ R → a ≠ 0 → b ≠ 0 → a*b ≠ 0

def nullspace (A : X → V →ₗ[ℂ] W) : Submodule ℂ V :=
  { carrier := {v | ∀ x, A x v = 0}
    zero_mem' := fun _ => map_zero _, add_mem' := fun hu hv x => by rw [map_add,hu x,hv x,add_zero]
    smul_mem' := fun c _ hv x => by rw [map_smul,hv x,smul_zero] }

def eliminate (l : Module.Dual ℂ W) (u : W) : W →ₗ[ℂ] W :=
  l u • LinearMap.id - l.smulRight u

theorem eliminate_apply (l : Module.Dual ℂ W) (u w : W) :
    eliminate l u w = l u • w - l w • u := rfl

theorem eliminate_operates {u : X → W} (h : SectionOver R u) (l : Module.Dual ℂ W) :
    Operates R (fun x => eliminate l (u x)) := by
  intro t ht
  exact (ht.smul (h l)).sub (h.smul (ht l))

variable {A : X → V →ₗ[ℂ] W}

theorem nullspace_lt (A : X → V →ₗ[ℂ] W) {x : X} {v : V} (hv : A x v ≠ 0)
    (l : Module.Dual ℂ W) : nullspace A <
      nullspace (fun z => (eliminate l (A z v)).comp (A z)) := by
  constructor
  · intro u hu z
    change eliminate l (A z v) (A z u) = _
    rw [hu z,map_zero]
  intro hle
  have h : v ∈ nullspace (fun z => (eliminate l (A z v)).comp (A z)) :=
    fun z => sub_self _
  exact hv (hle h x)

def regularInverse (A : X → V →ₗ[ℂ] W) (R : Subalgebra ℂ (X → ℂ)) : Prop :=
  ∃ (d : X → ℂ) (T : X → W →ₗ[ℂ] V),
    d ∈ R ∧ d ≠ 0 ∧ Operates R T ∧ ∀ x v, A x (T x (A x v)) = d x • A x v

theorem return_pivot {A : V →ₗ[ℂ] W} (v : V) (l : Module.Dual ℂ W)
    (d : ℂ) (B : W →ₗ[ℂ] V)
    (h : ∀ y, eliminate l (A v) (A (B (eliminate l (A v) (A y)))) =
              d • eliminate l (A v) (A y)) (y : V) :
    A (l (A v) • B (eliminate l (A v) (A y)) +
      (d * l (A y) - l (A (B (eliminate l (A v) (A y))))) • v) =
       (l (A v) * d) • A y := by
  let b := B (eliminate l (A v) (A y))
  have e : l (A v) • A b - l (A b) • A v =
      d • (l (A v) • A y - l (A y) • A v) := h y
  rw [smul_sub,smul_smul,smul_smul,mul_comm d (l (A v))] at e
  change A (l (A v) • b + (d*l (A y)-l (A b)) • v) = _
  rw [map_add,map_smul,map_smul,sub_smul,sub_eq_iff_eq_add.mp e]
  abel

theorem regularInverse.lift (hd : DomainValues R) (ha : Operates R A)
    (v : V) (l : Module.Dual ℂ W) (hp : (fun z => l (A z v)) ≠ 0)
    (hh : regularInverse (fun z => (eliminate l (A z v)).comp (A z)) R) :
    regularInverse A R := by
  obtain ⟨d,B,hdm,hdn,hb,h⟩ := hh
  let p := fun z => l (A z v)
  let C := fun z => (B z).comp (eliminate l (A z v))
  let T : X → W →ₗ[ℂ] V := fun z =>
    p z • C z + (d z • l - l.comp ((A z).comp (C z))).smulRight v
  have hu : SectionOver R (fun z => A z v) := ha (section_const v)
  refine ⟨p*d,T,R.mul_mem (hu l) hdm,hd (hu l) hdm hp hdn,?_,fun x y => ?_⟩
  · intro s hs
    have hc : SectionOver R (fun z => C z (s z)) := hb (eliminate_operates hu l hs)
    exact (hc.smul (hu l)).add ((section_const v).smul
      (R.sub_mem (R.mul_mem hdm (hs l)) (ha hc l)))
  exact return_pivot v l (d x) (B x) (h x) y

variable [FiniteDimensional ℂ V] [Nonempty X]

theorem inverse_exists (hd : DomainValues R) (ha : Operates R A) :
    regularInverse A R := by
  suffices good : ∀ n : ℕ, ∀ A : X → V →ₗ[ℂ] W, Operates R A →
      finrank ℂ V ≤ finrank ℂ (nullspace A) + n → regularInverse A R from
    good (finrank ℂ V) A ha (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A ha hb
    by_cases h0 : ∀ x v, A x v = 0
    · exact ⟨1,fun _ => 0,R.one_mem,one_ne_zero,fun {_} _ => section_const (0:V),fun x v => by simp [h0]⟩
    push Not at h0
    obtain ⟨x,v,hv⟩ := h0
    obtain ⟨l,hl,-⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
      (show A x v ∉ (⊥ : Submodule ℂ W) from hv) inferInstance
    let B := fun z => (eliminate l (A z v)).comp (A z)
    have hlt : finrank ℂ (nullspace A) < finrank ℂ (nullspace B) :=
      Submodule.finrank_lt_finrank_of_lt (nullspace_lt A hv l)
    have hm := (nullspace B).finrank_le
    have hp : (fun z => l (A z v)) ≠ 0 := fun he => hl (congrFun he x)
    refine regularInverse.lift hd ha v l hp (ih (n-1) (by omega) B ?_ (by omega))
    intro s hs
    exact eliminate_operates (ha (section_const v)) l (ha hs)

theorem inverse_alternative (hd : DomainValues R) (ha : Operates R A) :
    (∃ s : X → V, SectionOver R s ∧ s ≠ 0 ∧ ∀ z, A z (s z) = 0) ∨
    (∃ (d : X → ℂ) (T : X → W →ₗ[ℂ] V), d ∈ R ∧ d ≠ 0 ∧
      Operates R T ∧ ∀ z v, T z (A z v) = d z • v) := by
  obtain ⟨d,T,h,hne,ht,he⟩ := inverse_exists hd ha
  by_cases H : ∀ z v, T z (A z v) = d z • v
  · exact Or.inr ⟨d,T,h,hne,ht,H⟩
  push Not at H
  obtain ⟨z,v,hv⟩ := H
  exact Or.inl ⟨fun x => T x (A x v) - d x • v,
    (ht (ha (section_const v))).sub ((section_const v).smul h),
    fun eq => hv (sub_eq_zero.mp (congrFun eq z)),fun x => by
      rw [map_sub,map_smul,he,sub_self]⟩

end
end HqqPT.Pic

end

-- Twists.Pic.Deform
section

/-! An algebraic deformation criterion. Successive corrections only
need to agree modulo the prescribed subspace to finite order. -/

namespace HqqPT.Pic
open Module UpperHalfPlane Curve
open scoped Manifold

noncomputable section

variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
variable {N : ℕ} [NeZero N] {A : ℍ → V →ₗ[ℂ] W} {z : ℍ} {n : ℕ}
variable {U : Submodule ℂ V} {s q : ℍ → V} {t c : ℍ → ℂ}

def Admissible (N : ℕ) (A : ℍ → V →ₗ[ℂ] W) (s : ℍ → V) : Prop :=
  SectionOver (functions N) s ∧ ∀ x, A x (s x) = 0

def Adjusts (U : Submodule ℂ V) (z : ℍ) (n : ℕ) (s q : ℍ → V) (c : ℍ → ℂ) : Prop :=
  ∀ l : Module.Dual ℂ V, (∀ v ∈ U, l v = 0) →
    Vanishes z n ((fun x => l (q x)) - c * delta (fun x => l (s x)))

def Corrects (N : ℕ) (A : ℍ → V →ₗ[ℂ] W) (U : Submodule ℂ V) (z : ℍ) : Prop :=
  ∀ {n : ℕ} {s : ℍ → V}, Admissible N A s → VanMod U z n s →
    ∃ (q : ℍ → V) (c : ℍ → ℂ), Admissible N A q ∧
      c ∈ functions N ∧ c z ≠ 0 ∧ Adjusts U z n s q c

def correction (n : ℕ) (t c : ℍ → ℂ) (s q : ℍ → V) (x : ℍ) : V :=
  ((n:ℂ) * delta t x * c x) • s x - t x • q x

theorem Admissible.correction (hs : Admissible N A s) (hq : Admissible N A q)
    (ht : t ∈ functions N) (hc : c ∈ functions N) (n : ℕ) :
    Admissible N A (Pic.correction n t c s q) := by
  refine ⟨(hs.1.smul ((functions N).mul_mem ((functions N).mul_mem
    ((functions N).algebraMap_mem (n:ℂ)) (delta_mem ht)) hc)).sub (hq.1.smul ht),fun x => ?_⟩
  rw [Pic.correction,map_sub,map_smul,map_smul,hs.2,hq.2,smul_zero,smul_zero,sub_zero]

theorem correction_ne (hn : 0 < n) (htz : t z = 0) (hd : delta t z ≠ 0)
    (hc : c z ≠ 0) (hs : s z ≠ 0) (q : ℍ → V) : correction n t c s q z ≠ 0 := by
  rw [correction,htz,zero_smul,sub_zero]
  exact smul_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') hd) hc) hs

theorem correction_step (hz : multiplier z ≠ 0) (ht : t ∈ functions N) (htz : t z = 0)
    (hs : SectionOver (functions N) s) (hq : SectionOver (functions N) q)
    (hc : c ∈ functions N) (hv : VanMod U z n s)
    (he : Adjusts U z n s q c) :
    VanMod U z (n+1) (correction n t c s q) := by
  intro l hl
  let f := fun x => l (s x)
  let g := fun x => l (q x)
  have hf : MDiff f := (mem_functions.mp (hs l)).mdifferentiable
  have hg : MDiff g := (mem_functions.mp (hq l)).mdifferentiable
  have hm := (mem_functions.mp ht).mdifferentiable
  have hc' := (mem_functions.mp hc).mdifferentiable
  have eq : (fun x => l (correction n t c s q x)) =
      c * improve n t f - (g - c * delta f) * t := by
    funext x
    simp only [correction,map_sub,map_smul,smul_eq_mul,Pi.sub_apply,Pi.mul_apply,
      improve,Pi.smul_apply,f,g]
    ring
  have md : MDiff (improve n t f) := (MDifferentiable.const_smul (n:ℂ)
    ((delta_md hm).mul hf)).sub (hm.mul (delta_md hf))
  rw [eq]
  exact ((improve_vanishes hz hm htz hf (hv l hl)).scale md hc').sub
    ((he l hl).mul ((vanishes_one hm).mpr htz) (hg.sub (hc'.mul (delta_md hf))) hm)

theorem arbitrary_order (hz : multiplier z ≠ 0) (ht : t ∈ functions N)
    (htz : t z = 0) (hd : delta t z ≠ 0)
    (hi : ∃ s : ℍ → V, Admissible N A s ∧ s z ≠ 0 ∧ s z ∈ U)
    (hc : Corrects N A U z) (n : ℕ) :
    ∃ s : ℍ → V, Admissible N A s ∧ s z ≠ 0 ∧ VanMod U z (n+1) s := by
  induction n with
  | zero =>
    obtain ⟨s,hs,hsz,hu⟩ := hi
    exact ⟨s,hs,hsz,fun l hl =>
      (vanishes_one (mem_functions.mp (hs.1 l)).mdifferentiable).mpr (hl _ hu)⟩
  | succ n ih =>
    obtain ⟨s,hs,hsz,hv⟩ := ih
    obtain ⟨q,c,hq,hcm,hcz,he⟩ := hc hs hv
    exact ⟨_, hs.correction hq ht hcm (n+1),
      correction_ne (Nat.succ_pos n) htz hd hcz hsz q,
      correction_step hz ht htz hs.1 hq.1 hcm hv he⟩

def joined (A : ℍ → V →ₗ[ℂ] W) (U : Submodule ℂ V) (x : ℍ) :
    V →ₗ[ℂ] W × (V ⧸ U) := (A x).prod U.mkQ

theorem joined_operates (ha : Operates (functions N) A) (U : Submodule ℂ V) :
    Operates (functions N) (joined A U) := by
  intro s hs
  have h := (ha hs).transfer (LinearMap.inl ℂ W (V ⧸ U))
  have g := hs.transfer ((LinearMap.inr ℂ W (V ⧸ U)).comp U.mkQ)
  have e : (fun x => joined A U x (s x)) =
      fun x => LinearMap.inl ℂ W (V ⧸ U) (A x (s x)) +
        LinearMap.inr ℂ W (V ⧸ U) (U.mkQ (s x)) := by
    funext x
    simp [joined]
  rw [e]
  exact h.add g

variable [FiniteDimensional ℂ V]

theorem exact_section (ha : Operates (functions N) A)
    (h : ∀ n : ℕ, ∃ s : ℍ → V, Admissible N A s ∧ s z ≠ 0 ∧ VanMod U z (n+1) s) :
    ∃ s : ℍ → V, Admissible N A s ∧ s ≠ 0 ∧ ∀ x, s x ∈ U := by
  have hd : DomainValues (functions N) := fun ha hb => functions_no_zero ha hb
  rcases inverse_alternative hd (joined_operates ha U) with
    ⟨s,hs,hne,e⟩ | ⟨d,T,hdm,hdn,ht,he⟩
  · refine ⟨s,⟨hs,fun x => congrArg Prod.fst (e x)⟩,hne,fun x => ?_⟩
    exact (Submodule.Quotient.mk_eq_zero U).mp (congrArg Prod.snd (e x))
  have hd' := (mem_functions.mp hdm).mdifferentiable
  obtain ⟨s,hs,hsz,hv⟩ := h (ord d z)
  obtain ⟨l,hl,-⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show s z ∉ (⊥ : Submodule ℂ V) from hsz) inferInstance
  let L := (LinearMap.inr ℂ W (V ⧸ U)).comp U.mkQ
  let k := fun x => l.comp ((T x).comp L)
  have hk (x : ℍ) (v : V) (hvu : v ∈ U) : k x v = 0 := by
    have h0 : U.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hvu
    change l (T x (LinearMap.inr ℂ W (V ⧸ U) (U.mkQ v))) = 0
    rw [h0,map_zero,map_zero,map_zero]
  have e : (fun x => k x (s x)) = d * fun x => l (s x) := by
    funext x
    have ea : L (s x) = joined A U x (s x) := by simp [L,joined,hs.2 x]
    change l (T x (L (s x))) = d x * l (s x)
    rw [ea,he,map_smul,smul_eq_mul]
  have hv' := hv.pair (m := 0) hs.1 k (fun v => ht (section_const (L v)) l)
    hk (fun v => vanishes_nil ..)
  rw [e,Vanishes,order_congr_unit hd' (mem_functions.mp (hs.1 l)).mdifferentiable hl] at hv'
  have he' : (ord d z : ℕ∞) = orderAt d z := ENat.natCast_toNat (order_finite hd' hdn z)
  rw [← he'] at hv'
  exact False.elim ((Nat.not_succ_le_self _) (Nat.cast_le.mp hv'))

theorem deform (ha : Operates (functions N) A)
    (hz : multiplier z ≠ 0) (ht : t ∈ functions N) (htz : t z = 0) (hd : delta t z ≠ 0)
    (hi : ∃ s : ℍ → V, Admissible N A s ∧ s z ≠ 0 ∧ s z ∈ U)
    (hc : Corrects N A U z) :
    ∃ s : ℍ → V, Admissible N A s ∧ s ≠ 0 ∧ ∀ x, s x ∈ U :=
  exact_section ha (arbitrary_order hz ht htz hd hi hc)

end
end HqqPT.Pic

end

-- Twists.Pic.Connection
section

/-! Differentiation commutes with all the constant functionals on sections.
The expression needed for a connection may be specified after an
injective change of pole bounds, e.g. multiplication by a moving j-fibre. -/

namespace HqqPT.Pic
open Module UpperHalfPlane
open scoped Manifold

noncomputable section

variable {V W Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable [AddCommGroup Y] [Module ℂ Y]
variable {N : ℕ} [NeZero N] {A : ℍ → V →ₗ[ℂ] W} {z : ℍ}
variable {U : Submodule ℂ V} {B : Submodule ℂ Y} {s d : ℍ → V}

def Tangent (s d : ℍ → V) : Prop :=
  ∀ l : Module.Dual ℂ V, delta (fun x => l (s x)) = fun x => l (d x)

def interpret (hs : SectionOver (functions N) s) :
    Module.Dual ℂ V →ₗ[ℂ] functions N where
  toFun l := ⟨_,hs l⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def valueMap (N : ℕ) (x : ℍ) : functions N →ₗ[ℂ] ℂ :=
  (LinearMap.proj x).comp (functions N).toSubmodule.subtype

variable [FiniteDimensional ℂ V]

theorem tangent_exists (hs : SectionOver (functions N) s) :
    ∃ d : ℍ → V, SectionOver (functions N) d ∧ Tangent s d := by
  let D := (derivation N).comp (interpret hs)
  let u := fun x => (valueMap N x).comp D
  let d := fun x => (Module.evalEquiv ℂ V).symm (u x)
  have h (l : Module.Dual ℂ V) (x : ℍ) : l (d x) = (D l).val x :=
    Module.apply_evalEquiv_symm_apply ℂ V l (u x)
  refine ⟨d,fun l => ?_,fun l => ?_⟩
  · simp only [h]
    exact (D l).prop
  exact funext fun x => (h l x).symm

theorem Tangent.compose (h : Tangent s d) (L : V →ₗ[ℂ] W) :
    Tangent (fun x => L (s x)) (fun x => L (d x)) := fun l => h (l.comp L)

theorem Tangent.evaluation {r k : ℍ → Module.Dual ℂ V}
    (hs : SectionOver (functions N) s) (hr : SectionOver (functions N) r)
    (h : Tangent s d) (g : Tangent r k) :
    delta (fun x => r x (s x)) = fun x => k x (s x) + r x (d x) := by
  let b := finBasis ℂ V
  let a := fun i x => b.coord i (s x)
  let f := fun i x => r x (b i)
  have ha (i) : a i ∈ functions N := hs (b.coord i)
  have hf (i) : f i ∈ functions N := hr (Module.Dual.eval ℂ V (b i))
  have da (i) : delta (a i) = fun x => b.coord i (d x) := h _
  have df (i) : delta (f i) = fun x => k x (b i) := g (Module.Dual.eval ℂ V (b i))
  have e (l : Module.Dual ℂ V) (v : V) :
      l v = ∑ i, b.coord i v * l (b i) := by
    simpa only [Basis.coord_apply,map_sum,map_smul,smul_eq_mul] using
      (congrArg l (b.sum_repr v)).symm
  let q := fun i => (⟨a i * f i,mul_mem (ha i) (hf i)⟩ : functions N)
  have ee : (fun x => r x (s x)) = (∑ i, q i).val := by
    funext x
    rw [e]
    change _ = (valueMap N x) (∑ i, q i)
    rw [map_sum]
    rfl
  rw [ee]
  funext x
  change valueMap N x (derivation N (∑ i, q i)) = _
  rw [map_sum,map_sum,e (k x),e (r x),← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change delta (a i * f i) x = _
  rw [delta_mul (mem_functions.mp (ha i)).mdifferentiable
    (mem_functions.mp (hf i)).mdifferentiable,da,df,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,add_comm]

theorem adjusts_of_clearing {q : ℍ → V} {c : ℍ → ℂ} {n : ℕ}
    (M E : ℍ → V →ₗ[ℂ] Y)
    (hm : Operates (functions N) M) (he : Operates (functions N) E)
    (hm0 : ∀ x v, v ∈ U → M x v ∈ B) (he0 : ∀ x v, v ∈ U → E x v ∈ B)
    (hi : ∀ v, M z v ∈ B → v ∈ U)
    (hs : SectionOver (functions N) s) (hd : SectionOver (functions N) d) (ht : Tangent s d)
    (hq : SectionOver (functions N) q) (hc : c ∈ functions N)
    (hv : VanMod U z n s) (eq : ∀ x, M x (q x - c x • d x) = E x (s x)) :
    Adjusts U z n s q c := by
  have e : VanMod B z n (fun x => M x (q x - c x • d x)) := by
    simp only [eq]
    exact hv.transport hs he he0
  have v := VanMod.reflect hm hm0 hi (hq.sub (hd.smul hc)) e
  intro l hl
  have ev : (fun x => l (q x)) - c * delta (fun x => l (s x)) =
      fun x => l (q x - c x • d x) := by
    rw [ht l]
    funext x
    simp only [Pi.sub_apply,Pi.mul_apply,map_sub,map_smul,smul_eq_mul]
  rw [ev]
  exact v l hl

end
end HqqPT.Pic

end

-- Twists.Pic.Solve
section

/-! Lifting the interpolation problem from generic points to a family
with a common denominator in the ring of the parameter curve. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Theta Filter Topology Finset Module
open scoped MatrixGroups Manifold Classical

noncomputable section

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {N L : ℕ} [NeZero N] [NeZero L]

theorem section_equal {s t : ℍ → V}
    (hs : SectionOver (functions L) s) (ht : SectionOver (functions L) t)
    (he : ∀ᶠ x in codiscrete ℍ, s x = t x) : s = t := by
  funext x
  by_contra h
  obtain ⟨l,hl,-⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show s x - t x ∉ (⊥ : Submodule ℂ V) from sub_ne_zero.mpr h) inferInstance
  have e : (fun x => l (s x)) = (fun x => l (t x)) :=
    typical_eq (mem_functions.mp (hs l)).mdifferentiable
      (mem_functions.mp (ht l)).mdifferentiable (he.mono fun _ h => congrArg l h)
  exact hl (by rw [map_sub]; exact sub_eq_zero.mpr (congrFun e x))

theorem admissible_typical {s : ℍ → V} {A : ℍ → V →ₗ[ℂ] W}
    (hA : Operates (functions L) A) (hs : SectionOver (functions L) s)
    (he : ∀ᶠ x in codiscrete ℍ, A x (s x) = 0) : Admissible L A s :=
  ⟨hs,congrFun (section_equal (hA hs) (section_const (0:W)) he)⟩

theorem solve_system [FiniteDimensional ℂ V] {A : ℍ → V →ₗ[ℂ] W} {b : ℍ → W}
    (hA : Operates (functions L) A) (hb : SectionOver (functions L) b)
    (h : ∀ᶠ x in codiscrete ℍ, ∃ v, A x v = b x) :
    ∃ (c : ℍ → ℂ) (s : ℍ → V), c ∈ functions L ∧ c ≠ 0 ∧
      SectionOver (functions L) s ∧ ∀ x, A x (s x) = c x • b x := by
  have hd : DomainValues (functions L) := fun hu hv => functions_no_zero hu hv
  obtain ⟨c,T,hc,hcn,ht,e⟩ := inverse_exists hd hA
  refine ⟨c,_,hc,hcn,ht hb,congrFun (section_equal (hA (ht hb)) (hb.smul hc) ?_)⟩
  filter_upwards [h] with x hx
  obtain ⟨v,hv⟩ := hx
  rw [← hv,e]

variable {ι β : Type} [Fintype ι] [Fintype β]
variable (M : Motion N L ι β) (m : ι × β → ℕ)

def Motion.speed (x : ℍ) (i : ι) := delta (fun z => M.v z i) x

def Motion.ObstructionFree : Prop :=
  ∀ x, ∃ c : ι × β → ℂ, (∀ g : positive N, (∑ r, c r * g.val 1 (M.p x r)) = 0) ∧
    ∀ r, c r * differential (jFunction N) (M.p x r) = (m r:ℂ) * M.speed x r.1

def Motion.data (x : ℍ) (r : ι × β) : ℂ :=
  (m r:ℂ) * M.speed x r.1 * polynomial (M.v x) (univ.erase r.1) (M.p x r)

def Motion.sampleAt (x : ℍ) : Window N (depth N ι) →ₗ[ℂ] (ι × β → ℂ) :=
  LinearMap.pi fun r => atPoint _ (M.p x r)

theorem Motion.sample_operates : Operates (functions L) M.sampleAt :=
  operates_of_constant fun f => section_pi fun r => M.level r _ f.prop.1

theorem Motion.data_section : SectionOver (functions L) (M.data m) :=
  section_pi fun r => (functions L).mul_mem ((functions L).mul_mem
    ((functions L).algebraMap_mem (m r : ℂ)) (delta_mem (M.all_v r.1)))
    (M.polynomial_at (univ.erase r.1) r)

theorem Motion.solve (h : M.ObstructionFree m) :
    ∃ (c : ℍ → ℂ) (E : ℍ → Window N (depth N ι)), c ∈ functions L ∧ c ≠ 0 ∧
      SectionOver (functions L) E ∧ ∀ x r, (E x).val (M.p x r) = c x * M.data m x r := by
  have he : ∀ᶠ x in codiscrete ℍ, ∃ v, M.sampleAt x v = M.data m x := by
    filter_upwards [M.regular] with x hx
    obtain ⟨b,hb,e⟩ := h x
    obtain ⟨F,hF,hv⟩ := interpolate_poles hx b hb
    refine ⟨⟨F,hF⟩,funext fun r => ?_⟩
    change F (M.p x r) = _
    rw [hv,e]
    rfl
  obtain ⟨c,E,hc,hcn,hE,e⟩ := solve_system M.sample_operates (M.data_section m) he
  exact ⟨c,E,hc,hcn,hE,fun x => congrFun (e x)⟩

variable {a : ℤ} {m' : ι × β → ℕ} {w x : ℍ}

def Conditions (m m' : ι × β → ℕ) (w x : ℍ) (f : ℍ → ℂ) : Prop :=
  (∀ r, Vanishes (M.p x r) (m r) f) ∧ (∀ r, Vanishes (M.p w r) (m' r) f)

theorem constraints_iff (hx : Chart N (M.p x) (M.v x)) (hw : Chart N (M.p w) (M.v w))
    (f : Window N a) :
    M.constraints a m m' w x f = 0 ↔ Conditions M m m' w x f.val := by
  change (jetRows N a m (M.p x) f, jetRows N a m' (M.p w) f) = (0,0) ↔ _
  rw [Prod.mk.injEq,jetRows_eq_zero (fun r => ordinary (hx.reg r)),
    jetRows_eq_zero (fun r => ordinary (hw.reg r))]
  rfl

theorem Motion.admissible (hw : Chart N (M.p w) (M.v w)) {s : ℍ → Window N a}
    (hs : SectionOver (functions L) s)
    (h : ∀ᶠ x in codiscrete ℍ, Conditions M m m' w x (s x).val) :
    Admissible L (M.constraints a m m' w) s := by
  apply admissible_typical (M.constraints_operate a m m' w) hs
  filter_upwards [h,M.regular] with x hx hreg
  exact (constraints_iff M m hreg hw _).mpr hx

end
end HqqPT.Pic

end

-- Twists.Pic.MovingJets
section

/-! The differentiated jet conditions on each moving graph. They
imply one extra zero for the numerator of the connection. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Filter Topology Finset Module
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {ι β : Type} [Fintype ι] [Fintype β] {N L : ℕ} [NeZero N] [NeZero L]
variable {M : Motion N L ι β} {m m' : ι × β → ℕ} {w x : ℍ} {a : ℤ}
variable {s d : ℍ → Window N a}

theorem moving_derivative (hs : Admissible L (M.constraints a m m' w) s)
    (hd : Tangent s d) (r : ι × β) {k : ℕ} (hk : k < m r) (x : ℍ) :
    delta jInvariant (M.p x r) * jet k (d x).val (M.p x r) +
      M.speed x r.1 * jet (k+1) (s x).val (M.p x r) = 0 := by
  let F := fun z => jetAt N a k (M.p z r)
  have hr : SectionOver (functions L) F := M.jet_section r k a
  obtain ⟨G,-,hG⟩ := tangent_exists hr
  have e : (fun z => F z (s z)) = fun _ => (0:ℂ) :=
    funext fun z => congrFun (congrArg Prod.fst (hs.2 z)) ⟨r,⟨k,hk⟩⟩
  have p := hd.evaluation hs.1 hr hG
  rw [e,delta_const] at p
  have p0 : G x (s x) + jet k (d x).val (M.p x r) = 0 := (congrFun p x).symm
  have hmd := jet_md (mem_functions.mp (s x).prop.1).mdifferentiable k
  have ec := delta_cross (M.md r) hmd mdifferentiable_jInvariant x
  have eJ : jInvariant ∘ (fun z => M.p z r) = fun z => M.v z r.1 :=
    funext fun z => M.base_value z r
  have ed : delta (jet k (s x).val ∘ (fun z => M.p z r)) x = G x (s x) :=
    congrFun (hG (Module.Dual.eval ℂ (Window N a) (s x))) x
  rw [ed,eJ,← jet_delta] at ec
  unfold Motion.speed
  linear_combination delta jInvariant (M.p x r) * p0 - ec

theorem moving_lower (hs : Admissible L (M.constraints a m m' w) s)
    (hd : Tangent s d) (hx : Chart N (M.p x) (M.v x)) (r : ι × β)
    {n : ℕ} (hn : m r = n+1) : Vanishes (M.p x r) n (d x).val := by
  rw [vanish_jets (ordinary (hx.reg r)) (mem_functions.mp (d x).prop.1).mdifferentiable]
  intro k hk
  have e := moving_derivative hs hd r (k := k) (by omega) x
  have eq : jet (k+1) (s x).val (M.p x r) = 0 :=
    congrFun (congrArg Prod.fst (hs.2 x)) ⟨r,⟨k+1,by omega⟩⟩
  rw [eq,mul_zero,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (hx.reg r)

theorem initial_lower (hs : Admissible L (M.constraints a m m' w) s)
    (hd : Tangent s d) (hw : Chart N (M.p w) (M.v w))
    (x : ℍ) (r : ι × β) : Vanishes (M.p w r) (m' r) (d x).val := by
  rw [vanish_jets (ordinary (hw.reg r)) (mem_functions.mp (d x).prop.1).mdifferentiable]
  intro k hk
  let l := jetAt N a k (M.p w r)
  have e : (fun y => l (s y)) = fun _ => (0:ℂ) :=
    funext fun y => congrFun (congrArg Prod.snd (hs.2 y)) ⟨r,⟨k,hk⟩⟩
  have h := hd l
  rw [e,delta_const] at h
  exact (congrFun h x).symm

def raised (M : Motion N L ι β) (E : ℍ → Window N (depth N ι))
    (c : ℍ → ℂ) (s d : ℍ → Window N a) (x : ℍ) : ℍ → ℂ :=
  polynomial (M.v x) univ * (c x • (d x).val) + (E x).val * (s x).val

variable {E : ℍ → Window N (depth N ι)} {c : ℍ → ℂ}

theorem raised_mem (M : Motion N L ι β) (E : ℍ → Window N (depth N ι))
    (c : ℍ → ℂ) (s d : ℍ → Window N a) (x : ℍ) :
    raised M E c s d x ∈ Window N (depth N ι + a) := by
  exact add_mem (window_mul (M.denominator x).prop
    (Submodule.smul_mem _ (c x) (d x).prop)) (window_mul (E x).prop (s x).prop)

theorem raised_initial (hs : Admissible L (M.constraints a m m' w) s)
    (hd : Tangent s d) (hw : Chart N (M.p w) (M.v w))
    (E : ℍ → Window N (depth N ι)) (c : ℍ → ℂ) (x : ℍ) (r : ι × β) :
    Vanishes (M.p w r) (m' r) (raised M E c s d x) := by
  have hf := (mem_functions.mp (s x).prop.1).mdifferentiable
  have hv : Vanishes (M.p w r) (m' r) (s x).val :=
    (vanish_jets (ordinary (hw.reg r)) hf).mpr fun k hk =>
      congrFun (congrArg Prod.snd (hs.2 x)) ⟨r,⟨k,hk⟩⟩
  have hu := (mem_functions.mp (d x).prop.1).mdifferentiable
  have hm : Vanishes (M.p w r) (m' r) (c x • (d x).val) :=
    (initial_lower hs hd hw x r).scale hu mdifferentiable_const
  exact (hm.scale (MDifferentiable.const_smul _ hu) (polynomial_md _ _)).add
    (hv.scale hf (mem_functions.mp (E x).prop.1).mdifferentiable)

theorem raised_moving (hs : Admissible L (M.constraints a m m' w) s)
    (hd : Tangent s d) (hx : Chart N (M.p x) (M.v x))
    (he : ∀ r, (E x).val (M.p x r) = c x * M.data m x r) (r : ι × β) :
    Vanishes (M.p x r) (m r + 1) (raised M E c s d x) := by
  have hf := (mem_functions.mp (s x).prop.1).mdifferentiable
  have hu := (mem_functions.mp (d x).prop.1).mdifferentiable
  have hE := (mem_functions.mp (E x).prop.1).mdifferentiable
  have hz := ordinary (hx.reg r)
  have hW := polynomial_md (M.v x) univ
  have hv : Vanishes (M.p x r) (m r) (s x).val :=
    (vanish_jets hz hf).mpr fun k hk =>
      congrFun (congrArg Prod.fst (hs.2 x)) ⟨r,⟨k,hk⟩⟩
  cases hm : m r with
  | zero =>
    rw [zero_add,vanishes_one
      (mem_functions.mp (raised_mem M E c s d x).1).mdifferentiable]
    simp only [raised,Pi.add_apply,Pi.mul_apply,hx.zero,he,Motion.data,hm,Nat.cast_zero,
      zero_mul,mul_zero,add_zero]
  | succ n =>
    rw [hm] at hv
    refine jet_connection hz hW hE hf (MDifferentiable.const_smul (c x) hu) (hx.zero r)
      hv ((moving_lower hs hd hx r hm).scale hu mdifferentiable_const) ?_
    rw [he,Motion.data,hm,polynomial_delta (mem_univ _) (hx.base_value r),jet_smul hu,
      Pi.smul_apply,smul_eq_mul]
    have e := moving_derivative hs hd r (k := n) (by omega) x
    linear_combination ((n+1:ℕ):ℂ) * c x *
      polynomial (M.v x) (univ.erase r.1) (M.p x r) * e

theorem raised_divide (hs : Admissible L (M.constraints a m m' w) s)
    (hd : Tangent s d) (hw : Chart N (M.p w) (M.v w)) (hx : Chart N (M.p x) (M.v x))
    (hu : unrelated (M.v x) (M.v w))
    (he : ∀ r, (E x).val (M.p x r) = c x * M.data m x r) :
    ∃ f : Window N a, polynomial (M.v x) univ * f.val = raised M E c s d x ∧
      Conditions M m m' w x f.val := by
  have hv := raised_mem M E c s d x
  have hv' := (mem_functions.mp hv.1).mdifferentiable
  have hle (y) : orderAt (polynomial (M.v x) univ) y ≤ orderAt (raised M E c s d x) y := by
    simpa only [pow_one] using hx.check hv.1 (d := 1)
      (fun r => (raised_moving hs hd hx he r).weaken (by omega)) y
  obtain ⟨f,hf,eq⟩ := (polynomial_monic N (M.v x) univ).divide hv hle
  have hmf := (mem_functions.mp hf.1).mdifferentiable
  refine ⟨⟨f,hf⟩,eq.symm,fun r => ?_,fun r => ?_⟩
  · have h := raised_moving hs hd hx he r
    rw [Vanishes,eq,order_mul (polynomial_md _ _) hmf,hx.simple,Nat.cast_add,Nat.cast_one, add_comm (1:ℕ∞)] at h
    exact (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp h
  have hn : polynomial (M.v x) univ (M.p w r) ≠ 0 := by
    rw [ne_eq,polynomial_zero]
    rintro ⟨i,-,h⟩
    exact hu i r.1 (h.symm.trans (hw.base_value r))
  have h := raised_initial hs hd hw E c x r
  rw [Vanishes,eq,order_mul (polynomial_md _ _) hmf,orderAt_of_ne_zero hn,zero_add] at h
  exact h

end
end HqqPT.Pic

end

-- Twists.Pic.Raise
section

/-! Removal of the moving denominator as a family. A fixed finite list
of non-special w-values suffices to make the coefficients regular. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Filter Topology Finset Module
open scoped MatrixGroups Manifold Classical

noncomputable section
variable {ι β : Type} [Fintype ι] [Fintype β] {N L : ℕ} [NeZero N] [NeZero L]
variable {M : Motion N L ι β} {m m' : ι × β → ℕ} {w : ℍ} {a b : ℤ}
variable {s d : ℍ → Window N a} {E : ℍ → Window N (depth N ι)} {c : ℍ → ℂ}

theorem raised_values (M : Motion N L ι β) (hE : SectionOver (functions L) E)
    (hc : c ∈ functions L) (hs : SectionOver (functions L) s)
    (hd : SectionOver (functions L) d) (y : ℍ) :
    (fun x => raised M E c s d x y) ∈ functions L :=
  (functions L).add_mem
    ((functions L).mul_mem (M.polynomial_mem univ y)
      ((functions L).mul_mem hc (values_mem hd y)))
    ((functions L).mul_mem (values_mem hE y) (values_mem hs y))

theorem raised_exists (hs : Admissible L (M.constraints a m m' w) s)
    (hd : SectionOver (functions L) d) (ht : Tangent s d)
    (hw : Chart N (M.p w) (M.v w))
    (hE : SectionOver (functions L) E) (hc : c ∈ functions L)
    (he : ∀ x r, (E x).val (M.p x r) = c x * M.data m x r) :
    ∃ (t : ℍ → ℂ) (q : ℍ → Window N a), t ∈ functions L ∧ t w ≠ 0 ∧
      Admissible L (M.constraints a m m' w) q ∧
        ∀ x, polynomial (M.v x) univ * (q x).val = t x • raised M E c s d x := by
  have hi (v : Window N a) (hv : polynomial (M.v w) univ * v.val = 0) : v = 0 := by
    apply Subtype.ext
    exact ((UpperHalfPlane.mul_eq_zero_iff (polynomial_md _ _)
      (mem_functions.mp v.prop.1).mdifferentiable).mp hv).resolve_left
        (polynomial_monic N _ _).ne
  obtain ⟨t,q,htm,htw,hq,hval⟩ := division_section _ _ w (M.polynomial_mem univ)
    (raised_values M hE hc hs.1 hd) hi
  have e : ∀ᶠ x in codiscrete ℍ,
      M.constraints a m m' w x (q x) = 0 ∧
      polynomial (M.v x) univ * (q x).val = t x • raised M E c s d x := by
    filter_upwards [M.away w] with x hx
    obtain ⟨v,hv,hv0⟩ := raised_divide hs ht hw hx.1 hx.2 (he x)
    have hzero := (constraints_iff M m hx.1 hw v).mpr hv0
    rw [hval _ v hv,map_smul,hzero,smul_zero]
    refine ⟨rfl,?_⟩
    change polynomial (M.v x) univ * (t x • v.val) = _
    rw [mul_smul_comm,hv]
  refine ⟨t,q,htm,htw,admissible_typical (M.constraints_operate a m m' w) hq
    (e.mono fun _ h => h.1),fun x => ?_⟩
  funext y
  have h₁ := (functions L).mul_mem (M.polynomial_mem univ y) (values_mem hq y)
  have h₂ := (functions L).mul_mem htm (raised_values M hE hc hs.1 hd y)
  exact congrFun (typical_eq (mem_functions.mp h₁).mdifferentiable
    (mem_functions.mp h₂).mdifferentiable (e.mono fun _ h => congrFun h.2 y)) x

theorem multiply_smaller {e : ℤ} (u : Window N e)
    (f : Window N a) (hf : f ∈ smaller N a b) :
    multiply N e a u f ∈ smaller N (e+a) (e+b) :=
  window_mul u.prop hf

theorem denominator_reflect (M : Motion N L ι β) (w : ℍ) (f : Window N a)
    (hf : multiply N (depth N ι) a (M.denominator w) f ∈
      smaller N (depth N ι + a) (depth N ι + b)) : f ∈ smaller N a b :=
  (polynomial_monic N (M.v w) univ).reflect
    (mem_functions.mp f.prop.1).mdifferentiable hf

theorem Motion.corrects (hw : Chart N (M.p w) (M.v w))
    (hE : SectionOver (functions L) E) (hc : c ∈ functions L)
    (hcw : c w ≠ 0) (he : ∀ x r, (E x).val (M.p x r) = c x * M.data m x r)
    (m' : ι × β → ℕ) (a b : ℤ) :
    Corrects L (M.constraints a m m' w) (smaller N a b) w := by
  intro n s hs hv
  obtain ⟨d,hd,ht⟩ := tangent_exists hs.1
  obtain ⟨t,q,htm,htw,hq,e⟩ := raised_exists hs hd ht hw hE hc he
  have hm : (fun x => t x * c x) ∈ functions L := (functions L).mul_mem htm hc
  refine ⟨q,_,hq,hm,mul_ne_zero htw hcw,?_⟩
  refine adjusts_of_clearing (B := smaller N (depth N ι + a) (depth N ι + b))
    _ _ (mul_operates M.denominator_section) (mul_operates (hE.smul htm))
    (fun _ => multiply_smaller _) (fun _ => multiply_smaller _)
    (denominator_reflect M w) hs.1 hd ht hq.1 hm hv (fun x => ?_)
  apply Subtype.ext
  change polynomial (M.v x) univ * ((q x).val - (t x*c x) • (d x).val) =
    (t x • (E x).val) * (s x).val
  rw [mul_sub,e,raised,smul_add,mul_smul_comm,smul_smul,mul_smul_comm, add_sub_cancel_left,smul_mul_assoc]

end
end HqqPT.Pic

end

-- Twists.Pic.Seed
section

/-! A product giving an initial section with the prescribed moving and
fixed zeros. Extra poles at the cusps are allowed at this stage. -/
namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Filter Topology Finset Module LaurentSeries
open scoped MatrixGroups Manifold Classical

noncomputable section

variable {ι β κ : Type} {N L : ℕ} [NeZero N] [NeZero L] {f : ℍ → ℂ} {a : ℤ}

theorem some_window (hf : f ∈ functions N) : ∃ a, f ∈ Window N a := by
  have h (i : Sheets N) : ∃ F : QSeriesFunction N, ∀ z, sheet f i z = F z := by
    obtain ⟨F,hF⟩ := (mem_functions.mp hf).expansion (lift i)
    exact ⟨F,by simpa only [sheet,zpow_zero,one_mul] using hF⟩
  choose F he using h
  obtain ⟨m,hm⟩ := exists_neg_le_orderTop_of_finite fun i => (F i).series
  refine ⟨-(m:ℤ),hf,fun γ => ⟨F (γ : Sheets N),fun z => ?_,hm _⟩⟩
  rw [← he]
  exact (periodic_functions hf).congr (red_lift _).symm z

theorem window_power (hf : f ∈ Window N a) (n : ℕ) : f^n ∈ Window N (n*a) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,zero_mul]
    exact constant_mem N 1
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact window_mul ih hf

theorem window_product {F : κ → ℍ → ℂ} {b : κ → ℤ}
    (t : Finset κ) (h : ∀ i ∈ t, F i ∈ Window N (b i)) :
    (∏ i ∈ t, F i) ∈ Window N (∑ i ∈ t, b i) := by
  induction t using Finset.induction_on with
  | empty => rw [prod_empty,sum_empty]; exact constant_mem N 1
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact window_mul (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem vanishes_power {y : ℍ} (hf : MDiff f) (h : f y = 0) (n : ℕ) :
    Vanishes y n (f^n) := by
  induction n with
  | zero => exact vanishes_nil ..
  | succ n ih =>
    rw [pow_succ]
    exact ih.mul ((vanishes_one hf).mpr h) (hf.pow n) hf

theorem vanishes_product {F : κ → ℍ → ℂ} {m : κ → ℕ} {y : ℍ}
    (t : Finset κ) (hf : ∀ i, MDiff (F i)) (h : ∀ i ∈ t, F i y = 0) :
    Vanishes y (∑ i ∈ t, m i) (∏ i ∈ t, F i ^ m i) := by
  induction t using Finset.induction_on with
  | empty => rw [sum_empty]; exact vanishes_nil ..
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (vanishes_power (hf i) (h _ (mem_insert_self ..)) _).mul
      (ih fun j hj => h j (mem_insert_of_mem hj)) ((hf i).pow _)
      (MDifferentiable.prod (fun j _ => (hf j).pow _))

variable [Fintype ι] [Fintype β]
variable {M : Motion N L ι β} {w : ℍ} {m m' : ι × β → ℕ} {d : ℕ}

theorem Chart.label {p : ι × β → ℍ} {v : ι → ℂ} (h : Chart N p v) (r : ι × β) :
    ∃ b ∈ functions N, ∀ t, b (p t) = if t = r then 1 else 0 := by
  obtain ⟨F,hF⟩ := sourceMark_exists (h.regular r)
  let g := polynomial v (univ.erase r.1)
  have hg : g ∈ functions N := (polynomial_monic N _ _).weak
  have hn : g (p r) ≠ 0 := polynomial_erase_ne h.inj (h.base_value r)
  have h1 : (F 1).toFun ∈ functions N := weak_of_mem_forms hF.1 _
  refine ⟨(g (p r))⁻¹ • (g * (F 1).toFun),Subalgebra.smul_mem _ (mul_mem hg h1) _,fun t => ?_⟩
  rw [Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
  by_cases ht : t = r
  · subst t
    rw [if_pos rfl,hF.one,mul_one,inv_mul_cancel₀ hn]
  rw [if_neg ht]
  by_cases he : t.1 = r.1
  · rw [h.off hF he.symm (Ne.symm ht),mul_zero,mul_zero]
  have e : g (p t) = 0 := polynomial_zero.mpr
    ⟨t.1,mem_erase.mpr ⟨he,mem_univ _⟩,h.base_value t⟩
  rw [e,zero_mul,mul_zero]

def SeedData (M : Motion N L ι β) (w : ℍ)
    (B : ι × β → ℍ → ℍ → ℂ) : Prop :=
  (∀ r, ∃ a, ∀ x, B r x ∈ Window N a) ∧
  (∀ r y, (fun x => B r x y) ∈ functions L) ∧
  (∀ r, B r w = polynomial (M.v w) univ) ∧
  (∀ r x, B r x (M.p x r) = 0) ∧
  (∀ r x t, t ≠ r → B r x (M.p w t) = 0)

theorem seed_data (hw : Chart N (M.p w) (M.v w)) : ∃ B, SeedData M w B := by
  choose b hb hval using hw.label
  let W := polynomial (M.v w) univ
  let B := fun r x => b r (M.p x r) • W - W (M.p x r) • b r
  have hW : W ∈ Window N (depth N ι) := (polynomial_monic N _ _).mem
  refine ⟨B,fun r => ?_,fun r y => ?_,fun r => ?_,fun r x => ?_,fun r x t ht => ?_⟩
  · obtain ⟨a,ha⟩ := some_window (hb r)
    refine ⟨min (depth N ι) a,fun x => sub_mem ?_ ?_⟩
    · exact Submodule.smul_mem _ _ (window_mono (min_le_left ..) hW)
    exact Submodule.smul_mem _ _ (window_mono (min_le_right ..) ha)
  · exact (functions L).sub_mem ((functions L).mul_mem (M.level r _ (hb r))
        ((functions L).algebraMap_mem (W y)))
      ((functions L).mul_mem (M.level r _ hW.1) ((functions L).algebraMap_mem (b r y)))
  · simp only [B,W,hval,if_true,hw.zero,one_smul,zero_smul,sub_zero]
  · simp only [B,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm,sub_self]
  simp only [B,W,Pi.sub_apply,Pi.smul_apply,hval,if_neg ht,hw.zero,smul_zero,sub_zero]

def rawSeed (M : Motion N L ι β) (w : ℍ) (d : ℕ) (m : ι × β → ℕ)
    (B : ι × β → ℍ → ℍ → ℂ) (x : ℍ) : ℍ → ℂ :=
  polynomial (M.v w) univ ^ d * ∏ r, B r x ^ m r

variable {B : ι × β → ℍ → ℍ → ℂ}

theorem SeedData.window (h : SeedData M w B) (d : ℕ) (m : ι × β → ℕ) :
    ∃ a, ∀ x, rawSeed M w d m B x ∈ Window N a := by
  choose b hb using h.1
  exact ⟨(d:ℤ)*depth N ι + ∑ r, (m r:ℤ) * b r, fun x =>
    window_mul (window_power (M.denominator w).prop d)
      (window_product univ (b := fun r => (m r:ℤ) * b r)
        fun r _ => window_power (hb r x) (m r))⟩

theorem SeedData.regular (h : SeedData M w B) (d : ℕ) (m : ι × β → ℕ) (y : ℍ) :
    (fun x => rawSeed M w d m B x y) ∈ functions L := by
  simp only [rawSeed,Pi.mul_apply,Finset.prod_apply,Pi.pow_apply]
  exact (functions L).mul_mem ((functions L).algebraMap_mem _)
    (motion_product univ (fun i x => B i x y ^ m i) fun r _ => pow_mem (h.2.1 r y) _)

theorem SeedData.origin (h : SeedData M w B) (d : ℕ) (m : ι × β → ℕ) :
    rawSeed M w d m B w =
      polynomial (M.v w) univ ^ (∑ r, m r) * polynomial (M.v w) univ ^ d := by
  simp only [rawSeed,h.2.2.1,Finset.prod_pow_eq_pow_sum,mul_comm]

end
end HqqPT.Pic

end

-- Twists.Pic.Origin
section

/-! Removing the extra fixed denominator and choosing a finite window
for the deformation. -/

namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Finset Filter Topology
open scoped MatrixGroups Manifold Classical

noncomputable section

variable {ι β : Type} [Fintype ι] [Fintype β] {N L : ℕ} [NeZero N] [NeZero L]
variable {M : Motion N L ι β} {w : ℍ} {m m' : ι × β → ℕ} {d : ℕ}
variable {B : ι × β → ℍ → ℍ → ℂ}

theorem md_seed (h : SeedData M w B) (r : ι × β) (x : ℍ) : MDiff (B r x) := by
  obtain ⟨_,ha⟩ := h.1 r
  exact (mem_functions.mp (ha x).1).mdifferentiable

theorem md_factors (h : SeedData M w B) (m : ι × β → ℕ)
    (x : ℍ) (t : Finset (ι × β)) : MDiff (∏ r ∈ t, B r x ^ m r) :=
  MDifferentiable.prod fun i _ => (md_seed h i x).pow _

theorem seed_moving (h : SeedData M w B) (d : ℕ) (m : ι × β → ℕ) (x : ℍ) (r) :
    Vanishes (M.p x r) (m r) (rawSeed M w d m B x) := by
  rw [rawSeed,← prod_erase_mul _ _ (mem_univ r),← mul_assoc]
  exact (vanishes_power (md_seed h r x) (h.2.2.2.1 r x) _).scale
    ((md_seed h r x).pow _) (((polynomial_md _ _).pow _).mul (md_factors h _ _ _))

theorem seed_fixed (h : SeedData M w B) (hw : Chart N (M.p w) (M.v w))
    (hm : ∀ r, m r + m' r = d) (x : ℍ) (r) :
    Vanishes (M.p w r) (m' r + ∑ t, m t) (rawSeed M w d m B x) := by
  have e : m' r + (∑ t, m t) = d + ∑ t ∈ univ.erase r, m t := by
    rw [← add_sum_erase _ _ (mem_univ r)]
    have := hm r
    omega
  have h₁ := vanishes_power (polynomial_md (M.v w) univ) (hw.zero r) d
  have h₂ := vanishes_product (m := m) (univ.erase r) (fun t => md_seed h t x)
    (fun t ht => h.2.2.2.2 t x r (Ne.symm (mem_erase.mp ht).1))
  rw [e,rawSeed,← mul_prod_erase _ _ (mem_univ r)]
  exact h₁.mul (h₂.scale (md_factors h _ _ _) ((md_seed h r x).pow _))
    ((polynomial_md _ _).pow _) (((md_seed h r x).pow _).mul (md_factors h _ _ _))

def initialPower (M : Motion N L ι β) (w : ℍ) (d : ℕ) : ℍ → ℂ :=
  polynomial (M.v w) univ ^ d

theorem initial_monic (M : Motion N L ι β) (w : ℍ) (d : ℕ) :
    MonicAt N ((d:ℤ) * depth N ι) (initialPower M w d) :=
  (polynomial_monic N _ _).pow _

theorem initial_order (hw : Chart N (M.p w) (M.v w)) (d : ℕ) (r : ι × β) :
    orderAt (initialPower M w d) (M.p w r) = d := by
  induction d with
  | zero =>
    simp only [initialPower,pow_zero,Nat.cast_zero]
    exact orderAt_of_ne_zero (by simp)
  | succ d ih =>
    unfold initialPower at *
    rw [pow_succ,order_mul ((polynomial_md _ _).pow _) (polynomial_md _ _),
      ih,hw.simple,Nat.cast_succ]

theorem seed_division (h : SeedData M w B) (hw : Chart N (M.p w) (M.v w))
    (hm : ∀ r, m r + m' r = d) :
    ∃ (a : ℤ) (s : ℍ → Window N a), SectionOver (functions L) s ∧
      (∀ x, initialPower M w (∑ i, m i) * (s x).val = rawSeed M w d m B x) := by
  obtain ⟨b,hb⟩ := h.window d m
  let u := initialPower M w (∑ i, m i)
  let k : ℤ := ((∑ i, m i : ℕ):ℤ)*depth N ι
  have hu : MonicAt N k u := initial_monic M w _
  have hdiv (x : ℍ) : ∃ v : Window N (b-k), u * v.val = rawSeed M w d m B x := by
    have h0 : rawSeed M w d m B x ∈ Window N (k + (b-k)) := by
      rw [show k+(b-k) = b by ring]
      exact hb _
    obtain ⟨f,hf,he⟩ := hu.divide h0 (hw.check (hb x).1
      (fun r => (seed_fixed h hw hm x r).weaken (by omega)))
    exact ⟨⟨f,hf⟩,he.symm⟩
  choose s hs using hdiv
  let D := multiply N k (b-k) ⟨u,hu.mem⟩
  have injective : Function.Injective D := by
    intro f g e
    apply Subtype.ext
    exact hu.cancel (mem_functions.mp f.prop.1).mdifferentiable
      (mem_functions.mp g.prop.1).mdifferentiable (congrArg Subtype.val e)
  refine ⟨b-k,s,section_of_embedding injective (values_section ?_),hs⟩
  intro y
  change (fun x => (u * (s x).val) y) ∈ functions L
  simp only [hs]
  exact h.regular d m y

theorem initial_exists (hw : Chart N (M.p w) (M.v w))
    (hm : ∀ r, m r + m' r = d) :
    ∃ (a : ℤ) (s : ℍ → Window N a), Admissible L (M.constraints a m m' w) s ∧
      s w ≠ 0 ∧ s w ∈ smaller N a ((d:ℤ)*depth N ι) := by
  obtain ⟨B,hB⟩ := seed_data hw
  obtain ⟨a,s,hs,e⟩ := seed_division hB hw hm
  let k := ∑ i, m i
  have hk := initial_monic M w k
  have hd := initial_monic M w d
  have hf (x) := (mem_functions.mp (s x).prop.1).mdifferentiable
  have h0 : (s w).val = initialPower M w d := by
    apply hk.cancel (hf w) (mem_functions.mp hd.weak).mdifferentiable
    exact (e w).trans (hB.origin d m)
  refine ⟨a,s,M.admissible m hw hs ?_,fun he => hd.ne (h0.symm.trans
    (congrArg Subtype.val he)),?_⟩
  · filter_upwards [M.away w] with x hx
    have hk' := (mem_functions.mp hk.weak).mdifferentiable
    constructor
    · intro r
      have hn : initialPower M w k (M.p x r) ≠ 0 := by
        apply pow_ne_zero
        rw [ne_eq,polynomial_zero]
        rintro ⟨i,-,eq⟩
        exact hx.2 r.1 i ((hx.1.base_value r).symm.trans eq)
      have ht := seed_moving hB d m x r
      rw [Vanishes,← e,order_mul hk' (hf x),orderAt_of_ne_zero hn,zero_add] at ht
      exact ht
    intro r
    have ht := seed_fixed hB hw hm x r
    rw [Vanishes,← e,order_mul hk' (hf x),initial_order hw,Nat.cast_add, add_comm (↑(∑ i, m i) : ℕ∞) (orderAt _ _)] at ht
    exact (ENat.add_le_add_iff_right (by simp)).mp ht
  change (s w).val ∈ Window N _
  rw [h0]
  exact hd.mem

end
end HqqPT.Pic

end

-- Twists.Pic.Interpolate
section

/-! Combining the seed, high-order correction, and elimination gives a
regular family with exactly the desired pole bound on every sheet. -/

namespace HqqPT.Pic
open Modular Modular.HqqCM UpperHalfPlane Curve Filter Topology Finset
open scoped Manifold Classical

noncomputable section
variable {ι β : Type} [Fintype ι] [Fintype β] {N L : ℕ} [NeZero N] [NeZero L]
variable {M : Motion N L ι β} {m m' : ι × β → ℕ} {w : ℍ} {d : ℕ}

abbrev poleBound (N : ℕ) (ι : Type) [Fintype ι] (d : ℕ) : ℤ := (d:ℤ)*depth N ι

def Interpolates (M : Motion N L ι β) (d : ℕ) (m m' : ι × β → ℕ)
    (w : ℍ) (s : ℍ → Window N (poleBound N ι d)) : Prop :=
  Admissible L (M.constraints _ m m' w) s ∧ s ≠ 0

theorem interpolate_at (hw : Chart N (M.p w) (M.v w))
    (he : delta jInvariant w ≠ 0) (hm : ∀ r, m r + m' r = d)
    (h : ∀ a b : ℤ, Corrects L (M.constraints a m m' w) (smaller N a b) w) :
    ∃ s, Interpolates M d m m' w s := by
  let b := poleBound N ι d
  obtain ⟨a,s,hs,hn,h₀⟩ := initial_exists hw hm
  obtain ⟨t,ht,htw,hdt⟩ := local_parameter L he
  obtain ⟨u,hu,hnu,hb⟩ := deform (M.constraints_operate a m m' w)
    (ordinary he) ht htw hdt ⟨s,hs,hn,h₀⟩ (h a b)
  let v : ℍ → Window N b := fun x => ⟨(u x).val,hb x⟩
  refine ⟨v,⟨values_section (fun y => values_mem hu.1 y),?_⟩,?_⟩
  · intro x
    exact hu.2 x
  intro hv
  exact hnu (funext fun x => Subtype.ext
    (show (v x).val = 0 from congrArg Subtype.val (congrFun hv x)))

theorem interpolate_motion (hm : ∀ r, m r + m' r = d) (h : M.ObstructionFree m) :
    ∀ᶠ w in codiscrete ℍ, ∃ s, Interpolates M d m m' w s := by
  obtain ⟨c,E,hc,hcn,hE,he⟩ := M.solve m h
  filter_upwards [M.regular,typical_dj,typical_ne (mem_functions.mp hc).mdifferentiable hcn]
    with w hw hd hcw
  exact interpolate_at hw hd hm (Motion.corrects hw hE hc hcw he m')

theorem Interpolates.conditions {s : ℍ → Window N (poleBound N ι d)}
    (hs : Interpolates M d m m' w s) (hw : Chart N (M.p w) (M.v w))
    {x : ℍ} (hx : Chart N (M.p x) (M.v x)) :
    Conditions M m m' w x (s x).val :=
  (constraints_iff M m hx hw _).mp (hs.1.2 x)

theorem Interpolates.nonzero {s : ℍ → Window N (poleBound N ι d)}
    (hs : Interpolates M d m m' w s) :
    ∀ᶠ x in codiscrete ℍ, (s x).val ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hs.2
  have hx' : (s x).val ≠ 0 := fun e => hx (Subtype.ext e)
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hx'
  have he : (fun z => (s z).val y) ≠ 0 := fun e => hy (congrFun e x)
  filter_upwards [typical_ne (mem_functions.mp (values_mem hs.1.1 y)).mdifferentiable he]
    with z hz
  exact fun h => hz (congrFun h y)

end
end HqqPT.Pic

end

-- Twists.Pic.Leading
section

/-! The leading coefficient at one fixed cusp, used for normalization.
It also determines the constant of proportionality in the product of
complementary sections. -/

namespace HqqPT.Pic
open UpperHalfPlane Modular Modular.HqqCM Curve Module LaurentSeries
open scoped MatrixGroups Manifold LaurentSeries

noncomputable section
variable {N : ℕ} [NeZero N] {a b : ℤ}

def atInfinity (f : Window N a) : QSeriesFunction N :=
  (f.prop.2 1).choose

theorem atInfinity_apply (f : Window N a) (z : ℍ) : atInfinity f z = f.val z := by
  simpa only [atInfinity,one_smul] using ((f.prop.2 1).choose_spec.1 z).symm

theorem atInfinity_eq (f : Window N a) {F : QSeriesFunction N}
    (h : F.toFun = f.val) : atInfinity f = F :=
  QSeriesFunction.ext fun z => by rw [atInfinity_apply,h]

def expansion (N : ℕ) [NeZero N] (a : ℤ) : Window N a →ₗ[ℂ] QSeriesFunction N where
  toFun := atInfinity
  map_add' f g := atInfinity_eq _ (by
    rw [map_add]
    funext z
    rw [Pi.add_apply,atInfinity_apply,atInfinity_apply]
    rfl)
  map_smul' c f := atInfinity_eq _ (by
    change (c • atInfinity f).toFun = _
    rw [map_smul]
    exact funext fun z => by rw [Pi.smul_apply,atInfinity_apply]; rfl)

def lead (N : ℕ) [NeZero N] (a : ℤ) : Module.Dual ℂ (Window N a) where
  toFun f := ((expansion N a f).series).coeff a
  map_add' f g := by rw [map_add,map_add,HahnSeries.coeff_add]
  map_smul' c f := by
    rw [map_smul,QSeriesFunction.series_smul,HahnSeries.coeff_smul]
    rfl

theorem atInfinity_start (f : Window N a) :
    StartsWith (atInfinity f).series a (lead N a f) :=
  ⟨(f.prop.2 1).choose_spec.2,rfl⟩

theorem atInfinity_monic {u : ℍ → ℂ} (h : MonicAt N a u) :
    StartsWith (atInfinity (⟨u,h.mem⟩ : Window N a)).series a 1 := by
  obtain ⟨F,e,he⟩ := h.leading 1
  have eq : F.toFun = u := funext fun z => by simpa using (e z).symm
  rwa [atInfinity_eq _ eq]

theorem atInfinity_mul (f : Window N a) (g : Window N b) :
    atInfinity (⟨_,window_mul f.prop g.prop⟩ : Window N (a+b)) = atInfinity f * atInfinity g := by
  apply QSeriesFunction.ext
  intro z
  rw [atInfinity_apply,map_mul,Pi.mul_apply,atInfinity_apply,atInfinity_apply]
  rfl

theorem constant_factor (f : Window N a) (g : Window N b) {u : ℍ → ℂ}
    (h : MonicAt N (a+b) u) (c : ℂ) (e : f.val*g.val = c • u) :
    c = lead N a f * lead N b g := by
  have he : atInfinity f * atInfinity g = c • atInfinity (⟨u,h.mem⟩ : Window N (a+b)) := by
    apply QSeriesFunction.ext
    intro z
    rw [map_mul,map_smul,Pi.mul_apply,Pi.smul_apply,atInfinity_apply,atInfinity_apply,
      atInfinity_apply]
    exact congrFun e z
  have p := ((atInfinity_start f).mul (atInfinity_start g)).coeff_eq
  rw [← map_mul,he,QSeriesFunction.series_smul,HahnSeries.coeff_smul,
    (atInfinity_monic h).coeff_eq,smul_eq_mul,mul_one] at p
  exact p

theorem product_from_orders (f : Window N a) (g : Window N b) {u : ℍ → ℂ}
    (h : MonicAt N (a+b) u) (e : ∀ y, orderAt u y ≤ orderAt (f.val * g.val) y) :
    f.val*g.val = (lead N a f * lead N b g) • u := by
  obtain ⟨k,hk,eq⟩ := h.divide (b := 0) (by
    rw [add_zero]
    exact window_mul f.prop g.prop) e
  obtain ⟨c,rfl⟩ := window_constant hk
  have he : f.val*g.val = c • u := by
    rw [eq,mul_comm]
    rfl
  rw [← constant_factor f g h c he]
  exact he

end
end HqqPT.Pic

end
