import Conjectures.LanglandsBridges.RibbonShearConductor.Square
import Conjectures.LanglandsBridges.RibbonShearConductor.Factor
import Conjectures.LanglandsBridges.RibbonShearConductor.Cut

theorem Conjectures.LanglandsBridges.RibbonShearConductor : (by
  classical
  exact
    ∀ (K : Type) [Field K] [CharP K 2] [PerfectRing K 2]
      (e r b : ℕ) (c : PowerSeries K),
      b ≤ r →
      PowerSeries.order (PowerSeries.derivative c) = ((2 * e : ℕ) : ENat) →
      let s : PowerSeries K := PowerSeries.X
      let Q : (PowerSeries K × PowerSeries K) → PowerSeries K :=
        fun v => (s ^ b * v.1) ^ 2 + c * (s ^ r * v.2) ^ 2
      Function.Injective Q ∧
        (∀ f : PowerSeries K, f ∈ Set.range Q ↔
          ((∀ j : ℕ, j < b → PowerSeries.coeff (2 * j) f = 0) ∧
           (∀ j : ℕ, j < e + r → PowerSeries.coeff (2 * j + 1) f = 0))) ∧
        (∀ N : ℕ, (∀ f : PowerSeries K, s ^ N * f ∈ Set.range Q) ↔
          2 * (e + r) ≤ N)) := by
  intro K _ _ _ e r b c hbr hder s Q
  obtain ⟨v,hv⟩ := ((Rib.square (K := K) 0 0).2 c).mpr (by simp)
  have he : v.1^2 + s*v.2^2 = c := by simpa [s] using hv
  rw [← he] at hder
  obtain ⟨a,ha,hy⟩ := Rib.factor e v.1 v.2 hder
  let p := fun w : PowerSeries K × PowerSeries K =>
    (s^b*w.1)^2 + s*(s^(e+r)*w.2)^2
  let g := fun w : PowerSeries K × PowerSeries K =>
    (w.1 + v.1*s^(r-b)*w.2, a*w.2)
  have bij : Function.Bijective g := by
    constructor
    · intro x y h
      have h2 : x.2 = y.2 := ha.mul_left_cancel (congrArg Prod.snd h)
      have h1 : x.1 + v.1*s^(r-b)*x.2 = y.1 + v.1*s^(r-b)*y.2 := congrArg Prod.fst h
      rw [h2] at h1
      exact Prod.ext (add_right_cancel h1) h2
    · intro w
      obtain ⟨y,hy'⟩ := (ha.dvd : a ∣ w.2)
      exact ⟨(w.1-v.1*s^(r-b)*y,y), Prod.ext (sub_add_cancel ..) hy'.symm⟩
  have : CharP (PowerSeries K) 2 := charP_of_injective_ringHom (FaithfulSMul.algebraMap_injective K (PowerSeries K)) 2
  have eq : Q = p ∘ g := by
    funext w
    dsimp only [Q,p,g,Function.comp_apply]
    rw [← he, hy, pow_add, mul_add, add_pow_char _ _ 2]
    change (s ^ b * w.1) ^ 2 + (v.1 ^ 2 + s * (s ^ e * a) ^ 2) * (s ^ r * w.2) ^ 2 = _
    rw [show s^b * (v.1 * s^(r-b) * w.2) = v.1 * (s^r * w.2) by
      rw [show s^r = s^b * s^(r-b) by rw [← pow_add, Nat.add_sub_of_le hbr]]
      ring]
    ring
  obtain ⟨hin,hp⟩ := Rib.square (K := K) b (e+r)
  rw [eq, Function.Surjective.range_comp bij.2]
  exact ⟨hin.comp bij.1,hp,Rib.cut b (e+r) (by omega) (Set.range p) hp⟩
