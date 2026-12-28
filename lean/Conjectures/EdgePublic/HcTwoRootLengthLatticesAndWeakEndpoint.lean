import Conjectures.EdgePublic.HcTwoRootLengthLatticesAndWeakEndpoint.Cone
import Conjectures.EdgePublic.HcTwoRootLengthLatticesAndWeakEndpoint.Roots
import Conjectures.EdgePublic.HcTwoRootLengthLatticesAndWeakEndpoint.Index
import Conjectures.EdgePublic.HcTwoRootLengthLatticesAndWeakEndpoint.Profile
import Conjectures.EdgePublic.HcTwoRootLengthLatticesAndWeakEndpoint.Weak

theorem Conjectures.EdgePublic.HcTwoRootLengthLatticesAndWeakEndpoint : (by
  classical
  exact (∀ (r t m p : ℕ), (r,t,m) ∈ [(2,3,3),(4,2,12)] → p.Prime →
    let Z := Fin r → ℤ
    let short := fun i : Fin r => i.val < r / 2
    let C := fun i j : Fin r =>
      if i = j then (2 : ℤ) else
      if i.val + 1 = j.val ∨ j.val + 1 = i.val then
        if short i ∧ ¬ short j then -(t : ℤ) else -1
      else 0
    let refl := fun (v : Z) (i : Fin r) =>
      v - Pi.single i (∑ j, C i j * v j)
    let roots := fun (b : Bool) =>
      {v : Z | ∃ i : Fin r, (short i ↔ b = true) ∧
        ∃ w : List (Fin r), w.foldl refl (Pi.single i 1) = v}
    let test := fun (b : Bool) (k : ℕ) (z : Z) =>
      ∀ v ∈ roots b, (p : ℤ)^k ∣ ∑ j, v j * z j
    let L := fun k l => Submodule.span ℤ {z : Z | test true k z ∧ test false l z}
    let M := fun k l => Nat.log p (Nat.card (Z ⧸ L k l))
    let depth := fun d n : ℕ =>
      ((List.range n).filter (fun i => decide (d * p^i < n))).length
    let W := fun a b : ℕ => ∑ d ∈ Finset.range (max a b),
      if p ∣ d+1 then 0 else M (depth (d+1) a) (depth (d+1) b)
    let s : ℝ := if p = t then p else 1
    let c : ℝ := (r : ℝ)/(2*m)
    Nat.card (roots true) = 2*m ∧ Nat.card (roots false) = 2*m ∧
    (Submodule.span ℤ (roots true) = ⊤) ∧
    (∀ v : Z, (v ∈ Submodule.span ℤ (roots false) ↔
      (∀ i, short i → (t : ℤ) ∣ v i))) ∧
    (∀ k l : ℕ, Nat.card (Z ⧸ L k l) =
      p ^ (r / 2 * (max k l + max k (l - (if p = t then 1 else 0))))) ∧
    ∀ H : ℝ → ℝ → ℝ,
    ContinuousOn (fun a : ℝ × ℝ => H a.1 a.2) {a | 0 ≤ a.1 ∧ 0 ≤ a.2} →
    (∀ x y a : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ a → H (a*x) (a*y) = a * H x y) →
    (∃ B : ℝ, ∀ a b : ℕ, |(W a b : ℝ) - H a b| ≤ B) →
    let opt := fun x y : ℝ => 0 ≤ x ∧ 0 ≤ y ∧ 0 < x+y ∧ H x y = c*(m*(x+y))
    let two := ∃ x y z w, opt x y ∧ opt z w ∧ x*w ≠ y*z
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      H x y = (r : ℝ)/2 * (max x y + max x (y/s)) ∧
      c*(m*(x+y)) ≤ H x y ∧ (opt x y ↔ 0 < x ∧ x ≤ y ∧ y ≤ s*x)) ∧
    opt 1 1 ∧ c = (if t = 3 then 1/3 else 1/6) ∧
    (p = t → two ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        [MeasureTheory.IsFiniteMeasure μ] (f : Ω → ENNReal), Measurable f →
      let moment := fun u : ℝ => MeasureTheory.lintegral μ (fun ω => (f ω)^u)
      let pole := ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
        ∀ h : ℝ, 0 < h → h < δ →
          ENNReal.ofReal (A / h^2) ≤ moment (1+c-h)
      (∃ q A δ : ℝ, 1 < q ∧ 0 < A ∧ 0 < δ ∧
        ∀ h : ℝ, 0 < h → h < δ →
        ENNReal.ofReal A * (∑' n : ℕ × ℕ, ENNReal.ofReal
          (q ^ ((c-h) * m * ((n.1 : ℝ) + n.2) - H n.1 n.2))) ≤ moment (1+c-h)) →
      pole ∧
      ¬ ∃ B : ℝ, 0 < B ∧ ∀ z : ℝ, 0 < z →
        μ {ω | ENNReal.ofReal z < f ω} ≤ ENNReal.ofReal (B / z^(1+c))))) := by
  classical
  intro r t m p h hp Z short C refl roots test L M depth W s c
  obtain ⟨hs,hl,sp,lp⟩ := RootPair.roots r t m h
  have idx := RootPair.index r t m p h hp roots sp lp
  have me (k l:ℕ) : M k l = r/2 * (max k l + max k (l - (if p=t then 1 else 0))) := by
    change Nat.log p (Nat.card (Z ⧸ L k l)) = _
    have hi : Nat.card (Z ⧸ L k l) = p ^ (r/2 * (max k l + max k (l - (if p=t then 1 else 0)))) :=
      idx k l
    rw [hi,Nat.log_pow hp.one_lt]
  refine ⟨hs,hl,sp,lp,idx,?_⟩
  intro H hcont hhom herr opt two
  have prof := RootPair.profile r t m p h hp M me H hcont hhom herr
  have par : (r=2 ∧ t=3 ∧ m=3) ∨ (r=4 ∧ t=2 ∧ m=12) := by simpa using h
  have hc : 0 < c ∧ c * m = (r:ℝ)/2 ∧ 0 < c*m ∧ c = (if t = 3 then 1/3 else 1/6) := by
    dsimp [c]
    rcases par with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> norm_num
  have hs1 : 1 ≤ s := by
    dsimp [s]
    split
    · exact_mod_cast hp.one_lt.le
    · exact le_rfl
  have main (x y:ℝ) (hx:0 ≤ x) (hy:0 ≤ y) :
      c*(m*(x+y)) ≤ H x y ∧ (opt x y ↔ 0 < x ∧ x ≤ y ∧ y ≤ s*x) := by
    dsimp only [opt]
    have hf : H x y = (r:ℝ)/2 * (max x y + max x (y/s)) := prof x y hx hy
    rw [hf,← hc.2.1]
    exact RootPair.chamber hs1 hc.2.2.1 hx hy
  have o := (main 1 1 zero_le_one zero_le_one).2.mpr ⟨zero_lt_one,le_rfl,by simpa using hs1⟩
  refine ⟨fun x y hx hy => ⟨prof x y hx hy, main x y hx hy⟩,o,hc.2.2.2,?_⟩
  intro ht
  have hs2 : 2 ≤ s := by
    dsimp only [s]
    rw [ite_eq_left ht]
    exact_mod_cast hp.two_le
  refine ⟨⟨1,1,1,2,o,(main 1 2 zero_le_one (by norm_num)).2.mpr
    ⟨zero_lt_one,by norm_num,by simpa using hs2⟩,by norm_num⟩,?_⟩
  intro Ω _ μ _ f hf mom pole hb
  have hpol : pole := by
    obtain ⟨q,A,δ,hq,hA,hδ,hb⟩ := hb
    have hq0 : 0 < q := by linarith
    refine ⟨A*q^(-(14:ℝ)*m),min δ 1,by positivity,by positivity,?_⟩
    intro h hh hu
    have he : ∀ x y:ℝ, 0 < x → x ≤ y → y ≤ 2*x → H x y = c*(m*(x+y)) := by
      intro x y px xy yx
      have hot := (main x y px.le (px.le.trans xy)).2.mpr
        ⟨px,xy,yx.trans (mul_le_mul_of_nonneg_right hs2 px.le)⟩
      exact hot.2.2.2
    refine le_trans ?_ (hb h hh (lt_min_iff.mp hu).1)
    rw [mul_div_assoc, ENNReal.ofReal_mul hA.le]
    exact mul_le_mul_of_nonneg_left (RootPair.poleSum m c H he q h hq hh (lt_min_iff.mp hu).2) zero_le
  exact ⟨hpol,RootPair.weak c hc.1 Ω μ f hf hpol⟩
