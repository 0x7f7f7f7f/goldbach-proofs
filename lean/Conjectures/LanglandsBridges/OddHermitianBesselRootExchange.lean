import Mathlib

private theorem oddSep {A : Type} [AddCommGroup A] {r : ℕ} (U : AddSubgroup A)
    (φ : A → Fin (r+1) → ℂ) (p0 : ∀ i, φ 0 i = 1)
    (pm : ∀ c ∈ U, ∀ d ∈ U, ∀ i, φ (c+d) i = φ c i * φ d i)
    (ps : ∀ i l, i ≠ l → ∃ c ∈ U, φ c i ≠ φ c l)
    (v : Fin (r+1) → ℂ) (h : ∀ c ∈ U, ∑ i, φ c i * v i = 0) : v 0 = 0 := by
  let f : Fin (r+1) → Multiplicative U →* ℂ := fun i =>
    { toFun := fun c => φ c.toAdd.val i
      map_one' := p0 i
      map_mul' := fun c d => pm _ c.toAdd.property _ d.toAdd.property i }
  have fi : Function.Injective f := by
    intro i j eq
    by_contra ne
    obtain ⟨c,hc,p⟩ := ps i j ne
    exact p (DFunLike.congr_fun eq (Multiplicative.ofAdd (⟨c,hc⟩ : U)))
  have lin := (linearIndependent_monoidHom (Multiplicative U) ℂ).comp f fi
  apply (Fintype.linearIndependent_iff.mp lin v ?_ 0)
  funext c
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Pi.zero_apply]
  exact (Finset.sum_congr rfl (fun i _ => mul_comm (v i) (φ c.toAdd.val i))).trans
    (h _ c.toAdd.property)

private theorem oddPair {K : Type} [Field K] (bar : K ≃+* K) (a : K)
    (bb : ∀ x, bar (bar x) = x) (bn : ∃ z, bar z ≠ z) (na : a ≠ 0) (ba : bar a = a) :
    ∃ t, t + bar t = a ∧
      Function.Bijective (fun x : K × K => x.1 • ((1,t) : K × K) + x.2 • ((1,-bar t) : K × K)) := by
  obtain ⟨z,hz⟩ : ∃ z : K, z + bar z ≠ 0 := by
    by_contra! hn
    obtain ⟨z,ne⟩ := bn
    have eq := hn 1
    rw [map_one] at eq
    apply ne
    linear_combination hn z - z * eq
  let t := a * z / (z + bar z)
  have ht : t + bar t = a := by
    dsimp only [t]
    rw [map_div₀,map_mul,map_add,ba,bb,add_comm (bar z),← add_div,← mul_add,mul_div_cancel_right₀ _ hz]
  refine ⟨t,ht,?_⟩
  let g := fun p : K × K => ((p.2 + p.1 * bar t) / a, (p.1*t - p.2) / a)
  have inv : Function.LeftInverse g
      (fun x : K × K => x.1 • ((1,t) : K × K) + x.2 • ((1,-bar t) : K × K)) := by
    intro x
    ext <;> simp [g] <;> apply (div_eq_iff na).mpr <;> rw [← ht] <;> ring
  refine ⟨inv.injective,fun p => ⟨g p,?_⟩⟩
  ext <;> simp [g] <;> field_simp <;> rw [← ht] <;> ring

set_option maxHeartbeats 1250000 in
theorem Conjectures.LanglandsBridges.OddHermitianBesselRootExchange : (by
  classical
  exact
    ∀ (K : Type) [Field K] (bar : K ≃+* K) (a : K) (k : ℕ),
      (∀ x, bar (bar x) = x) → (∃ z, bar z ≠ z) → a ≠ 0 → bar a = a → 0 < k →
      let n := 2*k+1
      let m := n+k
      let tr := fun x : K => x + bar x
      let h := fun x y : K × K => bar x.1*y.2 + bar x.2*y.1
      let sign := fun i : ℕ => if i < k then (1 : K) else -1
      let skew := fun {d : ℕ} (x : Fin d → K) =>
        ∀ i j : Fin d, (i.val+j.val+1 = d → x i = -bar (x j))
      let size := fun j : ℕ => if j < n then j else m-j
      let X := fun j => Fin (size j + 1) → K
      let A := fun j => Fin (size j) → K
      let valid := fun j (x : X j) => (j < n → skew x)
      let coeff := fun j (x : X j) (i : Fin (size j)) =>
        if j < n then sign (n-1-j+i.val) * x i.castSucc else
          bar (x i.castSucc) - if hi : 0 < i.val then
            bar (x ⟨i.val-1, by omega⟩) else 0
      let matchChar := fun j (x : X j) (c : A j) =>
        valid j x ∧ ∀ y : A j, ((j < n → skew y) →
          tr (∑ i, coeff j x i * y i) = tr (∑ i, c i * y i))
      (∀ β : ℕ → K, ((∀ i, β i ≠ 0) →
        ∃ (b : ℕ → K) (u v : K × K),
          b 0 = 1 ∧ (∀ i, b (i+1) = sign i * β i * b i ∧ b i ≠ 0) ∧
          h u u = a ∧ h v v = -a ∧ h u v = 0 ∧ h v u = 0 ∧
          Function.Bijective (fun x : K × K => x.1 • u + x.2 • v))) ∧
      (∀ j : ℕ, (j < m → ∀ c : A j, ∃ x : X j, matchChar j x c)) ∧
      ∀ (G H : Type) [Group G] [Group H] [TopologicalSpace H]
        (Γ S T V : Subgroup G) (L N : Subgroup H) (p : H →* G)
        (f : G → ℂ) (χ₀ : ↥T → ℂ) (ξ : ↥V → ℂ) (η : ↥N → ℂ)
        (ds : (↥S → ℂ) → ℂ) (dt : (↥T → ℂ) → ℂ)
        (μ : (↥V → ℂ) → ℂ) (ν : (↥N → ℂ) → ℂ),
        let siegel := fun g : G =>
          dt (fun t => ds (fun s => f (s.val * t.val * g)) * (χ₀ t)⁻¹)
        let D := fun g : G => fun t : H =>
          μ (fun v => f (v.val * p t * g) * (ξ v)⁻¹)
        let principal := fun g => ν (fun y => D g y.val * (η y)⁻¹)
        (∀ γ ∈ Γ, ∀ g, f (γ*g) = f g) →
        (∀ γ ∈ L, p γ ∈ Γ ∧ ∃ t : ↥V ≃* ↥V,
          (∀ v : ↥V, v.val * p γ = p γ * (t v).val ∧ ξ (t v) = ξ v) ∧
          ∀ z, μ (z ∘ t) = μ z) →
        (∀ g t, ∃ U : Set H, IsOpen U ∧ t ∈ U ∧ ∀ w ∈ U, ∀ v : ↥V,
          f (v.val * p w * g) = f (v.val * p t * g)) →
        (∀ g, IsLocallyConstant (D g) ∧ ∀ γ ∈ L, ∀ t, D g (γ*t) = D g t) ∧
        ∀ (P C : ℕ → G → ℂ) (M : ℕ → Subgroup G)
          (χ : ∀ j, ↥(M j) → ℂ) (old : ∀ j, X j → G),
          (∃ g, siegel g ≠ 0) → P 0 = siegel → P m = principal →
          (∀ j : ℕ, (j < m →
            (∀ g (u : ↥(M j)), C j (u.val*g) = χ j u * C j g) ∧
            (∀ x : X j, (valid j x → old j x ∈ Γ ∧ ∀ g, C j (old j x*g) = C j g)) ∧
            (∀ g, ∃ (r : ℕ) (z : Fin r → G), 0 < r ∧
              (r : ℂ) * P j g = ∑ i, C j (z i * g)) ∧
            ∀ g, ∃ (r : ℕ) (z : Fin (r+1) → G) (U : AddSubgroup (A j))
              (φ : A j → Fin (r+1) → ℂ),
              z 0 = 1 ∧
              (∀ i, φ 0 i = 1) ∧
              (∀ c ∈ U, ∀ d ∈ U, ∀ i, φ (c+d) i = φ c i * φ d i) ∧
              (∀ i l, (i ≠ l → ∃ c ∈ U, φ c i ≠ φ c l)) ∧
              ∀ c ∈ U, ∀ x : X j, (matchChar j x c →
                ((r+1 : ℕ) : ℂ) * P (j+1) (old j x*g) =
                  (∑ i, C j (z i * (old j x*g))) ∧
                ∀ i, ∃ u : ↥(M j), z i * old j x = old j x * u.val * z i ∧
                  χ j u = φ c i))) →
          ∃ g : G, principal g ≠ 0) := by
  classical
  intro K _ bar a k bb bn na ba hk n m tr h sign skew size X A valid coeff matchChar
  have sn (i) : sign i ≠ 0 := by unfold sign;split <;> simp
  have bs (i) : bar (sign i) = sign i := by unfold sign;split <;> simp
  constructor
  · intro β nz
    let b := fun j => Nat.rec (motive:=fun _ => K) 1 (fun i v => sign i * β i * v) j
    have b0 (j) : b j ≠ 0 := by
      induction j with
      | zero => exact one_ne_zero
      | succ i ih => exact mul_ne_zero (mul_ne_zero (sn i) (nz i)) ih
    obtain ⟨t,ht,bij⟩ := oddPair bar a bb bn na ba
    refine ⟨b,(1,t),(1,-bar t),rfl,fun i => ⟨rfl,b0 i⟩,?_,?_,?_,?_,bij⟩
    all_goals simp [h,bb,← ht]
  have matchingAux (j : ℕ) (_ : j < m) (c : A j) : ∃ x : X j, matchChar j x c := by
    by_cases lt : j < n
    · let p := fun i => sign (n-1-j+i)
      let w : ℕ → K := Nat.rec 0 (fun i z =>
        if hi : i < size j then (c ⟨i,hi⟩ - p i * z) / p (size j - (i+1)) else 0)
      have eq (i : Fin (size j)) : c i = p i.val * w i.val + p i.rev.val * w (i.val+1) := by
        have t : w (i.val+1) = (c i - p i.val * w i.val)/p i.rev.val := by
          change (if hi : i.val < size j then (c ⟨i.val,hi⟩ - p i.val * w i.val) /
            p (size j - (i.val+1)) else 0) = _
          rw [dite_eq_left i.isLt,Fin.val_rev]
        rw [t,mul_div_cancel₀ _ (sn _),add_sub_cancel]
      let x : X j := fun i => w i.val - bar (w i.rev.val)
      refine ⟨x,?_,?_⟩
      · intro _ i l e
        have r : l = i.rev := Fin.ext (by rw [Fin.val_rev];omega)
        subst l
        simp [x,bb,Nat.sub_sub_self (Nat.le_of_lt_succ i.isLt)]
      intro y hy
      let u := fun i : Fin (size j) => p i.val * w i.val * y i
      let v := fun i : Fin (size j) => p i.rev.val * w (i.val+1) * y i
      have sum : (∑ i, c i*y i) = (∑ i, u i) + ∑ i, v i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [eq i,add_mul]
      have sum' : (∑ i, coeff j x i*y i) = (∑ i, u i) + bar (∑ i, v i) := by
        rw [map_sum,← Equiv.sum_comp (Fin.revPerm (n:=size j)) (fun i => bar (v i)),
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have rev : (i.castSucc.rev).val = i.rev.val+1 := by
          rw [Fin.val_rev,Fin.val_rev,Fin.val_castSucc];omega
        have yrev := hy lt i.rev i (by rw [Fin.val_rev];omega)
        dsimp only [u,v,coeff,x]
        rw [ite_eq_left lt,Fin.revPerm_apply,Fin.rev_rev,rev,yrev,map_mul,map_mul,map_neg,bb]
        change p i.val * _ * y i = _ + bar (p i.val) * _ * _
        rw [show bar (p i.val) = p i.val from bs _,Fin.val_castSucc]
        ring
      unfold tr
      rw [sum,sum',map_add,map_add,bb]
      ring
    · let w : ℕ → K := Nat.rec 0 (fun i z => if hi : i < size j then z + c ⟨i,hi⟩ else 0)
      let x : X j := fun i => bar (w (i.val+1))
      refine ⟨x,fun h => (lt h).elim,fun y _ => ?_⟩
      apply congrArg tr
      apply Finset.sum_congr rfl
      intro i _
      have e : w (i.val+1) = w i.val + c i := by
        change (if hi : i.val < size j then w i.val + c ⟨i.val,hi⟩ else 0) = _
        rw [dite_eq_left i.isLt]
      dsimp only [coeff,x]
      rw [ite_eq_right lt,Fin.val_castSucc,bb,e]
      split
      · next hi => rw [bb,Nat.sub_add_cancel hi,add_sub_cancel_left]
      · next hi => rw [show w i.val = 0 from by rw [show i.val = 0 by omega];rfl,zero_add,sub_zero]
  refine ⟨matchingAux,?_⟩
  intro G H _ _ _ Γ S T V L N p f χ₀ ξ η ds dt μ ν siegel D principal fg trans lc
  constructor
  · intro g
    constructor
    · rw [IsLocallyConstant.iff_exists_open]
      intro t
      obtain ⟨U,op,mem,he⟩ := lc g t
      exact ⟨U,op,mem,fun w hw => congrArg μ (funext fun v => by rw [he w hw])⟩
    intro γ hγ t
    obtain ⟨γg,e,ee,me⟩ := trans γ hγ
    unfold D
    refine Eq.trans ?_ (me (fun v => f (v.val * p t * g) * (ξ v)⁻¹))
    apply congrArg μ
    funext v
    rw [Function.comp_apply,map_mul,← mul_assoc,(ee v).1,mul_assoc,mul_assoc,fg _ γg,(ee v).2,mul_assoc]
  intro P C M χ old ne ez em step
  have U (j : ℕ) (hj : j ≤ m) : ∃ g, P j g ≠ 0 := by
    induction j with
    | zero => rwa [ez]
    | succ j ih =>
      obtain ⟨g,hg⟩ := ih (by omega)
      obtain ⟨cu,co,avg,chars⟩ := step j hj
      obtain ⟨r,z,rp,e⟩ := avg g
      have nc : ∃ y, C j y ≠ 0 := by
        by_contra! h0
        exact mul_ne_zero (Nat.cast_ne_zero.mpr rp.ne') hg (by simpa [h0] using e)
      obtain ⟨y,hy⟩ := nc
      obtain ⟨b,t,U,φ,t0,p0,pm,ps,exp⟩ := chars y
      by_contra! np
      have eq (c : A j) (hc : c ∈ U) : ∑ i, φ c i * C j (t i*y) = 0 := by
        obtain ⟨x,hx⟩ := matchingAux j hj c
        obtain ⟨sum,ex⟩ := exp c hc x hx
        rw [np,mul_zero] at sum
        refine Eq.trans ?_ sum.symm
        apply Finset.sum_congr rfl
        intro i _
        obtain ⟨u,hu,he⟩ := ex i
        rw [← mul_assoc,hu,mul_assoc,mul_assoc, (co _ hx.1).2,cu,he]
      exact hy (by simpa [t0] using oddSep U φ p0 pm ps (fun i => C j (t i*y)) eq)
  rw [← em]
  exact U m le_rfl
