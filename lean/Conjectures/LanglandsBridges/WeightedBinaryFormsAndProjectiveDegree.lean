import Mathlib

theorem Conjectures.LanglandsBridges.WeightedBinaryFormsAndProjectiveDegree : (by
  classical
  exact
    ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [CharZero E]
      (n m a H d : ℕ) (b : Fin n → ℕ) (ζ : kˣ)
      (P : Fin n → MvPolynomial (Fin 2) k),
      (m = 1 ∨ m = 2) → 1 < a → 0 < H → m * a ∣ H →
      0 < d → (∀ i, 0 < b i) → orderOf ζ = m * a →
      let V := Fin 2 → k
      let R := Fin n → k
      let value := fun v : V => fun i : Fin n => MvPolynomial.eval v (P i)
      let scale := fun (t : kˣ) (w : R) =>
        fun i : Fin n => (t : k) ^ (H * b i) * w i
      let rot := fun v : V => (![ (ζ : k) * v 0, v 1 ] : V)
      let Q := fun v : V => value (fun i => v i ^ H)
      (∀ (v : V) (t : k) (i : Fin n), value (t • v) i = t ^ (d * b i) * value v i) →
      (∀ v : V, (v ≠ 0 → value v ≠ 0)) →
      ∀ (r : Bool → ℕ),
        let W := fun i : Bool => Fin (r i) → E
        ∀ (T : ∀ i : Bool, kˣ → R → Module.End E (W i))
          (F : ∀ i : Bool, V → (W i ≃ₗ[E] W i))
          (C : ∀ i : Bool, Module.End E (W i)),
          r false ≠ r true →
          (∀ (w : R) (t : kˣ),
            (w ≠ 0 → t ^ (m * a) = 1 → t ^ m ≠ 1 →
              LinearMap.trace E (W false) (T false t w) =
                LinearMap.trace E (W true) (T true t w))) →
          (∀ (v : V) (t : kˣ), (v ≠ 0 → Q ((t : k) • v) = scale (t ^ d) (Q v) →
            ∀ i x, F i ((t : k) • v) x = T i (t ^ d) (Q v) (F i v x))) →
          (∀ v : V, (v ≠ 0 → Q (rot v) = Q v →
            ∀ i x, F i (rot v) (C i x) = F i v x)) →
          (∀ v : V, (v ≠ 0 → Q v ≠ 0 ∧ Q (rot v) = Q v ∧
            ∀ t : kˣ, Q ((t : k) • v) = scale (t ^ d) (Q v))) ∧
          (∀ i, C i = 1) ∧
          (∀ i, T i (ζ ^ d) (Q ![1, 0]) = 1) ∧ a ∣ d) := by
  classical
  intro k E _ _ _ _ n m a H d b ζ P hm _ hH hdiv _ _ hz V R value scale rot Q
    hv hn r W T F C hr ht hf hc
  have hzH : (ζ : k)^H = 1 := by
    have h := orderOf_dvd_iff_pow_eq_one.mp (show orderOf ζ ∣ H by rwa [hz])
    exact congrArg (fun u : kˣ => (u : k)) h
  have he (v : V) : Q (rot v) = Q v := by
    apply congrArg value
    funext i
    fin_cases i <;> simp [rot,mul_pow,hzH]
  have hs (v : V) (t : kˣ) : Q ((t : k) • v) = scale (t ^ d) (Q v) := by
    have h : (fun i => ((t : k) * v i) ^ H) = (t : k)^H • (fun i => v i ^ H) := by
      funext i
      exact mul_pow _ _ _
    funext i
    change value (fun j => ((t : k) * v j)^H) i = (↑(t^d) : k)^(H * b i) * Q v i
    rw [h,hv,Units.val_pow_eq_pow_val,← pow_mul,← pow_mul,show H*(d*b i)=d*(H*b i) by ring]
  have nz (v : V) (h : v ≠ 0) : Q v ≠ 0 := by
    apply hn
    intro hw
    apply h
    funext i
    exact (pow_eq_zero_iff hH.ne').mp (show v i ^ H = 0 from congrFun hw i)
  have hy : (![0,1] : V) ≠ 0 := fun e => one_ne_zero (congrFun e 1)
  have hx : (![1,0] : V) ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  have cy : rot ![0,1] = ![0,1] := by simp [rot]
  have cx : rot ![1,0] = (ζ : k) • ![1,0] := by
    funext i
    fin_cases i <;> simp [rot]
  have c1 (i : Bool) : C i = 1 := by
    apply LinearMap.ext
    intro x
    change C i x = x
    apply (F i ![0,1]).injective
    simpa only [cy] using hc _ hy (he _) i x
  have t1 (i : Bool) : T i (ζ ^ d) (Q ![1,0]) = 1 := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (F i ![1,0]).surjective y
    have e := hc _ hx (he _) i x
    rw [cx,c1,one_apply_eq_self,hf _ _ hx (hs _ _)] at e
    exact e
  refine ⟨fun v h => ⟨nz _ h,he v,hs v⟩,c1,t1,?_⟩
  have hma : (ζ ^ d)^(m*a) = 1 := by
    rw [← hz, ← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have hzm : (ζ ^ d)^m = 1 := by
    by_contra h
    have heq := ht _ _ (nz _ hx) hma h
    rw [t1,t1] at heq
    apply hr
    simpa [W, LinearMap.trace_one] using heq
  have hz' := orderOf_dvd_iff_pow_eq_one.mpr (show ζ ^ (d*m) = 1 by rwa [pow_mul])
  rw [hz,mul_comm d m] at hz'
  exact Nat.dvd_of_mul_dvd_mul_left (by omega) hz'
