import Mathlib

set_option maxHeartbeats 3500000 in
theorem Conjectures.LanglandsBridges.OppositeAxisCompactDetection : (by
  classical
  exact
    ∀ (E k : Type) [Field E] [CharZero E] [Field k] [IsAlgClosed k] [CharP k 2]
      (h : ℕ) (D : ℕ → ℕ → Matrix (Fin h) (Fin h) E),
      D 0 0 = 1 →
      (∀ a b, (2 : E) • D (a+1) b + D a (b+1) = D a b) →
      let W := fun m : ℕ => Fin m → Bool
      let count := fun {m : ℕ} (w : W m) =>
        (Finset.univ.filter (fun i => w i = true)).card
      let comp := fun {m : ℕ} (w : W m) => D (count w) (m-count w)
      let I := fun m d : ℕ => Fin h × Fin (Nat.choose m (d-m))
      (∀ m : ℕ, (∑ w : W m, ((2 : E) ^ count w) • comp w) = 1) ∧
      (∀ (m d : ℕ), 0 < m → m ≤ d → d ≤ 2*m →
        ∀ (t : W m → ℕ)
          (A : ∀ w : W m, Matrix (Fin (t w)) (I m d) E)
          (B : ∀ w : W m, Matrix (I m d) (Fin (t w)) E),
          (∀ w i j, (B w * A w) i j = if i.2 = j.2 then comp w i.1 j.1 else 0) →
          Nat.choose m (d-m) * h ≤ ∑ w, t w) ∧
      (0 < h → ∃ l : Bool, ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ 2 ≤ m ∧
        let R := comp (fun _ : Fin m => l)
        (∃ a b : Fin h → E,
          (∑ i, ∑ j, b i * R i j * a j) = 1 ∧
          ∀ (U V U' V' : Type)
            [AddCommGroup U] [Module E U] [AddCommGroup V] [Module E V]
            [AddCommGroup U'] [Module E U'] [AddCommGroup V'] [Module E V']
            (p : V →ₗ[E] U →ₗ[E] E) (q : V' →ₗ[E] U' →ₗ[E] E)
            (f : Fin h → U) (g : Fin h → V) (u : U →ₗ[E] U') (v : V →ₗ[E] V'),
            (∀ i j, p (g i) (f j) = R i j) →
            (∀ x y, q (v x) (u y) = p x y) →
            let s := ∑ i, a i • f i
            let t := ∑ i, b i • g i
            p t s = 1 ∧ q (v t) (u s) = 1) ∧
        let S := {x : Fin m → k | (∀ i, x i ≠ 0) ∧ (∑ i, x i) = 0}
        S.Nonempty ∧
        (∀ i : Fin m, ∀ y : Fin m → k, y i = 0 → (∀ j, j ≠ i → y j ≠ 0) →
          ((∑ j, y j) ≠ 0 ↔
            (∃! x : Fin m → k, x ∈ S ∧ (∀ j, j ≠ i → x j = y j)))) ∧
        (∀ (G : Type) [Group G] (X Y : k → G),
          X 0 = 1 → Y 0 = 1 →
          (∀ r s, X (r+s) = X r * X s ∧ Y (r+s) = Y r * Y s ∧ Commute (X r) (Y s)) →
          let last := fun z : Fin m → k =>
            (List.ofFn (fun j : Fin m => X (z j) * Y (z j))).prod
          (∀ z, last z = X (∑ j, z j) * Y (∑ j, z j)) ∧
          (∀ z ∈ S, last z = 1)))) := by
  classical
  intro E k _ _ _ _ _ h D hd recD W count comp I
  have cnt {m : ℕ} (w : W m) : count w = ∑ i, (if w i then 1 else 0 : ℕ) := by
    simp [count,Finset.sum_boole]
  have succ {m : ℕ} (b : Bool) (w : W m) :
      count (Fin.cons (α := fun _ => Bool) b w) = (if b then 1 else 0) + count w := by
    rw [cnt,Fin.sum_univ_succ,cnt w]
    simp
  have expand (m a b : ℕ) :
      (∑ w : W m, (2:E) ^ count w • D (a+count w) (b+(m-count w))) = D a b := by
    induction m generalizing a b with
    | zero => simp [W,count]
    | succ m ih =>
      rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)),Fintype.sum_prod_type,
        Fintype.sum_bool]
      simp only [Fin.consEquiv_apply,succ,Bool.false_eq_true, ↓reduceIte,zero_add]
      rw [←recD a b,←ih (a+1) b,←ih a (b+1),Finset.smul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro w _
        rw [pow_add,pow_one,mul_smul,←Nat.add_assoc,show m+1-(1+count w)=m-count w by omega]
      · apply Finset.sum_congr rfl
        intro w _
        have ht : count w ≤ m := by simpa using (Finset.card_filter_le
          (Finset.univ : Finset (Fin m)) (fun i => w i = true))
        rw [show b+(m+1-count w)=b+1+(m-count w) by omega]
  have tot (m : ℕ) : (∑ w : W m, (2:E) ^ count w • comp w) = 1 := by
    simpa only [comp,zero_add] using (expand m 0 0).trans hd
  refine ⟨tot,?_,?_⟩
  · intro m d _ _ _ t A B hBA
    let C : Matrix (I m d) (Σ w, Fin (t w)) E :=
      Matrix.of fun i z => (2:E)^count z.1 * B z.1 i z.2
    let L : Matrix (Σ w, Fin (t w)) (I m d) E :=
      Matrix.of fun z j => A z.1 z.2 j
    have eq : C * L = 1 := by
      ext ⟨i,u⟩ ⟨j,v⟩
      rw [Matrix.mul_apply,Fintype.sum_sigma]
      simp only [C,L,Matrix.of_apply,mul_assoc,←Finset.mul_sum,←Matrix.mul_apply,hBA]
      by_cases e : u=v
      · subst v
        have h := congrArg (fun T : Matrix (Fin h) (Fin h) E => T i j) (tot m)
        simpa [Matrix.sum_apply,Matrix.one_apply,Matrix.smul_apply] using h
      · simp [e]
    have hh := (Matrix.rank_mul_le_left C L).trans C.rank_le_card_width
    rw [eq,Matrix.rank_one] at hh
    simpa [I,Fintype.card_sigma,mul_comm] using hh
  intro hp
  have ax : ∃ l : Bool, ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ 2 ≤ m ∧
      comp (fun _ : Fin m => l) ≠ 0 := by
    by_contra! e
    obtain ⟨N,hN⟩ := e true
    obtain ⟨M,hM⟩ := e false
    let T := N+M+2
    have left (b a : ℕ) (ha : T ≤ a) : D a b = 0 := by
      induction b generalizing a with
      | zero => simpa [comp,count] using hN a (by omega) (by omega)
      | succ b ih =>
        have h := recD a b
        rw [ih _ (by omega),ih _ ha,smul_zero,zero_add] at h
        exact h
    have right (a b : ℕ) (hb : T ≤ b) : D a b = 0 := by
      induction a generalizing b with
      | zero => simpa [comp,count] using hM b (by omega) (by omega)
      | succ a ih =>
        have h := recD a b
        rw [ih _ (by omega),ih _ hb,add_zero] at h
        exact (smul_eq_zero.mp h).resolve_left (by norm_num)
    have hz (w : W (T+T)) : comp w = 0 := by
      by_cases q : T ≤ count w
      · exact left _ _ q
      · exact right _ _ (by omega)
    have eq := tot (T+T)
    rw [Finset.sum_eq_zero (fun w _ => by rw [hz,smul_zero])] at eq
    let _ : NeZero h := ⟨hp.ne'⟩
    exact zero_ne_one eq
  obtain ⟨l,hl⟩ := ax
  refine ⟨l,fun n => ?_⟩
  obtain ⟨m,hn,hm,hr⟩ := hl n
  refine ⟨m,hn,hm,?_⟩
  intro R
  have ex : ∃ i j, R i j ≠ 0 := by
    by_contra! H
    exact hr (Matrix.ext fun i j => H i j)
  obtain ⟨i,j,hij⟩ := ex
  let a : Fin h → E := fun q => if j = q then 1 else 0
  let b : Fin h → E := fun q => if i = q then (R i j)⁻¹ else 0
  have hsum : (∑ z, ∑ q, b z * R z q * a q) = 1 := by
    simp [a,b,mul_ite,ite_mul,hij]
  refine ⟨⟨a,b,hsum,?_⟩,?_⟩
  · intro U V U' V' _ _ _ _ _ _ _ _ p q f g u v hpq hmap s t
    suffices he : p t s = 1 from ⟨he,(hmap t s).trans he⟩
    unfold t s
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,hpq,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intros
    ring
  intro S
  have solve (i : Fin m) (y : Fin m → k) (hy : y i = 0) (hne : ∀ j, j ≠ i → y j ≠ 0) :
      (∑ j, y j) ≠ 0 ↔ (∃! x, x ∈ S ∧ ∀ j, j ≠ i → x j = y j) := by
    have sum (x : Fin m → k) (e : ∀ j, j ≠ i → x j = y j) :
        (∑ j, x j) = x i + ∑ j, y j := by
      rw [←Finset.add_sum_erase _ x (Finset.mem_univ i),
        ←Finset.add_sum_erase Finset.univ y (Finset.mem_univ i),hy,zero_add]
      exact congrArg (x i + ·) (Finset.sum_congr rfl fun j hj => e j (Finset.mem_erase.mp hj).1)
    constructor
    · intro H
      let x := Function.update y i (-(∑ j, y j))
      have eq : ∀ j, j ≠ i → x j = y j := fun j hj => Function.update_of_ne hj _ _
      refine ⟨x,⟨⟨?_,?_⟩,eq⟩,?_⟩
      · intro j
        by_cases e : j=i
        · simp [x,e,H]
        · rw [eq j e];exact hne j e
      · rw [sum x eq];simp [x]
      · rintro v ⟨hv,he⟩
        funext j
        by_cases e : j=i
        · subst j
          have hh := (sum v he).symm.trans hv.2
          simpa [x] using (eq_neg_of_add_eq_zero_left hh)
        · exact (he j e).trans (eq j e).symm
    · rintro ⟨x,⟨hx,he⟩,_⟩ H
      have hh := (sum x he).symm.trans hx.2
      rw [H,add_zero] at hh
      exact hx.1 i hh
  refine ⟨?_,solve,?_⟩
  · let i : Fin m := ⟨0,by omega⟩
    let j : Fin m := ⟨1,by omega⟩
    have hji : j ≠ i := by simp [j,i]
    let v : Fin m → k := fun q => if q=i then 0 else 1
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
      ({0,-(∑ q ∈ Finset.univ \ {j}, v q)} : Finset k)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ht
    let y := Function.update v j t
    have h0 : y i = 0 := by simp [y,hji.symm,v]
    have hn (q : Fin m) (e : q ≠ i) : y q ≠ 0 := by
      by_cases eq : q=j
      · simp [y,eq,ht.1]
      · simp [y,v,e,eq]
    have hy : (∑ q, y q) ≠ 0 := by
      rw [show y = _ from rfl,Finset.sum_update_of_mem (Finset.mem_univ j)]
      exact fun e => ht.2 (eq_neg_of_add_eq_zero_left e)
    obtain ⟨z,hz,_⟩ := (solve i y h0 hn).mp hy
    exact ⟨z,hz.1⟩
  · intro G _ X Y hx hy add last
    have fold (d : ℕ) (z : Fin d → k) :
        (List.ofFn (fun j => X (z j) * Y (z j))).prod = X (∑ j, z j) * Y (∑ j, z j) := by
      induction d with
      | zero => simp [hx,hy]
      | succ d ih =>
        rw [List.ofFn_succ,List.prod_cons,ih (fun j => z j.succ),Fin.sum_univ_succ,
          (add _ _).1,(add _ _).2.1]
        rw [mul_assoc,←mul_assoc (Y _),←(add _ _).2.2.eq,mul_assoc,←mul_assoc]
    refine ⟨fold m,fun z hz => ?_⟩
    rw [show last z = _ from fold m z,hz.2,hx,hy,mul_one]
