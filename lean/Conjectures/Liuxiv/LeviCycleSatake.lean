import Mathlib

noncomputable section
namespace LeviSat
open Matrix Polynomial
variable {K W B : Type} [NormedField K] [Group W] [TopologicalSpace W]
    [Fintype B] [DecidableEq B] {m : ℕ}
abbrev J (B : Type) (m : ℕ) := B × Fin m
abbrev Mat (B : Type) (m : ℕ) (K : Type) := Matrix (J B m) (J B m) K
def shape (p : Equiv.Perm B) (x : Mat B m K) :=
  ∀ i j : J B m, x i j ≠ 0 → i.1 = p j.1
def Z (m : ℕ) (c : B → Kˣ) (e : ℤ) : Mat B m K :=
  Matrix.diagonal (fun i : J B m => ((c i.1 ^ e).val : K))
def E {D : Type} [Fintype D] [DecidableEq D] (A : Matrix D D K)
    (t : Polynomial K) := (1 - t • A.map (Polynomial.C (R := K))).det


section Elimination
variable {R D : Type} [CommRing R] [Fintype D] [DecidableEq D]
theorem detTri (A : Matrix D D R) (dep : D → ℕ)
    (h : ∀ i j, dep i ≤ dep j → A i j = (1 : Matrix D D R) i j) : A.det = 1 := by
  let b : D → ℕᵒᵈ := fun i => OrderDual.toDual (dep i)
  have ht : A.BlockTriangular b := by
    intro i j e
    have lt : dep i < dep j := e
    rw [h _ _ lt.le, Matrix.one_apply_ne (ne_of_apply_ne dep lt.ne)]
  rw [ht.det]
  apply Finset.prod_eq_one
  intro x _
  have hb : A.toSquareBlock b x = 1 := by
    ext i j
    change A i.val j.val = _
    have he : dep i.val = dep j.val := congrArg OrderDual.ofDual (i.2.trans j.2.symm)
    rw [h _ _ he.le, Matrix.one_apply, Matrix.one_apply]
    simp [Subtype.ext_iff]
  rw [hb, Matrix.det_one]

theorem detCut (T : Matrix D D R) (start : D → Prop) [DecidablePred start]
    (dep len : D → ℕ)
    (h0 : ∀ i, start i → 0 < len i)
    (h1 : ∀ i, start i → ∀ j, start j → ∀ k : ℕ, 0 < k → k < len i → (T ^ k) i j = 0)
    (h2 : ∀ i, start i → ∀ j, ¬ start j → (T ^ len i) i j = 0)
    (h3 : ∀ i, ¬ start i → ∀ j, T i j ≠ 0 → dep j < dep i) :
    (1 - T).det = (1 - Matrix.of (fun i j : Subtype start =>
      (T ^ len i.val) i.val j.val)).det := by
  let Q : Matrix D D R := Matrix.of fun i j =>
    if start i then (∑ r ∈ Finset.range (len i), T ^ r) i j else (1 : Matrix D D R) i j
  have q0 (i : D) (hi : ¬ start i) (j : D) : Q i j = (1 : Matrix D D R) i j := by
    simp [Q, hi]
  have q1 (i : D) (hi : start i) (j : D) (hj : start j) :
      Q i j = (1 : Matrix D D R) i j := by
    simp only [Q, of_apply, ite_eq_left hi, Matrix.sum_apply]
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (h0 i hi))]
    · rw [pow_zero]
    · intro k hk ne
      exact h1 i hi j hj k (Nat.pos_of_ne_zero ne) (Finset.mem_range.mp hk)
  have qdet : Q.det = 1 := by
    apply detTri Q (fun i => if start i then 1 else 0)
    intro i j he
    by_cases hi : start i
    · by_cases hj : start j
      · exact q1 i hi j hj
      · simp [hi, hj] at he
    · exact q0 i hi j
  let U := Q * (1 - T)
  have u1 (i : D) (hi : start i) (j : D) :
      U i j = (1 - T ^ len i) i j := by
    have hf : U i j = ((∑ r ∈ Finset.range (len i), T ^ r) * (1-T)) i j := by
      simp only [U, Matrix.mul_apply, Q, of_apply, ite_eq_left hi]
    rw [hf, geom_sum_mul_neg]
  have u0 (i : D) (hi : ¬ start i) (j : D) : U i j = (1-T) i j := by
    calc
      _ = ((1 : Matrix D D R) * (1-T)) i j := by simp only [U, Matrix.mul_apply, q0 i hi]
      _ = _ := by rw [one_mul]
  have he : U.det = (1 - T).det := by unfold U; rw [Matrix.det_mul, qdet, one_mul]
  rw [← he, Matrix.twoBlockTriangular_det' U start]
  · have hu : U.toSquareBlockProp start =
        1 - Matrix.of (fun i j : Subtype start => (T ^ len i.val) i.val j.val) := by
      ext i j
      change U i.val j.val = _
      rw [u1 _ i.property]
      simp [Matrix.one_apply, Subtype.ext_iff]
    have hv : (U.toSquareBlockProp (fun i => ¬start i)).det = 1 := by
      apply detTri _ (fun i => dep i.val)
      intro i j h
      change U i.val j.val = _
      rw [u0 _ i.property]
      have ht : T i.val j.val = 0 := by
        by_contra ne
        exact h.not_gt (h3 i.val i.property j.val ne)
      simp [ht, Matrix.one_apply, Subtype.ext_iff]
    rw [hu, hv, mul_one]
  · intro i hi j hj
    rw [u1 i hi, Matrix.sub_apply, h2 i hi j hj, Matrix.one_apply_ne (by rintro rfl; contradiction), sub_zero]
end Elimination


section Orbit
variable {R C : Type} [CommRing R]

theorem supPow (p : Equiv.Perm B) (T : Mat B m R)
    (h : ∀ i j, T i j ≠ 0 → i.1 = p j.1) (r : ℕ) :
    ∀ i j, (T ^ r) i j ≠ 0 → i.1 = (p ^ r) j.1 := by
  induction r with
  | zero =>
    intro i j hn
    rw [pow_zero] at hn ⊢
    by_cases he : i = j
    · simp [he]
    · exact False.elim (hn (Matrix.one_apply_ne he))
  | succ r ih =>
    intro i j hn
    rw [pow_succ', Matrix.mul_apply] at hn
    obtain ⟨k,_,hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    rw [pow_succ',Equiv.Perm.mul_apply, h i k (left_ne_zero_of_mul hk),
      ih k j (right_ne_zero_of_mul hk)]

theorem factor (p : Equiv.Perm B) (T : Mat B m R)
    (h : ∀ i j, T i j ≠ 0 → i.1 = p j.1) [Fintype C] (b : C → B) (l : C → ℕ)
    (hl : ∀ a, 0 < l a ∧ (p ^ l a) (b a) = b a)
    (hbij : Function.Bijective (fun a : (i : C) × Fin (l i) => (p ^ a.2.val) (b a.1))) :
    (1 - T).det = ∏ a : C, (1 - (T ^ l a).submatrix (fun i => (b a, i))
      (fun i => (b a, i))).det := by
  classical
  let e : ((i : C) × Fin (l i)) ≃ B := Equiv.ofBijective _ hbij
  let dep : J B m → ℕ := fun i => (e.symm i.1).2.val
  let len : J B m → ℕ := fun i => l (e.symm i.1).1
  let H : J B m → Prop := fun i => ∃ a, b a = i.1
  have coor (a : C) (k : ℕ) (hk : k < l a) :
      e.symm ((p ^ k) (b a)) = ⟨a,⟨k,hk⟩⟩ := e.symm_apply_apply ⟨a,⟨k,hk⟩⟩
  have root (a : C) : e.symm (b a) = ⟨a,⟨0,(hl a).1⟩⟩ := by
    simpa using coor a 0 (hl a).1
  have inj : Function.Injective b := by
    intro a c eq
    have hh := congrArg (fun x => (e.symm x).1) eq
    simpa [root] using hh
  have row (a : C) (i : J B m) (hi : b a = i.1) (j : J B m)
      (hn : (T ^ len i) i j ≠ 0) : b a = j.1 := by
    have ht := supPow p T h _ i j hn
    have li : len i = l a := by simp [len, ← hi, root]
    rw [li, ← hi] at ht
    exact (p ^ l a).injective ((hl a).2.trans ht)
  have h0 (i : J B m) (hi : H i) : 0 < len i := (hl _).1
  have h1 (i : J B m) (hi : H i) (j : J B m) (hj : H j)
      (k : ℕ) (hk : 0 < k) (hs : k < len i) : (T ^ k) i j = 0 := by
    obtain ⟨a,ha⟩ := hi
    obtain ⟨c,hc⟩ := hj
    have li : len i = l a := by simp [len, ← ha, root]
    rw [li] at hs
    by_contra hn
    have ht := supPow p T h k i j hn
    rw [← ha,← hc] at ht
    have hh : (p ^ (l a - k)) (b a) = b c := by
      apply (p ^ k).injective
      rw [← Equiv.Perm.mul_apply,← pow_add, Nat.add_sub_of_le hs.le, (hl a).2, ht]
    have hh' := (coor a (l a-k) (by omega)).symm.trans ((congrArg e.symm hh).trans (root c))
    have hka : l a - k = 0 := congrArg (fun x : (v : C) × Fin (l v) => x.2.val) hh'
    omega
  have h2 (i : J B m) (hi : H i) (j : J B m) (hj : ¬H j) :
      (T ^ len i) i j = 0 := by
    obtain ⟨a,ha⟩ := hi
    by_contra hn
    exact hj ⟨a,row a i ha j hn⟩
  have h3 (i : J B m) (hi : ¬H i) (j : J B m) (hn : T i j ≠ 0) : dep j < dep i := by
    let a := (e.symm i.1).1
    let k := (e.symm i.1).2.val
    have hk : k < l a := (e.symm i.1).2.isLt
    have hx : (p ^ k) (b a) = i.1 := e.apply_symm_apply i.1
    have hp : k ≠ 0 := by
      intro eq
      apply hi
      exact ⟨a,by simpa [eq] using hx⟩
    have hj : j.1 = (p ^ (k-1)) (b a) := by
      apply p.injective
      rw [← h i j hn, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega), hx]
    change (e.symm j.1).2.val < k
    rw [hj, coor a _ (by omega)]
    simp only
    omega
  rw [detCut T H dep len h0 h1 h2 h3]

  let f : Fin m × C → Subtype H := fun x => ⟨(b x.2,x.1), x.2,rfl⟩
  have fb : Function.Bijective f := by
    constructor
    · rintro ⟨i,a⟩ ⟨j,c⟩ he
      simp [f,Subtype.ext_iff,inj.eq_iff] at he
      exact Prod.ext he.2 he.1
    · rintro ⟨⟨x,i⟩,a,(ha : b a = x)⟩
      exact ⟨(i,a),Subtype.ext (Prod.ext ha rfl)⟩
  let u := Equiv.ofBijective f fb
  rw [← Matrix.det_submatrix_equiv_self u, ← Matrix.det_blockDiagonal]
  congr 1
  ext ⟨i,a⟩ ⟨j,c⟩
  have la : len (b a,i) = l a := by simp [len,root]
  by_cases hac : a = c
  · subst c
    simp [Matrix.blockDiagonal_apply,u,f,Matrix.one_apply,Subtype.ext_iff,la]
  · have hbc : b a ≠ b c := inj.ne hac
    have hz : (T ^ len (b a,i)) (b a,i) (b c,j) = 0 := by
      by_contra ht
      exact hbc (row a (b a,i) rfl (b c,j) ht)
    simp [Matrix.blockDiagonal_apply,u,f,hbc,hac,hz,Subtype.ext_iff]
end Orbit

omit [Fintype B] [DecidableEq B] in
theorem wsInv (σ : Equiv.Perm B) (c : B → Kˣ) (hc : ∀ b, c (σ b) = c b)
    (d : ℤ) (b : B) : c ((σ ^ d) b) = c b := by
  have hn (k : ℕ) (x : B) : c ((σ ^ k) x) = c x := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hc, ih]
  cases d with
  | ofNat n => simpa using hn n b
  | negSucc n =>
    rw [zpow_negSucc]
    exact (hn (n+1) ((σ^(n+1))⁻¹ b)).symm.trans (congrArg c ((σ^(n+1)).apply_symm_apply b))

theorem wsComm (c : B → Kˣ) (p : Equiv.Perm B) (hc : ∀ b, c (p b) = c b)
    (d : ℤ) (A : Mat B m K) (h : shape p A) : A * Z m c d = Z m c d * A := by
  ext i j
  rw [Z, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : A i j = 0
  · rw [hij,zero_mul,mul_zero]
  · rw [h i j hij,hc,mul_comm]

theorem wsTwist (m : ℕ) (σ : Equiv.Perm B) (deg : W →* Multiplicative ℤ) (c : B → Kˣ)
    (ho : ∀ w, IsOpen {u | deg u = deg w}) (hc : ∀ b, c (σ b) = c b)
    (ρ : W →* Mat B m K) (hr : Continuous ρ) (hs : ∀ w, shape (σ ^ (deg w).toAdd) (ρ w)) :
    ∃ τ : W →* Mat B m K, Continuous τ ∧ (∀ w, τ w = Z m c (deg w).toAdd * ρ w) ∧
      (∀ w, (deg w).toAdd = 0 → τ w = ρ w) ∧
      ∀ (w : W) (S P : Mat B m K), IsUnit P → shape 1 P → P * ρ w = S * P →
        P * τ w = (Z m c (deg w).toAdd * S) * P := by
  have h0 : Z m c 0 = 1 := by simp [Z]
  have hadd (d e : ℤ) : Z m c (d+e) = Z m c d * Z m c e := by
    have hw (b : B) : c b ^ (d+e) = c b ^ d * c b ^ e := zpow_add (c b) d e
    simp only [Z, Matrix.diagonal_mul_diagonal,hw,Units.val_mul]
  let τ : W →* Mat B m K :=
    { toFun := fun w => Z m c (deg w).toAdd * ρ w
      map_one' := by
        rw [map_one deg,map_one ρ]
        change Z m c 0 * 1 = 1
        rw [h0,one_mul]
      map_mul' := by
        intro w u
        rw [map_mul deg,map_mul ρ]
        change Z m c ((deg w).toAdd + (deg u).toAdd) * (ρ w * ρ u) = _
        rw [hadd,mul_assoc,mul_assoc,← mul_assoc (ρ w),
          wsComm c _ (wsInv σ c hc _) _ _ (hs w),mul_assoc] }
  refine ⟨τ,?_,fun w => rfl,?_,?_⟩
  · have hz : Continuous (fun w => Z m c (deg w).toAdd) := by
      rw [continuous_iff_continuousAt]
      intro w
      apply (continuousAt_const (y := Z m c (deg w).toAdd)).congr
      filter_upwards [(ho w).mem_nhds (show w ∈ {u | deg u = deg w} from rfl)] with u hu
      change deg u = deg w at hu
      rw [hu]
    exact hz.mul hr
  · intro w hw
    change Z m c (deg w).toAdd * ρ w = _
    rw [hw,h0,one_mul]
  · intro w S P _ hP hp
    change P * (Z m c (deg w).toAdd * ρ w) = _
    rw [← mul_assoc,wsComm c 1 (fun _ => rfl) _ _ hP,mul_assoc,hp,mul_assoc]

section

theorem ocDiag (p : Equiv.Perm B) (A : Mat B m K) (ha : shape p A)
    (u : B → K) : diagonal (fun i : J B m => u i.1) * A =
      A * diagonal (fun i : J B m => u (p i.1)) := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases hij : A i j = 0
  · rw [hij, mul_zero, zero_mul]
  · rw [ha i j hij, mul_comm]

theorem ocShape (p : Equiv.Perm B) (A S P : Mat B m K) (hu : IsUnit P)
    (hs : shape 1 P) (ha : shape p A) (he : P*A=S*P) : shape p S := by
  let D (u : B → K) : Mat B m K := diagonal (fun i => u i.1)
  have hh (u : B → K) : D u * P = P * D u := ocDiag 1 P hs u
  have h (u : B → K) : D u * S = S * D (u ∘ p) := by
    apply hu.mul_right_cancel
    calc
      D u * S * P = D u * (P * A) := by rw [mul_assoc, he]
      _ = P * (A * D (u ∘ p)) := by
        rw [← mul_assoc, hh, mul_assoc, show D u * A = A * D (u ∘ p) from ocDiag p A ha u]
      _ = S * D (u ∘ p) * P := by rw [← mul_assoc, he, mul_assoc, ← hh, mul_assoc]
  intro i j hij
  by_contra hne
  have hv := congrArg (fun M : Mat B m K => M i j) (h (fun b => if b = p j.1 then 1 else 0))
  simp only [D, diagonal_mul, mul_diagonal, Function.comp_apply, hne, ite_false, zero_mul,
    ite_true, mul_one] at hv
  exact hij hv.symm

theorem ocE (A S P : Mat B m K) (hu : IsUnit P) (he : P*A=S*P) (t : Polynomial K) :
    E A t = E S t := by
  let f := (Polynomial.C (R := K)).mapMatrix (m := J B m)
  have hf : f P * f A = f S * f P := by rw [← map_mul, ← map_mul, he]
  have h : f P * (1 - t • f A) = (1 - t • f S) * f P := by
    rw [mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, hf]
  have hd := congrArg Matrix.det h
  rw [det_mul, det_mul, mul_comm _ (f P).det] at hd
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (hu.map f)).mul_left_cancel hd

theorem ocRet (p : Equiv.Perm B) (c : B → Kˣ) (d : ℤ) (hc : ∀ b, c (p b) = c b)
    (S : Mat B m K) (hs : shape p S) (t : Polynomial K) (n : ℕ) (b : B) :
    (let j := fun i : Fin m => (b,i)
     (1 - ((t • (Z m c d * S).map (Polynomial.C (R := K))) ^ n).submatrix j j).det =
       E ((S ^ n).submatrix j j) (Polynomial.C ((c b ^ d).val ^ n) * t ^ n)) := by
  have hcomm : Commute (Z m c d) S := by
    change Z m c d * S = S * Z m c d
    simpa only [Z, hc] using ocDiag p S hs (fun b => (c b ^ d).val)
  intro j
  rw [smul_pow t ((Z m c d * S).map (Polynomial.C (R := K))) n, ← Matrix.map_pow, hcomm.mul_pow]
  unfold E
  congr 2
  apply Matrix.ext
  intro i l
  simp only [Z, diagonal_pow, submatrix_apply, Matrix.map_apply, Matrix.smul_apply,
    diagonal_mul, Pi.pow_apply, j, smul_eq_mul, map_mul]
  ac_rfl

end

end LeviSat
end

theorem Conjectures.Liuxiv.LeviCycleSatake : (∀ (K W B : Type) [NormedField K] [Group W] [TopologicalSpace W]
    [Fintype B] [DecidableEq B] (m : ℕ) (σ : Equiv.Perm B)
    (deg : W →* Multiplicative ℤ) (c : B → Kˣ),
    (∀ w, IsOpen {u | deg u = deg w}) → (∀ b, c (σ b) = c b) →
    let I := Fin m
    let J := B × I
    let M := Matrix J J K
    let d := fun w => (deg w).toAdd
    let shape := fun (p : Equiv.Perm B) (x : M) =>
      ∀ i j : J, x i j ≠ 0 → i.1 = p j.1
    let Z := fun e : ℤ => Matrix.diagonal (fun i : J => ((c i.1 ^ e).val : K))
    let E := fun {D : Type} [Fintype D] [DecidableEq D] (A : Matrix D D K)
      (t : Polynomial K) => (1 - t • A.map (Polynomial.C (R := K))).det
    ∀ ρ : W →* M, Continuous ρ → (∀ w, shape (σ ^ d w) (ρ w)) →
      ∃ τ : W →* M, Continuous τ ∧ (∀ w, τ w = Z (d w) * ρ w) ∧
        (∀ w, d w = 0 → τ w = ρ w) ∧
        ∀ (w : W) (S P : M), IsUnit P → shape 1 P → P * ρ w = S * P →
          P * τ w = (Z (d w) * S) * P ∧
          ∀ (C : Type) [Fintype C] (b : C → B) (l : C → ℕ),
            let p := σ ^ d w
            (∀ a, 0 < l a ∧ (p ^ l a) (b a) = b a) →
            Function.Bijective (fun a : (i : C) × Fin (l i) => (p ^ a.2.val) (b a.1)) →
            ∀ t : Polynomial K,
              E (τ w) t = ∏ a : C,
                let j := fun i : I => (b a, i)
                E ((S ^ l a).submatrix j j)
                  (Polynomial.C ((c (b a) ^ d w).val ^ l a) * t ^ l a)) := by
  intro K W B _ _ _ _ _ m σ deg c ho hc I J M d shape Z E ρ hr hs
  obtain ⟨τ,hcτ,hτ,h0,ht⟩ := LeviSat.wsTwist m σ deg c ho hc ρ hr hs
  refine ⟨τ,hcτ,hτ,h0,?_⟩
  intro w S P hu hP he
  have hh := ht w S P hu hP he
  refine ⟨hh,?_⟩
  intro C _ b l p hl hbij t
  have hS := LeviSat.ocShape p (ρ w) S P hu hP (hs w) he
  let T : LeviSat.Mat B m (Polynomial K) := t • (LeviSat.Z m c (d w) * S).map (Polynomial.C (R := K))
  have hf : ∀ i j, T i j ≠ 0 → i.1 = p j.1 := by
    intro i j hn
    apply hS
    intro hz
    have hz' : (LeviSat.Z m c (d w) * (S : LeviSat.Mat B m K)) i j = 0 := by
      unfold LeviSat.Z
      rw [Matrix.diagonal_mul,hz,mul_zero]
    exact hn (by simp only [T,Matrix.smul_apply,Matrix.map_apply,hz',map_zero,smul_zero])
  refine (LeviSat.ocE _ _ _ hu hh t).trans ((LeviSat.factor p T hf b l hl hbij).trans ?_)
  exact Finset.prod_congr rfl fun a _ =>
    LeviSat.ocRet p c (d w) (LeviSat.wsInv σ c hc (d w)) S hS t (l a) (b a)
