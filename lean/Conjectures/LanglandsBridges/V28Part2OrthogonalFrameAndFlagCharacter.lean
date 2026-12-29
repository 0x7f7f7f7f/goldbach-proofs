import Mathlib

namespace OF
variable {K : Type} [CommRing K]

private lemma frame_two (U V : K × K) (hd : IsUnit (U.1*V.2-U.2*V.1)) :
    Function.Bijective (fun p : K × K => p.1 • U + p.2 • V) := by
  obtain ⟨δ,hδ⟩ := isUnit_iff_exists_inv.mp hd
  let g : K × K → K × K := fun y =>
    ((y.1*V.2-y.2*V.1)*δ,(y.2*U.1-y.1*U.2)*δ)
  have hleft : Function.LeftInverse g (fun p : K × K => p.1 • U + p.2 • V) := by
    intro p
    apply Prod.ext <;> simp [g] <;> first | linear_combination p.1*hδ | linear_combination p.2*hδ
  have hright : Function.RightInverse g (fun p : K × K => p.1 • U + p.2 • V) := by
    intro p
    apply Prod.ext <;> simp [g] <;> first | linear_combination p.1*hδ | linear_combination p.2*hδ
  exact ⟨hleft.injective,hright.surjective⟩

private lemma frame_product {n : ℕ} (col : Bool × Fin n → K × K)
    (hd : ∀ i, IsUnit ((col (false,i)).1*(col (true,i)).2 -
                       (col (false,i)).2*(col (true,i)).1)) :
    Function.Bijective (fun (v : Bool × Fin n → K) (i : Fin n) =>
      v (false,i) • col (false,i) + v (true,i) • col (true,i)) := by
  have h i := frame_two _ _ (hd i)
  constructor
  · intro x y he
    have hh (i : Fin n) : (x (false,i),x (true,i)) = (y (false,i),y (true,i)) :=
      (h i).injective (congrFun he i)
    funext ⟨b,i⟩
    cases b
    · exact congrArg Prod.fst (hh i)
    · exact congrArg Prod.snd (hh i)
  · intro w
    choose v hv using fun i => (h i).surjective (w i)
    exact ⟨fun p => if p.1 then (v p.2).2 else (v p.2).1, funext hv⟩

private lemma frame_sign (m : ℕ) : (-1 : K)^m * (-1 : K)^m = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

private lemma frame_even (n m : ℕ) (h : n+1 = 2*m) : (-1 : K)^(n-1) = 1 := by
  rw [show n-1 = (m-1)+(m-1) by omega,pow_add,frame_sign]

private lemma frame_odd (n m : ℕ) (h : n = 2*m) (hn : 2 ≤ n) : (-1 : K)^(n-1) = -1 := by
  rw [show n-1 = (m-1)+(m-1)+1 by omega,pow_succ,pow_add,frame_sign,one_mul]

private lemma frame_expand (bar : K ≃+* K) (eps : K)
    (plane : K × K → K × K → K)
    (hep : ∀ x y, plane x y = bar x.1 * y.2 + eps * bar x.2 * y.1)
    (u v u' v' : K × K) (a b c d : K)
    (h1 : plane u v' = 0) (h2 : plane v u' = 0) :
    plane (a • u + b • v) (c • u' + d • v') =
    bar a * plane u u' * c + bar b * plane v v' * d := by
  simp [hep] at h1 h2 ⊢
  linear_combination (bar a*d)*h1 + (bar b*c)*h2

end OF

set_option maxHeartbeats 2000000 in
lemma OF.frame : (by
  classical
  exact
    ∀ (n : ℕ) (K : Type) [CommRing K] (bar : K ≃+* K) (z : K),
      2 ≤ n → (∀ x, bar (bar x) = x) →
      let l := (n+1)/2
      let k := n-l
      let eps : K := (-1)^(n-1)
      let r : K := (-1)^l
      z + bar z = eps * r →
      let I := Bool × Fin n
      let V := I → K
      let M := Matrix I I K
      let rev := fun i : Fin n => (⟨n-1-i.val, by omega⟩ : Fin n)
      let c := fun i : Fin n => (false,i)
      let d := fun i : Fin n => (true,i)
      let sig := fun i : Fin n => (-1 : K)^(l-1-i.val)
      let C := fun i => ((1 : K), sig i * z)
      let D := fun i => ((1 : K), -(sig i * bar z))
      let C' := fun i => (sig i * r, eps*r*z)
      let D' := fun i => (-(sig i * r), eps*r*bar z)
      let col := fun (p : I) =>
        let j := p.2
        if j.val < l then (if p.1 then D j else C j) else
          let i := rev j
          if p.1 then ((-1 : K)^i.val) • D' i else C' i
      let plane := fun (x y : K × K) => bar x.1 * y.2 + eps * bar x.2 * y.1
      let move := fun (x : K × K) => (x.1,-x.2)
      let F := fun (v : V) (i : Fin n) => v (c i) • col (c i) + v (d i) • col (d i)
      let pairing := fun (v u : Fin n → K × K) => ∑ i, plane (v i) (u (rev i))
      let wt := fun i : Fin n => if i.val < k then (1 : K) else
        if i.val < l then r else eps
      let form := fun (x y : V) =>
        ∑ i : Fin n, (bar (x (c i)) * wt i * y (c (rev i)) +
          bar (x (d i)) * (-1 : K)^i.val * y (d (rev i)))
      let iso := fun g : M => IsUnit g ∧ ∀ x y,
        form (Matrix.mulVec g x) (Matrix.mulVec g y) = form x y
      let A := fun p : I => p.1 = false ∧ p.2.val < k
      let perp := fun p : I => p.1 = true ∨ p.2.val < l
      let _radical := fun g : M => iso g ∧
        (∀ i j : I, (A j → ¬ (A i ∧ i.2.val < j.2.val) → g i j = (1 : M) i j)) ∧
        (∀ i j : I, (perp i → ¬ A i → perp j → ¬ A j → g i j = (1 : M) i j))
      let _fixC := fun g : M => iso g ∧ ∀ i j : I,
        (j.1 = false → g i j = (1 : M) i j)
      let _extD := fun u : Matrix (Fin n) (Fin n) K =>
        Matrix.of fun i j : I =>
          if i.1 = true ∧ j.1 = true then u i.2 j.2 else (1 : M) i j
      let _hdr := fun (x y : Fin n → K) =>
        ∑ i, bar (x i) * (-1 : K)^i.val * y (rev i)
      let _weight := fun g : M => ∑ i : Fin n, ∑ j : Fin n,
        if i.val+1 = j.val ∧ j.val < l then g (c i) (c j) else 0
      (∀ i : Fin n, (i.val < k →
        plane (C i) (C' i) = 1 ∧ plane (D i) (D' i) = 1 ∧
        plane (C i) (D' i) = 0 ∧ plane (D i) (C' i) = 0)) ∧
      (∀ i j : Fin n, (i.val+1 = j.val → j.val < l →
        move (C i) = C j ∧ move (D i) = D j)) ∧
      (∀ i : Fin n, (i.val+1 = l →
        (n+1 = 2*l → plane (C i) (C i) = r ∧
          plane (D i) (D i) = -r ∧ plane (C i) (D i) = 0) ∧
        (n = 2*l → move (C i) = r • C' i ∧ move (D i) = (-r) • D' i))) ∧
      Function.Bijective F ∧
      (∀ x y : V, pairing (F x) (F y) = form x y)) := by
  classical
  intro n K _ bar z hn hbar l k eps r hz I V M rev c d sig C D C' D' col plane move F
    pairing wt form iso A perp radical fixC extD hdr weight
  have hrev (i : Fin n) : rev (rev i) = i := Fin.ext (by dsimp [rev]; omega)
  have hbe : bar eps = eps := by simp [eps]
  have hbs (i : Fin n) : bar (sig i) = sig i := by simp [sig]
  have he : eps * eps = 1 := OF.frame_sign _
  have hr : r*r = 1 := OF.frame_sign _
  have hs (i : Fin n) : sig i * sig i = 1 := OF.frame_sign _
  have ht : eps*r*(z+bar z) = 1 := by rw [hz,mul_mul_mul_comm,he,hr,one_mul]
  have hdia (i : Fin n) : plane (C i) (C' i) = 1 ∧ plane (D i) (D' i) = 1 ∧
      plane (C i) (D' i) = 0 ∧ plane (D i) (C' i) = 0 := by
    simp only [plane,C,C',D,D',map_mul,map_one,map_neg,hbar,hbs]
    refine ⟨?_,?_,?_,?_⟩
    · linear_combination ht + (eps*r*bar z) * hs i
    · linear_combination ht + (eps*r*z) * hs i
    · linear_combination -(eps*r*bar z) * hs i
    · linear_combination -(eps*r*z) * hs i
  have hmid (i : Fin n) (hi : i.val+1=l) :
      (n+1 = 2*l → plane (C i) (C i) = r ∧
        plane (D i) (D i) = -r ∧ plane (C i) (D i) = 0) ∧
      (n = 2*l → move (C i) = r • C' i ∧ move (D i) = (-r) • D' i) := by
    have hsi : sig i = 1 := by dsimp [sig]; rw [show l-1-i.val = 0 by omega,pow_zero]
    constructor
    · intro hn'
      have hep : eps = 1 := OF.frame_even _ _ hn'
      have hzr : z + bar z = r := hz.trans (by rw [hep,one_mul])
      simp only [plane,C,D,hsi,hep,map_one,map_neg,one_mul,hbar]
      refine ⟨?_,?_,?_⟩
      · linear_combination hzr
      · linear_combination -hzr
      · ring
    · intro hn'
      have hep : eps = -1 := OF.frame_odd _ _ hn' hn
      simp [move,C,D,C',D',hsi,hep,←mul_assoc,hr]
  have hdet (i : Fin n) : IsUnit ((col (c i)).1*(col (d i)).2 -
       (col (c i)).2*(col (d i)).1) := by
    have us (j : Fin n) : IsUnit (sig j) := isUnit_one.neg.pow _
    have ur : IsUnit r := isUnit_one.neg.pow _
    have ue : IsUnit eps := isUnit_one.neg.pow _
    by_cases hi : i.val < l
    · have hu := (us i).neg.mul (ue.mul ur)
      rw [← hz] at hu
      convert hu using 1
      simp [col,c,d,hi,C,D]
      ring
    · have hu := (((us (rev i)).mul ur).mul
        (show IsUnit ((-1:K)^(rev i).val) from isUnit_one.neg.pow _))
      convert hu using 1
      simp [col,c,d,hi,C',D']
      linear_combination (sig (rev i)*r*(-1:K)^(rev i).val)*ht
  have plscale (u v : K × K) (a : K) :
      plane u (a • v) = a * plane u v := by
    simp [plane]
    ring
  have plsym (u v : K × K) : plane u v = eps * bar (plane v u) := by
    simp only [plane,map_mul,map_add,hbar,hbe]
    linear_combination -(bar u.1*v.2)*he
  have low (i : Fin n) (hi : i.val < k) :
      plane (col (c i)) (col (c (rev i))) = 1 ∧
      plane (col (d i)) (col (d (rev i))) = (-1:K)^i.val ∧
      plane (col (c i)) (col (d (rev i))) = 0 ∧
      plane (col (d i)) (col (c (rev i))) = 0 := by
    have h₁ : i.val < l := by dsimp [k,l] at *; omega
    have h₂ : ¬ (rev i).val < l := by dsimp [rev,k,l] at *; omega
    obtain ⟨a,b,a',b'⟩ := hdia i
    simp [col,c,d,h₁,h₂,hrev,plscale,a,b,a',b']
  refine ⟨fun i _ => hdia i,?_,hmid,OF.frame_product col hdet,?_⟩
  · intro i j hij hj
    have hsi : sig i = -sig j := by
      dsimp [sig]
      rw [show l-1-i.val = l-1-j.val+1 by omega,pow_succ,mul_neg_one]
    simp [move,C,D,hsi]
  · intro x y
    apply Finset.sum_congr rfl
    intro i _
    have diag : plane (col (c i)) (col (c (rev i))) = wt i ∧
        plane (col (d i)) (col (d (rev i))) = (-1:K)^i.val ∧
        plane (col (c i)) (col (d (rev i))) = 0 ∧
        plane (col (d i)) (col (c (rev i))) = 0 := by
      by_cases hi : i.val < k
      · simpa only [wt,ite_eq_left hi] using low i hi
      by_cases hl : i.val < l
      · have h₁ : i.val+1 = l := by dsimp [k,l] at *; omega
        have h₂ : n+1 = 2*l := by dsimp [k,l] at *; omega
        have h₃ : rev i = i := Fin.ext (by dsimp [k,l,rev] at *; omega)
        obtain ⟨hcc,hdd,hcd⟩ := (hmid i h₁).1 h₂
        have hdc : plane (D i) (C i) = 0 := by rw [plsym,hcd,map_zero,mul_zero]
        have hs' : -r = (-1:K)^i.val := by dsimp [r]; rw [←h₁,pow_succ,mul_neg_one,neg_neg]
        simp [wt,hi,hl,h₃,col,c,d,hcc,hdd,hcd,hdc,hs']
      · have hrk : (rev i).val < k := by dsimp [k,l,rev] at *; omega
        obtain ⟨hcc,hdd,hcd,hdc⟩ := low (rev i) hrk
        rw [hrev] at hcc hdd hcd hdc
        have hsg : eps * (-1:K)^(rev i).val = (-1:K)^i.val := by
          dsimp [eps]
          rw [show n-1 = i.val + (rev i).val by dsimp [rev]; omega,
            pow_add,mul_assoc,OF.frame_sign,mul_one]
        refine ⟨?_,?_,?_,?_⟩
        · rw [plsym,hcc,map_one,mul_one]
          simp [wt,hi,hl]
        · rw [plsym,hdd,map_pow,map_neg,map_one,hsg]
        · rw [plsym,hdc,map_zero,mul_zero]
        · rw [plsym,hcd,map_zero,mul_zero]
    obtain ⟨hcc,hdd,hcd,hdc⟩ := diag
    dsimp only [F]
    rw [OF.frame_expand bar eps plane (fun _ _ => rfl) _ _ _ _ _ _ _ _ hcd hdc,hcc,hdd]


lemma OF.trace : (by
  classical
  exact
    (∀ (E : Type) [Field E] (bar : E ≃+* E) (a : E),
      (∀ x, bar (bar x) = x) → (∃ x, bar x ≠ x) → bar a = a →
      ∃ z, z + bar z = a)) := by
  classical
  intro E _ bar a hbar hx ha
  obtain ⟨x,hx⟩ := hx
  obtain ⟨v,hv⟩ : ∃ v, v + bar v ≠ 0 := by
    by_cases h : (1:E) + 1 = 0
    · refine ⟨x, fun he => hx ?_⟩
      have he' : x+x = 0 := by simpa [add_mul] using congrArg (fun t => t*x) h
      exact add_left_cancel (he.trans he'.symm)
    · exact ⟨1,by simpa using h⟩
  refine ⟨a * v / (v + bar v), ?_⟩
  rw [map_div₀,map_mul,map_add,hbar,ha,add_comm (bar v),← add_div,← mul_add]
  exact mul_div_cancel_right₀ _ hv

noncomputable section

namespace OF

abbrev I (n : ℕ) := Bool × Fin n
abbrev V (n : ℕ) (K : Type) := I n → K
abbrev M (n : ℕ) (K : Type) := Matrix (I n) (I n) K

def l (n : ℕ) := (n+1)/2
def k (n : ℕ) := n-l n

variable {n : ℕ} {K : Type} [CommRing K]

def rev (i : Fin n) : Fin n := ⟨n-1-i.val, by omega⟩
def c (i : Fin n) : I n := (false,i)
def d (i : Fin n) : I n := (true,i)

def wt (K : Type) [CommRing K] (i : Fin n) : K :=
  if i.val < k n then 1 else if i.val < l n then (-1)^(l n) else (-1)^(n-1)

def form (bar : K ≃+* K) (x y : V n K) :=
  ∑ i : Fin n, (bar (x (c i)) * wt K i * y (c (rev i)) +
    bar (x (d i)) * (-1 : K)^i.val * y (d (rev i)))

def iso (bar : K ≃+* K) (g : M n K) := IsUnit g ∧ ∀ x y,
  form bar (Matrix.mulVec g x) (Matrix.mulVec g y) = form bar x y

def A (p : I n) := p.1 = false ∧ p.2.val < k n
def perp (p : I n) := p.1 = true ∨ p.2.val < l n

def radical (bar : K ≃+* K) (g : M n K) := iso bar g ∧
  (∀ i j : I n, (A j → ¬ (A i ∧ i.2.val < j.2.val) → g i j = (1 : M n K) i j)) ∧
  (∀ i j : I n, (perp i → ¬ A i → perp j → ¬ A j → g i j = (1 : M n K) i j))

def fixC (bar : K ≃+* K) (g : M n K) := iso bar g ∧
  ∀ i j : I n, j.1 = false → g i j = (1 : M n K) i j

def extD (u : Matrix (Fin n) (Fin n) K) : M n K :=
  Matrix.of fun i j : I n =>
    if i.1 = true ∧ j.1 = true then u i.2 j.2 else (1 : M n K) i j

def hdr (bar : K ≃+* K) (x y : Fin n → K) :=
  ∑ i, bar (x i) * (-1 : K)^i.val * y (rev i)

def weight (g : M n K) := ∑ i : Fin n, ∑ j : Fin n,
  if i.val+1 = j.val ∧ j.val < l n then g (c i) (c j) else 0

lemma rev_rev (i : Fin n) : rev (rev i) = i := by
  ext
  dsimp only [rev]
  omega

lemma wt_unit (i : Fin n) : IsUnit (wt K i) := by
  unfold wt
  split
  · exact isUnit_one
  · split <;> exact (isUnit_one.neg).pow _

def basis (j : I n) : V n K := Pi.single j 1

lemma basis_apply (j i : I n) : basis (K := K) j i = (1 : M n K) i j := by
  simp [basis,Pi.single_apply,Matrix.one_apply]

lemma col (g : M n K) (j : I n) : g.mulVec (basis j) = fun i => g i j := by
  ext i
  simp [Matrix.mulVec,dotProduct,basis,Pi.single_apply]

lemma form_c (bar : K ≃+* K) (i : Fin n) (y : V n K) :
    form bar (basis (c i)) y = wt K i * y (c (rev i)) := by
  simp [form,basis,Pi.single_apply,c,d,apply_ite bar,ite_mul]

lemma form_d (bar : K ≃+* K) (i : Fin n) (y : V n K) :
    form bar (basis (d i)) y = (-1:K)^i.val * y (d (rev i)) := by
  simp [form,basis,Pi.single_apply,c,d,apply_ite bar,ite_mul]

lemma ortho_c (bar : K ≃+* K) (y : V n K) :
    ((∀ x : V n K, (∀ i, x (d i) = 0) → form bar x y = 0) ↔ ∀ i, y (c i) = 0) := by
  constructor
  · intro h i
    have he := h (basis (c (rev i))) (fun j => by simp [basis,c,d])
    rw [form_c,rev_rev] at he
    exact (wt_unit _).mul_right_eq_zero.mp he
  · intro h x hx
    simp [form,h,hx]

lemma ortho_d (bar : K ≃+* K) (y : V n K) :
    ((∀ x : V n K, (∀ i, x (c i) = 0) → form bar x y = 0) ↔ ∀ i, y (d i) = 0) := by
  constructor
  · intro h i
    have he := h (basis (d (rev i))) (fun j => by simp [basis,c,d])
    rw [form_d,rev_rev] at he
    exact (isUnit_one.neg.pow _).mul_right_eq_zero.mp he
  · intro h x hx
    simp [form,h,hx]

variable {bar : K ≃+* K} {g h : M n K}

lemma iso.mul (hg : iso bar g) (hh : iso bar h) : iso bar (g*h) := by
  refine ⟨hg.1.mul hh.1, fun x y => ?_⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg.2, hh.2]

lemma iso.inv (hg : iso bar g) (hr : g*h = 1) (hl : h*g = 1) : iso bar h := by
  refine ⟨⟨⟨h,g,hl,hr⟩,rfl⟩,fun x y => ?_⟩
  rw [← hg.2 (h.mulVec x) (h.mulVec y), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,hr,
    Matrix.one_mulVec,Matrix.one_mulVec]

end OF
end


noncomputable section
namespace OF
variable {n : ℕ} {K : Type} [CommRing K]
variable {bar : K ≃+* K} {g h : M n K}

lemma fixC.col (hg : fixC bar g) (i : I n) (j : Fin n) : g i (c j) = (1 : M n K) i (c j) :=
  hg.2 _ _ rfl

lemma fixC.row (hg : fixC bar g) (i : Fin n) (j : I n) : g (c i) j = (1 : M n K) (c i) j := by
  have he : g.mulVec (basis (c (rev i))) = basis (c (rev i)) := by
    rw [OF.col]
    exact funext fun p => (hg.col p _).trans (basis_apply _ _).symm
  have hf := hg.1.2 (basis (c (rev i))) (basis j)
  rw [he, form_c, form_c, rev_rev, OF.col, basis_apply] at hf
  exact (wt_unit _).mul_left_cancel hf

lemma fixC.mul_col (hg : fixC bar g) (u : M n K) (i : I n) (j : Fin n) :
    (u*g) i (c j) = u i (c j) := by
  calc
    _ = (u*1) i (c j) := by simp only [Matrix.mul_apply,hg.col]
    _ = _ := by rw [mul_one]

lemma fixC.mul_row (hg : fixC bar g) (u : M n K) (i : Fin n) (j : I n) :
    (g*u) (c i) j = u (c i) j := by
  calc
    _ = (1*u) (c i) j := by simp only [Matrix.mul_apply,hg.row]
    _ = _ := by rw [one_mul]

lemma fixC.inv (hg : fixC bar g) (hr : g*h = 1) (hl : h*g = 1) : fixC bar h := by
  refine ⟨hg.1.inv hr hl, ?_⟩
  rintro i ⟨j,p⟩ hj
  change j = false at hj
  subst j
  exact (hg.mul_col h i p).symm.trans (by rw [hl]; rfl)

lemma extD_c (u : Matrix (Fin n) (Fin n) K) (x : V n K) (i : Fin n) :
    (extD u).mulVec x (c i) = x (c i) := by
  calc
    _ = (1 : M n K).mulVec x (c i) := by simp [Matrix.mulVec,dotProduct,c,extD]; rfl
    _ = _ := by rw [Matrix.one_mulVec]

lemma extD_d (u : Matrix (Fin n) (Fin n) K) (x : V n K) (i : Fin n) :
    (extD u).mulVec x (d i) = u.mulVec (x ∘ d) i := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,extD,d,Matrix.one_apply]

lemma extD_unit (u : Matrix (Fin n) (Fin n) K) : IsUnit (extD u) ↔ IsUnit u := by
  rw [← Matrix.mulVec_surjective_iff_isUnit, ← Matrix.mulVec_surjective_iff_isUnit]
  constructor
  · intro h y
    obtain ⟨x,hx⟩ := h (fun p => y p.2)
    refine ⟨x ∘ d, funext fun i => ?_⟩
    rw [← extD_d,hx]
    rfl
  · intro h y
    obtain ⟨x,hx⟩ := h (y ∘ d)
    let z : V n K := fun p => if p.1 then x p.2 else y p
    have hz : z ∘ d = x := rfl
    refine ⟨z,?_⟩
    funext p
    rcases p with ⟨_|_,i⟩
    · exact (extD_c u z i).trans rfl
    · exact (extD_d u z i).trans (by rw [hz,hx];rfl)

lemma extD_form (bar : K ≃+* K) (u : Matrix (Fin n) (Fin n) K) (x y : V n K) :
    form bar ((extD u).mulVec x) ((extD u).mulVec y) = form bar x y ↔
      hdr bar (u.mulVec (x ∘ d)) (u.mulVec (y ∘ d)) = hdr bar (x ∘ d) (y ∘ d) := by
  simp only [form,extD_c,extD_d,Finset.sum_add_distrib,add_right_inj,hdr,Function.comp_apply]

lemma fixed (bar : K ≃+* K) (g : M n K) :
    fixC bar g ↔ ∃! u : Matrix (Fin n) (Fin n) K, (IsUnit u ∧
      (∀ x y, hdr bar (u.mulVec x) (u.mulVec y) = hdr bar x y) ∧ g = extD u) := by
  constructor
  · intro hg
    let u := g.submatrix d d
    have hu : g = extD u := by
      ext i j
      rcases i with ⟨_|_,i⟩ <;> rcases j with ⟨_|_,j⟩
      · exact hg.col _ _
      · exact hg.row _ _
      · exact hg.col _ _
      · rfl
    refine ⟨u, ⟨(extD_unit u).mp (hu ▸ hg.1.1), ?_, hu⟩, ?_⟩
    · intro x y
      exact (extD_form bar u (fun p => x p.2) (fun p => y p.2)).mp
        (by rw [← hu]; exact hg.1.2 _ _)
    · rintro b ⟨_,_,e⟩
      ext i j
      exact congrArg (fun m => m (d i) (d j)) (e.symm.trans hu)
  · rintro ⟨u,⟨hu,hf,rfl⟩,_⟩
    refine ⟨⟨(extD_unit u).mpr hu, fun x y => (extD_form _ _ _ _).mpr (hf _ _)⟩,?_⟩
    intro i j hj
    simp [extD,hj]

end OF
end


noncomputable section
namespace OF

variable {n : ℕ} {K : Type} [CommRing K] {bar : K ≃+* K} {g h : M n K}

lemma k_le_l (n : ℕ) : k n ≤ l n := by unfold k l; omega

lemma low_perp {i : I n} (hi : A i) : perp i := Or.inr (hi.2.trans_le (k_le_l n))

lemma opposite_far {i : Fin n} (hi : i.val < k n) : ¬perp (c (rev i)) := by
  simp only [perp,c,rev,Bool.false_eq_true,false_or]
  unfold k at hi
  omega

-- Triangularity on the initial flag forces the lower-left block to vanish.
lemma radical.far (hg : radical bar g) {j : I n} (hj : perp j) {i : I n} (hi : ¬perp i) :
    g i j = (1 : M n K) i j := by
  have hz (b : ℕ) : ∀ p : Fin n, p.val < b → p.val < k n → g (c (rev p)) j = 0 := by
    induction b with
    | zero => intro p hp; omega
    | succ b ih =>
      intro p hp hpk
      have hap : A (c p) := ⟨rfl,hpk⟩
      have he : form bar (g.mulVec (basis (c p))) (g.mulVec (basis j)) =
          form bar (basis (c p)) (g.mulVec (basis j)) := by
        rw [col,col]
        apply Finset.sum_congr rfl
        intro t _
        have hd : g (d t) (c p) = basis (K := K) (c p) (d t) := by
          rw [basis_apply]
          exact hg.2.1 _ _ hap (by simp [A,d])
        dsimp only
        rw [hd]
        by_cases htp : t.val < p.val
        · rw [ih t (by omega) (htp.trans hpk)]
          simp
        · have hc : g (c t) (c p) = basis (K := K) (c p) (c t) := by
            rw [basis_apply]
            exact hg.2.1 _ _ hap (fun h => htp h.2)
          rw [hc]
      rw [hg.1.2, form_c, form_c, col] at he
      have hn : c (rev p) ≠ j := by
        intro e
        exact opposite_far hpk (e.symm ▸ hj)
      have ha := (wt_unit (K := K) p).mul_left_cancel he.symm
      simpa [basis,Pi.single_apply,hn] using ha
  have hn : i ≠ j := fun e => hi (e.symm ▸ hj)
  rw [Matrix.one_apply,ite_eq_right hn]
  rcases i with ⟨_|_,p⟩
  · have hpk : (rev p).val < k n := by
      have hpl : ¬p.val < l n := fun h => hi (Or.inr h)
      dsimp only [rev,k]
      omega
    have he := hz n (rev p) (rev p).isLt hpk
    rw [rev_rev] at he
    exact he
  · exact (hi (Or.inl rfl)).elim

def upper (g : M n K) : Prop :=
  (∀ i j : I n, perp j → ¬ A i → g i j = (1 : M n K) i j) ∧
  (∀ (j : Fin n) (i : I n), j.val < l n →
    ¬(i.1 = false ∧ i.2.val < j.val) → g i (c j) = (1 : M n K) i (c j))

lemma rad_iff (bar : K ≃+* K) (g : M n K) : radical bar g ↔ iso bar g ∧ upper g := by
  constructor
  · intro hg
    have ho (i j : I n) (hj : perp j) (hi : ¬ A i) : g i j = (1 : M n K) i j := by
      by_cases hj' : A j
      · exact hg.2.1 _ _ hj' (fun h => hi h.1)
      by_cases hi' : perp i
      · exact hg.2.2 _ _ hi' hi hj hj'
      · exact hg.far hj hi'
    refine ⟨hg.1, ho, ?_⟩
    intro j i hj hi
    by_cases he : j.val < k n
    · exact hg.2.1 _ _ ⟨rfl,he⟩ (fun h => hi ⟨h.1.1,h.2⟩)
    · exact ho _ _ (Or.inr hj) (fun h => hi ⟨h.1,h.2.trans_le (le_of_not_gt he)⟩)
  · rintro ⟨hg,ho,hu⟩
    refine ⟨hg,?_,fun i j _ hi hj _ => ho i j hj hi⟩
    rintro i ⟨b,j⟩ ⟨hb,hj⟩ hi
    change b = false at hb
    subst b
    exact hu j i (hj.trans_le (k_le_l n)) (fun h => hi ⟨⟨h.1,h.2.trans hj⟩,h.2⟩)

end OF
end


noncomputable section
namespace OF

variable {n : ℕ} {K : Type} [CommRing K] {bar : K ≃+* K} {g h : M n K}

-- The mixed term ((g-1)(h-1)) vanishes at every entry used below.
lemma delta (g h : M n K) (i j : I n)
    (he : ∀ t, g i t = (1 : M n K) i t ∨ h t j = (1 : M n K) t j) :
    (g*h) i j = g i j + h i j - (1 : M n K) i j := by
  have hz : ((g-1)*(h-1)) i j = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro t _
    rw [Matrix.sub_apply,Matrix.sub_apply]
    rcases he t with e|e <;> rw [e,sub_self] <;> simp
  rw [sub_mul,mul_sub,mul_one,one_mul] at hz
  simp only [Matrix.sub_apply] at hz
  linear_combination hz

lemma upper.flag (hg : upper g) (hh : upper h) (i : I n) (j : Fin n)
    (hj : j.val < l n) (hi : ¬(i.1 = false ∧ i.2.val+1 < j.val)) :
    (g*h) i (c j) = g i (c j) + h i (c j) - (1 : M n K) i (c j) := by
  apply delta
  intro t
  by_cases he : t.1 = false ∧ t.2.val < j.val
  · left
    have hc : c t.2 = t := Prod.ext he.1.symm rfl
    have e := hg.2 t.2 i (he.2.trans hj)
      (fun h => hi ⟨h.1,lt_of_le_of_lt h.2 he.2⟩)
    rwa [hc] at e
  · exact Or.inr (hh.2 j t hj he)

lemma rad_mul {u v : M n K} (hu : radical bar u) (hv : radical bar v) :
    radical bar (u*v) ∧ weight (u*v) = weight u + weight v := by
  obtain ⟨hui,hu⟩ := (rad_iff _ _).mp hu
  obtain ⟨hvi,hv⟩ := (rad_iff _ _).mp hv
  constructor
  · refine (rad_iff _ _).mpr ⟨hui.mul hvi, ?_, ?_⟩
    · intro i j hj hi
      have hz := delta u v i j (fun t => by
        by_cases ht : A t
        · exact Or.inl (hu.1 i t (low_perp ht) hi)
        · exact Or.inr (hv.1 t j hj ht))
      rw [hz,hu.1 i j hj hi,hv.1 i j hj hi,add_sub_cancel_right]
    · intro j i hj hi
      have hz := hu.flag hv i j hj fun h => hi ⟨h.1,lt_trans (Nat.lt_succ_self _) h.2⟩
      rw [hz,hu.2 j i hj hi,hv.2 j i hj hi,add_sub_cancel_right]
  · unfold weight
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    next he =>
      have hn : c i ≠ c j := by
        intro h
        have : i = j := congrArg Prod.snd h
        omega
      rw [hu.flag hv (c i) j he.2 (by simp [c,he.1]),Matrix.one_apply,ite_eq_right hn,sub_zero]
    next => exact (add_zero _).symm

lemma rad_normal (g h u : M n K) (hg : fixC bar g) (hr : g*h = 1) (hl : h*g = 1)
    (hu : radical bar u) :
    radical bar (g*u*h) ∧ weight (g*u*h) = weight u := by
  obtain ⟨hui,hu⟩ := (rad_iff _ _).mp hu
  have hh := hg.inv hr hl
  have he (i j : I n) (hj : perp j) :
      (g*u) i j = g i j + u i j - (1 : M n K) i j := by
    apply delta
    intro t
    by_cases ht : A t
    · exact Or.inl (hg.2 _ _ ht.1)
    · exact Or.inr (hu.1 _ _ hj ht)
  have hc (i : I n) (j : Fin n) (hj : j.val < l n) :
      (g*u*h) i (c j) = u i (c j) := by
    rw [hh.mul_col, he _ _ (Or.inr hj), hg.col, add_sub_cancel_left]
  constructor
  · refine (rad_iff _ _).mpr ⟨(hg.1.mul hui).mul hh.1, ?_, ?_⟩
    · intro i j hj hi
      calc
        _ = (g*h) i j := by
          rw [Matrix.mul_apply,Matrix.mul_apply]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : perp t
          · rw [he i t ht, hu.1 _ _ ht hi,add_sub_cancel_right]
          · have hne : t ≠ j := fun e => ht (e.symm ▸ hj)
            have hte : t.1 = false := by
              cases h : t.1
              · rfl
              · exact (ht (Or.inl h)).elim
            have hh0 : h t j = 0 := by
              have hc' : c t.2 = t := Prod.ext hte.symm rfl
              rw [← hc',hh.row,hc',Matrix.one_apply,ite_eq_right hne]
            rw [hh0,mul_zero,mul_zero]
        _ = _ := by rw [hr]
    · intro j i hj hi
      rw [hc i j hj,hu.2 _ _ hj hi]
  · unfold weight
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split
    next he => exact hc (c i) j he.2
    next => rfl

end OF
end


theorem Conjectures.LanglandsBridges.V28Part2OrthogonalFrameAndFlagCharacter : (by
  classical
  exact
    (∀ (E : Type) [Field E] (bar : E ≃+* E) (a : E),
      (∀ x, bar (bar x) = x) → (∃ x, bar x ≠ x) → bar a = a →
      ∃ z, z + bar z = a) ∧
    ∀ (n : ℕ) (K : Type) [CommRing K] (bar : K ≃+* K) (z : K),
      2 ≤ n → (∀ x, bar (bar x) = x) →
      let l := (n+1)/2
      let k := n-l
      let eps : K := (-1)^(n-1)
      let r : K := (-1)^l
      z + bar z = eps * r →
      let I := Bool × Fin n
      let V := I → K
      let M := Matrix I I K
      let rev := fun i : Fin n => (⟨n-1-i.val, by omega⟩ : Fin n)
      let c := fun i : Fin n => (false,i)
      let d := fun i : Fin n => (true,i)
      let sig := fun i : Fin n => (-1 : K)^(l-1-i.val)
      let C := fun i => ((1 : K), sig i * z)
      let D := fun i => ((1 : K), -(sig i * bar z))
      let C' := fun i => (sig i * r, eps*r*z)
      let D' := fun i => (-(sig i * r), eps*r*bar z)
      let col := fun (p : I) =>
        let j := p.2
        if j.val < l then (if p.1 then D j else C j) else
          let i := rev j
          if p.1 then ((-1 : K)^i.val) • D' i else C' i
      let plane := fun (x y : K × K) => bar x.1 * y.2 + eps * bar x.2 * y.1
      let move := fun (x : K × K) => (x.1,-x.2)
      let F := fun (v : V) (i : Fin n) => v (c i) • col (c i) + v (d i) • col (d i)
      let pairing := fun (v u : Fin n → K × K) => ∑ i, plane (v i) (u (rev i))
      let wt := fun i : Fin n => if i.val < k then (1 : K) else
        if i.val < l then r else eps
      let form := fun (x y : V) =>
        ∑ i : Fin n, (bar (x (c i)) * wt i * y (c (rev i)) +
          bar (x (d i)) * (-1 : K)^i.val * y (d (rev i)))
      let iso := fun g : M => IsUnit g ∧ ∀ x y,
        form (Matrix.mulVec g x) (Matrix.mulVec g y) = form x y
      let A := fun p : I => p.1 = false ∧ p.2.val < k
      let perp := fun p : I => p.1 = true ∨ p.2.val < l
      let radical := fun g : M => iso g ∧
        (∀ i j : I, (A j → ¬ (A i ∧ i.2.val < j.2.val) → g i j = (1 : M) i j)) ∧
        (∀ i j : I, (perp i → ¬ A i → perp j → ¬ A j → g i j = (1 : M) i j))
      let fixC := fun g : M => iso g ∧ ∀ i j : I,
        (j.1 = false → g i j = (1 : M) i j)
      let extD := fun u : Matrix (Fin n) (Fin n) K =>
        Matrix.of fun i j : I =>
          if i.1 = true ∧ j.1 = true then u i.2 j.2 else (1 : M) i j
      let hdr := fun (x y : Fin n → K) =>
        ∑ i, bar (x i) * (-1 : K)^i.val * y (rev i)
      let weight := fun g : M => ∑ i : Fin n, ∑ j : Fin n,
        if i.val+1 = j.val ∧ j.val < l then g (c i) (c j) else 0
      (∀ i : Fin n, (i.val < k →
        plane (C i) (C' i) = 1 ∧ plane (D i) (D' i) = 1 ∧
        plane (C i) (D' i) = 0 ∧ plane (D i) (C' i) = 0)) ∧
      (∀ i j : Fin n, (i.val+1 = j.val → j.val < l →
        move (C i) = C j ∧ move (D i) = D j)) ∧
      (∀ i : Fin n, (i.val+1 = l →
        (n+1 = 2*l → plane (C i) (C i) = r ∧
          plane (D i) (D i) = -r ∧ plane (C i) (D i) = 0) ∧
        (n = 2*l → move (C i) = r • C' i ∧ move (D i) = (-r) • D' i))) ∧
      Function.Bijective F ∧
      (∀ x y : V, pairing (F x) (F y) = form x y) ∧
      (∀ y : V, ((∀ x : V, (∀ i, x (d i) = 0) → form x y = 0) ↔
        ∀ i, y (c i) = 0)) ∧
      (∀ y : V, ((∀ x : V, (∀ i, x (c i) = 0) → form x y = 0) ↔
        ∀ i, y (d i) = 0)) ∧
      (∀ g, fixC g ↔ ∃! u : Matrix (Fin n) (Fin n) K, (IsUnit u ∧
        (∀ x y, hdr (Matrix.mulVec u x) (Matrix.mulVec u y) = hdr x y) ∧ g = extD u)) ∧
      (∀ g, radical g ↔ iso g ∧
        (∀ i j : I, (perp j → ¬ A i → g i j = (1 : M) i j)) ∧
        (∀ (j : Fin n) (i : I), (j.val < l →
          ¬ (i.1 = false ∧ i.2.val < j.val) → g i (c j) = (1 : M) i (c j)))) ∧
      (∀ u v, (radical u → radical v → radical (u*v) ∧ weight (u*v) = weight u + weight v)) ∧
      (∀ g h u, (fixC g → g*h = 1 → h*g = 1 → radical u →
        radical (g*u*h) ∧ weight (g*u*h) = weight u)) ∧
      ∀ ψ : K → ℂˣ, (ψ 0 = 1 → (∀ x y, ψ (x+y) = ψ x * ψ y) →
        ∀ u v, (radical u → radical v → ψ (weight (u*v)) = ψ (weight u) * ψ (weight v)))) := by
  classical
  refine ⟨OF.trace, ?_⟩
  intro n K _ bar z hn hb l k eps r hz I V M rev c d sig C D C' D' col plane move F
    pairing wt form iso A perp radical fixC extD hdr weight
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := OF.frame n K bar z hn hb hz
  refine ⟨h₁,h₂,h₃,h₄,h₅, OF.ortho_c bar, OF.ortho_d bar, OF.fixed bar, OF.rad_iff bar,
    fun _ _ => OF.rad_mul, OF.rad_normal, ?_⟩
  intro ψ _ hψ u v hu hv
  have hw : weight (u*v) = weight u + weight v := (OF.rad_mul (bar := bar) hu hv).2
  rw [hw,hψ]
