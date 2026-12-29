import Mathlib

section
namespace Contraction

abbrev Word (J : Type) (n m : ℕ) := J → Fin m → Fin n
variable {k J : Type} [Field k] [Fintype J] {n f r v d : ℕ}

def pack (p : Fin f ≃ (Fin r ⊕ Fin v)) (x : Word J n r) (y : Word J n v) : Word J n f :=
  fun s i => Sum.elim (x s) (y s) (p i)
def act (m : ℕ) (e : Equiv.Perm J) (g : J → Matrix (Fin n) (Fin n) k) :=
  Matrix.of fun x y : Word J n m => ∏ s : J, ∏ i : Fin m, g s (x s i) (y (e.symm s) i)
def wt (k : Type) [Field k] (q : Fin d × Bool ≃ Fin f) (h : Word J n f) :=
  ∏ s : J, ∏ i : Fin d, if h s (q (i,false)) = h s (q (i,true)) then (1 : k) else 0

def half (k : Type) [Field k] {b : ℕ} (x : Word J n r)
    (y : Word J n r) (u w : Word J n b) :=
  ∏ s : J, ((∏ i : Fin r, if x s i = y s i then (1:k) else 0) *
    (∏ i : Fin b, if u s i = w s i then (1:k) else 0))

end Contraction
end

section
namespace Contraction

theorem kernel (k B T D Y : Type) [Field k] [Fintype B] [Fintype D]
    (C : T → B → Y → D → k) (W : Type) [AddCommGroup W] [Module k W]
    (z : B → D → W) :
    ((∀ j : T, ∀ y : Y, ∑ b : B, ∑ x : D, C j b y x • z b x = 0) ↔
      ∃ (m : ℕ) (w : Fin m → W) (u : Fin m → B → D → k),
        (∀ b x, z b x = ∑ i : Fin m, u i b x • w i) ∧
        (∀ i j y, ∑ b : B, ∑ x : D, C j b y x * u i b x = 0)) := by
  classical
  have expand (m : ℕ) (w : Fin m → W) (u : Fin m → B → D → k)
      (hu : ∀ b x, z b x = ∑ i : Fin m, u i b x • w i) (j : T) (y : Y) :
      ∑ b : B, ∑ x : D, C j b y x • z b x =
      ∑ i : Fin m, (∑ b : B, ∑ x : D, C j b y x * u i b x) • w i := by
    simp only [hu, Finset.smul_sum, mul_smul, Finset.sum_smul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset B))]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  constructor
  · intro hz
    let S := Submodule.span k (Set.range (fun p : B × D => z p.1 p.2))
    let : Module.Finite k S := FiniteDimensional.span_of_finite k (Set.finite_range _)
    let e := Module.finBasis k S
    let Z : B → D → S := fun b x => ⟨z b x, Submodule.subset_span ⟨(b,x),rfl⟩⟩
    let m := Module.finrank k S
    let w : Fin m → W := fun i => S.subtype (e i)
    let u : Fin m → B → D → k := fun i b x => e.repr (Z b x) i
    have hu (b : B) (x : D) : z b x = ∑ i : Fin m, u i b x • w i := by
      have h := congrArg S.subtype (e.sum_repr (Z b x)).symm
      rw [map_sum] at h
      simp only [map_smul] at h
      exact h
    refine ⟨m, w, u, hu, ?_⟩
    have hw : LinearIndependent k w := e.linearIndependent.map' S.subtype S.ker_subtype
    intro i j y
    exact Fintype.linearIndependent_iff.mp hw
      (fun i => ∑ b : B, ∑ x : D, C j b y x * u i b x)
      ((expand m w u hu j y).symm.trans (hz j y)) i
  · rintro ⟨m, w, u, hu, hc⟩ j y
    rw [expand m w u hu j y]
    simp [hc]

end Contraction
end

section
namespace Contraction
open scoped Classical

theorem ortho {k J : Type} [Field k] [Fintype J] {n : ℕ} (m : ℕ) (e : Equiv.Perm J)
    (g : J → Matrix (Fin n) (Fin n) k) (hg : ∀ s, g s * (g s).transpose = 1) :
    act m e g * (act m e g).transpose = 1 := by
  let E : Equiv.Perm (Word J n m) :=
    { toFun := fun y s => y (e.symm s)
      invFun := fun y s => y (e s)
      left_inv := fun y => funext fun s => congrArg y (e.symm_apply_apply s)
      right_inv := fun y => funext fun s => congrArg y (e.apply_symm_apply s) }
  ext x z
  let F := fun s (i : Fin m) (t : Fin n) => g s (x s i) t * g s (z s i) t
  calc
    (act m e g * (act m e g).transpose) x z =
        ∑ y : Word J n m, ∏ s, ∏ i, F s i (E y s i) := by
      simp only [Matrix.mul_apply, act, Matrix.transpose_apply, Matrix.of_apply,
        F, Finset.prod_mul_distrib]
      rfl
    _ = ∑ y : Word J n m, ∏ s, ∏ i, F s i (y s i) :=
      Equiv.sum_comp E (fun y => ∏ s, ∏ i, F s i (y s i))
    _ = ∏ s, ∏ i, (g s * (g s).transpose) (x s i) (z s i) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.prod_sum, F]
    _ = (1 : Matrix (Word J n m) (Word J n m) k) x z := by
      simp only [hg, Matrix.one_apply, Fintype.prod_boole, ← funext_iff]

end Contraction
end

section
namespace Contraction
open scoped Classical

theorem pack_bij {J : Type} {n f r v : ℕ} (p : Fin f ≃ (Fin r ⊕ Fin v)) :
    Function.Bijective (fun u : Word J n r × Word J n v => pack p u.1 u.2) := by
  let E : Word J n r × Word J n v ≃ Word J n f :=
    { toFun := fun u => pack p u.1 u.2
      invFun := fun w => (fun s i => w s (p.symm (.inl i)), fun s i => w s (p.symm (.inr i)))
      left_inv := by
        rintro ⟨x,y⟩
        apply Prod.ext <;> funext s i <;> simp [pack]
      right_inv := by
        intro w
        funext s i
        obtain ⟨j, rfl⟩ := p.symm.surjective i
        cases j <;> simp [pack] }
  exact E.bijective

theorem act_pack {k J : Type} [Field k] [Fintype J] {n f r v : ℕ}
    (p : Fin f ≃ (Fin r ⊕ Fin v)) (e : Equiv.Perm J) (g : J → Matrix (Fin n) (Fin n) k)
    (x x' : Word J n r) (y y' : Word J n v) :
    act f e g (pack p x y) (pack p x' y') = act r e g x x' * act v e g y y' := by
  simp only [act, Matrix.of_apply, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  let F : Fin r ⊕ Fin v → k := fun i =>
    g s (Sum.elim (x s) (y s) i) (Sum.elim (x' (e.symm s)) (y' (e.symm s)) i)
  exact (Equiv.prod_comp p F).trans (Fintype.prod_sum_type F)

end Contraction
end

section
namespace Contraction
open scoped Classical

private theorem word_delta (k : Type) [Field k] {J : Type} [Fintype J] {n r : ℕ}
    (x y : Word J n r) :
    (∏ s : J, ∏ i : Fin r, if x s i = y s i then (1 : k) else 0) =
      if x = y then 1 else 0 := by
  by_cases h : x = y
  · simp [h]
  rw [ite_eq_right h]
  have hn : ¬ ∀ s i, x s i = y s i := fun he => h (funext fun s => funext (he s))
  push Not at hn
  obtain ⟨s, i, hi⟩ := hn
  apply Finset.prod_eq_zero (Finset.mem_univ s)
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact ite_eq_right hi

private theorem half_delta (k : Type) [Field k] {J : Type} [Fintype J] {n r b : ℕ}
    (x y : Word J n r) (u w : Word J n b) :
    half k x y u w = (if x = y then 1 else 0) * (if u = w then 1 else 0) := by
  rw [half, Finset.prod_mul_distrib, word_delta, word_delta]

theorem gram {k J : Type} [Field k] [Fintype J] {n r v b : ℕ}
    (E : Word J n v ≃ Word J n r × Word J n b × Word J n b)
    (L : Matrix (Word J n v) (Word J n r) k)
    (h : ∀ y x, L y x = half k x (E y).1 (E y).2.1 (E y).2.2) :
    L.transpose * L = ((n:k) ^ (b * Fintype.card J)) •
      (1 : Matrix (Word J n r) (Word J n r) k) := by
  ext x x'
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  simp only [Matrix.transpose_apply, h]
  rw [E.sum_comp (fun t => half k x t.1 t.2.1 t.2.2 * half k x' t.1 t.2.1 t.2.2)]
  simp only [Fintype.sum_prod_type, half_delta]
  simp [mul_ite, Word, pow_mul, eq_comm]
  split <;> simp

end Contraction
end

section
namespace Contraction
open scoped Classical

private def shuffle (r b : ℕ) :
    (Fin r ⊕ Fin b) × Bool ≃ Fin r ⊕ (Fin r ⊕ (Fin b ⊕ Fin b)) where
  toFun
    | (.inl i,false) => .inl i
    | (.inl i,true) => .inr (.inl i)
    | (.inr i,false) => .inr (.inr (.inl i))
    | (.inr i,true) => .inr (.inr (.inr i))
  invFun
    | .inl i => (.inl i,false)
    | .inr (.inl i) => (.inl i,true)
    | .inr (.inr (.inl i)) => (.inr i,false)
    | .inr (.inr (.inr i)) => (.inr i,true)
  left_inv := by rintro ⟨i|i,_|_⟩ <;> rfl
  right_inv := by rintro (i|i|i|i) <;> rfl

private def splitRows {r v b : ℕ} (J : Type) (n : ℕ)
    (u : Fin v ≃ (Fin r ⊕ (Fin b ⊕ Fin b))) :
    Word J n v ≃ Word J n r × Word J n b × Word J n b where
  toFun y := (fun s i => y s (u.symm (.inl i)),
    (fun s i => y s (u.symm (.inr (.inl i)))), (fun s i => y s (u.symm (.inr (.inr i)))))
  invFun w := fun s i => Sum.elim (w.1 s) (Sum.elim (w.2.1 s) (w.2.2 s)) (u i)
  left_inv := by
    intro y
    funext s i
    obtain ⟨i,rfl⟩ := u.symm.surjective i
    rcases i with i|i|i <;> simp
  right_inv := by
    rintro ⟨y,x,z⟩
    simp

theorem matching (k J : Type) [Field k] [Fintype J] (n r b v d f : ℕ)
    (hv : v = r+b+b) (hd : d = r+b) (hf : f = r+v) :
    ∃ (p : Fin f ≃ (Fin r ⊕ Fin v)) (q : Fin d × Bool ≃ Fin f)
      (E : Word J n v ≃ Word J n r × Word J n b × Word J n b),
      ∀ (y : Word J n v) (x : Word J n r),
        wt k q (pack p x y) = half k x (E y).1 (E y).2.1 (E y).2.2 := by
  let p : Fin f ≃ (Fin r ⊕ Fin v) := Fintype.equivOfCardEq (by simp [hf])
  let u : Fin v ≃ (Fin r ⊕ (Fin b ⊕ Fin b)) := Fintype.equivOfCardEq (by simp [hv, add_assoc])
  let t : Fin d ≃ (Fin r ⊕ Fin b) := Fintype.equivOfCardEq (by simp [hd])
  let w := (shuffle r b).trans ((Equiv.sumCongr (Equiv.refl (Fin r)) u.symm).trans p.symm)
  let q := (Equiv.prodCongr t (Equiv.refl Bool)).trans w
  refine ⟨p, q, splitRows J n u, ?_⟩
  intro y x
  unfold wt half
  apply Finset.prod_congr rfl
  intro s _
  rw [← Equiv.prod_comp t.symm, Fintype.prod_sum_type]
  simp [pack, q, w, shuffle, splitRows]
  rfl

end Contraction
end

section
namespace Contraction
open scoped Classical
open Finset

private theorem pair_sum {k : Type} [Field k] {n : ℕ} (g : Matrix (Fin n) (Fin n) k)
    (hg : g.transpose * g = 1) (h : Bool → Fin n) :
    (∑ z : Bool → Fin n, (if z false = z true then (1 : k) else 0) *
      ∏ b : Bool, g (z b) (h b)) = if h false = h true then 1 else 0 := by
  rw [← (Equiv.boolArrowEquivProd (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) k => M (h false) (h true)) hg
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at he
  simp only [Equiv.boolArrowEquivProd_symm_apply, Bool.false_eq_true, ite_false, ite_true,
    Fintype.prod_bool, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ]
  simpa only [mul_comm] using he

private theorem row_sum {k : Type} [Field k] {n f d : ℕ} (q : Fin d × Bool ≃ Fin f)
    (g : Matrix (Fin n) (Fin n) k) (hg : g.transpose * g = 1) (h : Fin f → Fin n) :
    (∑ z : Fin f → Fin n, (∏ i : Fin d,
        if z (q (i,false)) = z (q (i,true)) then (1 : k) else 0) *
      (∏ j : Fin f, g (z j) (h j))) =
    ∏ i : Fin d, if h (q (i,false)) = h (q (i,true)) then 1 else 0 := by
  let F := fun (i : Fin d) (x : Bool → Fin n) =>
    (if x false = x true then (1 : k) else 0) *
      ∏ b : Bool, g (x b) (h (q (i,b)))
  let E := (Equiv.arrowCongr q.symm (Equiv.refl (Fin n))).trans
    (Equiv.curry (Fin d) Bool (Fin n))
  calc
    _ = ∑ z : Fin d → Bool → Fin n, ∏ i, F i (z i) := by
      refine Fintype.sum_equiv E _ _ fun z => ?_
      rw [← q.prod_comp (fun j => g (z j) (h j)), Fintype.prod_prod_type,
        ← Finset.prod_mul_distrib]
      rfl
    _ = _ := by
      rw [← Fintype.prod_sum F]
      exact prod_congr rfl fun i _ => pair_sum g hg (fun b => h (q (i,b)))

theorem invariant {k J : Type} [Field k] [Fintype J] {n f d : ℕ}
    (q : Fin d × Bool ≃ Fin f) (e : Equiv.Perm J)
    (g : J → Matrix (Fin n) (Fin n) k) (hg : ∀ s, (g s).transpose * g s = 1)
    (h : Word J n f) :
    (∑ z : Word J n f, wt k q z * act f e g z h) = wt k q h := by
  let F := fun (s : J) (x : Fin f → Fin n) =>
    (∏ i : Fin d, if x (q (i,false)) = x (q (i,true)) then (1 : k) else 0) *
    (∏ j : Fin f, g s (x j) (h (e.symm s) j))
  calc
    _ = ∑ z : Word J n f, ∏ s, F s (z s) := by
      refine sum_congr rfl fun z _ => ?_
      rw [wt,act,Matrix.of_apply,← Finset.prod_mul_distrib]
    _ = ∏ s : J, ∏ i : Fin d,
        if h (e.symm s) (q (i,false)) = h (e.symm s) (q (i,true)) then (1:k) else 0 := by
      rw [← Fintype.prod_sum F]
      exact prod_congr rfl fun s _ => row_sum q (g s) (hg s) (h (e.symm s))
    _ = _ := e.symm.prod_comp (fun s => ∏ i : Fin d,
        if h s (q (i,false)) = h s (q (i,true)) then (1:k) else 0)

end Contraction
end

section
namespace Contraction
open scoped Classical

theorem commute {k J : Type} [Field k] [Fintype J] {n f r v d : ℕ}
    (p : Fin f ≃ (Fin r ⊕ Fin v)) (q : Fin d × Bool ≃ Fin f)
    (L : Matrix (Word J n v) (Word J n r) k)
    (hL : ∀ y x, L y x = wt k q (pack p x y))
    (e : Equiv.Perm J) (g : J → Matrix (Fin n) (Fin n) k)
    (hi : ∀ h : Word J n f, (∑ z : Word J n f, wt k q z * act f e g z h) = wt k q h)
    (hg : ∀ s, g s * (g s).transpose = 1) (c : k) :
    act v e g * L = L * act r e g ∧
    act r e g * (c • L.transpose) = (c • L.transpose) * act v e g := by
  let E := Equiv.ofBijective (fun u : Word J n r × Word J n v => pack p u.1 u.2)
    (pack_bij p)
  have h : (act v e g).transpose * L * act r e g = L := by
    ext y x
    rw [hL y x, ← hi (pack p x y), ← E.sum_comp
      (fun z => wt k q z * act f e g z (pack p x y)), Fintype.sum_prod_type, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro x' _
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro y' _
    change _ = wt k q (pack p x' y') * act f e g (pack p x' y') (pack p x y)
    rw [Matrix.transpose_apply, act_pack, hL y' x']
    ring
  constructor
  · have ht := congrArg (fun A => act v e g * A) h
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ortho v e g hg, Matrix.one_mul] at ht
    exact ht.symm
  · have ht := congrArg (fun A => act r e g * A.transpose) h
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc, ortho r e g hg, Matrix.one_mul] at ht
    rw [Matrix.mul_smul, Matrix.smul_mul, ht]

end Contraction
end

theorem Conjectures.LanglandsBridges.CollisionContractionSplitting : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (J : Type) [Fintype J] [Nonempty J]
      (n a : ℕ), 0 < n → 1 ≤ a →
      let r := a - 1
      let v := 3 * a + 1
      let f := 4 * a
      let I := Fin n
      let word := fun m : ℕ => J → Fin m → I
      let D := word r
      let H := word f
      let Y := word v
      let P := J → (Fin f ≃ (Fin r ⊕ Fin v))
      let rows := H → k
      let pack := fun (p : P) (x : D) (y : Y) (s : J) (i : Fin f) =>
        Sum.elim (x s) (y s) (p s i)
      let C := fun (p : P) (t : rows) => Matrix.of fun y : Y => fun x : D =>
        ∑ h : H, if h = pack p x y then t h else 0
      let orth := fun A : Matrix I I k => A.transpose * A = 1 ∧ A * A.transpose = 1
      let action := fun (m : ℕ) (e : Equiv.Perm J) (g : J → Matrix I I k) =>
        Matrix.of fun x y : word m => ∏ s : J, ∏ i : Fin m, g s (x s i) (y (e.symm s) i)
      (∀ (B T : Type) [Fintype B] (p : B → P) (t : T → rows)
          (W : Type) [AddCommGroup W] [Module k W] (z : B → D → W),
        ((∀ j : T, ∀ y : Y, ∑ b : B, ∑ x : D, C (p b) (t j) y x • z b x = 0) ↔
          ∃ (m : ℕ) (w : Fin m → W) (u : Fin m → B → D → k),
            (∀ b x, z b x = ∑ i : Fin m, u i b x • w i) ∧
            (∀ i j y, ∑ b : B, ∑ x : D, C (p b) (t j) y x * u i b x = 0))) ∧
      ∃ (p : Fin f ≃ (Fin r ⊕ Fin v)) (q : Fin (2 * a) × Bool ≃ Fin f),
        let t : rows := fun h => ∏ s : J, ∏ i : Fin (2*a),
          if h s (q (i,false)) = h s (q (i,true)) then (1 : k) else 0
        let L := C (fun _ => p) t
        let M := ((n : k) ^ ((a+1) * Fintype.card J))⁻¹ • L.transpose
        M * L = 1 ∧ Function.Injective (fun x : D → k => L.mulVec x) ∧
        ∀ (e : Equiv.Perm J) (g : J → Matrix I I k), (∀ s, orth (g s)) →
          (∀ h, (∑ z : H, t z * action f e g z h) = t h) ∧
          action v e g * L = L * action r e g ∧
          action r e g * M = M * action v e g) := by
  classical
  intro k _ _ J _ _ n a hn ha r v f I word D H Y P rows pack C orth action
  constructor
  · intro B T _ p t W _ _ z
    exact Contraction.kernel k B T D Y (fun j b y x => C (p b) (t j) y x) W z
  obtain ⟨p,q,E,hE⟩ := Contraction.matching k J n r (a+1) v (2*a) f
    (by unfold v r; omega) (by unfold r; omega) (by unfold f r v; omega)
  refine ⟨p,q,?_⟩
  intro t L M
  have hL (y : Y) (x : D) : L y x = Contraction.wt k q (Contraction.pack p x y) := by
    dsimp only [L,C, Matrix.of_apply]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rfl
  have hGram := Contraction.gram E L (fun y x => (hL y x).trans (hE y x))
  have hML : M * L = 1 := by
    unfold M
    have hn' : (n : k) ≠ 0 := by exact_mod_cast hn.ne'
    rw [Matrix.smul_mul, hGram, inv_smul_smul₀ (pow_ne_zero _ hn')]
  refine ⟨hML, ?_, ?_⟩
  · intro x y h
    have hh := congrArg M.mulVec h
    change M.mulVec (L.mulVec x) = M.mulVec (L.mulVec y) at hh
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hML, Matrix.one_mulVec, Matrix.one_mulVec] at hh
  · intro e g hg
    have hi := Contraction.invariant q e g (fun s => (hg s).1)
    exact ⟨hi, Contraction.commute p q L hL e g hi (fun s => (hg s).2)
      (((n:k)^((a+1)*Fintype.card J))⁻¹)⟩
