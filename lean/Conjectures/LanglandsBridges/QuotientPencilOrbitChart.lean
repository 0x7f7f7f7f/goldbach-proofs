import Mathlib

namespace Orbit435
open MvPolynomial

variable {k ι : Type} [Field k] {a b c : ℕ}

/-- Polynomial functions, keeping the parameter space explicit. -/
def Reg (f : (ι → k) → k) : Prop := ∃ P : MvPolynomial ι k, ∀ x, eval x P = f x

namespace Reg

variable {f g : (ι → k) → k}

theorem const (r : k) : Reg (fun _ : ι → k => r) := ⟨C r, fun _ => eval_C _⟩

theorem var (i : ι) : Reg (fun x : ι → k => x i) := ⟨X i, fun _ => eval_X _⟩

theorem add (hf : Reg f) (hg : Reg g) : Reg (fun x => f x + g x) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P + Q, fun x => by rw [map_add,hP,hQ]⟩

theorem sub (hf : Reg f) (hg : Reg g) : Reg (fun x => f x - g x) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P - Q, fun x => by rw [map_sub,hP,hQ]⟩

theorem mul (hf : Reg f) (hg : Reg g) : Reg (fun x => f x * g x) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  exact ⟨P * Q, fun x => by rw [map_mul,hP,hQ]⟩

theorem sum {J : Type} [Fintype J] (h : J → (ι → k) → k) (hh : ∀ j, Reg (h j)) :
    Reg (fun x => ∑ j, h j x) := by
  choose P hP using hh
  exact ⟨∑ j, P j, fun x => by simp only [map_sum,hP]⟩

theorem subst {J : Type} (P : MvPolynomial J k) {u : (ι → k) → J → k}
    (hu : ∀ j, Reg (fun x => u x j)) : Reg (fun x => eval (u x) P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa only [eval_C] using (const (ι := ι) r)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul,eval_X] using hp.mul (hu i)

theorem matvec {M : (ι → k) → Matrix (Fin b) (Fin a) k} {u : (ι → k) → Fin a → k}
    (hM : ∀ i j, Reg (fun x => M x i j)) (hu : ∀ j, Reg (fun x => u x j)) (i : Fin b) :
    Reg (fun x => (M x).mulVec (u x) i) :=
  sum (fun j x => M x i j * u x j) (fun j => (hM i j).mul (hu j))

theorem lin (A : (Fin a → k) →ₗ[k] (Fin b → k)) {u : (ι → k) → Fin a → k}
    (hu : ∀ j, Reg (fun x => u x j)) (i : Fin b) : Reg (fun x => A (u x) i) := by
  simpa only [LinearMap.toMatrix'_mulVec] using
    matvec (M := fun _ => LinearMap.toMatrix' A) (fun _ _ => const _) hu i

theorem bil (L : (Fin a → k) →ₗ[k] (Fin b → k) →ₗ[k] (Fin c → k))
    {u : (ι → k) → Fin a → k} {v : (ι → k) → Fin b → k}
    (hu : ∀ j, Reg (fun x => u x j)) (hv : ∀ j, Reg (fun x => v x j)) (i : Fin c) :
    Reg (fun x => L (u x) (v x) i) := by
  have h (r j) : Reg (fun x => LinearMap.toMatrix' (L (u x)) r j) := by
    simp only [LinearMap.toMatrix'_apply]
    exact lin (L.flip (Pi.single j 1)) hu r
  simpa only [LinearMap.toMatrix'_mulVec] using
    matvec (M := fun x => LinearMap.toMatrix' (L (u x))) h hv i

theorem minors {M : (ι → k) → Matrix (Fin a) (Fin a) k}
    (hM : ∀ i j, Reg (fun x => M x i j)) :
    Reg (fun x => (M x).det) ∧ ∀ i j, Reg (fun x => (M x).adjugate i j) := by
  choose P hP using hM
  let A := Matrix.of P
  have he (x : ι → k) : (eval x).mapMatrix A = M x := by
    ext i j
    exact hP i j x
  refine ⟨⟨A.det, fun x => by rw [RingHom.map_det, he]⟩, fun i j =>
    ⟨A.adjugate i j, fun x => ?_⟩⟩
  change (eval x).mapMatrix A.adjugate i j = _
  rw [RingHom.map_adjugate, he]

theorem meet [Infinite k] (hf : Reg f) (hg : Reg g) {x y : ι → k}
    (hx : f x ≠ 0) (hy : g y ≠ 0) : ∃ z, f z ≠ 0 ∧ g z ≠ 0 := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  by_contra! h
  have hpq : P * Q = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul,map_zero,hP,hQ]
    by_cases hz : f z = 0
    · rw [hz,zero_mul]
    rw [h z hz,mul_zero]
  rcases mul_eq_zero.mp hpq with h | h
  · exact hx (by rw [← hP, h, map_zero])
  · exact hy (by rw [← hQ, h, map_zero])

end Reg
end Orbit435


namespace Orbit435

variable {k ι : Type} [Field k] {a b : ℕ}

abbrev Arr (k : Type) [Field k] (a b : ℕ) := (Fin a → k) →ₗ[k] (Fin b → k)

noncomputable def square (G : Arr k a b) (T : Arr k b a) (B : Arr k b b) :=
  LinearMap.toMatrix' (G.comp T + B)

/-- Project a trial vector into the kernel without dividing by a minor. -/
noncomputable def adjust (G : Arr k a b) (T : Arr k b a) (B : Arr k b b) (z : Fin a → k) :=
  (square G T B).det • z - T ((square G T B).adjugate.mulVec (G z))

theorem adjust_ker (G : Arr k a b) (T : Arr k b a) (B : Arr k b b) (z : Fin a → k)
    (h : Disjoint G.range B.range) : G (adjust G T B z) = 0 := by
  let M := square G T B
  let y := M.adjugate.mulVec (G z)
  have he : G (T y) + B y = M.det • G z := by
    calc
      _ = M.mulVec y := (LinearMap.toMatrix'_mulVec (G.comp T + B) y).symm
      _ = _ := by
        unfold y
        rw [Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec]
  apply Submodule.disjoint_def.mp h _ (LinearMap.mem_range_self G _)
  refine ⟨y,?_⟩
  unfold adjust
  rw [map_sub,map_smul]
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans he))

theorem adjust_eq (G : Arr k a b) (T : Arr k b a) (B : Arr k b b) (z : Fin a → k)
    (hz : G z = 0) : adjust G T B z = (square G T B).det • z := by
  simp [adjust,hz]

def Family (F : (ι → k) → Arr k a b) : Prop :=
  ∀ (z : (ι → k) → Fin a → k), (∀ i, Reg (fun x => z x i)) →
    ∀ i, Reg (fun x => F x (z x) i)

theorem chart {G : (ι → k) → Arr k a b} {T : (ι → k) → Arr k b a} (B : Arr k b b)
    {z : (ι → k) → Fin a → k} (hG : Family G) (hT : Family T)
    (hz : ∀ i, Reg (fun x => z x i)) :
    Reg (fun x => (square (G x) (T x) B).det) ∧
    ∀ i, Reg (fun x => adjust (G x) (T x) B (z x) i) := by
  let M := fun x => square (G x) (T x) B
  have hM (i j) : Reg (fun x => M x i j) := by
    simp only [M,square,LinearMap.toMatrix'_apply,LinearMap.add_apply,LinearMap.comp_apply]
    exact (hG (fun x => T x (Pi.single j 1))
      (hT (fun _ => Pi.single j 1) (fun _ => Reg.const _)) i).add (Reg.const _)
  obtain ⟨hd,ha⟩ := Reg.minors (M := M) hM
  have hy := Reg.matvec (M := fun x => (M x).adjugate) (u := fun x => G x (z x))
    ha (hG z hz)
  exact ⟨hd,fun i => (hd.mul (hz i)).sub
    (hT (fun x => (M x).adjugate.mulVec (G x (z x))) hy i)⟩

end Orbit435

namespace Orbit435
open MvPolynomial

variable {k : Type} [Field k] {g u N : ℕ}

theorem inKernel (F : Arr k u g) (h : g < u) :
    ∃ s, s ≠ 0 ∧ F s = 0 := by
  have hn : F.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_pi])
  by_contra! he
  apply hn
  apply eq_bot_iff.mpr
  intro s hs
  change s = 0
  exact Classical.byContradiction fun h => he s h hs

theorem coord {s : Fin u → k} (h : s ≠ 0) : ∃ i, s i ≠ 0 := by
  by_contra! he
  exact h (funext he)

/-- Join two incident pairs by a polynomial path. Interpolate right inverses
only at the endpoints. The adjugate keeps the whole path incident. -/
theorem path (L : (Fin u → k) →ₗ[k] Arr k N g)
    {s₀ s₁ : Fin u → k} {v₀ v₁ : Fin N → k}
    (h₀ : Function.Surjective (L s₀)) (h₁ : Function.Surjective (L s₁))
    (h₀' : L s₀ v₀ = 0) (h₁' : L s₁ v₁ = 0) :
    ∃ (s : (Unit → k) → Fin u → k) (v : (Unit → k) → Fin N → k),
      s 0 = s₀ ∧ s 1 = s₁ ∧ v 0 = v₀ ∧ v 1 = v₁ ∧
      (∀ i, Reg (fun x => s x i)) ∧ (∀ i, Reg (fun x => v x i)) ∧
      (∀ x, L (s x) (v x) = 0) := by
  obtain ⟨T₀,ht₀⟩ := (L s₀).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h₀)
  obtain ⟨T₁,ht₁⟩ := (L s₁).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr h₁)
  let s := fun x : Unit → k => (1 - x ()) • s₀ + x () • s₁
  let z := fun x : Unit → k => (1 - x ()) • v₀ + x () • v₁
  let T := fun x : Unit → k => (1 - x ()) • T₀ + x () • T₁
  let v := fun x => adjust (L (s x)) (T x) 0 (z x)
  have ht : Reg (fun x : Unit → k => x ()) := Reg.var ()
  have hc := (Reg.const 1).sub ht
  have hs (i) : Reg (fun x => s x i) :=
    (hc.mul (Reg.const (s₀ i))).add (ht.mul (Reg.const (s₁ i)))
  have hz (i) : Reg (fun x => z x i) :=
    (hc.mul (Reg.const (v₀ i))).add (ht.mul (Reg.const (v₁ i)))
  have hT : Family T := by
    intro y hy i
    exact (hc.mul (Reg.lin T₀ (u := y) hy i)).add (ht.mul (Reg.lin T₁ (u := y) hy i))
  have hG : Family (fun x => L (s x)) := fun y hy =>
    Reg.bil L (u := s) (v := y) hs hy
  refine ⟨s,v,by simp [s],by simp [s],?_,?_,hs,
    (chart 0 (z := z) hG hT hz).2,fun x => adjust_ker _ _ _ _ (by simp)⟩
  · have he : v 0 = adjust (L s₀) T₀ 0 v₀ := by simp [v,s,T,z]
    rw [he, adjust_eq _ _ _ _ h₀']
    simp [square,ht₀]
  · have he : v 1 = adjust (L s₁) T₁ 0 v₁ := by simp [v,s,T,z]
    rw [he, adjust_eq _ _ _ _ h₁']
    simp [square,ht₁]

/-- A polynomial certificate for staying on the full-rank locus. -/
theorem fullChart (F : (Fin N → k) →ₗ[k] Arr k u g)
    (v : Fin N → k) (hf : Function.Surjective (F v)) :
    ∃ H : (Fin N → k) → k, Reg H ∧ H v ≠ 0 ∧
      ∀ y, H y ≠ 0 → Function.Surjective (F y) := by
  obtain ⟨T,hT⟩ := (F v).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  let H := fun w => (square (F w) T 0).det
  have hF : Family (fun w => F w) := fun z hz =>
    Reg.bil F (u := id) (v := z) (fun i => Reg.var i) hz
  have hT' : Family (fun _ : Fin N → k => T) := fun z hz => Reg.lin T (u := z) hz
  refine ⟨H,(chart 0 (z := fun _ => 0) hF hT' (fun _ => Reg.const _)).1,?_,?_⟩
  · simp [H,square,hT]
  intro y hy b
  have hm : Function.Surjective (square (F y) T 0).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hy))
  obtain ⟨x,hx⟩ := hm b
  refine ⟨T x, ?_⟩
  unfold square at hx
  rw [add_zero, LinearMap.toMatrix'_mulVec] at hx
  exact hx

theorem dense [Infinite k] (L : (Fin u → k) →ₗ[k] Arr k N g)
    (A : MvPolynomial (Fin u) k) (D : MvPolynomial (Fin u ⊕ Fin N) k)
    (ha : A ≠ 0) (hL : ∀ s, s ≠ 0 → Function.Surjective (L s))
    (hs : ∀ s, eval s A ≠ 0 → s ≠ 0) (hu : g < u)
    (van : ∀ s, eval s A ≠ 0 → ∀ x, Function.Surjective (L.flip x) →
      L s x = 0 → eval (Sum.elim s x) D = 0)
    (s : Fin u → k) (x : Fin N → k) (hf : Function.Surjective (L.flip x))
    (hk : L s x = 0) : eval (Sum.elim s x) D = 0 := by
  have good : ∃ y, eval y A ≠ 0 := by
    by_contra! h
    exact ha (MvPolynomial.funext fun y => by rw [h, map_zero])
  obtain ⟨y,hy⟩ := good
  obtain ⟨H,hH,hn,hfull⟩ := fullChart L.flip x hf
  have nonzero (z : Fin u → k) (hz : z ≠ 0) (hl : L z x = 0) :
      eval (Sum.elim z x) D = 0 := by
    by_contra hd
    obtain ⟨t,v,ht0,ht1,hv0,_,ht,hv,hker⟩ :=
      path L (v₀ := x) (v₁ := 0) (hL z hz) (hL y (hs y hy)) hl (map_zero _)
    have hA := Reg.subst A (u := t) ht
    have hD := Reg.subst D (u := fun a => Sum.elim (t a) (v a))
      (fun i => by cases i with | inl a => exact ht a | inr b => exact hv b)
    obtain ⟨P,hP⟩ := hH
    have hQ := Reg.subst P (u := v) hv
    obtain ⟨a,h₁,h₂⟩ := Reg.meet (x := 0) (y := 1) (hD.mul hQ) hA
      (by rw [ht0,hv0,hP]; exact mul_ne_zero hd hn) (by rw [ht1]; exact hy)
    have hv' := right_ne_zero_of_mul h₁
    rw [hP] at hv'
    exact left_ne_zero_of_mul h₁ (van (t a) h₂ (v a) (hfull _ hv') (hker a))
  by_cases h : s ≠ 0
  · exact nonzero s h hk
  rw [not_ne_iff.mp h]
  obtain ⟨z,hz,hl⟩ := inKernel (L.flip x) hu
  let w := fun a : Unit → k => a () • z
  have hv (i) : Reg (fun a => w a i) := (Reg.var ()).mul (Reg.const (z i))
  have hD := Reg.subst D (u := fun a => Sum.elim (w a) x)
    (fun i => by cases i with | inl a => exact hv a | inr b => exact Reg.const _)
  by_contra hd
  obtain ⟨a,h₁,h₂⟩ := Reg.meet (x := 0) (y := 1) hD (Reg.var ())
    (by simpa only [w,Pi.zero_apply,zero_smul] using hd) one_ne_zero
  exact h₁ (nonzero (w a) (smul_ne_zero h₂ hz)
    (show L.flip x (w a) = 0 by rw [show w a = a () • z from rfl, map_smul, hl, smul_zero]))

end Orbit435

theorem Conjectures.LanglandsBridges.QuotientPencilOrbitChart : (by
  classical
  exact
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k 3]
      (g n : ℕ), 1 < g → 30*(2*g-2) < n+(2*g-2) →
      let I := Fin n
      let J := Fin (n+1-g)
      let K := Fin (n+g-1)
      let S := J → k
      let W := K → k
      let H := Fin g → k
      let A := I → k
      ∀ (cup : S →ₗ[k] W →ₗ[k] H)
        (good : Set S) (bd : S → A →ₗ[k] W),
        let full := fun x : W => Function.Surjective (fun s => cup s x)
        let one : A := fun _ => 1
        (∀ s : S, (s ≠ 0 → Function.Surjective (cup s))) →
        (∀ s ∈ good, s ≠ 0) →
        (∃ P : MvPolynomial J k, P ≠ 0 ∧
          ∀ s : S, (MvPolynomial.eval s P ≠ 0 → s ∈ good)) →
        (∀ s ∈ good, LinearMap.range (bd s) = LinearMap.ker (cup s) ∧
          ∀ a : A, (bd s a = 0 ↔ ∃ y : k, a = y • one)) →
        (∀ (P : MvPolynomial (J ⊕ K) k),
          ((∀ s ∈ good, ∀ x, (full x → cup s x = 0 →
            MvPolynomial.eval (Sum.elim s x) P = 0)) →
            ∀ s x, (full x → cup s x = 0 →
              MvPolynomial.eval (Sum.elim s x) P = 0))) ∧
        (∀ (x : W) (V : Type) [AddCommGroup V] [Module k V]
          (res : V →ₗ[k] S) (p : V) (val : S → V → A),
          LinearMap.range res = LinearMap.ker (cup.flip x) →
          (∀ v, (res v = 0 ↔ ∃ t : k, v = t • p)) →
          (∀ v, (res v ∈ good →
            bd (res v) (val (res v) v) = x ∧
            ∀ t : k, val (res v) (v + t • p) = val (res v) v + t • one)) →
          Set.BijOn (fun v => (res v, val (res v) v))
            {v | res v ∈ good} {z : S × A | z.1 ∈ good ∧ bd z.1 z.2 = x}) ∧
        (∀ (s : S) (a : A) (t : k), s ∈ good →
          let D := fun i => 1 + t * a i
          (∀ i, D i ≠ 0) →
          let x := bd s (fun i => a i / D i)
          full x →
          ∀ (Y : Type) [AddCommGroup Y] [Module k Y]
            (move : (Y × S) →ₗ[k] W) (err : Y →ₗ[k] H),
            (∀ y v, cup s (move (y,v)) + cup v x + err y = 0) →
            Function.Surjective (fun q : Y × S × A × k =>
              let y := q.1
              let v := q.2.1
              let da := q.2.2.1
              let dt := q.2.2.2
              (y, move (y,v) + bd s (fun i => (da i - (a i)^2*dt)/(D i)^2), dt)))) := by
  classical
  intro k _ _ _ g n hg hn I J K S W H A cup good bd full one hc hnz hgen hbd
  obtain ⟨Q,hQ,hgood⟩ := hgen
  refine ⟨?_,?_,?_⟩
  · intro P van
    have hdim : g < n+1-g := by omega
    exact Orbit435.dense cup Q P hQ hc (fun s h => hnz s (hgood s h)) hdim
      (fun s h => van s (hgood s h))
  · intro x V _ _ res p val hr hk hv
    have hp : res p = 0 := (hk p).mpr ⟨1, (one_smul k p).symm⟩
    refine ⟨fun v h => ⟨h,(hv v h).1⟩,?_,?_⟩
    · intro v h w _ he
      have hs : res v = res w := congrArg Prod.fst he
      have he' : val (res v) v = val (res w) w := congrArg Prod.snd he
      obtain ⟨t,ht⟩ := (hk (w-v)).mp (by rw [map_sub,← hs,sub_self])
      have hw : w = v + t • p := by rw [← ht]; abel
      rw [← hs, hw, (hv v h).2] at he'
      have hz : t • one = 0 := add_left_cancel (he'.symm.trans (add_zero _).symm)
      have ht0 : t = 0 := by
        have h0 := congrFun hz (⟨0,by omega⟩ : Fin n)
        change t * (1 : k) = 0 at h0
        simpa only [mul_one] using h0
      rw [hw, ht0, zero_smul, add_zero]
    · rintro ⟨s,a⟩ ⟨(h : s ∈ good),(ha : bd s a = x)⟩
      have hh : s ∈ LinearMap.range res := by
        rw [hr]
        change cup s x = 0
        exact LinearMap.mem_ker.mp (((hbd s h).1 ▸
          (show x ∈ LinearMap.range (bd s) from ⟨a,ha⟩)) : x ∈ LinearMap.ker (cup s))
      obtain ⟨v,rfl⟩ := hh
      obtain ⟨t,ht⟩ := ((hbd _ h).2 (a-val (res v) v)).mp
        (by rw [map_sub, ha, (hv _ h).1, sub_self])
      have hs : res (v + t • p) = res v := by rw [map_add, map_smul, hp, smul_zero, add_zero]
      refine ⟨v + t • p, (show res (v + t • p) ∈ good by rw [hs]; exact h), ?_⟩
      change (res (v+t • p),val (res (v+t • p)) (v+t • p)) = (res v,a)
      rw [hs, (hv _ h).2, ← ht, add_sub_cancel]
  · intro s a t hs D hd x hx Y _ _ move err hmove
    rintro ⟨y,w,dt⟩
    obtain ⟨v,hv⟩ := hx (-(cup s w + err y))
    change cup v x = _ at hv
    have hker : w - move (y,v) ∈ LinearMap.ker (cup s) := by
      rw [LinearMap.mem_ker, map_sub]
      have he := hmove y v
      rw [hv] at he
      linear_combination (norm := abel) -he
    rw [← (hbd s hs).1] at hker
    obtain ⟨z,hz⟩ := hker
    let da : A := fun i => z i * (D i)^2 + a i ^ 2 * dt
    have he : (fun i => (da i - a i ^ 2 * dt) / D i ^ 2) = z := by
      funext i
      unfold da
      rw [add_sub_cancel_right, mul_div_cancel_right₀ _ (pow_ne_zero 2 (hd i))]
    refine ⟨(y,v,da,dt), ?_⟩
    dsimp only
    rw [he, hz, add_sub_cancel]
