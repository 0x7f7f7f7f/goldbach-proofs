import Mathlib

section
namespace WeilSector

theorem extend {Γ B : Type} [Group Γ] [Finite Γ] [Group B] (Δ : Subgroup Γ)
    (ρ : ↥Δ →* MulAut B) (D : Subgroup B) (z : B)
    (hz : ∀ a : ↥Δ, z⁻¹ * ρ a z ∈ D) :
    ∃ b : Γ → B, ((∀ (a : ↥Δ) (s : Γ), b ((a : Γ) * s) = ρ a (b s)) ∧
      ∀ s t, (b s)⁻¹ * b (s*t) ∈ D) ∧ b 1 = z := by
  let q : Γ → Quotient (QuotientGroup.rightRel Δ) := Quotient.mk _
  have hq (a : Δ) (s : Γ) : q s = q (a.val * s) := by
    apply Quotient.sound
    change QuotientGroup.rightRel Δ s (a.val * s)
    rw [QuotientGroup.rightRel_apply, mul_inv_cancel_right]
    exact a.property
  have hout (s : Γ) : s * (q s).out⁻¹ ∈ Δ := by
    apply QuotientGroup.rightRel_apply.mp
    exact Quotient.exact (Quotient.out_eq (q s))
  let p : Γ → Δ := fun s => ⟨s * (q s).out⁻¹, hout s⟩
  have hp (a : Δ) (s : Γ) : p (a.val * s) = a * p s := by
    apply Subtype.ext
    change a.val * s * (q (a.val * s)).out⁻¹ = a.val * (s * (q s).out⁻¹)
    rw [← hq a s, mul_assoc]
  -- Right normalization preserves left equivariance.
  let r := fun s => p s * (p 1)⁻¹
  refine ⟨fun s => ρ (r s) z, ⟨?_, ?_⟩, ?_⟩
  · intro a s
    have hr : r (a.val * s) = a * r s := by unfold r; rw [hp, mul_assoc]
    change ρ (r (a.val * s)) z = ρ a (ρ (r s) z)
    rw [hr, map_mul]
    rfl
  · intro s t
    have h := D.mul_mem (D.inv_mem (hz (r s))) (hz (r (s*t)))
    rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at h
  · simp [r]

end WeilSector
end

section
namespace WeilSector

theorem criterion {B Γ : Type} [Group B] [Group Γ] (D : Subgroup B) (b c : Γ → B)
    (hb : ∀ s t, (b s)⁻¹ * b (s*t) ∈ D) (hc : ∀ s t, (c s)⁻¹ * c (s*t) ∈ D)
    (y : B) : (∀ s, (b s)⁻¹ * y * c s ∈ D) ↔ (b 1)⁻¹ * y * c 1 ∈ D := by
  refine ⟨fun h => h 1, ?_⟩
  intro h s
  have hl : (b s)⁻¹ * b 1 ∈ D := by simpa using hb s s⁻¹
  have hr : (c 1)⁻¹ * c s ∈ D := by simpa using hc 1 s
  have hm := D.mul_mem (D.mul_mem hl h) hr
  simpa only [mul_assoc, mul_inv_cancel_left] using hm

theorem constants {Γ B : Type} [Group Γ] [Group B] (Δ : Subgroup Γ) (ρ : ↥Δ →* MulAut B)
    (x : Γ → B) :
    ((∀ (a : ↥Δ) (s : Γ), x ((a : Γ) * s) = ρ a (x s)) ∧ ∀ s t, x (s*t) = x s) ↔
      (∀ a : ↥Δ, ρ a (x 1) = x 1) ∧ (∀ s, x s = x 1) := by
  constructor
  · rintro ⟨he,ht⟩
    have hx (s : Γ) : x s = x 1 := by simpa using ht 1 s
    exact ⟨fun a => (he a 1).symm.trans (hx _),hx⟩
  · rintro ⟨ha,hx⟩
    exact ⟨fun a s => by rw [hx ((a : Γ)*s),hx s,ha a],
      fun s t => (hx (s*t)).trans (hx s).symm⟩

end WeilSector
end

section
namespace WeilSector

theorem radical {Γ B : Type} [Group Γ] [Group B] (Δ : Subgroup Γ)
    (ρ : ↥Δ →* MulAut B) (D : Subgroup B) (P : Set (Set B)) :
    let move := fun (b : B) (S : Set B) => {y : B | b⁻¹ * y * b ∈ S}
    let stable := fun (S : Set B) => ∀ a : ↥Δ, ∀ x : B, (ρ a x ∈ S ↔ x ∈ S)
    (∀ d ∈ D, ∀ S ∈ P, move d S ∈ P) →
    let F := {x : B | ∀ a : ↥Δ, ρ a x = x}
    let co := fun b : Γ → B => ∀ (a : ↥Δ) (s : Γ), b ((a : Γ) * s) = ρ a (b s)
    let fixed := fun x : Γ → B => co x ∧ ∀ s t, x (s*t) = x s
    let goodG := fun b : Γ → B => co b ∧ ∀ s t, (b s)⁻¹ * b (s*t) ∈ D
    let radH := fun b : B => {S : Set B |
      ∃ U ∈ P, stable (move b U) ∧ S = F ∩ move b U}
    let radG := fun b : Γ → B => {S : Set B |
      ∃ U : Γ → Set B, (∀ s, U s ∈ P) ∧
        (∀ (a : ↥Δ) (s : Γ) (x : B), (ρ a x ∈ U ((a : Γ) * s) ↔ x ∈ U s)) ∧
        (∀ s t, move (b (s*t)) (U (s*t)) = move (b s) (U s)) ∧
        S = {y : B | ∃ x : Γ → B, fixed x ∧ x 1 = y ∧
          ∀ s, x s ∈ move (b s) (U s)}}
    ∀ b, goodG b → radG b = radH (b 1) := by
  intro move stable pmove F co fixed goodG radH radG b hb
  have sections (U : Γ → Set B) (T : Set B) (hT : ∀ s, move (b s) (U s) = T) :
      {y : B | ∃ x : Γ → B, fixed x ∧ x 1 = y ∧ ∀ s, x s ∈ move (b s) (U s)} =
        F ∩ T := by
    ext y
    constructor
    · rintro ⟨x, ⟨hco, hx⟩, rfl, hm⟩
      refine ⟨?_, (hT 1) ▸ hm 1⟩
      intro a
      rw [← hco a 1, mul_one]
      simpa only [one_mul] using hx 1 (a : Γ)
    · rintro ⟨hf, ht⟩
      exact ⟨fun _ => y, ⟨fun a _ => (hf a).symm, fun _ _ => rfl⟩,
        rfl, fun s => (hT s).symm ▸ ht⟩
  ext S
  constructor
  · rintro ⟨U, hU, hco, hc, rfl⟩
    have hm (s : Γ) : move (b s) (U s) = move (b 1) (U 1) := by
      simpa only [one_mul] using hc 1 s
    refine ⟨U 1, hU 1, ?_, sections U _ hm⟩
    intro a x
    calc
      ρ a x ∈ move (b 1) (U 1) ↔ ρ a x ∈ move (b ((a : Γ)*1)) (U ((a : Γ)*1)) := by
        rw [hm ((a : Γ)*1)]
      _ ↔ x ∈ move (b 1) (U 1) := by
        simpa only [move, Set.mem_ofPred_eq, hb.1 a 1, map_mul, map_inv] using
          hco a 1 ((b 1)⁻¹ * x * b 1)
  · rintro ⟨U, hu, hs, rfl⟩
    let W := fun s : Γ => {x : B | b s * x * (b s)⁻¹ ∈ move (b 1) U}
    have hm (s : Γ) : move (b s) (W s) = move (b 1) U := by
      ext y
      change b s * ((b s)⁻¹ * y * b s) * (b s)⁻¹ ∈ move (b 1) U ↔ y ∈ move (b 1) U
      rw [show b s * ((b s)⁻¹ * y * b s) * (b s)⁻¹ = y by group]
    refine ⟨W, ?_, ?_, fun s t => (hm (s*t)).trans (hm s).symm, (sections W _ hm).symm⟩
    · intro s
      have hd : (b s)⁻¹ * b 1 ∈ D := by simpa using hb.2 s s⁻¹
      have he : W s = move ((b s)⁻¹ * b 1) U := by
        ext y
        simp only [W, move, Set.mem_ofPred_eq, mul_inv_rev, inv_inv, mul_assoc]
      rw [he]
      exact pmove _ hd _ hu
    · intro a s x
      change b ((a : Γ)*s) * ρ a x * (b ((a : Γ)*s))⁻¹ ∈ move (b 1) U ↔
        b s * x * (b s)⁻¹ ∈ move (b 1) U
      rw [hb.1, ← map_inv, ← map_mul, ← map_mul]
      exact hs a _

end WeilSector
end

theorem Conjectures.LanglandsBridges.WeilRestrictionAllCuspidalSectors : (by
  classical
  exact
    ∀ (Γ B k : Type) [Group Γ] [Finite Γ] [Group B] [Field k] [CharZero k]
      (Δ : Subgroup Γ) (ρ : ↥Δ →* MulAut B) (D : Subgroup B)
      (P : Set (Set B)),
      let move := fun (b : B) (S : Set B) => {y : B | b⁻¹ * y * b ∈ S}
      let stable := fun (S : Set B) => ∀ a : ↥Δ, ∀ x : B, (ρ a x ∈ S ↔ x ∈ S)
      stable (D : Set B) →
      (∀ d ∈ D, ∀ S ∈ P, move d S ∈ P) →
      let F := {x : B | ∀ a : ↥Δ, ρ a x = x}
      let co := fun b : Γ → B => ∀ (a : ↥Δ) (s : Γ), b ((a : Γ) * s) = ρ a (b s)
      let fixed := fun x : Γ → B => co x ∧ ∀ s t, x (s*t) = x s
      let goodH := fun b : B => ∀ a : ↥Δ, b⁻¹ * ρ a b ∈ D
      let goodG := fun b : Γ → B => co b ∧ ∀ s t, (b s)⁻¹ * b (s*t) ∈ D
      let eqH := fun b c : B => ∃ x ∈ F, b⁻¹ * x * c ∈ D
      let eqG := fun b c : Γ → B =>
        ∃ x, fixed x ∧ ∀ s, (b s)⁻¹ * x s * c s ∈ D
      let ratH := fun b : B => {x : B | x ∈ F ∧ b⁻¹ * x * b ∈ D}
      let ratG := fun b : Γ → B => {y : B | ∃ x : Γ → B,
        fixed x ∧ x 1 = y ∧ ∀ s, (b s)⁻¹ * x s * b s ∈ D}
      let radH := fun b : B => {S : Set B |
        ∃ U ∈ P, stable (move b U) ∧ S = F ∩ move b U}
      let radG := fun b : Γ → B => {S : Set B |
        ∃ U : Γ → Set B, (∀ s, U s ∈ P) ∧
          (∀ (a : ↥Δ) (s : Γ) (x : B), (ρ a x ∈ U ((a : Γ) * s) ↔ x ∈ U s)) ∧
          (∀ s t, move (b (s*t)) (U (s*t)) = move (b s) (U s)) ∧
          S = {y : B | ∃ x : Γ → B, fixed x ∧ x 1 = y ∧
            ∀ s, x s ∈ move (b s) (U s)}}
      let cusp := fun (R : Set B) (L : Set (Set B)) (K : Subgroup B) =>
        {f : B → k |
          (∀ x : B, (x ∉ F → f x = 0)) ∧
          (∀ d ∈ R, ∀ x ∈ F, ∀ h ∈ K, f (d*x*h) = f x) ∧
          (∃ A : Finset B, ∀ x ∈ F, (f x ≠ 0 →
            ∃ y ∈ A, ∃ d ∈ R, ∃ h ∈ K, x = d*y*h)) ∧
          ∀ U ∈ L, ∀ x ∈ F,
            let rel := fun u v : B => ∃ d ∈ U ∩ R, (v*x)⁻¹*d*(u*x) ∈ K
            ∀ (m : ℕ) (u : Fin m → B),
              (∀ i, u i ∈ U) →
              (∀ i j, (rel (u i) (u j) → i = j)) →
              (∀ v ∈ U, ∃ i, rel v (u i)) →
              (∑ i, f (u i * x) /
                (({d : B | d ∈ U ∩ R ∧ (u i*x)⁻¹*d*(u i*x) ∈ K}.ncard : ℕ) : k)) = 0}
      (∀ y ∈ F, ∃! x, fixed x ∧ x 1 = y) ∧
      (∀ x, (fixed x → x 1 ∈ F)) ∧
      (∀ z, (goodH z → ∃ b, goodG b ∧ b 1 = z)) ∧
      (∀ b c, (goodG b → goodG c → (eqG b c ↔ eqH (b 1) (c 1)))) ∧
      ∀ b, (goodG b → goodH (b 1) ∧ ratG b = ratH (b 1) ∧ radG b = radH (b 1) ∧
        ∀ K : Subgroup B, ((K : Set B) ⊆ F →
          cusp (ratG b) (radG b) K = cusp (ratH (b 1)) (radH (b 1)) K))) := by
  classical
  intro Γ B k _ _ _ _ _ Δ ρ D P move stable _hD hP F co fixed goodH goodG
    eqH eqG ratH ratG radH radG cusp
  have hf (x : Γ → B) : fixed x ↔ x 1 ∈ F ∧ ∀ s, x s = x 1 :=
    WeilSector.constants Δ ρ x
  have hc (x : B) (hx : x ∈ F) : fixed (fun _ => x) :=
    (hf (fun _ => x)).mpr ⟨hx, fun _ => rfl⟩
  refine ⟨?_, fun x hx => ((hf x).mp hx).1, WeilSector.extend Δ ρ D, ?_, ?_⟩
  · intro y hy
    refine ⟨fun _ => y, ⟨hc y hy, rfl⟩, ?_⟩
    rintro x ⟨hx,he⟩
    exact funext fun s => (((hf _).mp hx).2 s).trans he
  · intro b c hb hc'
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨x 1, ((hf _).mp hx).1, h 1⟩
    · rintro ⟨y,hy,h⟩
      exact ⟨fun _ => y, hc y hy, (WeilSector.criterion D b c hb.2 hc'.2 y).mpr h⟩
  · intro b hb
    have hr : ratG b = ratH (b 1) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl,h⟩
        exact ⟨((hf _).mp hx).1,h 1⟩
      · rintro ⟨hy,h⟩
        exact ⟨fun _ => y,hc y hy,rfl,(WeilSector.criterion D b b hb.2 hb.2 y).mpr h⟩
    have hu : radG b = radH (b 1) := WeilSector.radical Δ ρ D P hP b hb
    refine ⟨?_, hr, hu, fun K _ => by rw [hr, hu]⟩
    intro a
    rw [← hb.1 a 1, mul_one]
    simpa only [one_mul] using hb.2 1 (a : Γ)
