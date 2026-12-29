import Mathlib

theorem Conjectures.LanglandsBridges.MovingMinusculeCasimirInsertions : (by
  classical
  exact
    ∀ (E X : Type) [Field E] [CharZero E] [AddCommGroup X] [Module E X]
      (n : ℕ), 1 ≤ n →
      let I := Fin n
      let A := Module.End E X
      let G := Equiv.Perm I
      ∀ (col : I → Bool) (Ω cup : I → I → A)
        (base image : Submodule E X)
        (U : G → Fin (n+1) → Submodule E X),
        let wt := fun i j : I => if col i = col j then (4 : E)/3 else 2/3
        let ins := fun i j : I => cup i j * (wt i j • (1 : A) - Ω i j)
        let step := fun (g : G) (i : I) =>
          ∑ j : I, if j < i then ins (g j) (g i) else 0
        let acts := fun (B : A) (P Q : Submodule E X) => ∀ x ∈ P, B x ∈ Q
        (∀ g, U g 0 = base ∧ U g (Fin.last n) = image) →
        (∀ (g : G) (i : I),
          let P := U g i.castSucc
          let Q := U g i.succ
          P ≤ Q ∧
          ∃ (O S D L Z F : Type)
            (_ : AddCommGroup O) (_ : Module E O)
            (_ : AddCommGroup S) (_ : Module E S)
            (_ : AddCommGroup D) (_ : Module E D)
            (_ : AddCommGroup L) (_ : Module E L)
            (_ : AddCommGroup Z) (_ : Module E Z)
            (_ : AddCommGroup F) (_ : Module E F)
            (res : L →ₗ[E] O) (δ : O →ₗ[E] S) (ev : S →ₗ[E] D)
            (forget : F →ₗ[E] S) (trace : S →ₗ[E] Z) (graph : Z →ₗ[E] O)
            (atEdge : I → Z →ₗ[E] A) (field : O →ₗ[E] A)
            (line : F) (b c s : E),
            LinearMap.range res = LinearMap.ker (ev.comp δ) ∧
            ev.comp forget = 0 ∧ Function.Injective trace ∧
            trace.comp (δ.comp graph) = LinearMap.id ∧
            (∀ a, acts (field (res a)) P Q) ∧
            (∀ z, ∀ x ∈ P,
              field (graph z) x =
                (∑ j : I, if j < i then
                  cup (g j) (g i) (atEdge j z x) else 0)) ∧
            s ≠ 0 ∧ b + c * (4/3) = 4*s ∧ -b + c * (2/3) = 2*s ∧
            (∀ j : I, j < i →
              let l := g j
              let t := g i
              let sign : E := if col l = col t then 1 else -1
              atEdge j (trace (forget line)) =
                (sign*b) • (1 : A) + c • Ω l t - (3*s*wt l t) • (1 : A))) →
        ∀ (g : G) (p : I → Bool) (x : X), x ∈ base →
          ∃ v : Fin (n+1) → X, v 0 = x ∧
            (∀ i : I, v i.succ =
              if p i then step g i (v i.castSucc) else v i.castSucc) ∧
            v (Fin.last n) ∈ image) := by
  classical
  intro E X _ _ _ _ n hn I A G col Ω cup base image U wt ins step acts hU hstep g p x hx
  have good (i : I) : acts (step g i) (U g i.castSucc) (U g i.succ) := by
    intro v hv
    obtain ⟨_, O, S, D, L, Z, F, _, _, _, _, _, _, _, _, _, _, _, _,
      res, δ, ev, forget, trace, graph, atEdge, field, line, b, c, s, hr,
      hef, hti, ht, ha, he, hs, h₁, h₂, hj⟩ := hstep g i
    let z := trace (forget line)
    have hz : δ (graph z) = forget line := by
      apply hti
      exact DFunLike.congr_fun ht z
    have hmem : graph z ∈ LinearMap.range res := by
      rw [hr, LinearMap.mem_ker, LinearMap.comp_apply, hz]
      exact DFunLike.congr_fun hef line
    obtain ⟨a,ha'⟩ := hmem
    have hg := ha a v hv
    rw [ha', he z v hv] at hg
    have hb : b = 0 := by linear_combination (1 / 3) * h₁ - (2 / 3) * h₂
    have hc : c = 3*s := by linear_combination (1 / 2) * h₁ + (1 / 2) * h₂
    have heq (j : I) (hlt : j < i) :
        atEdge j z = (-(3*s)) • (wt (g j) (g i) • (1 : A) - Ω (g j) (g i)) := by
      have out := hj j hlt
      dsimp only at out
      rw [hb,hc,mul_zero,zero_smul,zero_add] at out
      rw [out,neg_smul,smul_sub,smul_smul,neg_sub]
    apply (Submodule.smul_mem_iff (U g i.succ) (show -(3*s) ≠ 0 by
      exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) hs))).mp
    convert hg using 1
    dsimp only [step]
    rw [LinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : j < i
    · rw [if_pos hlt,if_pos hlt,heq j hlt]
      exact (map_smul (cup (g j) (g i)) (-(3*s))
        ((wt (g j) (g i) • (1 : A) - Ω (g j) (g i)) v)).symm
    · simp [hlt]
  let v : Fin (n+1) → X := Fin.induction (motive := fun _ => X) x
    (fun j y => if p j then step g j y else y)
  have hv (i : Fin (n+1)) : v i ∈ U g i := by
    induction i using Fin.induction with
    | zero => rw [(hU g).1]; exact hx
    | succ j ih =>
      rw [show v j.succ = (if p j then step g j (v j.castSucc) else v j.castSucc) from
        Fin.induction_succ _ _ _]
      split
      · exact good j _ ih
      · exact (hstep g j).1 ih
  refine ⟨v, rfl, fun j => Fin.induction_succ _ _ _, ?_⟩
  exact (hU g).2 ▸ hv (Fin.last n)
