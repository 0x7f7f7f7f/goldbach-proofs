import Conjectures.Bsd.ClosureApexGateW28Reserve.AGWind
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase13

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- SPDX-License-Identifier: Apache-2.0
   Link the merged prism witnesses and W7a certificates to the original
   structures used by the pressure and inventory proofs. -/

noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.AG

open OAI.NumberTheory.RankCircuits
open OAI.NumberTheory.EllipticRank
open Conjectures.Bsd

/- Use the actual sequence object to change namespaces. In particular there is
   no comparison of two independently chosen families of finite subrings. -/
variable {p : Nat.Primes}

private theorem shift_eq {A : Type} [NormedCommRing A] (i : ℤ) :
    W.shift (A := A) i = ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W.shift (A := A) i := by
  apply RingHom.ext
  intro x
  rfl

private theorem delta_eq (p : Nat.Primes) {A : Type} [NormedCommRing A]
    [NormedAlgebra (Cp p) A] :
    (W.delta p : (ℤ → A) → ℤ → A) = ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W.delta p := by
  funext x
  unfold W.delta ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W.delta
  rw [shift_eq] <;> rfl

private theorem valid_move {A : Type} [NormedCommRing A] [NormedAlgebra (Cp p) A]
    {n : ℕ} {x : ℤ → A}
    (h : ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W.Valid p n x) : W.Valid p n x := by
  unfold W.Valid
  rw [delta_eq p]
  exact h

section
variable {A : Type} [NormedCommRing A] [WBase A] [ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.WBase A]
    [NormedAlgebra (Cp p) A]

def moveW (x : ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W p A) : W p A :=
  W.mk (ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W.seq x) (fun n => valid_move (ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W.valid x n))

theorem seq_move (x : ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W p A) :
    W.seq (moveW x) = ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W.seq x := rfl

def pushW : ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W p A →+* W p A where
  toFun := moveW
  map_one' := by
    apply W.seq_inj
    simp only [seq_move, map_one]
  map_zero' := by
    apply W.seq_inj
    simp only [seq_move, map_zero]
  map_add' x y := by
    apply W.seq_inj
    simp only [seq_move, map_add]
  map_mul' x y := by
    apply W.seq_inj
    simp only [seq_move, map_mul]

theorem move_teich (x : ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W p A)
    (h : ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W.IsTeich x) : W.IsTeich (pushW (p := p) x) := by
  change W.D (moveW x) = 0
  apply W.seq_inj
  rw [W.seq_D,seq_move,map_zero,delta_eq p]
  have he := congrArg ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W.seq (show ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W.D x = 0 from h)
  rw [ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W.seq_D,map_zero] at he
  exact he

theorem move_ghost (i : ℤ) (x : ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W p A) :
    W.ghost i (pushW (p := p) x) = ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.W.ghost i x := rfl

end

def rawPrism {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {J : ℤ}
    {v : W1.FinEmb K p}
    (P : ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.WPrism v J) :
    PrismRaw v J where
  R := P.R
  ring := P.ring
  isDomain := P.isDomain
  localRing := P.localRing
  u := P.u
  μ := P.μ
  map := (pushW (A := Cp p) (p := p)).comp P.map
  e := P.e
  Xi := P.Xi
  β := P.β
  c := P.c

section
variable {K : Type} [Field K] [NumberField K] {J : ℤ}
    {v : W1.FinEmb K p}
    (P : ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.WPrism v J)

theorem zeta_push (j : WPrism.Shift J) : (rawPrism P).ζ j = P.ζ j := by
  apply RingHom.ext
  intro r
  exact move_ghost j.val (P.map r)

theorem eval_push (i : WPrism.Node K J) : (rawPrism P).eval i = P.eval i := by
  unfold PrismRaw.eval ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PrismRaw.eval
  rw [zeta_push] <;> rfl

end

set_option maxHeartbeats 400000 in
def prism {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {J : ℤ}
    {v : W1.FinEmb K p}
    (P : ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.WPrism v J) :
    WPrism v J where
  toPrismRaw := rawPrism P
  q_gt := P.q_gt
  p_prime := P.p_prime
  u_prime := P.u_prime
  p_ndvd := P.p_ndvd
  u_ndvd := P.u_ndvd
  maximal := P.maximal
  μ_pos := P.μ_pos
  teich := move_teich _ P.teich
  teich_norm := by
    change ‖W.ghost 0 (pushW (A := Cp p) (p := p) (P.map P.u))‖ = Real.exp (-P.μ)
    rw [move_ghost]
    exact P.teich_norm
  e_pos := P.e_pos
  e_mul := P.e_mul
  ζ_lifts j x h := by
    rw [zeta_push]
    exact P.ζ_lifts j x h
  Xi_eq := P.Xi_eq
  prod_beta := P.prod_beta
  beta_reg := P.beta_reg
  beta_dvd i x := by
    rw [eval_push]
    exact P.beta_dvd i x
  U_not := P.U_not
  p_not := P.p_not
  beta_unit i x h := by
    rw [eval_push] at h
    exact P.beta_unit i x h
  beta_card := P.beta_card
  c_eq := P.c_eq
  c_symm := P.c_symm
  c_self := P.c_self
  c_sum := P.c_sum
  c_sum_ne := P.c_sum_ne
  c_residue := P.c_residue
  c_norm := P.c_norm
  c_frob := P.c_frob
  ram_lb := P.ram_lb

theorem prismAPI [A : ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PrismAPI] :
    PrismAPI where
  fine v J ε h := by
    obtain ⟨P,g⟩ := A.fine v J ε h
    exact ⟨prism P, g⟩
  local_frac := A.local_frac

theorem wAPI [ShaAvInitialBaseV1.OAI.NumberTheory.RankCircuits.PrismAPI] :
    Spectrum.WAPI := by
  letI := prismAPI
  exact Spectrum.wapi_of_prism

end Conjectures.Bsd.ShaInitialV2.AG
end
