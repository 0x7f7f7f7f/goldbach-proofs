import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Walk

-- Uses the Fourier inversion and Parseval results in Sun24ExceptionalSet11Part16
-- by allezgavin, together with the centered residue counts in Completion.
noncomputable section
open Finset S24
open scoped Classical
namespace HalfSun
def zoom (u : ℕ) (B : Finset (ℕ×ℕ)) := B.image fun z => (u*z.1,u*z.2)

def bw (S : Finset ℕ) (B : Finset (ℕ×ℕ)) (q k : ℕ) :=
  ∑ u ∈ S.filter (fun u => u.Coprime q), beta q (zoom u B) (fun _=>1) (k:ℤ)

private lemma scale_iff {q u : ℕ} (hu : u.Coprime q) (a t x : ZMod q) :
    xvF ((u:ZMod q)*a) ((u:ZMod q)*t) = x ↔
      xvF a t = (u:ZMod q)⁻¹ ^ 4 * x := by
  have hv := (ZMod.isUnit_iff_coprime _ _).mpr hu
  have he := ZMod.mul_inv_of_unit _ hv
  have hom : xvF ((u:ZMod q)*a) ((u:ZMod q)*t) = (u:ZMod q)^4 * xvF a t := by
    unfold xvF
    ring
  have hinj : (u:ZMod q)^4 * xvF a t = (u:ZMod q)^4 * ((u:ZMod q)⁻¹ ^ 4 * x) ↔
      xvF a t = (u:ZMod q)⁻¹ ^ 4 * x := (hv.pow 4).mul_right_inj
  rw [hom, ← hinj,
    ← mul_assoc, ← mul_pow, he, one_pow, one_mul]

private lemma scale_rho {q u : ℕ} [NeZero q] (hu : u.Coprime q) (n : ℕ) :
    (rho q n : ℂ) = (rho q ((u:ZMod q)⁻¹ ^ 4 * (n:ZMod q)).val : ℂ) := by
  let c := ((ZMod.isUnit_iff_coprime _ _).mpr hu).unit
  let e := Equiv.prodCongr c.mulLeft c.mulLeft
  rw [xvRho_sum, xvRho_sum, ← Equiv.sum_comp e]
  apply sum_congr rfl
  intro z _
  change (if xvF ((u:ZMod q)*z.1) ((u:ZMod q)*z.2) = (n:ZMod q) then (1:ℂ) else 0) = _
  simp only [ZMod.natCast_zmod_val,scale_iff hu]

private lemma scale_V {q u : ℕ} [NeZero q] (hu : u.Coprime q) (hp : 0 < u)
    (B : Finset (ℕ × ℕ)) (n : ℕ) :
    V q (zoom u B) (fun _ => 1) n =
      raw q B ((u:ZMod q)⁻¹ ^ 4 * (n:ZMod q)) := by
  have hi : Set.InjOn (fun z : ℕ × ℕ => (u*z.1,u*z.2)) B := by
    intro z _ y _ h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.fst h))
      (Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.snd h))
  have he (a t : ℕ) : F0 (u*a) (u*t) % q = n % q ↔
      F0 a t % q = ((u:ZMod q)⁻¹ ^ 4 * (n:ZMod q)).val % q := by
    change Nat.ModEq q (F0 (u*a) (u*t)) n ↔ Nat.ModEq q (F0 a t) _
    rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff,
      xvF_natCast,xvF_natCast,Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val]
    exact scale_iff hu _ _ _
  unfold V zoom raw
  rw [sum_image hi, V, scale_rho hu n]
  simp only [he]

private lemma bw_eq (S : Finset ℕ) (B : Finset (ℕ×ℕ)) (q : ℕ) [NeZero q]
    (hS : ∀ u ∈ S, 0 < u) (k : ℕ) :
    bw S B q k = freq q (fun n => walk S (raw q B) (n:ZMod q)) k := by
  change (∑ u ∈ S.filter (fun u => u.Coprime q),
    freq q (V q (zoom u B) (fun _ => 1)) k) = _
  simp only [freq, ← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [← sum_mul]
  congr 1
  unfold walk turn
  rw [← sum_filter]
  exact sum_congr rfl fun u hu => scale_V (mem_filter.mp hu).2 (hS u (mem_filter.mp hu).1) B n

theorem bw_parseval (S : Finset ℕ) (B : Finset (ℕ×ℕ)) (q : ℕ) [NeZero q]
    (hS : ∀ u ∈ S, 0 < u) :
    (q:ℝ)*(∑ k∈Icc 1 q, ‖bw S B q k‖^2) = mass (walk S (raw q B)) := by
  simp_rw [bw_eq S B q hS]
  rw [parseval_freq (Nat.pos_of_ne_zero (NeZero.ne q))]
  exact xvSum_range q (fun x => ‖walk S (raw q B) x‖^2)

end HalfSun
