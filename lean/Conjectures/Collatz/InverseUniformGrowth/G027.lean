import Conjectures.Collatz.InverseUniformGrowth.G024
section
 
noncomputable section
namespace MathFind.Raw
open MathFind.Bridge MathFind.Signed MathFind.Collision MathFind.Prefix Finset Real

variable {m N r s : ℕ}

theorem phase_inverse [NeZero N] (x : ZMod N) :
    (starRingEnd ℂ) (phase x) = phase (-x) := by
  have ht : phase x ≠ 0 := norm_ne_zero_iff.mp (by rw [phase_norm]; norm_num)
  apply mul_left_cancel₀ ht
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm,← phase_add,add_neg_cancel,
    phase_zero]
  norm_num

theorem expand_sq [NeZero N] (p : Block) (z : ZMod N) :
    ((‖rawSum p z‖^2:ℝ):ℂ) =
    ∑ i ∈ p.alphabet, ∑ j ∈ p.alphabet, phase (z*((i:ZMod N)-(j:ZMod N))) := by
  rw [Complex.sq_norm,← Complex.mul_conj,rawSum,map_sum,sum_mul]
  refine sum_congr rfl ?_
  intro i _
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by rw [phase_inverse,← phase_add,mul_sub,sub_eq_add_neg]

theorem lift_residue (i j r s : ℕ) :
    ((i:G r s).val ≡ (j:G r s).val [MOD 3^r]) ↔
      (i:Ring3 r) = j := by
  simp only [ZMod.val_natCast,ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_mul_right_mod]

theorem sum_pair_sq (p : Block) (s : ℕ) (a : G p.r s) :
    ∑ y ∈ fiberAt 0 a, ‖rawSum p y‖^2 ≤ (3:ℝ)^p.r * pairs p := by
  let V := fiberAt 0 a
  have he : ((∑ y ∈ V, ‖rawSum p y‖^2:ℝ):ℂ) =
      ∑ i ∈ p.alphabet, ∑ j ∈ p.alphabet,
        ∑ y ∈ V, phase (y*((i:G p.r s)-(j:G p.r s))) := by
    rw [Complex.ofReal_sum]
    simp_rw [expand_sq]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have hs : 0 ≤ ∑ y ∈ V, ‖rawSum p y‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.norm_of_nonneg hs,← Complex.norm_real,he,pairs_eq,mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  unfold V
  simp only [coset_phase,lift_residue]
  split <;> simp [phase_norm]

theorem sum_pair_ambient (p : Block) {N s : ℕ} [NeZero N] (hN : N=3^p.r * 3^s)
    (a : ZMod N) (S : Finset (ZMod N))
    (h : ∀ v ∈ S, advance 0 p.r v = advance 0 p.r a) :
    ∑ y ∈ S, ‖rawSum p y‖^2 ≤ (3:ℝ)^p.r * pairs p := by
  subst N
  exact (sum_le_sum_of_subset_of_nonneg
    (show S ⊆ fiberAt 0 a from fun y hy => mem_filter.mpr ⟨mem_univ _,h y hy⟩)
    (fun _ _ _ => sq_nonneg _)).trans (sum_pair_sq p s a)

theorem unsplit (t r : ℕ) (v : Ring3 m) :
    advance 0 r (advance t 0 v) = advance t r v := by
  rw [← after_add,add_zero,zero_add]

theorem energy_exp (p : Block) : exp (energy p) = (3:ℝ)^p.r * pairs p / (size p)^2 := by
  have hc : full p.r = log ((3:ℝ)^p.r) := (log_pow _ _).symm
  have he : 2*log (size p) = log (size p ^ 2) := by rw [log_pow]; norm_num
  rw [energy_eq,hc,he,exp_sub,exp_add,exp_log (by positivity),
    exp_log (pairs_pos _),exp_log (pow_pos (size_pos _) 2)]

theorem fibre_energy (p : Block) (hr : p.r ≤ m) (u : Ring3 m)
    (S : Finset (Ring3 m)) (h : ∀ v ∈ S, advance p.t p.r v = u) :
    ∑ v ∈ S, level p v ^ 2 ≤ exp (energy p) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · exact (sum_empty).le.trans (exp_pos _).le
  let f := advance p.t 0 (N:=3^m)
  have hf : Function.Injective f := by
    intro x y he
    have he' := congrArg (fun v : Ring3 m => 2^p.t * v) he
    simpa only [f,after_eq,pow_zero,one_mul] using he'
  have hp : ∀ v ∈ S.image f, advance 0 p.r v = advance 0 p.r (f a) := by
    intro v hv
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    rw [show f = advance p.t 0 (N:=3^m) by rfl,unsplit,unsplit,h b hb,h a ha]
  have hn : 3^m = 3^p.r * (3:ℕ)^(m-p.r) := by rw [← pow_add,Nat.add_sub_of_le hr]
  have he := sum_pair_ambient p hn (f a) _ hp
  rw [sum_image hf.injOn] at he
  simp only [signal_norm,div_pow,energy_exp]
  simp only [div_eq_mul_inv,← sum_mul]
  exact mul_le_mul_of_nonneg_right he (by positivity)

end MathFind.Raw
end
end
