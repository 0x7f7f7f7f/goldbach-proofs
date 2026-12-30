import Conjectures.EdgePublic.GeoSmoothToCapCount.Covering
noncomputable section
namespace CapScale
open GeoLogCrit
variable {d N : ℕ} {p B : ℝ} [NeZero N]

lemma makeParams (hd : 2 ≤ d) (hl : -1 < p) (hp : 2*p < d) :
    ∃ k : ℕ, Params d p (growth p) ((2^k:ℕ):ℝ) 2 := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (2*(d:ℝ)+5) (by norm_num : (1:ℝ)<2)
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨k,hd,hl,hp,growthPos p,growthSmall p,?_,?_,by norm_num⟩
  · unfold growth
    split_ifs with hh hh
    · linarith
    · linarith
    have hn : p < 0 := by grind
    linarith
  push_cast
  exact hk.le


def naturalB (d N : ℕ) := (N:ℝ)^(-(1:ℝ) / d)

lemma naturalPos (d N : ℕ) [NeZero N] : 0 < naturalB d N :=
  Real.rpow_pos_of_pos (sizePos N) _

lemma naturalCount (hd : 2 ≤ d) (N : ℕ) [NeZero N] : countB d N (naturalB d N) = 1 := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold naturalB countB
  rw [← Real.rpow_mul_natCast (sizePos N).le,div_mul_cancel₀ _ hd',Real.rpow_neg_one,
    mul_inv_cancel₀ (sizePos N).ne']


lemma naturalLower (hd : 2 ≤ d) (hb : 0 < B) (hh : 1 ≤ countB d N B) :
    naturalB d N ≤ B := by
  by_contra! he
  have h := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ he hb.le (show d ≠ 0 by omega)) (sizePos N)
  exact h.not_ge (show countB d N (naturalB d N) ≤ countB d N B by rw [naturalCount hd];exact hh)


def coordinates (z : S d) : Fin (d+1) → ℝ := z.val

lemma coords_unit (z : S d) : ∑ i, (coordinates z i)^2 = 1 :=
  (norm_toE_eq_one_iff (coordinates z)).mp (unit z)

lemma coords_dist (y z : S d) :
    dist y z = Real.sqrt (∑ i, (coordinates y i - coordinates z i)^2) :=
  dist_toE_eq_chord (coordinates y) (coordinates z)

lemma coords_inj : Function.Injective (coordinates (d:=d)) := by
  intro y z h
  exact Subtype.ext (congrArg toE h)


end CapScale
end
