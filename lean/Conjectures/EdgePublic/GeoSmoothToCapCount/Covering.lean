import Conjectures.EdgePublic.GeoSmoothToCapCount.Bootstrap

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]
variable {η δ ε : ℝ}


lemma holeWeight (d : ℕ) (ha : (d:ℝ) + b ≤ a) (hb : 0 ≤ b)
    (ht : 0 < B) (hu : 0 < u) (hu' : u ≤ 1) (y z : S d) (hy : B / 2 ≤ dist y z) :
    W a (u*B) y z ≤ (4*u^2)^d * W b B y z := by
  have hh : W d (u*B) y z ≤ (4*u^2)^d := by
    rw [Wtheta (mul_pos hu ht), Real.rpow_natCast]
    unfold theta
    have hd := mul_pos hu ht
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos ht).le hy 2)
      (sq_nonneg u),sq_nonneg (u^2*B)]
  apply (Wanti ha y z).trans
  rw [← Wmul]
  exact mul_le_mul hh (Wscale ht hb hu hu' y z) (Wpos _ _ _ _).le (by positivity)

omit [NeZero N] in
lemma holeDisk (ha : (d:ℝ) + b ≤ a) (hb : 0 ≤ b)
    (ht : 0 < B) (hu : 0 < u) (hu' : u ≤ 1) (hh : ∀ i, B / 2 ≤ dist z (x i)) :
    disk (particles x) a (u*B) z ≤ (4*u^2)^d * disk (particles x) b B z := by
  unfold disk
  rw [particlesInt,particlesInt,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => holeWeight d ha hb ht hu hu' _ _
    (by rw [dist_comm];exact hh i)

omit [IsFiniteMeasure μ] in
lemma backgroundDisk (h : Params d p q m 2) (hw : Sheet p q m 2 B V M μ R c z f)
    (ha : 0 ≤ a) (hu : 0 < u) (hu' : u ≤ 1) :
    lowMoment d a * u^d * M ≤ 2*disk (flat d R) a (u*B) z := by
  have hb := hw.localH.pos
  have hl := Wlow h.hd ha (mul_pos hu hb)
    ((mul_le_of_le_one_left hb.le hu').trans hw.localH.small) z
  rw [disk,flatInt hw.bg.le]
  rw [mul_pow] at hl
  linarith only [mul_le_mul_of_nonneg_left hl hw.bg.le,mul_le_mul_of_nonneg_left hw.lower
    (mul_pos (lowMoment_pos h.hd a) (pow_pos hu d)).le]

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]
variable {η δ ε : ℝ}


lemma halfCover (h : Params d p (growth p) m 2) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧ ∀ {η : ℝ}, η ≤ η₀ →
      ∀ {N : ℕ} [NeZero N] {x : Fin N → S d} {B : ℝ}, Opt (2*p) x →
      Backed x p → Stage x p m η B → 10 ≤ η * countB d N B → Cover x (B / 2) := by
  obtain ⟨l,hl⟩ := exists_nat_gt ((d:ℝ) + m - p)
  let a := indexP p l
  have hb : 0 ≤ m - growth p := by linarith [h.wide,h.hd',h.hq']
  have ha : (d:ℝ) + (m-growth p) ≤ a := by unfold a indexP;linarith [h.hq]
  have ha' : 0 ≤ a := by linarith [h.hd']
  obtain ⟨D,hD,hbnd⟩ := h.massBound
  have hL := lowMoment_pos h.hd a
  obtain ⟨u,hu,hu',hh⟩ := tinyPow (show (0:ℝ)<d by linarith [h.hd']) one_pos
    (show 0 < lowMoment d a / 8 by positivity) ((4:ℝ)^d * D)
  rw [Real.rpow_natCast] at hh
  have he : (4*u^2)^d * D ≤ lowMoment d a * u^d / 8 := by
    rw [mul_pow,pow_right_comm]
    linarith only [mul_le_mul_of_nonneg_right hh (pow_pos hu d).le]
  obtain ⟨C,hC,hdiff⟩ := h.difference l hu hu'
  obtain ⟨η₀,hη₀,hη₀',hη⟩ := pickSmall (show 0 < lowMoment d a * u^d / 8 by positivity) hC
  refine ⟨η₀,hη₀,hη₀',?_⟩
  intro η hη' N _ x B ho ha0 hs hn z
  by_contra! hnone
  obtain ⟨R,c,_,hw⟩ := hs.makeSheet h ho ha0 hn z
  have ht := levelEq d N p η hs.pos
  have h1 := holeDisk ha hb hs.pos hu hu' (x:=x) (z:=z) (fun i => (hnone i).le)
  have h2 := hbnd hw (ht.le.trans (mul_le_of_le_one_left hw.mass.le (hη'.trans hη₀')))
  have h3 := backgroundDisk h hw ha' hu hu'
  have h4 := hdiff hw z
  rw [ht,show W (-(growth p)) B z z = 1 by simp [W,weightR,bracket],mul_one,← mul_assoc] at h4
  have hupp := h1.trans ((mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (diskNN _ _ _ _)).trans h2) (by positivity : 0 ≤ (4*u^2)^d)).trans
      (by rw [← mul_assoc]))
  have h5 := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hη' hC.le).trans hη) hw.mass.le
  change |disk (particles x) a (u*B) z - disk (flat d R) a (u*B) z| ≤ _ at h4
  linarith only [h3,(abs_le.mp h4).1,hupp,mul_le_mul_of_nonneg_right he hw.mass.le,h5,mul_pos (mul_pos hL (pow_pos hu d)) hw.mass]

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]
variable {η δ ε : ℝ}


lemma fieldStep (hd : 2 ≤ d) (hp : 2*p < d) (hm : 0 ≤ m) (ha : (d:ℝ) < 2*m)
    (hb : 0 < B) (x : Fin N → S d) (z : S d) :
    weightedMass m (B / 2) (fieldF x p (B / 2) z) z ≤
      weightedMass m B (fieldF x p B z) z + moment d m * B^d * radiusU p B := by
  have hh (y : S d) : |fieldF x p (B / 2) z y| ≤ |fieldF x p B z y| + radiusU p B := by
    rw [abs_le]
    unfold fieldF
    constructor <;> linarith [le_abs_self (Utotal p x y - anchor x p B z),
      neg_le_abs (Utotal p x y - anchor x p B z),(abs_le.mp (anchorStep hb p x z)).1,
      (abs_le.mp (anchorStep hb p x z)).2]
  have hi := fieldInt hd hp x (B / 2) z
  apply le_trans _ ((mass_mono hi (fieldInt hd hp x B z) hh m B z).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right (Wupper hd ha hb z) (radPos p hb).le) _))
  apply integral_mono (continuousTimes (frozeRight (Wcont _ _) _) hi.abs)
    (continuousTimes (frozeRight (Wcont _ _) _) hi.abs)
  intro y
  have h := Wscale hb hm (show (0:ℝ) < 1 / 2 by norm_num) (by norm_num) y z
  rw [show (1:ℝ) / 2 * B = B / 2 by ring] at h
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

def stepRatio (d : ℕ) (p : ℝ) := ((1:ℝ) / 2)^d * radiusU p (1 / 2) * ((1:ℝ) / 2)^d

lemma stepPos (d : ℕ) (p : ℝ) : 0 < stepRatio d p := by
  have := radPos p (show (0:ℝ) < 1 / 2 by norm_num)
  unfold stepRatio
  positivity

lemma stepEq (d N : ℕ) (p η : ℝ) (hb : 0 < B) :
    levelB d N p η (B / 2) * (B / 2)^d =
      stepRatio d p * levelB d N p η B * B^d := by
  unfold stepRatio levelB countB radiusU
  rw [show B / 2 = (1:ℝ) / 2 * B by ring,mul_pow,Real.mul_rpow (by norm_num) hb.le]
  ring

lemma halving (h : Params d p (growth p) m 2) (k : ℕ) (hm : m = ((2^k:ℕ):ℝ)) :
    ∃ η A : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < A ∧
      ∀ {N : ℕ} [NeZero N] {x : Fin N → S d} {B : ℝ}, Opt (2*p) x →
      Backed x p → Stage x p m η B → A ≤ countB d N B → Stage x p m η (B / 2) := by
  let ε := stepRatio d p / 2
  have he : 0 < ε := half_pos (stepPos d p)
  obtain ⟨a,ha,ha',hi⟩ := improve h k hm he
  obtain ⟨b,hb,_,hc⟩ := halfCover h
  let η := min a b
  have hη : 0 < η := lt_min ha hb
  obtain ⟨A,hA⟩ := hi η hη (min_le_left a b)
  refine ⟨η,max A (max (10 / η) (moment d m / (ε * η))),hη,(min_le_left _ _).trans ha',
    lt_of_lt_of_le (by positivity : 0 < 10 / η) ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro N _ x B ho hback hs hM
  obtain ⟨h1,h23⟩ := max_le_iff.mp hM
  obtain ⟨h2,h3⟩ := max_le_iff.mp h23
  rw [div_le_iff₀ hη,mul_comm] at h2
  rw [div_le_iff₀ (mul_pos he hη)] at h3
  refine ⟨half_pos hs.pos,by linarith [hs.small],hc (min_le_right _ _) ho hback hs h2,?_⟩
  intro z
  apply (fieldStep h.hd h.hi h.hm (by linarith [h.wide,h.hd']) hs.pos x z).trans
  rw [stepEq d N p η hs.pos]
  have hl := hA ho hback hs h1 z
  have h4 := mul_le_mul_of_nonneg_right h3 (mul_pos (pow_pos hs.pos d) (radPos p hs.pos)).le
  unfold levelB at *
  dsimp [ε] at *
  linarith only [hl,h4]

end CapScale
end

noncomputable section
namespace CapScale
open GeoLogCrit Filter Topology MeasureTheory
open scoped RealInnerProductSpace
variable {d N : ℕ} {s p t : ℝ} {x : Fin N → S d} {i j : Fin N}
open Matrix
open scoped ComplexOrder
variable {X : Type} {H J : X → X → ℂ}
variable {D : ℕ}
variable {F G : Family d}
variable {m q V B u : ℝ} {f : S d → S d → ℝ}
variable {g : S d → ℝ} {z : S d} {a b r L : ℝ}
variable {K M R c : ℝ} {μ : Measure (S d)} [IsFiniteMeasure μ]

variable [NeZero N]
variable {η δ ε : ℝ}


lemma descend (hd : 2 ≤ d) (hs : Stage x p m η 2) (ha : 0 < a)
    (hn : a ≤ countB d N 2)
    (hh : ∀ {B : ℝ}, Stage x p m η B → a ≤ countB d N B → Stage x p m η (B / 2)) :
    ∃ B : ℝ, Stage x p m η B ∧ a ≤ countB d N B ∧ countB d N B ≤ 2^d * a := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  have ht := (((h0.const_mul 2).pow d).const_mul (N:ℝ))
  rw [mul_zero,zero_pow (by omega : d ≠ 0),mul_zero] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds ha)).exists
  change countB d N (2 * (1 / 2)^k) < a at hk
  suffices ∀ B : ℝ, Stage x p m η B → a ≤ countB d N B →
      countB d N (B * (1 / 2)^k) < a →
      ∃ b : ℝ, Stage x p m η b ∧ a ≤ countB d N b ∧ countB d N b ≤ 2^d * a from
    this 2 hs hn hk
  clear hk
  induction k with
  | zero =>
    intro B _ hb h
    simp only [pow_zero,mul_one] at h
    exact (h.not_ge hb).elim
  | succ k ih =>
    intro B hw hb h
    by_cases hx : a ≤ countB d N (B / 2)
    · apply ih (B / 2) (hh hw hb) hx
      rw [pow_succ,show B * ((1 / 2)^k * (1 / 2)) = B / 2 * (1 / 2)^k by ring] at h
      exact h
    refine ⟨B,hw,hb,?_⟩
    have he := mul_le_mul_of_nonneg_left (le_of_not_ge hx) (by positivity : (0:ℝ) ≤ 2^d)
    apply le_trans _ he
    unfold countB
    rw [div_pow]
    field_simp
    exact le_rfl

lemma terminal (h : Params d p (growth p) m 2) (k : ℕ) (hm : m = ((2^k:ℕ):ℝ)) :
    ∃ η A L : ℝ, 0 < η ∧ η ≤ 1 ∧ 1 ≤ A ∧ 10 ≤ η * A ∧ 2 ≤ L ∧
      ∀ {N : ℕ} [NeZero N] {x : Fin N → S d}, L ≤ N → Opt (2*p) x →
      Backed x p ∧ ∃ B, Stage x p m η B ∧ A ≤ countB d N B ∧ countB d N B ≤ 2^d * A := by
  obtain ⟨η,A,hη,hη',_,hh⟩ := halving h k hm
  obtain ⟨C,hC⟩ := stageBase h.hd h.lo h.hi h.hm hη
  obtain ⟨D,hD⟩ := getBacked h.hd h.lo h.hi
  let T := max A (max 1 (10 / η))
  have ht : 1 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hu : 10 / η ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  rw [div_le_iff₀ hη,mul_comm] at hu
  refine ⟨η,T,max 2 (max T (max C D)),hη,hη',ht,hu,le_max_left _ _,?_⟩
  intro N _ x hn ho
  simp only [max_le_iff] at hn
  obtain ⟨_,hn,hc,hd⟩ := hn
  have ha := hD hd ho
  refine ⟨ha,descend h.hd (hC hc ho) (lt_of_lt_of_le zero_lt_one ht) ?_ ?_⟩
  · exact hn.trans (le_mul_of_one_le_right (sizePos N).le (one_le_pow₀ (by norm_num)))
  intro B hs hb
  exact hh ho ha hs ((le_max_left _ _).trans hb)

end CapScale
end
