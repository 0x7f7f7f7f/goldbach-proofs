import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Radical
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Decomposition
import Conjectures.LanglandsBridges.DegenerateF4LoopIsomorphism.Integral

noncomputable section
namespace Residual
open QME RankOne


variable {K : Type} [Field K]

private lemma lev_T {s : D} (hs : root s) (hd : s 1 = 0) (x : K)
    {X : M K} (h1 : X.1 1 = 0) (hz : ∀ u : D, 0 < u 1 → cf u X = 0) :
    (T s x X).1 1 = 0 ∧ ∀ u : D, 0 < u 1 → cf u (T s x X) = 0 := by
  constructor
  · simp only [T_apply,Prod.fst_add,Prod.smul_fst,Pi.add_apply,Pi.smul_apply,
      fst_br_E _ hs]
    simp only [QME.H,E,hd,Int.cast_zero,Pi.zero_apply,h1,smul_zero,add_zero]
  intro u hu
  by_cases hr : root u
  · have hn : u ≠ s := fun he => ne_of_gt hu (he.symm ▸ hd)
    rw [cf_step_other hs hr hn,hz u hu,hz (u-s) (by simp [hd,hu]),mul_zero,add_zero]
  · exact cf_nonroot _ hr _

lemma lev_pres [CharP K 2] {w : W K} (hw : ∀ p ∈ w, root p.1 ∧ p.1 1 = 0)
    {X : M K} (hm : Mirror X X) (h1 : X.1 1=0) (hz : ∀ s : D, 0 < s 1 → cf s X = 0) :
    Mirror (act w X) (act w X) ∧ (act w X).1 1 = 0 ∧
      ∀ s : D, 0 < s 1 → cf s (act w X) = 0 := by
  refine ⟨act_mirror (show valid w from fun p hp => (hw p hp).1) hm,?_⟩
  induction w with
  | nil => exact ⟨h1,hz⟩
  | cons p w ih =>
    obtain ⟨⟨hs,hd⟩,hw'⟩ := List.forall_mem_cons.mp hw
    obtain ⟨h1',hz'⟩ := ih hw'
    have h := lev_T hs hd p.2 h1' hz'
    rw [act_cons,folded]
    split
    · exact h
    · exact lev_T ((pFlipRoot _).mpr hs) hd p.2 h.1 h.2

variable {k : Type} [Field k]

lemma probe_pres (χ : D → F k) (hχ : ValidChi χ) (s : D) (hs : s 1 = 0) :
    Mirror (scale χ (probe k s)) (scale χ (probe k s)) ∧
      (scale χ (probe k s)).1 1 = 0 ∧ ∀ u : D, 0 < u 1 → cf u (scale χ (probe k s)) = 0 := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,?_⟩,rfl,?_⟩
  · intro d
    rw [cf_scale,cf_scale,hχ.symm,(probe_base k s).1.2.2.2.2.2.2]
  intro u hu
  rw [cf_scale,probe_zero k _ _ (by omega),mul_zero]

lemma testL_pos_zero [CharP k 2] (χ : D → F k) (hχ : ValidChi χ) {w : W (F k)}
    (hw : ∀ p ∈ w, root p.1 ∧ p.1 1 = 0) (s : D) (hs : s 1 = 0) :
    ∀ u : D, 0 < u 1 → cf u (act w (scale χ (probe k s))) = 0 := by
  obtain ⟨hm,h1,hz⟩ := probe_pres χ hχ s hs
  exact (lev_pres hw hm h1 hz).2.2

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {K : Type} [Field K]

lemma tri_step (s t : D) (hs : root s) (ht : root t)
    (hn : t ≠ -s) (z : K) (X : M K) :
    cf t (T (-s) z X) = cf t X + z * cf (t+s) X := by
  rw [cf_step_other ((root_neg_iff _).mpr hs) ht hn,sub_neg_eq_add]

lemma tri_stay (s t : D)
    (h : root s ∧ root t ∧ flip s ≠ s ∧ t ≠ -s ∧ t ≠ -flip s ∧
      ¬root (t+s) ∧ ¬root (t+flip s)) (z : K) (X : M K) :
    cf t (folded (-s) z X) = cf t X := by
  obtain ⟨hs,ht,hf,h1,h2,h3,h4⟩ := h
  rw [folded,pFlipNeg,ite_eq_right (show -flip s ≠ -s from fun he => hf (neg_injective he)),
    tri_step _ _ ((pFlipRoot _).mpr hs) ht h2,cf_nonroot _ h4,
    tri_step _ _ hs ht h1,cf_nonroot _ h3,mul_zero,add_zero,add_zero]

lemma tri_hit (s t u : D)
    (h : root s ∧ root t ∧ flip s ≠ s ∧ t ≠ -s ∧ t ≠ -flip s ∧
      ¬root (t+flip s) ∧ (t+s = u ∨ t+s = flip u)) (z : K) (X : M K) (hm : Mirror X X) :
    cf t (folded (-s) z X) = cf t X + z * cf u X := by
  obtain ⟨hs,ht,hf,h1,h2,h3,h4⟩ := h
  rw [folded,pFlipNeg,ite_eq_right (show -flip s ≠ -s from fun he => hf (neg_injective he)),
    tri_step _ _ ((pFlipRoot _).mpr hs) ht h2,cf_nonroot _ h3,
    tri_step _ _ hs ht h1,mul_zero,add_zero]
  rcases h4 with h4|h4
  · rw [h4]
  · rw [h4,hm.2.2.2.2.2.2 u]

variable [CharP K 2]

lemma tri_hit' (s t u : D)
    (h : root s ∧ root t ∧ flip s ≠ s ∧ t ≠ -s ∧ t ≠ -flip s ∧
      ¬root (t+s) ∧ (t+flip s = u ∨ t+flip s = flip u)) (z : K) (X : M K)
    (hm : Mirror X X) :
    cf t (folded (-s) z X) = cf t X + z * cf u X := by
  rw [← folded_flip ((root_neg_iff _).mpr h.1),pFlipNeg]
  refine tri_hit (flip s) t u ?_ z X hm
  obtain ⟨hs,ht,hf,h1,h2,h3,h4⟩ := h
  rw [pFlipInv]
  exact ⟨(pFlipRoot _).mpr hs,ht,Ne.symm hf,h2,h1,h3,h4⟩

lemma tri_sq (s t u : D)
    (h : root s ∧ root t ∧ flip s ≠ s ∧ t ≠ -s ∧ t ≠ -flip s ∧
      root (t+flip s) ∧ t+flip s ≠ -s ∧ t+flip s = flip (t+s) ∧ t+flip s+s = u)
    (z : K) (X : M K) (hm : Mirror X X) :
    cf t (folded (-s) z X) = cf t X + z^2 * cf u X := by
  obtain ⟨hs,ht,hf,h1,h2,h3,h4,h5,h6⟩ := h
  rw [folded,pFlipNeg,ite_eq_right (show -flip s ≠ -s from fun he => hf (neg_injective he)),
    tri_step _ _ ((pFlipRoot _).mpr hs) ht h2,
    tri_step _ _ hs ht h1,tri_step _ _ hs h3 h4,h6,h5,hm.2.2.2.2.2.2,
    mul_add,← add_assoc,add_assoc (cf t X),CharTwo.add_self_eq_zero,add_zero,
    ← mul_assoc,sq]

set_option maxHeartbeats 2000000 in
lemma tri_effect (x y z : K) (X : M K) (hm : Mirror X X)
    (hβ : cf βL X = 0) (hγ : cf γL X = 0) (hb : cf rb X = 0)
    (hc : cf rc X = 0) (hρ : cf ρ X = 0) :
    let V := act (triL x y z) X
    cf (e 3) V = cf (e 3) X + y * cf αL X ∧
    cf (e 2) V = cf (e 2) X + x * cf αL X ∧
    cf (e 0) V = cf (e 0) X ∧
    cf (-ρ) V = cf (-ρ) X + x^2 * cf (-rb) X + z^2 * cf (-e 0) X ∧
    cf βL V = 0 ∧ cf γL V = 0 ∧ cf rb V = 0 ∧ cf rc V = 0 ∧ cf ρ V = 0 := by
  let X1 := folded (-e 3) x X
  have hm1 : Mirror X1 X1 := by
    have h := act_mirror (w := [(-e 3,x)]) (by simp [valid,root_neg_iff,root_e]) hm
    rwa [act_cons,act_nil] at h
  have hxc : cf (e 3) X1 = cf (e 3) X := by
    dsimp only [X1]
    rw [tri_stay (e 3) (e 3) (by decide +kernel) x X]
  have hxd : cf αL X1 = cf αL X := by
    dsimp only [X1]
    rw [tri_stay (e 3) αL (by decide +kernel) x X]
  have hxb : cf (e 2) X1 = cf (e 2) X + x * cf αL X := by
    dsimp only [X1]
    rw [tri_hit (e 3) (e 2) αL (by decide +kernel) x X hm]
  have hxa : cf (e 0) X1 = cf (e 0) X := by
    dsimp only [X1]
    rw [tri_stay (e 3) (e 0) (by decide +kernel) x X]
  have hxh : cf rb X1 = 0 := by
    dsimp only [X1]
    rw [tri_sq (e 3) rb ρ (by decide +kernel) x X hm, hb, hρ, mul_zero, add_zero]
  have hxi : cf ρ X1 = 0 := by
    dsimp only [X1]
    rw [tri_stay (e 3) ρ (by decide +kernel) x X, hρ]
  have hxe : cf βL X1 = 0 := by
    dsimp only [X1]
    rw [tri_hit (e 3) βL rc (by decide +kernel) x X hm, hβ, hc, mul_zero, add_zero]
  have hxg : cf γL X1 = 0 := by
    dsimp only [X1]
    rw [tri_hit' (e 3) γL ρ (by decide +kernel) x X hm, hγ, hρ, mul_zero, add_zero]
  have hxf : cf rc X1 = 0 := by
    dsimp only [X1]
    rw [tri_stay (e 3) rc (by decide +kernel) x X, hc]
  have hxj : cf (-ρ) X1 = cf (-ρ) X + x^2 * cf (-rb) X := by
    dsimp only [X1]
    rw [tri_sq (e 3) (-ρ) (-rb) (by decide +kernel) x X hm]
  have hxk : cf (-e 0) X1 = cf (-e 0) X := by
    dsimp only [X1]
    rw [tri_stay (e 3) (-e 0) (by decide +kernel) x X]
  let X2 := folded (-e 2) y X1
  have hm2 : Mirror X2 X2 := by
    have h := act_mirror (w := [(-e 2,y)]) (by simp [valid,root_neg_iff,root_e]) hm1
    rwa [act_cons,act_nil] at h
  have hyc : cf (e 3) X2 = cf (e 3) X + y * cf αL X := by
    dsimp only [X2]
    rw [tri_hit (e 2) (e 3) αL (by decide +kernel) y X1 hm1, hxc, hxd]
  have hyb : cf (e 2) X2 = cf (e 2) X + x * cf αL X := by
    dsimp only [X2]
    rw [tri_stay (e 2) (e 2) (by decide +kernel) y X1, hxb]
  have hya : cf (e 0) X2 = cf (e 0) X := by
    dsimp only [X2]
    rw [tri_sq (e 2) (e 0) rb (by decide +kernel) y X1 hm1, hxa, hxh, mul_zero, add_zero]
  have hyi : cf ρ X2 = 0 := by
    dsimp only [X2]
    rw [tri_stay (e 2) ρ (by decide +kernel) y X1, hxi]
  have hye : cf βL X2 = 0 := by
    dsimp only [X2]
    rw [tri_hit' (e 2) βL rb (by decide +kernel) y X1 hm1, hxe, hxh, mul_zero, add_zero]
  have hyg : cf γL X2 = 0 := by
    dsimp only [X2]
    rw [tri_stay (e 2) γL (by decide +kernel) y X1, hxg]
  have hyf : cf rc X2 = 0 := by
    dsimp only [X2]
    rw [tri_hit' (e 2) rc γL (by decide +kernel) y X1 hm1, hxf, hxg, mul_zero, add_zero]
  have hyh : cf rb X2 = 0 := by
    dsimp only [X2]
    rw [tri_stay (e 2) rb (by decide +kernel) y X1, hxh]
  have hyj : cf (-ρ) X2 = cf (-ρ) X + x^2 * cf (-rb) X := by
    dsimp only [X2]
    rw [tri_stay (e 2) (-ρ) (by decide +kernel) y X1, hxj]
  have hyk : cf (-e 0) X2 = cf (-e 0) X := by
    dsimp only [X2]
    rw [tri_stay (e 2) (-e 0) (by decide +kernel) y X1, hxk]
  let Y := folded (-αL) z X2
  have hzc : cf (e 3) Y = cf (e 3) X + y * cf αL X := by
    dsimp only [Y]
    rw [tri_stay αL (e 3) (by decide +kernel) z X2, hyc]
  have hzb : cf (e 2) Y = cf (e 2) X + x * cf αL X := by
    dsimp only [Y]
    rw [tri_stay αL (e 2) (by decide +kernel) z X2, hyb]
  have hza : cf (e 0) Y = cf (e 0) X := by
    dsimp only [Y]
    rw [tri_sq αL (e 0) ρ (by decide +kernel) z X2 hm2, hya, hyi, mul_zero, add_zero]
  have hze : cf βL Y = 0 := by
    dsimp only [Y]
    rw [tri_hit' αL βL γL (by decide +kernel) z X2 hm2, hye, hyg, mul_zero, add_zero]
  have hzf : cf rc Y = 0 := by
    dsimp only [Y]
    rw [tri_hit' αL rc ρ (by decide +kernel) z X2 hm2, hyf, hyi, mul_zero, add_zero]
  have hzg : cf γL Y = 0 := by
    dsimp only [Y]
    rw [tri_stay αL γL (by decide +kernel) z X2, hyg]
  have hzi : cf ρ Y = 0 := by
    dsimp only [Y]
    rw [tri_stay αL ρ (by decide +kernel) z X2, hyi]
  have hzh : cf rb Y = 0 := by
    dsimp only [Y]
    rw [tri_stay αL rb (by decide +kernel) z X2, hyh]
  have hzj : cf (-ρ) Y = cf (-ρ) X + x^2 * cf (-rb) X + z^2 * cf (-e 0) X := by
    dsimp only [Y]
    rw [tri_sq αL (-ρ) (-e 0) (by decide +kernel) z X2 hm2, hyj, hyk]
  simp only [triL,act_cons,act_nil]
  dsimp only [Y,X2,X1] at hzc hzb hza hzj hze hzg hzh hzf hzi
  simp only [hzc,hzb,hza,hzj,hze,hzg,hzh,hzf,hzi,eq_self,and_self]

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {K : Type} [Field K] [CharP K 2]

private lemma rho_diag (x : K) (X : M K) (hm : Mirror X X) (h1 : X.1 1 = 0) :
    cf (-ρ) (T (-ρ) x X) = cf (-ρ) X + x^2 * cf ρ X := by
  have hp : pair (-ρ) X = 0 := by
    have hc : QME.C (-ρ) = ![0,1,0,-1,0,-1] := by decide +kernel
    simp [pair_apply,hc,Fin.sum_univ_six,h1,hm.2.2.2.1,CharTwo.neg_eq,CharTwo.add_self_eq_zero]
  have h : root (-ρ) := by decide +kernel
  rw [T_apply,map_add,map_add,map_smul,map_smul,cf_br_E _ _ h h,sub_self,
    cf_nonroot _ not_root_zero,ite_eq_left rfl,hp,zero_add,smul_zero,add_zero,
    cf_E _ _ h,ite_eq_left rfl,neg_neg,smul_eq_mul,mul_one]

private lemma crossi (r x : K) (X : M K) (hm : Mirror X X) (h1 : X.1 1 = 0) :
    RankOne.ψ r (folded (-ρ) x X) = RankOne.ψ r X + (r*x^2*cf ρ X) := by
  rw [folded,
    ite_eq_left (show flip (-ρ) = (-ρ) by decide +kernel),
    RankOne.ψ,
    RankOne.ψ,
    coeff_down_stay (-ρ) (e 0) (by decide +kernel),
    coeff_down_stay (-ρ) (e 2) (by decide +kernel),
    coeff_down_stay (-ρ) (e 3) (by decide +kernel),
    rho_diag x X hm h1]
  ring

private lemma crossg (r x : K) (X : M K) (hm : Mirror X X) :
    RankOne.ψ r (folded (-γL) x X) = RankOne.ψ r X + (x*cf ρ X+r*x^2*cf rb X) := by
  rw [folded,
    ite_eq_right (show flip (-γL) ≠ (-γL) by decide +kernel),
    RankOne.ψ,
    RankOne.ψ,
    coeff_down_stay (flip (-γL)) (e 0) (by decide +kernel),
    coeff_down_stay (flip (-γL)) (e 2) (by decide +kernel),
    coeff_down_hit (flip (-γL)) (e 3) (ρ) (by decide +kernel),
    coeff_down_hit (flip (-γL)) (-ρ) (-e 3) (by decide +kernel),
    coeff_down_stay (-γL) (e 0) (by decide +kernel),
    coeff_down_stay (-γL) (e 2) (by decide +kernel),
    coeff_down_stay (-γL) (e 3) (by decide +kernel),
    coeff_down_hit (-γL) (-ρ) (flip (-e 3)) (by decide +kernel),
    coeff_down_stay (-γL) (ρ) (by decide +kernel),
    coeff_down_hit (-γL) (-e 3) (rb) (by decide +kernel),
    hm.2.2.2.2.2.2 (-e 3)]
  linear_combination r*x*cf (-e 3) X*(CharTwo.two_eq_zero (R := K))

omit [CharP K 2] in
private lemma crossh (r x : K) (X : M K) :
    RankOne.ψ r (folded (-rb) x X) = RankOne.ψ r X + (x*cf γL X) := by
  rw [folded,
    ite_eq_left (show flip (-rb) = (-rb) by decide +kernel),
    RankOne.ψ,
    RankOne.ψ,
    coeff_down_stay (-rb) (e 0) (by decide +kernel),
    coeff_down_stay (-rb) (e 2) (by decide +kernel),
    coeff_down_hit (-rb) (e 3) (γL) (by decide +kernel),
    coeff_down_stay (-rb) (-ρ) (by decide +kernel)]
  ring

private lemma crossd (r x : K) (X : M K) (hm : Mirror X X) :
    RankOne.ψ r (folded (-rc) x X) = RankOne.ψ r X + (x*cf γL X+r*x^2*cf (e 0) X) := by
  rw [folded,
    ite_eq_right (show flip (-rc) ≠ (-rc) by decide +kernel),
    RankOne.ψ,
    RankOne.ψ,
    coeff_down_stay (flip (-rc)) (e 0) (by decide +kernel),
    coeff_down_hit (flip (-rc)) (e 2) (flip (γL)) (by decide +kernel),
    coeff_down_stay (flip (-rc)) (e 3) (by decide +kernel),
    coeff_down_hit (flip (-rc)) (-ρ) (-αL) (by decide +kernel),
    coeff_down_stay (-rc) (e 0) (by decide +kernel),
    coeff_down_stay (-rc) (e 2) (by decide +kernel),
    coeff_down_stay (-rc) (e 3) (by decide +kernel),
    coeff_down_hit (-rc) (-ρ) (flip (-αL)) (by decide +kernel),
    coeff_down_stay (-rc) (flip (γL)) (by decide +kernel),
    coeff_down_hit (-rc) (-αL) (e 0) (by decide +kernel),
    hm.2.2.2.2.2.2 (-αL),
    hm.2.2.2.2.2.2 γL]
  linear_combination r*x*cf (-αL) X*(CharTwo.two_eq_zero (R := K))

omit [CharP K 2] in
private lemma crossu (r x : K) (X : M K) :
    RankOne.ψ r (folded (-βL) x X) = RankOne.ψ r X + (x*cf rb X+x*cf rc X) := by
  rw [folded,
    ite_eq_right (show flip (-βL) ≠ (-βL) by decide +kernel),
    RankOne.ψ,
    RankOne.ψ,
    coeff_down_stay (flip (-βL)) (e 0) (by decide +kernel),
    coeff_down_hit (flip (-βL)) (e 2) (rb) (by decide +kernel),
    coeff_down_stay (flip (-βL)) (e 3) (by decide +kernel),
    coeff_down_stay (flip (-βL)) (-ρ) (by decide +kernel),
    coeff_down_stay (-βL) (e 0) (by decide +kernel),
    coeff_down_stay (-βL) (e 2) (by decide +kernel),
    coeff_down_hit (-βL) (e 3) (rc) (by decide +kernel),
    coeff_down_stay (-βL) (-ρ) (by decide +kernel),
    coeff_down_stay (-βL) (rb) (by decide +kernel)]
  ring

omit [CharP K 2] in
private lemma crossf (r x : K) (X : M K) :
    RankOne.ψ r (folded (-e 0) x X) = RankOne.ψ r X + (x*cf βL X) := by
  rw [folded,
    ite_eq_left (show flip (-e 0) = (-e 0) by decide +kernel),
    RankOne.ψ,
    RankOne.ψ,
    coeff_down_stay (-e 0) (e 0) (by decide +kernel),
    coeff_down_hit (-e 0) (e 2) (βL) (by decide +kernel),
    coeff_down_stay (-e 0) (e 3) (by decide +kernel),
    coeff_down_stay (-e 0) (-ρ) (by decide +kernel)]
  ring

private def held (X V : M K) : Prop :=
  Mirror V V ∧ V.1 1 = 0 ∧ (∀ t : D, 0 < t 1 → cf t V = 0) ∧
    ∀ t : D, (root t ∧ t 1 = 0 ∧ t 0 = 1) → cf t V = cf t X

omit [CharP K 2] in
private lemma cross_fix {s t : D} (hs : root s ∧ s 1 = 0 ∧ s 0 = -1)
    (ht : root t ∧ t 1 = 0 ∧ t 0 = 1) (x : K) (V : M K) :
    cf t (T s x V) = cf t V := by
  refine coeff_down_stay s t ⟨hs.1,ht.1,?_,?_⟩ x V
  · intro hh
    have he := congrFun hh 0
    rw [hs.2.2,ht.2.2] at he
    omega
  intro hr
  have hn : t-s ≠ -e 1 := by
    intro hh
    have he := congrFun hh 1
    rw [Pi.sub_apply,Pi.neg_apply,ht.2.1,hs.2.1,show e 1 1 = 1 by decide] at he
    omega
  have he := neg_one_le_b hr (root_e 1) hn
  rw [b_e_right,show QME.C (t-s) 1 = 2*(t-s) 1 - (t-s) 0 from rfl,
    Pi.sub_apply,Pi.sub_apply,ht.2.1,hs.2.1,ht.2.2,hs.2.2] at he
  omega

private lemma held.step {X V : M K} (h : held X V) (s : D)
    (hs : root s ∧ s 1 = 0 ∧ s 0 = -1) (x : K) : held X (folded s x V) := by
  have hw : ∀ p ∈ ([(s,x)] : W K), root p.1 ∧ p.1 1 = 0 := by simp [hs.1,hs.2.1]
  have hv := lev_pres hw h.1 h.2.1 h.2.2.1
  rw [act_cons,act_nil] at hv
  refine ⟨hv.1,hv.2.1,hv.2.2,fun t ht => ?_⟩
  have hf : root (flip s) ∧ flip s 1 = 0 ∧ flip s 0 = -1 := ⟨(pFlipRoot _).mpr hs.1,hs.2⟩
  unfold folded
  split
  · rw [cross_fix hs ht,h.2.2.2 _ ht]
  · rw [cross_fix hf ht,cross_fix hs ht,h.2.2.2 _ ht]

omit [CharP K 2] in
private lemma psi_zero (r : K) (X : M K) (hz : ∀ s : D, 0 < s 1 → cf s X = 0) :
    Ψ r X = RankOne.ψ r X := by
  rw [Ψ,hz (e 1) (by decide),zero_add]
  rfl

set_option maxHeartbeats 1000000 in
theorem cross_formula (r f u d h g i : K) (X : M K) (hm : Mirror X X)
    (h1 : X.1 1=0) (hz : ∀ s : D, 0 < s 1 → cf s X = 0) :
    Ψ r (act (crossL f u d h g i) X) =
      Ψ r X + f * cf βL X + u * cf rc X + (d+h) * cf γL X +
      (g+r*i^2)*cf ρ X + (u+r*g^2)*cf rb X + (r*d^2)*cf (e 0) X := by
  have h0 : held X X := ⟨hm,h1,hz,fun _ _ => rfl⟩
  have hf := h0.step (-e 0) (by decide +kernel) f
  have hu := hf.step (-βL) (by decide +kernel) u
  have hd := hu.step (-rc) (by decide +kernel) d
  have hh := hd.step (-rb) (by decide +kernel) h
  have hg := hh.step (-γL) (by decide +kernel) g
  have hi := hg.step (-ρ) (by decide +kernel) i
  simp only [crossL,act_cons,act_nil]
  rw [psi_zero _ _ hi.2.2.1,psi_zero _ _ hz,crossi _ _ _ hg.1 hg.2.1,
    crossg _ _ _ hh.1,crossh,crossd _ _ _ hu.1,crossu,crossf,
    hg.2.2.2 ρ (by decide +kernel),hh.2.2.2 ρ (by decide +kernel),
    hh.2.2.2 rb (by decide +kernel),hd.2.2.2 γL (by decide +kernel),
    hu.2.2.2 γL (by decide +kernel),hu.2.2.2 (e 0) (by decide +kernel),
    hf.2.2.2 rb (by decide +kernel),hf.2.2.2 rc (by decide +kernel)]
  ring

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

private def inputsL : Fin 7 → D := ![e 3,e 2,αL,-ρ,-rb,-e 0,e 0]

variable {k : Type} [Field k] {χ : D → F k}

private lemma valL (χ : D → F k) (i j : Fin 7) :
    cf (inputsL i) (scale χ (probe k (inputsL j))) =
    if i=j then χ (inputsL i) else 0 := by
  have hh : ∀ i, root (inputsL i) := by decide +kernel
  have he : ∀ i j, (inputsL i = inputsL j ∨ flip (inputsL i) = inputsL j) ↔ i=j :=
    by decide +kernel
  rw [cf_scale,probe_cf _ _ _ (hh i)]
  simp only [he,mul_ite,mul_one,mul_zero]

private lemma goneL (χ : D → F k) (j : Fin 7) (s : D)
    (h : root s ∧ ∀ j, ¬ (s = inputsL j ∨ flip s = inputsL j)) :
    cf s (scale χ (probe k (inputsL j))) = 0 := by
  rw [cf_scale,probe_cf _ _ _ h.1,ite_eq_right (h.2 j),mul_zero]

variable [CharP k 2]

set_option maxHeartbeats 1000000 in
private lemma evalL (r : F k) (hχ : ValidChi χ) (f u d h g i x y z : F k) (j : Fin 7) :
    testL r χ (crossL f u d h g i ++ triL x y z) (inputsL j) =
    let c := fun a : Fin 7 => if a = j then χ (inputsL a) else 0
    c 0 + c 1 + (x+y) * c 2 + r * c 3 + r*x^2 * c 4 + r*z^2 * c 5 + (1+r*d^2)*c 6 := by
  have hs : ∀ j, inputsL j 1 = 0 := by decide +kernel
  obtain ⟨hm,h1,hz⟩ := probe_pres χ hχ (inputsL j) (hs j)
  have hw : ∀ p ∈ triL x y z, root p.1 ∧ p.1 1 = 0 := by
    simp [triL,root_neg_iff,root_e,show root αL by decide +kernel,
      show αL 1 = 0 from rfl,show e 2 1 = 0 from rfl, show e 3 1 = 0 from rfl]
  obtain ⟨hm',h1',hz'⟩ := lev_pres hw hm h1 hz
  obtain ⟨h3,h2,h0,hmρ,hβ,hγ,hb,hc,hρ⟩ := tri_effect x y z _ hm
    (goneL χ j βL (by decide +kernel)) (goneL χ j γL (by decide +kernel))
    (goneL χ j rb (by decide +kernel)) (goneL χ j rc (by decide +kernel))
    (goneL χ j ρ (by decide +kernel))
  rw [testL,act_append,cross_formula _ _ _ _ _ _ _ _ hm' h1' hz',Ψ,
    hz' (e 1) (by decide),h3,h2,h0,hmρ,hβ,hγ,hb,hc,hρ]
  have p0 := valL χ 0 j
  have p1 := valL χ 1 j
  have p2 := valL χ 2 j
  have p3 := valL χ 3 j
  have p4 := valL χ 4 j
  have p5 := valL χ 5 j
  have p6 := valL χ 6 j
  simp only [show inputsL 0 = e 3 from rfl,show inputsL 1 = e 2 from rfl,
    show inputsL 2 = αL from rfl, show inputsL 3 = -ρ from rfl, show inputsL 4 = -rb from rfl,
    show inputsL 5 = -e 0 from rfl,show inputsL 6 = e 0 from rfl] at p0 p1 p2 p3 p4 p5 p6 ⊢
  rw [p0,p1,p2,p3,p4,p5,p6]
  ring

theorem testL_full (r : F k) {χ : D → F k} (hχ : ValidChi χ) (f u d h g i x y z : F k) :
    let w := crossL f u d h g i ++ triL x y z
    testL r χ w (e 3) = χ (e 3) ∧
    testL r χ w (e 2) = χ (e 2) ∧
    testL r χ w αL = χ αL * (x+y) ∧
    testL r χ w (-ρ) = χ (-ρ) * r ∧
    testL r χ w (-rb) = χ (-rb) * (r*x^2) ∧
    testL r χ w (-e 0) = χ (-e 0) * (r*z^2) ∧
    testL r χ w (e 0) = χ (e 0) * (1+r*d^2) := by
  dsimp only
  have hh := evalL r hχ f u d h g i x y z
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [inputsL, mul_comm] using hh 0
  · simpa [inputsL, mul_comm] using hh 1
  · simpa [inputsL, mul_comm] using hh 2
  · simpa [inputsL, mul_comm] using hh 3
  · simpa [inputsL, mul_comm] using hh 4
  · simpa [inputsL, mul_comm] using hh 5
  · simpa [inputsL, mul_comm] using hh 6

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {K : Type} [Field K]

lemma ValidChi.int_mul {χ : D → K} (hχ : ValidChi χ) (s : D) (z : ℤ) :
    χ (z • s) = χ s ^ z := by
  have ha (n : ℕ) : χ ((n:ℤ) • s) = χ s ^ (n:ℤ) := by
    induction n with
    | zero => simp [hχ.one]
    | succ n ih =>
      rw [Nat.cast_succ,add_smul,one_smul,hχ.add,ih,zpow_add₀ (hχ.nz _),zpow_one]
  cases z with
  | ofNat n => exact ha n
  | negSucc n => rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega,neg_smul,hχ.neg,ha,zpow_neg]

lemma scale_symmetric {χ : D → K} (hχ : ∀ s, χ (flip s) = χ s)
    {V : M K} (hv : Mirror V V) : Mirror (scale χ V) (scale χ V) := by
  refine ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,hv.2.2.2.2.1,hv.2.2.2.2.2.1,fun s => ?_⟩
  rw [cf_scale,cf_scale,hχ,hv.2.2.2.2.2.2]

variable {k : Type} [Field k] {χ : D → F k}

lemma chi_order (hχ : ValidChi χ) (n ε : ℤ)
    (h0 : atOrder ε (χ (e 0))) (h1 : atOrder n (χ (e 1)))
    (h2 : atOrder 0 (χ (e 2))) (h3 : atOrder 0 (χ (e 3))) (s : D) :
    atOrder (n*s 1+ε*s 0) (χ s) := by
  have h4 : atOrder 0 (χ (e 4)) := by
    rw [←show flip (e 2) = e 4 by decide,hχ.symm]
    exact h2
  have h5 : atOrder 0 (χ (e 5)) := by
    rw [←show flip (e 3) = e 5 by decide,hχ.symm]
    exact h3
  have hd : s = s 1 • e 1 + s 0 • e 0 + s 2 • e 2 + s 3 • e 3 + s 4 • e 4 + s 5 • e 5 := by
    funext i
    fin_cases i <;> simp [e]
  have ha := (((((h1.zpow (s 1)).mul (h0.zpow (s 0))).mul
    (h2.zpow (s 2))).mul (h3.zpow (s 3))).mul (h4.zpow (s 4))).mul (h5.zpow (s 5))
  simp only [zero_mul,add_zero] at ha
  rw [congrArg χ hd]
  simp only [hχ.add,hχ.int_mul]
  exact ha

private lemma scale_subset {φ : D → F k} (hχ : ∀ s, χ (flip s) = χ s)
    (hφ : ∀ s, φ (flip s) = φ s) (hn : ∀ s, φ s ≠ 0)
    (hu : ∀ s, pole k 0 (χ s / φ s)) : scale χ '' base k ⊆ scale φ '' base k := by
  rintro _ ⟨V,hV,rfl⟩
  have hsymm (s : D) : (χ/φ) (flip s) = (χ/φ) s := by
    rw [Pi.div_apply,Pi.div_apply,hχ,hφ]
  refine ⟨scale (χ/φ) V,⟨scale_symmetric hsymm hV.1,hV.2.1,fun s => ?_⟩,?_⟩
  · rw [cf_scale,Pi.div_apply]
    exact pole0_mul (hu s) (hV.2.2 _)
  · refine M_ext rfl (fun s _ => ?_)
    rw [cf_scale,cf_scale,cf_scale,Pi.div_apply,←mul_assoc,mul_div_cancel₀ _ (hn s)]

lemma compare_tor (hχ : ValidChi χ) (n ε : ℤ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (h0 : atOrder ε (χ (e 0))) (h1 : atOrder n (χ (e 1)))
    (h2 : atOrder 0 (χ (e 2))) (h3 : atOrder 0 (χ (e 3))) (hb : 0 ≤ n+ε) :
    same (scale χ) (tor (t k) ((2*(n+ε)+ε).toNat)) := by
  let m := (2*(n+ε)+ε).toNat
  have hm : (m:ℤ) = 2*(n+ε)+ε := Int.toNat_of_nonneg (by omega)
  have hu (s : D) : shift m s = n*s 1 + ε*s 0 := by
    rw [shift,show ((m/2:ℕ):ℤ) = n+ε by omega]
    split
    · rw [show ε = 0 by omega]; ring
    · rw [show ε = 1 by omega]; ring
  let φ := fun s => (t k)^shift m s
  have hf (s : D) : φ (flip s) = φ s := rfl
  have hn (s : D) : φ s ≠ 0 := zpow_ne_zero _ val_t_ne
  have hp (s : D) : atOrder (n*s 1+ε*s 0) (φ s) := by
    have h := (atOrder_t (k:=k)).zpow (shift m s)
    rw [one_mul,←show n*s 1+ε*s 0 = shift m s from (hu s).symm] at h
    rwa [show φ s = t k ^ (n*s 1+ε*s 0) from congrArg (fun z : ℤ => t k ^ z) (hu s)]
  have hc := chi_order hχ n ε h0 h1 h2 h3
  change same (scale χ) (scale φ)
  refine Set.Subset.antisymm (scale_subset hχ.symm hf hn (fun s => ?_))
    (scale_subset hf hχ.symm hχ.nz (fun s => ?_))
  · have h := ((hc s).div (hp s)).1
    rwa [sub_self,neg_zero,limit_zero_iff] at h
  · have h := ((hp s).div (hc s)).1
    rwa [sub_self,neg_zero,limit_zero_iff] at h

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {k : Type} [Field k]

lemma shiftA (m : ℕ) (i : Fin 14) :
    shift m (a i) =
    let n : ℤ := (m/2:ℕ)
    let ε : ℤ := (m % 2:ℕ)
    ![n-ε,n,n,n,n,n+ε,n,n+ε,n,n+ε,n+ε,n+ε,n+ε,n+2*ε] i := by
  rw [degree_shift]
  fin_cases i <;> norm_num [a] <;> ring

lemma bounded_P_iff (r : F k) (hr : r ≠ 0) (hr1 : pole k 0 (r/t k))
    (hr2 : pole k 0 (t k/r)) (m : ℕ) (x y z : F k) :
    bounded m (wt (P r x y 0 z)) ↔ pole k (m/2) x ∧ pole k ((m+1)/2) y := by
  let n : ℤ := (m/2:ℕ)
  let ε : ℤ := (m % 2:ℕ)
  have hB : bounded m (wt (P r x y 0 z)) ↔
      limit (n-ε) (r*x) ∧ limit (n+ε) x ∧ limit n (r*y) ∧ limit (n+2*ε) y := by
    rw [wt_P]
    constructor
    · intro h
      unfold bounded at h
      simp_rw [shiftA] at h
      exact ⟨h 0,h 9,h 3,h 13⟩
    · rintro ⟨h0,h9,h3,h13⟩ i
      rw [shiftA]
      fin_cases i <;> first | exact limit_zero _ | exact h0 | exact h9 | exact h3 | exact h13
  rw [hB,← limit_nat,← limit_nat]
  dsimp [n,ε]
  constructor
  · rintro ⟨h0,h9,h3,h13⟩
    by_cases he : m % 2 = 0
    · exact ⟨h9.mono (by omega),h13.mono (by omega)⟩
    · exact ⟨(h0.cancel_r hr hr2).mono (by omega),(h3.cancel_r hr hr2).mono (by omega)⟩
  · rintro ⟨hx,hy⟩
    exact ⟨(hx.mul_r hr1).mono (by omega),hx.mono (by omega),
      (hy.mul_r hr1).mono (by omega),hy.mono (by omega)⟩

private lemma htheta_mem (k : Type) [Field k] : (QME.H θ : M (F k)) ∈ base k := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,fun s => ?_⟩,fun i => pole0_int _,fun r => ?_⟩
  · rw [cf_H,cf_H]
  · rw [cf_H]; exact pole0_zero

private lemma he1_mem (k : Type) [Field k] : (QME.H (e 1) : M (F k)) ∈ base k := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,fun s => ?_⟩,fun i => pole0_int _,fun r => ?_⟩
  · rw [cf_H,cf_H]
  · rw [cf_H]; exact pole0_zero

variable [CharP k 2]

lemma fixes_bounded {m : ℕ} {w : W (F k)} (hw : rad w) (hf : fixes m w) :
    bounded m (wt w) := by
  intro i
  have he := congrArg (cf (-(a i))) (act_tor (val_t_ne (k:=k)) m w (QME.H θ))
  rw [tor_H,←wt_cf hw i,cf_tor, shift_neg] at he
  rw [limit,he,zpow_neg,mul_inv_cancel_left₀ (zpow_ne_zero _ val_t_ne)]
  exact (fixes_test hf (htheta_mem k)).2.2 _

lemma fixes_center {m : ℕ} {z : F k} (hf : fixes m [(-θ,z)]) : pole k m z := by
  have hc := (fixes_test hf (he1_mem k)).2.2 (-θ)
  simp only [twisted,List.map_cons,List.map_nil,shift_neg,neg_neg,shift_theta,zpow_natCast,
    Z_apply,Z,T_apply,br_EH _ _ root_nTheta,b_neg_right,b_theta,
    show e 1 1 = 1 by decide,Int.cast_neg,Int.cast_one,CharTwo.neg_eq,one_smul,cf_H,
    mul_zero,zero_smul,add_zero,map_add,map_smul,cf_E _ _ root_nTheta,ite_true,
    zero_add,smul_eq_mul,mul_one] at hc
  exact pole_scale_iff.mpr hc

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {k : Type} [Field k] [CharP k 2]
variable {m : ℕ} {n ε : ℤ} {r x y z : F k}

lemma limit.cancel_left (h : limit n (x+y)) (hx : limit n x) : limit n y := by
  have ha := hx.add h
  rwa [← add_assoc,CharTwo.add_self_eq_zero,zero_add] at ha

lemma limit.cancel_right (h : limit n (x+y)) (hy : limit n y) : limit n x := by
  have ha := h.add hy
  rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at ha

private lemma limit_x (hr : r ≠ 0) (hr2 : pole k 0 (t k/r))
    (hε : ε = ((m % 2:ℕ):ℤ))
    (hx : limit n (x+r*y)) :
    ∃ u, limit (n-ε) (x+r*u) ∧ limit (n+ε) (y+u) := by
  by_cases he : ε = 0
  · refine ⟨y,hx.mono (by omega),?_⟩
    rw [CharTwo.add_self_eq_zero]; exact limit_zero _
  · refine ⟨x/r,?_,?_⟩
    · rw [mul_div_cancel₀ _ hr, CharTwo.add_self_eq_zero]; exact limit_zero _
    · have h := hx.div_r hr2
      rw [add_div,mul_div_cancel_left₀ _ hr,add_comm (x/r) y] at h
      exact h.mono (by omega)

private lemma limit_y (hr : r ≠ 0) (hr1 : pole k 0 (r/t k)) (hr2 : pole k 0 (t k/r))
    (hn : n = ((m/2:ℕ):ℤ)) (hε : ε = ((m % 2:ℕ):ℤ))
    (h0 : limit (n-ε) (1+r*z)) (hz : limit (n+ε) z)
    (hx : limit (n+ε) (x+r*y)) (ht : limit (m:ℤ) (y+z*(x+r*y))) :
    ∃ u, pole k m u ∧ limit n (x+r*u) ∧ limit (n+2*ε) (y+u) := by
  by_cases he : ε = 0
  · refine ⟨y,(limit_nat _ _).mp (ht.cancel_right ((hz.mul hx).mono (by omega))),
      hx.mono (by omega),?_⟩
    rw [CharTwo.add_self_eq_zero]; exact limit_zero _
  · refine ⟨x/r,?_,?_,?_⟩
    · have ha := (ht.mul_r hr1).add ((h0.mul hx).mono (by omega))
      rw [show r*(y+z*(x+r*y))+(1+r*z)*(x+r*y) = x by
        linear_combination (r*y+r*z*(x+r*y))*(CharTwo.two_eq_zero (R := F k))] at ha
      exact (limit_nat _ _).mp ((ha.div_r hr2).mono (by omega))
    · rw [mul_div_cancel₀ _ hr,CharTwo.add_self_eq_zero]; exact limit_zero _
    · have h := hx.div_r hr2
      rw [add_div,mul_div_cancel_left₀ _ hr,add_comm (x/r) y] at h
      exact h.mono (by omega)

private lemma limit_exception (hr : r ≠ 0) (hr2 : pole k 0 (t k/r))
    (hn : n = ((m/2:ℕ):ℤ)) (hε : ε = ((m % 2:ℕ):ℤ))
    (h0 : limit (n-ε) (1+r*z)) (hz : limit (n+ε) z) :
    limit n (z + if m = 1 then r⁻¹ else 0) := by
  by_cases he : ε = 0
  · rw [ite_eq_right (show m ≠ 1 by omega),add_zero]
    exact hz.mono (by omega)
  · have h := h0.div_r hr2
    rw [add_div,one_div,mul_div_cancel_left₀ _ hr,add_comm r⁻¹ z] at h
    have hz' : limit n (z+r⁻¹) := h.mono (by omega)
    split
    · exact hz'
    · rw [add_zero]; exact hz'.cancel_right ((limit_inv hr2).mono (by omega))

set_option maxHeartbeats 1000000 in
lemma criteria_bounds (r : F k) (hr : r ≠ 0) (hr1 : pole k 0 (r/t k))
    (hr2 : pole k 0 (t k/r)) (m : ℕ) {f : Fin 14 → F k} (h : criteria r m f) :
    ∃ x y, pole k m y ∧ bounded m (f + wt (P r x y (if m=1 then r⁻¹ else 0) 0)) := by
  let n : ℤ := (m/2:ℕ)
  let ε : ℤ := (m % 2:ℕ)
  have hn : n = ((m/2:ℕ):ℤ) := rfl
  have hε : ε = ((m % 2:ℕ):ℤ) := rfl
  obtain ⟨hl,hq⟩ := h
  simp_rw [shiftA] at hl
  have h0 : limit (n-ε) (1+r*f 8) := hl 0
  have hi (i : Fin 14) (hne : i ≠ 0) :
      limit (![n-ε,n,n,n,n,n+ε,n,n+ε,n,n+ε,n+ε,n+ε,n+ε,n+2*ε] i) (L r f i) := by
    have hi' := hl i
    rw [ite_eq_right hne,zero_add] at hi'
    exact hi'
  have h1 : limit n (f 0+r*f 10) := hi 1 (by decide)
  have h2 : limit n (f 1) := hi 2 (by decide)
  have h3 : limit n (f 2+r*f 12) := hi 3 (by decide)
  have h4 : limit n (f 2) := hi 4 (by decide)
  have h5 : limit (n+ε) (f 3+r*f 13) := hi 5 (by decide)
  have h6 : limit n (f 3+f 4) := hi 6 (by decide)
  have h7 : limit (n+ε) (f 5) := hi 7 (by decide)
  have h8 : limit n (f 6) := hi 8 (by decide)
  have h9 : limit (n+ε) (f 7) := hi 9 (by decide)
  have h10 : limit (n+ε) (f 7+f 8) := hi 10 (by decide)
  have h11 : limit (n+ε) (f 9+f 10) := hi 11 (by decide)
  have h12 : limit (n+ε) (f 11) := hi 12 (by decide)
  have h13 : limit (n+2*ε) (f 12) := hi 13 (by decide)
  have h8' := h10.cancel_left h9
  have h12' : limit (n+ε) (f 12) := by
    by_cases he : ε = 0
    · exact h13.mono (by omega)
    · exact ((h3.cancel_left h4).cancel_r hr hr2).mono (by omega)
  have ht := (limit_nat _ _).mpr hq
  rw [show Q r f = f 13 + f 8*(f 3+r*f 13) +
      (f 6*f 5 + f 6^2 + f 7*(f 3+f 4) + f 2*(f 9+f 10) + f 11*f 1 +
       r*f 11^2 + f 12*(f 0+r*f 10)) by unfold Q; ring] at ht
  have top := ht.cancel_right (by
    refine limit.add (limit.add (limit.add (limit.add (limit.add (limit.add ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · exact (h8.mul h7).mono (by omega)
    · exact h8.square.mono (by omega)
    · exact (h9.mul h6).mono (by omega)
    · exact (h4.mul h11).mono (by omega)
    · exact (h12.mul h2).mono (by omega)
    · exact (h12.square.mul_r hr1).mono (by omega)
    · exact (h12'.mul h1).mono (by omega))
  obtain ⟨x,x0,x10⟩ := limit_x hr hr2 hε h1
  obtain ⟨y,hy,y3,y13⟩ := limit_y hr hr1 hr2 hn hε h0 h8' h5 top
  have y4 : limit n (f 4+r*y) := by
    have ht' := h6.add y3
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add] at ht'
    exact ht'
  have x9 : limit (n+ε) (f 9+x) := by
    have ht' := h11.add x10
    rw [←add_assoc,add_assoc (f 9),CharTwo.add_self_eq_zero,add_zero] at ht'
    exact ht'
  have b8 := limit_exception hr hr2 hn hε h0 h8'
  refine ⟨x,y,hy,?_⟩
  rw [wt_P]
  intro i
  rw [shiftA,Pi.add_apply]
  fin_cases i
  · exact x0
  · exact h2.add (limit_zero _)
  · exact h4.add (limit_zero _)
  · exact y3
  · exact y4
  · exact h7.add (limit_zero _)
  · exact h8.add (limit_zero _)
  · exact h9.add (limit_zero _)
  · exact b8
  · exact x9
  · exact x10
  · exact h12.add (limit_zero _)
  · exact h12'.add (limit_zero _)
  · exact y13

end Residual
end

noncomputable section
namespace Residual
open QME RankOne

variable {k : Type} [Field k] {r : F k}

lemma atOrder.limit_iff {x : F k} {n : ℤ} (h : atOrder n x) (hx : x ≠ 0) (m : ℤ) :
    limit m x ↔ 0 ≤ m + n := by
  have ht := ((atOrder_t (k:=k)).zpow m).mul h
  rw [one_mul] at ht
  exact ht.reg_iff (mul_ne_zero (zpow_ne_zero _ val_t_ne) hx)

lemma limit_r_sq {v : F k} (hr : r ≠ 0) (hrv : atOrder 1 r) {ε : ℤ}
    (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (h : limit ε (r*v^2)) : limit ε v := by
  by_cases hv : v = 0
  · rw [hv]; exact limit_zero _
  obtain ⟨j,hj⟩ := atOrder_exists hv
  rw [sq] at h
  have hh := ((hrv.mul (hj.mul hj)).limit_iff (mul_ne_zero hr (mul_ne_zero hv hv)) _).mp h
  exact (hj.limit_iff hv _).mpr (by omega)

variable [CharP k 2]

lemma order_one_r_sq {n : ℤ} {d : F k} (hr : r ≠ 0) (hrv : atOrder 1 r)
    (h : limit n (1+r*d^2)) : 0 ≤ n := by
  by_contra! hn
  have hs : limit 0 (r*d^2) := (h.mono hn.le).cancel_left (limit_of_reg le_rfl pole0_one)
  have hd := limit_r_sq hr hrv le_rfl (by decide) hs
  have ha : limit (-1) (1 : F k) := (h.mono (by omega)).cancel_right
    ((hrv.1.mul hd.square).mono (by omega))
  have := (pole_limit_inv _).mp ha
  omega

lemma full_bound (hr : r ≠ 0) (hrv : atOrder 1 r) {χ : D → F k} (hχ : ValidChi χ)
    (d x y z : F k)
    (h3 : pole k 0 (χ (e 3))) (h2 : pole k 0 (χ (e 2)))
    (hα : pole k 0 (χ αL * (x+y))) (hρ : pole k 0 (χ (-ρ) * r))
    (hb : pole k 0 (χ (-rb) * (r*x^2))) (he : pole k 0 (χ (-e 0) * (r*z^2)))
    (h0 : pole k 0 (χ (e 0) * (1+r*d^2))) :
    ∃ ε : ℤ, 0 ≤ ε ∧ ε ≤ 1 ∧ atOrder ε (χ (e 0)) ∧ atOrder 0 (χ (e 2)) ∧
      atOrder 0 (χ (e 3)) ∧ pole k 0 x ∧ pole k 0 y ∧ pole k 0 z := by
  obtain ⟨ε,H0⟩ := atOrder_exists (hχ.nz (e 0))
  obtain ⟨u,H2⟩ := atOrder_exists (hχ.nz (e 2))
  obtain ⟨v,H3⟩ := atOrder_exists (hχ.nz (e 3))
  have he0 := order_one_r_sq hr hrv (H0.bound (hχ.nz _) h0)
  have hu := (H2.reg_iff (hχ.nz _)).mp h2
  have hv := (H3.reg_iff (hχ.nz _)).mp h3
  have Hb : atOrder (ε+u+u) (χ rb) := by
    rw [show rb = e 0 + e 2 + flip (e 2) by decide,hχ.add,hχ.add,hχ.symm]
    exact (H0.mul H2).mul H2
  have Hρ : atOrder (-(ε+u+u+v+v)) (χ (-ρ)) := by
    rw [hχ.neg,show ρ = rb + e 3 + flip (e 3) by decide,hχ.add,hχ.add,hχ.symm]
    exact ((Hb.mul H3).mul H3).inv
  have horder := (hrv.limit_iff hr _).mp (Hρ.bound (hχ.nz _) hρ)
  obtain rfl : u = 0 := by omega
  obtain rfl : v = 0 := by omega
  refine ⟨ε,he0,by omega,H0,H2,H3,?_⟩
  have Hα : atOrder 0 (χ αL) := by
    rw [show αL = e 2 + e 3 by decide,hχ.add]
    exact H2.mul H3
  have Hb' : atOrder (-ε) (χ (-rb)) := by
    rw [add_zero,add_zero] at Hb
    rw [hχ.neg]
    exact Hb.inv
  have He : atOrder (-ε) (χ (-e 0)) := by rw [hχ.neg]; exact H0.inv
  have hx := limit_r_sq hr hrv (le_refl 0) (by decide)
    ((Hb'.bound (hχ.nz _) hb).mono (by omega))
  have hz := limit_r_sq hr hrv (le_refl 0) (by decide)
    ((He.bound (hχ.nz _) he).mono (by omega))
  have hy := (Hα.bound (hχ.nz _) hα).cancel_left hx
  exact ⟨(limit_zero_iff _).mp hx,(limit_zero_iff _).mp hy,(limit_zero_iff _).mp hz⟩

end Residual
end

namespace Residual
open QME RankOne

variable {k : Type} [Field k] {χ : D → F k} {n ε : ℤ}

structure LOrder (χ : D → F k) (n ε : ℤ) : Prop where
  v : ValidChi χ
  v0 : atOrder ε (χ (e 0))
  v1 : atOrder n (χ (e 1))
  v2 : atOrder 0 (χ (e 2))
  v3 : atOrder 0 (χ (e 3))

lemma LOrder.coord (h : LOrder χ n ε) (s : D) {m : ℤ} (hs : s 1 = 0) (ht : s 0 = m) :
    atOrder (ε*m) (χ s) := by
  simpa only [hs,ht,mul_zero,zero_add] using chi_order h.v n ε h.v0 h.v1 h.v2 h.v3 s

lemma LOrder.cross (h : LOrder χ n ε) (s : D) (hs : s 1 = 0) (ht : s 0 = 1) :
    atOrder ε (χ s) := by simpa only [mul_one] using h.coord s hs ht

structure Strip (χ : D → F k) (w : W (F k)) : Prop where
  sameIm : same (act w ∘ scale χ) (scale χ)

variable [CharP k 2]

lemma absorb_one (hχ : ValidChi χ) {w : W (F k)} (hw : Strip χ w)
    {s : D} (hs : root s) {m : ℤ} (hm : atOrder m (χ s))
    {x : F k} (hx : limit m x) : Strip χ ((-s,x)::w) := by
  constructor
  have hp : pole k 0 ((χ (-s))⁻¹*x) := by
    rw [hχ.neg,inv_inv]
    have h := hm.1.mul hx
    rw [neg_add_cancel,limit_zero_iff] at h
    exact h
  have hi : integral [(-s,(χ (-s))⁻¹*x)] := by
    simp only [integral,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨(root_neg_iff _).mpr hs,hp⟩
  have h1 : (act ((-s,x)::w) ∘ scale χ) = (folded (-s) x ∘ (act w ∘ scale χ)) := by
    funext X
    simp only [Function.comp_apply,act_cons]
  have h2 : (folded (-s) x ∘ scale χ) = (scale χ ∘ act [(-s,(χ (-s))⁻¹*x)]) := by
    funext X
    simp only [Function.comp_apply,act_cons,act_nil,folded_scale hχ]
  rw [h1]
  refine (hw.sameIm.left _).trans ?_
  rw [h2]
  exact same.act_right _ hi

omit [CharP k 2] in
lemma absorb_nil (χ : D → F k) : Strip χ [] := by
  constructor
  have he : (act [] ∘ scale χ) = (scale χ : M (F k) → M (F k)) := by
    funext X
    exact act_nil _
  rw [he]
  exact same.refl _

lemma absorb_tri (h : LOrder χ n ε) {x y z : F k} (hx : pole k 0 x) (hy : pole k 0 y)
    (hz : pole k 0 z) : Strip χ (triL x y z) := by
  have ha : atOrder 0 (χ αL) := by
    simpa only [mul_zero] using h.coord αL (m:=0) (by decide) (by decide)
  unfold triL
  have h1 := absorb_one h.v (absorb_nil χ) (root_e 3) h.v3 ((limit_zero_iff _).mpr hx)
  have h2 := absorb_one h.v h1 (root_e 2) h.v2 ((limit_zero_iff _).mpr hy)
  have h3 := absorb_one h.v h2 (s:=αL) (by decide) ha ((limit_zero_iff _).mpr hz)
  exact h3

lemma absorb_cross (hv : LOrder χ n ε) {f u d h g i : F k}
    (hf : limit ε f) (hu : limit ε u) (hd : limit ε d)
    (hh : limit ε h) (hg : limit ε g) (hi : limit ε i) :
    Strip χ (crossL f u d h g i) := by
  have h1 := absorb_one hv.v (absorb_nil χ) (root_e 0) hv.v0 hf
  have h2 := absorb_one hv.v h1 (s:=βL) (by decide) (hv.cross _ (by decide) (by decide)) hu
  have h3 := absorb_one hv.v h2 (s:=rc) (by decide) (hv.cross _ (by decide) (by decide)) hd
  have h4 := absorb_one hv.v h3 (s:=rb) (by decide) (hv.cross _ (by decide) (by decide)) hh
  have h5 := absorb_one hv.v h4 (s:=γL) (by decide) (hv.cross _ (by decide) (by decide)) hg
  unfold crossL
  have h6 := absorb_one hv.v h5 (s:=ρ) (by decide) (hv.cross _ (by decide) (by decide)) hi
  exact h6

end Residual

namespace Residual
open QME RankOne

variable {K : Type} [Field K]

lemma rad_keep_T {s : D} (hs : radRt s) (x : K)
    {X : M K} (hz : ∀ t : D, 0 < t 1 → cf t X = 0) {t : D} (ht : 0 ≤ t 1) :
    cf t (T s x X) = cf t X := by
  by_cases hr : root t
  · have hn : t ≠ s := fun he => hs.2.not_ge (he ▸ ht)
    have h := hs.2
    rw [cf_step_other hs.1 hr hn,hz (t-s) (by rw [Pi.sub_apply];omega),mul_zero,add_zero]
  · rw [cf_nonroot _ hr,cf_nonroot _ hr]

lemma rad_keep {w : W K} (hw : rad w)
    {X : M K} (hz : ∀ t : D, 0 < t 1 → cf t X = 0) {t : D} (ht : 0 ≤ t 1) :
    cf t (act w X) = cf t X := by
  induction w generalizing t with
  | nil => rw [act_nil]
  | cons p w ih =>
    obtain ⟨s,x⟩ := p
    obtain ⟨ha,hb⟩ := List.forall_mem_cons.mp hw
    have hs : radRt s := ha
    have h1 (u : D) (hu : 0 < u 1) : cf u (act w X) = 0 :=
      (ih hb hu.le).trans (hz u hu)
    have h2 (u : D) (hu : 0 < u 1) : cf u (T s x (act w X)) = 0 :=
      (rad_keep_T hs x h1 hu.le).trans (h1 u hu)
    rw [act_cons,folded]
    change cf t (if flip s = s then T s x (act w X) else T (flip s) x (T s x (act w X))) = _
    split
    · rw [rad_keep_T hs x h1 ht,ih hb ht]
    · rw [rad_keep_T hs.flip x h2 ht,rad_keep_T hs x h1 ht,ih hb ht]

lemma rad_psi (r : K) {w : W K} (hw : rad w)
    {X : M K} (hz : ∀ t : D, 0 < t 1 → cf t X = 0) : Ψ r (act w X) = Ψ r X := by
  rw [Ψ, Ψ, rad_keep hw hz (t:=e 1) (by decide), rad_keep hw hz (t:=e 0) (by decide),
    rad_keep hw hz (t:=e 2) (by decide), rad_keep hw hz (t:=e 3) (by decide),
    rad_keep hw hz (t:=-ρ) (by decide)]

def leviWd (w : W K) : Prop := ∀ p ∈ w, root p.1 ∧ p.1 1 = 0

omit [Field K] in
lemma leviWd.append {w v : W K} (hw : leviWd w) (hv : leviWd v) : leviWd (w++v) :=
  fun p hp => (List.mem_append.mp hp).elim (hw p) (hv p)

omit [Field K] in
lemma cross_levi (f u d h g i : K) : leviWd (crossL f u d h g i) := by
  simp only [leviWd,crossL,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

omit [Field K] in
lemma tri_levi (x y z : K) : leviWd (triL x y z) := by
  simp only [leviWd,triL,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  decide +kernel

variable {k : Type} [Field k] [CharP k 2] {χ : D → F k} {r : F k}
lemma testL_ok (hχ : ValidChi χ) {w v : W (F k)} (hw : rad w) (hv : leviWd v)
    (hok : ok r (act w ∘ act v ∘ scale χ)) (s : D) (hs : s 1 = 0) :
    pole k 0 (testL r χ v s) := by
  have h := hok (probe k s) (probe_base k s)
  simp only [Function.comp_apply] at h
  rw [rad_psi r hw (testL_pos_zero χ hχ hv s hs)] at h
  exact h

end Residual

noncomputable section
namespace Residual
open QME RankOne


variable {k : Type} [Field k] [CharP k 2]

set_option maxHeartbeats 1000000 in
theorem test_cross (r f u d h g i : F k) (χ : D → F k) (hχ : ValidChi χ) :
    testL r χ (crossL f u d h g i) βL = f * χ βL ∧
    testL r χ (crossL f u d h g i) rc = u * χ rc ∧
    testL r χ (crossL f u d h g i) γL = (d+h) * χ γL ∧
    testL r χ (crossL f u d h g i) ρ = (g+r*i^2) * χ ρ ∧
    testL r χ (crossL f u d h g i) rb = (u+r*g^2) * χ rb ∧
    testL r χ (crossL f u d h g i) (e 0) = (1+r*d^2) * χ (e 0) := by
  have ht (s : D) (hs : s 1 = 0) := cross_formula r f u d h g i _
    (probe_pres χ hχ s hs).1 (probe_pres χ hχ s hs).2.1 (probe_pres χ hχ s hs).2.2
  simp only [testL,ht βL (by decide +kernel),ht rc (by decide +kernel),
    ht γL (by decide +kernel),ht ρ (by decide +kernel),ht rb (by decide +kernel),
    ht (e 0) (by decide +kernel)]
  simp only [Ψ,cf_scale,probe_cf k _ _ (root_e _),
    probe_cf k _ _ (show root (-ρ) by decide +kernel),
    probe_cf k _ _ (show root βL by decide +kernel),
    probe_cf k _ _ (show root rc by decide +kernel),
    probe_cf k _ _ (show root γL by decide +kernel),
    probe_cf k _ _ (show root ρ by decide +kernel),
    probe_cf k _ _ (show root rb by decide +kernel)]
  simp (disch := decide +kernel) only [ite_eq_left,ite_eq_right,mul_zero,mul_one,zero_add,add_zero,
    (add_mul),one_mul,and_self]

end Residual
end

namespace Loop
open QME RankOne Residual

variable {k : Type} [Field k] [CharP k 2] {χ : D → F k} {n ε : ℤ} {r : F k}

def passes (r : F k) (g : M (F k) → M (F k)) : Prop :=
  ∀ v ∈ base k, pole k 0 (ψ r (g v))

omit [CharP k 2] in
lemma pass_left {g h : M (F k) → M (F k)} (hs : same g h) (ho : passes r h) : passes r g := by
  intro v hv
  have hmem : g v ∈ h '' base k := by rw [← show g '' base k = h '' base k from hs]; exact ⟨v,hv,rfl⟩
  obtain ⟨x,hx,he⟩ := hmem
  rw [← he]
  exact ho x hx

lemma pass_tests (hχ : ValidChi χ) {w v : W (F k)} (hw : rad w) (hv : leviWd v)
    (hok : passes r (act w ∘ act v ∘ scale χ)) (s : D) (hs : s 1 = 0) :
    pole k 0 (testL r χ v s) := by
  have h := hok (probe k s) (probe_base k s)
  have hz := testL_pos_zero χ hχ hv s hs
  simp only [Function.comp_apply,ψ,rad_keep hw hz (t:=e 0) (by decide),
    rad_keep hw hz (t:=e 2) (by decide),rad_keep hw hz (t:=e 3) (by decide),
    rad_keep hw hz (t:=-ρ) (by decide)] at h
  rw [testL,Ψ,hz (e 1) (by decide),zero_add]
  exact h

lemma cross_same (hr : r ≠ 0) (hrv : atOrder 1 r) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (hv : LOrder χ n ε) {w : W (F k)} (hw : rad w) (f u d h g i : F k)
    (hok : passes r (act w ∘ act (crossL f u d h g i) ∘ scale χ)) :
    Strip χ (crossL f u d h g i) := by
  have test (s : D) (hs : s 1 = 0) (ht : s 0 = 1) (a : F k)
      (ha : testL r χ (crossL f u d h g i) s = a * χ s) : limit ε a := by
    have hp := pass_tests hv.v hw (cross_levi _ _ _ _ _ _) hok s hs
    rw [ha,mul_comm] at hp
    exact (hv.cross s hs ht).bound (hv.v.nz _) hp
  obtain ⟨e1,e2,e3,e4,e5,e6⟩ := test_cross r f u d h g i χ hv.v
  have hf := test βL (by decide) (by decide) _ e1
  have hu := test rc (by decide) (by decide) _ e2
  have hdh := test γL (by decide) (by decide) _ e3
  have hgi := test ρ (by decide) (by decide) _ e4
  have hug := test rb (by decide) (by decide) _ e5
  have hrd := test (e 0) (by decide) (by decide) _ e6
  have hd := limit_r_sq hr hrv he0 he1 (hrd.cancel_left (limit_of_reg he0 pole0_one))
  have hh := hdh.cancel_left hd
  have hg := limit_r_sq hr hrv he0 he1 (hug.cancel_left hu)
  have hi := limit_r_sq hr hrv he0 he1 (hgi.cancel_left hg)
  exact absorb_cross hv hf hu hd hh hg hi

def sevenTests (r : F k) (χ : D → F k) (w : W (F k)) (d x y z : F k) : Prop :=
  testL r χ w (e 3) = χ (e 3) ∧
  testL r χ w (e 2) = χ (e 2) ∧
  testL r χ w αL = χ αL * (x+y) ∧
  testL r χ w (-ρ) = χ (-ρ) * r ∧
  testL r χ w (-rb) = χ (-rb) * (r*x^2) ∧
  testL r χ w (-e 0) = χ (-e 0) * (r*z^2) ∧
  testL r χ w (e 0) = χ (e 0) * (1+r*d^2)

lemma seven_bounds (hr : r ≠ 0) (hrv : atOrder 1 r) (hχ : ValidChi χ)
    {u v : W (F k)} (hu : rad u) (hv : leviWd v)
    (hok : passes r (act u ∘ act v ∘ scale χ)) {d x y z : F k}
    (hs : sevenTests r χ v d x y z) :
    ∃ n ε : ℤ, 0 ≤ ε ∧ ε ≤ 1 ∧ LOrder χ n ε ∧
      pole k 0 x ∧ pole k 0 y ∧ pole k 0 z := by
  have test {s : D} (hh : s 1 = 0) {a : F k} (he : testL r χ v s = a) : pole k 0 a := by
    rw [← he]
    exact pass_tests hχ hu hv hok s hh
  obtain ⟨e3,e2,eα,eρ,eb,ee,e0⟩ := hs
  obtain ⟨ε,he0,he1,h0,h2,h3,hx,hy,hz⟩ :=
    full_bound hr hrv hχ d x y z (test (s:=e 3) (by decide) e3)
      (test (s:=e 2) (by decide) e2) (test (s:=αL) (by decide) eα)
      (test (s:=-ρ) (by decide) eρ) (test (s:=-rb) (by decide) eb)
      (test (s:=-e 0) (by decide) ee) (test (s:=e 0) (by decide) e0)
  obtain ⟨n,h1⟩ := atOrder_exists (hχ.nz (e 1))
  exact ⟨n,ε,he0,he1,⟨hχ,h0,h1,h2,h3⟩,hx,hy,hz⟩

omit [CharP k 2] in
lemma strip_right {u v : W (F k)} (hv : Strip χ v) :
    same (act (u++v) ∘ scale χ) (act u ∘ scale χ) := by
  have eq : act (u++v) ∘ scale χ = act u ∘ act v ∘ scale χ := by
    funext X
    exact act_append _ _ _
  rw [eq]
  exact hv.sameIm.left _

lemma eliminate_levi (hr : r ≠ 0) (hrv : atOrder 1 r)
    (hχ : ValidChi χ) {w : W (F k)} (hw : rad w) (f u d h g i x y z : F k)
    (hok : passes r (act w ∘ act (crossL f u d h g i ++ triL x y z) ∘ scale χ))
    (hs : sevenTests r χ (crossL f u d h g i ++ triL x y z) d x y z) :
    ∃ n ε : ℤ, 0 ≤ ε ∧ ε ≤ 1 ∧ LOrder χ n ε ∧ same (act w ∘ act (crossL f u d h g i ++ triL x y z) ∘ scale χ)
      (act w ∘ scale χ) := by
  have hl := (cross_levi f u d h g i).append (tri_levi x y z)
  obtain ⟨n,ε,he0,he1,hv,hx,hy,hz⟩ := seven_bounds hr hrv hχ hw hl hok hs
  have ha := strip_right (u:=crossL f u d h g i) (absorb_tri hv hx hy hz)
  have hq := pass_left (ha.left (act w)).symm hok
  have hb := cross_same hr hrv he0 he1 hv hw f u d h g i hq
  have hc := (ha.trans hb.sameIm).left (act w)
  exact ⟨n,ε,he0,he1,hv,hc⟩

lemma test_normal (r : F k) (hr : r ≠ 0) (hrv : atOrder 1 r)
    (w : W (F k)) (hw : valid w) (ho : passes r (act w)) :
    ∃ (u : W (F k)) (χ : D → F k) (n ε : ℤ), rad u ∧ 0 ≤ ε ∧ ε ≤ 1 ∧ LOrder χ n ε ∧ same (act w) (act u ∘ scale χ) := by
  obtain ⟨v,χ,hv,hχ,he⟩ := iwasawa w hw
  obtain ⟨u,f,b',d,h,g,i,x,y,z,hu,eq⟩ := levi_sort v hv
  have hd : act v ∘ scale χ =
      act u ∘ act (crossL f b' d h g i ++ triL x y z) ∘ scale χ := by
    funext X
    exact eq (scale χ X)
  rw [hd] at he
  have tests : sevenTests r χ (crossL f b' d h g i ++ triL x y z) d x y z := by
    unfold sevenTests
    exact testL_full r hχ f b' d h g i x y z
  obtain ⟨n,ε,he0,he1,hv,hm⟩ := eliminate_levi hr hrv hχ hu f b' d h g i x y z (pass_left he.symm ho) tests
  exact ⟨u,χ,n,ε,hu,he0,he1,hv,he.trans hm⟩

end Loop

namespace Loop
open RankOne QME Residual

variable {k : Type} [Field k] [CharP k 2] {χ : D → F k} {r : F k} {n ε : ℤ}

lemma rad_coeffs {w : W (F k)} (hw : rad w) (hχ : ValidChi χ)
    (hok : passes r (act w ∘ scale χ)) (j : Fin 14) :
    pole k 0 (χ (a j) * L r (wt w) j) := by
  have hv := probe_base k (a j)
  let X := scale χ (probe k (a j))
  have hj := grade_a j
  have hs : a j 1 ≠ 0 := by omega
  have hθ : θ 1 ≠ a j 1 := by rw [hj]; decide
  have hz : ψ r X = 0 := by
    simp only [X,ψ,cf_scale,probe_zero _ (e 0) _ (Ne.symm hs),probe_zero _ (e 2) _ (Ne.symm hs),
      probe_zero _ (e 3) _ (Ne.symm hs),probe_zero _ (-ρ) _ (Ne.symm hs),mul_zero,add_zero]
  have hy : cf θ X = 0 := by unfold X; rw [cf_scale,probe_zero _ _ _ hθ,mul_zero]
  have he (V : M (F k)) : Ψ r V = cf (a 0) V + ψ r V := by
    rw [show a 0 = e 1 by decide,Ψ,ψ]
    ac_rfl
  have eq := rad_Ψ r hw X (scale_symmetric hχ.symm hv.1)
  rw [he,he,cf_a_act hw,hy,hz,mul_zero,mul_zero,add_zero,add_zero] at eq
  have h := add_left_cancel eq
  simp only [X,cf_scale,probe_a,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] at h
  rw [mul_comm,←h]
  exact hok _ hv

lemma limits_of_pass {w : W (F k)} (hw : rad w) (hv : LOrder χ n ε)
    (hok : passes r (act w ∘ scale χ)) (j : Fin 14) :
    limit (n+ε*(a j 0)) (L r (wt w) j) := by
  have h := (chi_order hv.v n ε hv.v0 hv.v1 hv.v2 hv.v3 (a j)).bound (hv.v.nz _)
    (rad_coeffs hw hv.v hok j)
  rwa [grade_a,mul_one] at h

lemma bounds_table (n ε : ℤ) (i : Fin 14) :
    n + ε * (a i 0) =
    let j := n+ε
    ![j-ε,j,j,j,j,j+ε,j,j+ε,j,j+ε,j+ε,j+ε,j+ε,j+2*ε] i := by
  fin_cases i <;> norm_num [a] <;> ring

private lemma balance_pair {x y : F k} (hr : r ≠ 0) (hr2 : pole k 0 (t k/r))
    (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (hx : limit n (x+r*y)) :
    ∃ u, limit (n-ε) (x+r*u) ∧ limit (n+ε) (y+u) := by
  by_cases he : ε = 0
  · refine ⟨y,hx.mono (by omega),?_⟩
    rw [CharTwo.add_self_eq_zero]; exact limit_zero _
  · refine ⟨x/r,?_,?_⟩
    · rw [mul_div_cancel₀ _ hr,CharTwo.add_self_eq_zero]; exact limit_zero _
    · have h := hx.div_r hr2
      rw [add_div,mul_div_cancel_left₀ _ hr,add_comm (x/r) y] at h
      exact h.mono (by omega)

lemma loop_bounds {f : Fin 14 → F k} (hr : r ≠ 0) (hr2 : pole k 0 (t k/r))
    (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (hl : ∀ i, limit (n+ε*(a i 0)) (L r f i)) :
    ∃ x y, ∀ i, limit (n+ε*(a i 0)) ((f + wt (P r x y 0 0)) i) := by
  let j := n+ε
  have hi (i : Fin 14) :
      limit (![j-ε,j,j,j,j,j+ε,j,j+ε,j,j+ε,j+ε,j+ε,j+ε,j+2*ε] i) (L r f i) := by
    simp_rw [bounds_table] at hl
    exact hl i
  have h0 : limit (j-ε) (r*f 8) := hi 0
  have h1 : limit j (f 0+r*f 10) := hi 1
  have h2 : limit j (f 1) := hi 2
  have h3 : limit j (f 2+r*f 12) := hi 3
  have h4 : limit j (f 2) := hi 4
  have h5 : limit (j+ε) (f 3+r*f 13) := hi 5
  have h6 : limit j (f 3+f 4) := hi 6
  have h7 : limit (j+ε) (f 5) := hi 7
  have h8 : limit j (f 6) := hi 8
  have h9 : limit (j+ε) (f 7) := hi 9
  have h10 : limit (j+ε) (f 7+f 8) := hi 10
  have h11 : limit (j+ε) (f 9+f 10) := hi 11
  have h12 : limit (j+ε) (f 11) := hi 12
  have h13 : limit (j+2*ε) (f 12) := hi 13
  have h8' := h10.cancel_left h9
  have h12' : limit (j+ε) (f 12) := by
    by_cases he : ε = 0
    · exact h13.mono (by omega)
    · exact ((h3.cancel_left h4).cancel_r hr hr2).mono (by omega)

  obtain ⟨x,x0,x10⟩ := balance_pair hr hr2 he0 he1 h1
  obtain ⟨y,hy3,hy13⟩ := balance_pair hr hr2 he0 he1 h5
  have y3 : limit j (f 3+r*y) := hy3.mono (by omega)
  have y13 : limit (j+2*ε) (f 13+y) := hy13.mono (by omega)
  have y4 : limit j (f 4+r*y) := by
    have ht' := h6.add y3
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add] at ht'
    exact ht'
  have x9 : limit (j+ε) (f 9+x) := by
    have ht' := h11.add x10
    rw [←add_assoc,add_assoc (f 9),CharTwo.add_self_eq_zero,add_zero] at ht'
    exact ht'

  have b8 : limit j (f 8) := by
    by_cases he : ε = 0
    · exact h8'.mono (by omega)
    · exact (h0.cancel_r hr hr2).mono (by omega)
  refine ⟨x,y,?_⟩
  rw [wt_P]
  intro i
  rw [bounds_table,Pi.add_apply]
  fin_cases i
  · exact x0
  · exact h2.add (limit_zero _)
  · exact h4.add (limit_zero _)
  · exact y3
  · exact y4
  · exact h7.add (limit_zero _)
  · exact h8.add (limit_zero _)
  · exact h9.add (limit_zero _)
  · exact b8.add (limit_zero _)
  · exact x9
  · exact x10
  · exact h12.add (limit_zero _)
  · exact h12'.add (limit_zero _)
  · exact y13


end Loop
