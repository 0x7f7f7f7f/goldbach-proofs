import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Decomposition
import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Integral
import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Radical
import Conjectures.LanglandsBridges.ResidualF4IntegralNormalForms.Bounds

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

namespace Residual
open QME RankOne

variable {k : Type} [Field k] [CharP k 2] {χ : D → F k} {n ε : ℤ} {r : F k}

lemma cross_same (hr : r ≠ 0) (hrv : atOrder 1 r) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (hv : LOrder χ n ε) {w : W (F k)} (hw : rad w) (f u d h g i : F k)
    (hok : ok r (act w ∘ act (crossL f u d h g i) ∘ scale χ)) :
    Strip χ (crossL f u d h g i) := by
  have test (s : D) (hs : s 1 = 0) (ht : s 0 = 1) (a : F k)
      (ha : testL r χ (crossL f u d h g i) s = a * χ s) : limit ε a := by
    have hp := testL_ok hv.v hw (cross_levi _ _ _ _ _ _) hok s hs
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

end Residual
