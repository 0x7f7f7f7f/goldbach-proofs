import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Conjectures.Cuts.Refute8a2e47ba918b041ee9ec5d4d.LastSix

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from nero-oss, sub_2851c817f28b1d2167001ed8166a90f7.
-- Rebased the imports to incorporate the family in the quantitative result.

/- Adapted from the proof by kent234535, Left to Solve PR 396532.
   https://github.com/lefttosolve2/open-math-agents/pull/396532
   Revision eb8d500bdd6cbdc9129d2c4b7875a22bc0e632b9.
   Copyright 2026 Guillaume Baud and the Left to Solve contributors.
   Model declarations from google-deepmind/formal-conjectures,
   Copyright 2025 The Formal Conjectures Authors.
   Apache License 2.0. See LICENSE in the repository root.
   https://www.apache.org/licenses/LICENSE-2.0
   Changes for Goldbach by nero-oss: split modules, isolate the model,
   retain the integral scaling witness and use the frozen pair statement. -/

open Polynomial
namespace Family22

lemma cp (i : Fin 22) : checkPoint i := by
  fin_cases i
  · exact cp0
  · exact cp1
  · exact cp2
  · exact cp3
  · exact cp4
  · exact cp5
  · exact cp6
  · exact cp7
  · exact cp8
  · exact cp9
  · exact cp10
  · exact cp11
  · exact cp12
  · exact cp13
  · exact cp14
  · exact cp15
  · exact cp16
  · exact cp17
  · exact cp18
  · exact cp19
  · exact cp20
  · exact cp21

/- 用进位界把在大整数处的等式提升为多项式恒等式。 -/
noncomputable def pol (c : ℕ → ℤ) : ℕ → ℤ[X]
  | 0 => 0
  | n+1 => pol c n * X + C (c n)

lemma pol_eval (c : ℕ → ℤ) (n : ℕ) (t : ℤ) :
    (pol c n).eval t = polyVal c t n := by
  induction n <;> simp_all [pol, polyVal]

def Small (P : ℤ[X]) (b : ℤ) := ∀ i, |P.coeff i| ≤ b

lemma mulSmall {c : ℕ → ℤ} {a b : ℤ} {n : ℕ} {Q : ℤ[X]}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : ∀ i : Fin n, |c i.val| ≤ a) (hQ : Small Q b) :
    Small (pol c n * Q) (n * a * b) := by
  induction n with
  | zero => intro i; simp [pol]
  | succ n ih =>
    specialize ih (fun i => hc (Fin.castSucc i))
    intro i
    rw [pol, add_mul, mul_comm _ X, mul_assoc X, coeff_add, coeff_C_mul]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, Nat.cast_succ, add_mul, add_mul, one_mul]
    refine add_le_add ?_ (mul_le_mul (hc ⟨n, Nat.lt_succ_self n⟩) (hQ i) (abs_nonneg _) ha)
    cases i with
    | zero => rw [coeff_X_mul_zero, abs_zero]; positivity
    | succ i => rw [coeff_X_mul]; exact ih i

lemma smallPol {c : ℕ → ℤ} {a : ℤ} {n : ℕ}
    (ha : 0 ≤ a) (hc : ∀ i : Fin n, |c i.val| ≤ a) : Small (pol c n) (n * a) := by
  have hu : Small (1 : ℤ[X]) 1 := by
    intro i
    rw [coeff_one]
    split <;> norm_num
  simpa only [mul_one] using mulSmall ha (by decide +kernel) hc hu

lemma vanish {P : ℤ[X]} {b : ℤ} (h : Small P b) (hb : b < radix)
    (hz : P.eval radix = 0) : P = 0 := by
  have aux : ∀ Q : ℤ[X], Small Q b → Q.eval radix = 0 →
      Q.coeff 0 = 0 ∧ Q.divX.eval radix = 0 := by
    intro Q hQ he
    have he' := congrArg (Polynomial.eval radix) (divX_mul_X_add Q)
    rw [eval_add, eval_mul, eval_X, eval_C, he] at he'
    have hd : radix ∣ Q.coeff 0 := ⟨-Q.divX.eval radix, by linarith⟩
    have h0 : Q.coeff 0 = 0 := by
      by_contra hn
      have hd' : radix ∣ |Q.coeff 0| := by
        rcases le_total 0 (Q.coeff 0) with h'|h'
        · rwa [abs_of_nonneg h']
        · rwa [abs_of_nonpos h', dvd_neg]
      have hl := Int.le_of_dvd (abs_pos.mpr hn) hd'
      exact (not_le.mpr ((hQ 0).trans_lt hb)) hl
    rw [h0, add_zero] at he'
    exact ⟨h0, (mul_eq_zero.mp he').resolve_right (by decide +kernel)⟩
  ext i
  rw [coeff_zero]
  induction i generalizing P with
  | zero => exact (aux P h hz).1
  | succ i ih =>
    rw [← coeff_divX]
    exact ih (fun j => by rw [coeff_divX]; apply h) (aux P h hz).2

noncomputable def ap := pol ca 449
noncomputable def bp := pol cb 673
noncomputable def xp (i : Fin 22) := pol (cx i) 225
noncomputable def yp (i : Fin 22) := pol (cy i) 337

set_option maxRecDepth 6000 in
lemma ba : ∀ j : Fin 449, |ca j.val| ≤ 2^404 := by decide +kernel
set_option maxRecDepth 6000 in
lemma bbnd : ∀ j : Fin 673, |cb j.val| ≤ 2^604 := by decide +kernel
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
lemma bx : ∀ i : Fin 22, ∀ j : Fin 225, |cx i j.val| ≤ 2^204 := by decide +kernel

lemma byy (i : Fin 22) (j : Fin 337) : |cy i j.val| ≤ 2^312 := by
  unfold cy
  have h := Nat.mod_lt (biased i >>> (672 * (336 - j.val))) (by decide +kernel : 0 < 2^312)
  rw [abs_le]
  omega

lemma smallDifference {A B C D : ℤ[X]} {a b c d : ℤ}
    (hA : Small A a) (hB : Small B b) (hC : Small C c) (hD : Small D d)
    (bound : a + (b + c + d) ≤ 2^660) : Small (A - (B+C+D)) (2^660) := by
  intro j
  rw [coeff_sub,coeff_add,coeff_add]
  refine le_trans (abs_sub _ _) (le_trans ?_ bound)
  refine add_le_add (hA j) (le_trans (abs_add_le _ _) ?_)
  exact add_le_add (le_trans (abs_add_le _ _) (add_le_add (hB j) (hC j))) (hD j)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma point_eq (t : ℤ) (i : Fin 22) :
    yy t i ^ 2 = xx t i ^ 3 + aa t * xx t i + bb t := by
  have hx := smallPol (by decide +kernel) (bx i)
  have hy := smallPol (by decide +kernel) (byy i)
  have hy2 := mulSmall (by decide +kernel) (by decide +kernel) (byy i) hy
  have hx2 := mulSmall (by decide +kernel) (by decide +kernel) (bx i) hx
  have hx3 := mulSmall (by decide +kernel) (by decide +kernel) (bx i) hx2
  have hax := mulSmall (by decide +kernel) (by decide +kernel) ba hx
  have hb := smallPol (by decide +kernel) bbnd
  have he : yp i * yp i - (xp i * (xp i * xp i) + ap * xp i + bp) = 0 := by
    refine vanish (b := 2^660) ?_ (by decide +kernel) ?_
    · exact smallDifference hy2 hx3 hax hb (by decide +kernel)
    · have hh := cp i
      unfold checkPoint xx yy aa bb at hh
      simp only [yp, xp, ap, bp, eval_sub, eval_mul, eval_add, pol_eval]
      rw [sq, pow_succ' _ 2, sq] at hh
      exact sub_eq_zero.mpr hh
  have h := congrArg (Polynomial.eval t) he
  simp only [yp, xp, ap, bp, eval_sub, eval_mul, eval_add, eval_zero, pol_eval] at h
  unfold xx yy aa bb
  rw [sq, pow_succ' _ 2, sq]
  exact sub_eq_zero.mp h
def pArr : Array ℕ := #[43, 53, 53, 59, 61, 61, 67, 79, 79, 89, 97, 107, 109, 109, 113, 113, 131, 131, 137, 139, 139, 151]
def rArr : Array ℕ := #[4, 0, 3, 4, 36, 60, 2, 11, 15, 0, 73, 32, 7, 39, 14, 33, 76, 92, 22, 57, 72, 11]
def M22RowMask : Array ℕ := #[682270, 1636834, 1102097, 3276235, 4020201, 3391812, 3169829, 1255615, 2301446, 2996606, 404928, 2053727, 3838293, 2115143, 1905367, 1557658, 852305, 2676584, 1967641, 1194343, 3935025, 1163578]
def Minv22RowMask : Array ℕ := #[667519, 411092, 3788039, 3459165, 1719702, 2791380, 642572, 1351469, 627020, 946736, 1663723, 559310, 3557797, 742678, 31737, 3427546, 294019, 3737186, 3636540, 2247702, 1834279, 2826882]
def pTable (j : Fin 22) : ℕ := pArr[j.1]'(j.2)
def rTable (j : Fin 22) : ℕ := rArr[j.1]'(j.2)

def M22Bit (j i : Fin 22) : Bool := ((M22RowMask[j.1]'(j.2)) >>> i.1) % 2 == 1
def Minv22Bit (a j : Fin 22) : Bool := ((Minv22RowMask[a.1]'(a.2)) >>> j.1) % 2 == 1
def M22 (j i : Fin 22) : ZMod 2 := if M22Bit j i then 1 else 0
def Minv22 (a j : Fin 22) : ZMod 2 := if Minv22Bit a j then 1 else 0

lemma matrix_inv_cert : ∀ a b : Fin 22,
    ((Finset.univ.filter fun j : Fin 22 => Minv22Bit a j && M22Bit j b).card % 2 =
      if a = b then 1 else 0) := by decide

lemma matrix_inv_zmod2 (a b : Fin 22) :
    (∑ j : Fin 22, Minv22 a j * M22 j b) = if a = b then 1 else 0 := by
  have hsum : (∑ j : Fin 22, Minv22 a j * M22 j b) =
      (((Finset.univ.filter fun j : Fin 22 => Minv22Bit a j && M22Bit j b).card : ℕ) : ZMod 2) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Minv22, M22]
    cases Minv22Bit a j <;> cases M22Bit j b <;> simp
  rw [hsum, ← ZMod.natCast_mod, matrix_inv_cert a b]
  split_ifs <;> simp


def a7 : ℤ := -650391438510201969061238452775830424852888240953962929017455662538736797736914406859780079878760642861656443243148947203984012910783196561937321110394349103668850164575086937259803997325945342503016523817545501051059386528290996591250366856712336071445748584971684839396856206209313211517173150857650292221801212653618415190653852306823111838921717955881351279578963393056920829952
def b7 : ℤ := 6390922213927279041856542080711598832664543046366256249463715644061205054793620119902483601298690780127544136416620695708760508036916361416107582625933850462421163156813962156506900915637826178349102838294174616303809261437243382502668567118227692077052096719293073144098977703540173492353566066264838190471436626447311361626922519483324626422623293060901469236060017787891334989314160028788469740164381331252606078116467473903980061200007588267570032144185642003596232074936806255207223582356712594747770338305015405874901367183158582993939438157348014659365985421623296
def x7Arr : Array ℤ := #[14194440404272358309467973566211825929358226559103967727036754984204565152136707051874551341046886433155667310535765733140113737993253674785655088614823519290964104454678483308809354605494272, 37567721106876966703739108800941265311060131976969670385047356675035703073770826331883203237004078050269391024410416108456714704557055977459762381558425282850889876561128030895208138666934272, 16084047445992772524550237504628705669988239193783426084641571056370087003723236016953451320918486045633715644320521330783554047811718461915007576650756082606736616792829022457169037882294272, 15114209380977449628813229369871766580598494360244030548701937260846867367217340423520111487236519662495959721544191042902368749486457131977822900232323092513107305484816847348490055840694272, 33783201648682362488138804332119601082479411556524551734904090694585782225143418380692347106875426481471798444365649247932823628226066048688681675099370253464895072038761885999882055840694272, 16008412712226371341064273020593389311115271893086904287048979289944087108736846387272532981325374112133601996108712291467083082535924254384744945575459465060828325983777455973498567390134272, 13860401355338233910220724063004486082928644474173257954129909049973296628609933634609269800667866391455793872959034306847396362316135874524415917940248471899054313502956682716085602874294272, 18042503967863096022078017961999312619967717827693399807739486510522553667852663822710511653785045583991858920253000610228477935506747392551532944848544561547151691842245310206264540525494272, 21593047948048103423987984660394932847144621794145295305578580391241843199114143198551628617949150143008903957092472843093153735438136037695215159863391494023628110701057675870733453882294272, 15247794751318722363197050504924148277582724333512629133100733984511428677196511317734411829543647886180419593086139262653338607770209043109685956054765733367405972025934339325589016409014272, 28453244491424647405344269422968639543078189032344440293153268033681611160041449331168278964863758767849525217954569891237349342527646743032629005559984699061551261781299414137103661790134272, 14508843474237275502771791263532681457707441811402079735835676998976404146710447839506569808073870030824221670189579368606880748526901498493051831560879181354760318437705036633556691841974272, -3469554564499577431871334277432425532726842942597364695603798574102048602764395877364378720395819808128968637616246852252932045193588800719355406894657908111838046442995789402572574559305728, -4103663676324430619682210274794962226124080646337846103555903063436023278775975947621367335605591349501097085072070876885363014699505851034384615815604291249019385452819095070436740959305728, 15310722592376929074409195056146534235614962420646606734870079176408405544617726704132858228689863616747259193333990515654460597181327910787399131862212789011016770805661945237712335961849856, 6577424591938574417525942085987100969815351465867838650716293576209728738736696745241450899951507882570045263418475010504308178939896030317438795426616493103302062076836123448335805123133440, 93002023646672370363775005607970467986534776294671630454832584870195265663965180137444812444390565466312065753090590305516439537773956069887987396337997102209606329517138560042387951467888640, 14739487596557364063318577118890475382036187211918621152872893655361235088406910196931767355685300386235895624835590760922585762482407864738746941990324378030706641755716092939525959840694272, 14839304571657598909956971097939513360672710455224116311774998459682328018041097210807813083768512121287448573283206278896723177881807774586057034365451535793983150105413396233384898720694272, 28318287740338947367276814882092612535658208902132405877562433233292153989976588778160998473136759265857161715240879176803328023004708508473396760389997265543894330035187228144422105248694272, 13829303137976460812406501990053864318500641204084670514770894501913306605631701949626845234752385439583253260091818787009292609157030267163122354929601500777410392566398347259522068640694272, 9201564053379662795396557710174270315346127263194393802502426515315793934861826648259302322720013549677551823086590534032185678696263891868857857093889600701154380982855784827143598240694272]
def x7 (i : Fin 22) := x7Arr[i.val]'(i.isLt)
def isPrimeUpTo20 (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n < 400) && (List.range 20).all (fun d => d < 2 || d * d > n || n % d != 0)

lemma prime_of_isPrimeUpTo20 {n : ℕ} (h : isPrimeUpTo20 n = true) : n.Prime := by
  simp only [isPrimeUpTo20, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨h2, h400⟩, hall⟩
  by_contra hnot
  have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnot
  have hmin_le : n.minFac * n.minFac ≤ n := by simpa [sq] using hmin_sq
  have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmin_lt : n.minFac < 20 := by nlinarith
  have htest := hall n.minFac hmin_lt
  have hdvd : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  rcases htest with (h1 | h1) | h1 <;> omega

lemma pTable_prime_bool : ∀ j : Fin 22, isPrimeUpTo20 (pTable j) = true := by decide

lemma pTable_prime (j : Fin 22) : (pTable j).Prime :=
  prime_of_isPrimeUpTo20 (pTable_prime_bool j)
lemma pTable_ne_two : ∀ j : Fin 22, pTable j ≠ 2 := by decide
lemma pTable_lt : ∀ j : Fin 22, (pTable j - 1) / 2 < 2 ^ 10 := by decide


set_option maxRecDepth 10000 in
lemma a7eq : aa 7 = a7 := by decide +kernel
set_option maxRecDepth 10000 in
lemma b7eq : bb 7 = b7 := by decide +kernel
set_option maxRecDepth 10000 in
lemma x7eq : ∀ i, xx 7 i = x7 i := by decide +kernel
set_option maxRecDepth 10000 in
lemma different : a7^3 * bb 8 ^ 2 ≠ aa 8 ^ 3 * b7^2 := by decide +kernel

lemma root7 : ∀ j : Fin 22, (rTable j : ZMod (pTable j))^3 +
    (a7 : ZMod (pTable j)) * (rTable j : ZMod (pTable j)) + (b7 : ZMod (pTable j)) = 0 := by
  decide +kernel
lemma good7 : ∀ j : Fin 22, 4 * (a7 : ZMod (pTable j))^3 + 27 * (b7 : ZMod (pTable j))^2 ≠ 0 := by
  decide +kernel
lemma noroot7 : ∀ x : ZMod 41, x^3 + (a7 : ZMod 41) * x + (b7 : ZMod 41) ≠ 0 := by
  decide +kernel
lemma coeff7 : (a7 : ZMod 41) ≠ 0 := by decide +kernel
lemma delta7 : 4 * (a7 : ZMod 41)^3 + 27 * (b7 : ZMod 41)^2 ≠ 0 := by decide +kernel
set_option maxRecDepth 5000 in
lemma diff7 : ∀ j i : Fin 22, (x7 i : ZMod (pTable j)) - rTable j ≠ 0 := by decide +kernel
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
lemma char7 : ∀ j i : Fin 22,
    (if ((x7 i : ZMod (pTable j)) - rTable j) ^ ((pTable j - 1) / 2) = 1
     then (0 : ZMod 2) else 1) = M22 j i := by decide +kernel

end Family22
