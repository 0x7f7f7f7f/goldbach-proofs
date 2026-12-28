import Mathlib


open Polynomial
namespace TraceNorm
noncomputable section
def build : List ℤ → Polynomial ℤ
| [] => 0
| a :: t => build t * X + C a
lemma nth (l : List ℤ) (n : ℕ) : (build l).coeff n = l[n]?.getD 0 := by
  induction l generalizing n with
  | nil => simp [build]
  | cons a t ih =>
    cases n with
    | zero => simp [build]
    | succ j => simp only [build, coeff_add, coeff_mul_X, coeff_C, ih, List.getElem?_cons_succ, Nat.succ_ne_zero, ite_false, add_zero]
def exactc (n i : ℕ) : ℕ := n.factorial / (i.factorial * (n-i).factorial)
lemma ch (n i : ℕ) (h : i ≤ n) : exactc n i = n.choose i := by
  exact (Nat.choose_eq_factorial_div_factorial h).symm
def coeffs : List ℤ := [1,33,-528,-5984,46376,324632,-1623160,-8347680,30260340,124403620,-348330136,-1203322288,2707475148,8122425444,-15084504396,-40225345056,62852101650,151584480450,-202112640600,-446775310800,513791607420,1052049481860,-1052049481860,-2012616400080,1761039350070,3169870830126,-2438362177020,-4154246671960,2818953098830,4568648125690,-2741188875414,-4244421484512,2254848913647,3348108992991,-1575580702584,-2250829575120,937845656300,1292706174900,-476260169700,-635013559600,206379406870,266783135710,-76223753060,-95722852680,23930713170,29248649430,-6358402050,-7575968400,1420494075,1652411475,-264385836,-300674088,40475358,45057474,-5006386,-5461512,487635,521855,-35990,-37820,1891,1953,-63,-64,1,1]
set_option maxHeartbeats 1200000 in
lemma checked : ∀ i : Fin 66,
    (coeffs[i.val]?.getD 0) ≡ (-2:ℤ)^(65-i.val) * exactc 65 i.val [ZMOD 131] := by
  decide +kernel
def fz := Int.castRingHom (ZMod 131)
lemma shape : (build coeffs).map fz = (X-C (2:ZMod 131))^65 := by
  rw [sub_eq_add_neg, ← map_neg]
  ext i
  rw [coeff_map, nth, coeff_X_add_C_pow]
  by_cases hi : i ≤ 65
  · have hh := checked ⟨i, by omega⟩
    change (coeffs[i]?.getD 0) ≡ (-2:ℤ)^(65-i) * exactc 65 i [ZMOD 131] at hh
    rw [ch 65 i hi] at hh
    simpa [fz] using (ZMod.intCast_eq_intCast_iff _ _ 131).mpr hh
  · have hc : coeffs.length = 66 := by decide
    simp [List.getElem?_eq_none (show coeffs.length ≤ i by omega), Nat.choose_eq_zero_of_lt (by omega : 65 < i)]
end
end TraceNorm

open TraceNorm
noncomputable def foldPoly (l : List ℤ) := (l.map C).foldr (fun a b => a + X*b) 0
lemma fold_def (l : List ℤ) : foldPoly l = build l := by
  induction l with
  | nil => simp [foldPoly,build]
  | cons a t ih =>
    change C a + X*foldPoly t = build t * X + C a
    rw [ih]; ring
lemma app (l r : List ℤ) : build (l ++ r) = build l + X^l.length * build r := by
  induction l with
  | nil => simp [build]
  | cons a t ih =>
    rw [List.cons_append,build,build,ih,List.length_cons,pow_succ]; ring
lemma ev (l : List ℤ) : eval 2 (foldPoly l) = l.foldr (fun a b => a+2*b) 0 := by
  induction l with
  | nil => simp [foldPoly]
  | cons a t ih =>
    change eval 2 (C a + X*foldPoly t) = a + 2*t.foldr (fun a b => a+2*b) 0
    rw [eval_add,eval_mul,eval_C,eval_X,ih]
lemma deg (l : List ℤ) {n : ℕ} (h : l.length ≤ n+1) : (foldPoly l).natDegree ≤ n := by
  rw [fold_def]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro m hm
  rw [nth,List.getElem?_eq_none (by omega)]
  rfl

set_option maxHeartbeats 1200000 in
lemma salem_transfer (g : Polynomial ℤ) (sgn res : ℤ)
    (hs : sgn = 1 ∨ sgn = -1)
    (he : res = resultant ((([1, 33, -528, -5984, 46376, 324632, -1623160, -8347680, 30260340, 124403620, -348330136, -1203322288, 2707475148, 8122425444, -15084504396, -40225345056, 62852101650, 151584480450, -202112640600, -446775310800, 513791607420, 1052049481860].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) + Polynomial.X ^ 22 * (([-1052049481860, -2012616400080, 1761039350070, 3169870830126, -2438362177020, -4154246671960, 2818953098830, 4568648125690, -2741188875414, -4244421484512, 2254848913647, 3348108992991, -1575580702584, -2250829575120, 937845656300, 1292706174900, -476260169700, -635013559600, 206379406870, 266783135710, -76223753060, -95722852680].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) + Polynomial.X ^ 44 * (([23930713170, 29248649430, -6358402050, -7575968400, 1420494075, 1652411475, -264385836, -300674088, 40475358, 45057474, -5006386, -5461512, 487635, 521855, -35990, -37820, 1891, 1953, -63, -64, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0)) g 65 64)
    (hr : res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5))
    (hg : g.natDegree ≤ 64) (hv : ∃ wit : ℤ, eval 2 g = sgn + 131 * wit) : res = sgn := by
  have eq : ((([1, 33, -528, -5984, 46376, 324632, -1623160, -8347680, 30260340, 124403620, -348330136, -1203322288, 2707475148, 8122425444, -15084504396, -40225345056, 62852101650, 151584480450, -202112640600, -446775310800, 513791607420, 1052049481860].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) + Polynomial.X ^ 22 * (([-1052049481860, -2012616400080, 1761039350070, 3169870830126, -2438362177020, -4154246671960, 2818953098830, 4568648125690, -2741188875414, -4244421484512, 2254848913647, 3348108992991, -1575580702584, -2250829575120, 937845656300, 1292706174900, -476260169700, -635013559600, 206379406870, 266783135710, -76223753060, -95722852680].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) + Polynomial.X ^ 44 * (([23930713170, 29248649430, -6358402050, -7575968400, 1420494075, 1652411475, -264385836, -300674088, 40475358, 45057474, -5006386, -5461512, 487635, 521855, -35990, -37820, 1891, 1953, -63, -64, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0)) = build TraceNorm.coeffs := by
    change foldPoly ([1,33,-528,-5984,46376,324632,-1623160,-8347680,30260340,124403620,-348330136,-1203322288,2707475148,8122425444,-15084504396,-40225345056,62852101650,151584480450,-202112640600,-446775310800,513791607420,1052049481860] : List ℤ) + Polynomial.X ^ 22 * foldPoly ([-1052049481860,-2012616400080,1761039350070,3169870830126,-2438362177020,-4154246671960,2818953098830,4568648125690,-2741188875414,-4244421484512,2254848913647,3348108992991,-1575580702584,-2250829575120,937845656300,1292706174900,-476260169700,-635013559600,206379406870,266783135710,-76223753060,-95722852680] : List ℤ) + Polynomial.X ^ 44 * foldPoly ([23930713170,29248649430,-6358402050,-7575968400,1420494075,1652411475,-264385836,-300674088,40475358,45057474,-5006386,-5461512,487635,521855,-35990,-37820,1891,1953,-63,-64,1,1] : List ℤ) = build (([1,33,-528,-5984,46376,324632,-1623160,-8347680,30260340,124403620,-348330136,-1203322288,2707475148,8122425444,-15084504396,-40225345056,62852101650,151584480450,-202112640600,-446775310800,513791607420,1052049481860] : List ℤ) ++ ([-1052049481860,-2012616400080,1761039350070,3169870830126,-2438362177020,-4154246671960,2818953098830,4568648125690,-2741188875414,-4244421484512,2254848913647,3348108992991,-1575580702584,-2250829575120,937845656300,1292706174900,-476260169700,-635013559600,206379406870,266783135710,-76223753060,-95722852680] : List ℤ) ++ ([23930713170,29248649430,-6358402050,-7575968400,1420494075,1652411475,-264385836,-300674088,40475358,45057474,-5006386,-5461512,487635,521855,-35990,-37820,1891,1953,-63,-64,1,1] : List ℤ))
    simp only [fold_def,app]
    rfl
  rw [eq] at he
  have hz := congrArg fz he
  change fz res = fz (resultant (build TraceNorm.coeffs) g 65 64) at hz
  rw [← resultant_map_map, shape, resultant_X_sub_C_pow_left _ _ _ _ (natDegree_map_le.trans hg)] at hz
  have hv' : eval (2:ZMod 131) (g.map fz) = fz sgn := by
    obtain ⟨w, hw⟩ := hv
    have ut : fz 2 = 2 := by simp
    have uz : fz 131 = 0 := by change ((131:ℤ):ZMod 131) = 0; decide
    rw [← ut, eval_map, eval₂_at_apply, hw, map_add, map_mul, uz, zero_mul, add_zero]
  have hp : (fz sgn)^65 = fz sgn := by
    rcases hs with h|h <;> rw [h] <;> norm_num
  rw [hv',hp] at hz
  have hc := (ZMod.intCast_eq_intCast_iff res sgn 131).mp hz
  have hd := Int.modEq_iff_dvd.mp hc
  norm_num at hd
  omega

set_option maxHeartbeats 1200000 in

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiOneHundredThirtyOneTraceNormSieve : (∀ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant ((([1, 33, -528, -5984, 46376, 324632, -1623160, -8347680, 30260340, 124403620, -348330136, -1203322288, 2707475148, 8122425444, -15084504396, -40225345056, 62852101650, 151584480450, -202112640600, -446775310800, 513791607420, 1052049481860].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) + Polynomial.X ^ 22 * (([-1052049481860, -2012616400080, 1761039350070, 3169870830126, -2438362177020, -4154246671960, 2818953098830, 4568648125690, -2741188875414, -4244421484512, 2254848913647, 3348108992991, -1575580702584, -2250829575120, 937845656300, 1292706174900, -476260169700, -635013559600, 206379406870, 266783135710, -76223753060, -95722852680].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) + Polynomial.X ^ 44 * (([23930713170, 29248649430, -6358402050, -7575968400, 1420494075, 1652411475, -264385836, -300674088, 40475358, 45057474, -5006386, -5461512, 487635, 521855, -35990, -37820, 1891, 1953, -63, -64, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0)) ((([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) + Polynomial.X ^ 22 * (([W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) + Polynomial.X ^ 44 * (([s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0)) 65 64 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V].foldr (fun a b => a + 2 * b) 0) + 2 ^ 22 * ([W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r].foldr (fun a b => a + 2 * b) 0) + 2 ^ 44 * ([s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an].foldr (fun a b => a + 2 * b) 0) = sgn + 131 * wit) → res = sgn) := by
  intro A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an sgn res hs he hr hv
  refine salem_transfer (foldPoly ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V] : List ℤ) + Polynomial.X ^ 22 * foldPoly ([W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r] : List ℤ) + Polynomial.X ^ 44 * foldPoly ([s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an] : List ℤ)) sgn res hs he hr ?_ ?_
  · exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le (deg _ (by norm_num)) (le_trans (Polynomial.natDegree_mul_le) (by rw [Polynomial.natDegree_X_pow];exact Nat.add_le_add_left (deg _ (n:=42) (by norm_num)) _)))) (le_trans (Polynomial.natDegree_mul_le) (by rw [Polynomial.natDegree_X_pow];exact Nat.add_le_add_left (deg _ (n:=20) (by norm_num)) _)))
  · simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,ev] using hv

