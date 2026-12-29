import Mathlib

open Polynomial

namespace TraceReduction233

noncomputable def poly (a : List ℤ) : ℤ[X] :=
  (a.map C).foldr (fun x y => x + X * y) 0

theorem coeff_poly (a : List ℤ) (i : ℕ) : (poly a).coeff i = a[i]?.getD 0 := by
  induction a generalizing i with
  | nil => simp [poly]
  | cons x xs ih =>
    change (C x + X * poly xs).coeff i = _
    cases i with
    | zero => simp
    | succ k => rw [coeff_add, coeff_C, coeff_X_mul, ih]; simp

theorem degree (a : List ℤ) : (poly a).natDegree ≤ a.length - 1 := by
  induction a with
  | nil => simp [poly]
  | cons x xs ih =>
    change (C x + X * poly xs).natDegree ≤ _
    cases xs with
    | nil => simp [poly]
    | cons y ys =>
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · simp
      · refine (natDegree_mul_le ..).trans ?_
        rw [natDegree_X]
        simp only [List.length_cons] at ih ⊢
        omega

theorem eval_poly (a : List ℤ) :
    eval 2 (poly a) = a.foldr (fun x y => x + 2 * y) 0 := by
  induction a with
  | nil => simp [poly]
  | cons x xs ih =>
    change eval 2 (C x + X * poly xs) = _
    simp [ih]

def binCoeff (n i : ℕ) : ℤ :=
  (-2 : ℤ) ^ (n - i) * ↑(n.descFactorial i / i.factorial)

def checkTrace (a : List ℤ) (n : ℕ) : Bool :=
  (List.range (n+1)).all fun i => decide (a[i]?.getD 0 % 233 = binCoeff n i % 233)

theorem trace_eq (a : List ℤ) (n : ℕ) (h : checkTrace a n = true)
    (hl : a.length ≤ n + 1) :
    (poly a).map (Int.castRingHom (ZMod 233)) = (X - C (2 : ZMod 233)) ^ n := by
  ext i
  rw [coeff_map, coeff_poly, Int.coe_castRingHom, sub_eq_add_neg, ← map_neg, coeff_X_add_C_pow]
  by_cases hi : i ≤ n
  · have hm := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
    have he : Int.ModEq 233 (a[i]?.getD 0) (binCoeff n i) := of_decide_eq_true hm
    change ((a[i]?.getD 0 : ℤ) : ZMod 233) = _
    rw [(ZMod.intCast_eq_intCast_iff _ _ 233).mpr he]
    simp [binCoeff, ← Nat.choose_eq_descFactorial_div_factorial]
  · rw [Nat.choose_eq_zero_of_lt (by omega), List.getElem?_eq_none (by omega)]
    simp

theorem traceCheck : checkTrace [1, -58, -1711, 32509, 487635, -5461512, -55525372, 436270780, 3381098545, -20286591270, -127805525001, 615790256823, 3284214703056, -13136858812224, -60992558771040, 207374699821536, 855420636763836, -2515943049305400, -9364899127970100, 24151581961607100, 82115378669464140, -187692294101632320, -588671286046028640, 1202936975833188960, 3508566179513467800, -6455761770304780752, -17629195603524593592, 29381992672540989320, 75553695443676829680, -114633193086957948480, -278940769844931007968, 386917842042968817504, 894747509724365390478, -1138769557831010496972, -2511991671686052566850, 2942618815403661578310, 6212195276963285554210, -6715886785906254653200, -13608507434599516007800, 13608507434599516007800, 26536589497469056215210, -24594887826922539906780, -46261812817306682205610, 39806676145124354455990, 72375774809317008101800, -57900619847453606481440, -101955439296603089673840, 75924263305981024225200, 129703949814384249718050, -89998659054878867151300, -149397774031098919471158, 96669147902475771422514, 156157854303999323067138, -94283987504301478078272, -148409980330844919197280, 83649261641021681729376, 128461366091569011227256, -67611245311352111172240, -101416867967028166758360, 49848969000742658237160, 73111821201089232081168, -33559524485745877020864, -48174156116635210562208, 20646066907129375955232, 29033531588150684937045, -11613412635260273974818, -16012432572858862601643, 5974788273454799478225, 8083537075850611058775, -2811665069861082107400, -3735497878529723371260, 1210090862058924472380, 1579840847688040283385, -476116419851190222390, -611230538998149609825, 171144550919481890751, 216182590635135019896, -56151322242892212960, -69829208430263393040, 16794366584493727440, 20573099066004816114, -4571799792445514692, -5519611944537877494, 1130522928399324306, 1345860629046814650, -253338471349988640, -297525414027312240, 51297485177122800, 59458448728028700, -9353014406656200, -10704005376506540, 1529143625215220, 1728597141547640, -223044792457760, -249145778809200, 28848458598960, 31853506369685, -3283866636050, -3585446225075, 325949656825, 352025629371, -27883218168, -29796772356, 2025023364, 2141851635, -122391522, -128164707, 5989005, 6210820, -227920, -234136, 6328, 6441, -114, -115, 1, 1] 116 = true := by decide +kernel

theorem norm_reduction (a b : List ℤ) (n m : ℕ)
    (h : checkTrace a n = true) (ha : a.length ≤ n + 1) (hb : b.length ≤ m + 1) :
    (↑(resultant (poly a) (poly b) n m) : ZMod 233) =
      ((b.foldr (fun x y => x + 2 * y) (0 : ℤ) : ℤ) : ZMod 233) ^ n := by
  let : Nontrivial (ZMod 233) := ⟨0, 1, by decide⟩
  let φ := Int.castRingHom (ZMod 233)
  have hd : ((poly b).map φ).natDegree ≤ m :=
    natDegree_map_le.trans ((degree b).trans (by omega))
  change φ (resultant (poly a) (poly b) n m) = φ _ ^ n
  rw [← resultant_map_map, trace_eq a n h ha, ← eval_poly, ← eval_map_apply]
  have hs := resultant_pow_left (X - C (2 : ZMod 233)) ((poly b).map φ) n m (by simp) hd
  simpa only [(monic_X_sub_C (2 : ZMod 233)).natDegree_pow, natDegree_X_sub_C, mul_one, one_mul,
    resultant_X_sub_C_left _ _ _ hd, show φ (2 : ℤ) = 2 by simp [φ]] using hs

theorem select_value (s r w : ℤ) (hs : s = 1 ∨ s = -1)
    (hr : r = 1 ∨ r = -1 ∨ r = 2 ∨ r = -2 ∨ r = 5 ∨ r = -5)
    (h : (r : ZMod 233) = (↑(s + 233 * w) : ZMod 233) ^ 116) : r = 1 := by
  have he : (r : ZMod 233) = 1 := by
    rw [h, Int.cast_add, Int.cast_mul, show ((233 : ℤ) : ZMod 233) = 0 by decide,
      zero_mul, add_zero]
    rcases hs with rfl | rfl <;> decide +kernel
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals exact False.elim ((by decide : ¬ _ = (1 : ZMod 233)) he)

end TraceReduction233

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiTwoHundredThirtyThreeTraceNormSieve : (∀ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs bt bu bv bw bx bz ca cb cc cd ce cf cg ch ci cj ck cl cm cn co sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (([1, -58, -1711, 32509, 487635, -5461512, -55525372, 436270780, 3381098545, -20286591270, -127805525001, 615790256823, 3284214703056, -13136858812224, -60992558771040, 207374699821536, 855420636763836, -2515943049305400, -9364899127970100, 24151581961607100, 82115378669464140, -187692294101632320, -588671286046028640, 1202936975833188960, 3508566179513467800, -6455761770304780752, -17629195603524593592, 29381992672540989320, 75553695443676829680, -114633193086957948480, -278940769844931007968, 386917842042968817504, 894747509724365390478, -1138769557831010496972, -2511991671686052566850, 2942618815403661578310, 6212195276963285554210, -6715886785906254653200, -13608507434599516007800, 13608507434599516007800, 26536589497469056215210, -24594887826922539906780, -46261812817306682205610, 39806676145124354455990, 72375774809317008101800, -57900619847453606481440, -101955439296603089673840, 75924263305981024225200, 129703949814384249718050, -89998659054878867151300, -149397774031098919471158, 96669147902475771422514, 156157854303999323067138, -94283987504301478078272, -148409980330844919197280, 83649261641021681729376, 128461366091569011227256, -67611245311352111172240, -101416867967028166758360, 49848969000742658237160, 73111821201089232081168, -33559524485745877020864, -48174156116635210562208, 20646066907129375955232, 29033531588150684937045, -11613412635260273974818, -16012432572858862601643, 5974788273454799478225, 8083537075850611058775, -2811665069861082107400, -3735497878529723371260, 1210090862058924472380, 1579840847688040283385, -476116419851190222390, -611230538998149609825, 171144550919481890751, 216182590635135019896, -56151322242892212960, -69829208430263393040, 16794366584493727440, 20573099066004816114, -4571799792445514692, -5519611944537877494, 1130522928399324306, 1345860629046814650, -253338471349988640, -297525414027312240, 51297485177122800, 59458448728028700, -9353014406656200, -10704005376506540, 1529143625215220, 1728597141547640, -223044792457760, -249145778809200, 28848458598960, 31853506369685, -3283866636050, -3585446225075, 325949656825, 352025629371, -27883218168, -29796772356, 2025023364, 2141851635, -122391522, -128164707, 5989005, 6210820, -227920, -234136, 6328, 6441, -114, -115, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj, ck, cl, cm, cn, co].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 116 115 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj, ck, cl, cm, cn, co].foldr (fun a b => a + 2 * b) 0) = sgn + 233 * wit) → res = 1) := by
  intro A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs bt bu bv bw bx bz ca cb cc cd ce cf cg ch ci cj ck cl cm cn co sgn res hs hr hv hw
  obtain ⟨witness, hj⟩ := hw
  apply TraceReduction233.select_value sgn res witness hs hv
  rw [hr, ← hj]
  exact TraceReduction233.norm_reduction _ [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj, ck, cl, cm, cn, co] 116 115
    TraceReduction233.traceCheck (by decide +kernel) (Nat.le_refl 116)
