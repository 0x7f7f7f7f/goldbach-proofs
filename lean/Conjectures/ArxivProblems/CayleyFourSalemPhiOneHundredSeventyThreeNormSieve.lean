import Mathlib

open Polynomial

noncomputable def P112 : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => C a + X * P112 l

def N112 : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => N112 l n

noncomputable def M112 : Polynomial ℤ := P112 [-1, 43, 946, -13244, -148995, 1221759, 9366819, -53524680, -314457495, 1362649145, 6540715896, -22595200368, -92263734836, 262596783764, 937845656300, -2250829575120, -7174519270695, 14771069086725, 42671977361650, -76360380541900, -202355008436035, 317986441828055, 780512175396135, -1085929983159840, -2488589544741300, 3085851035479212, 6646448384109072, -7384942649010080, -15033633249770520, 15033633249770520, 29065024282889672, -26252279997448736, -48402641245296107, 39602161018878633, 69886166503903470, -51915437974328292, -87967825456500717, 59437719903041025, 96977332473382725, -59678358445158600, -93993414551124795, 52728013040874885, 80347448443237920, -41107996877935680, -60727722660586800, 28339603908273840, 40661170824914640, -17302625882942400, -24151581961607100, 9364899127970100, 12736262814039336, -4495151581425648, -5964720367660956, 1913212193400684, 2480089880334220, -721480692460864, -914734449370024, 240719591939480, 298824321028320, -70907466006720, -86270750308176, 18385569737808, 21944067106416, -4179822305984, -4898229264825, 828931106355, 954526728530, -142466675900, -161322559475, 21042072975, 23446881315, -2641902120, -2898753715, 277962685, 300500200, -24040016, -25621596, 1663740, 1749060, -88560, -91881, 3403, 3486, -84, -85, 1, 1]

noncomputable def H112 : Polynomial ℤ := P112 [-447232673152232758272805, 19231004945546008605730615, -408658855092852682871775558, 5721223971299937560204857812, -59357698702236852187125401455, 486733129358342187934428291931, -3285448623168809768557390868721, 18773992132393198677470804964120, -92696586153691418470012102855635, 401685206665996146703385779041085, -1546488045664085164808035181175720, 5342413248657748751155030625879760, -16695041402055464847359471647340932, 47516656298157861488638496227047268, -123882711063054424595378927213488100, 297318506551330619028909425312371440, -659675436410764810970392857750248355, 1358155310257456963762573530662276025, -2603131011326792513878265523461887750, 4658234441321628709045317252510746500, -7802542689213728087650908306965013935, 12261138511621572709165713053802164755, -18113045528531868774903887057061338205, 25200758996218252208561929818520122720, -33075996182536456023737555510348976900, 41014235266345205469434568832832731356, -48112852908597260262221261787533867952, 53458725453996955846912513097259853280, -56322585746175364195854386744303220600, 56322585746175364195854386744303220600, -53506456458866595986061416846533896728, 48328412285427893148700634571062874464, -41532229307789595674665018026382117879, 33980914888191487370180469294312641901, -26485124839325718097345959859375752090, 19674664166356247729456998752679130124, -13936220451169008808366095164230693953, 9416365169708789735382496732588306725, -6071077543628035487285301344433210375, 3736047719155714146021723904266591000, -2194928035003982060788508773237186695, 1231301092807111887759407360596470585, -659625585432381368441911943021432160, 337482857663078839667954947592360640, -164906396358095342110945122083516400, 76956318300444492985107723638974320, -34295750546937219699576924622713840, 14593936402952008382798691328814400, -5928786663699253405692204038611500, 2298917277760934994043915851706500, -850599392771545947702599873851704, 300211550389957393306799955477072, -101032733304312584329164904068492, 32406725776854979879166101304988, -9902055098483466056474714348740, 2880597846831553761883553265088, -797308332605162208391703961416, 209817982264516370629395779320, -52454495566129090582180048800, 12446829456369614714415604800, -2800536627683163901639061136, 596835674752149683955865488, -120329773135513900913926608, 22919956787716933507414592, -4118429735292919144475325, 696965032126494009065055, -110880800565572312570150, 16549373218742136204500, -2312044787913551871775, 301571059293071983275, -36619342914008440305, 4126123145240387640, -429804494314220255, 41214129591774545, -3620160029831800, 289612802386544, -20958821383500, 1360962427500, -78517052460, 3975546960, -173930733, 6441879, -196378, 4732, -85, 1]

theorem F112 : ∀ l : List ℤ, ((l.map C).foldr (fun a b => a + X * b) 0) = P112 l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [P112, ih]

theorem C112 : ∀ (l : List ℤ) (n : ℕ), (P112 l).coeff n = N112 l n := by
  intro l
  induction l with
  | nil => intro n; simp [P112, N112]
  | cons a l ih =>
    intro n
    cases n with
    | zero => simp [P112, N112]
    | succ n =>
      show (C a + X * P112 l).coeff (n + 1) = N112 l n
      rw [coeff_add, coeff_X_mul, ih, coeff_C]
      simp

theorem D112 : ∀ l : List ℤ, (P112 l).natDegree ≤ l.length - 1 := by
  intro l
  induction l with
  | nil => simp [P112]
  | cons a l ih =>
    cases l with
    | nil => simp [P112]
    | cons b l =>
      show (C a + X * P112 (b :: l)).natDegree ≤ l.length + 1
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · have hc0 : (C a).natDegree ≤ 0 := by simp
        omega
      · refine le_trans natDegree_mul_le ?_
        have hx : (X : Polynomial ℤ).natDegree ≤ 1 := natDegree_X_le
        simp only [List.length_cons] at ih
        omega

theorem E112 : ∀ l : List ℤ, eval 2 (P112 l) = l.foldr (fun a b => a + 2 * b) 0 := by
  intro l
  induction l with
  | nil => simp [P112]
  | cons a l ih => simp [P112, ih]

theorem HC112_0 : M112.coeff 0 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 0 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_1 : M112.coeff 1 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 1 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_2 : M112.coeff 2 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 2 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_3 : M112.coeff 3 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 3 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_4 : M112.coeff 4 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 4 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_5 : M112.coeff 5 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 5 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_6 : M112.coeff 6 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 6 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_7 : M112.coeff 7 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 7 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_8 : M112.coeff 8 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 8 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_9 : M112.coeff 9 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 9 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_10 : M112.coeff 10 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 10 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_11 : M112.coeff 11 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 11 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_12 : M112.coeff 12 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 12 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_13 : M112.coeff 13 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 13 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_14 : M112.coeff 14 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 14 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_15 : M112.coeff 15 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 15 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_16 : M112.coeff 16 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 16 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_17 : M112.coeff 17 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 17 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_18 : M112.coeff 18 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 18 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_19 : M112.coeff 19 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 19 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_20 : M112.coeff 20 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 20 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_21 : M112.coeff 21 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 21 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_22 : M112.coeff 22 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 22 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_23 : M112.coeff 23 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 23 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_24 : M112.coeff 24 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 24 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_25 : M112.coeff 25 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 25 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_26 : M112.coeff 26 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 26 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_27 : M112.coeff 27 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 27 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_28 : M112.coeff 28 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 28 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_29 : M112.coeff 29 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 29 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_30 : M112.coeff 30 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 30 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_31 : M112.coeff 31 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 31 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_32 : M112.coeff 32 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 32 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_33 : M112.coeff 33 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 33 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_34 : M112.coeff 34 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 34 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_35 : M112.coeff 35 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 35 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_36 : M112.coeff 36 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 36 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_37 : M112.coeff 37 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 37 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_38 : M112.coeff 38 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 38 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_39 : M112.coeff 39 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 39 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_40 : M112.coeff 40 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 40 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_41 : M112.coeff 41 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 41 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_42 : M112.coeff 42 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 42 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_43 : M112.coeff 43 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 43 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_44 : M112.coeff 44 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 44 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_45 : M112.coeff 45 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 45 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_46 : M112.coeff 46 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 46 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_47 : M112.coeff 47 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 47 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_48 : M112.coeff 48 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 48 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_49 : M112.coeff 49 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 49 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_50 : M112.coeff 50 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 50 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_51 : M112.coeff 51 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 51 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_52 : M112.coeff 52 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 52 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_53 : M112.coeff 53 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 53 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_54 : M112.coeff 54 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 54 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_55 : M112.coeff 55 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 55 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_56 : M112.coeff 56 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 56 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_57 : M112.coeff 57 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 57 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_58 : M112.coeff 58 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 58 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_59 : M112.coeff 59 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 59 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_60 : M112.coeff 60 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 60 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_61 : M112.coeff 61 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 61 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_62 : M112.coeff 62 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 62 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_63 : M112.coeff 63 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 63 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_64 : M112.coeff 64 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 64 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_65 : M112.coeff 65 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 65 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_66 : M112.coeff 66 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 66 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_67 : M112.coeff 67 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 67 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_68 : M112.coeff 68 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 68 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_69 : M112.coeff 69 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 69 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_70 : M112.coeff 70 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 70 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_71 : M112.coeff 71 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 71 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_72 : M112.coeff 72 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 72 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_73 : M112.coeff 73 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 73 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_74 : M112.coeff 74 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 74 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_75 : M112.coeff 75 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 75 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_76 : M112.coeff 76 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 76 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_77 : M112.coeff 77 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 77 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_78 : M112.coeff 78 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 78 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_79 : M112.coeff 79 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 79 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_80 : M112.coeff 80 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 80 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_81 : M112.coeff 81 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 81 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_82 : M112.coeff 82 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 82 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_83 : M112.coeff 83 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 83 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_84 : M112.coeff 84 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 84 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_85 : M112.coeff 85 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 85 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HC112_86 : M112.coeff 86 = ((X - C (2 : ℤ)) ^ 86 + C 173 * H112).coeff 86 := by
  simp only [M112, H112, C112, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N112, Nat.choose_eq_factorial_div_factorial]

theorem HD1_112 : M112.natDegree ≤ 86 := by
  have hh := D112 [-1, 43, 946, -13244, -148995, 1221759, 9366819, -53524680, -314457495, 1362649145, 6540715896, -22595200368, -92263734836, 262596783764, 937845656300, -2250829575120, -7174519270695, 14771069086725, 42671977361650, -76360380541900, -202355008436035, 317986441828055, 780512175396135, -1085929983159840, -2488589544741300, 3085851035479212, 6646448384109072, -7384942649010080, -15033633249770520, 15033633249770520, 29065024282889672, -26252279997448736, -48402641245296107, 39602161018878633, 69886166503903470, -51915437974328292, -87967825456500717, 59437719903041025, 96977332473382725, -59678358445158600, -93993414551124795, 52728013040874885, 80347448443237920, -41107996877935680, -60727722660586800, 28339603908273840, 40661170824914640, -17302625882942400, -24151581961607100, 9364899127970100, 12736262814039336, -4495151581425648, -5964720367660956, 1913212193400684, 2480089880334220, -721480692460864, -914734449370024, 240719591939480, 298824321028320, -70907466006720, -86270750308176, 18385569737808, 21944067106416, -4179822305984, -4898229264825, 828931106355, 954526728530, -142466675900, -161322559475, 21042072975, 23446881315, -2641902120, -2898753715, 277962685, 300500200, -24040016, -25621596, 1663740, 1749060, -88560, -91881, 3403, 3486, -84, -85, 1, 1]
  simpa [M112] using hh

theorem HDH112 : H112.natDegree ≤ 85 := by
  have hh := D112 [-447232673152232758272805, 19231004945546008605730615, -408658855092852682871775558, 5721223971299937560204857812, -59357698702236852187125401455, 486733129358342187934428291931, -3285448623168809768557390868721, 18773992132393198677470804964120, -92696586153691418470012102855635, 401685206665996146703385779041085, -1546488045664085164808035181175720, 5342413248657748751155030625879760, -16695041402055464847359471647340932, 47516656298157861488638496227047268, -123882711063054424595378927213488100, 297318506551330619028909425312371440, -659675436410764810970392857750248355, 1358155310257456963762573530662276025, -2603131011326792513878265523461887750, 4658234441321628709045317252510746500, -7802542689213728087650908306965013935, 12261138511621572709165713053802164755, -18113045528531868774903887057061338205, 25200758996218252208561929818520122720, -33075996182536456023737555510348976900, 41014235266345205469434568832832731356, -48112852908597260262221261787533867952, 53458725453996955846912513097259853280, -56322585746175364195854386744303220600, 56322585746175364195854386744303220600, -53506456458866595986061416846533896728, 48328412285427893148700634571062874464, -41532229307789595674665018026382117879, 33980914888191487370180469294312641901, -26485124839325718097345959859375752090, 19674664166356247729456998752679130124, -13936220451169008808366095164230693953, 9416365169708789735382496732588306725, -6071077543628035487285301344433210375, 3736047719155714146021723904266591000, -2194928035003982060788508773237186695, 1231301092807111887759407360596470585, -659625585432381368441911943021432160, 337482857663078839667954947592360640, -164906396358095342110945122083516400, 76956318300444492985107723638974320, -34295750546937219699576924622713840, 14593936402952008382798691328814400, -5928786663699253405692204038611500, 2298917277760934994043915851706500, -850599392771545947702599873851704, 300211550389957393306799955477072, -101032733304312584329164904068492, 32406725776854979879166101304988, -9902055098483466056474714348740, 2880597846831553761883553265088, -797308332605162208391703961416, 209817982264516370629395779320, -52454495566129090582180048800, 12446829456369614714415604800, -2800536627683163901639061136, 596835674752149683955865488, -120329773135513900913926608, 22919956787716933507414592, -4118429735292919144475325, 696965032126494009065055, -110880800565572312570150, 16549373218742136204500, -2312044787913551871775, 301571059293071983275, -36619342914008440305, 4126123145240387640, -429804494314220255, 41214129591774545, -3620160029831800, 289612802386544, -20958821383500, 1360962427500, -78517052460, 3975546960, -173930733, 6441879, -196378, 4732, -85, 1]
  simpa [H112] using hh

theorem HD2_112 : ((X - C (2 : ℤ)) ^ 86 + C (173 : ℤ) * H112).natDegree ≤ 86 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_pow_le ?_
    have hx : (X - C (2 : ℤ)).natDegree ≤ 1 := natDegree_X_sub_C_le 2
    omega
  · refine le_trans (natDegree_C_mul_le (173 : ℤ) _) ?_
    have hh := HDH112
    omega

theorem HDG112 : ∀ n : ℕ, ¬ n < 87 → M112.coeff n = ((X - C (2 : ℤ)) ^ 86 + C (173 : ℤ) * H112).coeff n := by
  intro n hn
  have h1 := HD1_112
  have h2 := HD2_112
  rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem HM112 : M112 = (X - C (2 : ℤ)) ^ 86 + C 173 * H112 := by
  ext n
  by_cases hn : n < 87
  ·
    by_cases h0_87 : n < 43
    ·
      by_cases h0_43 : n < 21
      ·
        by_cases h0_21 : n < 10
        ·
          by_cases h0_10 : n < 5
          ·
            by_cases h0_5 : n < 2
            ·
              by_cases h0_2 : n < 1
              ·
                have hnk : n = 0 := by omega
                subst hnk
                exact HC112_0
              ·
                have hnk : n = 1 := by omega
                subst hnk
                exact HC112_1
            ·
              by_cases h2_5 : n < 3
              ·
                have hnk : n = 2 := by omega
                subst hnk
                exact HC112_2
              ·
                by_cases h3_5 : n < 4
                ·
                  have hnk : n = 3 := by omega
                  subst hnk
                  exact HC112_3
                ·
                  have hnk : n = 4 := by omega
                  subst hnk
                  exact HC112_4
          ·
            by_cases h5_10 : n < 7
            ·
              by_cases h5_7 : n < 6
              ·
                have hnk : n = 5 := by omega
                subst hnk
                exact HC112_5
              ·
                have hnk : n = 6 := by omega
                subst hnk
                exact HC112_6
            ·
              by_cases h7_10 : n < 8
              ·
                have hnk : n = 7 := by omega
                subst hnk
                exact HC112_7
              ·
                by_cases h8_10 : n < 9
                ·
                  have hnk : n = 8 := by omega
                  subst hnk
                  exact HC112_8
                ·
                  have hnk : n = 9 := by omega
                  subst hnk
                  exact HC112_9
        ·
          by_cases h10_21 : n < 15
          ·
            by_cases h10_15 : n < 12
            ·
              by_cases h10_12 : n < 11
              ·
                have hnk : n = 10 := by omega
                subst hnk
                exact HC112_10
              ·
                have hnk : n = 11 := by omega
                subst hnk
                exact HC112_11
            ·
              by_cases h12_15 : n < 13
              ·
                have hnk : n = 12 := by omega
                subst hnk
                exact HC112_12
              ·
                by_cases h13_15 : n < 14
                ·
                  have hnk : n = 13 := by omega
                  subst hnk
                  exact HC112_13
                ·
                  have hnk : n = 14 := by omega
                  subst hnk
                  exact HC112_14
          ·
            by_cases h15_21 : n < 18
            ·
              by_cases h15_18 : n < 16
              ·
                have hnk : n = 15 := by omega
                subst hnk
                exact HC112_15
              ·
                by_cases h16_18 : n < 17
                ·
                  have hnk : n = 16 := by omega
                  subst hnk
                  exact HC112_16
                ·
                  have hnk : n = 17 := by omega
                  subst hnk
                  exact HC112_17
            ·
              by_cases h18_21 : n < 19
              ·
                have hnk : n = 18 := by omega
                subst hnk
                exact HC112_18
              ·
                by_cases h19_21 : n < 20
                ·
                  have hnk : n = 19 := by omega
                  subst hnk
                  exact HC112_19
                ·
                  have hnk : n = 20 := by omega
                  subst hnk
                  exact HC112_20
      ·
        by_cases h21_43 : n < 32
        ·
          by_cases h21_32 : n < 26
          ·
            by_cases h21_26 : n < 23
            ·
              by_cases h21_23 : n < 22
              ·
                have hnk : n = 21 := by omega
                subst hnk
                exact HC112_21
              ·
                have hnk : n = 22 := by omega
                subst hnk
                exact HC112_22
            ·
              by_cases h23_26 : n < 24
              ·
                have hnk : n = 23 := by omega
                subst hnk
                exact HC112_23
              ·
                by_cases h24_26 : n < 25
                ·
                  have hnk : n = 24 := by omega
                  subst hnk
                  exact HC112_24
                ·
                  have hnk : n = 25 := by omega
                  subst hnk
                  exact HC112_25
          ·
            by_cases h26_32 : n < 29
            ·
              by_cases h26_29 : n < 27
              ·
                have hnk : n = 26 := by omega
                subst hnk
                exact HC112_26
              ·
                by_cases h27_29 : n < 28
                ·
                  have hnk : n = 27 := by omega
                  subst hnk
                  exact HC112_27
                ·
                  have hnk : n = 28 := by omega
                  subst hnk
                  exact HC112_28
            ·
              by_cases h29_32 : n < 30
              ·
                have hnk : n = 29 := by omega
                subst hnk
                exact HC112_29
              ·
                by_cases h30_32 : n < 31
                ·
                  have hnk : n = 30 := by omega
                  subst hnk
                  exact HC112_30
                ·
                  have hnk : n = 31 := by omega
                  subst hnk
                  exact HC112_31
        ·
          by_cases h32_43 : n < 37
          ·
            by_cases h32_37 : n < 34
            ·
              by_cases h32_34 : n < 33
              ·
                have hnk : n = 32 := by omega
                subst hnk
                exact HC112_32
              ·
                have hnk : n = 33 := by omega
                subst hnk
                exact HC112_33
            ·
              by_cases h34_37 : n < 35
              ·
                have hnk : n = 34 := by omega
                subst hnk
                exact HC112_34
              ·
                by_cases h35_37 : n < 36
                ·
                  have hnk : n = 35 := by omega
                  subst hnk
                  exact HC112_35
                ·
                  have hnk : n = 36 := by omega
                  subst hnk
                  exact HC112_36
          ·
            by_cases h37_43 : n < 40
            ·
              by_cases h37_40 : n < 38
              ·
                have hnk : n = 37 := by omega
                subst hnk
                exact HC112_37
              ·
                by_cases h38_40 : n < 39
                ·
                  have hnk : n = 38 := by omega
                  subst hnk
                  exact HC112_38
                ·
                  have hnk : n = 39 := by omega
                  subst hnk
                  exact HC112_39
            ·
              by_cases h40_43 : n < 41
              ·
                have hnk : n = 40 := by omega
                subst hnk
                exact HC112_40
              ·
                by_cases h41_43 : n < 42
                ·
                  have hnk : n = 41 := by omega
                  subst hnk
                  exact HC112_41
                ·
                  have hnk : n = 42 := by omega
                  subst hnk
                  exact HC112_42
    ·
      by_cases h43_87 : n < 65
      ·
        by_cases h43_65 : n < 54
        ·
          by_cases h43_54 : n < 48
          ·
            by_cases h43_48 : n < 45
            ·
              by_cases h43_45 : n < 44
              ·
                have hnk : n = 43 := by omega
                subst hnk
                exact HC112_43
              ·
                have hnk : n = 44 := by omega
                subst hnk
                exact HC112_44
            ·
              by_cases h45_48 : n < 46
              ·
                have hnk : n = 45 := by omega
                subst hnk
                exact HC112_45
              ·
                by_cases h46_48 : n < 47
                ·
                  have hnk : n = 46 := by omega
                  subst hnk
                  exact HC112_46
                ·
                  have hnk : n = 47 := by omega
                  subst hnk
                  exact HC112_47
          ·
            by_cases h48_54 : n < 51
            ·
              by_cases h48_51 : n < 49
              ·
                have hnk : n = 48 := by omega
                subst hnk
                exact HC112_48
              ·
                by_cases h49_51 : n < 50
                ·
                  have hnk : n = 49 := by omega
                  subst hnk
                  exact HC112_49
                ·
                  have hnk : n = 50 := by omega
                  subst hnk
                  exact HC112_50
            ·
              by_cases h51_54 : n < 52
              ·
                have hnk : n = 51 := by omega
                subst hnk
                exact HC112_51
              ·
                by_cases h52_54 : n < 53
                ·
                  have hnk : n = 52 := by omega
                  subst hnk
                  exact HC112_52
                ·
                  have hnk : n = 53 := by omega
                  subst hnk
                  exact HC112_53
        ·
          by_cases h54_65 : n < 59
          ·
            by_cases h54_59 : n < 56
            ·
              by_cases h54_56 : n < 55
              ·
                have hnk : n = 54 := by omega
                subst hnk
                exact HC112_54
              ·
                have hnk : n = 55 := by omega
                subst hnk
                exact HC112_55
            ·
              by_cases h56_59 : n < 57
              ·
                have hnk : n = 56 := by omega
                subst hnk
                exact HC112_56
              ·
                by_cases h57_59 : n < 58
                ·
                  have hnk : n = 57 := by omega
                  subst hnk
                  exact HC112_57
                ·
                  have hnk : n = 58 := by omega
                  subst hnk
                  exact HC112_58
          ·
            by_cases h59_65 : n < 62
            ·
              by_cases h59_62 : n < 60
              ·
                have hnk : n = 59 := by omega
                subst hnk
                exact HC112_59
              ·
                by_cases h60_62 : n < 61
                ·
                  have hnk : n = 60 := by omega
                  subst hnk
                  exact HC112_60
                ·
                  have hnk : n = 61 := by omega
                  subst hnk
                  exact HC112_61
            ·
              by_cases h62_65 : n < 63
              ·
                have hnk : n = 62 := by omega
                subst hnk
                exact HC112_62
              ·
                by_cases h63_65 : n < 64
                ·
                  have hnk : n = 63 := by omega
                  subst hnk
                  exact HC112_63
                ·
                  have hnk : n = 64 := by omega
                  subst hnk
                  exact HC112_64
      ·
        by_cases h65_87 : n < 76
        ·
          by_cases h65_76 : n < 70
          ·
            by_cases h65_70 : n < 67
            ·
              by_cases h65_67 : n < 66
              ·
                have hnk : n = 65 := by omega
                subst hnk
                exact HC112_65
              ·
                have hnk : n = 66 := by omega
                subst hnk
                exact HC112_66
            ·
              by_cases h67_70 : n < 68
              ·
                have hnk : n = 67 := by omega
                subst hnk
                exact HC112_67
              ·
                by_cases h68_70 : n < 69
                ·
                  have hnk : n = 68 := by omega
                  subst hnk
                  exact HC112_68
                ·
                  have hnk : n = 69 := by omega
                  subst hnk
                  exact HC112_69
          ·
            by_cases h70_76 : n < 73
            ·
              by_cases h70_73 : n < 71
              ·
                have hnk : n = 70 := by omega
                subst hnk
                exact HC112_70
              ·
                by_cases h71_73 : n < 72
                ·
                  have hnk : n = 71 := by omega
                  subst hnk
                  exact HC112_71
                ·
                  have hnk : n = 72 := by omega
                  subst hnk
                  exact HC112_72
            ·
              by_cases h73_76 : n < 74
              ·
                have hnk : n = 73 := by omega
                subst hnk
                exact HC112_73
              ·
                by_cases h74_76 : n < 75
                ·
                  have hnk : n = 74 := by omega
                  subst hnk
                  exact HC112_74
                ·
                  have hnk : n = 75 := by omega
                  subst hnk
                  exact HC112_75
        ·
          by_cases h76_87 : n < 81
          ·
            by_cases h76_81 : n < 78
            ·
              by_cases h76_78 : n < 77
              ·
                have hnk : n = 76 := by omega
                subst hnk
                exact HC112_76
              ·
                have hnk : n = 77 := by omega
                subst hnk
                exact HC112_77
            ·
              by_cases h78_81 : n < 79
              ·
                have hnk : n = 78 := by omega
                subst hnk
                exact HC112_78
              ·
                by_cases h79_81 : n < 80
                ·
                  have hnk : n = 79 := by omega
                  subst hnk
                  exact HC112_79
                ·
                  have hnk : n = 80 := by omega
                  subst hnk
                  exact HC112_80
          ·
            by_cases h81_87 : n < 84
            ·
              by_cases h81_84 : n < 82
              ·
                have hnk : n = 81 := by omega
                subst hnk
                exact HC112_81
              ·
                by_cases h82_84 : n < 83
                ·
                  have hnk : n = 82 := by omega
                  subst hnk
                  exact HC112_82
                ·
                  have hnk : n = 83 := by omega
                  subst hnk
                  exact HC112_83
            ·
              by_cases h84_87 : n < 85
              ·
                have hnk : n = 84 := by omega
                subst hnk
                exact HC112_84
              ·
                by_cases h85_87 : n < 86
                ·
                  have hnk : n = 85 := by omega
                  subst hnk
                  exact HC112_85
                ·
                  have hnk : n = 86 := by omega
                  subst hnk
                  exact HC112_86
  · exact HDG112 n hn

theorem MM112 : Polynomial.map (Int.castRingHom (ZMod 173)) M112 = (X - C (2 : ZMod 173)) ^ 86 := by
  rw [HM112]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, show Int.castRingHom (ZMod 173) 173 = 0 by decide, show Int.castRingHom (ZMod 173) 2 = 2 by decide]
  have h173p : (173 : Polynomial (ZMod 173)) = 0 := by
    rw [← Polynomial.C_ofNat, show (173 : ZMod 173) = 0 by decide]
    exact Polynomial.C_0
  have h2p : (2 : Polynomial (ZMod 173)) = C 2 := by first | rfl | simp [Polynomial.C_ofNat]
  rw [h173p, h2p]
  simp

theorem G112 : ∀ (u v : Polynomial ℤ), Polynomial.map (Int.castRingHom (ZMod 173)) u = (X - C (2 : ZMod 173)) ^ 86 → (Polynomial.map (Int.castRingHom (ZMod 173)) v).natDegree ≤ 85 → ((Polynomial.resultant u v 86 85 : ℤ) : ZMod 173) = ((eval 2 v : ℤ) : ZMod 173) ^ 86 := by
  intro u v hm hd
  have h1 := Polynomial.resultant_map_map u v 86 85 (Int.castRingHom (ZMod 173))
  rw [hm, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ hd] at h1
  change Int.castRingHom (ZMod 173) (Polynomial.resultant u v 86 85) = ((eval 2 v : ℤ) : ZMod 173) ^ 86
  rw [← h1]
  congr 1
  have h2 : (2 : ZMod 173) = ((2 : ℤ) : ZMod 173) := by decide
  rw [h2, Polynomial.eval_intCast_map]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiOneHundredSeventyThreeNormSieve : ∀ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (([-1, 43, 946, -13244, -148995, 1221759, 9366819, -53524680, -314457495, 1362649145, 6540715896, -22595200368, -92263734836, 262596783764, 937845656300, -2250829575120, -7174519270695, 14771069086725, 42671977361650, -76360380541900, -202355008436035, 317986441828055, 780512175396135, -1085929983159840, -2488589544741300, 3085851035479212, 6646448384109072, -7384942649010080, -15033633249770520, 15033633249770520, 29065024282889672, -26252279997448736, -48402641245296107, 39602161018878633, 69886166503903470, -51915437974328292, -87967825456500717, 59437719903041025, 96977332473382725, -59678358445158600, -93993414551124795, 52728013040874885, 80347448443237920, -41107996877935680, -60727722660586800, 28339603908273840, 40661170824914640, -17302625882942400, -24151581961607100, 9364899127970100, 12736262814039336, -4495151581425648, -5964720367660956, 1913212193400684, 2480089880334220, -721480692460864, -914734449370024, 240719591939480, 298824321028320, -70907466006720, -86270750308176, 18385569737808, 21944067106416, -4179822305984, -4898229264825, 828931106355, 954526728530, -142466675900, -161322559475, 21042072975, 23446881315, -2641902120, -2898753715, 277962685, 300500200, -24040016, -25621596, 1663740, 1749060, -88560, -91881, 3403, 3486, -84, -85, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 86 85 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj].foldr (fun a b => a + 2 * b) 0) = sgn + 173 * wit) → res = 1 := by
  intro A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj sgn res hsgn hres hvals hcong
  obtain ⟨wit, hwit⟩ := hcong
  have hd : (P112 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj]).natDegree ≤ 85 := by
    have hh := D112 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj]
    simpa using hh
  have heval : eval 2 (P112 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj]) = ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj].foldr (fun a b => a + 2 * b) 0) := E112 _
  have hG := G112 _ _ MM112 (le_trans natDegree_map_le hd)
  rw [heval] at hG
  have key : ((res : ℤ) : ZMod 173) = ((([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj].foldr (fun a b => a + 2 * b) 0) : ℤ) : ZMod 173) ^ 86 := by
    rw [hres, F112, F112]
    exact hG
  have hmod : ((res : ℤ) : ZMod 173) = ((1 : ℤ) : ZMod 173) := by
    rw [key, hwit]
    push_cast
    rw [show (173 : ZMod 173) = 0 by decide]
    simp
    rcases hsgn with rfl | rfl <;> decide
  have hdvd : (173 : ℤ) ∣ res - 1 := by
    have hmeq := (ZMod.intCast_eq_intCast_iff res 1 173).mp hmod
    have hd2 := (Int.modEq_iff_dvd).mp hmeq
    have hneg : 1 - res = - (res - 1) := by ring
    rw [hneg] at hd2
    exact dvd_neg.mp hd2
  obtain ⟨w112, hk⟩ := hdvd
  rcases hvals with h | h | h | h | h | h <;> omega
