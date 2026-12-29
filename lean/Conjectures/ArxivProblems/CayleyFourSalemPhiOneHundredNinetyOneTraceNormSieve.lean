import Mathlib

open Polynomial

noncomputable def P115 : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => C a + X * P115 l

def N115 : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => N115 l n

noncomputable def M115 : Polynomial ℤ := P115 [-1, -48, 1128, 18424, -211876, -2118760, 15890700, 115775100, -636763050, -3679075400, 15820024220, 76223753060, -266783135710, -1108176102180, 3245372870670, 11899700525790, -29749251314475, -97997533741800, 212327989773900, 636983969321700, -1210269541711230, -3342649210440540, 5621728217559090, 14420954992868970, -21631432489303455, -51915437974328292, 69886166503903470, 157890968768078210, -191724747789809255, -409894288378212890, 450883717216034179, 916312070471295267, -916312070471295267, -1777090076065542336, 1620288010530347424, 3009106305270645216, -2507588587725537680, -4472995859186094240, 3413602103063071920, 5864393356544251760, -4105075349580976232, -6808417652963570336, 4376839919762295216, 7023301266595310928, -4150132566624501912, -6455761770304780752, 3508566179513467800, 5300174441392685400, -2650087220696342700, -3894005712043605600, 1791242627540058576, 2563935525694593648, -1084741953178481928, -1514545368588823824, 588989865562320376, 803167998494073240, -286845713747883300, -382460951663844400, 125288932441604200, 163512674542432600, -49053802362729780, -62724534168736440, 17198662594653540, 21566576904406820, -5391644226101705, -6635869816740560, 1508152231077400, 1823288518168200, -375382930211100, -446107250395800, 82848489359220, 96851050941060, -16141841823510, -18574174153080, 2761025887620, 3129162672636, -411731930610, -459856441980, 53060358690, 58433559570, -5843355957, -6348337336, 541931236, 581106988, -41507642, -43949268, 2555190, 2672670, -121485, -125580, 4186, 4278, -93, -94, 1, 1]

noncomputable def H115 : Polynomial ℤ := P115 [207403566791267899459539137, -9851669422585225224328109008, 231514231430752792771710561688, -3588470587176668287961513705976, 41267411752531685311557407618724, -375533446948038336335172409351576, 2816500852110287522513793070136820, -17904898274129684964551970230449020, 98476940507713267305035836267469610, -475971879120614125307673208661478840, 2046679080218640738822994797244359012, -7907623719026566490907025352270476900, 27676683016592982718174588732946669150, -88352488091431444831095802503898333660, 258746572267763517005351993047130834290, -698615745122961495914450381119074156894, 1746539362807403739786125952797685392235, -4058135578287791042444233832375482273560, 8792627086290213925295839970146878259380, -17816639095903854532836307302341622005220, 33851614282217323612388983874449081809918, -60449311218245220736408899804617873272740, 101664750685230598511233149671402786867790, -161337539130909428072174346095449461386730, 242006308696364142108261519143174192080095, -343648958348837081793731357615936002539804, 462604367008049917799253750636836926495890, -591105580065841561632379791186214470820610, 717771061508521896267889746440403285996455, -829149329673637362930148503503995999165030, 912064262641001099223163353854395599081533, -956196404381694700798477702413741882649443, 956196404381694700798477702413741882649443, -912732931455254032580365093460269834518336, 832197672797437500293862291096128378531424, -725200829152052678827508544808226008000992, 604334024293377232356257120673521673334160, -481833884233908874446205035504410357462880, 367715332704825193656314369200734220169040, -268715050822756872287306610651791634443120, 188100535575929810601114627456254144110184, -126164993374099263208064739209382042768736, 81106067169063812062327332348888456065616, -49983971627446302782597026019199632664912, 29535983234400088007898242647708873847448, -16737057166160049871142383612952435452464, 9096226720739157538664338920082845354600, -4741650099108709780793075516147658605400, 2370825049554354890396537758073829302700, -1137028340092394692333060456292761975200, 523033036442501558473207809894670508592, -230749869018750687561691766692476792432, 97624944584856060122254208985278642952, -39602571859894439483566186116227925744, 15401000167736726465831294600755304456, -5740372789792779864531764443321865112, 2050133139211707094475630158329237540, -701361337098741900744179139373580240, 229756300084070622657575924967207320, -72042229687378076594957799079195480, 21612668906213422978487339723758644, -6200355833749752494230415513887560, 1700097567318480522611565544130460, -445263648583411565309388891759140, 111315912145852891327347222939785, -26544563665549535665687754901808, 6032855378533985378565398841320, -1305617955055862496046599517320, 268803696629148160950770488860, -52592027601355077688795169640, 9767090840251657285061960076, -1719558246523178516042673540, 286593041087196419340445590, -45148218801407765662137480, 6711221713722775976804220, -939571039921170229913340, 123627768410680293409650, -15252776622099592900740, 1759935764088414565470, -189360177148417640850, 18936017714841764085, -1753334973632529736, 149674936773508636, -11721531189841452, 837252227845818, -54175144398892, 3149717697610, -162916417950, 7405291725, -291220020, 9707334, -266662, 5797, -94, 1]

theorem F115 : ∀ l : List ℤ, ((l.map C).foldr (fun a b => a + X * b) 0) = P115 l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [P115, ih]

theorem C115 : ∀ (l : List ℤ) (n : ℕ), (P115 l).coeff n = N115 l n := by
  intro l
  induction l with
  | nil => intro n; simp [P115, N115]
  | cons a l ih =>
    intro n
    cases n with
    | zero => simp [P115, N115]
    | succ n =>
      show (C a + X * P115 l).coeff (n + 1) = N115 l n
      rw [coeff_add, coeff_X_mul, ih, coeff_C]
      simp

theorem D115 : ∀ l : List ℤ, (P115 l).natDegree ≤ l.length - 1 := by
  intro l
  induction l with
  | nil => simp [P115]
  | cons a l ih =>
    cases l with
    | nil => simp [P115]
    | cons b l =>
      show (C a + X * P115 (b :: l)).natDegree ≤ l.length + 1
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · have hc0 : (C a).natDegree ≤ 0 := by simp
        omega
      · refine le_trans natDegree_mul_le ?_
        have hx : (X : Polynomial ℤ).natDegree ≤ 1 := natDegree_X_le
        simp only [List.length_cons] at ih
        omega

theorem E115 : ∀ l : List ℤ, eval 2 (P115 l) = l.foldr (fun a b => a + 2 * b) 0 := by
  intro l
  induction l with
  | nil => simp [P115]
  | cons a l ih => simp [P115, ih]

theorem HC115_0 : M115.coeff 0 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 0 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_1 : M115.coeff 1 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 1 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_2 : M115.coeff 2 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 2 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_3 : M115.coeff 3 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 3 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_4 : M115.coeff 4 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 4 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_5 : M115.coeff 5 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 5 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_6 : M115.coeff 6 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 6 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_7 : M115.coeff 7 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 7 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_8 : M115.coeff 8 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 8 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_9 : M115.coeff 9 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 9 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_10 : M115.coeff 10 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 10 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_11 : M115.coeff 11 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 11 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_12 : M115.coeff 12 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 12 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_13 : M115.coeff 13 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 13 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_14 : M115.coeff 14 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 14 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_15 : M115.coeff 15 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 15 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_16 : M115.coeff 16 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 16 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_17 : M115.coeff 17 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 17 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_18 : M115.coeff 18 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 18 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_19 : M115.coeff 19 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 19 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_20 : M115.coeff 20 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 20 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_21 : M115.coeff 21 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 21 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_22 : M115.coeff 22 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 22 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_23 : M115.coeff 23 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 23 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_24 : M115.coeff 24 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 24 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_25 : M115.coeff 25 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 25 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_26 : M115.coeff 26 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 26 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_27 : M115.coeff 27 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 27 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_28 : M115.coeff 28 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 28 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_29 : M115.coeff 29 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 29 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_30 : M115.coeff 30 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 30 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_31 : M115.coeff 31 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 31 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_32 : M115.coeff 32 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 32 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_33 : M115.coeff 33 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 33 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_34 : M115.coeff 34 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 34 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_35 : M115.coeff 35 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 35 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_36 : M115.coeff 36 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 36 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_37 : M115.coeff 37 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 37 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_38 : M115.coeff 38 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 38 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_39 : M115.coeff 39 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 39 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_40 : M115.coeff 40 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 40 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_41 : M115.coeff 41 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 41 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_42 : M115.coeff 42 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 42 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_43 : M115.coeff 43 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 43 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_44 : M115.coeff 44 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 44 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_45 : M115.coeff 45 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 45 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_46 : M115.coeff 46 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 46 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_47 : M115.coeff 47 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 47 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_48 : M115.coeff 48 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 48 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_49 : M115.coeff 49 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 49 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_50 : M115.coeff 50 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 50 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_51 : M115.coeff 51 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 51 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_52 : M115.coeff 52 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 52 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_53 : M115.coeff 53 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 53 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_54 : M115.coeff 54 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 54 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_55 : M115.coeff 55 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 55 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_56 : M115.coeff 56 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 56 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_57 : M115.coeff 57 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 57 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_58 : M115.coeff 58 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 58 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_59 : M115.coeff 59 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 59 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_60 : M115.coeff 60 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 60 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_61 : M115.coeff 61 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 61 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_62 : M115.coeff 62 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 62 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_63 : M115.coeff 63 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 63 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_64 : M115.coeff 64 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 64 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_65 : M115.coeff 65 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 65 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_66 : M115.coeff 66 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 66 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_67 : M115.coeff 67 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 67 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_68 : M115.coeff 68 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 68 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_69 : M115.coeff 69 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 69 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_70 : M115.coeff 70 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 70 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_71 : M115.coeff 71 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 71 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_72 : M115.coeff 72 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 72 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_73 : M115.coeff 73 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 73 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_74 : M115.coeff 74 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 74 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_75 : M115.coeff 75 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 75 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_76 : M115.coeff 76 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 76 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_77 : M115.coeff 77 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 77 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_78 : M115.coeff 78 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 78 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_79 : M115.coeff 79 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 79 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_80 : M115.coeff 80 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 80 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_81 : M115.coeff 81 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 81 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_82 : M115.coeff 82 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 82 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_83 : M115.coeff 83 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 83 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_84 : M115.coeff 84 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 84 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_85 : M115.coeff 85 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 85 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_86 : M115.coeff 86 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 86 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_87 : M115.coeff 87 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 87 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_88 : M115.coeff 88 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 88 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_89 : M115.coeff 89 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 89 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_90 : M115.coeff 90 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 90 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_91 : M115.coeff 91 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 91 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_92 : M115.coeff 92 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 92 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_93 : M115.coeff 93 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 93 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_94 : M115.coeff 94 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 94 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HC115_95 : M115.coeff 95 = ((X - C (2 : ℤ)) ^ 95 + C 191 * H115).coeff 95 := by
  simp only [M115, H115, C115, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N115, Nat.choose_eq_factorial_div_factorial]

theorem HD1_115 : M115.natDegree ≤ 95 := by
  have hh := D115 [-1, -48, 1128, 18424, -211876, -2118760, 15890700, 115775100, -636763050, -3679075400, 15820024220, 76223753060, -266783135710, -1108176102180, 3245372870670, 11899700525790, -29749251314475, -97997533741800, 212327989773900, 636983969321700, -1210269541711230, -3342649210440540, 5621728217559090, 14420954992868970, -21631432489303455, -51915437974328292, 69886166503903470, 157890968768078210, -191724747789809255, -409894288378212890, 450883717216034179, 916312070471295267, -916312070471295267, -1777090076065542336, 1620288010530347424, 3009106305270645216, -2507588587725537680, -4472995859186094240, 3413602103063071920, 5864393356544251760, -4105075349580976232, -6808417652963570336, 4376839919762295216, 7023301266595310928, -4150132566624501912, -6455761770304780752, 3508566179513467800, 5300174441392685400, -2650087220696342700, -3894005712043605600, 1791242627540058576, 2563935525694593648, -1084741953178481928, -1514545368588823824, 588989865562320376, 803167998494073240, -286845713747883300, -382460951663844400, 125288932441604200, 163512674542432600, -49053802362729780, -62724534168736440, 17198662594653540, 21566576904406820, -5391644226101705, -6635869816740560, 1508152231077400, 1823288518168200, -375382930211100, -446107250395800, 82848489359220, 96851050941060, -16141841823510, -18574174153080, 2761025887620, 3129162672636, -411731930610, -459856441980, 53060358690, 58433559570, -5843355957, -6348337336, 541931236, 581106988, -41507642, -43949268, 2555190, 2672670, -121485, -125580, 4186, 4278, -93, -94, 1, 1]
  simpa [M115] using hh

theorem HDH115 : H115.natDegree ≤ 94 := by
  have hh := D115 [207403566791267899459539137, -9851669422585225224328109008, 231514231430752792771710561688, -3588470587176668287961513705976, 41267411752531685311557407618724, -375533446948038336335172409351576, 2816500852110287522513793070136820, -17904898274129684964551970230449020, 98476940507713267305035836267469610, -475971879120614125307673208661478840, 2046679080218640738822994797244359012, -7907623719026566490907025352270476900, 27676683016592982718174588732946669150, -88352488091431444831095802503898333660, 258746572267763517005351993047130834290, -698615745122961495914450381119074156894, 1746539362807403739786125952797685392235, -4058135578287791042444233832375482273560, 8792627086290213925295839970146878259380, -17816639095903854532836307302341622005220, 33851614282217323612388983874449081809918, -60449311218245220736408899804617873272740, 101664750685230598511233149671402786867790, -161337539130909428072174346095449461386730, 242006308696364142108261519143174192080095, -343648958348837081793731357615936002539804, 462604367008049917799253750636836926495890, -591105580065841561632379791186214470820610, 717771061508521896267889746440403285996455, -829149329673637362930148503503995999165030, 912064262641001099223163353854395599081533, -956196404381694700798477702413741882649443, 956196404381694700798477702413741882649443, -912732931455254032580365093460269834518336, 832197672797437500293862291096128378531424, -725200829152052678827508544808226008000992, 604334024293377232356257120673521673334160, -481833884233908874446205035504410357462880, 367715332704825193656314369200734220169040, -268715050822756872287306610651791634443120, 188100535575929810601114627456254144110184, -126164993374099263208064739209382042768736, 81106067169063812062327332348888456065616, -49983971627446302782597026019199632664912, 29535983234400088007898242647708873847448, -16737057166160049871142383612952435452464, 9096226720739157538664338920082845354600, -4741650099108709780793075516147658605400, 2370825049554354890396537758073829302700, -1137028340092394692333060456292761975200, 523033036442501558473207809894670508592, -230749869018750687561691766692476792432, 97624944584856060122254208985278642952, -39602571859894439483566186116227925744, 15401000167736726465831294600755304456, -5740372789792779864531764443321865112, 2050133139211707094475630158329237540, -701361337098741900744179139373580240, 229756300084070622657575924967207320, -72042229687378076594957799079195480, 21612668906213422978487339723758644, -6200355833749752494230415513887560, 1700097567318480522611565544130460, -445263648583411565309388891759140, 111315912145852891327347222939785, -26544563665549535665687754901808, 6032855378533985378565398841320, -1305617955055862496046599517320, 268803696629148160950770488860, -52592027601355077688795169640, 9767090840251657285061960076, -1719558246523178516042673540, 286593041087196419340445590, -45148218801407765662137480, 6711221713722775976804220, -939571039921170229913340, 123627768410680293409650, -15252776622099592900740, 1759935764088414565470, -189360177148417640850, 18936017714841764085, -1753334973632529736, 149674936773508636, -11721531189841452, 837252227845818, -54175144398892, 3149717697610, -162916417950, 7405291725, -291220020, 9707334, -266662, 5797, -94, 1]
  simpa [H115] using hh

theorem HD2_115 : ((X - C (2 : ℤ)) ^ 95 + C (191 : ℤ) * H115).natDegree ≤ 95 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_pow_le ?_
    have hx : (X - C (2 : ℤ)).natDegree ≤ 1 := natDegree_X_sub_C_le 2
    omega
  · refine le_trans (natDegree_C_mul_le (191 : ℤ) _) ?_
    have hh := HDH115
    omega

theorem HDG115 : ∀ n : ℕ, ¬ n < 96 → M115.coeff n = ((X - C (2 : ℤ)) ^ 95 + C (191 : ℤ) * H115).coeff n := by
  intro n hn
  have h1 := HD1_115
  have h2 := HD2_115
  rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem HM115 : M115 = (X - C (2 : ℤ)) ^ 95 + C 191 * H115 := by
  ext n
  by_cases hn : n < 96
  ·
    by_cases h0_96 : n < 48
    ·
      by_cases h0_48 : n < 24
      ·
        by_cases h0_24 : n < 12
        ·
          by_cases h0_12 : n < 6
          ·
            by_cases h0_6 : n < 3
            ·
              by_cases h0_3 : n < 1
              ·
                have hnk : n = 0 := by omega
                subst hnk
                exact HC115_0
              ·
                by_cases h1_3 : n < 2
                ·
                  have hnk : n = 1 := by omega
                  subst hnk
                  exact HC115_1
                ·
                  have hnk : n = 2 := by omega
                  subst hnk
                  exact HC115_2
            ·
              by_cases h3_6 : n < 4
              ·
                have hnk : n = 3 := by omega
                subst hnk
                exact HC115_3
              ·
                by_cases h4_6 : n < 5
                ·
                  have hnk : n = 4 := by omega
                  subst hnk
                  exact HC115_4
                ·
                  have hnk : n = 5 := by omega
                  subst hnk
                  exact HC115_5
          ·
            by_cases h6_12 : n < 9
            ·
              by_cases h6_9 : n < 7
              ·
                have hnk : n = 6 := by omega
                subst hnk
                exact HC115_6
              ·
                by_cases h7_9 : n < 8
                ·
                  have hnk : n = 7 := by omega
                  subst hnk
                  exact HC115_7
                ·
                  have hnk : n = 8 := by omega
                  subst hnk
                  exact HC115_8
            ·
              by_cases h9_12 : n < 10
              ·
                have hnk : n = 9 := by omega
                subst hnk
                exact HC115_9
              ·
                by_cases h10_12 : n < 11
                ·
                  have hnk : n = 10 := by omega
                  subst hnk
                  exact HC115_10
                ·
                  have hnk : n = 11 := by omega
                  subst hnk
                  exact HC115_11
        ·
          by_cases h12_24 : n < 18
          ·
            by_cases h12_18 : n < 15
            ·
              by_cases h12_15 : n < 13
              ·
                have hnk : n = 12 := by omega
                subst hnk
                exact HC115_12
              ·
                by_cases h13_15 : n < 14
                ·
                  have hnk : n = 13 := by omega
                  subst hnk
                  exact HC115_13
                ·
                  have hnk : n = 14 := by omega
                  subst hnk
                  exact HC115_14
            ·
              by_cases h15_18 : n < 16
              ·
                have hnk : n = 15 := by omega
                subst hnk
                exact HC115_15
              ·
                by_cases h16_18 : n < 17
                ·
                  have hnk : n = 16 := by omega
                  subst hnk
                  exact HC115_16
                ·
                  have hnk : n = 17 := by omega
                  subst hnk
                  exact HC115_17
          ·
            by_cases h18_24 : n < 21
            ·
              by_cases h18_21 : n < 19
              ·
                have hnk : n = 18 := by omega
                subst hnk
                exact HC115_18
              ·
                by_cases h19_21 : n < 20
                ·
                  have hnk : n = 19 := by omega
                  subst hnk
                  exact HC115_19
                ·
                  have hnk : n = 20 := by omega
                  subst hnk
                  exact HC115_20
            ·
              by_cases h21_24 : n < 22
              ·
                have hnk : n = 21 := by omega
                subst hnk
                exact HC115_21
              ·
                by_cases h22_24 : n < 23
                ·
                  have hnk : n = 22 := by omega
                  subst hnk
                  exact HC115_22
                ·
                  have hnk : n = 23 := by omega
                  subst hnk
                  exact HC115_23
      ·
        by_cases h24_48 : n < 36
        ·
          by_cases h24_36 : n < 30
          ·
            by_cases h24_30 : n < 27
            ·
              by_cases h24_27 : n < 25
              ·
                have hnk : n = 24 := by omega
                subst hnk
                exact HC115_24
              ·
                by_cases h25_27 : n < 26
                ·
                  have hnk : n = 25 := by omega
                  subst hnk
                  exact HC115_25
                ·
                  have hnk : n = 26 := by omega
                  subst hnk
                  exact HC115_26
            ·
              by_cases h27_30 : n < 28
              ·
                have hnk : n = 27 := by omega
                subst hnk
                exact HC115_27
              ·
                by_cases h28_30 : n < 29
                ·
                  have hnk : n = 28 := by omega
                  subst hnk
                  exact HC115_28
                ·
                  have hnk : n = 29 := by omega
                  subst hnk
                  exact HC115_29
          ·
            by_cases h30_36 : n < 33
            ·
              by_cases h30_33 : n < 31
              ·
                have hnk : n = 30 := by omega
                subst hnk
                exact HC115_30
              ·
                by_cases h31_33 : n < 32
                ·
                  have hnk : n = 31 := by omega
                  subst hnk
                  exact HC115_31
                ·
                  have hnk : n = 32 := by omega
                  subst hnk
                  exact HC115_32
            ·
              by_cases h33_36 : n < 34
              ·
                have hnk : n = 33 := by omega
                subst hnk
                exact HC115_33
              ·
                by_cases h34_36 : n < 35
                ·
                  have hnk : n = 34 := by omega
                  subst hnk
                  exact HC115_34
                ·
                  have hnk : n = 35 := by omega
                  subst hnk
                  exact HC115_35
        ·
          by_cases h36_48 : n < 42
          ·
            by_cases h36_42 : n < 39
            ·
              by_cases h36_39 : n < 37
              ·
                have hnk : n = 36 := by omega
                subst hnk
                exact HC115_36
              ·
                by_cases h37_39 : n < 38
                ·
                  have hnk : n = 37 := by omega
                  subst hnk
                  exact HC115_37
                ·
                  have hnk : n = 38 := by omega
                  subst hnk
                  exact HC115_38
            ·
              by_cases h39_42 : n < 40
              ·
                have hnk : n = 39 := by omega
                subst hnk
                exact HC115_39
              ·
                by_cases h40_42 : n < 41
                ·
                  have hnk : n = 40 := by omega
                  subst hnk
                  exact HC115_40
                ·
                  have hnk : n = 41 := by omega
                  subst hnk
                  exact HC115_41
          ·
            by_cases h42_48 : n < 45
            ·
              by_cases h42_45 : n < 43
              ·
                have hnk : n = 42 := by omega
                subst hnk
                exact HC115_42
              ·
                by_cases h43_45 : n < 44
                ·
                  have hnk : n = 43 := by omega
                  subst hnk
                  exact HC115_43
                ·
                  have hnk : n = 44 := by omega
                  subst hnk
                  exact HC115_44
            ·
              by_cases h45_48 : n < 46
              ·
                have hnk : n = 45 := by omega
                subst hnk
                exact HC115_45
              ·
                by_cases h46_48 : n < 47
                ·
                  have hnk : n = 46 := by omega
                  subst hnk
                  exact HC115_46
                ·
                  have hnk : n = 47 := by omega
                  subst hnk
                  exact HC115_47
    ·
      by_cases h48_96 : n < 72
      ·
        by_cases h48_72 : n < 60
        ·
          by_cases h48_60 : n < 54
          ·
            by_cases h48_54 : n < 51
            ·
              by_cases h48_51 : n < 49
              ·
                have hnk : n = 48 := by omega
                subst hnk
                exact HC115_48
              ·
                by_cases h49_51 : n < 50
                ·
                  have hnk : n = 49 := by omega
                  subst hnk
                  exact HC115_49
                ·
                  have hnk : n = 50 := by omega
                  subst hnk
                  exact HC115_50
            ·
              by_cases h51_54 : n < 52
              ·
                have hnk : n = 51 := by omega
                subst hnk
                exact HC115_51
              ·
                by_cases h52_54 : n < 53
                ·
                  have hnk : n = 52 := by omega
                  subst hnk
                  exact HC115_52
                ·
                  have hnk : n = 53 := by omega
                  subst hnk
                  exact HC115_53
          ·
            by_cases h54_60 : n < 57
            ·
              by_cases h54_57 : n < 55
              ·
                have hnk : n = 54 := by omega
                subst hnk
                exact HC115_54
              ·
                by_cases h55_57 : n < 56
                ·
                  have hnk : n = 55 := by omega
                  subst hnk
                  exact HC115_55
                ·
                  have hnk : n = 56 := by omega
                  subst hnk
                  exact HC115_56
            ·
              by_cases h57_60 : n < 58
              ·
                have hnk : n = 57 := by omega
                subst hnk
                exact HC115_57
              ·
                by_cases h58_60 : n < 59
                ·
                  have hnk : n = 58 := by omega
                  subst hnk
                  exact HC115_58
                ·
                  have hnk : n = 59 := by omega
                  subst hnk
                  exact HC115_59
        ·
          by_cases h60_72 : n < 66
          ·
            by_cases h60_66 : n < 63
            ·
              by_cases h60_63 : n < 61
              ·
                have hnk : n = 60 := by omega
                subst hnk
                exact HC115_60
              ·
                by_cases h61_63 : n < 62
                ·
                  have hnk : n = 61 := by omega
                  subst hnk
                  exact HC115_61
                ·
                  have hnk : n = 62 := by omega
                  subst hnk
                  exact HC115_62
            ·
              by_cases h63_66 : n < 64
              ·
                have hnk : n = 63 := by omega
                subst hnk
                exact HC115_63
              ·
                by_cases h64_66 : n < 65
                ·
                  have hnk : n = 64 := by omega
                  subst hnk
                  exact HC115_64
                ·
                  have hnk : n = 65 := by omega
                  subst hnk
                  exact HC115_65
          ·
            by_cases h66_72 : n < 69
            ·
              by_cases h66_69 : n < 67
              ·
                have hnk : n = 66 := by omega
                subst hnk
                exact HC115_66
              ·
                by_cases h67_69 : n < 68
                ·
                  have hnk : n = 67 := by omega
                  subst hnk
                  exact HC115_67
                ·
                  have hnk : n = 68 := by omega
                  subst hnk
                  exact HC115_68
            ·
              by_cases h69_72 : n < 70
              ·
                have hnk : n = 69 := by omega
                subst hnk
                exact HC115_69
              ·
                by_cases h70_72 : n < 71
                ·
                  have hnk : n = 70 := by omega
                  subst hnk
                  exact HC115_70
                ·
                  have hnk : n = 71 := by omega
                  subst hnk
                  exact HC115_71
      ·
        by_cases h72_96 : n < 84
        ·
          by_cases h72_84 : n < 78
          ·
            by_cases h72_78 : n < 75
            ·
              by_cases h72_75 : n < 73
              ·
                have hnk : n = 72 := by omega
                subst hnk
                exact HC115_72
              ·
                by_cases h73_75 : n < 74
                ·
                  have hnk : n = 73 := by omega
                  subst hnk
                  exact HC115_73
                ·
                  have hnk : n = 74 := by omega
                  subst hnk
                  exact HC115_74
            ·
              by_cases h75_78 : n < 76
              ·
                have hnk : n = 75 := by omega
                subst hnk
                exact HC115_75
              ·
                by_cases h76_78 : n < 77
                ·
                  have hnk : n = 76 := by omega
                  subst hnk
                  exact HC115_76
                ·
                  have hnk : n = 77 := by omega
                  subst hnk
                  exact HC115_77
          ·
            by_cases h78_84 : n < 81
            ·
              by_cases h78_81 : n < 79
              ·
                have hnk : n = 78 := by omega
                subst hnk
                exact HC115_78
              ·
                by_cases h79_81 : n < 80
                ·
                  have hnk : n = 79 := by omega
                  subst hnk
                  exact HC115_79
                ·
                  have hnk : n = 80 := by omega
                  subst hnk
                  exact HC115_80
            ·
              by_cases h81_84 : n < 82
              ·
                have hnk : n = 81 := by omega
                subst hnk
                exact HC115_81
              ·
                by_cases h82_84 : n < 83
                ·
                  have hnk : n = 82 := by omega
                  subst hnk
                  exact HC115_82
                ·
                  have hnk : n = 83 := by omega
                  subst hnk
                  exact HC115_83
        ·
          by_cases h84_96 : n < 90
          ·
            by_cases h84_90 : n < 87
            ·
              by_cases h84_87 : n < 85
              ·
                have hnk : n = 84 := by omega
                subst hnk
                exact HC115_84
              ·
                by_cases h85_87 : n < 86
                ·
                  have hnk : n = 85 := by omega
                  subst hnk
                  exact HC115_85
                ·
                  have hnk : n = 86 := by omega
                  subst hnk
                  exact HC115_86
            ·
              by_cases h87_90 : n < 88
              ·
                have hnk : n = 87 := by omega
                subst hnk
                exact HC115_87
              ·
                by_cases h88_90 : n < 89
                ·
                  have hnk : n = 88 := by omega
                  subst hnk
                  exact HC115_88
                ·
                  have hnk : n = 89 := by omega
                  subst hnk
                  exact HC115_89
          ·
            by_cases h90_96 : n < 93
            ·
              by_cases h90_93 : n < 91
              ·
                have hnk : n = 90 := by omega
                subst hnk
                exact HC115_90
              ·
                by_cases h91_93 : n < 92
                ·
                  have hnk : n = 91 := by omega
                  subst hnk
                  exact HC115_91
                ·
                  have hnk : n = 92 := by omega
                  subst hnk
                  exact HC115_92
            ·
              by_cases h93_96 : n < 94
              ·
                have hnk : n = 93 := by omega
                subst hnk
                exact HC115_93
              ·
                by_cases h94_96 : n < 95
                ·
                  have hnk : n = 94 := by omega
                  subst hnk
                  exact HC115_94
                ·
                  have hnk : n = 95 := by omega
                  subst hnk
                  exact HC115_95
  · exact HDG115 n hn

theorem MM115 : Polynomial.map (Int.castRingHom (ZMod 191)) M115 = (X - C (2 : ZMod 191)) ^ 95 := by
  rw [HM115]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, show Int.castRingHom (ZMod 191) 191 = 0 by decide, show Int.castRingHom (ZMod 191) 2 = 2 by decide]
  have h191p : (191 : Polynomial (ZMod 191)) = 0 := by
    rw [← Polynomial.C_ofNat, show (191 : ZMod 191) = 0 by decide]
    exact Polynomial.C_0
  have h2p : (2 : Polynomial (ZMod 191)) = C 2 := by first | rfl | simp [Polynomial.C_ofNat]
  rw [h191p, h2p]
  simp

theorem G115 : ∀ (u v : Polynomial ℤ), Polynomial.map (Int.castRingHom (ZMod 191)) u = (X - C (2 : ZMod 191)) ^ 95 → (Polynomial.map (Int.castRingHom (ZMod 191)) v).natDegree ≤ 94 → ((Polynomial.resultant u v 95 94 : ℤ) : ZMod 191) = ((eval 2 v : ℤ) : ZMod 191) ^ 95 := by
  intro u v hm hd
  have h1 := Polynomial.resultant_map_map u v 95 94 (Int.castRingHom (ZMod 191))
  rw [hm, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ hd] at h1
  change Int.castRingHom (ZMod 191) (Polynomial.resultant u v 95 94) = ((eval 2 v : ℤ) : ZMod 191) ^ 95
  rw [← h1]
  congr 1
  have h2 : (2 : ZMod 191) = ((2 : ℤ) : ZMod 191) := by decide
  rw [h2, Polynomial.eval_intCast_map]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiOneHundredNinetyOneTraceNormSieve : ∀ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (([-1, -48, 1128, 18424, -211876, -2118760, 15890700, 115775100, -636763050, -3679075400, 15820024220, 76223753060, -266783135710, -1108176102180, 3245372870670, 11899700525790, -29749251314475, -97997533741800, 212327989773900, 636983969321700, -1210269541711230, -3342649210440540, 5621728217559090, 14420954992868970, -21631432489303455, -51915437974328292, 69886166503903470, 157890968768078210, -191724747789809255, -409894288378212890, 450883717216034179, 916312070471295267, -916312070471295267, -1777090076065542336, 1620288010530347424, 3009106305270645216, -2507588587725537680, -4472995859186094240, 3413602103063071920, 5864393356544251760, -4105075349580976232, -6808417652963570336, 4376839919762295216, 7023301266595310928, -4150132566624501912, -6455761770304780752, 3508566179513467800, 5300174441392685400, -2650087220696342700, -3894005712043605600, 1791242627540058576, 2563935525694593648, -1084741953178481928, -1514545368588823824, 588989865562320376, 803167998494073240, -286845713747883300, -382460951663844400, 125288932441604200, 163512674542432600, -49053802362729780, -62724534168736440, 17198662594653540, 21566576904406820, -5391644226101705, -6635869816740560, 1508152231077400, 1823288518168200, -375382930211100, -446107250395800, 82848489359220, 96851050941060, -16141841823510, -18574174153080, 2761025887620, 3129162672636, -411731930610, -459856441980, 53060358690, 58433559570, -5843355957, -6348337336, 541931236, 581106988, -41507642, -43949268, 2555190, 2672670, -121485, -125580, 4186, 4278, -93, -94, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 95 94 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs].foldr (fun a b => a + 2 * b) 0) = sgn + 191 * wit) → res = sgn := by
  intro A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs sgn res hsgn hres hvals hcong
  obtain ⟨wit, hwit⟩ := hcong
  have hd : (P115 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs]).natDegree ≤ 94 := by
    have hh := D115 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs]
    simpa using hh
  have heval : eval 2 (P115 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs]) = ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs].foldr (fun a b => a + 2 * b) 0) := E115 _
  have hG := G115 _ _ MM115 (le_trans natDegree_map_le hd)
  rw [heval] at hG
  have key : ((res : ℤ) : ZMod 191) = ((([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs].foldr (fun a b => a + 2 * b) 0) : ℤ) : ZMod 191) ^ 95 := by
    rw [hres, F115, F115]
    exact hG
  have hmod : ((res : ℤ) : ZMod 191) = ((sgn : ℤ) : ZMod 191) := by
    rw [key, hwit]
    push_cast
    rw [show (191 : ZMod 191) = 0 by decide]
    simp
    rcases hsgn with rfl | rfl <;> decide
  have hdvd : (191 : ℤ) ∣ res - sgn := by
    have hmeq := (ZMod.intCast_eq_intCast_iff res sgn 191).mp hmod
    have hd2 := (Int.modEq_iff_dvd).mp hmeq
    have hneg : sgn - res = - (res - sgn) := by ring
    rw [hneg] at hd2
    exact dvd_neg.mp hd2
  obtain ⟨w115, hk⟩ := hdvd
  rcases hvals with h | h | h | h | h | h <;> rcases hsgn with h2 | h2 <;> omega
