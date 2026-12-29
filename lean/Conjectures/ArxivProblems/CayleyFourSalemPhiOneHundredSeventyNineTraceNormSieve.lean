import Mathlib

open Polynomial

noncomputable def P113 : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => C a + X * P113 l

def N113 : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => N113 l n

noncomputable def M113 : Polynomial ℤ := P113 [1, 45, -990, -15180, 163185, 1533939, -10737573, -73629072, 377348994, 2054455634, -8217822536, -37353738800, 121399651100, 476260169700, -1292706174900, -4481381406320, 10363194502115, 32308782859535, -64617565719070, -183649923622620, 321387366339585, 841728816603675, -1300853625660225, -3167295784216200, 4355031703297275, 9929472283517787, -12220888964329584, -26252279997448736, 29065024282889672, 59132290782430712, -59132290782430712, -114449595062769120, 103719945525634515, 191724747789809255, -157890968768078210, -279692573246309972, 209769429934732479, 357174975294274221, -244382877832924467, -401038568751465792, 250649105469666120, 397370533061665800, -227068876035237600, -348524321356411200, 182183167981760400, 271250494550621040, -129728497393775280, -187692294101632320, 82115378669464140, 115631859759041340, -46252743903616536, -63484158299081520, 23196134763125940, 31074067324187580, -10358022441395860, -13559593014190944, 4116305022165108, 5271759063474612, -1454278362337824, -1824010149372864, 456002537343216, 560658857389200, -126600387152400, -152724276564800, 31022118677225, 36749279048405, -6681687099710, -7778680504140, 1258315963905, 1440680596355, -205811513765, -231900297200, 28987537150, 32164253550, -3477216600, -3801756816, 350161812, 377447148, -29034396, -30872016, 1929501, 2024785, -98770, -102340, 3655, 3741, -87, -88, 1, 1]

noncomputable def H113 : Polynomial ℤ := P113 [3457933070629553840500347, -153878021643015145902265441, 3385316476146333209849839702, -49087088904121831542822675844, 527686205719309689085343765323, -4485332748614132357225421988927, 31397329240298926500577953922489, -186141309067486492824855013307440, 953974208970868275727381943200630, -4292883940368907240773218723439002, 17171535761475628963092874893756008, -61661423870753394912924414764752144, 200399627579948533467004347985444468, -593491204756001426036897487441522036, 1610904698623432442100150323055559812, -4027261746558581105250375850729105360, 9313042788916718805891494154811056145, -19995650693850602142061148909941546955, 39991301387701204284122297819883093910, -74720589434915408004544294995506983860, 130761031511101964007952516242137221755, -214821694625381798013064840460002427655, 331997164421044596929282026165458297285, -483561087308912782483954283781289816920, 664896495049755075915437140199273498265, -864365443564681598690068195158421481799, 1063834392079608121464699317118057208368, -1241140124092876141708816096283825341792, 1374119423102827156891903535171378056984, -1445194565677111320179415285869478941144, 1445194565677111320179415285869478941144, -1375265796370154320815896145138549031584, 1246334627960452353239405881531810059873, -1076379905965845214161303507990418905731, 886430510795401941074014653639168510602, -696481115624958667986728054873186230876, 522360836718719000990046041154889673157, -374123301974217662871246356915935377633, 255979101350780506175063296837218942591, -167370950883202638652929134891999987136, 104606844302001649158080709307499991960, -62508967936561961082264684231244267560, 35719410249463977761294105274996724320, -19521073043311708776523837404661410240, 10204197272640211405910187734254828080, -5102098636320105702953069609705394480, 2440134130413963597064511552467797360, -1116231570295749305041528992058607040, 488351312004390320955668934025640580, -204310242777346971011227662412059180, 81724097110938788404491064964823672, -31247448895358948508052983113056272, 11417337096381154262557820752847484, -3985296911000968940485313519738028, 1328432303666989646828437839912676, -422683005712223978630484971257632, 128314483876925136369968651988924, -37143666385425697334146144679556, 10246528658048468230109281290912, -2691884647453411157522593918272, 672971161863352789380648479568, -159968554869157626524887447248, 36121931744648496312071359056, -7740413945281821643065982912, 1572271582635370021247777779, -302359919737570919300582825, 54974530861376530781924150, -9435926938893036490084740, 1526399945997402961631355, -232278252651769593320975, 33182607521681370474425, -4439926358536280637520, 554990794817035079690, -64622215834661704230, 6986185495639103160, -698618549587091760, 64346445356705820, -5431842787578012, 417834060582924, -29089713262320, 1818107078895, -101005936917, 4927118874, -207770668, 7420381, -218225, 5075, -88, 1]

theorem F113 : ∀ l : List ℤ, ((l.map C).foldr (fun a b => a + X * b) 0) = P113 l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [P113, ih]

theorem C113 : ∀ (l : List ℤ) (n : ℕ), (P113 l).coeff n = N113 l n := by
  intro l
  induction l with
  | nil => intro n; simp [P113, N113]
  | cons a l ih =>
    intro n
    cases n with
    | zero => simp [P113, N113]
    | succ n =>
      show (C a + X * P113 l).coeff (n + 1) = N113 l n
      rw [coeff_add, coeff_X_mul, ih, coeff_C]
      simp

theorem D113 : ∀ l : List ℤ, (P113 l).natDegree ≤ l.length - 1 := by
  intro l
  induction l with
  | nil => simp [P113]
  | cons a l ih =>
    cases l with
    | nil => simp [P113]
    | cons b l =>
      show (C a + X * P113 (b :: l)).natDegree ≤ l.length + 1
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · have hc0 : (C a).natDegree ≤ 0 := by simp
        omega
      · refine le_trans natDegree_mul_le ?_
        have hx : (X : Polynomial ℤ).natDegree ≤ 1 := natDegree_X_le
        simp only [List.length_cons] at ih
        omega

theorem E113 : ∀ l : List ℤ, eval 2 (P113 l) = l.foldr (fun a b => a + 2 * b) 0 := by
  intro l
  induction l with
  | nil => simp [P113]
  | cons a l ih => simp [P113, ih]

theorem HC113_0 : M113.coeff 0 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 0 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_1 : M113.coeff 1 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 1 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_2 : M113.coeff 2 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 2 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_3 : M113.coeff 3 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 3 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_4 : M113.coeff 4 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 4 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_5 : M113.coeff 5 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 5 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_6 : M113.coeff 6 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 6 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_7 : M113.coeff 7 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 7 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_8 : M113.coeff 8 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 8 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_9 : M113.coeff 9 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 9 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_10 : M113.coeff 10 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 10 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_11 : M113.coeff 11 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 11 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_12 : M113.coeff 12 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 12 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_13 : M113.coeff 13 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 13 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_14 : M113.coeff 14 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 14 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_15 : M113.coeff 15 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 15 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_16 : M113.coeff 16 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 16 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_17 : M113.coeff 17 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 17 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_18 : M113.coeff 18 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 18 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_19 : M113.coeff 19 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 19 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_20 : M113.coeff 20 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 20 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_21 : M113.coeff 21 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 21 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_22 : M113.coeff 22 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 22 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_23 : M113.coeff 23 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 23 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_24 : M113.coeff 24 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 24 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_25 : M113.coeff 25 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 25 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_26 : M113.coeff 26 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 26 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_27 : M113.coeff 27 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 27 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_28 : M113.coeff 28 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 28 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_29 : M113.coeff 29 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 29 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_30 : M113.coeff 30 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 30 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_31 : M113.coeff 31 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 31 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_32 : M113.coeff 32 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 32 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_33 : M113.coeff 33 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 33 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_34 : M113.coeff 34 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 34 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_35 : M113.coeff 35 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 35 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_36 : M113.coeff 36 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 36 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_37 : M113.coeff 37 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 37 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_38 : M113.coeff 38 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 38 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_39 : M113.coeff 39 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 39 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_40 : M113.coeff 40 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 40 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_41 : M113.coeff 41 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 41 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_42 : M113.coeff 42 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 42 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_43 : M113.coeff 43 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 43 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_44 : M113.coeff 44 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 44 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_45 : M113.coeff 45 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 45 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_46 : M113.coeff 46 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 46 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_47 : M113.coeff 47 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 47 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_48 : M113.coeff 48 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 48 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_49 : M113.coeff 49 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 49 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_50 : M113.coeff 50 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 50 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_51 : M113.coeff 51 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 51 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_52 : M113.coeff 52 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 52 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_53 : M113.coeff 53 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 53 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_54 : M113.coeff 54 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 54 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_55 : M113.coeff 55 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 55 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_56 : M113.coeff 56 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 56 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_57 : M113.coeff 57 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 57 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_58 : M113.coeff 58 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 58 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_59 : M113.coeff 59 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 59 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_60 : M113.coeff 60 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 60 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_61 : M113.coeff 61 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 61 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_62 : M113.coeff 62 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 62 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_63 : M113.coeff 63 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 63 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_64 : M113.coeff 64 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 64 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_65 : M113.coeff 65 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 65 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_66 : M113.coeff 66 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 66 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_67 : M113.coeff 67 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 67 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_68 : M113.coeff 68 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 68 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_69 : M113.coeff 69 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 69 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_70 : M113.coeff 70 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 70 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_71 : M113.coeff 71 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 71 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_72 : M113.coeff 72 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 72 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_73 : M113.coeff 73 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 73 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_74 : M113.coeff 74 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 74 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_75 : M113.coeff 75 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 75 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_76 : M113.coeff 76 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 76 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_77 : M113.coeff 77 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 77 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_78 : M113.coeff 78 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 78 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_79 : M113.coeff 79 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 79 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_80 : M113.coeff 80 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 80 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_81 : M113.coeff 81 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 81 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_82 : M113.coeff 82 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 82 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_83 : M113.coeff 83 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 83 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_84 : M113.coeff 84 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 84 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_85 : M113.coeff 85 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 85 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_86 : M113.coeff 86 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 86 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_87 : M113.coeff 87 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 87 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_88 : M113.coeff 88 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 88 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HC113_89 : M113.coeff 89 = ((X - C (2 : ℤ)) ^ 89 + C 179 * H113).coeff 89 := by
  simp only [M113, H113, C113, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N113, Nat.choose_eq_factorial_div_factorial]

theorem HD1_113 : M113.natDegree ≤ 89 := by
  have hh := D113 [1, 45, -990, -15180, 163185, 1533939, -10737573, -73629072, 377348994, 2054455634, -8217822536, -37353738800, 121399651100, 476260169700, -1292706174900, -4481381406320, 10363194502115, 32308782859535, -64617565719070, -183649923622620, 321387366339585, 841728816603675, -1300853625660225, -3167295784216200, 4355031703297275, 9929472283517787, -12220888964329584, -26252279997448736, 29065024282889672, 59132290782430712, -59132290782430712, -114449595062769120, 103719945525634515, 191724747789809255, -157890968768078210, -279692573246309972, 209769429934732479, 357174975294274221, -244382877832924467, -401038568751465792, 250649105469666120, 397370533061665800, -227068876035237600, -348524321356411200, 182183167981760400, 271250494550621040, -129728497393775280, -187692294101632320, 82115378669464140, 115631859759041340, -46252743903616536, -63484158299081520, 23196134763125940, 31074067324187580, -10358022441395860, -13559593014190944, 4116305022165108, 5271759063474612, -1454278362337824, -1824010149372864, 456002537343216, 560658857389200, -126600387152400, -152724276564800, 31022118677225, 36749279048405, -6681687099710, -7778680504140, 1258315963905, 1440680596355, -205811513765, -231900297200, 28987537150, 32164253550, -3477216600, -3801756816, 350161812, 377447148, -29034396, -30872016, 1929501, 2024785, -98770, -102340, 3655, 3741, -87, -88, 1, 1]
  simpa [M113] using hh

theorem HDH113 : H113.natDegree ≤ 88 := by
  have hh := D113 [3457933070629553840500347, -153878021643015145902265441, 3385316476146333209849839702, -49087088904121831542822675844, 527686205719309689085343765323, -4485332748614132357225421988927, 31397329240298926500577953922489, -186141309067486492824855013307440, 953974208970868275727381943200630, -4292883940368907240773218723439002, 17171535761475628963092874893756008, -61661423870753394912924414764752144, 200399627579948533467004347985444468, -593491204756001426036897487441522036, 1610904698623432442100150323055559812, -4027261746558581105250375850729105360, 9313042788916718805891494154811056145, -19995650693850602142061148909941546955, 39991301387701204284122297819883093910, -74720589434915408004544294995506983860, 130761031511101964007952516242137221755, -214821694625381798013064840460002427655, 331997164421044596929282026165458297285, -483561087308912782483954283781289816920, 664896495049755075915437140199273498265, -864365443564681598690068195158421481799, 1063834392079608121464699317118057208368, -1241140124092876141708816096283825341792, 1374119423102827156891903535171378056984, -1445194565677111320179415285869478941144, 1445194565677111320179415285869478941144, -1375265796370154320815896145138549031584, 1246334627960452353239405881531810059873, -1076379905965845214161303507990418905731, 886430510795401941074014653639168510602, -696481115624958667986728054873186230876, 522360836718719000990046041154889673157, -374123301974217662871246356915935377633, 255979101350780506175063296837218942591, -167370950883202638652929134891999987136, 104606844302001649158080709307499991960, -62508967936561961082264684231244267560, 35719410249463977761294105274996724320, -19521073043311708776523837404661410240, 10204197272640211405910187734254828080, -5102098636320105702953069609705394480, 2440134130413963597064511552467797360, -1116231570295749305041528992058607040, 488351312004390320955668934025640580, -204310242777346971011227662412059180, 81724097110938788404491064964823672, -31247448895358948508052983113056272, 11417337096381154262557820752847484, -3985296911000968940485313519738028, 1328432303666989646828437839912676, -422683005712223978630484971257632, 128314483876925136369968651988924, -37143666385425697334146144679556, 10246528658048468230109281290912, -2691884647453411157522593918272, 672971161863352789380648479568, -159968554869157626524887447248, 36121931744648496312071359056, -7740413945281821643065982912, 1572271582635370021247777779, -302359919737570919300582825, 54974530861376530781924150, -9435926938893036490084740, 1526399945997402961631355, -232278252651769593320975, 33182607521681370474425, -4439926358536280637520, 554990794817035079690, -64622215834661704230, 6986185495639103160, -698618549587091760, 64346445356705820, -5431842787578012, 417834060582924, -29089713262320, 1818107078895, -101005936917, 4927118874, -207770668, 7420381, -218225, 5075, -88, 1]
  simpa [H113] using hh

theorem HD2_113 : ((X - C (2 : ℤ)) ^ 89 + C (179 : ℤ) * H113).natDegree ≤ 89 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_pow_le ?_
    have hx : (X - C (2 : ℤ)).natDegree ≤ 1 := natDegree_X_sub_C_le 2
    omega
  · refine le_trans (natDegree_C_mul_le (179 : ℤ) _) ?_
    have hh := HDH113
    omega

theorem HDG113 : ∀ n : ℕ, ¬ n < 90 → M113.coeff n = ((X - C (2 : ℤ)) ^ 89 + C (179 : ℤ) * H113).coeff n := by
  intro n hn
  have h1 := HD1_113
  have h2 := HD2_113
  rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem HM113 : M113 = (X - C (2 : ℤ)) ^ 89 + C 179 * H113 := by
  ext n
  by_cases hn : n < 90
  ·
    by_cases h0_90 : n < 45
    ·
      by_cases h0_45 : n < 22
      ·
        by_cases h0_22 : n < 11
        ·
          by_cases h0_11 : n < 5
          ·
            by_cases h0_5 : n < 2
            ·
              by_cases h0_2 : n < 1
              ·
                have hnk : n = 0 := by omega
                subst hnk
                exact HC113_0
              ·
                have hnk : n = 1 := by omega
                subst hnk
                exact HC113_1
            ·
              by_cases h2_5 : n < 3
              ·
                have hnk : n = 2 := by omega
                subst hnk
                exact HC113_2
              ·
                by_cases h3_5 : n < 4
                ·
                  have hnk : n = 3 := by omega
                  subst hnk
                  exact HC113_3
                ·
                  have hnk : n = 4 := by omega
                  subst hnk
                  exact HC113_4
          ·
            by_cases h5_11 : n < 8
            ·
              by_cases h5_8 : n < 6
              ·
                have hnk : n = 5 := by omega
                subst hnk
                exact HC113_5
              ·
                by_cases h6_8 : n < 7
                ·
                  have hnk : n = 6 := by omega
                  subst hnk
                  exact HC113_6
                ·
                  have hnk : n = 7 := by omega
                  subst hnk
                  exact HC113_7
            ·
              by_cases h8_11 : n < 9
              ·
                have hnk : n = 8 := by omega
                subst hnk
                exact HC113_8
              ·
                by_cases h9_11 : n < 10
                ·
                  have hnk : n = 9 := by omega
                  subst hnk
                  exact HC113_9
                ·
                  have hnk : n = 10 := by omega
                  subst hnk
                  exact HC113_10
        ·
          by_cases h11_22 : n < 16
          ·
            by_cases h11_16 : n < 13
            ·
              by_cases h11_13 : n < 12
              ·
                have hnk : n = 11 := by omega
                subst hnk
                exact HC113_11
              ·
                have hnk : n = 12 := by omega
                subst hnk
                exact HC113_12
            ·
              by_cases h13_16 : n < 14
              ·
                have hnk : n = 13 := by omega
                subst hnk
                exact HC113_13
              ·
                by_cases h14_16 : n < 15
                ·
                  have hnk : n = 14 := by omega
                  subst hnk
                  exact HC113_14
                ·
                  have hnk : n = 15 := by omega
                  subst hnk
                  exact HC113_15
          ·
            by_cases h16_22 : n < 19
            ·
              by_cases h16_19 : n < 17
              ·
                have hnk : n = 16 := by omega
                subst hnk
                exact HC113_16
              ·
                by_cases h17_19 : n < 18
                ·
                  have hnk : n = 17 := by omega
                  subst hnk
                  exact HC113_17
                ·
                  have hnk : n = 18 := by omega
                  subst hnk
                  exact HC113_18
            ·
              by_cases h19_22 : n < 20
              ·
                have hnk : n = 19 := by omega
                subst hnk
                exact HC113_19
              ·
                by_cases h20_22 : n < 21
                ·
                  have hnk : n = 20 := by omega
                  subst hnk
                  exact HC113_20
                ·
                  have hnk : n = 21 := by omega
                  subst hnk
                  exact HC113_21
      ·
        by_cases h22_45 : n < 33
        ·
          by_cases h22_33 : n < 27
          ·
            by_cases h22_27 : n < 24
            ·
              by_cases h22_24 : n < 23
              ·
                have hnk : n = 22 := by omega
                subst hnk
                exact HC113_22
              ·
                have hnk : n = 23 := by omega
                subst hnk
                exact HC113_23
            ·
              by_cases h24_27 : n < 25
              ·
                have hnk : n = 24 := by omega
                subst hnk
                exact HC113_24
              ·
                by_cases h25_27 : n < 26
                ·
                  have hnk : n = 25 := by omega
                  subst hnk
                  exact HC113_25
                ·
                  have hnk : n = 26 := by omega
                  subst hnk
                  exact HC113_26
          ·
            by_cases h27_33 : n < 30
            ·
              by_cases h27_30 : n < 28
              ·
                have hnk : n = 27 := by omega
                subst hnk
                exact HC113_27
              ·
                by_cases h28_30 : n < 29
                ·
                  have hnk : n = 28 := by omega
                  subst hnk
                  exact HC113_28
                ·
                  have hnk : n = 29 := by omega
                  subst hnk
                  exact HC113_29
            ·
              by_cases h30_33 : n < 31
              ·
                have hnk : n = 30 := by omega
                subst hnk
                exact HC113_30
              ·
                by_cases h31_33 : n < 32
                ·
                  have hnk : n = 31 := by omega
                  subst hnk
                  exact HC113_31
                ·
                  have hnk : n = 32 := by omega
                  subst hnk
                  exact HC113_32
        ·
          by_cases h33_45 : n < 39
          ·
            by_cases h33_39 : n < 36
            ·
              by_cases h33_36 : n < 34
              ·
                have hnk : n = 33 := by omega
                subst hnk
                exact HC113_33
              ·
                by_cases h34_36 : n < 35
                ·
                  have hnk : n = 34 := by omega
                  subst hnk
                  exact HC113_34
                ·
                  have hnk : n = 35 := by omega
                  subst hnk
                  exact HC113_35
            ·
              by_cases h36_39 : n < 37
              ·
                have hnk : n = 36 := by omega
                subst hnk
                exact HC113_36
              ·
                by_cases h37_39 : n < 38
                ·
                  have hnk : n = 37 := by omega
                  subst hnk
                  exact HC113_37
                ·
                  have hnk : n = 38 := by omega
                  subst hnk
                  exact HC113_38
          ·
            by_cases h39_45 : n < 42
            ·
              by_cases h39_42 : n < 40
              ·
                have hnk : n = 39 := by omega
                subst hnk
                exact HC113_39
              ·
                by_cases h40_42 : n < 41
                ·
                  have hnk : n = 40 := by omega
                  subst hnk
                  exact HC113_40
                ·
                  have hnk : n = 41 := by omega
                  subst hnk
                  exact HC113_41
            ·
              by_cases h42_45 : n < 43
              ·
                have hnk : n = 42 := by omega
                subst hnk
                exact HC113_42
              ·
                by_cases h43_45 : n < 44
                ·
                  have hnk : n = 43 := by omega
                  subst hnk
                  exact HC113_43
                ·
                  have hnk : n = 44 := by omega
                  subst hnk
                  exact HC113_44
    ·
      by_cases h45_90 : n < 67
      ·
        by_cases h45_67 : n < 56
        ·
          by_cases h45_56 : n < 50
          ·
            by_cases h45_50 : n < 47
            ·
              by_cases h45_47 : n < 46
              ·
                have hnk : n = 45 := by omega
                subst hnk
                exact HC113_45
              ·
                have hnk : n = 46 := by omega
                subst hnk
                exact HC113_46
            ·
              by_cases h47_50 : n < 48
              ·
                have hnk : n = 47 := by omega
                subst hnk
                exact HC113_47
              ·
                by_cases h48_50 : n < 49
                ·
                  have hnk : n = 48 := by omega
                  subst hnk
                  exact HC113_48
                ·
                  have hnk : n = 49 := by omega
                  subst hnk
                  exact HC113_49
          ·
            by_cases h50_56 : n < 53
            ·
              by_cases h50_53 : n < 51
              ·
                have hnk : n = 50 := by omega
                subst hnk
                exact HC113_50
              ·
                by_cases h51_53 : n < 52
                ·
                  have hnk : n = 51 := by omega
                  subst hnk
                  exact HC113_51
                ·
                  have hnk : n = 52 := by omega
                  subst hnk
                  exact HC113_52
            ·
              by_cases h53_56 : n < 54
              ·
                have hnk : n = 53 := by omega
                subst hnk
                exact HC113_53
              ·
                by_cases h54_56 : n < 55
                ·
                  have hnk : n = 54 := by omega
                  subst hnk
                  exact HC113_54
                ·
                  have hnk : n = 55 := by omega
                  subst hnk
                  exact HC113_55
        ·
          by_cases h56_67 : n < 61
          ·
            by_cases h56_61 : n < 58
            ·
              by_cases h56_58 : n < 57
              ·
                have hnk : n = 56 := by omega
                subst hnk
                exact HC113_56
              ·
                have hnk : n = 57 := by omega
                subst hnk
                exact HC113_57
            ·
              by_cases h58_61 : n < 59
              ·
                have hnk : n = 58 := by omega
                subst hnk
                exact HC113_58
              ·
                by_cases h59_61 : n < 60
                ·
                  have hnk : n = 59 := by omega
                  subst hnk
                  exact HC113_59
                ·
                  have hnk : n = 60 := by omega
                  subst hnk
                  exact HC113_60
          ·
            by_cases h61_67 : n < 64
            ·
              by_cases h61_64 : n < 62
              ·
                have hnk : n = 61 := by omega
                subst hnk
                exact HC113_61
              ·
                by_cases h62_64 : n < 63
                ·
                  have hnk : n = 62 := by omega
                  subst hnk
                  exact HC113_62
                ·
                  have hnk : n = 63 := by omega
                  subst hnk
                  exact HC113_63
            ·
              by_cases h64_67 : n < 65
              ·
                have hnk : n = 64 := by omega
                subst hnk
                exact HC113_64
              ·
                by_cases h65_67 : n < 66
                ·
                  have hnk : n = 65 := by omega
                  subst hnk
                  exact HC113_65
                ·
                  have hnk : n = 66 := by omega
                  subst hnk
                  exact HC113_66
      ·
        by_cases h67_90 : n < 78
        ·
          by_cases h67_78 : n < 72
          ·
            by_cases h67_72 : n < 69
            ·
              by_cases h67_69 : n < 68
              ·
                have hnk : n = 67 := by omega
                subst hnk
                exact HC113_67
              ·
                have hnk : n = 68 := by omega
                subst hnk
                exact HC113_68
            ·
              by_cases h69_72 : n < 70
              ·
                have hnk : n = 69 := by omega
                subst hnk
                exact HC113_69
              ·
                by_cases h70_72 : n < 71
                ·
                  have hnk : n = 70 := by omega
                  subst hnk
                  exact HC113_70
                ·
                  have hnk : n = 71 := by omega
                  subst hnk
                  exact HC113_71
          ·
            by_cases h72_78 : n < 75
            ·
              by_cases h72_75 : n < 73
              ·
                have hnk : n = 72 := by omega
                subst hnk
                exact HC113_72
              ·
                by_cases h73_75 : n < 74
                ·
                  have hnk : n = 73 := by omega
                  subst hnk
                  exact HC113_73
                ·
                  have hnk : n = 74 := by omega
                  subst hnk
                  exact HC113_74
            ·
              by_cases h75_78 : n < 76
              ·
                have hnk : n = 75 := by omega
                subst hnk
                exact HC113_75
              ·
                by_cases h76_78 : n < 77
                ·
                  have hnk : n = 76 := by omega
                  subst hnk
                  exact HC113_76
                ·
                  have hnk : n = 77 := by omega
                  subst hnk
                  exact HC113_77
        ·
          by_cases h78_90 : n < 84
          ·
            by_cases h78_84 : n < 81
            ·
              by_cases h78_81 : n < 79
              ·
                have hnk : n = 78 := by omega
                subst hnk
                exact HC113_78
              ·
                by_cases h79_81 : n < 80
                ·
                  have hnk : n = 79 := by omega
                  subst hnk
                  exact HC113_79
                ·
                  have hnk : n = 80 := by omega
                  subst hnk
                  exact HC113_80
            ·
              by_cases h81_84 : n < 82
              ·
                have hnk : n = 81 := by omega
                subst hnk
                exact HC113_81
              ·
                by_cases h82_84 : n < 83
                ·
                  have hnk : n = 82 := by omega
                  subst hnk
                  exact HC113_82
                ·
                  have hnk : n = 83 := by omega
                  subst hnk
                  exact HC113_83
          ·
            by_cases h84_90 : n < 87
            ·
              by_cases h84_87 : n < 85
              ·
                have hnk : n = 84 := by omega
                subst hnk
                exact HC113_84
              ·
                by_cases h85_87 : n < 86
                ·
                  have hnk : n = 85 := by omega
                  subst hnk
                  exact HC113_85
                ·
                  have hnk : n = 86 := by omega
                  subst hnk
                  exact HC113_86
            ·
              by_cases h87_90 : n < 88
              ·
                have hnk : n = 87 := by omega
                subst hnk
                exact HC113_87
              ·
                by_cases h88_90 : n < 89
                ·
                  have hnk : n = 88 := by omega
                  subst hnk
                  exact HC113_88
                ·
                  have hnk : n = 89 := by omega
                  subst hnk
                  exact HC113_89
  · exact HDG113 n hn

theorem MM113 : Polynomial.map (Int.castRingHom (ZMod 179)) M113 = (X - C (2 : ZMod 179)) ^ 89 := by
  rw [HM113]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, show Int.castRingHom (ZMod 179) 179 = 0 by decide, show Int.castRingHom (ZMod 179) 2 = 2 by decide]
  have h179p : (179 : Polynomial (ZMod 179)) = 0 := by
    rw [← Polynomial.C_ofNat, show (179 : ZMod 179) = 0 by decide]
    exact Polynomial.C_0
  have h2p : (2 : Polynomial (ZMod 179)) = C 2 := by first | rfl | simp [Polynomial.C_ofNat]
  rw [h179p, h2p]
  simp

theorem G113 : ∀ (u v : Polynomial ℤ), Polynomial.map (Int.castRingHom (ZMod 179)) u = (X - C (2 : ZMod 179)) ^ 89 → (Polynomial.map (Int.castRingHom (ZMod 179)) v).natDegree ≤ 88 → ((Polynomial.resultant u v 89 88 : ℤ) : ZMod 179) = ((eval 2 v : ℤ) : ZMod 179) ^ 89 := by
  intro u v hm hd
  have h1 := Polynomial.resultant_map_map u v 89 88 (Int.castRingHom (ZMod 179))
  rw [hm, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ hd] at h1
  change Int.castRingHom (ZMod 179) (Polynomial.resultant u v 89 88) = ((eval 2 v : ℤ) : ZMod 179) ^ 89
  rw [← h1]
  congr 1
  have h2 : (2 : ZMod 179) = ((2 : ℤ) : ZMod 179) := by decide
  rw [h2, Polynomial.eval_intCast_map]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiOneHundredSeventyNineTraceNormSieve : ∀ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (([1, 45, -990, -15180, 163185, 1533939, -10737573, -73629072, 377348994, 2054455634, -8217822536, -37353738800, 121399651100, 476260169700, -1292706174900, -4481381406320, 10363194502115, 32308782859535, -64617565719070, -183649923622620, 321387366339585, 841728816603675, -1300853625660225, -3167295784216200, 4355031703297275, 9929472283517787, -12220888964329584, -26252279997448736, 29065024282889672, 59132290782430712, -59132290782430712, -114449595062769120, 103719945525634515, 191724747789809255, -157890968768078210, -279692573246309972, 209769429934732479, 357174975294274221, -244382877832924467, -401038568751465792, 250649105469666120, 397370533061665800, -227068876035237600, -348524321356411200, 182183167981760400, 271250494550621040, -129728497393775280, -187692294101632320, 82115378669464140, 115631859759041340, -46252743903616536, -63484158299081520, 23196134763125940, 31074067324187580, -10358022441395860, -13559593014190944, 4116305022165108, 5271759063474612, -1454278362337824, -1824010149372864, 456002537343216, 560658857389200, -126600387152400, -152724276564800, 31022118677225, 36749279048405, -6681687099710, -7778680504140, 1258315963905, 1440680596355, -205811513765, -231900297200, 28987537150, 32164253550, -3477216600, -3801756816, 350161812, 377447148, -29034396, -30872016, 1929501, 2024785, -98770, -102340, 3655, 3741, -87, -88, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 89 88 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm].foldr (fun a b => a + 2 * b) 0) = sgn + 179 * wit) → res = sgn := by
  intro A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm sgn res hsgn hres hvals hcong
  obtain ⟨wit, hwit⟩ := hcong
  have hd : (P113 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm]).natDegree ≤ 88 := by
    have hh := D113 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm]
    simpa using hh
  have heval : eval 2 (P113 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm]) = ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm].foldr (fun a b => a + 2 * b) 0) := E113 _
  have hG := G113 _ _ MM113 (le_trans natDegree_map_le hd)
  rw [heval] at hG
  have key : ((res : ℤ) : ZMod 179) = ((([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm].foldr (fun a b => a + 2 * b) 0) : ℤ) : ZMod 179) ^ 89 := by
    rw [hres, F113, F113]
    exact hG
  have hmod : ((res : ℤ) : ZMod 179) = ((sgn : ℤ) : ZMod 179) := by
    rw [key, hwit]
    push_cast
    rw [show (179 : ZMod 179) = 0 by decide]
    simp
    rcases hsgn with rfl | rfl <;> decide
  have hdvd : (179 : ℤ) ∣ res - sgn := by
    have hmeq := (ZMod.intCast_eq_intCast_iff res sgn 179).mp hmod
    have hd2 := (Int.modEq_iff_dvd).mp hmeq
    have hneg : sgn - res = - (res - sgn) := by ring
    rw [hneg] at hd2
    exact dvd_neg.mp hd2
  obtain ⟨w113, hk⟩ := hdvd
  rcases hvals with h | h | h | h | h | h <;> rcases hsgn with h2 | h2 <;> omega
