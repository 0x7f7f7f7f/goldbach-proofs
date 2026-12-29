import Mathlib

open Polynomial

noncomputable def P117 : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => C a + X * P117 l

def N117 : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => N117 l n

noncomputable def M117 : Polynomial ℤ := P117 [-1, 49, 1225, -19600, -249900, 2349060, 20358520, -133784560, -886322710, 4431613550, 23930713170, -95722852680, -438729741450, 1451182990950, 5804731963800, -16253249498640, -57902201338905, 139646485582065, 449972009097765, -947309492837400, -2794563003870330, 5189902721473470, 14154280149473100, -23385332420868600, -59437719903041025, 87967825456500717, 209769429934732479, -279692573246309972, -629308289804197437, 759510004936100355, 1620288010530347424, -1777090076065542336, -3609714217008132870, 3609714217008132870, 7007092303604022630, -6406484391866534976, -11923179284862717872, 9989690752182277136, 17876288714431443296, -13750991318793417920, -23720460024918645912, 16777886359088798328, 27963143931814663880, -18208558839321176480, -29381992672540989320, 17629195603524593592, 27593523553342842144, -15264502391210933952, -23214764053299962052, 11844267374132633700, 17529515713716297876, -8249183865278257824, -11897861344151333400, 5163222847461899400, 7266758081613043600, -2906703232645217440, -3996716944887173980, 1472474663905800940, 1980224548011249540, -671262558647881200, -883829035553043580, 275291011073898820, 355214207837288800, -101489773667796800, -128447994798305325, 33594090947249085, 41738112995067045, -9967310565986160, -12165982014365460, 2644778698775100, 3173734438530120, -625806790696080, -738799683460650, 131567066917650, 152902266958350, -24464362713336, -28005257316582, 4000751045226, 4513667845896, -571350360240, -635627275767, 70625252863, 77515521435, -7471375560, -8093990190, 666563898, 713068356, -49177128, -51971283, 2919735, 3049501, -134044, -138415, 4465, 4560, -96, -97, 1, 1]

noncomputable def H117 : Polynomial ℤ := P117 [-1608693655111966245554191885, 78825989100486346032155402365, -1911530235686793891279768507339, 30584483770988702260476296117424, -363190744780490839343156016396860, 3413993000936613889825666554130484, -26458445757258757646148915794315496, 173869786404843264531835732362644688, -988884410177546067024815727820903198, 4944422050887730335124078639104515990, -22002678126450399991302149943793515478, 88010712505801599965208599775174061912, -319038832833530799873881174188994426626, 1055282293218601876505914653086673872686, -3203535532985041410821526625389860578120, 8969899492358115950300274551091609618736, -23265676808303863246091337117401776495429, 56111338184732846652337930694910166841917, -126250510915648904967760344059668806350367, 265790549296102957826863882230881697579720, -524936334859803341708056167429674090040882, 974881764739634777457818596655109024361638, -1706043088294360860551182544028488458053924, 2818679885008074465258475507525328756784744, -4404187320325116351966367980995520607910925, 6518197234081172200910224611873370499708169, -9150546117075491743585507626515158096580685, 12200728156100655658114010168686877462107580, -15468780340770474137965977183151087018856217, 18669217652654020511338248324492691229654055, -21469600300552123588038985560508094831833824, 23547303555444264580429855130879845944591936, -24651083409605714482637504617906871161768782, 24651083409605714482637504617906871161768782, -23563535612123109431932908772856358948629970, 21543803988226842909195802306611528181604544, -18850828489698487545546327107264037045939184, 15793937383260894970592868657437436443894992, -12676712899722560436923223396236748301254176, 9751317615171200336094787227874421770195520, -7191596741188760247869905752444777540436920, 5086739158401806028981152849290208504211480, -3451715857486939805380067805138756257753048, 2247628930456611966293997640555469191095008, -1404768081535382478933748732262609600356840, 842860848921229487360249239357565760214104, -485561141226360465544491218008210671377760, 268608290891178129875675992940712286294080, -142698154535938381496453030254986643874292, 72805180885682847702271954211727879527700, -35674538633984595374113139121072919642236, 16788018180698633117229712527563726890464, -7586892831661882274132737865186158097208, 3292425191098552685000999450929842193128, -1371843829624396952083701963601809599920, 548737531849758780833480785440723839968, -210676016692318103355737325689140806572, 77617479834011932815271646306525560316, -27433764424090424529522974343996915276, 9299581160708618484584059099659971280, -3022363877230301007495413062044889676, 941392027334028182662505707850047604, -280899233962572925469656614349821472, 80256923989306550134187604099948992, -21945252653326009803109811852859465, 5739527617023725640813335407670937, -1434881904255931409948833162923423, 342658365195446306853452695623504, -78105950890138496488414295075844, 16979554541334455758350933712140, -3517193440704994388195702706264, 693531100984083400489293491376, -130037081434515641937623020578, 23157288474639771851905469418, -3911704134229690302233579850, 625872661476750448357372776, -94704415881350557740672942, 13529202268764365391524706, -1821238766949023541480600, 230536552778357410314000, -27376215642433513414539, 3041801738048168157171, -315308716748464837921, 30391201614309863896, -2713500144179281750, 223464717755940850, -16889775175352716, 1164812081058808, -72800755345591, 4089930075595, -204496487559, 8988856596, -341968099, 11031229, -293360, 6176, -97, 1]

theorem F117 : ∀ l : List ℤ, ((l.map C).foldr (fun a b => a + X * b) 0) = P117 l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [P117, ih]

theorem C117 : ∀ (l : List ℤ) (n : ℕ), (P117 l).coeff n = N117 l n := by
  intro l
  induction l with
  | nil => intro n; simp [P117, N117]
  | cons a l ih =>
    intro n
    cases n with
    | zero => simp [P117, N117]
    | succ n =>
      show (C a + X * P117 l).coeff (n + 1) = N117 l n
      rw [coeff_add, coeff_X_mul, ih, coeff_C]
      simp

theorem D117 : ∀ l : List ℤ, (P117 l).natDegree ≤ l.length - 1 := by
  intro l
  induction l with
  | nil => simp [P117]
  | cons a l ih =>
    cases l with
    | nil => simp [P117]
    | cons b l =>
      show (C a + X * P117 (b :: l)).natDegree ≤ l.length + 1
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · have hc0 : (C a).natDegree ≤ 0 := by simp
        omega
      · refine le_trans natDegree_mul_le ?_
        have hx : (X : Polynomial ℤ).natDegree ≤ 1 := natDegree_X_le
        simp only [List.length_cons] at ih
        omega

theorem E117 : ∀ l : List ℤ, eval 2 (P117 l) = l.foldr (fun a b => a + 2 * b) 0 := by
  intro l
  induction l with
  | nil => simp [P117]
  | cons a l ih => simp [P117, ih]

theorem HC117_0 : M117.coeff 0 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 0 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_1 : M117.coeff 1 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 1 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_2 : M117.coeff 2 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 2 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_3 : M117.coeff 3 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 3 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_4 : M117.coeff 4 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 4 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_5 : M117.coeff 5 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 5 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_6 : M117.coeff 6 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 6 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_7 : M117.coeff 7 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 7 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_8 : M117.coeff 8 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 8 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_9 : M117.coeff 9 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 9 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_10 : M117.coeff 10 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 10 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_11 : M117.coeff 11 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 11 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_12 : M117.coeff 12 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 12 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_13 : M117.coeff 13 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 13 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_14 : M117.coeff 14 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 14 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_15 : M117.coeff 15 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 15 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_16 : M117.coeff 16 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 16 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_17 : M117.coeff 17 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 17 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_18 : M117.coeff 18 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 18 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_19 : M117.coeff 19 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 19 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_20 : M117.coeff 20 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 20 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_21 : M117.coeff 21 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 21 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_22 : M117.coeff 22 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 22 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_23 : M117.coeff 23 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 23 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_24 : M117.coeff 24 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 24 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_25 : M117.coeff 25 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 25 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_26 : M117.coeff 26 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 26 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_27 : M117.coeff 27 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 27 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_28 : M117.coeff 28 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 28 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_29 : M117.coeff 29 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 29 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_30 : M117.coeff 30 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 30 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_31 : M117.coeff 31 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 31 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_32 : M117.coeff 32 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 32 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_33 : M117.coeff 33 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 33 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_34 : M117.coeff 34 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 34 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_35 : M117.coeff 35 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 35 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_36 : M117.coeff 36 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 36 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_37 : M117.coeff 37 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 37 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_38 : M117.coeff 38 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 38 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_39 : M117.coeff 39 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 39 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_40 : M117.coeff 40 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 40 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_41 : M117.coeff 41 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 41 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_42 : M117.coeff 42 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 42 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_43 : M117.coeff 43 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 43 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_44 : M117.coeff 44 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 44 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_45 : M117.coeff 45 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 45 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_46 : M117.coeff 46 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 46 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_47 : M117.coeff 47 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 47 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_48 : M117.coeff 48 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 48 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_49 : M117.coeff 49 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 49 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_50 : M117.coeff 50 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 50 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_51 : M117.coeff 51 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 51 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_52 : M117.coeff 52 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 52 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_53 : M117.coeff 53 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 53 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_54 : M117.coeff 54 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 54 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_55 : M117.coeff 55 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 55 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_56 : M117.coeff 56 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 56 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_57 : M117.coeff 57 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 57 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_58 : M117.coeff 58 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 58 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_59 : M117.coeff 59 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 59 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_60 : M117.coeff 60 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 60 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_61 : M117.coeff 61 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 61 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_62 : M117.coeff 62 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 62 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_63 : M117.coeff 63 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 63 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_64 : M117.coeff 64 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 64 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_65 : M117.coeff 65 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 65 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_66 : M117.coeff 66 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 66 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_67 : M117.coeff 67 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 67 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_68 : M117.coeff 68 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 68 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_69 : M117.coeff 69 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 69 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_70 : M117.coeff 70 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 70 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_71 : M117.coeff 71 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 71 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_72 : M117.coeff 72 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 72 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_73 : M117.coeff 73 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 73 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_74 : M117.coeff 74 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 74 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_75 : M117.coeff 75 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 75 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_76 : M117.coeff 76 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 76 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_77 : M117.coeff 77 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 77 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_78 : M117.coeff 78 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 78 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_79 : M117.coeff 79 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 79 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_80 : M117.coeff 80 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 80 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_81 : M117.coeff 81 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 81 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_82 : M117.coeff 82 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 82 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_83 : M117.coeff 83 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 83 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_84 : M117.coeff 84 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 84 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_85 : M117.coeff 85 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 85 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_86 : M117.coeff 86 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 86 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_87 : M117.coeff 87 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 87 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_88 : M117.coeff 88 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 88 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_89 : M117.coeff 89 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 89 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_90 : M117.coeff 90 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 90 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_91 : M117.coeff 91 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 91 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_92 : M117.coeff 92 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 92 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_93 : M117.coeff 93 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 93 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_94 : M117.coeff 94 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 94 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_95 : M117.coeff 95 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 95 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_96 : M117.coeff 96 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 96 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_97 : M117.coeff 97 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 97 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HC117_98 : M117.coeff 98 = ((X - C (2 : ℤ)) ^ 98 + C 197 * H117).coeff 98 := by
  simp only [M117, H117, C117, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N117, Nat.choose_eq_factorial_div_factorial]

theorem HD1_117 : M117.natDegree ≤ 98 := by
  have hh := D117 [-1, 49, 1225, -19600, -249900, 2349060, 20358520, -133784560, -886322710, 4431613550, 23930713170, -95722852680, -438729741450, 1451182990950, 5804731963800, -16253249498640, -57902201338905, 139646485582065, 449972009097765, -947309492837400, -2794563003870330, 5189902721473470, 14154280149473100, -23385332420868600, -59437719903041025, 87967825456500717, 209769429934732479, -279692573246309972, -629308289804197437, 759510004936100355, 1620288010530347424, -1777090076065542336, -3609714217008132870, 3609714217008132870, 7007092303604022630, -6406484391866534976, -11923179284862717872, 9989690752182277136, 17876288714431443296, -13750991318793417920, -23720460024918645912, 16777886359088798328, 27963143931814663880, -18208558839321176480, -29381992672540989320, 17629195603524593592, 27593523553342842144, -15264502391210933952, -23214764053299962052, 11844267374132633700, 17529515713716297876, -8249183865278257824, -11897861344151333400, 5163222847461899400, 7266758081613043600, -2906703232645217440, -3996716944887173980, 1472474663905800940, 1980224548011249540, -671262558647881200, -883829035553043580, 275291011073898820, 355214207837288800, -101489773667796800, -128447994798305325, 33594090947249085, 41738112995067045, -9967310565986160, -12165982014365460, 2644778698775100, 3173734438530120, -625806790696080, -738799683460650, 131567066917650, 152902266958350, -24464362713336, -28005257316582, 4000751045226, 4513667845896, -571350360240, -635627275767, 70625252863, 77515521435, -7471375560, -8093990190, 666563898, 713068356, -49177128, -51971283, 2919735, 3049501, -134044, -138415, 4465, 4560, -96, -97, 1, 1]
  simpa [M117] using hh

theorem HDH117 : H117.natDegree ≤ 97 := by
  have hh := D117 [-1608693655111966245554191885, 78825989100486346032155402365, -1911530235686793891279768507339, 30584483770988702260476296117424, -363190744780490839343156016396860, 3413993000936613889825666554130484, -26458445757258757646148915794315496, 173869786404843264531835732362644688, -988884410177546067024815727820903198, 4944422050887730335124078639104515990, -22002678126450399991302149943793515478, 88010712505801599965208599775174061912, -319038832833530799873881174188994426626, 1055282293218601876505914653086673872686, -3203535532985041410821526625389860578120, 8969899492358115950300274551091609618736, -23265676808303863246091337117401776495429, 56111338184732846652337930694910166841917, -126250510915648904967760344059668806350367, 265790549296102957826863882230881697579720, -524936334859803341708056167429674090040882, 974881764739634777457818596655109024361638, -1706043088294360860551182544028488458053924, 2818679885008074465258475507525328756784744, -4404187320325116351966367980995520607910925, 6518197234081172200910224611873370499708169, -9150546117075491743585507626515158096580685, 12200728156100655658114010168686877462107580, -15468780340770474137965977183151087018856217, 18669217652654020511338248324492691229654055, -21469600300552123588038985560508094831833824, 23547303555444264580429855130879845944591936, -24651083409605714482637504617906871161768782, 24651083409605714482637504617906871161768782, -23563535612123109431932908772856358948629970, 21543803988226842909195802306611528181604544, -18850828489698487545546327107264037045939184, 15793937383260894970592868657437436443894992, -12676712899722560436923223396236748301254176, 9751317615171200336094787227874421770195520, -7191596741188760247869905752444777540436920, 5086739158401806028981152849290208504211480, -3451715857486939805380067805138756257753048, 2247628930456611966293997640555469191095008, -1404768081535382478933748732262609600356840, 842860848921229487360249239357565760214104, -485561141226360465544491218008210671377760, 268608290891178129875675992940712286294080, -142698154535938381496453030254986643874292, 72805180885682847702271954211727879527700, -35674538633984595374113139121072919642236, 16788018180698633117229712527563726890464, -7586892831661882274132737865186158097208, 3292425191098552685000999450929842193128, -1371843829624396952083701963601809599920, 548737531849758780833480785440723839968, -210676016692318103355737325689140806572, 77617479834011932815271646306525560316, -27433764424090424529522974343996915276, 9299581160708618484584059099659971280, -3022363877230301007495413062044889676, 941392027334028182662505707850047604, -280899233962572925469656614349821472, 80256923989306550134187604099948992, -21945252653326009803109811852859465, 5739527617023725640813335407670937, -1434881904255931409948833162923423, 342658365195446306853452695623504, -78105950890138496488414295075844, 16979554541334455758350933712140, -3517193440704994388195702706264, 693531100984083400489293491376, -130037081434515641937623020578, 23157288474639771851905469418, -3911704134229690302233579850, 625872661476750448357372776, -94704415881350557740672942, 13529202268764365391524706, -1821238766949023541480600, 230536552778357410314000, -27376215642433513414539, 3041801738048168157171, -315308716748464837921, 30391201614309863896, -2713500144179281750, 223464717755940850, -16889775175352716, 1164812081058808, -72800755345591, 4089930075595, -204496487559, 8988856596, -341968099, 11031229, -293360, 6176, -97, 1]
  simpa [H117] using hh

theorem HD2_117 : ((X - C (2 : ℤ)) ^ 98 + C (197 : ℤ) * H117).natDegree ≤ 98 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_pow_le ?_
    have hx : (X - C (2 : ℤ)).natDegree ≤ 1 := natDegree_X_sub_C_le 2
    omega
  · refine le_trans (natDegree_C_mul_le (197 : ℤ) _) ?_
    have hh := HDH117
    omega

theorem HDG117 : ∀ n : ℕ, ¬ n < 99 → M117.coeff n = ((X - C (2 : ℤ)) ^ 98 + C (197 : ℤ) * H117).coeff n := by
  intro n hn
  have h1 := HD1_117
  have h2 := HD2_117
  rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem HM117 : M117 = (X - C (2 : ℤ)) ^ 98 + C 197 * H117 := by
  ext n
  by_cases hn : n < 99
  ·
    by_cases h0_99 : n < 49
    ·
      by_cases h0_49 : n < 24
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
                exact HC117_0
              ·
                by_cases h1_3 : n < 2
                ·
                  have hnk : n = 1 := by omega
                  subst hnk
                  exact HC117_1
                ·
                  have hnk : n = 2 := by omega
                  subst hnk
                  exact HC117_2
            ·
              by_cases h3_6 : n < 4
              ·
                have hnk : n = 3 := by omega
                subst hnk
                exact HC117_3
              ·
                by_cases h4_6 : n < 5
                ·
                  have hnk : n = 4 := by omega
                  subst hnk
                  exact HC117_4
                ·
                  have hnk : n = 5 := by omega
                  subst hnk
                  exact HC117_5
          ·
            by_cases h6_12 : n < 9
            ·
              by_cases h6_9 : n < 7
              ·
                have hnk : n = 6 := by omega
                subst hnk
                exact HC117_6
              ·
                by_cases h7_9 : n < 8
                ·
                  have hnk : n = 7 := by omega
                  subst hnk
                  exact HC117_7
                ·
                  have hnk : n = 8 := by omega
                  subst hnk
                  exact HC117_8
            ·
              by_cases h9_12 : n < 10
              ·
                have hnk : n = 9 := by omega
                subst hnk
                exact HC117_9
              ·
                by_cases h10_12 : n < 11
                ·
                  have hnk : n = 10 := by omega
                  subst hnk
                  exact HC117_10
                ·
                  have hnk : n = 11 := by omega
                  subst hnk
                  exact HC117_11
        ·
          by_cases h12_24 : n < 18
          ·
            by_cases h12_18 : n < 15
            ·
              by_cases h12_15 : n < 13
              ·
                have hnk : n = 12 := by omega
                subst hnk
                exact HC117_12
              ·
                by_cases h13_15 : n < 14
                ·
                  have hnk : n = 13 := by omega
                  subst hnk
                  exact HC117_13
                ·
                  have hnk : n = 14 := by omega
                  subst hnk
                  exact HC117_14
            ·
              by_cases h15_18 : n < 16
              ·
                have hnk : n = 15 := by omega
                subst hnk
                exact HC117_15
              ·
                by_cases h16_18 : n < 17
                ·
                  have hnk : n = 16 := by omega
                  subst hnk
                  exact HC117_16
                ·
                  have hnk : n = 17 := by omega
                  subst hnk
                  exact HC117_17
          ·
            by_cases h18_24 : n < 21
            ·
              by_cases h18_21 : n < 19
              ·
                have hnk : n = 18 := by omega
                subst hnk
                exact HC117_18
              ·
                by_cases h19_21 : n < 20
                ·
                  have hnk : n = 19 := by omega
                  subst hnk
                  exact HC117_19
                ·
                  have hnk : n = 20 := by omega
                  subst hnk
                  exact HC117_20
            ·
              by_cases h21_24 : n < 22
              ·
                have hnk : n = 21 := by omega
                subst hnk
                exact HC117_21
              ·
                by_cases h22_24 : n < 23
                ·
                  have hnk : n = 22 := by omega
                  subst hnk
                  exact HC117_22
                ·
                  have hnk : n = 23 := by omega
                  subst hnk
                  exact HC117_23
      ·
        by_cases h24_49 : n < 36
        ·
          by_cases h24_36 : n < 30
          ·
            by_cases h24_30 : n < 27
            ·
              by_cases h24_27 : n < 25
              ·
                have hnk : n = 24 := by omega
                subst hnk
                exact HC117_24
              ·
                by_cases h25_27 : n < 26
                ·
                  have hnk : n = 25 := by omega
                  subst hnk
                  exact HC117_25
                ·
                  have hnk : n = 26 := by omega
                  subst hnk
                  exact HC117_26
            ·
              by_cases h27_30 : n < 28
              ·
                have hnk : n = 27 := by omega
                subst hnk
                exact HC117_27
              ·
                by_cases h28_30 : n < 29
                ·
                  have hnk : n = 28 := by omega
                  subst hnk
                  exact HC117_28
                ·
                  have hnk : n = 29 := by omega
                  subst hnk
                  exact HC117_29
          ·
            by_cases h30_36 : n < 33
            ·
              by_cases h30_33 : n < 31
              ·
                have hnk : n = 30 := by omega
                subst hnk
                exact HC117_30
              ·
                by_cases h31_33 : n < 32
                ·
                  have hnk : n = 31 := by omega
                  subst hnk
                  exact HC117_31
                ·
                  have hnk : n = 32 := by omega
                  subst hnk
                  exact HC117_32
            ·
              by_cases h33_36 : n < 34
              ·
                have hnk : n = 33 := by omega
                subst hnk
                exact HC117_33
              ·
                by_cases h34_36 : n < 35
                ·
                  have hnk : n = 34 := by omega
                  subst hnk
                  exact HC117_34
                ·
                  have hnk : n = 35 := by omega
                  subst hnk
                  exact HC117_35
        ·
          by_cases h36_49 : n < 42
          ·
            by_cases h36_42 : n < 39
            ·
              by_cases h36_39 : n < 37
              ·
                have hnk : n = 36 := by omega
                subst hnk
                exact HC117_36
              ·
                by_cases h37_39 : n < 38
                ·
                  have hnk : n = 37 := by omega
                  subst hnk
                  exact HC117_37
                ·
                  have hnk : n = 38 := by omega
                  subst hnk
                  exact HC117_38
            ·
              by_cases h39_42 : n < 40
              ·
                have hnk : n = 39 := by omega
                subst hnk
                exact HC117_39
              ·
                by_cases h40_42 : n < 41
                ·
                  have hnk : n = 40 := by omega
                  subst hnk
                  exact HC117_40
                ·
                  have hnk : n = 41 := by omega
                  subst hnk
                  exact HC117_41
          ·
            by_cases h42_49 : n < 45
            ·
              by_cases h42_45 : n < 43
              ·
                have hnk : n = 42 := by omega
                subst hnk
                exact HC117_42
              ·
                by_cases h43_45 : n < 44
                ·
                  have hnk : n = 43 := by omega
                  subst hnk
                  exact HC117_43
                ·
                  have hnk : n = 44 := by omega
                  subst hnk
                  exact HC117_44
            ·
              by_cases h45_49 : n < 47
              ·
                by_cases h45_47 : n < 46
                ·
                  have hnk : n = 45 := by omega
                  subst hnk
                  exact HC117_45
                ·
                  have hnk : n = 46 := by omega
                  subst hnk
                  exact HC117_46
              ·
                by_cases h47_49 : n < 48
                ·
                  have hnk : n = 47 := by omega
                  subst hnk
                  exact HC117_47
                ·
                  have hnk : n = 48 := by omega
                  subst hnk
                  exact HC117_48
    ·
      by_cases h49_99 : n < 74
      ·
        by_cases h49_74 : n < 61
        ·
          by_cases h49_61 : n < 55
          ·
            by_cases h49_55 : n < 52
            ·
              by_cases h49_52 : n < 50
              ·
                have hnk : n = 49 := by omega
                subst hnk
                exact HC117_49
              ·
                by_cases h50_52 : n < 51
                ·
                  have hnk : n = 50 := by omega
                  subst hnk
                  exact HC117_50
                ·
                  have hnk : n = 51 := by omega
                  subst hnk
                  exact HC117_51
            ·
              by_cases h52_55 : n < 53
              ·
                have hnk : n = 52 := by omega
                subst hnk
                exact HC117_52
              ·
                by_cases h53_55 : n < 54
                ·
                  have hnk : n = 53 := by omega
                  subst hnk
                  exact HC117_53
                ·
                  have hnk : n = 54 := by omega
                  subst hnk
                  exact HC117_54
          ·
            by_cases h55_61 : n < 58
            ·
              by_cases h55_58 : n < 56
              ·
                have hnk : n = 55 := by omega
                subst hnk
                exact HC117_55
              ·
                by_cases h56_58 : n < 57
                ·
                  have hnk : n = 56 := by omega
                  subst hnk
                  exact HC117_56
                ·
                  have hnk : n = 57 := by omega
                  subst hnk
                  exact HC117_57
            ·
              by_cases h58_61 : n < 59
              ·
                have hnk : n = 58 := by omega
                subst hnk
                exact HC117_58
              ·
                by_cases h59_61 : n < 60
                ·
                  have hnk : n = 59 := by omega
                  subst hnk
                  exact HC117_59
                ·
                  have hnk : n = 60 := by omega
                  subst hnk
                  exact HC117_60
        ·
          by_cases h61_74 : n < 67
          ·
            by_cases h61_67 : n < 64
            ·
              by_cases h61_64 : n < 62
              ·
                have hnk : n = 61 := by omega
                subst hnk
                exact HC117_61
              ·
                by_cases h62_64 : n < 63
                ·
                  have hnk : n = 62 := by omega
                  subst hnk
                  exact HC117_62
                ·
                  have hnk : n = 63 := by omega
                  subst hnk
                  exact HC117_63
            ·
              by_cases h64_67 : n < 65
              ·
                have hnk : n = 64 := by omega
                subst hnk
                exact HC117_64
              ·
                by_cases h65_67 : n < 66
                ·
                  have hnk : n = 65 := by omega
                  subst hnk
                  exact HC117_65
                ·
                  have hnk : n = 66 := by omega
                  subst hnk
                  exact HC117_66
          ·
            by_cases h67_74 : n < 70
            ·
              by_cases h67_70 : n < 68
              ·
                have hnk : n = 67 := by omega
                subst hnk
                exact HC117_67
              ·
                by_cases h68_70 : n < 69
                ·
                  have hnk : n = 68 := by omega
                  subst hnk
                  exact HC117_68
                ·
                  have hnk : n = 69 := by omega
                  subst hnk
                  exact HC117_69
            ·
              by_cases h70_74 : n < 72
              ·
                by_cases h70_72 : n < 71
                ·
                  have hnk : n = 70 := by omega
                  subst hnk
                  exact HC117_70
                ·
                  have hnk : n = 71 := by omega
                  subst hnk
                  exact HC117_71
              ·
                by_cases h72_74 : n < 73
                ·
                  have hnk : n = 72 := by omega
                  subst hnk
                  exact HC117_72
                ·
                  have hnk : n = 73 := by omega
                  subst hnk
                  exact HC117_73
      ·
        by_cases h74_99 : n < 86
        ·
          by_cases h74_86 : n < 80
          ·
            by_cases h74_80 : n < 77
            ·
              by_cases h74_77 : n < 75
              ·
                have hnk : n = 74 := by omega
                subst hnk
                exact HC117_74
              ·
                by_cases h75_77 : n < 76
                ·
                  have hnk : n = 75 := by omega
                  subst hnk
                  exact HC117_75
                ·
                  have hnk : n = 76 := by omega
                  subst hnk
                  exact HC117_76
            ·
              by_cases h77_80 : n < 78
              ·
                have hnk : n = 77 := by omega
                subst hnk
                exact HC117_77
              ·
                by_cases h78_80 : n < 79
                ·
                  have hnk : n = 78 := by omega
                  subst hnk
                  exact HC117_78
                ·
                  have hnk : n = 79 := by omega
                  subst hnk
                  exact HC117_79
          ·
            by_cases h80_86 : n < 83
            ·
              by_cases h80_83 : n < 81
              ·
                have hnk : n = 80 := by omega
                subst hnk
                exact HC117_80
              ·
                by_cases h81_83 : n < 82
                ·
                  have hnk : n = 81 := by omega
                  subst hnk
                  exact HC117_81
                ·
                  have hnk : n = 82 := by omega
                  subst hnk
                  exact HC117_82
            ·
              by_cases h83_86 : n < 84
              ·
                have hnk : n = 83 := by omega
                subst hnk
                exact HC117_83
              ·
                by_cases h84_86 : n < 85
                ·
                  have hnk : n = 84 := by omega
                  subst hnk
                  exact HC117_84
                ·
                  have hnk : n = 85 := by omega
                  subst hnk
                  exact HC117_85
        ·
          by_cases h86_99 : n < 92
          ·
            by_cases h86_92 : n < 89
            ·
              by_cases h86_89 : n < 87
              ·
                have hnk : n = 86 := by omega
                subst hnk
                exact HC117_86
              ·
                by_cases h87_89 : n < 88
                ·
                  have hnk : n = 87 := by omega
                  subst hnk
                  exact HC117_87
                ·
                  have hnk : n = 88 := by omega
                  subst hnk
                  exact HC117_88
            ·
              by_cases h89_92 : n < 90
              ·
                have hnk : n = 89 := by omega
                subst hnk
                exact HC117_89
              ·
                by_cases h90_92 : n < 91
                ·
                  have hnk : n = 90 := by omega
                  subst hnk
                  exact HC117_90
                ·
                  have hnk : n = 91 := by omega
                  subst hnk
                  exact HC117_91
          ·
            by_cases h92_99 : n < 95
            ·
              by_cases h92_95 : n < 93
              ·
                have hnk : n = 92 := by omega
                subst hnk
                exact HC117_92
              ·
                by_cases h93_95 : n < 94
                ·
                  have hnk : n = 93 := by omega
                  subst hnk
                  exact HC117_93
                ·
                  have hnk : n = 94 := by omega
                  subst hnk
                  exact HC117_94
            ·
              by_cases h95_99 : n < 97
              ·
                by_cases h95_97 : n < 96
                ·
                  have hnk : n = 95 := by omega
                  subst hnk
                  exact HC117_95
                ·
                  have hnk : n = 96 := by omega
                  subst hnk
                  exact HC117_96
              ·
                by_cases h97_99 : n < 98
                ·
                  have hnk : n = 97 := by omega
                  subst hnk
                  exact HC117_97
                ·
                  have hnk : n = 98 := by omega
                  subst hnk
                  exact HC117_98
  · exact HDG117 n hn

theorem MM117 : Polynomial.map (Int.castRingHom (ZMod 197)) M117 = (X - C (2 : ZMod 197)) ^ 98 := by
  rw [HM117]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, show Int.castRingHom (ZMod 197) 197 = 0 by decide, show Int.castRingHom (ZMod 197) 2 = 2 by decide]
  have h197p : (197 : Polynomial (ZMod 197)) = 0 := by
    rw [← Polynomial.C_ofNat, show (197 : ZMod 197) = 0 by decide]
    exact Polynomial.C_0
  have h2p : (2 : Polynomial (ZMod 197)) = C 2 := by first | rfl | simp [Polynomial.C_ofNat]
  rw [h197p, h2p]
  simp

theorem G117 : ∀ (u v : Polynomial ℤ), Polynomial.map (Int.castRingHom (ZMod 197)) u = (X - C (2 : ZMod 197)) ^ 98 → (Polynomial.map (Int.castRingHom (ZMod 197)) v).natDegree ≤ 97 → ((Polynomial.resultant u v 98 97 : ℤ) : ZMod 197) = ((eval 2 v : ℤ) : ZMod 197) ^ 98 := by
  intro u v hm hd
  have h1 := Polynomial.resultant_map_map u v 98 97 (Int.castRingHom (ZMod 197))
  rw [hm, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ hd] at h1
  change Int.castRingHom (ZMod 197) (Polynomial.resultant u v 98 97) = ((eval 2 v : ℤ) : ZMod 197) ^ 98
  rw [← h1]
  congr 1
  have h2 : (2 : ZMod 197) = ((2 : ℤ) : ZMod 197) := by decide
  rw [h2, Polynomial.eval_intCast_map]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiOneHundredNinetySevenTraceNormSieve : ∀ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs bt bu bv sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (([-1, 49, 1225, -19600, -249900, 2349060, 20358520, -133784560, -886322710, 4431613550, 23930713170, -95722852680, -438729741450, 1451182990950, 5804731963800, -16253249498640, -57902201338905, 139646485582065, 449972009097765, -947309492837400, -2794563003870330, 5189902721473470, 14154280149473100, -23385332420868600, -59437719903041025, 87967825456500717, 209769429934732479, -279692573246309972, -629308289804197437, 759510004936100355, 1620288010530347424, -1777090076065542336, -3609714217008132870, 3609714217008132870, 7007092303604022630, -6406484391866534976, -11923179284862717872, 9989690752182277136, 17876288714431443296, -13750991318793417920, -23720460024918645912, 16777886359088798328, 27963143931814663880, -18208558839321176480, -29381992672540989320, 17629195603524593592, 27593523553342842144, -15264502391210933952, -23214764053299962052, 11844267374132633700, 17529515713716297876, -8249183865278257824, -11897861344151333400, 5163222847461899400, 7266758081613043600, -2906703232645217440, -3996716944887173980, 1472474663905800940, 1980224548011249540, -671262558647881200, -883829035553043580, 275291011073898820, 355214207837288800, -101489773667796800, -128447994798305325, 33594090947249085, 41738112995067045, -9967310565986160, -12165982014365460, 2644778698775100, 3173734438530120, -625806790696080, -738799683460650, 131567066917650, 152902266958350, -24464362713336, -28005257316582, 4000751045226, 4513667845896, -571350360240, -635627275767, 70625252863, 77515521435, -7471375560, -8093990190, 666563898, 713068356, -49177128, -51971283, 2919735, 3049501, -134044, -138415, 4465, 4560, -96, -97, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 98 97 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv].foldr (fun a b => a + 2 * b) 0) = sgn + 197 * wit) → res = 1 := by
  intro A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs bt bu bv sgn res hsgn hres hvals hcong
  obtain ⟨wit, hwit⟩ := hcong
  have hd : (P117 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv]).natDegree ≤ 97 := by
    have hh := D117 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv]
    simpa using hh
  have heval : eval 2 (P117 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv]) = ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv].foldr (fun a b => a + 2 * b) 0) := E117 _
  have hG := G117 _ _ MM117 (le_trans natDegree_map_le hd)
  rw [heval] at hG
  have key : ((res : ℤ) : ZMod 197) = ((([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv].foldr (fun a b => a + 2 * b) 0) : ℤ) : ZMod 197) ^ 98 := by
    rw [hres, F117, F117]
    exact hG
  have hmod : ((res : ℤ) : ZMod 197) = ((1 : ℤ) : ZMod 197) := by
    rw [key, hwit]
    push_cast
    rw [show (197 : ZMod 197) = 0 by decide]
    simp
    rcases hsgn with rfl | rfl <;> decide
  have hdvd : (197 : ℤ) ∣ res - 1 := by
    have hmeq := (ZMod.intCast_eq_intCast_iff res 1 197).mp hmod
    have hd2 := (Int.modEq_iff_dvd).mp hmeq
    have hneg : 1 - res = - (res - 1) := by ring
    rw [hneg] at hd2
    exact dvd_neg.mp hd2
  obtain ⟨w117, hk⟩ := hdvd
  rcases hvals with h | h | h | h | h | h <;> omega
