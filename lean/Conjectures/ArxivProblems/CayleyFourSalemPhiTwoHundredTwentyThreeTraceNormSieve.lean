import Mathlib

open Polynomial

noncomputable def P120 : List ℤ → Polynomial ℤ
  | [] => 0
  | a :: l => C a + X * P120 l

def N120 : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, n + 1 => N120 l n

noncomputable def M120 : Polynomial ℤ := P120 [-1, -56, 1540, 29260, -395010, -4582116, 40475358, 341149446, -2217471399, -14783142660, 75394027566, 418094152866, -1742058970275, -8308281242850, 29078984349975, 122131734269895, -366395202809685, -1379370175283520, 3601688791018080, 12321566916640800, -28339603908273840, -89067326568860640, 182183167981760400, 530707489338171600, -972963730453314600, -2646461346833015712, 4376839919762295216, 11185257572725865552, -16777886359088798328, -40498346384007444240, 55347740058143507128, 126764178842844806648, -158455223553556008310, -345720487753213109040, 396561735952215036840, 827114477843191362552, -873065282167813104916, -1746130564335626209832, 1700179760011004467468, 3269576461559623975900, -2942618815403661578310, -5454610487089714145160, 4545508739241428454300, 8139631928409069557700, -6289715581043371930950, -10902173673808511346980, 7821124592080019009790, 13146145590943010676030, -8764097060628673784020, -14308729894903957198400, 8871412534840453463008, 14089890496511308441248, -8128782978756524100720, -12576607627510093891680, 6754104096255420793680, 10192557090712725925008, -5096278545356362962504, -7510305224735692786848, 3496176570135581124912, 5036864550195328739280, -2182641305084642453688, -3077166430119331983888, 1240792915370698380600, 1713475930750012049400, -642553474031254518525, -869918549457698425080, 303153433901925208740, 402696352496587217580, -130284114043013511570, -169935800925669797700, 50980740277700939310, 65341512186912471510, -18150420051920130975, -22874501983241808900, 5873182941643167150, 7282746847637527266, -1724861095493098563, -2105674584108457986, 458929076023638279, 551876736990451095, -110375347398090219, -130815226545884704, 23929614612052080, 27965935149024720, -4660989191504120, -5373846361969456, 812325612855848, 924370524973896, -126050526132804, -141629804643600, 17310309456440, 19212541264840, -2088319702700, -2290415157800, 219295068300, 237762021420, -19813501785, -21243342120, 1517381580, 1609344100, -96560646, -101340876, 4967690, 5160610, -198485, -204156, 5778, 5886, -109, -110, 1, 1]

noncomputable def H120 : Polynomial ℤ := P120 [11641921207477191992220843787489, -646126627014984155568256830205640, 17768482242912064278127062830655100, -322794094079569167719308308090234060, 4357720270074183764210662159218159810, -46627606889793766277054085103634349468, 411877194193178268780644418415436753634, -3089078956448837015854833138115772761158, 20079013216917440603056415397752522947527, -114896575630138687895267265887139560059260, 585972535713707308265863056024411756302226, -2690146641231110824311462211748432363295330, 11208944338462961767964425882285134847063875, -42680211134916662116479929321008849689165150, 149380738972208317407679752623530973912078025, -482997722676806892951497866816082513016240615, 1448993168030420678854493600448247539048721845, -4048657381261469543858143883605408311906805440, 10571494273293837142296264584969677258867769760, -25872341247798075111409279115846746931208199200, 59506384869935572756241341966447517941778858160, -128930500551527074305189574260636963626328199200, 263721478400850833806069583714939243781125862000, -510243729949472265407395498926726315507656955600, 935446838240699153246891748032331578430704418600, -1627677498538816526649591641576276405744034754656, 2691928170660350409458940022606918671038211325008, -4237294342706107126000183368918216855524596302416, 6355941514059160689000275053377325283286894453624, -9095571477015695468741772921212668558606402214640, 12430614351921450473947089658990647030095416360008, -16239996169445765941769584877067533253188235187960, 20299995211807207427211981096334416566485293984950, -24298479117163172526511310706220869151149875466960, 27871784869687168486292385810076879320436621859160, -30658963356655885334921624391078902084823823830264, 32362239098692323409083936857249952200647369598612, -32799566654080057509206692760738101085550277472984, 31936420163183213890543358740718677372772638592116, -29889213742466341205252117795779016262210148881500, 26900292368219707084726906016201114635989133993350, -23291716562726819548970857648210021438666246037880, 19409763802272349624142381373508351198888538364900, -15572950027404559582160747846134078185861252543300, 12033643202994432404396941517467242234529149692550, -8958378828895855234384389796406610503272182237020, 6426663072903548320319236158291698839303956822210, -4443969146156708944901599471075949999602948664190, 2962646097437805963267732980717299999735299109460, -1904558205495732404957828344836265275958699160000, 1180826087407354091073853573798484471094393479200, -706180307174986270152010470518001374528603419296, 407411715677876694318467579145000792997271203440, -226766898349006839290467803563054997788637029280, 121782223187429598878214190802381387701305071280, -63105333833486246691438262445287590933808802448, 31552666916743123345719131222643795466904401224, -15222777898428699859776773880190239438913202016, 7086465573406463727827118875260973531907869904, -3182904028733411674363027939768262941148610000, 1379258412451145058890645440566247274497731000, -576575237991872114782155079110818984295301104, 232490015319303272089578660931781848506169800, -90412783735284605812613913848130120683364600, 33904793900731727179730217693048795256261725, -12257887025649162903440929800975133909990920, 4271687902877738587562748263976183029239260, -1434522056936554003285995288996226376048940, 464110077244179236357233769969367356957010, -144614009576084834517110017339107531613500, 43384202872825450355133005201732259484050, -12526424773139742708171846707962992520470, 3479562436983261863381068529989720144575, -929472157824295977204656322531856203900, 238648256738670588741736082812233349650, -58866569995538745222922412540739938466, 13942082367364439658060571391227880163, -3168655083491918104115875712912135742, 690604313068751381666280604096234713, -144240141337144275914736271260456375, 28848028267428855182947254252091275, -5520301705495645128282347093906912, 1009811287590666791758965931812240, -176412815301983957452291550665680, 29402135883663992908715258444280, -4669750993287810665860595114704, 705892592008622542513810889432, -101421349426526222704135973448, 13830184012708121277836723652, -1787046248833072558656015600, 218416763746264423835735240, -25201934278415030715609800, 2739340682436416382131500, -279825123474698922474200, 26791767141194577683700, -2397158112632044871340, 199763176052670405945, -15445606395927162840, 1103257599709083060, -72436105023740900, 4346166301424454, -236672422832820, 11601589354550, -506865530210, 19494828085, -649828548, 18391374, -429678, 7957, -110, 1]

theorem F120 : ∀ l : List ℤ, ((l.map C).foldr (fun a b => a + X * b) 0) = P120 l := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [P120, ih]

theorem C120 : ∀ (l : List ℤ) (n : ℕ), (P120 l).coeff n = N120 l n := by
  intro l
  induction l with
  | nil => intro n; simp [P120, N120]
  | cons a l ih =>
    intro n
    cases n with
    | zero => simp [P120, N120]
    | succ n =>
      show (C a + X * P120 l).coeff (n + 1) = N120 l n
      rw [coeff_add, coeff_X_mul, ih, coeff_C]
      simp

theorem D120 : ∀ l : List ℤ, (P120 l).natDegree ≤ l.length - 1 := by
  intro l
  induction l with
  | nil => simp [P120]
  | cons a l ih =>
    cases l with
    | nil => simp [P120]
    | cons b l =>
      show (C a + X * P120 (b :: l)).natDegree ≤ l.length + 1
      refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
      · have hc0 : (C a).natDegree ≤ 0 := by simp
        omega
      · refine le_trans natDegree_mul_le ?_
        have hx : (X : Polynomial ℤ).natDegree ≤ 1 := natDegree_X_le
        simp only [List.length_cons] at ih
        omega

theorem E120 : ∀ l : List ℤ, eval 2 (P120 l) = l.foldr (fun a b => a + 2 * b) 0 := by
  intro l
  induction l with
  | nil => simp [P120]
  | cons a l ih => simp [P120, ih]

theorem HC120_0 : M120.coeff 0 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 0 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_1 : M120.coeff 1 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 1 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_2 : M120.coeff 2 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 2 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_3 : M120.coeff 3 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 3 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_4 : M120.coeff 4 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 4 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_5 : M120.coeff 5 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 5 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_6 : M120.coeff 6 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 6 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_7 : M120.coeff 7 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 7 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_8 : M120.coeff 8 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 8 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_9 : M120.coeff 9 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 9 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_10 : M120.coeff 10 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 10 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_11 : M120.coeff 11 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 11 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_12 : M120.coeff 12 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 12 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_13 : M120.coeff 13 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 13 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_14 : M120.coeff 14 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 14 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_15 : M120.coeff 15 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 15 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_16 : M120.coeff 16 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 16 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_17 : M120.coeff 17 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 17 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_18 : M120.coeff 18 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 18 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_19 : M120.coeff 19 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 19 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_20 : M120.coeff 20 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 20 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_21 : M120.coeff 21 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 21 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_22 : M120.coeff 22 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 22 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_23 : M120.coeff 23 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 23 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_24 : M120.coeff 24 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 24 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_25 : M120.coeff 25 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 25 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_26 : M120.coeff 26 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 26 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_27 : M120.coeff 27 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 27 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_28 : M120.coeff 28 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 28 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_29 : M120.coeff 29 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 29 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_30 : M120.coeff 30 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 30 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_31 : M120.coeff 31 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 31 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_32 : M120.coeff 32 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 32 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_33 : M120.coeff 33 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 33 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_34 : M120.coeff 34 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 34 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_35 : M120.coeff 35 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 35 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_36 : M120.coeff 36 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 36 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_37 : M120.coeff 37 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 37 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_38 : M120.coeff 38 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 38 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_39 : M120.coeff 39 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 39 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_40 : M120.coeff 40 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 40 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_41 : M120.coeff 41 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 41 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_42 : M120.coeff 42 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 42 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_43 : M120.coeff 43 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 43 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_44 : M120.coeff 44 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 44 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_45 : M120.coeff 45 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 45 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_46 : M120.coeff 46 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 46 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_47 : M120.coeff 47 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 47 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_48 : M120.coeff 48 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 48 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_49 : M120.coeff 49 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 49 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_50 : M120.coeff 50 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 50 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_51 : M120.coeff 51 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 51 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_52 : M120.coeff 52 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 52 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_53 : M120.coeff 53 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 53 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_54 : M120.coeff 54 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 54 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_55 : M120.coeff 55 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 55 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_56 : M120.coeff 56 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 56 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_57 : M120.coeff 57 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 57 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_58 : M120.coeff 58 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 58 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_59 : M120.coeff 59 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 59 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_60 : M120.coeff 60 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 60 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_61 : M120.coeff 61 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 61 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_62 : M120.coeff 62 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 62 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_63 : M120.coeff 63 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 63 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_64 : M120.coeff 64 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 64 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_65 : M120.coeff 65 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 65 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_66 : M120.coeff 66 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 66 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_67 : M120.coeff 67 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 67 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_68 : M120.coeff 68 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 68 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_69 : M120.coeff 69 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 69 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_70 : M120.coeff 70 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 70 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_71 : M120.coeff 71 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 71 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_72 : M120.coeff 72 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 72 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_73 : M120.coeff 73 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 73 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_74 : M120.coeff 74 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 74 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_75 : M120.coeff 75 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 75 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_76 : M120.coeff 76 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 76 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_77 : M120.coeff 77 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 77 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_78 : M120.coeff 78 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 78 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_79 : M120.coeff 79 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 79 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_80 : M120.coeff 80 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 80 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_81 : M120.coeff 81 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 81 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_82 : M120.coeff 82 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 82 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_83 : M120.coeff 83 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 83 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_84 : M120.coeff 84 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 84 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_85 : M120.coeff 85 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 85 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_86 : M120.coeff 86 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 86 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_87 : M120.coeff 87 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 87 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_88 : M120.coeff 88 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 88 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_89 : M120.coeff 89 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 89 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_90 : M120.coeff 90 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 90 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_91 : M120.coeff 91 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 91 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_92 : M120.coeff 92 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 92 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_93 : M120.coeff 93 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 93 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_94 : M120.coeff 94 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 94 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_95 : M120.coeff 95 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 95 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_96 : M120.coeff 96 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 96 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_97 : M120.coeff 97 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 97 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_98 : M120.coeff 98 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 98 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_99 : M120.coeff 99 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 99 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_100 : M120.coeff 100 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 100 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_101 : M120.coeff 101 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 101 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_102 : M120.coeff 102 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 102 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_103 : M120.coeff 103 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 103 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_104 : M120.coeff 104 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 104 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_105 : M120.coeff 105 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 105 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_106 : M120.coeff 106 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 106 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_107 : M120.coeff 107 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 107 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_108 : M120.coeff 108 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 108 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_109 : M120.coeff 109 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 109 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_110 : M120.coeff 110 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 110 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HC120_111 : M120.coeff 111 = ((X - C (2 : ℤ)) ^ 111 + C 223 * H120).coeff 111 := by
  simp only [M120, H120, C120, coeff_add, coeff_C_mul, coeff_C, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
  norm_num [N120, Nat.choose_eq_factorial_div_factorial]

theorem HD1_120 : M120.natDegree ≤ 111 := by
  have hh := D120 [-1, -56, 1540, 29260, -395010, -4582116, 40475358, 341149446, -2217471399, -14783142660, 75394027566, 418094152866, -1742058970275, -8308281242850, 29078984349975, 122131734269895, -366395202809685, -1379370175283520, 3601688791018080, 12321566916640800, -28339603908273840, -89067326568860640, 182183167981760400, 530707489338171600, -972963730453314600, -2646461346833015712, 4376839919762295216, 11185257572725865552, -16777886359088798328, -40498346384007444240, 55347740058143507128, 126764178842844806648, -158455223553556008310, -345720487753213109040, 396561735952215036840, 827114477843191362552, -873065282167813104916, -1746130564335626209832, 1700179760011004467468, 3269576461559623975900, -2942618815403661578310, -5454610487089714145160, 4545508739241428454300, 8139631928409069557700, -6289715581043371930950, -10902173673808511346980, 7821124592080019009790, 13146145590943010676030, -8764097060628673784020, -14308729894903957198400, 8871412534840453463008, 14089890496511308441248, -8128782978756524100720, -12576607627510093891680, 6754104096255420793680, 10192557090712725925008, -5096278545356362962504, -7510305224735692786848, 3496176570135581124912, 5036864550195328739280, -2182641305084642453688, -3077166430119331983888, 1240792915370698380600, 1713475930750012049400, -642553474031254518525, -869918549457698425080, 303153433901925208740, 402696352496587217580, -130284114043013511570, -169935800925669797700, 50980740277700939310, 65341512186912471510, -18150420051920130975, -22874501983241808900, 5873182941643167150, 7282746847637527266, -1724861095493098563, -2105674584108457986, 458929076023638279, 551876736990451095, -110375347398090219, -130815226545884704, 23929614612052080, 27965935149024720, -4660989191504120, -5373846361969456, 812325612855848, 924370524973896, -126050526132804, -141629804643600, 17310309456440, 19212541264840, -2088319702700, -2290415157800, 219295068300, 237762021420, -19813501785, -21243342120, 1517381580, 1609344100, -96560646, -101340876, 4967690, 5160610, -198485, -204156, 5778, 5886, -109, -110, 1, 1]
  simpa [M120] using hh

theorem HDH120 : H120.natDegree ≤ 110 := by
  have hh := D120 [11641921207477191992220843787489, -646126627014984155568256830205640, 17768482242912064278127062830655100, -322794094079569167719308308090234060, 4357720270074183764210662159218159810, -46627606889793766277054085103634349468, 411877194193178268780644418415436753634, -3089078956448837015854833138115772761158, 20079013216917440603056415397752522947527, -114896575630138687895267265887139560059260, 585972535713707308265863056024411756302226, -2690146641231110824311462211748432363295330, 11208944338462961767964425882285134847063875, -42680211134916662116479929321008849689165150, 149380738972208317407679752623530973912078025, -482997722676806892951497866816082513016240615, 1448993168030420678854493600448247539048721845, -4048657381261469543858143883605408311906805440, 10571494273293837142296264584969677258867769760, -25872341247798075111409279115846746931208199200, 59506384869935572756241341966447517941778858160, -128930500551527074305189574260636963626328199200, 263721478400850833806069583714939243781125862000, -510243729949472265407395498926726315507656955600, 935446838240699153246891748032331578430704418600, -1627677498538816526649591641576276405744034754656, 2691928170660350409458940022606918671038211325008, -4237294342706107126000183368918216855524596302416, 6355941514059160689000275053377325283286894453624, -9095571477015695468741772921212668558606402214640, 12430614351921450473947089658990647030095416360008, -16239996169445765941769584877067533253188235187960, 20299995211807207427211981096334416566485293984950, -24298479117163172526511310706220869151149875466960, 27871784869687168486292385810076879320436621859160, -30658963356655885334921624391078902084823823830264, 32362239098692323409083936857249952200647369598612, -32799566654080057509206692760738101085550277472984, 31936420163183213890543358740718677372772638592116, -29889213742466341205252117795779016262210148881500, 26900292368219707084726906016201114635989133993350, -23291716562726819548970857648210021438666246037880, 19409763802272349624142381373508351198888538364900, -15572950027404559582160747846134078185861252543300, 12033643202994432404396941517467242234529149692550, -8958378828895855234384389796406610503272182237020, 6426663072903548320319236158291698839303956822210, -4443969146156708944901599471075949999602948664190, 2962646097437805963267732980717299999735299109460, -1904558205495732404957828344836265275958699160000, 1180826087407354091073853573798484471094393479200, -706180307174986270152010470518001374528603419296, 407411715677876694318467579145000792997271203440, -226766898349006839290467803563054997788637029280, 121782223187429598878214190802381387701305071280, -63105333833486246691438262445287590933808802448, 31552666916743123345719131222643795466904401224, -15222777898428699859776773880190239438913202016, 7086465573406463727827118875260973531907869904, -3182904028733411674363027939768262941148610000, 1379258412451145058890645440566247274497731000, -576575237991872114782155079110818984295301104, 232490015319303272089578660931781848506169800, -90412783735284605812613913848130120683364600, 33904793900731727179730217693048795256261725, -12257887025649162903440929800975133909990920, 4271687902877738587562748263976183029239260, -1434522056936554003285995288996226376048940, 464110077244179236357233769969367356957010, -144614009576084834517110017339107531613500, 43384202872825450355133005201732259484050, -12526424773139742708171846707962992520470, 3479562436983261863381068529989720144575, -929472157824295977204656322531856203900, 238648256738670588741736082812233349650, -58866569995538745222922412540739938466, 13942082367364439658060571391227880163, -3168655083491918104115875712912135742, 690604313068751381666280604096234713, -144240141337144275914736271260456375, 28848028267428855182947254252091275, -5520301705495645128282347093906912, 1009811287590666791758965931812240, -176412815301983957452291550665680, 29402135883663992908715258444280, -4669750993287810665860595114704, 705892592008622542513810889432, -101421349426526222704135973448, 13830184012708121277836723652, -1787046248833072558656015600, 218416763746264423835735240, -25201934278415030715609800, 2739340682436416382131500, -279825123474698922474200, 26791767141194577683700, -2397158112632044871340, 199763176052670405945, -15445606395927162840, 1103257599709083060, -72436105023740900, 4346166301424454, -236672422832820, 11601589354550, -506865530210, 19494828085, -649828548, 18391374, -429678, 7957, -110, 1]
  simpa [H120] using hh

theorem HD2_120 : ((X - C (2 : ℤ)) ^ 111 + C (223 : ℤ) * H120).natDegree ≤ 111 := by
  refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans natDegree_pow_le ?_
    have hx : (X - C (2 : ℤ)).natDegree ≤ 1 := natDegree_X_sub_C_le 2
    omega
  · refine le_trans (natDegree_C_mul_le (223 : ℤ) _) ?_
    have hh := HDH120
    omega

theorem HDG120 : ∀ n : ℕ, ¬ n < 112 → M120.coeff n = ((X - C (2 : ℤ)) ^ 111 + C (223 : ℤ) * H120).coeff n := by
  intro n hn
  have h1 := HD1_120
  have h2 := HD2_120
  rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

theorem HM120 : M120 = (X - C (2 : ℤ)) ^ 111 + C 223 * H120 := by
  ext n
  by_cases hn : n < 112
  ·
    by_cases h0_112 : n < 56
    ·
      by_cases h0_56 : n < 28
      ·
        by_cases h0_28 : n < 14
        ·
          by_cases h0_14 : n < 7
          ·
            by_cases h0_7 : n < 3
            ·
              by_cases h0_3 : n < 1
              ·
                have hnk : n = 0 := by omega
                subst hnk
                exact HC120_0
              ·
                by_cases h1_3 : n < 2
                ·
                  have hnk : n = 1 := by omega
                  subst hnk
                  exact HC120_1
                ·
                  have hnk : n = 2 := by omega
                  subst hnk
                  exact HC120_2
            ·
              by_cases h3_7 : n < 5
              ·
                by_cases h3_5 : n < 4
                ·
                  have hnk : n = 3 := by omega
                  subst hnk
                  exact HC120_3
                ·
                  have hnk : n = 4 := by omega
                  subst hnk
                  exact HC120_4
              ·
                by_cases h5_7 : n < 6
                ·
                  have hnk : n = 5 := by omega
                  subst hnk
                  exact HC120_5
                ·
                  have hnk : n = 6 := by omega
                  subst hnk
                  exact HC120_6
          ·
            by_cases h7_14 : n < 10
            ·
              by_cases h7_10 : n < 8
              ·
                have hnk : n = 7 := by omega
                subst hnk
                exact HC120_7
              ·
                by_cases h8_10 : n < 9
                ·
                  have hnk : n = 8 := by omega
                  subst hnk
                  exact HC120_8
                ·
                  have hnk : n = 9 := by omega
                  subst hnk
                  exact HC120_9
            ·
              by_cases h10_14 : n < 12
              ·
                by_cases h10_12 : n < 11
                ·
                  have hnk : n = 10 := by omega
                  subst hnk
                  exact HC120_10
                ·
                  have hnk : n = 11 := by omega
                  subst hnk
                  exact HC120_11
              ·
                by_cases h12_14 : n < 13
                ·
                  have hnk : n = 12 := by omega
                  subst hnk
                  exact HC120_12
                ·
                  have hnk : n = 13 := by omega
                  subst hnk
                  exact HC120_13
        ·
          by_cases h14_28 : n < 21
          ·
            by_cases h14_21 : n < 17
            ·
              by_cases h14_17 : n < 15
              ·
                have hnk : n = 14 := by omega
                subst hnk
                exact HC120_14
              ·
                by_cases h15_17 : n < 16
                ·
                  have hnk : n = 15 := by omega
                  subst hnk
                  exact HC120_15
                ·
                  have hnk : n = 16 := by omega
                  subst hnk
                  exact HC120_16
            ·
              by_cases h17_21 : n < 19
              ·
                by_cases h17_19 : n < 18
                ·
                  have hnk : n = 17 := by omega
                  subst hnk
                  exact HC120_17
                ·
                  have hnk : n = 18 := by omega
                  subst hnk
                  exact HC120_18
              ·
                by_cases h19_21 : n < 20
                ·
                  have hnk : n = 19 := by omega
                  subst hnk
                  exact HC120_19
                ·
                  have hnk : n = 20 := by omega
                  subst hnk
                  exact HC120_20
          ·
            by_cases h21_28 : n < 24
            ·
              by_cases h21_24 : n < 22
              ·
                have hnk : n = 21 := by omega
                subst hnk
                exact HC120_21
              ·
                by_cases h22_24 : n < 23
                ·
                  have hnk : n = 22 := by omega
                  subst hnk
                  exact HC120_22
                ·
                  have hnk : n = 23 := by omega
                  subst hnk
                  exact HC120_23
            ·
              by_cases h24_28 : n < 26
              ·
                by_cases h24_26 : n < 25
                ·
                  have hnk : n = 24 := by omega
                  subst hnk
                  exact HC120_24
                ·
                  have hnk : n = 25 := by omega
                  subst hnk
                  exact HC120_25
              ·
                by_cases h26_28 : n < 27
                ·
                  have hnk : n = 26 := by omega
                  subst hnk
                  exact HC120_26
                ·
                  have hnk : n = 27 := by omega
                  subst hnk
                  exact HC120_27
      ·
        by_cases h28_56 : n < 42
        ·
          by_cases h28_42 : n < 35
          ·
            by_cases h28_35 : n < 31
            ·
              by_cases h28_31 : n < 29
              ·
                have hnk : n = 28 := by omega
                subst hnk
                exact HC120_28
              ·
                by_cases h29_31 : n < 30
                ·
                  have hnk : n = 29 := by omega
                  subst hnk
                  exact HC120_29
                ·
                  have hnk : n = 30 := by omega
                  subst hnk
                  exact HC120_30
            ·
              by_cases h31_35 : n < 33
              ·
                by_cases h31_33 : n < 32
                ·
                  have hnk : n = 31 := by omega
                  subst hnk
                  exact HC120_31
                ·
                  have hnk : n = 32 := by omega
                  subst hnk
                  exact HC120_32
              ·
                by_cases h33_35 : n < 34
                ·
                  have hnk : n = 33 := by omega
                  subst hnk
                  exact HC120_33
                ·
                  have hnk : n = 34 := by omega
                  subst hnk
                  exact HC120_34
          ·
            by_cases h35_42 : n < 38
            ·
              by_cases h35_38 : n < 36
              ·
                have hnk : n = 35 := by omega
                subst hnk
                exact HC120_35
              ·
                by_cases h36_38 : n < 37
                ·
                  have hnk : n = 36 := by omega
                  subst hnk
                  exact HC120_36
                ·
                  have hnk : n = 37 := by omega
                  subst hnk
                  exact HC120_37
            ·
              by_cases h38_42 : n < 40
              ·
                by_cases h38_40 : n < 39
                ·
                  have hnk : n = 38 := by omega
                  subst hnk
                  exact HC120_38
                ·
                  have hnk : n = 39 := by omega
                  subst hnk
                  exact HC120_39
              ·
                by_cases h40_42 : n < 41
                ·
                  have hnk : n = 40 := by omega
                  subst hnk
                  exact HC120_40
                ·
                  have hnk : n = 41 := by omega
                  subst hnk
                  exact HC120_41
        ·
          by_cases h42_56 : n < 49
          ·
            by_cases h42_49 : n < 45
            ·
              by_cases h42_45 : n < 43
              ·
                have hnk : n = 42 := by omega
                subst hnk
                exact HC120_42
              ·
                by_cases h43_45 : n < 44
                ·
                  have hnk : n = 43 := by omega
                  subst hnk
                  exact HC120_43
                ·
                  have hnk : n = 44 := by omega
                  subst hnk
                  exact HC120_44
            ·
              by_cases h45_49 : n < 47
              ·
                by_cases h45_47 : n < 46
                ·
                  have hnk : n = 45 := by omega
                  subst hnk
                  exact HC120_45
                ·
                  have hnk : n = 46 := by omega
                  subst hnk
                  exact HC120_46
              ·
                by_cases h47_49 : n < 48
                ·
                  have hnk : n = 47 := by omega
                  subst hnk
                  exact HC120_47
                ·
                  have hnk : n = 48 := by omega
                  subst hnk
                  exact HC120_48
          ·
            by_cases h49_56 : n < 52
            ·
              by_cases h49_52 : n < 50
              ·
                have hnk : n = 49 := by omega
                subst hnk
                exact HC120_49
              ·
                by_cases h50_52 : n < 51
                ·
                  have hnk : n = 50 := by omega
                  subst hnk
                  exact HC120_50
                ·
                  have hnk : n = 51 := by omega
                  subst hnk
                  exact HC120_51
            ·
              by_cases h52_56 : n < 54
              ·
                by_cases h52_54 : n < 53
                ·
                  have hnk : n = 52 := by omega
                  subst hnk
                  exact HC120_52
                ·
                  have hnk : n = 53 := by omega
                  subst hnk
                  exact HC120_53
              ·
                by_cases h54_56 : n < 55
                ·
                  have hnk : n = 54 := by omega
                  subst hnk
                  exact HC120_54
                ·
                  have hnk : n = 55 := by omega
                  subst hnk
                  exact HC120_55
    ·
      by_cases h56_112 : n < 84
      ·
        by_cases h56_84 : n < 70
        ·
          by_cases h56_70 : n < 63
          ·
            by_cases h56_63 : n < 59
            ·
              by_cases h56_59 : n < 57
              ·
                have hnk : n = 56 := by omega
                subst hnk
                exact HC120_56
              ·
                by_cases h57_59 : n < 58
                ·
                  have hnk : n = 57 := by omega
                  subst hnk
                  exact HC120_57
                ·
                  have hnk : n = 58 := by omega
                  subst hnk
                  exact HC120_58
            ·
              by_cases h59_63 : n < 61
              ·
                by_cases h59_61 : n < 60
                ·
                  have hnk : n = 59 := by omega
                  subst hnk
                  exact HC120_59
                ·
                  have hnk : n = 60 := by omega
                  subst hnk
                  exact HC120_60
              ·
                by_cases h61_63 : n < 62
                ·
                  have hnk : n = 61 := by omega
                  subst hnk
                  exact HC120_61
                ·
                  have hnk : n = 62 := by omega
                  subst hnk
                  exact HC120_62
          ·
            by_cases h63_70 : n < 66
            ·
              by_cases h63_66 : n < 64
              ·
                have hnk : n = 63 := by omega
                subst hnk
                exact HC120_63
              ·
                by_cases h64_66 : n < 65
                ·
                  have hnk : n = 64 := by omega
                  subst hnk
                  exact HC120_64
                ·
                  have hnk : n = 65 := by omega
                  subst hnk
                  exact HC120_65
            ·
              by_cases h66_70 : n < 68
              ·
                by_cases h66_68 : n < 67
                ·
                  have hnk : n = 66 := by omega
                  subst hnk
                  exact HC120_66
                ·
                  have hnk : n = 67 := by omega
                  subst hnk
                  exact HC120_67
              ·
                by_cases h68_70 : n < 69
                ·
                  have hnk : n = 68 := by omega
                  subst hnk
                  exact HC120_68
                ·
                  have hnk : n = 69 := by omega
                  subst hnk
                  exact HC120_69
        ·
          by_cases h70_84 : n < 77
          ·
            by_cases h70_77 : n < 73
            ·
              by_cases h70_73 : n < 71
              ·
                have hnk : n = 70 := by omega
                subst hnk
                exact HC120_70
              ·
                by_cases h71_73 : n < 72
                ·
                  have hnk : n = 71 := by omega
                  subst hnk
                  exact HC120_71
                ·
                  have hnk : n = 72 := by omega
                  subst hnk
                  exact HC120_72
            ·
              by_cases h73_77 : n < 75
              ·
                by_cases h73_75 : n < 74
                ·
                  have hnk : n = 73 := by omega
                  subst hnk
                  exact HC120_73
                ·
                  have hnk : n = 74 := by omega
                  subst hnk
                  exact HC120_74
              ·
                by_cases h75_77 : n < 76
                ·
                  have hnk : n = 75 := by omega
                  subst hnk
                  exact HC120_75
                ·
                  have hnk : n = 76 := by omega
                  subst hnk
                  exact HC120_76
          ·
            by_cases h77_84 : n < 80
            ·
              by_cases h77_80 : n < 78
              ·
                have hnk : n = 77 := by omega
                subst hnk
                exact HC120_77
              ·
                by_cases h78_80 : n < 79
                ·
                  have hnk : n = 78 := by omega
                  subst hnk
                  exact HC120_78
                ·
                  have hnk : n = 79 := by omega
                  subst hnk
                  exact HC120_79
            ·
              by_cases h80_84 : n < 82
              ·
                by_cases h80_82 : n < 81
                ·
                  have hnk : n = 80 := by omega
                  subst hnk
                  exact HC120_80
                ·
                  have hnk : n = 81 := by omega
                  subst hnk
                  exact HC120_81
              ·
                by_cases h82_84 : n < 83
                ·
                  have hnk : n = 82 := by omega
                  subst hnk
                  exact HC120_82
                ·
                  have hnk : n = 83 := by omega
                  subst hnk
                  exact HC120_83
      ·
        by_cases h84_112 : n < 98
        ·
          by_cases h84_98 : n < 91
          ·
            by_cases h84_91 : n < 87
            ·
              by_cases h84_87 : n < 85
              ·
                have hnk : n = 84 := by omega
                subst hnk
                exact HC120_84
              ·
                by_cases h85_87 : n < 86
                ·
                  have hnk : n = 85 := by omega
                  subst hnk
                  exact HC120_85
                ·
                  have hnk : n = 86 := by omega
                  subst hnk
                  exact HC120_86
            ·
              by_cases h87_91 : n < 89
              ·
                by_cases h87_89 : n < 88
                ·
                  have hnk : n = 87 := by omega
                  subst hnk
                  exact HC120_87
                ·
                  have hnk : n = 88 := by omega
                  subst hnk
                  exact HC120_88
              ·
                by_cases h89_91 : n < 90
                ·
                  have hnk : n = 89 := by omega
                  subst hnk
                  exact HC120_89
                ·
                  have hnk : n = 90 := by omega
                  subst hnk
                  exact HC120_90
          ·
            by_cases h91_98 : n < 94
            ·
              by_cases h91_94 : n < 92
              ·
                have hnk : n = 91 := by omega
                subst hnk
                exact HC120_91
              ·
                by_cases h92_94 : n < 93
                ·
                  have hnk : n = 92 := by omega
                  subst hnk
                  exact HC120_92
                ·
                  have hnk : n = 93 := by omega
                  subst hnk
                  exact HC120_93
            ·
              by_cases h94_98 : n < 96
              ·
                by_cases h94_96 : n < 95
                ·
                  have hnk : n = 94 := by omega
                  subst hnk
                  exact HC120_94
                ·
                  have hnk : n = 95 := by omega
                  subst hnk
                  exact HC120_95
              ·
                by_cases h96_98 : n < 97
                ·
                  have hnk : n = 96 := by omega
                  subst hnk
                  exact HC120_96
                ·
                  have hnk : n = 97 := by omega
                  subst hnk
                  exact HC120_97
        ·
          by_cases h98_112 : n < 105
          ·
            by_cases h98_105 : n < 101
            ·
              by_cases h98_101 : n < 99
              ·
                have hnk : n = 98 := by omega
                subst hnk
                exact HC120_98
              ·
                by_cases h99_101 : n < 100
                ·
                  have hnk : n = 99 := by omega
                  subst hnk
                  exact HC120_99
                ·
                  have hnk : n = 100 := by omega
                  subst hnk
                  exact HC120_100
            ·
              by_cases h101_105 : n < 103
              ·
                by_cases h101_103 : n < 102
                ·
                  have hnk : n = 101 := by omega
                  subst hnk
                  exact HC120_101
                ·
                  have hnk : n = 102 := by omega
                  subst hnk
                  exact HC120_102
              ·
                by_cases h103_105 : n < 104
                ·
                  have hnk : n = 103 := by omega
                  subst hnk
                  exact HC120_103
                ·
                  have hnk : n = 104 := by omega
                  subst hnk
                  exact HC120_104
          ·
            by_cases h105_112 : n < 108
            ·
              by_cases h105_108 : n < 106
              ·
                have hnk : n = 105 := by omega
                subst hnk
                exact HC120_105
              ·
                by_cases h106_108 : n < 107
                ·
                  have hnk : n = 106 := by omega
                  subst hnk
                  exact HC120_106
                ·
                  have hnk : n = 107 := by omega
                  subst hnk
                  exact HC120_107
            ·
              by_cases h108_112 : n < 110
              ·
                by_cases h108_110 : n < 109
                ·
                  have hnk : n = 108 := by omega
                  subst hnk
                  exact HC120_108
                ·
                  have hnk : n = 109 := by omega
                  subst hnk
                  exact HC120_109
              ·
                by_cases h110_112 : n < 111
                ·
                  have hnk : n = 110 := by omega
                  subst hnk
                  exact HC120_110
                ·
                  have hnk : n = 111 := by omega
                  subst hnk
                  exact HC120_111
  · exact HDG120 n hn

theorem MM120 : Polynomial.map (Int.castRingHom (ZMod 223)) M120 = (X - C (2 : ZMod 223)) ^ 111 := by
  rw [HM120]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, show Int.castRingHom (ZMod 223) 223 = 0 by decide, show Int.castRingHom (ZMod 223) 2 = 2 by decide]
  have h223p : (223 : Polynomial (ZMod 223)) = 0 := by
    rw [← Polynomial.C_ofNat, show (223 : ZMod 223) = 0 by decide]
    exact Polynomial.C_0
  have h2p : (2 : Polynomial (ZMod 223)) = C 2 := by first | rfl | simp [Polynomial.C_ofNat]
  rw [h223p, h2p]
  simp

theorem G120 : ∀ (u v : Polynomial ℤ), Polynomial.map (Int.castRingHom (ZMod 223)) u = (X - C (2 : ZMod 223)) ^ 111 → (Polynomial.map (Int.castRingHom (ZMod 223)) v).natDegree ≤ 110 → ((Polynomial.resultant u v 111 110 : ℤ) : ZMod 223) = ((eval 2 v : ℤ) : ZMod 223) ^ 111 := by
  intro u v hm hd
  have h1 := Polynomial.resultant_map_map u v 111 110 (Int.castRingHom (ZMod 223))
  rw [hm, Polynomial.resultant_X_sub_C_pow_left _ _ _ _ hd] at h1
  change Int.castRingHom (ZMod 223) (Polynomial.resultant u v 111 110) = ((eval 2 v : ℤ) : ZMod 223) ^ 111
  rw [← h1]
  congr 1
  have h2 : (2 : ZMod 223) = ((2 : ℤ) : ZMod 223) := by decide
  rw [h2, Polynomial.eval_intCast_map]
  simp

theorem Conjectures.ArxivProblems.CayleyFourSalemPhiTwoHundredTwentyThreeTraceNormSieve : ∀ A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs bt bu bv bw bx bz ca cb cc cd ce cf cg ch ci cj sgn res : ℤ, (sgn = 1 ∨ sgn = (-1)) → res = Polynomial.resultant (([-1, -56, 1540, 29260, -395010, -4582116, 40475358, 341149446, -2217471399, -14783142660, 75394027566, 418094152866, -1742058970275, -8308281242850, 29078984349975, 122131734269895, -366395202809685, -1379370175283520, 3601688791018080, 12321566916640800, -28339603908273840, -89067326568860640, 182183167981760400, 530707489338171600, -972963730453314600, -2646461346833015712, 4376839919762295216, 11185257572725865552, -16777886359088798328, -40498346384007444240, 55347740058143507128, 126764178842844806648, -158455223553556008310, -345720487753213109040, 396561735952215036840, 827114477843191362552, -873065282167813104916, -1746130564335626209832, 1700179760011004467468, 3269576461559623975900, -2942618815403661578310, -5454610487089714145160, 4545508739241428454300, 8139631928409069557700, -6289715581043371930950, -10902173673808511346980, 7821124592080019009790, 13146145590943010676030, -8764097060628673784020, -14308729894903957198400, 8871412534840453463008, 14089890496511308441248, -8128782978756524100720, -12576607627510093891680, 6754104096255420793680, 10192557090712725925008, -5096278545356362962504, -7510305224735692786848, 3496176570135581124912, 5036864550195328739280, -2182641305084642453688, -3077166430119331983888, 1240792915370698380600, 1713475930750012049400, -642553474031254518525, -869918549457698425080, 303153433901925208740, 402696352496587217580, -130284114043013511570, -169935800925669797700, 50980740277700939310, 65341512186912471510, -18150420051920130975, -22874501983241808900, 5873182941643167150, 7282746847637527266, -1724861095493098563, -2105674584108457986, 458929076023638279, 551876736990451095, -110375347398090219, -130815226545884704, 23929614612052080, 27965935149024720, -4660989191504120, -5373846361969456, 812325612855848, 924370524973896, -126050526132804, -141629804643600, 17310309456440, 19212541264840, -2088319702700, -2290415157800, 219295068300, 237762021420, -19813501785, -21243342120, 1517381580, 1609344100, -96560646, -101340876, 4967690, 5160610, -198485, -204156, 5778, 5886, -109, -110, 1, 1].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) (([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj].map Polynomial.C).foldr (fun a b => a + Polynomial.X * b) 0) 111 110 → (res = 1 ∨ res = (-1) ∨ res = 2 ∨ res = (-2) ∨ res = 5 ∨ res = (-5)) → (∃ wit : ℤ, ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj].foldr (fun a b => a + 2 * b) 0) = sgn + 223 * wit) → res = sgn := by
  intro A B C D E F G H I J K L M N O P Q R S T U V W X Y Z a b c d e f g h i j k l m n o p q r s t u v w x y aa ab ac ad ae af ag ah ai aj ak al am an ao ap aq ar as au av aw ax ay az ba bb bc bd be bf bg bh bi bj bk bl bm bn bo bp bq br bs bt bu bv bw bx bz ca cb cc cd ce cf cg ch ci cj sgn res hsgn hres hvals hcong
  obtain ⟨wit, hwit⟩ := hcong
  have hd : (P120 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj]).natDegree ≤ 110 := by
    have hh := D120 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj]
    simpa using hh
  have heval : eval 2 (P120 [A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj]) = ([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj].foldr (fun a b => a + 2 * b) 0) := E120 _
  have hG := G120 _ _ MM120 (le_trans natDegree_map_le hd)
  rw [heval] at hG
  have key : ((res : ℤ) : ZMod 223) = ((([A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z, a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t, u, v, w, x, y, aa, ab, ac, ad, ae, af, ag, ah, ai, aj, ak, al, am, an, ao, ap, aq, ar, as, au, av, aw, ax, ay, az, ba, bb, bc, bd, be, bf, bg, bh, bi, bj, bk, bl, bm, bn, bo, bp, bq, br, bs, bt, bu, bv, bw, bx, bz, ca, cb, cc, cd, ce, cf, cg, ch, ci, cj].foldr (fun a b => a + 2 * b) 0) : ℤ) : ZMod 223) ^ 111 := by
    rw [hres, F120, F120]
    exact hG
  have hmod : ((res : ℤ) : ZMod 223) = ((sgn : ℤ) : ZMod 223) := by
    rw [key, hwit]
    push_cast
    rw [show (223 : ZMod 223) = 0 by decide]
    simp
    rcases hsgn with rfl | rfl <;> decide
  have hdvd : (223 : ℤ) ∣ res - sgn := by
    have hmeq := (ZMod.intCast_eq_intCast_iff res sgn 223).mp hmod
    have hd2 := (Int.modEq_iff_dvd).mp hmeq
    have hneg : sgn - res = - (res - sgn) := by ring
    rw [hneg] at hd2
    exact dvd_neg.mp hd2
  obtain ⟨w120, hk⟩ := hdvd
  rcases hsgn with rfl | rfl <;> rcases hvals with h | h | h | h | h | h <;> omega
