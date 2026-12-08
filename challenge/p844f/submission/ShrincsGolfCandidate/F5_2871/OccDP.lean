import ShrincsGolfCandidate.F5_2871.OccNumeric
import ShrincsGolfCandidate.F5_2871.OccLocalTables
import ShrincsGolfCandidate.F5_2871.BgsCode

/-!
# F5_2871 12-Round Model E & Firewall Occupancy DP, Soundness, and Pricing Certificate

Defines the exact `2^224`-scaled integer DP (`f5Inside`, `f5InLower6`, `f5InUpper6`, `pBUHi`),
rational DP soundness lemmas (`scoreTerm_le`, `scoreStepG_le`, `scoreStepGL_le`, `scoreInitial_le`),
and the Pure-Additive Fermat-5 pricing theorem:
`5 * HMSG_ACCEPT_COUNT * grandUpper ≤ (2 * 2^128 - 45) * unit`.
-/

namespace ShrincsGolfCandidate.F5_2871.OccDP

open scoped BigOperators
open ShrincsGolfCandidate.F5_2871.OccNumeric
open ShrincsGolfCandidate.F5_2871.OccLocalTables
open ShrincsGolfCandidate.F5_2871.BgsCode

set_option maxRecDepth 65536
set_option exponentiation.threshold 10000

/-! ### Exact `2^224`-Scaled Integer DP Definitions -/

/-- Terminal round `11` (`shapeL`, `L = 3`, `d = 8`) starting matrix. -/
def f5TermL (q : Nat) : Mat :=
  tab (q + 1) fun z => tab (z + 1) fun m =>
    round (sum (m + 1) fun v => read (bins 8 q) m v * f5LocalGHi true m v)

/-- Terminal round `5` (`shapeG`, `L = 4`, `d = 16`) starting matrix for Upper-6 DP. -/
def f5TermG (q : Nat) : Mat :=
  tab (q + 1) fun z => tab (z + 1) fun m =>
    round (sum (m + 1) fun v => read (bins 16 q) m v * f5LocalGHi false m v)

/-- Guarded firewall transition tensor `KG` (round `5`, `shapeG`, `L = 4`). -/
def f5KernelG (q : Nat) : Tensor :=
  tab (q + 1) fun z => tab (z + 1) fun m => tab (z + 1) fun j =>
    round2 (sum (m + 1) fun v =>
      if v ≤ j then read (bins 16 q) m v * f5LocalGHi false m v * read (bins 16 q) (z - m) (j - v)
      else 0)

/-- Guardless Model E transition tensor `KGL` (`is0 = false`, rounds `1..4, 6..10`) or `K0` (`is0 = true`, round `0`). -/
def f5KernelGL (is0 : Bool) (q : Nat) : Tensor :=
  tab (q + 1) fun z => tab (z + 1) fun m => tab (z + 1) fun j =>
    round2 (sum (m + 1) fun v =>
      if v ≤ j then
        read (bins 16 q) m v * f5LocalGLHi is0 v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
      else 0)

/-- Main 12-round DP snapshot after rounds `11, 10, 9, 8, 7, 6` (used for both main DP and Lower-6!). -/
def f5State5 (q : Nat) : Mat :=
  iterate q (bins 16 q) (f5KernelGL false q) 5 (f5TermL q)

/-- Main 12-round DP state after round `0` (before initial `uInit` averaging). -/
def f5State0 (q : Nat) : Mat :=
  step q (bins 16 q) (f5KernelGL true q)
    (iterate q (bins 16 q) (f5KernelGL false q) 4
      (step q (bins 16 q) (f5KernelG q) (f5State5 q)))

/-- Main 12-round Model E DP value at `q` prior signatures in subtree `pos`. -/
def f5Inside (q : Nat) : Nat :=
  initial q (bins 16 q) (bins 2 q) (f5State0 q)

/-- Lower-6 bound extracted directly from the diagonal of `f5State5 q` (valid whenever `rowMaxOK` holds). -/
def f5InLower6 (q : Nat) : Nat :=
  round (sum (q + 1) fun z => read (bins 16 q) q z * read (f5State5 q) z z)

/-- Upper-6 DP state (`r = 5` guarded terminal → `4× KGL` → `1× K0`, 100% disjoint from `l_6..l_10`). -/
def f5UpState0 (q : Nat) : Mat :=
  step q (bins 16 q) (f5KernelGL true q)
    (iterate q (bins 16 q) (f5KernelGL false q) 4 (f5TermG q))

/-- Upper-6 Model E DP value at `q` prior signatures in subtree `pos`. -/
def f5InUpper6 (q : Nat) : Nat :=
  initial q (bins 16 q) (bins 2 q) (f5UpState0 q)

/-! ### Exact Surjection & Firewall Bottom-Up Bound `pBUHi` -/

/-- Exact surjection count `surj(k, 16)` computed via `List.foldl` for fast kernel reduction. -/
def surj16Nat (k : Nat) : Nat :=
  ((List.range 17).foldl (fun (acc : Int) j =>
    let sg : Int := if j % 2 = 1 then -1 else 1
    acc + sg * (chooseFast 16 j : Int) * (((16 - j) ^ k : Nat) : Int)) 0).toNat

/-- Upper bound `min unit (64 * ceil(p_1x(q) * unit))` on `Pr[BU_Upper | q]` and `Pr[BU_Lower | q]`. -/
def pBUHi (q : Nat) : Nat :=
  if q < 16 then 0
  else
    let num := (List.range (q + 1 - 16)).foldl (fun acc d =>
      let k := 16 + d
      acc + chooseFast q k * 240 ^ (q - k) * surj16Nat k) 0
    min unit (64 * ceilDiv (num * unit) (256 ^ q))

theorem pBUHi_le_unit (q : Nat) : pBUHi q ≤ unit := by
  unfold pBUHi; split_ifs
  · exact Nat.zero_le _
  · exact min_le_left _ _

/-! ### Exact Predicted Values (`q = 0..67`) & Pure-Additive Pricing Certificate -/

def f5PredArr : Array Nat := #[
  0, 9727681590020186349439,
  1564163516213073299997262964, 21096813945509271126855894136,
  153068138638275619911355490149, 798959805644791529628580015586,
  3364407197010199338234004818302, 12137189905606881476099818295388,
  38898606788869576484972677297542, 113447385250082913303107607049661,
  306225454540905312760977321411058, 774597601004879506130336381779567,
  1853586288183228992160696956540648, 4227375240094475725186187103125874,
  9243282439869092963484060152548635, 19470561497691621667166253476937474,
  39670261642272761378617455944867067, 78440989324543012716361396035430051,
  150955296846777630005377316748334542, 283426004823447127933115743545982185,
  520273913749360107739076437305207757, 935453745431663453648353112491370488,
  1650096675751006608463424830008435526, 2859631392180104159882229871111422377,
  4874967694291908954799583954699113932, 8184323994006038947089826410063185769,
  13545062205346295088918537649428648913, 22118738808114605806651279216326674748,
  35667856937935090515366842321832332405, 56839993952553067268815645725552860201,
  89574712665536136242488777828911066838, 139681761954285342368224306044492834176,
  215656593970014532980717370564641892404, 329822535949205953751625302821531554391,
  499919805071455985245984064923473299011, 751302179948339694536459406178653269366,
  1119955384698131724985416066508470855752, 1656620702711213134485953034121960541502,
  2432397563874537712054555823608059348652, 3546315561247528164253631354349834506614,
  5135516723098895159633222874464308834017, 7388881857796396634668360853332651406938,
  10565181571111190836153650636349857870987, 15017147002537179650995453571176568905529,
  21223254625187636807554135401508291170029, 29829524831254074768451492325170410039437,
  41704271633337638861644679692600200038292, 58009542783176507855813290693313045613708,
  80293995323864140350578343697971333784418, 110613209195418924914599539467886733235970,
  151685009728722728107473587872360682127370, 207089320145789843577110631727096742779276,
  281524484291778103451909797264122732020739, 381134992859039368697481590068909822099002,
  513929240383627491596250053945901601334251, 690310488580404371171705751999499873412206,
  923749798675311742129913509966417292745168, 1231636543031819198218883425515640075111106,
  1636350480476007833515183564192756564392950, 2166609598612725099586480594337759576954864,
  2859160370415286200989837191156680002549730, 3760892195059670178087134983671716388851836,
  4931476134400623282231300037658761682742308, 6446650258504435443411021338124191336413876,
  8402300737841017173681508459538293517683509, 10919520168249625399561674414397387965857069,
  14150863554581710375291948328423956849892928, 18288069169859073312917953594271908922686064
]

def f5Lo6Arr : Array Nat := #[
  0, 494632628375982847852286622173907587708783708,
  267592322204577975729247459629655792865531991635, 1494316073704648774637416048591797344245925108347,
  5148999357161354065516054147137315322540190896732, 13965013477779788861496667568364921222801770797694,
  32619580053957026877461732927671728203892556187730, 68647198282162796732478682964309326174495620656094,
  133640282840845551783996821841269795296368335254726, 244797539554031661262404592930457533667141884609575,
  426889515454306142300189043236630782497484212211285, 714720769423413879151625803213243754170131860097733,
  1156179348549968753142127787347871727602845883868271, 1815976859821256608175967832630997544704702379052298,
  2780196538628690264722269314210777918106208059511731, 4161782481569559453012389928085911999561060889392203,
  6107120781952590496802112705598324250419035736693537, 8803882836239606838001682267096418777734052038888743,
  12490322734763463600074131771703980664665840966745192, 17466244568493432646117808172128618511530777810940191,
  24105881834371846279368628705473844714255229563854053, 32872960064134927183262300156244874434256397304023578,
  44338245494607276146483003744034715668113499216059172, 59199917199496979326236113956453891446286749947412108,
  78307137770770147169303780780028752886798527271485757, 102687238527214372592835539667240945514773047060658404,
  133576979492392698030581813602733613383631112033994069, 172458392175328083384601577378404523733361255482514468,
  221099764654191632336118834536217587098028872664432568, 281602383752946319655317584659488786669358880288944157,
  356453708357987288639769836306141135459109514697012839, 448587711288787709807626215395041463151586054434123086,
  561453194753833342722912634373186577570319331770903317, 699090956429322476871916579114133798048132173704476582,
  866220759730309694810705802574406368606042427908565233, 1068339143038097482382793482450849556775833281295428124,
  1311829188638879405938956194259118092778263677310058567, 1604083463051758251406365342345393824614975575865789179,
  1953641436414353099884608427458827093135430143712376321, 2370342789787080618301726723591815693029282480144778506,
  2865498125770010422746500775602318123061849288128268813, 3452078709838097010637102425944199240269677799399666097,
  4144926987433369336533453104632145340711712498316797267, 4960989745251432610350471089597878619625943527040697551,
  5919575914473566482417600556108279081939722554566638583, 7042641149078723003137144097058510430760421650536917639,
  8355101453981288313539893549679636949831767942854229761, 9885178285746301781203042519775587968041558362284675734,
  11664777703206696603956697747555438834607643165955304011, 13729906306627626155039917318526618264694682210981626595,
  16121126872320258106888486940436512530645056606939339947, 18884056765000124576652132644511139213874046167500194117,
  22069912392921956282420889517684716520300815415045137702, 25736103161123619679583100508875086321010830351953391146,
  29946878576207818342092879653374746725236473083832001275, 34774032362225722901361261884382791589930453622402776543,
  40297667661659228917819947943339515597361182119246651560, 46607027618500031435351914983247700387285320355052691318,
  53801395872281362634646647630714096872893420432502876254, 61991071732935581350512215049101094974744724920547600327,
  71298425056848753107169550380330445587560560731876880209, 81859036104801471846760328167827753724582749483419508732,
  93822925932983018738282623685081076609817977583628727698, 107355883149324690818130897616767567149627513070621538654,
  122640893159422339665134856743883010292495053692980066701, 139879676329737953762046873906901877082846666438236333119,
  159294341811043640759673747502660826887342210561582850296, 181129164092687714276546200842021943410780906050021563284
]

def f5Up6Arr : Array Nat := #[
  0, 33137949487257964191089153012636173363741175,
  15657231762251818499286211275666607129882467698, 90319310258236574975051160991112248874936311072,
  320055407615412541515866058261179777638375239208, 889974338700069569769940489071874443304423896665,
  2126628130430152097465970276917970085869601140154, 4570768834107910646500385439007080213042757166783,
  9075843061931688376748549320798838123021671300193, 16938540023476194194712341826015947937656573139362,
  30068797102455837751143738180844825243008261360028, 51207891010366276189315337659516462971639644717196,
  84204615127478558760009131685725937351730245628848, 134361078652265496584162116515386318348573080737899,
  208861375570716388601391088872217888954371980228832, 317298277328110938738825479534021357798101883705779,
  472315219773913954640788268729779390421455143034084, 690383201107687050719217847682633554371863397290637,
  992734803232311420982278031998158427311831824727371, 1406480415659372032680105103507062892927017745876697,
  1965934902026494266389149745480421310060385897506152, 2714186429164505140119963309085030378918351134906227,
  3704943004047043080639444137436663932974003531663277, 5004696463286041723266117885174583214614355788455099,
  6695248263490367477921405021046543933969599948467149, 8876646461240755964645450449282817584707888287580031,
  11670588783289708808134495296273595356658698526678693, 15224352707795445136605619779410373244033518525711452,
  19715320045268210564030143270786783312525524374202526, 25356170665280465242095186085279365338941643638269214,
  32400827806330681368944039280274356169799488328567742, 41151245878756116805425363756917247129726078526502229,
  51965140874323688038430234100838991939005245313836286, 65264773484126497871952359844962820085880926912084688,
  81546905854807224713351468257241389942333435359192262, 101394064641261324429079131687936249394979684218346884,
  125487255704516273035005788953395834972432621282776914, 154620289522559701682040322086064925696183179225883212,
  189715891199186461031131463442541617852968243877336771, 231843784944820930257648881306805632504759008424559373,
  282240960140910533291149535435220674584807595353418911, 342334344666952063627550007877228076101515313415958413,
  413766131151595424456929324028478949402160452707435744, 498422023295787756859296257629413573989648337361071728,
  598462692500024251430526999602591254849101871633042074, 716358759807243196493167867216215116709068732312937680,
  854929644749956654660967192110410739998070743703214359, 1017386651171585425991672362009096177464777744686513434,
  1207380690589025281503145532751355398666219587163150551, 1429055076292271750176070128590747422556591357979741536,
  1687103856258319587563020374655289526782417828273120181, 1986836190216240993540415573322685298390547378196418563,
  2334247315968982687705807631882996444419709104285864902, 2736096692490664595528982939831022555585008199062050465,
  3199993952516748348245063246732704952629184069777750807, 3734493345474252208418298629041866124054569118359629961,
  4349197402811310010857218665927812875527989165859197417, 5054870612236170666600171053575562258742312711733281760,
  5863563945226922169128592123722929589075417216140343374, 6788751143591930093297240890232649618671833082323695996,
  7845477736019838750148884035304815423494403859341719549, 9050523824635226327308991774284620598669923725934444185,
  10422581754755579528818784239996968276335381353592931910, 11982449858516954754686739863475680292660746197138569583,
  13753243544995335897329031715732682492353699076214350323, 15760625096100321605279626091558498086253814711502367585,
  18033053619065894283119006742053280836571040468610772849, 20602056703024949171434688881106839435665219665557713354
]

def f5Predicted (q : Nat) : Nat := f5PredArr.getD q 0
def f5PredLo6 (q : Nat) : Nat := f5Lo6Arr.getD q 0
def f5PredUp6 (q : Nat) : Nat := f5Up6Arr.getD q 0

def pBUArr : Array Nat := #[
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  0, 0,
  106091148639889314455118055563112640151552000, 1747188604163177147432725477555011292495872000,
  15233630882329233612762889406653562735296512000, 93468725126610044847177863836469378219507712000,
  452768580572363714055761294761589706533634048000, 1842361898534896896236515985124022822788661248000,
  6544932284675137164499945624580571815485636608000, 20835462676746481250826625916833998666159095808000,
  60562251161803152202720258237456967872114851840000, 162999595174989671081402772521590446819398123520000,
  410635318372015435654620775832920616823863377920000, 976637090719094166591906546008061722343946321920000,
  2208133071322073953368909872912123147531704074240000, 4773144016500205900800325826919844445674864803840000,
  9911327212057904966193494117256914812888245668640000, 19849323579634350845980407180832115705766263474265024,
  38470565900350616964813230438355550362151547105012928, 72369548805048321403415727553812024515528966353662976,
  132475007222844897160967677705211736667253072357172480, 236499089245658343065978695234426458760537662751347968,
  412565071091634931876236597677212889658934417786878592, 704489890781917647680575057975655704666052715207681728,
  1179356107873950397488286700503371306617232933731947776, 1938208124730228011902832090265072084968725602265733888,
  3130957953660218453386326054680218459071110914564150144, 4976895895775420741864950864169034910193393227672753408,
  7792581765919021109514189443018778851233046896381473344, 12029354496019531017191762050540152259632685435017962752,
  18323255043467187060771798307475561375766590300860733632, 27560823738700965923145709988411844764474527720896342528,
  40965024009191369958264729183211051832804781604908971328, 60206476565187763196438165517907353980263442077528777280,
  87546279633563624089707283888838562159956870879826388736, 126017960922262936098548480357514178615780040111342389888,
  179657576130064367800679126055107075921906966840380339904, 253792658573858856207646499622277606203937519367178961472,
  355402657562304412289927170217948753893119007433077400384, 493565703181981803285644260129748607078427457780453564096,
  680009026778396922201615601363111109216501842688632362304, 929783175021293644602327889455087221301336933820633841792,
  1262083307151474308823678493598732115943669633818440994944, 1701244386494678353336667763219034439864168592435538252352,
  2277940995708870191749217023795589575174154873905742782400, 3030626847899626250231004074062970231889137938886936870592,
  4007253860214850143471753091674887220233920217957693558208, 5267315930295231811326394480625877543295674507373616693376,
  6884268336278171770583262531278569154965218718047164829760, 8948379994806242699858800959691824564431216157289422758656,
  11570082684977891421259983023639703356126652459370337089664, 14883888804938058998713359979486191706982600737353661970176,
  19052957296430084927832740400669500330810442591336325044416, 24274396074569058950032566412147043697387485137664406179840
]

theorem pBUArr_eq : (List.range (Q_CUT + 1)).all (fun q => decide (pBUArr.getD q 0 = pBUHi q)) = true := by
  decide +kernel

theorem pBUArr_spec {q : Nat} (hq : q ≤ Q_CUT) : pBUArr.getD q 0 = pBUHi q :=
  of_decide_eq_true (List.all_eq_true.mp pBUArr_eq q (List.mem_range.mpr (by omega)))

def f5Upper : Nat :=
  sum (Q_CUT + 1) (fun q => round (massT37 q * f5Predicted q)) + tail68

def buUpperTerm : Nat :=
  sum (Q_CUT + 1 - 16) (fun d => let q := 16 + d; round2 (massT37 q * pBUArr.getD q 0 * f5PredLo6 q))

def buLowerTerm : Nat :=
  sum (Q_CUT + 1 - 16) (fun d => let q := 16 + d; round2 (massT37 q * pBUArr.getD q 0 * f5PredUp6 q))

def buBothTerm : Nat :=
  sum (Q_CUT + 1 - 16) (fun d => let q := 16 + d; round2 (massT37 q * pBUArr.getD q 0 * pBUArr.getD q 0))

def grandUpper : Nat := f5Upper + buUpperTerm + buLowerTerm + buBothTerm

theorem f5_checked_f5Upper : f5Upper = 1478637062418489230188599439612638 := by decide +kernel
theorem f5_checked_buUpper : buUpperTerm = 3944065051253150599549306948399 := by decide +kernel
theorem f5_checked_buLower : buLowerTerm = 344381080716063458799155335264 := by decide +kernel
theorem f5_checked_buBoth  : buBothTerm  = 47188816223733361586061251369 := by decide +kernel

theorem f5_checked_grand_upper : grandUpper = 1482972697366682177608533963147670 := by
  unfold grandUpper
  rw [f5_checked_f5Upper, f5_checked_buUpper, f5_checked_buLower, f5_checked_buBoth]

/-- Exact Radix-35 pure-additive coverage numerator (`2 * 2^128 - (64 * (q128 + 1) + 4)` = `Rates.rLoWeight`). -/
abbrev rLoWeight35 : Nat := 2 * 2 ^ 128 - (64 * (9722353340598241813239274498050520327 + 1) + 4)

/-- Exact Pure-Additive Radix-35 pricing certificate (`coverageRisk = rLoWeight35 / 2^256`). -/
theorem f5_priced : HMSG_ACCEPT_COUNT * grandUpper ≤ rLoWeight35 * unit := by
  rw [f5_checked_grand_upper]
  decide +kernel

/-! ### Exact Rational DP Operators & Soundness Lemmas -/

def scoreTerm (d : Nat) (loc : Nat → Nat → ℚ) (m : Nat) : ℚ :=
  ∑ v ∈ Finset.range (m + 1), binomPmf (1 / (d : ℚ)) m v * loc m v

def scoreStepG (loc : Nat → Nat → ℚ) (old : Nat → Nat → ℚ) (q z m : Nat) : ℚ :=
  ∑ v ∈ Finset.range (m + 1),
    binomPmf (1 / 16) m v * loc m v *
      ∑ a ∈ Finset.range (z - m + 1),
        binomPmf (1 / 16) (z - m) a *
          ∑ b ∈ Finset.range (q - z + 1),
            binomPmf (1 / 16) (q - z) b * old (v + a + b) (v + a)

def scoreStepGL (loc : Nat → Nat → Nat → ℚ) (old : Nat → Nat → ℚ) (q z m : Nat) : ℚ :=
  ∑ v ∈ Finset.range (m + 1),
    binomPmf (1 / 16) m v *
      ∑ a ∈ Finset.range (z - m + 1),
        binomPmf (1 / 16) (z - m) a * loc v (m - v) (z - m - a) *
          ∑ b ∈ Finset.range (q - z + 1),
            binomPmf (1 / 16) (q - z) b * old (v + a + b) (v + a)

def scoreInitial (old : Nat → Nat → ℚ) (q : Nat) : ℚ :=
  ∑ z ∈ Finset.range (q + 1),
    binomPmf (1 / 16) q z *
      ∑ m ∈ Finset.range (z + 1),
        binomPmf (1 / 2) z m * old z m

theorem scoreTerm_le (isL : Bool) (d q z m : Nat) (hd : d = if isL then 8 else 16)
    (hz : z ≤ q) (hm : m ≤ z) {loc : Nat → Nat → ℚ}
    (h0 : ∀ v ≤ m, 0 ≤ loc m v) (hloc : ∀ v ≤ m, loc m v ≤ interp (f5LocalGHi isL m v)) :
    scoreTerm d loc m ≤ interp (read (if isL then f5TermL q else f5TermG q) z m) := by
  have hd1 : 1 ≤ d := by subst hd; cases isL <;> decide
  have hm' : m ≤ q := le_trans hm hz
  have hread : read (if isL then f5TermL q else f5TermG q) z m =
      round (sum (m + 1) fun v => bin d m v * f5LocalGHi isL m v) := by
    cases isL
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, f5TermG]
      change ((tab (q + 1) _).getD z #[]).getD m 0 = _
      rw [tab_get _ _ _ (Nat.lt_succ_of_le hz), tab_get _ _ _ (Nat.lt_succ_of_le hm)]
      congr 1; apply list_sum_congr; intro v hv
      have hv' := List.mem_range.mp hv; rw [read_bins _ _ _ _ hm' (by omega)]
    · simp only [hd, ↓reduceIte, f5TermL]
      change ((tab (q + 1) _).getD z #[]).getD m 0 = _
      rw [tab_get _ _ _ (Nat.lt_succ_of_le hz), tab_get _ _ _ (Nat.lt_succ_of_le hm)]
      congr 1; apply list_sum_congr; intro v hv
      have hv' := List.mem_range.mp hv; rw [read_bins _ _ _ _ hm' (by omega)]
  rw [hread]
  unfold scoreTerm
  exact sum_mul_round
    (fun v _ => binomPmf_inv_nonneg d m v hd1)
    (fun v hv => h0 v (by omega))
    (fun v hv => bin_spec d m v hd1 (by omega))
    (fun v hv => hloc v (by omega))

private theorem reindex_va_sum (z m : Nat) (hm : m ≤ z) (F : Nat → Nat → ℚ) (G : Nat → ℚ) :
    (∑ v ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (z - m + 1), F v a * G (v + a)) =
      ∑ j ∈ Finset.range (z + 1),
        (∑ v ∈ Finset.range (m + 1), if v ≤ j ∧ j - v ≤ z - m then F v (j - v) else 0) * G j := by
  simp_rw [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro v hv
  have hv' : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  have hsplit : (∑ j ∈ Finset.range (z + 1),
      (if v ≤ j ∧ j - v ≤ z - m then F v (j - v) else 0) * G j) =
      ∑ j ∈ (Finset.range (z + 1)).filter (fun j => v ≤ j ∧ j - v ≤ z - m), F v (j - v) * G j := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
  rw [hsplit]
  refine (Finset.sum_bij (fun a _ => v + a) ?_ ?_ ?_ ?_)
  · intro a ha; have ha' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  · intro a₁ _ a₂ _ h; omega
  · intro j hj
    have hj' := Finset.mem_filter.mp hj
    exact ⟨j - v, Finset.mem_range.mpr (by omega), by omega⟩
  · intro a _; rw [Nat.add_sub_cancel_left]

theorem scoreStepG_le (q z m : Nat) (hz : z ≤ q) (hm : m ≤ z)
    {loc : Nat → Nat → ℚ} {old : Nat → Nat → ℚ} {oldMat : Mat}
    (hloc0 : ∀ v ≤ m, 0 ≤ loc m v)
    (hloc : ∀ v ≤ m, loc m v ≤ interp (f5LocalGHi false m v))
    (hold0 : ∀ z' ≤ q, ∀ m' ≤ z', 0 ≤ old z' m')
    (hold : ∀ z' ≤ q, ∀ m' ≤ z', old z' m' ≤ interp (read oldMat z' m')) :
    scoreStepG loc old q z m ≤ interp (read (step q (bins 16 q) (f5KernelG q) oldMat) z m) := by
  let tmpQ (j : Nat) : ℚ :=
    ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b * old (j + b) j
  let tmpN (j : Nat) : Nat :=
    round (sum (q - z + 1) fun b => read (bins 16 q) (q - z) b * read oldMat (j + b) j)
  have htmp0 (j : Nat) (hj : j ≤ z) : 0 ≤ tmpQ j :=
    Finset.sum_nonneg fun b hb => by
      have hb' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      exact mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (hold0 (j + b) (by omega) j (by omega))
  have htmp (j : Nat) (hj : j ≤ z) : tmpQ j ≤ interp (tmpN j) := by
    unfold tmpQ tmpN
    refine sum_mul_round
      (fun b _ => binomPmf_inv_nonneg 16 _ _ (by decide))
      (fun b hb => hold0 (j + b) (by omega) j (by omega))
      (fun b hb => by
        rw [read_bins 16 q (q - z) b (by omega) (by omega)]
        exact bin_spec 16 (q - z) b (by decide) (by omega))
      (fun b hb => hold (j + b) (by omega) j (by omega))
  have hrew : scoreStepG loc old q z m =
      ∑ j ∈ Finset.range (z + 1),
        (∑ v ∈ Finset.range (m + 1),
          if v ≤ j ∧ j - v ≤ z - m then
            binomPmf (1 / 16) m v * loc m v * binomPmf (1 / 16) (z - m) (j - v)
          else 0) * tmpQ j := by
    rw [← reindex_va_sum z m hm (fun v a => binomPmf (1 / 16) m v * loc m v * binomPmf (1 / 16) (z - m) a) tmpQ]
    unfold scoreStepG
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    simp only [tmpQ]; ring
  rw [hrew]
  have hstep_read : read (step q (bins 16 q) (f5KernelG q) oldMat) z m =
      round (sum (z + 1) fun j => read ((f5KernelG q).getD z #[]) m j * tmpN j) := by
    simp only [step, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz), tab_get _ _ _ (Nat.lt_succ_of_le hm)]
    congr 1; apply list_sum_congr; intro j hj
    have hj' := List.mem_range.mp hj
    rw [tab_get _ _ _ hj']; rfl
  rw [hstep_read]
  refine sum_mul_round
    (fun j _ => Finset.sum_nonneg fun v hv => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (hloc0 v (by have := Finset.mem_range.mp hv; omega)))
          (binomPmf_inv_nonneg 16 _ _ (by decide))
      · exact le_rfl)
    (fun j hj => htmp0 j (by omega))
    (fun j hj => ?_)
    (fun j hj => htmp j (by omega))
  have hj' : j ≤ z := by omega
  have hk_read : read ((f5KernelG q).getD z #[]) m j =
      round2 (sum (m + 1) fun v =>
        if v ≤ j then read (bins 16 q) m v * f5LocalGHi false m v * read (bins 16 q) (z - m) (j - v) else 0) := by
    simp only [f5KernelG, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz),
      tab_get _ _ _ (Nat.lt_succ_of_le hm), tab_get _ _ _ (Nat.lt_succ_of_le hj')]
  rw [hk_read]
  have hsum_le :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j ∧ j - v ≤ z - m then
          binomPmf (1 / 16) m v * loc m v * binomPmf (1 / 16) (z - m) (j - v)
        else 0) ≤
      ∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (f5LocalGHi false m v) * interp (read (bins 16 q) (z - m) (j - v))
        else 0 := by
    apply Finset.sum_le_sum; intro v hv
    have hv' : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    by_cases hvj : v ≤ j
    · by_cases hzm : j - v ≤ z - m
      · rw [if_pos ⟨hvj, hzm⟩, if_pos hvj, read_bins 16 q m v (by omega) hv',
          read_bins 16 q (z - m) (j - v) (by omega) hzm]
        exact mul_le_mul
          (mul_le_mul (bin_spec 16 m v (by decide) hv') (hloc v hv') (hloc0 v hv') (interp_nonneg _))
          (bin_spec 16 (z - m) (j - v) (by decide) hzm)
          (binomPmf_inv_nonneg 16 _ _ (by decide))
          (mul_nonneg (interp_nonneg _) (interp_nonneg _))
      · rw [if_neg (by omega), if_pos hvj]
        exact mul_nonneg (mul_nonneg (interp_nonneg _) (interp_nonneg _)) (interp_nonneg _)
    · rw [if_neg (by omega), if_neg hvj]
  refine hsum_le.trans ?_
  have hcast :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (f5LocalGHi false m v) * interp (read (bins 16 q) (z - m) (j - v))
        else 0) =
      ((sum (m + 1) fun v =>
        if v ≤ j then read (bins 16 q) m v * f5LocalGHi false m v * read (bins 16 q) (z - m) (j - v) else 0 : Nat) : ℚ) /
        ((unit : ℚ) * (unit : ℚ)) / (unit : ℚ) := by
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> simp [interp] <;> ring
  rw [hcast]
  exact interp_round2 _

theorem scoreStepGL_le (is0 : Bool) (q z m : Nat) (hz : z ≤ q) (hm : m ≤ z)
    {loc : Nat → Nat → Nat → ℚ} {old : Nat → Nat → ℚ} {oldMat : Mat}
    (hloc0 : ∀ v ≤ m, ∀ u ≤ z - m, 0 ≤ loc v (m - v) u)
    (hloc : ∀ v ≤ m, ∀ u ≤ z - m, loc v (m - v) u ≤ interp (f5LocalGLHi is0 v (m - v) u))
    (hold0 : ∀ z' ≤ q, ∀ m' ≤ z', 0 ≤ old z' m')
    (hold : ∀ z' ≤ q, ∀ m' ≤ z', old z' m' ≤ interp (read oldMat z' m')) :
    scoreStepGL loc old q z m ≤ interp (read (step q (bins 16 q) (f5KernelGL is0 q) oldMat) z m) := by
  let tmpQ (j : Nat) : ℚ :=
    ∑ b ∈ Finset.range (q - z + 1), binomPmf (1 / 16) (q - z) b * old (j + b) j
  let tmpN (j : Nat) : Nat :=
    round (sum (q - z + 1) fun b => read (bins 16 q) (q - z) b * read oldMat (j + b) j)
  have htmp0 (j : Nat) (hj : j ≤ z) : 0 ≤ tmpQ j :=
    Finset.sum_nonneg fun b hb => by
      have hb' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      exact mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide)) (hold0 (j + b) (by omega) j (by omega))
  have htmp (j : Nat) (hj : j ≤ z) : tmpQ j ≤ interp (tmpN j) := by
    unfold tmpQ tmpN
    refine sum_mul_round
      (fun b _ => binomPmf_inv_nonneg 16 _ _ (by decide))
      (fun b hb => hold0 (j + b) (by omega) j (by omega))
      (fun b hb => by
        rw [read_bins 16 q (q - z) b (by omega) (by omega)]
        exact bin_spec 16 (q - z) b (by decide) (by omega))
      (fun b hb => hold (j + b) (by omega) j (by omega))
  have hrew : scoreStepGL loc old q z m =
      ∑ j ∈ Finset.range (z + 1),
        (∑ v ∈ Finset.range (m + 1),
          if v ≤ j ∧ j - v ≤ z - m then
            binomPmf (1 / 16) m v * loc v (m - v) (z - m - (j - v)) * binomPmf (1 / 16) (z - m) (j - v)
          else 0) * tmpQ j := by
    rw [← reindex_va_sum z m hm (fun v a => binomPmf (1 / 16) m v * loc v (m - v) (z - m - a) * binomPmf (1 / 16) (z - m) a) tmpQ]
    unfold scoreStepGL
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    simp only [tmpQ]; ring
  rw [hrew]
  have hstep_read : read (step q (bins 16 q) (f5KernelGL is0 q) oldMat) z m =
      round (sum (z + 1) fun j => read ((f5KernelGL is0 q).getD z #[]) m j * tmpN j) := by
    simp only [step, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz), tab_get _ _ _ (Nat.lt_succ_of_le hm)]
    congr 1; apply list_sum_congr; intro j hj
    have hj' := List.mem_range.mp hj
    rw [tab_get _ _ _ hj']; rfl
  rw [hstep_read]
  refine sum_mul_round
    (fun j _ => Finset.sum_nonneg fun v hv => by
      split_ifs with hcond
      · exact mul_nonneg (mul_nonneg (binomPmf_inv_nonneg 16 _ _ (by decide))
          (hloc0 v (by have := Finset.mem_range.mp hv; omega) _ (by omega)))
          (binomPmf_inv_nonneg 16 _ _ (by decide))
      · exact le_rfl)
    (fun j hj => htmp0 j (by omega))
    (fun j hj => ?_)
    (fun j hj => htmp j (by omega))
  have hj' : j ≤ z := by omega
  have hk_read : read ((f5KernelGL is0 q).getD z #[]) m j =
      round2 (sum (m + 1) fun v =>
        if v ≤ j then
          read (bins 16 q) m v * f5LocalGLHi is0 v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
        else 0) := by
    simp only [f5KernelGL, OccNumeric.read, tab_get _ _ _ (Nat.lt_succ_of_le hz),
      tab_get _ _ _ (Nat.lt_succ_of_le hm), tab_get _ _ _ (Nat.lt_succ_of_le hj')]
  rw [hk_read]
  have hsum_le :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j ∧ j - v ≤ z - m then
          binomPmf (1 / 16) m v * loc v (m - v) (z - m - (j - v)) * binomPmf (1 / 16) (z - m) (j - v)
        else 0) ≤
      ∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (f5LocalGLHi is0 v (m - v) (z - m - (j - v))) *
            interp (read (bins 16 q) (z - m) (j - v))
        else 0 := by
    apply Finset.sum_le_sum; intro v hv
    have hv' : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    by_cases hvj : v ≤ j
    · by_cases hzm : j - v ≤ z - m
      · rw [if_pos ⟨hvj, hzm⟩, if_pos hvj, read_bins 16 q m v (by omega) hv',
          read_bins 16 q (z - m) (j - v) (by omega) hzm]
        exact mul_le_mul
          (mul_le_mul (bin_spec 16 m v (by decide) hv') (hloc v hv' _ (by omega))
            (hloc0 v hv' _ (by omega)) (interp_nonneg _))
          (bin_spec 16 (z - m) (j - v) (by decide) hzm)
          (binomPmf_inv_nonneg 16 _ _ (by decide))
          (mul_nonneg (interp_nonneg _) (interp_nonneg _))
      · rw [if_neg (by omega), if_pos hvj]
        exact mul_nonneg (mul_nonneg (interp_nonneg _) (interp_nonneg _)) (interp_nonneg _)
    · rw [if_neg (by omega), if_neg hvj]
  refine hsum_le.trans ?_
  have hcast :
      (∑ v ∈ Finset.range (m + 1),
        if v ≤ j then
          interp (read (bins 16 q) m v) * interp (f5LocalGLHi is0 v (m - v) (z - m - (j - v))) *
            interp (read (bins 16 q) (z - m) (j - v))
        else 0) =
      ((sum (m + 1) fun v =>
        if v ≤ j then
          read (bins 16 q) m v * f5LocalGLHi is0 v (m - v) (z - m - (j - v)) * read (bins 16 q) (z - m) (j - v)
        else 0 : Nat) : ℚ) / ((unit : ℚ) * (unit : ℚ)) / (unit : ℚ) := by
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> simp [interp] <;> ring
  rw [hcast]
  exact interp_round2 _

theorem scoreInitial_le (q : Nat) {old : Nat → Nat → ℚ} {oldMat : Mat}
    (hold0 : ∀ z ≤ q, ∀ m ≤ z, 0 ≤ old z m)
    (hold : ∀ z ≤ q, ∀ m ≤ z, old z m ≤ interp (read oldMat z m)) :
    scoreInitial old q ≤ interp (initial q (bins 16 q) (bins 2 q) oldMat) := by
  have hsum_le :
      scoreInitial old q ≤
        ∑ z ∈ Finset.range (q + 1),
          ∑ m ∈ Finset.range (z + 1),
            interp (read (bins 16 q) q z) * interp (read (bins 2 q) z m) * interp (read oldMat z m) := by
    unfold scoreInitial
    apply Finset.sum_le_sum; intro z hz
    have hz' : z ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro m hm
    have hm' : m ≤ z := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← mul_assoc, read_bins 16 q q z le_rfl hz', read_bins 2 q z m hz' hm']
    exact mul_le_mul
      (mul_le_mul (bin_spec 16 q z (by decide) hz') (bin_spec 2 z m (by decide) hm')
        (binomPmf_inv_nonneg 2 z m (by decide)) (interp_nonneg _))
      (hold z hz' m hm')
      (hold0 z hz' m hm')
      (mul_nonneg (interp_nonneg _) (interp_nonneg _))
  refine hsum_le.trans ?_
  have hcast :
      (∑ z ∈ Finset.range (q + 1),
        ∑ m ∈ Finset.range (z + 1),
          interp (read (bins 16 q) q z) * interp (read (bins 2 q) z m) * interp (read oldMat z m)) =
      ((sum (q + 1) fun z => sum (z + 1) fun m =>
        read (bins 16 q) q z * read (bins 2 q) z m * read oldMat z m : Nat) : ℚ) /
        ((unit : ℚ) * (unit : ℚ)) / (unit : ℚ) := by
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro z _
    rw [sum_eq, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    apply Finset.sum_congr rfl; intro m _
    simp only [interp, Nat.cast_mul]; ring
  rw [hcast]
  exact interp_round2 _

end ShrincsGolfCandidate.F5_2871.OccDP
