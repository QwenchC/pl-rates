import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z040 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x80cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffb6198b4a87ffffffffffffffffffffffffeca5dcef27b800000000000000000000003cb4b307cc6b27ffffffffffffffffffffc58bb0a5cf57f358000000000000000000219a63c296e22edf87fffffffffffffffffa0054f5acee8b901b07fffffffffffffff378af2cee246cc726e29800000000000012e709dcd614fe414a304d27fffffffffff0649341b980188028065c976800000000069de37d44ce31144fbd1cfda1480000000441e1b154b8bf3d6c7861cd7dcb87fffff3e069ed9db95185c540082e03f73e18000b28123bfda5a267e886290a1a773db5c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x11476ea2cd05ea36a04bd477d4d97c8d5
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffe457c0003800000000000000000000000000d607c70de800000000000000000000000e4c8840465827ffffffffffffffffffffeea17f6cd23785c80000000000000000000c6d4abab6b8b3d277fffffffffffffffffb6268bdb688620a8817fffffffffffffffdf5dc95d5132ee707eb0800000000000005d4d1f6cd33ffa3dd860547fffffffffff906bfc34d994316b3b050ffd800000000057539c39699cf66094b96f181d7fffffffff6e6e3d75b410e8933f00b4f5307fffff7d7bc497d018e43192c456b16bff027ffffffc3bea8f783acd4282462d343883e4, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000257fffffffffffffffffffffffffffffff362c8000000000000000000000000000012e4a487ffffffffffffffffffffffffffeb8f697d180000000000000000000000000593929d41b800000000000000000000001e9eaa07d0e5b8000000000000000000002b100fc49641bc7⟩,53,76,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe040 : confirms patch040 z040 indicator .neg=true := by decide +kernel
lemma cell040 : Plane.Sweep system tests (Passed indicator .neg system tests) patch040 patch040 :=
  cell small checked040 rfl rfl probe040
def z041 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x81cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffbfb16d8eb7ffffffffffffffffffffffffe969625ef29800000000000000000000003bcd9d5efe70b7ffffffffffffffffffffc7e659e0ce316e980000000000000000001f96ebb7b55f7ce9b7fffffffffffffffffb050c137b26bbb69177fffffffffffffff3524b660d6668fcabdce8000000000000129b673c18029dbfa6ffc9d7fffffffffff0c259bc6c91c721303cbad30800000000066031d55156628a3f9b3c35b9c800000004555e738a0c127d5f51221b638d17fffff3e9014c9b5f74cd29d2f65f43a089b8000b1bf6ee5b4f9b7562f2273e787c28903
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x112bd5e8a1248554689bcb21d48022d54
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffe71e249257ffffffffffffffffffffffffff98e796100800000000000000000000000e581219f86e87ffffffffffffffffffffef27437fc286c9680000000000000000000bd915c91949afbdb7fffffffffffffffffbc238dc0f3db6546a37fffffffffffffffdd4cdad4c2acef72e4ae800000000000005cbbfd90b7b1cfdf10fef87fffffffffff9210a4ac7713ca39fc1253678000000000559893ebd846ca2da66cfc46f78000000000935dcc185eb32e9d814d23bd777fffff7d7bc98e3723e80a2bc760804ee0227ffffffad1dfa01d1773d1d89e80564e96b5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000002b7fffffffffffffffffffffffffffffff36ca8000000000000000000000000000012a7b147ffffffffffffffffffffffffffebe668bff8000000000000000000000000054707c09b6800000000000000000000001e9357283c6c18000000000000000000002b2ea810b23a613⟩,25,36,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe041 : confirms patch041 z041 indicator .neg=true := by decide +kernel
lemma cell041 : Plane.Sweep system tests (Passed indicator .neg system tests) patch041 patch041 :=
  cell small checked041 rfl rfl probe041
def z042 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x82cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffc88a7881c7ffffffffffffffffffffffffe69b83d481b800000000000000000000003ac556ff622ea7ffffffffffffffffffffca375259c8e9fab80000000000000000001da878fd5ecdfe4f47fffffffffffffffffbf9fbc05dcb4a25d3c7fffffffffffffff332d104d85df223e047e8000000000000124ef3381b916a635d130697fffffffffff11ea3ed3c840c972e1359cd48000000000623f45011ccf0960dff4bc849c80000000468245077e03ba0d01049e49a7ca7fffff3f1beed7e1742b684fea8be1802bbd8000b0fe44b576542b8b176dc2e720860d32
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x111073c4b0d3f5aa84b28ca1a044d50cb
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffe9b5d6fa37fffffffffffffffffffffffffe7b3d16142800000000000000000000000e572b34be09e7ffffffffffffffffffffefacfebd40fefb480000000000000000000b499bd4c876909d57fffffffffffffffffc1d9563d60aa04ae407fffffffffffffffdb621c8ac6cdbd736c8d800000000000005c21c2976cf65e1b664e687fffffffffff93b0b5d6b2f956a56fb694e5800000000053e37746fd56f35952f32f578d8000000001b51b5ba1e2e95559878784d0ac7fffff7d7e1407caf0df45d7b0e8e0534f0780000000f77eb2d21e45e2be0bcdf369b0d7, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000317fffffffffffffffffffffffffffffff378780000000000000000000000000000126aea87ffffffffffffffffffffffffffec3d310cb800000000000000000000000004fad13dfe6800000000000000000000001e860f180b8a78000000000000000000002b4d34709461ae4⟩,56,81,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe042 : confirms patch042 z042 indicator .neg=true := by decide +kernel
lemma cell042 : Plane.Sweep system tests (Passed indicator .neg system tests) patch042 patch042 :=
  cell small checked042 rfl rfl probe042
def z043 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x83cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffd0ae3bec67ffffffffffffffffffffffffe433888d1df8000000000000000000000039a0703bd688b7ffffffffffffffffffffcc7d654b2cd7b8280000000000000000001bceaecd0e24d386f7fffffffffffffffffcdfcabafb611c79d3a7fffffffffffffff319d3de84f4838f7d0be80000000000001201d6027ac90aa373906987fffffffffff1796e22c38a428b9f765ccba80000000005e924f4b8dd30c52296275ef108000000047a379b94ce36755398b45350a467fffff3faa166d1c4c34693c393d6d2556b88000b03da787e5907fccda062ae3c79f6400
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x10f5480009c17cab9505862456712dce2
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffec221296b7fffffffffffffffffffffffffd7b5fe82f3800000000000000000000000e49cd32c24c27fffffffffffffffffffff03382883e828e780000000000000000000abe1c704102ce4437fffffffffffffffffc74c65ab2cbfad85077fffffffffffffffd9a097de156025c1963c800000000000005b774b25b8c8fb35495cf67fffffffffff955220af3b52400260c8c608800000000052345b8631a7567b6dcd93db408000000002ceeeadb011c81c3869d6d74ddf7fffff7d82999af1f328766d9219f6120abd7ffffffc45f9cfca83a738ae2776754423eb, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000367fffffffffffffffffffffffffffffff386d80000000000000000000000000000122e1827ffffffffffffffffffffffffffec920dd2e800000000000000000000000004b12092c73800000000000000000000001e7a01106483e8000000000000000000002b6bb44b472afd9⟩,42,61,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe043 : confirms patch043 z043 indicator .neg=true := by decide +kernel
lemma cell043 : Plane.Sweep system tests (Passed indicator .neg system tests) patch043 patch043 :=
  cell small checked043 rfl rfl probe043
def z044 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x84cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffd82646ef37ffffffffffffffffffffffffe2292a93a908000000000000000000000038631bee4f1ad7ffffffffffffffffffffceb789bb2aebbd080000000000000000001a09264d1e2e3603d7fffffffffffffffffdb71cb2730277293aa7fffffffffffffff306ec4cf848a2d3537b2800000000000011b4355167b94edb52e59247fffffffffff1d2b56e540a2fcc54648d50380000000005afbdbd3d2ea9f06d9a680667b8000000048b9c96586a4523097e2961e850b7fffff403a757b740c9580a0a33ed07369798000af7d999f776b956bd23f03a53b9c98c1
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x10da5260976b316b0b67ad23eb91a683a
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffee62bed077fffffffffffffffffffffffffc96b861867800000000000000000000000e32e882056f97fffffffffffffffffffff0b8b2d76a070e880000000000000000000a3791ad49292d8f67fffffffffffffffffcc7c09dd4ce5d1ed0b7fffffffffffffffd7fff740160a5fb1881f800000000000005ac80bce62a27760404b9b7fffffffffff96ec9cb1089bd0d58d509f518000000000508afced23cd3eac25c1f990858000000003e743ecff75e233448101e5098b7fffff7d8950394b629a40e5da350837d45a80000005376f5f99baf6e46f078a31d6185a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000003b7fffffffffffffffffffffffffffffff39688000000000000000000000000000011f19767ffffffffffffffffffffffffffece743f60800000000000000000000000004670ea8298800000000000000000000001e6af5c5045da8000000000000000000002b8a26f7858aec9⟩,61,89,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe044 : confirms patch044 z044 indicator .neg=true := by decide +kernel
lemma cell044 : Plane.Sweep system tests (Passed indicator .neg system tests) patch044 patch044 :=
  cell small checked044 rfl rfl probe044
def z045 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x85cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffdefc156517ffffffffffffffffffffffffe07496460ce8000000000000000000000037113464d46347ffffffffffffffffffffd0e4deeda3eb14a80000000000000000001857700acf1c371497fffffffffffffffffe8091fbc0c85aa530f7fffffffffffffff2f9b7184df56e935754d80000000000001166347a863057d5a4c61cc7fffffffffff22a7797d2eca9bc4f63aca168000000000577b8994bcdbead418d33a33998000000049c57701807a764491c86e8e1f457fffff40ccf67c03633afa3d7e316658a8448000aebe1d28d666c6febae9e4cd0b0feccc
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x10bf92a94ebd2be5fa36306247a915da9
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffff07b66fe57fffffffffffffffffffffffffbcc169b690800000000000000000000000e11ced296b877fffffffffffffffffffff13de220ec6b1fb800000000000000000009b4fd6679fe3261e7fffffffffffffffffd16ce5b1596de8ec157fffffffffffffffd6857df7a161fedfa05c800000000000005a09cf5e207db6a117ac927fffffffffff9888461f92a940a41c9f329a80000000004ee7a8b6fab7781a8ee75aa45c8000000004f78366a5447e02829894f44e8d7fffff7d922df34febbd8bcbf2c50f0764cb800000022daa21f686354323dc4e120d484a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000003f7fffffffffffffffffffffffffffffff3a888000000000000000000000000000011b52087ffffffffffffffffffffffffffed3a718608000000000000000000000000041f97e5e84800000000000000000000001e5d5f900e9518000000000000000000002ba88bcf980468d⟩,43,63,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe045 : confirms patch045 z045 indicator .neg=true := by decide +kernel
lemma cell045 : Plane.Sweep system tests (Passed indicator .neg system tests) patch045 patch045 :=
  cell small checked045 rfl rfl probe045
def z046 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x86cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffe539001ea7ffffffffffffffffffffffffdf0e690ca908000000000000000000000035ae4044b35f47ffffffffffffffffffffd304a9072cf689f800000000000000000016b915552aa2ad66f7ffffffffffffffffff3cc75274b40078bbd7fffffffffffffff2f1d55e7d4b15f16456780000000000001117f48d38ce9d77b6583ee7fffffffffff280b31216d3e412c4cab611e80000000005410f710b0850114c564b8c660800000004ac6c45ec0bb4ca7eaa45610ea0b7fffff4161846cac15ca79f720ba3dec10748000adff343b68b24bbadbb1c339c60938b9
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x10a5089a58267de0ef76d7e64e477c5d4
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffff26c98fc37fffffffffffffffffffffffffb1902a46bc800000000000000000000000de90766eac8b7fffffffffffffffffffff1c1571f26e816f800000000000000000009371f4fd63bf5df57fffffffffffffffffd61f4973291bed200e7fffffffffffffffd529a4cc405c62b2e24980000000000000594670b0555e8a213a4c2e7fffffffffff9a1e26887924408d47dec2d780000000004d49fb1cbec2b9874b16c7f2b7800000000605436219fcff6d073eab77f1417fffff7d9d28a774653e92432c7ccdeb830f800000086fa823978b521e186d38f98ce83d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000437fffffffffffffffffffffffffffffff3bbe800000000000000000000000000001178fa97ffffffffffffffffffffffffffed8d91ce2800000000000000000000000003d8451e49b800000000000000000000001e4d90c4d0f848000000000000000000002bc6e24c6b0e0ad⟩,53,78,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe046 : confirms patch046 z046 indicator .neg=true := by decide +kernel
lemma cell046 : Plane.Sweep system tests (Passed indicator .neg system tests) patch046 patch046 :=
  cell small checked046 rfl rfl probe046
def z047 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x87cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffeae62fadb7ffffffffffffffffffffffffddefaf642cf80000000000000000000000343d775bb7fcb7ffffffffffffffffffffd5164de0a05b4838000000000000000000152d997a7e38097c47ffffffffffffffffffec55a3c9ee72468737fffffffffffffff2eeec796862228df2375800000000000010c9946c5713884fb9837ee7fffffffffff2d566efc95d8942fa6a3b3e1800000000050bbc27afcc4d0a04008e61d5f800000004bbdf229d44cdc19dbbec34dd8237fffff41f80acdce24aa5705994865aea4e08000ad40e0d9d3d0126df33f0314889a7db9
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x108ab3f1382f7681ba062fbe1c4470c09
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffff43990d957fffffffffffffffffffffffffa7cd7fdf6b800000000000000000000000db772c6268bd7fffffffffffffffffffff244a0efaa145a2800000000000000000008bceaf40050101db7fffffffffffffffffda96e37ff5d67067827fffffffffffffffd3f38999c65bf8a25b46800000000000005871c309a912bc958405907fffffffffff9bb782a2f9bdc6a3deebe3d980000000004bb2aa7b01449a7f0a856c50e6800000000708958c93d390d2a9f6421f3da27fffff7daa36ef22f6789a88f3c907328ba47ffffff92caa882b3c607a33a9ccc76c5d7e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000477fffffffffffffffffffffffffffffff3d1980000000000000000000000000000113ce3b7ffffffffffffffffffffffffffedddc31ed800000000000000000000000003948a619da800000000000000000000001e40eae3def6c8000000000000000000002be529b619ac2cd⟩,44,65,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe047 : confirms patch047 z047 indicator .neg=true := by decide +kernel
lemma cell047 : Plane.Sweep system tests (Passed indicator .neg system tests) patch047 patch047 :=
  cell small checked047 rfl rfl probe047
def z048 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x88cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffff00c917e37ffffffffffffffffffffffffdd11e2570f78000000000000000000000032c1c758a07de7ffffffffffffffffffffd719520a63f3c4d800000000000000000013b47aea1cd883f0280000000000000000008fd1e339d9e93c69d7fffffffffffffff2f0a5e39a843a2eb8af48000000000000107b30e743b14eb025d66c17fffffffffff32892d8c7670d76762cf0c2280000000004d7b89de78a58c9cc67d2b2c6c800000004cab3fe99bfaf6157ce0d5064ebf7fffff4290759ffd1229220c42002d61f04d8000ac8324f27decbd942397e60c7ff393cd
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x10709468f69ab0849c1abc4f55890b517
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffff5e26386f7fffffffffffffffffffffffff9f4685241e800000000000000000000000d80cd7ecb8837fffffffffffffffffffff2c4f8236dbe6ca80000000000000000000847accaecd6130347fffffffffffffffffded3d37734550d9e417fffffffffffffffd2d5b3e23cca49c6680880000000000000579dfe6114fd99603bc3547fffffffffff9d47722e2a8c345b199147fb80000000004a2097fc3272fa2b8a9f10d58280000000080c6a013ec4325482b33ff0cff37fffff7db94f0334933a87c5f665d6c38ad37ffffffe55cd6834f6f52b242dcc7ea8db92, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000004b7fffffffffffffffffffffffffffffff3e7f8000000000000000000000000000011014477ffffffffffffffffffffffffffee2ef271c8000000000000000000000000034fb4c7ce4800000000000000000000001e3020c83ed4e8000000000000000000002c036182d4604d8⟩,31,46,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe048 : confirms patch048 z048 indicator .neg=true := by decide +kernel
lemma cell048 : Plane.Sweep system tests (Passed indicator .neg system tests) patch048 patch048 :=
  cell small checked048 rfl rfl probe048
def z049 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x89cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffff4b4cefd47ffffffffffffffffffffffffdc6ee480c2580000000000000000000000313dd86527eb77ffffffffffffffffffffd90d55fe503976f8000000000000000000124d343c10fa0493f800000000000000000127cce7b3da40a37a07fffffffffffffff2f6af1bf554790bf5b3f8000000000000102ce4d25c0545620d750cf7fffffffffff37a36fffd232adde26815b0780000000004a4feb418923af65cdeb489090800000004d8eebff09baa0e8a3ab483095427fffff432ab161b4358a025087708c3b1cc98000abc602600ced59e060067796b46f0656
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1056a9ba441a680e883bba17e89d4f6bb
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffff769f9f9d7fffffffffffffffffffffffff97f1e75f61800000000000000000000000d44203534d697fffffffffffffffffffff343b4c4f99304a800000000000000000007d67dcd1d46c00017fffffffffffffffffe2d94256fd325138fe7fffffffffffffffd1d6438ec47c9ac60fa28000000000000056c0abd5f1e66b1dbadec77fffffffffff9ed5e4d285cc6956f7ae22908000000000489470d0d4bea236fa6e3b3504800000000909e18bffbdb80fc622a2e5502b7fffff7dca673dd7b5d118152172442f886a7ffffffd2cfb33a63869c6f130b85e5333ee, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000000080000000000000000000000000000000004e7fffffffffffffffffffffffffffffff3ffe8000000000000000000000000000010c5e847ffffffffffffffffffffffffffee7e9f2098000000000000000000000000030cbc31643800000000000000000000001e1fe00daece28000000000000000000002c21892b7186157⟩,51,76,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe049 : confirms patch049 z049 indicator .neg=true := by decide +kernel
lemma cell049 : Plane.Sweep system tests (Passed indicator .neg system tests) patch049 patch049 :=
  cell small checked049 rfl rfl probe049
end PL01.Family.TwoQuery.Slate.Profit.Alpha
