import Papers.ZephyrDProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Delta
open PL01.Family.TwoQuery.Slate.Delta
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z020 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xa000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000003662b97180000000000000000000000000628d2801a17fffffffffffffffffffffffc10f4e88edf17fffffffffffffffffffffb68614fc30c807800000000000000000004498cb71e252059e800000000000000000366095cbf593547dd67fffffffffffffffb503b70f21f4c045f37b7fffffffffffffd8007c992b1cda775f13a580000000000057f23391c9b73d53341520a380000000001d269e94b237767ac37d12746f7fffffff83772f92544caf79e48464524a627fffffec2e7921f981a33219107ae3e8807c8000ff38e9085e832e8e218a607a23f60bf4
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fce60de3e0f48a339aa6c16c54e3f1ee
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000d107ef18000000000000000000000000017030741727ffffffffffffffffffffffff06b317a07887fffffffffffffffffffffee2b3d3bffeacf8000000000000000000011e0a5fe6d0399af8000000000000000000df530b7f162c968b17fffffffffffffffeaadfb27d7d204bf7d207ffffffffffffff4c3b73faa985fa6b4b2968000000000001dbe654ffac768e2d391b2e0800000000009c32a73e9dd2007ee12150e647fffffffc1286a72fefef1922f24b06969497ffffff60f833c740cd856c3423db9c7bf3a7fffff9c4dbfee7a1736c7ff4fe0502f749c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003a800000000000000000000000000000001ece7fffffffffffffffffffffffffffffa62e387fffffffffffffffffffffffffffe2a6951480000000000000000000000000fc85d015b180000000000000000000000027d16ebdfc7e8000000000000000000002018f16a6f96d0f⟩,1,1,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe020 : confirms patch020 z020 indicator .pos=true := by decide +kernel
lemma cell020 : Plane.Sweep system tests (Passed indicator .pos system tests) patch020 patch020 :=
  cell small checked020 rfl rfl probe020
def z021 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xa800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000002fafe05e8000000000000000000000000064f1afe2db7fffffffffffffffffffffffc558d1dcfaf37fffffffffffffffffffffb42607af2442d58000000000000000000041f8b1cb1dd0860f800000000000000000387aea0153b44cc4387fffffffffffffffb687c38f062d5005a2387fffffffffffffd64317acd4e08b6be7e5f18000000000005725d8ba53572afa108af68480000000001e84d1939fc4df58f75867c22b7fffffff83d0b186ec61285abe1a4ec72c017fffffeb35c053f8f89e6cc6cff66a3889648000ff249b162e778278f96a2b4dd8655275
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fc955a5831d62015bc77cd36333a0431
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000b8afd55800000000000000000000000001796b2040d7ffffffffffffffffffffffff16b8fb1e2517fffffffffffffffffffffed9469b833766c80000000000000000000113d7ceadc2c6b678000000000000000000e81accc91f6bcf4c87fffffffffffffffeb119e2898fbc1ad9bb87ffffffffffffff444f41fe729183efcce228000000000001d84fa0350b52f76a1fbf19e80000000000a39b205d64cf0e27d8a7778497fffffffc14665f7211dacaaf054cb72a69a7ffffff591f1d19a4ede20628688e019fa9f7fffff921e75763eaabb2a0e1bf498bc7fef, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003980000000000000000000000000000000202b7fffffffffffffffffffffffffffffa6cbaa7fffffffffffffffffffffffffffe140869480000000000000000000000000fc2baa21bc80000000000000000000000029ca20eb3b66800000000000000000000201b7e47dd46194⟩,1,1,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe021 : confirms patch021 z021 indicator .pos=true := by decide +kernel
lemma cell021 : Plane.Sweep system tests (Passed indicator .pos system tests) patch021 patch021 :=
  cell small checked021 rfl rfl probe021
def z022 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xb000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000028e856c98000000000000000000000000067055248957fffffffffffffffffffffffc9baeafd23857fffffffffffffffffffffb1f15755f6daea800000000000000000003f43fa16887a2d018000000000000000003a7fe9ed133cb820d67fffffffffffffffb81a3e1595e4eedf430b7fffffffffffffd48ef6a039b7db7c607f628000000000005650e1efdb5ad3755380ecd180000000001fdfc1dfd83d1f961c42a84bc37fffffff842e49391128e2669a7944512b447fffffea3dbea140875bb878327b1e6655328000ff0f54c60fc4cdaad3bcc2ed2a3eaafe
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fc40d95b2900b6695fe0e16bd8ae6649
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000a006ef5800000000000000000000000001817face5f7ffffffffffffffffffffffff271e15cd09e7fffffffffffffffffffffed07b84c59ead580000000000000000000109533d472b7d8418000000000000000000f08fadbbd479557ab7fffffffffffffffeb790684c250bad8a1847ffffffffffffff3c892345bb6f7600cf4838000000000001d491ad09ced489fee289e4a80000000000aaf4efecca3fa66a4461751b57fffffffc165c3b487787e720bcbd28a19927ffffff5149dc077663e0cd656291d4891337fffff8771b804fb4aa4e5a936442e547b0c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000388000000000000000000000000000000021827fffffffffffffffffffffffffffffa76fde7fffffffffffffffffffffffffffdfdcfb6b80000000000000000000000000fbcd55c0888000000000000000000000002bc21a9ce379800000000000000000000201e2aaab51315b⟩,1,1,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe022 : confirms patch022 z022 indicator .pos=true := by decide +kernel
lemma cell022 : Plane.Sweep system tests (Passed indicator .pos system tests) patch022 patch022 :=
  cell small checked022 rfl rfl probe022
def z023 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xb800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000221345c58000000000000000000000000068c741e9697fffffffffffffffffffffffce321b553fe37fffffffffffffffffffffafe8e859169d1f800000000000000000003c7c2eb6c0e38f6c8000000000000000003c6ef6c2f5a4dbbac07fffffffffffffffb9ba8f21d25b3b351fef7fffffffffffffd2e46e432a7a1e12a010d780000000000055737e5b42b9c85ef0aa7490800000000021374d6754009fe9c59935ae187fffffff848fecad6050020791e5b187ad7e7fffffe9467c2b60edffae764048032b66118000fef916d330256f432444e9d6c239e257
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fbe88fbba3a5fc801a2a71c750440075
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000008726bde800000000000000000000000001886ae987c7ffffffffffffffffffffffff37d5b1af2d27fffffffffffffffffffffec856083e673f7800000000000000000000fe826edf11fafbc8000000000000000000f8af354da4b6a4cbd7fffffffffffffffebe40f6e053cbb3030e37ffffffffffffff34ea7af4c4244c2b041738000000000001d0ad3d5be36426a460fd8f380000000000b23f7a74b7a537be0d5b8bd157fffffffc18680dcc7cd0f85e6bf63fa4df87ffffff49789cab44cf2592044ae147694f27fffff7c47c655b306130636ca99772d4ee1, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000378000000000000000000000000000000022d27fffffffffffffffffffffffffffffa81ab37fffffffffffffffffffffffffffde7c0e5f80000000000000000000000000fb6adaa4618000000000000000000000002db9537dbf208000000000000000000002020f6872c86260⟩,1,1,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe023 : confirms patch023 z023 indicator .pos=true := by decide +kernel
lemma cell023 : Plane.Sweep system tests (Passed indicator .pos system tests) patch023 patch023 :=
  cell small checked023 rfl rfl probe023
def z024 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xc000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001b37cb62800000000000000000000000006a370730457fffffffffffffffffffffffd2badd56d9d37fffffffffffffffffffffae0d7c0932cf408000000000000000000039a2e1785af9cd088000000000000000003e477e284bc12b13887fffffffffffffffbb681b0691f68b7b6be67fffffffffffffd143cfcbc1f78f4cf548cf800000000000548ddec483a73aa3989e52618000000000228b52d7f3265c767d9cc9dc9e7fffffff84f591835fa8436d4a1fb69ecba07fffffe85000ff8eb03853b9a0a99305b18f8000fee1e200d4c741a7958b63d2119bb5cf
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fb8c827c09522e24a1dbef9298ceb5e1
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000006e28a1a8000000000000000000000000018e2ad71137ffffffffffffffffffffffff48d2fc424917fffffffffffffffffffffec0d91eef52c2f800000000000000000000f36b43a2140602e80000000000000000010077190560688ef3e7fffffffffffffffec52930b461bec6996617ffffffffffffff2d749e2fc5ce9450c84968000000000001cca319d61449d3c8d8fe33b80000000000b97a27923f462992121e031cd7fffffffc1a89a849ae3d4cd99ef4f33f8287ffffff41ab8ac4032d1f449b7fc9ec2a2e47fffff70a0e1e239d08f00e8f09233d4e9f2, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003680000000000000000000000000000000241b7fffffffffffffffffffffffffffffa8cc097fffffffffffffffffffffffffffdd1dd9b480000000000000000000000000fb0440cf298000000000000000000000002fafc3484d378000000000000000000002023e1d0f4511ff⟩,1,1,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe024 : confirms patch024 z024 indicator .pos=true := by decide +kernel
lemma cell024 : Plane.Sweep system tests (Passed indicator .pos system tests) patch024 patch024 :=
  cell small checked024 rfl rfl probe024
def z025 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xc800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000145cf152800000000000000000000000006b547f7fd97fffffffffffffffffffffffd751a82446407fffffffffffffffffffffac5fb06bd320738000000000000000000036b9aa5507720fd38000000000000000004008fa6a533f371def7fffffffffffffffbd2242425f3d5fbd0fa27fffffffffffffcfad68be62d6e095f8135880000000000053a035807422d09abdedd6f0800000000023dbb1a5d58df8c16e400f22377fffffff855f2cf7c676770044fcfb8b5aaf7fffffe75a5515da2ba9b7dea393b40335a58000fec9b71a458b07b63e4d73a7bd7f835b
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fb2cb6d18cf4721934799c9eaf6fbfc9
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000005525ba580000000000000000000000000192bea59027ffffffffffffffffffffffff5a0913943b07fffffffffffffffffffffeba07414901d8b800000000000000000000e813b43bc5e285d800000000000000000107e53dd03c0fddf247fffffffffffffffecc46a8d2b8674cf1f047ffffffffffffff2628d3babdb2307a556a48000000000001c87411a917cf6dbb67ef04080000000000c0a462124261f77f95c1fdf177fffffffc1cc0da4730bb89249992f64b71d7ffffff39e2d1b17594c8e6d3e49474e60fa7fffff647d4edd5e0cb2ac4362a932a58569, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003580000000000000000000000000000000255e7fffffffffffffffffffffffffffffa983bd7fffffffffffffffffffffffffffdbc2772880000000000000000000000000fa999090c180000000000000000000000031a561c75e9d8000000000000000000002026ec7b394f870⟩,1,1,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe025 : confirms patch025 z025 indicator .pos=true := by decide +kernel
lemma cell025 : Plane.Sweep system tests (Passed indicator .pos system tests) patch025 patch025 :=
  cell small checked025 rfl rfl probe025
def z026 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xd000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000d89a3cb800000000000000000000000006c1fdc07327fffffffffffffffffffffffdbf2f3313fda7fffffffffffffffffffffaae0002c6d56ee8000000000000000000033c226359111b03b80000000000000000041b2f2aaa7da802fef7fffffffffffffffbee861d8b1a8b05ceaa07fffffffffffffce2182d7c8dce412debbb180000000000052aab65e15abf889c9097d3d800000000025284a116912e63ece6588d0477fffffff85ccb3e6d959d88b25a59d6df8487fffffe66580506c53b457852807702cd2fc8000feb096f2b77e3ff7af4d707523b67774
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fac9322367353bedae47a11c51ab676a
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000003c36c6c8000000000000000000000000019626b06937ffffffffffffffffffffffff6b6b13360027fffffffffffffffffffffeb3e266d1773ab800000000000000000000dc81cd4fa455dc780000000000000000010ef7b8b3adfe115e27fffffffffffffffed396e430356de6f549c7ffffffffffffff1f0853a0fe917fe63700c8000000000001c420fa42cdbceca69b0e7ce80000000000c7bd980af7ed95134caa82e3d7fffffffc1f0d719177a16fef6984f017d1f7ffffff321e9c70b210b492b845428170de17fffff57dd542cd98aabddd90e7f8caf408d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000338000000000000000000000000000000026997fffffffffffffffffffffffffffffaa41ab7fffffffffffffffffffffffffffda69ffec80000000000000000000000000fa2ad28572800000000000000000000000339a26d6b0a4800000000000000000000202a1678a590849⟩,1,1,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe026 : confirms patch026 z026 indicator .pos=true := by decide +kernel
lemma cell026 : Plane.Sweep system tests (Passed indicator .pos system tests) patch026 patch026 :=
  cell small checked026 rfl rfl probe026
def z027 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xd800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000006c4a8cd800000000000000000000000006c99a02b377fffffffffffffffffffffffe09b39d4538c7fffffffffffffffffffffa98ec2b178f6dc8000000000000000000030bdf5b3f62235f78000000000000000004344fb01c4144017d47fffffffffffffffc0b9d3ac3ac4751787477fffffffffffffcca063f934e8dadfe6bd1c80000000000051ad96937c8bb2542c66e1b280000000002670fd2d2c2a033362d19388a27fffffff863e1aced7ed07f62db08cdbbdda7fffffe5718a7ac836e999b2e4b60c3f908e8000fe9682653694157a27f11143db2f7bec
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fa61fa0a0a5211ab467cc3d45c7cf2fe
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000239150f80000000000000000000000000199ec703ac7ffffffffffffffffffffffff7c753445e287fffffffffffffffffffffead2eb4cce8b2c800000000000000000000d1752615cf7f361800000000000000000116a90ae6d7cd9e5d07fffffffffffffffeda236864a89b30988d97ffffffffffffff174f7d12696515a5aa61b8000000000001c0ce9dc720aad7f3cfe76d880000000000cf4fa1dfe5ac8d39a431fc46a7fffffffc217e8dae7eb2985f0d637bd262e7ffffff2a5f2b437c8f149ac77734b66e0d1800000a1df758d05172f68812ecb8b32c5b9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000328000000000000000000000000000000027d57fffffffffffffffffffffffffffffab07f97fffffffffffffffffffffffffffd914e0c180000000000000000000000000f862c0f4f480000000000000000000000035460aabe293800000000000000000000202d5c77e95d1b6⟩,95,96,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe027 : confirms patch027 z027 indicator .pos=true := by decide +kernel
lemma cell027 : Plane.Sweep system tests (Passed indicator .pos system tests) patch027 patch027 :=
  cell small checked027 rfl rfl probe027
def z028 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xe000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000001497c3800000000000000000000000006cc29f897b7fffffffffffffffffffffffe546fec49c4c7fffffffffffffffffffffa86c2c54d2601c800000000000000000002daebbdedf0f80c180000000000000000044beb49797579ba4437fffffffffffffffc295eeda0219cffc33347fffffffffffffcb2a4e16b94e98fb9610ad80000000000050a90caa59492c53f0ffb745800000000027b5ace3235d2b106f9cc8c8657fffffff86b355d27b3b859f2aa6f37b16fe7fffffe47e7b491170bd53ab1a010d1a212d8000fe7b7a548ea24971b26c94435cd36d8b
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f9f7144e4fb78a50952e738f2e105178
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000000afa9168000000000000000000000000019b0367c9b7ffffffffffffffffffffffff8e1969e86e57fffffffffffffffffffffea86373e72fdec800000000000000000000c575b37bd1ea49880000000000000000011d04d310afb141d197fffffffffffffffee1d880eb7298f5d31bd7ffffffffffffff10835a8d0901bb888d0988000000000001bc32199d55f8d1bbba166ee80000000000d649aea2ef8de84f47c95093a7fffffffc23f6f843caf6cf04822f36ffb177ffffff22a49d4c675532414a9ee9f8aef4080000094478d3b10329227c6c4a4b69fa63f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000318000000000000000000000000000000029027fffffffffffffffffffffffffffffabd2187fffffffffffffffffffffffffffd7c292f180000000000000000000000000f7ec03586180000000000000000000000037365a1957038000000000000000000002030c05c4c2ba01⟩,95,96,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe028 : confirms patch028 z028 indicator .pos=true := by decide +kernel
lemma cell028 : Plane.Sweep system tests (Passed indicator .pos system tests) patch028 patch028 :=
  cell small checked028 rfl rfl probe028
def z029 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xe800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffff97fd19b800000000000000000000000006c9bfb99517fffffffffffffffffffffffe9f2cf7f7f917fffffffffffffffffffffa7784ebe92c52b800000000000000000002a961cffac43d0ef800000000000000000461fcdb24160fba7f17fffffffffffffffc47c08150aaa89023bd97fffffffffffffc9bf7f27aa97584b590bea8000000000004f9d506c2ef5cbb65d00b4bf800000000028f63bfa0042b60e1b6be635647fffffff872c58bb84222e722e496ce1b4fd7fffffe38c5a5757a834879ab2a0fc42bd1d8000fe5f7fab33a7126133ca0bb80337188e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1f98886e89f93b5398516bdaa51e1e281
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff2beec18000000000000000000000000019af55a6187ffffffffffffffffffffffff9fc34ca887d7fffffffffffffffffffffea448c3f9908ef800000000000000000000b94e35fb90ca998800000000000000000122fffb56ac31fc12d7fffffffffffffffee9b8ca76a1adb42cb5c7ffffffffffffff09e5f980110cb979e25718000000000001b7740d3ea281830379610aa80000000000dd3105f6fae4316d7a6c2a4767fffffffc26843510c2255a8271bf4a7c7aa7ffffff1aef15060f1e0ce8fbbeb5555e77f800000863423ffa9e6c294781b8107c3677c, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff800000000000000000000000000000000030800000000000000000000000000000002a277fffffffffffffffffffffffffffffaca2027fffffffffffffffffffffffffffd673793f80000000000000000000000000f771539abf8000000000000000000000003925b817d72f8000000000000000000002034433e24df7a4⟩,95,96,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe029 : confirms patch029 z029 indicator .pos=true := by decide +kernel
lemma cell029 : Plane.Sweep system tests (Passed indicator .pos system tests) patch029 patch029 :=
  cell small checked029 rfl rfl probe029
end PL01.Family.TwoQuery.Slate.Profit.Delta
