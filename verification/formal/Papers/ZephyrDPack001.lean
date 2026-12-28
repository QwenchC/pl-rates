import Papers.ZephyrDProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Delta
open PL01.Family.TwoQuery.Slate.Delta
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z010 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x5000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000006ef35c25800000000000000000000000003adb3def8f7fffffffffffffffffffffff9e4905526e7f7fffffffffffffffffffffd675a53c2b19ee800000000000000000005936fc8d34d70a708000000000000000001d6d01fd4dae4c2a247fffffffffffffffa968e02ac3b95d0687287fffffffffffffeb11f476247bb4d9b931218000000000005df0c31ed636bdc279c6cb2d80000000000ee474cfec4567199bf2d1a6be7fffffff80e0311be0bf5298852a57cd45637ffffff605d8c3b7f00c002380840803a78b8000ffce0ea09ac8819c8f221ad02dcf80d6
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ff3861753e6d59ef8c2c3d8c11604066
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000019de330c800000000000000000000000000daba742837fffffffffffffffffffffffe8523fd1a15e7ffffffffffffffffffffff5f7d7c4f35bfd8000000000000000000016de54f33025ba048000000000000000000785022f7eb9da076f7fffffffffffffffe7b5245ed270e95d01ce7ffffffffffffffa24ebf33bd2ad8ebd4d808000000000001f6c962b18dd88b1bcd10999800000000004f84d09a5167b1de621d131327fffffffc04ac62d4ed5a3ce5e9359258ef17ffffffb01f3188660a47d8be6d75f9d73097fffffe704e07e0472f4e6434a7cc49696a1, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000428000000000000000000000000000000010087fffffffffffffffffffffffffffffa193897ffffffffffffffffffffffffffff11512ef80000000000000000000000000ff1f9e443f80000000000000000000000013fa26798d1880000000000000000000020063f15e206c8c⟩,1,1,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe010 : confirms patch010 z010 indicator .pos=true := by decide +kernel
lemma cell010 : Plane.Sweep system tests (Passed indicator .pos system tests) patch010 patch010 :=
  cell small checked010 rfl rfl probe010
def z011 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x5800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000006a877e9d800000000000000000000000003ff47800177fffffffffffffffffffffffa0ecac5e8b0d7fffffffffffffffffffffd2b182f768a8e78000000000000000000057b018f66f1f53ed8000000000000000002030b4ec61f14a86a57fffffffffffffffaa408f4b2e2eee3696d67fffffffffffffe90ce717843b11ffee35b18000000000005d830e287efb5c50aabcaa968000000000105b5fd03f1c84037489d6c4ed7fffffff810f114886629549631f143f58f67ffffff507c74aa680d72167f5563e48cab28000ffc39568d1eca0ee19da454f9f768384
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ff0e8ea09f3565260a4892ee03c13a82
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000018dea288800000000000000000000000000edc28710f7fffffffffffffffffffffffe8ef35c368107ffffffffffffffffffffff50e14296cb83f80000000000000000000167feaff9bc77ff6800000000000000000083a80a9eca4832f737fffffffffffffffe7ec446168cee243cb3a7ffffffffffffff993cdb23e020fffb0fd188000000000001f4de37165ab550224eb19be80000000000575c2eebbfe49420d276e14d27fffffffc05a6b63f63c86675f975eda94b97ffffffa82980b5c9afb601aeaf54306ae947fffffe1c723746bcee7ea674047884d59e0, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000428000000000000000000000000000000011967fffffffffffffffffffffffffffffa1e7987fffffffffffffffffffffffffffef9c069c80000000000000000000000000fef0a7968180000000000000000000000015f8377bee4580000000000000000000020078ea94eef4a7⟩,1,1,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe011 : confirms patch011 z011 indicator .pos=true := by decide +kernel
lemma cell011 : Plane.Sweep system tests (Passed indicator .pos system tests) patch011 patch011 :=
  cell small checked011 rfl rfl probe011
def z012 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x6000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000065c5556e8000000000000000000000000044d698934f7fffffffffffffffffffffffa3c73d927d6a7fffffffffffffffffffffcf08d9c5049b27800000000000000000005607ca302f7f9aa780000000000000000022e7aa6d29528baba07fffffffffffffffab2b6c5515d8905684987fffffffffffffe70d2189fa663f1b13111c8000000000005d0b4cf2e641110a4a9c545e800000000011d07fdb6cfdb2fddfcf1df3b07fffffff8142538fc98fc4f607af918d4d2d7ffffff40a17f4ee75e67fa43ba73f7424d08000ffb81e4fe6a73dd79b11bed3778c834c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fee0c9e8951ae9ed6a6715c4e6f8a779
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000017cb7a68800000000000000000000000001000381e1d7fffffffffffffffffffffffe998fda96e0e7ffffffffffffffffffffff42ab2b52fb55a8000000000000000000016196585188dafa980000000000000000008eceb4054bc2e24677fffffffffffffffe8285039903ea803da4e7ffffffffffffff90408ff9623c009c6339c8000000000001f2c5e7403b2162ea2c8a72d800000000005f2b86224caef568bf09441207fffffffc06b883e74a91c65f103709569077ffffffa035dc08434366111d9a4e22674307fffffdc0a1b8036ae0f7c7318c0ece9ee80, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000418000000000000000000000000000000013207fffffffffffffffffffffffffffffa243637fffffffffffffffffffffffffffee245a0180000000000000000000000000febd47cba280000000000000000000000017f5e62726f88000000000000000000002008fe1ac50797a⟩,1,1,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe012 : confirms patch012 z012 indicator .pos=true := by decide +kernel
lemma cell012 : Plane.Sweep system tests (Passed indicator .pos system tests) patch012 patch012 :=
  cell small checked012 rfl rfl probe012
def z013 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x6800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000060b2627880000000000000000000000000497db4d0027fffffffffffffffffffffffa6d6450da2557fffffffffffffffffffffcb7dc2ab1383fe80000000000000000000543f10ff1c159dad8000000000000000002590db1ca44bb29f917fffffffffffffffac291a7bedcc38cbece47fffffffffffffe51315ce3429047245b48f8000000000005c899b030b2a9be9606549c280000000001343acf6c4dee9f62ad74eefa67fffffff8179f254b749433bd6e6fb2be7a97ffffff30cd3813c14bbdbbb112aef4de3a28000ffaba9bc5c975e1df770716bce50c6fe
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1feaf15f5dcf83b09fdc762c47051e0be
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000016a5f24e800000000000000000000000001116f2686e7fffffffffffffffffffffffea4f09b067c77ffffffffffffffffffffff34e30decf5ca48000000000000000000015ab002fc5696828800000000000000000099c02023f34858ceb7fffffffffffffffe869317b2c77b937fb6e7ffffffffffffff875bb1fe115013cddc6e28000000000001f080e3c1e3682d86ca79a618000000000066f2228b24fdfe71df0924fe27fffffffc07e1b2a95441b02c8e9a593832c7ffffff9844725b84325138abbaf90f8015e7fffffd5cdeadad703c21b54be58244f54b0, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000408000000000000000000000000000000014a67fffffffffffffffffffffffffffffa2a6d77fffffffffffffffffffffffffffecae2beb80000000000000000000000000fe8583311280000000000000000000000019f329ad3af9800000000000000000000200a8d63d861cdc⟩,1,1,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe013 : confirms patch013 z013 indicator .pos=true := by decide +kernel
lemma cell013 : Plane.Sweep system tests (Passed indicator .pos system tests) patch013 patch013 :=
  cell small checked013 rfl rfl probe013
def z014 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x7000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000005b547c0a800000000000000000000000004de625f68f7fffffffffffffffffffffffaa17254aed367fffffffffffffffffffffc8123d563d383e800000000000000000005257009837a577d8800000000000000000282b47e85215637b6c7fffffffffffffffad3935dc37d14e66e0467fffffffffffffe31f33a2b1739c4a3e9be58000000000005bfe16125c850939b2e4a5bc800000000014b4bf9a1655a8de36e9cfc9557fffffff81b5e783160acfb33251d8a516087ffffff21002a28a3d1667a1b4d90ff568098000ff9e381d70437b4fce1154e8d179b955
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fe7975aa98a6bf02e687c6d28f78c9df
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000156f54ad80000000000000000000000000121f827d1c7fffffffffffffffffffffffeb10c28c5beb7ffffffffffffffffffffff2790662b8584a800000000000000000001534fafb6dd4bddf8000000000000000000a4786edf6486cbbba7fffffffffffffffe8aed0013d735a9e61b27ffffffffffffff7e900cc019a6a4b2330b78000000000001ee0fa63de8aa9ad5b284f53800000000006eaf5247ef29e1f2aa70356227fffffffc09222749d090dfd6344eb8f6f987ffffff90557256de0176b457ad6c43bd1907fffffcf12b6a9dc7147baf52960be1a4143, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003f8000000000000000000000000000000016287fffffffffffffffffffffffffffffa311e07fffffffffffffffffffffffffffeb399ad780000000000000000000000000fe495e702d8000000000000000000000001beff9492503800000000000000000000200c3c7d9077092⟩,1,1,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe014 : confirms patch014 z014 indicator .pos=true := by decide +kernel
lemma cell014 : Plane.Sweep system tests (Passed indicator .pos system tests) patch014 patch014 :=
  cell small checked014 rfl rfl probe014
def z015 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x7800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000055b1c42f80000000000000000000000000520c8d22507fffffffffffffffffffffffad871a2308ad7fffffffffffffffffffffc4c82e8838e5fb800000000000000000005050bdb59764d4d38000000000000000002ab5fa9e0fcce3df627fffffffffffffffae5b53b7b3af0020fe0a7fffffffffffffe131e859ede932f7d4b6c58000000000005b68de0304b563aa009f75998000000000162390b86c333ab194f54bcf4a7fffffff81f62c90ca6f051f7496a8b90bbe7ffffff113adff353c2daa6c156a89ecfc4a8000ff8fc9eb0af14b2f0d88747ef90ce445
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fe3fec21dd5e2c07693fe91f65bfc2df
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001428fce3800000000000000000000000001319236e117fffffffffffffffffffffffebdd8822f18d7ffffffffffffffffffffff1aba4e7c602278000000000000000000014b799fe5e1abbae8000000000000000000aef3e123113f23dfa7fffffffffffffffe8f911fbdd88ea7940147ffffffffffffff75df626f48ded2d343d518000000000001eb72b1397daed590ab385a18000000000076626572b0b80fc6a3a57e9587fffffffc0a79c47a5fd732cb0348f384e707ffffff88690a691729b5332849e6a955fb77fffffc7d8a6fb8cdf04fe11f54d26321fc1, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003f8000000000000000000000000000000017a67fffffffffffffffffffffffffffffa384697fffffffffffffffffffffffffffe9c6c4ef80000000000000000000000000fe08de8d4f8000000000000000000000001dec4c3f8db4800000000000000000000200e0b6068bc8e5⟩,1,1,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe015 : confirms patch015 z015 indicator .pos=true := by decide +kernel
lemma cell015 : Plane.Sweep system tests (Passed indicator .pos system tests) patch015 patch015 :=
  cell small checked015 rfl rfl probe015
def z016 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x8000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000004fd09fa48000000000000000000000000055edd6a0887fffffffffffffffffffffffb1233bf581127fffffffffffffffffffffc1a15ea52573a7800000000000000000004e2d7d9d84dd6c508000000000000000002d300674663f43e8df7fffffffffffffffaf8f02b5635744978b007fffffffffffffdf4b9eb1fe83503370e0f48000000000005aca14d3680d3edd619c7abe8000000000178ff9c896b30dbd8cf977d1d47fffffff823aba7f55bcd41ff2ba01ee9b977ffffff017de30108337936c7aa7430bf0098000ff805fa5b591c8a9a8b9826e8205a1aa
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fe027caf399c47106498f74a11b8cef8
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000012d4554480000000000000000000000000140320f1677fffffffffffffffffffffffecb4b23e77567ffffffffffffffffffffff0e677aaaaf17f80000000000000000000143325311f53376e8000000000000000000b92edae08865bc7707fffffffffffffffe947dbff2547ef8a9ae67ffffffffffffff6d4b6b3fbb8bf35b1ab7f8000000000001e8aa8fec0f655ecfa4bace4800000000007e0aae40f9110a673123f7aee7fffffffc0be86ae01119a45aeed04b7017a7ffffff807f68c44bc581a161612bca454bb7fffffc01fe6c33ac0d6a4a4c31e8be15283, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003e80000000000000000000000000000000191f7fffffffffffffffffffffffffffffa3fe5b7fffffffffffffffffffffffffffe855c80480000000000000000000000000fdc408e6cc8000000000000000000000001fe819df8084800000000000000000000200ffa045144528⟩,1,1,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe016 : confirms patch016 z016 indicator .pos=true := by decide +kernel
lemma cell016 : Plane.Sweep system tests (Passed indicator .pos system tests) patch016 patch016 :=
  cell small checked016 rfl rfl probe016
def z017 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x8800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000049b7ac7a8000000000000000000000000059873cd8cf7fffffffffffffffffffffffb4e882f44eba7fffffffffffffffffffffbe9f78612d5c51800000000000000000004bee851d283cb4e68000000000000000002f98888ade238632497fffffffffffffffb0d3cb252d831b13db047fffffffffffffdd6cbeadba458031346d2e8000000000005a21de90dd060f727a9e18c3800000000018f9d4cd821399349e3e98d8e37fffffff828389dd6dc6eed8c8794455c61f7fffffef1c9bbf7f74753ea82ff54e30ffce8000ff6ff9d68ac47a635e0a17bd7c8a1ebb
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fdc12ade32b9074aceb459590f9c987c
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001172d50d8000000000000000000000000014dcd808ae7fffffffffffffffffffffffed9591489ff87ffffffffffffffffffffff029e3307f37668000000000000000000013a7e83359fb63748000000000000000000c325e4f1ea3a096647fffffffffffffffe99b1112e8c2286b60c77ffffffffffffff64d5d4d2496fd87cb9bd68000000000001e5b7d60bdd0cc895cb47cf28000000000085a781264495fae14a614ce167fffffffc0d6df919e86fffa6d7e819928c87ffffff7898bb59dae375722804b3048dd9e7fffffb7e8a3d559c958e21408ff9776fbbe, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003d800000000000000000000000000000001a937fffffffffffffffffffffffffffffa47f9c7fffffffffffffffffffffffffffe6e6c18880000000000000000000000000fd7ae333de80000000000000000000000021e359831eab80000000000000000000020120860af68c37⟩,1,1,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe017 : confirms patch017 z017 indicator .pos=true := by decide +kernel
lemma cell017 : Plane.Sweep system tests (Passed indicator .pos system tests) patch017 patch017 :=
  cell small checked017 rfl rfl probe017
def z018 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x9000000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000436db883800000000000000000000000005cd64ac3ba7fffffffffffffffffffffffb8d3ca8cedc57fffffffffffffffffffffbbc4078fb5c92d8000000000000000000049952777e37b3fb880000000000000000031eea861fba15bb9537fffffffffffffffb2292f46e59ab73c852b7fffffffffffffdb95ad6f830dc1002e2dae80000000000059706149a64fcfeaac29511a80000000001a60fc5e5691212cd81c0827157fffffff82d092c8ad7dd04865384c28ef5f7fffffee21ef289178cc7ba0ae49165428c88000ff5e990f27f52674d93f2bf614eee5ec
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fd7bfa71ba4d4e643adb7cf587877549
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001005fe528000000000000000000000000015a5b78f787fffffffffffffffffffffffee7f6f0be7427fffffffffffffffffffffef764500bc25ea800000000000000000001316320e20c97e708000000000000000000ccd5aede24f028c007fffffffffffffffe9f292c341585eec1b9d7ffffffffffffff5c8041a2ff732753d70b78000000000001e29b1f97a974fa185eaa818800000000008d3834f58c3efbbe1d7ecd08d7fffffffc0f0a4bc7cb598645b1ad537059d7ffffff70b52fd6614c00fe62c5829da5a267fffffaf330ee352dce0e48f4006a9ec430d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003c800000000000000000000000000000001c017fffffffffffffffffffffffffffffa508147fffffffffffffffffffffffffffe579ce8780000000000000000000000000fd2d73837d80000000000000000000000023de02904fc48000000000000000000002014366c5e83ab6⟩,1,1,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe018 : confirms patch018 z018 indicator .pos=true := by decide +kernel
lemma cell018 : Plane.Sweep system tests (Passed indicator .pos system tests) patch018 patch018 :=
  cell small checked018 rfl rfl probe018
def z019 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x9800000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000003cf9b788800000000000000000000000005fd8dded4d7fffffffffffffffffffffffbce1d4ea11da7fffffffffffffffffffffb910781527ce1b800000000000000000004722c54c912903068000000000000000003431984a8b700c8dec7fffffffffffffffb38eab947d4b203139857fffffffffffffd9c6cd15c22fcc46b3073c80000000000058b5c4fe37054a91cde9f93c80000000001bc54bae5eda2a1f958f4fde877fffffff8321ccef5d8c204c45ea9bee1cec7fffffed27e0d6218eac82e7ef7cd3eee6d98000ff4c3de99d975468335c3641ef5c8e14
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1fd32ef639b94a3ad046e83540ff42961
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000e8f5bd780000000000000000000000000165d40b08c7fffffffffffffffffffffffef718f7a8c3b7fffffffffffffffffffffeecbf366e2db3980000000000000000000127e54f3e7b117a18000000000000000000d63b107dbef0566747fffffffffffffffea4e4131d68b9b0877867ffffffffffffff544c487df189616b193ed8000000000001df55109da46241ee3465a4e8000000000094bc2301f6641deb1a7c46bc17fffffffc10bd3d91d074f9c789108d04c5f7ffffff68d4f39dc28399ff73cbf619fce557fffffa5ff5b771821ac58b490527033c980, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000003b800000000000000000000000000000001d6a7fffffffffffffffffffffffffffffa597a77fffffffffffffffffffffffffffe40f0ba580000000000000000000000000fcdbc03b2d80000000000000000000000025d80c79701c8000000000000000000002016841db0b00d2⟩,1,1,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe019 : confirms patch019 z019 indicator .pos=true := by decide +kernel
lemma cell019 : Plane.Sweep system tests (Passed indicator .pos system tests) patch019 patch019 :=
  cell small checked019 rfl rfl probe019
end PL01.Family.TwoQuery.Slate.Profit.Delta
