import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z010 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x690c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffdd04971800000000000000000000000000243a046f57fffffffffffffffffffffffff85d258eb8e7ffffffffffffffffffffffcff1dc53f06c58000000000000000000006769f14c5e7fa417ffffffffffffffffff92ae8a39c70b14db580000000000000000114adcf578a4b57b245800000000000000b51b4301a19c41e7f17dd7fffffffffffe6686a6d1a5c7f6653e3c9c880000000001c6824f667abe9eabc7bc32ce78000000005c943af4e0302e0b26a061fc77e7fffff9a84cf537605cf4b97aca8a1b886f48000c4fb2cb445219cf9df6658d6c1d68d6d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x14168a73dac9ac28b3cbd138717526d27
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff70939f8000000000000000000000000000afbefeec7fffffffffffffffffffffffffae3593b3567fffffffffffffffffffffff5faa01fc06ce8000000000000000000001d3b616b58a41ec7ffffffffffffffffffd8f7c785409db74b38000000000000000014e1104df1cbabcfeca800000000000000284ee83127426dd74cf767ffffffffffff6ac58609e6b6d8a865b0f31800000000010e570c078da04c604bbb294a07ffffffff76ca811f5c65a1cd9630cf61c5f7fffffc042145732afdb016fa95756b8cdd08000000956d3bf1bf5afa019a0b41aca2d9f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffb7ffffffffffffffffffffffffffffffffb7b80000000000000000000000000000017f8737fffffffffffffffffffffffffffc50895558000000000000000000000000038c0518e71800000000000000000000000f668f4a4800380000000000000000000028330981317747b⟩,10,13,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe010 : confirms patch010 z010 indicator .neg=true := by decide +kernel
lemma cell010 : Plane.Sweep system tests (Passed indicator .neg system tests) patch010 patch010 :=
  cell small checked010 rfl rfl probe010
def z011 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x698c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffdddd975800000000000000000000000000229b4fa657fffffffffffffffffffffffff9e2b18a12d7ffffffffffffffffffffffcfad2a60e907e80000000000000000000065b831810071c897ffffffffffffffffff95e3146116673c63c800000000000000000e58e288cb0793114db800000000000000b57a230837bd3dd41ea0c7fffffffffffe6a1123adac82ebb7366129d80000000001c0237e5d5d15869ae9af2543980000000061de301f079ee972f159db6c4ae7fffff9a90b6ad1dcd9221ddc2aa05d7cbe98000c495b7692adfa463036ad4b1b2cf716f
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x140625df807923fdc3636e7f9c80141fe
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff733eeb8000000000000000000000000000a939b3717fffffffffffffffffffffffffb59416c2807fffffffffffffffffffffff5c72017462c78000000000000000000001ce69a3a62ca74d7ffffffffffffffffffd9d926dfc5999ac4c8000000000000000013d48c10a8aa5a43d9e80000000000000028d57c9663575c08278907ffffffffffff6b73b8f638fe9260ca5d3a6800000000010c126d96a550e42a5bb73698c7ffffffff7a2a4fd93e76c919dc91edebdcd7fffffc0312313d657823345e76766887a9380000002287e43123f3b7e7b56305674af66, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffb7ffffffffffffffffffffffffffffffffb6180000000000000000000000000000017e4147fffffffffffffffffffffffffffc57132c48000000000000000000000000037eb77de28800000000000000000000000f692bca51862800000000000000000000284271c78a60cbc⟩,43,56,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe011 : confirms patch011 z011 indicator .neg=true := by decide +kernel
lemma cell011 : Plane.Sweep system tests (Passed indicator .neg system tests) patch011 patch011 :=
  cell small checked011 rfl rfl probe011
def z012 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x6a0c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffdeb83198000000000000000000000000002106d10617fffffffffffffffffffffffffb56a3d90da7ffffffffffffffffffffffcf775787b92f580000000000000000000064044ae40c128d87ffffffffffffffffff990a07958a4ef7ba4800000000000000000b7d285ce89767e3703800000000000000b5c79a2094be87519982b7fffffffffffe6d9d4f2bdff6b5dfee4e3a980000000001b9d2dac1f808a5af6c620c29480000000067151e1889b2874e416607234f67fffff9a9d4614866450ebd4a0fc8d3befec8000c4304e59a3e3b300e3362afc2a5f5c5e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x13f5cebd477b09586614dcc56efb1f5bf
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff75f55a8000000000000000000000000000a2d9a15a7fffffffffffffffffffffffffbcab7635ab7fffffffffffffffffffffff5979bfac44f88000000000000000000001c9127fd91d4f867ffffffffffffffffffdab6c1ee28c261fbe8000000000000000012ce367251c69db166f800000000000000295837f266f15b60ffb577ffffffffffff6c1f74494070ef12cbb184f8000000000109d2d362f8472109621e8ae797ffffffff7d8dcbdf72ddcc8ce65c352eaed7fffffc0209e2a76fc2c1705a22d74d931e3800000054c6ede7838fb5a75616287e446f0, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffc7ffffffffffffffffffffffffffffffffb4780000000000000000000000000000017cf9b7fffffffffffffffffffffffffffc5db2e408000000000000000000000000037115a0594800000000000000000000000f6ad9bd61f0f8000000000000000000002851dc1b93dcebe⟩,59,77,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe012 : confirms patch012 z012 indicator .neg=true := by decide +kernel
lemma cell012 : Plane.Sweep system tests (Passed indicator .neg system tests) patch012 patch012 :=
  cell small checked012 rfl rfl probe012
def z013 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x6a8c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffdf93e0a8000000000000000000000000001f7c989e87fffffffffffffffffffffffffcb96d2d7a57ffffffffffffffffffffffcf4fb5fa8b124800000000000000000000624ec03bfe757e97ffffffffffffffffff9c2354afc2d7bd8918000000000000000008b74f19c13e72a8756800000000000000b6042cae6a39e0a2033017fffffffffffe712ad38b809f1021897dd1480000000001b3906aa276259d06570d54d9f8000000006c392f731a95408c17f6a0849cb7fffff9aaa7b2b72a032f5f6a17533a87cc18000c3caf22c8e5e7e2a417646099f6e6059
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x13e58518ef82786648cc600c347ad67cc
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff78bcb580000000000000000000000000009c96a74c7fffffffffffffffffffffffffc37f8cc7d27fffffffffffffffffffffff56c98435b1df8000000000000000000001c399bf8df7384b7ffffffffffffffffffdb9253c6aaa4e505a8000000000000000011cd9ab2ee9c419fadc80000000000000029d4187ce5cd8f97e5be17ffffffffffff6ccfcc16107dc378cb836d78000000000107948e7ed9aafb20d959788527ffffffff80e6d7c8c3a2be28ccab2e18c2a7fffffc01084eb3895a5c705dcf1966f25348000000487fba5234063cd7e1312a04abb55, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffc7ffffffffffffffffffffffffffffffffb2e80000000000000000000000000000017ba707fffffffffffffffffffffffffffc644482e80000000000000000000000000363b257f59800000000000000000000000f6cb6c7493dc80000000000000000000028614848413814d⟩,13,17,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe013 : confirms patch013 z013 indicator .neg=true := by decide +kernel
lemma cell013 : Plane.Sweep system tests (Passed indicator .neg system tests) patch013 patch013 :=
  cell small checked013 rfl rfl probe013
def z014 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x6b0c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffe07027b8000000000000000000000000001dfcb07457fffffffffffffffffffffffffe0b7ec83ee7ffffffffffffffffffffffcf359c557ddbb80000000000000000000060980e46f0c7add7ffffffffffffffffff9f2ef08657f406906800000000000000000606f70b4652394ef5f800000000000000b6305cd83773fa597a2667fffffffffffe74b95d9c2957d03d792e44c80000000001ad5c32bb236c156a188c838a2800000000714a8ed09b92c77c3baa6f7a94b7fffff9ab85398f89b45d9e93c1d666681978000c365a3866ced082eae08d5e091799c08
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x13d548fd9e91bd0a7382ab7a833a4d185
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff7b902080000000000000000000000000009674555c7fffffffffffffffffffffffffca10e3a9257fffffffffffffffffffffff545b0e3c733b8000000000000000000001be0a2b85b2760c7ffffffffffffffffffdc6b389a235a218f48000000000000000010d2c6c8bdf477e6b238000000000000002a4a4e53c80a0d512288d7ffffffffffff6d823cb3ef157a2526c3625800000000010558e3bd8ac8e0bc6e2dfe4d47ffffffff843a38f1b40981cd33182e3632b7fffffc000d67b09387c3eb592df0e27227380000004a0a32a1db06c548d1a8cde8877af, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffc7ffffffffffffffffffffffffffffffffb1680000000000000000000000000000017a4cd7fffffffffffffffffffffffffffc6ad3f3a800000000000000000000000003565c8d1cb800000000000000000000000f6e63412768a8000000000000000000002870b6347a2eb76⟩,29,38,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe014 : confirms patch014 z014 indicator .neg=true := by decide +kernel
lemma cell014 : Plane.Sweep system tests (Passed indicator .neg system tests) patch014 patch014 :=
  cell small checked014 rfl rfl probe014
def z015 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x6b8c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffe14c9238000000000000000000000000001c871ce427ffffffffffffffffffffffffff4d4a38fe37ffffffffffffffffffffffcf2865a2f73c28000000000000000000005ee0abe2673e0547ffffffffffffffffffa22cd3be3575ee27d80000000000000000036bc03cb4e2d5cdbbd800000000000000b64caa8573eaa2f9472dd7fffffffffffe78489cb298876729bf94c1e80000000001a7363680984ca2eeb5bef92e4800000000764966df34c8531ecf619bc551c7fffff9ac6cd09837a6b566219115703b5078000c30063096becd219e3aa518911c3d436
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x13c51a75e3d1c2da8aa7e3e46b8ef82a0
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff7e74608000000000000000000000000000906c4ecb7fffffffffffffffffffffffffd061e891757fffffffffffffffffffffff52363eb110378000000000000000000001b84fe719ef065c7ffffffffffffffffffdd42dfacc8b81700a800000000000000000fdd78aa088e9599c048000000000000002ab809e8fae8fad8cd9167ffffffffffff6e3d1abc9f370b139a3520380000000001031cc5dfe49a3a55542ef19487ffffffff877ae24b8616f4b39b620135f4b7fffffbff19203226ee68e9ad3315f6c16c17ffffff887f41201d6334e65b40f191cefaf, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffc7ffffffffffffffffffffffffffffffffb00800000000000000000000000000000178e2b7fffffffffffffffffffffffffffc713f88f800000000000000000000000003499859ea5800000000000000000000000f70e7e782783800000000000000000000288025c526b8236⟩,16,21,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe015 : confirms patch015 z015 indicator .neg=true := by decide +kernel
lemma cell015 : Plane.Sweep system tests (Passed indicator .neg system tests) patch015 patch015 :=
  cell small checked015 rfl rfl probe015
def z016 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x6c0c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffe228b358000000000000000000000000001b1bdd0258000000000000000000000000007f4121f2f7ffffffffffffffffffffffcf27715d86a218000000000000000000005d290a333bd18b47ffffffffffffffffffa51cfa9c360712dc98000000000000000000e54a9296ea2e147b6800000000000000b659935d59c115b437e987fffffffffffe7bd8429d71b10ad2959d5a980000000001a11e7829b7bc177225ed79ac98000000007b35e2558d124d5cc645aa3ac487fffff9ad5e52ed4b9626a02d637a374a16e8000c29b315566d196a1faa440054a8b78f9
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x13b4f98bba619952d991d4b6db6be327e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff81531380000000000000000000000000008a93a21a7fffffffffffffffffffffffffd670edf76e7fffffffffffffffffffffff503949d88a5e8000000000000000000001b2af6cc17eeeb67ffffffffffffffffffde14d1b0fc8eb7d23800000000000000000eee29ac04114c443658000000000000002b26460294bb17ecd057b7ffffffffffff6eecf56388724ac3f1aba9b8000000000100e979548f7c7a634ddf669187ffffffff8ad02f1ace84ebfbee415ca68c27fffffbfe2b6c4a3da01cf44a2c009c022d5800000077ff2b798c2bc85a8c13019756f0d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffc7ffffffffffffffffffffffffffffffffae980000000000000000000000000000017782d7fffffffffffffffffffffffffffc77ec1ad8000000000000000000000000033bd8fda3b800000000000000000000000f712920ba036800000000000000000000288f96d0c934d88⟩,19,25,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe016 : confirms patch016 z016 indicator .neg=true := by decide +kernel
lemma cell016 : Plane.Sweep system tests (Passed indicator .neg system tests) patch016 patch016 :=
  cell small checked016 rfl rfl probe016
def z017 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x6c8c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffe30425c80000000000000000000000000019baeaf78800000000000000000000000001a1d4ffd487ffffffffffffffffffffffcf32236f835198000000000000000000005b7194cd8fa33d97ffffffffffffffffffa7ff64d7fd9e9628b7fffffffffffffffffe7335e384160d9bee7800000000000000b65792c6486dd6e4867ad7fffffffffffe7f680399fa7ac244fdb4f60800000000019b14f8b9804307c765908962e80000000080102bef1fb0ba0f565cbb388ce7fffff9ae599c004ffaaf7a8cc0dcf6976228000c2360f07ed7c153cbe775cd81cf4371c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x13a4e6488c1dfeaad8f1a3f2947e9fb75
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff8443a5800000000000000000000000000084d1606a7fffffffffffffffffffffffffdc42d353667fffffffffffffffffffffff4e88d0c8306b8000000000000000000001acd8a5b9d4bfa37ffffffffffffffffffdee67bc45925ad2c8800000000000000000e0425ba838007d63338000000000000002b8a1c82a0abc526495f67ffffffffffff6fa9b4a9b3460496b371ee780000000000feb3a07872ae2c94e140b07f27ffffffff8e09310e07cf94d925f07c933477fffffbfd443f6372b1b95ac794b5618eb7a80000000b1a12a29f367420ecadf0ed23187, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffc7ffffffffffffffffffffffffffffffffad48000000000000000000000000000001760d87fffffffffffffffffffffffffffc7e5bbea8000000000000000000000000032f0b4f781800000000000000000000000f7305d6d4bd1800000000000000000000289f093535a81bf⟩,22,29,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe017 : confirms patch017 z017 indicator .neg=true := by decide +kernel
lemma cell017 : Plane.Sweep system tests (Passed indicator .neg system tests) patch017 patch017 :=
  cell small checked017 rfl rfl probe017
def z018 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x6d0c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffe3de8ba80000000000000000000000000018643c594800000000000000000000000002b576f5a057ffffffffffffffffffffffcf47e4308d05a80000000000000000000059bab1dcaf4d0057ffffffffffffffffffaad41570135a9ff427fffffffffffffffffc15220faae9925f680800000000000000b64721e5b841f5302eecd7fffffffffffe82f79648d60e01c8e90f49a800000000019519b808affd2cc934b1dd77f80000000084d86e68af1b36059c12a4c065e7fffff9af5e8798481f259a046d989bb6fb68000c1d0fcbc4991780f4b06600fd1230a34
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1394e0b53460e55467a973f7b4314667e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff87370180000000000000000000000000007f332d747fffffffffffffffffffffffffe1d73a35547fffffffffffffffffffffff4d0dba7a1f4b8000000000000000000001a6f916f699eba37ffffffffffffffffffdfb4f1f4331e0b066800000000000000000d1fadf81b6eddd097a8000000000000002be9874c64d24150af56e7ffffffffffff7066852848b638220902ead80000000000fc814a81238e28c7dd474f5017ffffffff913fe6091aaa315db0f19c0a8797fffffbfc638acc488a152cb61c3b99a3ad77ffffffe032901d9cfe8d29bde2d4fa2a07e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffc7ffffffffffffffffffffffffffffffffac080000000000000000000000000000017493e7fffffffffffffffffffffffffffc84d114f800000000000000000000000003222a2010a800000000000000000000000f7470c3ae07980000000000000000000028ae7ce65a75872⟩,53,70,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe018 : confirms patch018 z018 indicator .neg=true := by decide +kernel
lemma cell018 : Plane.Sweep system tests (Passed indicator .neg system tests) patch018 patch018 :=
  cell small checked018 rfl rfl probe018
def z019 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x6d8c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffe4b78de8000000000000000000000000001717c27f4800000000000000000000000003ba979c1fd7ffffffffffffffffffffffcf682061153ce8000000000000000000005804c24ad7c33397ffffffffffffffffffad9b127f3a0a77f987fffffffffffffffff9caaf172aef8948028800000000000000b628b7a0b795ea97247517fffffffffffe8686b3a2c194fea63b3fa70800000000018f2cb4cf3b879ae4a7965cc9a800000000898ed47cd47d5951da964c1eea97fffff9b06cf1d1af3a66377a96574b699208000c16bfb0b83d2e311089122f26a9be583
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1384e8da02b8e9c1d1f39f7faea0af4e1
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff8a2b73800000000000000000000000000079b931eb7fffffffffffffffffffffffffe72fcd2cb27fffffffffffffffffffffff4bc547552cf48000000000000000000001a1132848ff3c7b7ffffffffffffffffffe080293e9e607fd21800000000000000000c40a71c9c8985a96c58000000000000002c44c48074e2b473f230e7ffffffffffff71231cdb09afda2f532409c80000000000fa5285f335bdb8aaff14e21277ffffffff9474d518a55cd789fe8715d871b7fffffbfb8942ba3561c2a23c99cbe61c9d07fffffffee5c11e49c3411e2315df9aae400, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffd7ffffffffffffffffffffffffffffffffaad8000000000000000000000000000001731687fffffffffffffffffffffffffffc8b4d6458000000000000000000000000031531523e8800000000000000000000000f755fc96a43980000000000000000000028bdf1bb80d652f⟩,34,45,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe019 : confirms patch019 z019 indicator .neg=true := by decide +kernel
lemma cell019 : Plane.Sweep system tests (Passed indicator .neg system tests) patch019 patch019 :=
  cell small checked019 rfl rfl probe019
end PL01.Family.TwoQuery.Slate.Profit.Alpha
