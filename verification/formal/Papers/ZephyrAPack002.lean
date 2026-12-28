import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z020 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x6e0c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffe58edc180000000000000000000000000015d56ad4e800000000000000000000000004b1a6d504a7ffffffffffffffffffffffcf92492415d17800000000000000000000565021e8cabae777ffffffffffffffffffb05465130628ae6ac7fffffffffffffffff7937d2f48b07bd7cfd800000000000000b5fcc89cea9c9fafec6ad7fffffffffffe8a1516ed5473623adc887fb80000000001894decad97e78bf351a25470b8000000008e3388e0ab54555ce0e13f237457fffff9b184b71e70c3b6c1563f9cdb2aba28000c1070a8c6974be502a5c3f1b30ac6f30
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1374febebd98af9255de96fb58a83ef48
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff8d24388000000000000000000000000000745f1d317fffffffffffffffffffffffffec4e00b05f7fffffffffffffffffffffff4ab5537f8b1580000000000000000000019b18a830d4306d7ffffffffffffffffffe149209009d007d2f800000000000000000b66f6392fe474d2e748000000000000002c99aadba049f7a3be67b7ffffffffffff71e430f662649700e36729a80000000000f825399bc196178f26e2768557ffffffff979df34f409303bd0723bfb1e8a7fffffbfab55a04bb34e2994a5d054ea734e7ffffffc7664f3562062230c43b056402b01, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffd7ffffffffffffffffffffffffffffffffa9b8000000000000000000000000000001718f57fffffffffffffffffffffffffffc91b67048000000000000000000000000030883f8083800000000000000000000000f769f4da10e980000000000000000000028cd679a89e7ad5⟩,46,61,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe020 : confirms patch020 z020 indicator .neg=true := by decide +kernel
lemma cell020 : Plane.Sweep system tests (Passed indicator .neg system tests) patch020 patch020 :=
  cell small checked020 rfl rfl probe020
def z021 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x6e8c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffe6642c4800000000000000000000000000149d1f2808000000000000000000000000059b13a174b7ffffffffffffffffffffffcfc5d3f717f9f800000000000000000000549d279522cb77f7ffffffffffffffffffb3001903af81813837fffffffffffffffff56f2cd684149bc8991800000000000000b5c3c742071125ee2e4e37fffffffffffe8da27dafc6b688dc532eea480000000001837d5c35d77dac8e497b5513080000000092c6b64098a6d3e417f069460cb7fffff9b2a5b445da3a1173c3106434104438000c0a22bd3917550c9fbd15190d49149ff
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1365226aa4fe1eba6033c978fe521b91b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff901e2680000000000000000000000000006f26b79e7ffffffffffffffffffffffffff13319a6597fffffffffffffffffffffff49d8de8f1c92800000000000000000000195111bdc38e76f7ffffffffffffffffffe20f71a7f7de47972800000000000000000a92912308bf12705908000000000000002ce9220cb44500ef2286e7ffffffffffff72a7f889fda6d58416e9e3d80000000000f5fa3638753fbb3d05d05007a7ffffffff9abebfcc8d07356f2165071e5837fffffbf9e7c355d4c8065cff12ca22e3c277ffffff70fc814e886d96b2807e27d05e54e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffd7ffffffffffffffffffffffffffffffffa8980000000000000000000000000000017000e7fffffffffffffffffffffffffffc98150dd800000000000000000000000002fbff58852800000000000000000000000f77e94a240db80000000000000000000028dcde6be9560ea⟩,70,93,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe021 : confirms patch021 z021 indicator .neg=true := by decide +kernel
lemma cell021 : Plane.Sweep system tests (Passed indicator .neg system tests) patch021 patch021 :=
  cell small checked021 rfl rfl probe021
def z022 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x6f0c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffe7373a9800000000000000000000000000136ec5f32800000000000000000000000006774bfbe0c7ffffffffffffffffffffffd0023aa8ad56580000000000000000000052ec256358b7bb37ffffffffffffffffffb59e3ccd1c484011d7fffffffffffffffff35d5ee799cbaff4249800000000000000b57e23bbc5278667d61377fffffffffffe912ea7a7c01801803ecab2d800000000017dbafef49a238b6fe22fa89f88000000009748873d2d50667fd4d50a076627fffff9b3cfc66486950baa7c00a5b5d9d668000c03d5f7361f244bc90c82e48a717f985
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x135553e475117aa48db7c6dbe9cf16e0c
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff92ff8380000000000000000000000000006a25275a7ffffffffffffffffffffffffff5e399cb987fffffffffffffffffffffff49004374cb3880000000000000000000018f5332e3f21d0f7ffffffffffffffffffe2cde7e9f30a518988000000000000000009c314d5d1d0c661aba8000000000000002d401b0f44550f41e22177ffffffffffff7354362e736e2860155871d80000000000f3dc459c0b19ce9849d67222e7ffffffff9e0f84fd3773609f1298761dc037fffffbf9205cee2333b9101dd4e88b4690b8000002742cf7f32e306dedb88a8986b2a42, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffd7ffffffffffffffffffffffffffffffffa7780000000000000000000000000000016e8c57fffffffffffffffffffffffffffc9efc81a800000000000000000000000002ed8618f57800000000000000000000000f74c6a4c377280000000000000000000028ec56e849f8b41⟩,3,4,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe022 : confirms patch022 z022 indicator .neg=true := by decide +kernel
lemma cell022 : Plane.Sweep system tests (Passed indicator .neg system tests) patch022 patch022 :=
  cell small checked022 rfl rfl probe022
def z023 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x6fcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffe86f0e42f780000000000000000000000008ddd3c1ed88800000000000000000000001ea72f73c9aac7ffffffffffffffffffffa0d8abd36c2d8e880000000000000000005066fb7f6ca18d64b7ffffffffffffffffdcb914fccf2a210ad1e7fffffffffffffffc1923de63d93dbf72d738000000000000169fddc8f2ee699bd42e4b77ffffffffffe967e0d62bdb8fd97eab067cf8000000000ba9903786c562896db07c8fcc880000000277ac425f14a1166b680a68054357fffff36b3f3ac4b9333be8dbdddcce481148000bfa65084401b21c9d31d9695b46b563c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x133db80abf9da6b2f0c7925fc4642a393
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffff9767c43fb8000000000000000000000000316592fdf887ffffffffffffffffffffffff2166d747d217ffffffffffffffffffffe90806da32b31c280000000000000000001864e5b70336fffd67fffffffffffffffff1f5f83660d103f19aa800000000000000022562caa39781c6dff23800000000000005b587a34ccf35e73e6e3137fffffffffff747567e5ad5c3604e8b612a480000000007854474e199e3659a2bb9336cb7fffffffe8b06fdd6308e529b7ec1d2f25a57fffff7f001f374e2afe71fbc6bfe70bfba980000035145a6b17c4bc96dd6e18d7f619d9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000027fffffffffffffffffffffffffffffffff6d7fffffffffffffffffffffffffffffff4bf98000000000000000000000000000016c2f727ffffffffffffffffffffffffffe54599a2480000000000000000000000000b68e11f03f800000000000000000000001ee918a90415c80000000000000000000029038c502a1008a⟩,71,95,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe023 : confirms patch023 z023 indicator .neg=true := by decide +kernel
lemma cell023 : Plane.Sweep system tests (Passed indicator .neg system tests) patch023 patch023 :=
  cell small checked023 rfl rfl probe023
def z024 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x70cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffea04d70c8880000000000000000000000007cc972f297d800000000000000000000002460ad38630497ffffffffffffffffffffa2286fac1b89fea80000000000000000004d14558d9dc1ebdf77ffffffffffffffffdf2efa61b0684c0d6697fffffffffffffffb2adf9607bb1b5af728280000000000001685a136b2d304b2c9025b57ffffffffffe9d8c0e74dede4913979c26918000000000b5011a6bee0e94b0c7b708d87b8000000029a22444bf4d888c93a1d5fb34817fffff37051360aa840d11429c33f35e02208000bedd2cabe177e95615d7c674b017d31a
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x131e6e19d7e72f22152e46a147ec578aa
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffff9d5521acf80000000000000000000000002caf7737cfc8000000000000000000000001288a18136b77ffffffffffffffffffffe90163dfd0376d98000000000000000000179d6624b3646f8ba7fffffffffffffffff2b2859aeb692e8038680000000000000001c574efbe32ec9fcffa9800000000000005c39c79e4807105f9d54bb7fffffffffff761b230c925fcbccec1db22d8000000000763098aa8052658a9bb50cb55e7fffffffea2aaf5aeece334772e6af69604c7fffff7ed2f24053f9dd11583ae76eca49ba800000048a981e71f0e7ff4f7e4c62250434, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000027fffffffffffffffffffffffffffffffff7d7fffffffffffffffffffffffffffffff488280000000000000000000000000000168d0597ffffffffffffffffffffffffffe5a6fb19c80000000000000000000000000b0d2d0cdcc800000000000000000000001ef287ff2a71c80000000000000000000029227d1a0ce77cb⟩,41,55,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe024 : confirms patch024 z024 indicator .neg=true := by decide +kernel
lemma cell024 : Plane.Sweep system tests (Passed indicator .neg system tests) patch024 patch024 :=
  cell small checked024 rfl rfl probe024
def z025 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x71cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffeb8de7a1f180000000000000000000000006ce15005ef2800000000000000000000002964ca29f16567ffffffffffffffffffffa3addccf6a647fa800000000000000000049ce744885e94a9087ffffffffffffffffe18a7c67cb2c3ef2b4c7fffffffffffffffa4d77fc0748c0a3af8a18000000000000166601fd284ef8bd96e02e57ffffffffffea491028caef93f482388a95e8000000000af8557d95dd4a696eae1fa4ce6800000002bb8e6eb2c3c736460a261624e767fffff375a7129bb64859cbb25bd2086dd218000be145c150675b1ccbcb7e4bf5b2607d1
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x12ff5bc0ecab92b2e11db626f1ae5ad6d
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffa3171014d8000000000000000000000000284510654df8000000000000000000000002ff82ca0040b7ffffffffffffffffffffe9094e41afac484800000000000000000016d9deed5a88821b97fffffffffffffffff36730a39b208f68587800000000000000016a47742b22ccc6df207800000000000005d0e1764405f2f4529ff6b7fffffffffff77b02e96aca2cbb076c99cb280000000007416d0ee7287322430c6af00397fffffffebaab05e69595d8603e05c1ca0bc7fffff7ea8c6b8e454c82fc59083b68eec8f800000031f7cb571a5c62ad24828af9b6e9b, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000027fffffffffffffffffffffffffffffffff8d7fffffffffffffffffffffffffffffff45468000000000000000000000000000016579227ffffffffffffffffffffffffffe60b9207d80000000000000000000000000aabba55a7c800000000000000000000001ef37ae35fb83800000000000000000000294170cbd607c1f⟩,49,66,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe025 : confirms patch025 z025 indicator .neg=true := by decide +kernel
lemma cell025 : Plane.Sweep system tests (Passed indicator .neg system tests) patch025 patch025 :=
  cell small checked025 rfl rfl probe025
def z026 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x72cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffed0918080980000000000000000000000005e1ad5cb5fc800000000000000000000002dc030460c48b7ffffffffffffffffffffa5621d22aa94b6e800000000000000000046971b815084678ea7ffffffffffffffffe3cc086cce0e06b8e947fffffffffffffff98035cf56d5c71e012518000000000000164163212780ae2091abcf27ffffffffffeab8b4a6b4a599f2295960a0c8000000000aa25944404240ba147f13cf458800000002dbf60530a06ddf897a8c4176fae7fffff37b3ec20db03c8224b9426f93c60748000bd4be2ed426b218de1a7e178428fc83f
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x12e0811ed866cb5e9e17f80660de2c9bc
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffa8bd4fdfc8000000000000000000000000241bfe9b29b8000000000000000000000004a7d5827278a7ffffffffffffffffffffe9238f9b961522980000000000000000001615e7aa7451726097fffffffffffffffff41659d7f77dac7cd908000000000000000113dd0ad6c0e202d765f800000000000005dbda5e8e839648bac25897fffffffffff794d5217ce1ddb646baab1f08000000000720217521c0885bf05f191cf567fffffffed228bd57581e4d70479e39d08f77fffff7e8195b01eed5d40aca86717d431477ffffff9e4966c454e77ce93206e56836f25, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000027fffffffffffffffffffffffffffffffff9b7fffffffffffffffffffffffffffffff426a800000000000000000000000000001620c3c7ffffffffffffffffffffffffffe66ebea4d80000000000000000000000000a4cc82c01a800000000000000000000001ef4d647a4c7b800000000000000000000296064cc935689f⟩,71,96,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe026 : confirms patch026 z026 indicator .neg=true := by decide +kernel
lemma cell026 : Plane.Sweep system tests (Passed indicator .neg system tests) patch026 patch026 :=
  cell small checked026 rfl rfl probe026
def z027 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x73cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffee758305c78000000000000000000000000506b423900380000000000000000000000317f173ea64847ffffffffffffffffffffa73ed6faa3e967d8000000000000000000436fd3b587ef97c347ffffffffffffffffe5f418fcb7d7a0fd6527fffffffffffffff8c264fbb16d1952bdec280000000000001618236556749ac6ca050c87ffffffffffeb2796518795e26ee9d742a728000000000a4e1a1ef2cd23b51e079608399800000002fb5e4363634bb64a9057d20d6167fffff381164075d006a5a404d8fe806f9048000bc83c541961c6a42e4104e8aec6990b3
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x12c1de4b623fcb0c271c1c44a706abf46
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffae3865e1d800000000000000000000000020363dc6af58000000000000000000000006256870c15ff7ffffffffffffffffffffe94b94f68a13ef78000000000000000000155474c9fa7fe97f77fffffffffffffffff4befa4b5010087a98680000000000000000c1e2df3f9088528fb81800000000000005e575af32ec4e8094961787fffffffffff7ae55c53e348623ba339dc6880000000006ff4942073c6fbf4534ddc3dab7fffffffee9990febe71731d0840bdb5e48c7fffff7e5d5310a9b27fe2074797e8046938800000052e631fb9bfeb6df91c6054af46db, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000017fffffffffffffffffffffffffffffffffa97fffffffffffffffffffffffffffffff3fd38000000000000000000000000000015e9a137ffffffffffffffffffffffffffe6d2e8619800000000000000000000000009ec3336f74800000000000000000000001ef1fb046e639800000000000000000000297f5832b98a8fd⟩,67,91,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe027 : confirms patch027 z027 indicator .neg=true := by decide +kernel
lemma cell027 : Plane.Sweep system tests (Passed indicator .neg system tests) patch027 patch027 :=
  cell small checked027 rfl rfl probe027
def z028 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x74cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7fffffffffffffffffffffffffefd27eec12800000000000000000000000043c73e1db268000000000000000000000034ad3d11ffdae7ffffffffffffffffffffa93e287de5a055480000000000000000004059ee5a729003d097ffffffffffffffffe803340883a4fd69fa67fffffffffffffff81354ef88522f799c713800000000000015ea9d5e41dca3e909707d57ffffffffffeb959ee9117ded3fb8431a13680000000009fb94d549c75e8b46a2003004c80000000319cc5bc8cf1a9a2975421d69f0c7fffff3872b94579976e07a61444d73f265a8000bbbc06ff172c01e75d752f99c6676dd5
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x12a3735788b90ce5e53ef69826f671887
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffb3903706380000000000000000000000001c8dbf8d8b58000000000000000000000007795d226912a7ffffffffffffffffffffe983715a1a62f3680000000000000000001492fdfcd06c7d1af7fffffffffffffffff5626cbe8b6e732ade180000000000000000746d4dcf1b10bbb0893800000000000005ecba98525b9ba9a00e8f27fffffffffff7c88036d1aaa7b55eede033980000000006debab820261c021de0fdcbf6a7ffffffff00662e414c22248f605849637fa7fffff7e3bf2b16e1b7437f2b724732925678000000030f152ef59c3c83b6e1ca002deb5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000017fffffffffffffffffffffffffffffffffb67fffffffffffffffffffffffffffffff3d9a8000000000000000000000000000015b113c7ffffffffffffffffffffffffffe734e3a338000000000000000000000000098f55500e0800000000000000000000001ef0f2ff2bded800000000000000000000299e4a2820770ec⟩,11,15,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe028 : confirms patch028 z028 indicator .neg=true := by decide +kernel
lemma cell028 : Plane.Sweep system tests (Passed indicator .neg system tests) patch028 patch028 :=
  cell small checked028 rfl rfl probe028
def z029 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x75cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffff11f96d3b7800000000000000000000000038230738625800000000000000000000003755e08e1d5387ffffffffffffffffffffab5aa2c6d0f76cb80000000000000000003d5689fdb5252f35b7ffffffffffffffffe9f9e93e868319f09147fffffffffffffff77258e5e7ebde1f6de23800000000000015b9278850ced5ac25cbcb57ffffffffffec02b9e7c0fcb377e4b74481880000000009aac5d95cc60a1431ad394a96c800000003374576b379c335c9236f3bbf1027fffff38d7cce918b779cd97b9dacc1b2f7b8000baf4abf3966793040312526374bae8d5
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1285404dca5a1d0b0a64401c0ff18192a
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7ffffffffffffffffffffffffffb8ba6a59d80000000000000000000000001922dfd4d5e8000000000000000000000008a7205ec7f777ffffffffffffffffffffe9c7af31bf6d474800000000000000000013d395b3f171408d17fffffffffffffffff6000a6e918a0769f17800000000000000002b36411ea395016b33a800000000000005f2529aa6e1f30296482e47fffffffffff7e2c2ff334cf5710e542c80480000000006be8cf4b24c66e2b01c975dee77ffffffff16e0367c99f31c3576297ba57677fffff7e1d687b0b18a72120474120ba53c07ffffffe3d603fd04b15b3713811e6334995, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000017fffffffffffffffffffffffffffffffffc37fffffffffffffffffffffffffffffff3bac800000000000000000000000000001577d2d7ffffffffffffffffffffffffffe79654258800000000000000000000000009335dfd9e7800000000000000000000001eee97a96696e80000000000000000000029bd39de4052497⟩,65,89,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe029 : confirms patch029 z029 indicator .neg=true := by decide +kernel
lemma cell029 : Plane.Sweep system tests (Passed indicator .neg system tests) patch029 patch029 :=
  cell small checked029 rfl rfl probe029
end PL01.Family.TwoQuery.Slate.Profit.Alpha
