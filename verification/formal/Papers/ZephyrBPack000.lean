import Papers.ZephyrBProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Beta
open PL01.Family.TwoQuery.Slate.Beta
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z000 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x39f80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001a1a3ab07fffffffffffffffffffffffffeb26f323757ffffffffffffffffffffffff8a3ca95e99680000000000000000000001eca37f9a47a0f7fffffffffffffffffffe886d05fe3c7994b7ffffffffffffffffff455c8c49b8e7f1fb680000000000000002946756e170f62f256027fffffffffffffe1c7d1827538d9be4d93577fffffffffffe92a7c15c885837980034bd98000000000491a544a808cd0ae2a6712eaa57fffffffcdd144e4e39d4d3238e90a3d5eea7fffffa7b4234c584996b7d9ffabac5811138000e92456eecd8e203bd0b89a718a1d245f
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ac2981518abba51ccb236a00ec70d584
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000006188dc57ffffffffffffffffffffffffffa62e795907ffffffffffffffffffffffffef5ac98bcf5800000000000000000000007ae26f47d920b7ffffffffffffffffffff8ea6a6b60f91c1e7ffffffffffffffffffe27e04a06dde2835180000000000000000ba25f8c3d8810663e9f7ffffffffffffff48d4d55e825e47c45010b7ffffffffffffbe4b46c7b2d0ab00e54ec6480000000001d1dfe99f2f4a5cbc8c6dbce597fffffffdc480ef4b47baaa5a9a3194cff147fffffcfbc1253d7d18a7c16f18c8c7d6f397fffffffdf8e58b7397c031d79af10d0c255, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe18000000000000000000000000000000021aa800000000000000000000000000000057b5b7fffffffffffffffffffffffffffa476b220800000000000000000000000009ec10d5b78800000000000000000000000c0386d7acb7c80000000000000000000022fbf88c06c384f⟩,51,56,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe000 : confirms patch000 z000 indicator .falls=true := by decide +kernel
lemma cell000 : Plane.Sweep system tests (Passed indicator .falls system tests) patch000 patch000 :=
  cell small checked000 rfl rfl probe000
def z001 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x3a780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000019d1bd3e7fffffffffffffffffffffffffec5e88a2ef7ffffffffffffffffffffffff7c52bdc3f0780000000000000000000001e7c39a19672337fffffffffffffffffffe99a93e4c014c65d7ffffffffffffffffff39e5029b191dc4bdd800000000000000028f246be6d45a9f1cff67fffffffffffffe2be7e391f9c6bd0928b237fffffffffffe895ccaf94b43859755cd07a800000000048bdd340ea961c11cf43e0abbd7fffffffceac09b4e3fa1d56f61ee3f198e07fffffa750a0c932bf16056de539990f55bb8000e8cbd92c622c0512616cac55c0921009
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ab00a7cb35ca631a9cb2133c4e3cc129
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000060fbee37ffffffffffffffffffffffffffaaae68f107ffffffffffffffffffffffffeb92d8ec445800000000000000000000007a3f6a3303e6f7ffffffffffffffffffff92e3b633fc2b1047ffffffffffffffffffdefc28b9cd08629a280000000000000000b96aecb92a96ad7021f7ffffffffffffff4d17fe78e171773d7d6127ffffffffffffbaac0729642aaf671934fcb80000000001d102ba42bb46aab06e4b47a8c7fffffffdca168d15e4aa4fca799aef6c1f47fffffcf74fb67f692f2444f7e4acf49b59480000009abdb9563c77e327995b9057f2ae9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe18000000000000000000000000000000020f480000000000000000000000000000006258e7fffffffffffffffffffffffffffa4912239800000000000000000000000009d7aaab548800000000000000000000000c1448286e240800000000000000000000230804c3b7545ed⟩,10,11,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe001 : confirms patch001 z001 indicator .falls=true := by decide +kernel
lemma cell001 : Plane.Sweep system tests (Passed indicator .falls system tests) patch001 patch001 :=
  cell small checked001 rfl rfl probe001
def z002 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x3af80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000197c0de47fffffffffffffffffffffffffed92681a177ffffffffffffffffffffffff6f3dcb7055580000000000000000000001e25cbc63463ca7fffffffffffffffffffeaab731edf368a8f7ffffffffffffffffff2ef6a4c606e17f2558000000000000000289931d19dbc4b2ec8027fffffffffffffe3b32306f2d8ffd8f6de147fffffffffffe805e9a16baf1c5c2e494aea8000000000485f0915ce73cc80f2279c48907fffffffcf85b58f48f14a0c9b18e867e69e7fffffa6eed2b7dc2a55bd6d53ecb883c0768000e872f8c1db5f9d20b6e90d0a090cce79
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1a9d7488b9b2dc6a16e18dc9f8136e4c5
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000006032c087ffffffffffffffffffffffffffaf2c50c6c7ffffffffffffffffffffffffe7fd9f1d28580000000000000000000000796f7cd7b9ac17ffffffffffffffffffff97212ceecd664a07ffffffffffffffffffdb9eb3f0786cf909f80000000000000000b88c6770c26451f8bfb7ffffffffffffff515f2e116eb83769db6e57ffffffffffffb729a7ecf0dae6ec3b1e54280000000001d005c332c2aeadc13285188117fffffffdcf9dcef97fbfaeed5de773202f37fffffcf2e967a527f7f02ea25b01d0aaf8b7ffffffe81070b70f9ee98878c97c472ecd7, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe180000000000000000000000000000000203f80000000000000000000000000000006caef7fffffffffffffffffffffffffffa4ad1ad3800000000000000000000000009c47214ecb800000000000000000000000c25f031186088000000000000000000002314220d9df3725⟩,79,87,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe002 : confirms patch002 z002 indicator .falls=true := by decide +kernel
lemma cell002 : Plane.Sweep system tests (Passed indicator .falls system tests) patch002 patch002 :=
  cell small checked002 rfl rfl probe002
def z003 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x3b780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000191a266e7fffffffffffffffffffffffffeec1f910687ffffffffffffffffffffffff62fb1028e3e80000000000000000000001dc772ac0defc67fffffffffffffffffffebb9247722dab3ff7ffffffffffffffffff248fee0dc1ea31c678000000000000000283b725725c1d28fe4037fffffffffffffe4a5a339e38f79357c315d7fffffffffffe77ac87b6eee99ca72010e09800000000047fe08e5dc674f7c68d5f2e2c67fffffffd05e41b56368af0610ff77fa48ae7fffffa68eb6dfa117138ba3164fc87f27688000e819b7628fbdeb86b0d6ec46c01a992f
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1a8ad6b298c7c912bdf53bc6ffc1b05c4
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000005f3b1557ffffffffffffffffffffffffffb39d5dedd7ffffffffffffffffffffffffe497e5269e880000000000000000000000788126974f7e77ffffffffffffffffffff9b53d10db1f820a7ffffffffffffffffffd860be86028b5f80580000000000000000b79d2fd949d45d6e7a37ffffffffffffff559ccb91edd730ea634e07ffffffffffffb3b77e926e580298097820980000000001cf04caacd90efc9d19aed5dc87fffffffdd529652d4ae40e12e21453278797fffffcee8e30ac79033b71287023e48b3a07fffffff208e19a82b47569742fc88ea181e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe1800000000000000000000000000000001f8b800000000000000000000000000000076d8d7fffffffffffffffffffffffffffa4cc5cf6800000000000000000000000009b0949c937800000000000000000000000c36cb9b3e3a98000000000000000000002320505f6a75948⟩,68,75,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe003 : confirms patch003 z003 indicator .falls=true := by decide +kernel
lemma cell003 : Plane.Sweep system tests (Passed indicator .falls system tests) patch003 patch003 :=
  cell small checked003 rfl rfl probe003
def z004 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x3bf80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000018acfcb27fffffffffffffffffffffffffefecaeabe87ffffffffffffffffffffffff578764e114280000000000000000000001d61b0be61e1327fffffffffffffffffffecc362f4b311fa577ffffffffffffffffff1aaf36123de4dc046800000000000000027d9434c8eca954ba55e7fffffffffffffe595e383f540b4c542743f7fffffffffffe6f45e41c1945bb5ed061dee8000000000479ae5a2eae9d5f68ef4f978057fffffffd135a7a19a9c3de1affad8a3fbd07fffffa6304afa89de9c08a1ae8263843f4f8000e7c016bf967ce22ba2cea1e8ca2d8b03
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1a78317246496327de372e2337a2dd856
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000005e14cfa7ffffffffffffffffffffffffffb8022f01d7ffffffffffffffffffffffffe162297408b800000000000000000000007771f9b8111897ffffffffffffffffffff9f7ddd4af7fc6af7ffffffffffffffffffd5439fdb5e3da08e880000000000000000b69814f8862c14ab7ef7ffffffffffffff59d4c72292769af461fb07ffffffffffffb059b2aaaa899443bcfe2f980000000001cdf6cb4feec93af59adbef88f7fffffffddab2c4c5e1c2935e3a7ca7b2d3c7fffffcea3e0d8eff20517ea847496ffe226800000006b49b17abcc193085919149829d1, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe2800000000000000000000000000000001ed8800000000000000000000000000000080cbb7fffffffffffffffffffffffffffa4ee3e868000000000000000000000000099cb17ab21800000000000000000000000c476dfd89cf6800000000000000000000232c8f7d150eac5⟩,86,95,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe004 : confirms patch004 z004 indicator .falls=true := by decide +kernel
lemma cell004 : Plane.Sweep system tests (Passed indicator .falls system tests) patch004 patch004 :=
  cell small checked004 rfl rfl probe004
def z005 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x3c780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000183581de7ffffffffffffffffffffffffff112077d687ffffffffffffffffffffffff4cdf45a66d580000000000000000000001cf5065296a9697fffffffffffffffffffedc9ee2b466020eb7ffffffffffffffffff1152b31aee5c9731380000000000000002772deee57aebb7636b07fffffffffffffe683c9f6e0d1c824100f547fffffffffffe6729f7371fbb1325959876e80000000004735b211d48d5a15e73c2c6c2c7fffffffd20be106e8568d64492850fd468f7fffffa5d38cb5cc51c08398c220523adf8e8000e7661887ba681a3ef3d23d5c0e45eea1
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1a65853e3e6dae0c38aa479225188be03
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000005cc32ba7ffffffffffffffffffffffffffbc58c16627ffffffffffffffffffffffffde5be8c9a08800000000000000000000007643a875cfe047ffffffffffffffffffffa39e501ccd8ac5a7ffffffffffffffffffd24720a91ffb28eb780000000000000000b57dc2f66daaea3209a7ffffffffffffff5e06c767ff19111516d807ffffffffffffad104e24a3e0d1c9eac8bd680000000001ccdbc2d0a704957e24d3e19c07fffffffde0398e742cda5f2f0a8d9f660897fffffce5f8f8dc6ff8f39f1afd91a5bf63280000002000b0f025cb560b4d52553f0ae15, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe2800000000000000000000000000000001e2580000000000000000000000000000008a8767fffffffffffffffffffffffffffa512ac9a80000000000000000000000000988cea9f1c800000000000000000000000c57dc6282e498000000000000000000002338df3746e7272⟩,47,52,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe005 : confirms patch005 z005 indicator .falls=true := by decide +kernel
lemma cell005 : Plane.Sweep system tests (Passed indicator .falls system tests) patch005 patch005 :=
  cell small checked005 rfl rfl probe005
def z006 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x3cf80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000017b4a1d17ffffffffffffffffffffffffff2318d449d7ffffffffffffffffffffffff42fed965cac80000000000000000000001c81f1709a74487fffffffffffffffffffeecc8a275f2ca7867ffffffffffffffffff08787c58322c17d0a800000000000000027087ea9dc9dec042e1e7fffffffffffffe76f3dff6385e3351ac42f7fffffffffffe5f580114cad2f15bceef47d800000000046ce80c871573ee79c84deb0827fffffffd2e0e7d04eec58c9a117b9c03f4a7fffffa57879b23c54f31dda7bb4fde4f7738000e70bbe676d46b0cbdd0642d4c3d85469
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1a52d28b821e3e24ad93afbdd47bd705f
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000005b493677ffffffffffffffffffffffffffc09f4ad0e7ffffffffffffffffffffffffdb849d8d69a8000000000000000000000074f7b545ab2657ffffffffffffffffffffa7b44fe1a05457c7ffffffffffffffffffcf6b1aad6fcfa084a80000000000000000b44ea6d403fc08269497ffffffffffffff62329bbfb2cfec3a0bc457ffffffffffffa9db8d8a7cd1bfda0af942380000000001cbb34f6e219d81629701a29247fffffffde5bd19d4a2b324aa89d6244a4127fffffce1beece95fac55931eff9d84bc97b8000000307f6cc0df1761fcc9547430e9e69, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe2800000000000000000000000000000001d738000000000000000000000000000000940b67fffffffffffffffffffffffffffa5398cc780000000000000000000000000974f891e71800000000000000000000000c68224b813fb80000000000000000000023453f5dcd0a8c2⟩,37,41,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe006 : confirms patch006 z006 indicator .falls=true := by decide +kernel
lemma cell006 : Plane.Sweep system tests (Passed indicator .falls system tests) patch006 patch006 :=
  cell small checked006 rfl rfl probe006
def z007 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x3d780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000172b42877ffffffffffffffffffffffffff34ad4ace77ffffffffffffffffffffffff39e1f984e3080000000000000000000001c08eda0111f427fffffffffffffffffffefcaff58aa472ff57ffffffffffffffffff001e8c1a641f3a5688000000000000000269a5b103976d7de9a9c7fffffffffffffe85828603c595744c04ed37fffffffffffe57cf3a4970eb4004c49c4c580000000004665642bab36bf6593231f94f97fffffffd3b4b620494cd0ef1a1037f040357fffffa51f0f84bb626128e6cccaec5d3cd98000e6b10a08bbb13364ec149e9307c0b21a
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1a4019cd955a8a9293f4e38c40678ced3
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000059a99627ffffffffffffffffffffffffffc4d4534367ffffffffffffffffffffffffd8dbe1fb56880000000000000000000000738f2da4d06f57ffffffffffffffffffffabbf50b36e378337ffffffffffffffffffccafa3e8216f8ce8580000000000000000b30a897498b9c0048da7ffffffffffffff66587610f3819cde811517ffffffffffffa6bc38d4b1138dcba7b237d80000000001ca7c127cfe91cfd883a73650a7fffffffdeb3bf94954c045659ed8a5ddedc7fffffcdd8fe3de34cd38f587d3525aaa46f8000000172611c2d32675521e4e586c7e93e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe2800000000000000000000000000000001cc380000000000000000000000000000009d55c7fffffffffffffffffffffffffffa562b062800000000000000000000000009614cbc412800000000000000000000000c785c7fe6f2f8000000000000000000002351afbf0a1111c⟩,82,91,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe007 : confirms patch007 z007 indicator .falls=true := by decide +kernel
lemma cell007 : Plane.Sweep system tests (Passed indicator .falls system tests) patch007 patch007 :=
  cell small checked007 rfl rfl probe007
def z008 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x3df80000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000169a43967ffffffffffffffffffffffffff45d7d03937ffffffffffffffffffffffff3184394b4e380000000000000000000001b8a73ba3338947ffffffffffffffffffff0c51a7aa93cf5487fffffffffffffffffef842c1fdac089f8be80000000000000002628abca21c8187884c37fffffffffffffe93e732cdd8e1d618ce2417fffffffffffe508ed45b046491ab580a2d7800000000045fa6e6dad33019d60921f224e7fffffffd487465035777e0f4001e310416e7fffffa4c74bb6a6e6865b7e3371a6c989408000e655fd1341567d1560d4ef4dc5efbadd
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1a2d5b767dcfd38dde9b7867b2fefd3cf
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000057e5b4c7ffffffffffffffffffffffffffc8f71d61b7ffffffffffffffffffffffffd661f1f1d2a8000000000000000000000072099beb363847ffffffffffffffffffffafbfaa10b3d93c17ffffffffffffffffffca15b78dd422b7d6a80000000000000000b1af025c482e286a36c7ffffffffffffff6a79cebb775ef1f42a2527ffffffffffffa3b501767208c246be90fde80000000001c93143fc0945fa2ccafbb99047fffffffdf0b20eb0f35cec524af43534d5f7fffffcd96bd633e45cbce6daec053ef4d437ffffff6ee897a5c7fb54ff5093661140dcb, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe2800000000000000000000000000000001c138000000000000000000000000000000a66057fffffffffffffffffffffffffffa58da21e8000000000000000000000000094e242022c800000000000000000000000c88e3c1574e4800000000000000000000235e30390db808b⟩,9,10,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe008 : confirms patch008 z008 indicator .falls=true := by decide +kernel
lemma cell008 : Plane.Sweep system tests (Passed indicator .falls system tests) patch008 patch008 :=
  cell small checked008 rfl rfl probe008
def z009 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x3e780000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000016027dbd7ffffffffffffffffffffffffff5692fe8527ffffffffffffffffffffffff29e0ed16d1280000000000000000000001b06f9c03e5cce7ffffffffffffffffffff1baac7bd22c1d4d7fffffffffffffffffef0e2e509c0aaf3cd0800000000000000025b3a78ca96067192d517fffffffffffffea2209c3d81cb35bc31c2a7fffffffffffe4995fa296e322e2d26cd0cf8000000000458db18c2ce6b6723ce1175f617fffffffd55892efb9a73b440a0f5d78c64b7fffffa4712bc6456c53bd20509b442c53ef8000e5fa992c1dae58916b5eb0f7ed095e23
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1a1a97f6c1a562cc83a518c29f88418c4
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000056094f17ffffffffffffffffffffffffffcd01499e67ffffffffffffffffffffffffd41152200fd8000000000000000000000070739b85dc5577ffffffffffffffffffffb3ade9b2c03aece7ffffffffffffffffffc796bed702d4356c280000000000000000b04cbc950bdbdf815547ffffffffffffff6e8c9ffaba68fa09b572e7ffffffffffffa0b8733c001d58b8ecdd94280000000001c7ebc63d32ee49477161a4bfb7fffffffdf6320e12f37bde956bca78426017fffffcd552c05a2246cd657ae74fa1a18f480000001d02862fde7fff484cb7ec05a23ad, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe2800000000000000000000000000000001b658000000000000000000000000000000af4ad7fffffffffffffffffffffffffffa5bc3d4a80000000000000000000000000939d5772d3800000000000000000000000c981152b5da4800000000000000000000236ac07a31d0cc0⟩,53,59,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe009 : confirms patch009 z009 indicator .falls=true := by decide +kernel
lemma cell009 : Plane.Sweep system tests (Passed indicator .falls system tests) patch009 patch009 :=
  cell small checked009 rfl rfl probe009
end PL01.Family.TwoQuery.Slate.Profit.Beta
