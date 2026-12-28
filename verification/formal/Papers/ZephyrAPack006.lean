import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z060 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x94cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000fd64fb717ffffffffffffffffffffffffdf33dd6b9a080000000000000000000000208b9bd1c731d7ffffffffffffffffffffea923d0b8bb0ddc800000000000000000006dc201d5817f059c800000000000000000549406c0eb4b5498887fffffffffffffff407d204d248fdea14e8c80000000000000cecee8d6202d0569b8ecdd7fffffffffff69934871093df8258a7f1b0880000000002c53a649e78eafa92478a89dec80000000551cde7830507c13d15cdae722327fffff4a2f274257ca134353f6104dcfb2838000a3ced88d7638a741fbabb66ce5133acf
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xf46dd0f20d4fcaad3dbc8eb46c4d9c2a
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000181c35b17fffffffffffffffffffffffff7e242bd0eb8000000000000000000000009ebf435dc0687fffffffffffffffffffff80945b35b9dd06800000000000000000003fc20f1cc87c862a80000000000000000002dbb4d37dbdf269d67fffffffffffffffccbf6afa164d663f66b9800000000000004c1963fd1a26bd5fe6f7537fffffffffffaef463da9d4cc00426ac5fa8800000000038fb82a74ad55073b1f95189a98000000012c9d4e67f13b07de95c1eda5ee37fffff7f005a954c309715ad8a63861814777ffffffa2fc593294635a7f47dbea8f3f568, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000617fffffffffffffffffffffffffffffff543b800000000000000000000000000000e53f3a7fffffffffffffffffffffffffff1b018d6a80000000000000000000000000074e3e1f5f800000000000000000000001d4947d42355b8000000000000000000002d6879ab2d9ac09⟩,16,25,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe060 : confirms patch060 z060 indicator .neg=true := by decide +kernel
lemma cell060 : Plane.Sweep system tests (Passed indicator .neg system tests) patch060 patch060 :=
  cell small checked060 rfl rfl probe060
def z061 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x95cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000010c1f0d6c7ffffffffffffffffffffffffdff79c99817800000000000000000000001f2700d1c423d7ffffffffffffffffffffebd0b3181137b0780000000000000000000620e7c89208488e080000000000000000057d2d14ea7bdb80fb97fffffffffffffff42d8bedbd7c72f0624db80000000000000ca58df1829ca06e21f221d7fffffffffff6d9225ffb54504ce7fb8a70080000000002a01f8963266bf743d07aa74b280000000559e5ae7a4169747ac7b3d69d2847fffff4ad9e3a48db9fd6b38097a75d9880b8000a3195cfd551043b949e25df8d86d3861
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xf2f5437c44282591f04687589f66090f
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000001f71911c7fffffffffffffffffffffffff7f1b610697800000000000000000000000998b4a7090547fffffffffffffffffffff866ec09fad9f47800000000000000000003b784005f3ba3b7980000000000000000004d5b8dcfeb22289897fffffffffffffffccb6172c5f75816b0b12800000000000004b109797370966e4fa74267fffffffffffb053ca68365df399c5ec1f94800000000037b0ceee28376f3c94a1a5fe5a800000001391f844c14ffcc5f7f79cccf4097fffff7f26bb5818d93d22b150ec1d93ca9c7ffffff406f6aec3c38241da1118acc587cc, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000627fffffffffffffffffffffffffffffff564c800000000000000000000000000000e1df407fffffffffffffffffffffffffff1f483e9b8000000000000000000000000003f7f3b2c9800000000000000000000001d34053efaeca8000000000000000000002d85b6d6e96c444⟩,58,91,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe061 : confirms patch061 z061 indicator .neg=true := by decide +kernel
lemma cell061 : Plane.Sweep system tests (Passed indicator .neg system tests) patch061 patch061 :=
  cell small checked061 rfl rfl probe061
def z062 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x96cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000011820933c7ffffffffffffffffffffffffe0c55de6afd800000000000000000000001dcb07f338ac67ffffffffffffffffffffed0165e587962d380000000000000000000570a36ade1cf4a628000000000000000005ab6c1d90437acc4f47fffffffffffffff4549d3c79062452f934f80000000000000c5f13cb29a196e6bef97787fffffffffff717ad92a622d39af04add3ab800000000027c019ebedf35b4d8f1e5be4e6800000005618fa1ab5550355848d15849fa77fffff4b859c1a7eac9a5df7a533a681d0eb8000a2648ca8c4d9fa0f730af59b17907d47
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xf17fbffc9935c22b708b5102e0fcd053
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000025ec31417fffffffffffffffffffffffff805bf5a36a800000000000000000000000946b45e18c2c7fffffffffffffffffffff8c1146004ad22b800000000000000000003762981d50f8085e80000000000000000006b0c43a44e424a9a57fffffffffffffffccb5dbdff2e1ef03d242800000000000004a0c3e109ac642bbbf618a7fffffffffffb1ab99284e1eadf5e92717e380000000003669fcfa7d495e8b3270225b0f800000001459ffe74ad6c7c37e3fea7378fe7fffff7f4eabffb295ee5442f0169b4398547ffffffd1c38b4a05e3c846857acc5460c7e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000637fffffffffffffffffffffffffffffff585c800000000000000000000000000000de864b7fffffffffffffffffffffffffff2397e33c80000000000000000000000000009cceacd1800000000000000000000001d1b9c4df2e9d8000000000000000000002da2dd43e31e19b⟩,59,93,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe062 : confirms patch062 z062 indicator .neg=true := by decide +kernel
lemma cell062 : Plane.Sweep system tests (Passed indicator .neg system tests) patch062 patch062 :=
  cell small checked062 rfl rfl probe062
def z063 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x97cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000121aad8857ffffffffffffffffffffffffe19b2fafce7800000000000000000000001c78146f970c77ffffffffffffffffffffee24adcb2ddb786800000000000000000004cad8b1a57dc9a1b8000000000000000005d4533a5c2079a5cff7fffffffffffffff47cdf5fd587d4b132f6980000000000000c1987b1da6fcf46bda979e7fffffffffff754dab2b7d1c56f705fff8298000000000258db23334a58ea47b75ac299e80000000568ceafa1349e5c888fdcd24af077fffff4c324318c6981fe81b56847f3dc7358000a1b068850bcd57f8bce0513907b7b164
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xf00d40bd05d1536138a9c15cd88db8c2
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000002b9743ed7fffffffffffffffffffffffff81ea8a1e5f8000000000000000000000008f537b8c873e7fffffffffffffffffffff91869d90305c9780000000000000000000337bd7aa9d7604b6800000000000000000086c0aadc4e8b1db5a7fffffffffffffffccc3f31eb68c240ad56e80000000000000490581d61c21395c5dbebc7fffffffffffb30031674180a962cd168dfd800000000035288fb124edcc227be7671efe80000000151cc4fbeb1fba888c0fd7ef47287fffff7f7823ef71aaeff932461ff5553a3c80000000e4d22f0dec7f2044006e909d4f06, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000637fffffffffffffffffffffffffffffff5a72800000000000000000000000000000db364a7fffffffffffffffffffffffffff27d1b5a97ffffffffffffffffffffffffffd598ed7d6800000000000000000000001d03bced127318000000000000000000002dbfecca04f8cc4⟩,12,19,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe063 : confirms patch063 z063 indicator .neg=true := by decide +kernel
lemma cell063 : Plane.Sweep system tests (Passed indicator .neg system tests) patch063 patch063 :=
  cell small checked063 rfl rfl probe063
def z064 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x98cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000128faab4d7ffffffffffffffffffffffffe2774f97ff1800000000000000000000001b2e752566c297ffffffffffffffffffffef3ae69909a1eda8000000000000000000042f10759aacd65e38000000000000000005f83459adc3c6d13417fffffffffffffff4a62e114e69eba42006f80000000000000bd4f05c9e7e8583c8c269c7fffffffffff790ae7795d8f39ce6ba4f28f8000000000236a6a7d99d96bbf85d873e17d8000000056fa5b67e17c3fd6917d1ed4d2047fffff4cdfcb70cbb0ca30d8ee9cc0ed8f588000a0fcf17a134ec26951d8c2f4b54a15ad
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xee9dbffc49bcdd20bc5be6d3ce9ee3e7
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000307fee3d7fffffffffffffffffffffffff83c2d96c7a8000000000000000000000008a426fc636667fffffffffffffffffffff96d2038c990052800000000000000000002fc1b67e316ecdb38000000000000000000a07e720dfd7b6ba5b7fffffffffffffffcce1b69dc2fc5cd90c3a8000000000000047fa4724ea08b4ac00a5317fffffffffffb452ef6be9f1632b50bde037800000000033ed28190fd6c85da98fac4e668000000015d87615f29c85b7c633f3d871817fffff7fa31b7d94d2d9df62d9bb6f2400877ffffff7e47211d530f686dc19d7be21f25a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000637fffffffffffffffffffffffffffffff5c91800000000000000000000000000000d7f0967fffffffffffffffffffffffffff2beaa6737ffffffffffffffffffffffffffa378531b9800000000000000000000001cedc2f672fb18000000000000000000002ddce4f81353b1b⟩,39,62,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe064 : confirms patch064 z064 indicator .neg=true := by decide +kernel
lemma cell064 : Plane.Sweep system tests (Passed indicator .neg system tests) patch064 patch064 :=
  cell small checked064 rfl rfl probe064
def z065 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x99cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000012e488f0c7ffffffffffffffffffffffffe358273db928000000000000000000000019ee668e0b5c37fffffffffffffffffffff0446ed644f67be8000000000000000000039cd6d68274bb3158000000000000000006175dbdb6728ce21837fffffffffffffff4d0673af9c402b77140b80000000000000b9153af76d42375dd433007fffffffffff7cb2db823d0eb0488673bdcb80000000002155ed0e9008576dd23ed5bc38800000005761784341040260d7ccbe8b67267fffff4d8e284eb4d682901caa26059885298000a04a2862c3b4538b69ac0d09388b59cd
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xed3137ef2721eb7005b05d2350f6773a
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000034bbe4277fffffffffffffffffffffffff85cfcd2e22800000000000000000000000854770a59ffa7fffffffffffffffffffff9beba38e01c39f800000000000000000002c354c0ebea9aad08000000000000000000b87fd3edc9669bd377fffffffffffffffcd08f4496c34f41a63ea8000000000000046f10d6241e6e42e6e972f7fffffffffffb5a01344df5348aac9120374800000000032b62fde2ffe91007e909cee94800000001691caf5aac05b02cfc40898176f7fffff7fcf8b25002fac0e8102dae96be1147ffffff49ad8586300ee4a977c09e1618458, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000637fffffffffffffffffffffffffffffff5eb0800000000000000000000000000000d4b30e7fffffffffffffffffffffffffff2ffe7ff77ffffffffffffffffffffffffff71d859a19800000000000000000000001cd65f3bce6148000000000000000000002df9c55c14a90e6⟩,57,91,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe065 : confirms patch065 z065 indicator .neg=true := by decide +kernel
lemma cell065 : Plane.Sweep system tests (Passed indicator .neg system tests) patch065 patch065 :=
  cell small checked065 rfl rfl probe065
def z066 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x9acc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000131c8f0897ffffffffffffffffffffffffe43c49164a28000000000000000000000018b8149024ba37fffffffffffffffffffff141a71273a132880000000000000000000313bb50843edb1178000000000000000006321a170af20d477ce7fffffffffffffff4fb6ade2fb3426399daa80000000000000b4eb6c8333f5d82af788707fffffffffff8045d66c4a2301d2300ed99d80000000001f4fe562c720b6836bdff6b6fa8000000057c26d6bf174d5b17d6d16cedb8c7fffff4e3d4d37672d3d2c0463b4f51de42580009f980e0d5e04b7c75b5bb868199dee3a
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xebc7a2c190f542ce41db7ebf5b446a92
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000385e0ae37fffffffffffffffffffffffff8802f5769e800000000000000000000000806ae97b4a7d7fffffffffffffffffffffa0d06b5fca694d8000000000000000000028d5e0a66b18fca78000000000000000000cef2f2f82261ffb4d7fffffffffffffffcd35e0399982b314abce8000000000000045ed6f74ad0390f30f1c187fffffffffffb6e5b754bb7e4952668bcdf28000000000318291d84ceb8a28ee1db3472e80000000174b7cf4ba718112f428891d80777fffff7ffd6bb61329a95bee84ef1b5cf8af80000001c2a844160dc12ea8de853c6e00cd, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000637fffffffffffffffffffffffffffffff60ca800000000000000000000000000000d17bce7fffffffffffffffffffffffffff341d446e7ffffffffffffffffffffffffff3fe2e7058800000000000000000000001cbba4d8002ea8000000000000000000002e168d7188f4750⟩,48,77,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe066 : confirms patch066 z066 indicator .neg=true := by decide +kernel
lemma cell066 : Plane.Sweep system tests (Passed indicator .neg system tests) patch066 patch066 :=
  cell small checked066 rfl rfl probe066
def z067 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x9bcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000133ac5a087ffffffffffffffffffffffffe5226d7061a80000000000000000000000178b9c30346867fffffffffffffffffffff232f1486623e0c8000000000000000000029350cba5d3c744e800000000000000000648b09fc83a8533cf67fffffffffffffff5271afaedcb1f214264180000000000000b0d1e0ab3aea3284e2fc7d7fffffffffff83c428d9a700a8b7b781fa5780000000001d580036931078bb696d5c3c0280000000581d65c6066c48da4ee45b51a9997fffff4eed2e068b0c4b7278ab98499e2e0780009ee6a33bd3b74b334af4d9c3524c79e4
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xea60fa97cc33ea3b3d365bc58845c581
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000003b6824607fffffffffffffffffffffffff8a692e9d728000000000000000000000007b9bd484556d7fffffffffffffffffffffa58d2f583cc87d80000000000000000000259e9c383f33b6ae8000000000000000000e3aa36f89113b56ca7fffffffffffffffcd7099027308c7cf57888000000000000044e5c50fc494804e1697a87fffffffffffb8299ccd166f84fc56f4c42d80000000003054fa16119492fc7eac71765a8000000017fdf2af8ed6fd199816fa4b864b7fffff802cb51f604f35bf8add33fe2e7a1d80000000cf0ce5bddd7bc81efe9344f21f3e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000637fffffffffffffffffffffffffffffff62eb800000000000000000000000000000ce4f987fffffffffffffffffffffffffff381987217ffffffffffffffffffffffffff100ac5560800000000000000000000001ca315bc7f6c78000000000000000000002e333d115f50956⟩,18,29,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe067 : confirms patch067 z067 indicator .neg=true := by decide +kernel
lemma cell067 : Plane.Sweep system tests (Passed indicator .neg system tests) patch067 patch067 :=
  cell small checked067 rfl rfl probe067
def z068 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x9ccc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000001341fa7477ffffffffffffffffffffffffe6096f9db328000000000000000000000016690d21360f07fffffffffffffffffffff318b051418750e8000000000000000000021b2da60aaca0f7680000000000000000065b65371eb4be9061a7fffffffffffffff5535b77fa064e94666ac80000000000000acc8d2c98194dfd79f624d7fffffffffff872e24b025c937cc5076c0ce80000000001b6deb8b69d4a506b7d72ce2df8000000058728b3daef32aa82084301780d27fffff4f9dbeec986b12571377a15f5ec94880009e35e8a41c7ce20ecc0eaea53c9eb8dd
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xe8fd398f846aae09b39bf2169dc3fc1e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000003dece7f07fffffffffffffffffffffffff8cf1a3f14f80000000000000000000000076e5c75658707fffffffffffffffffffffaa1c730b164b0d80000000000000000000228fb9b55f2be5cc8000000000000000000f6db4e1b6dff9e9e37fffffffffffffffcdb3e25d2528cffad96c8000000000000043df65d4b843fbd2abdfcf7fffffffffffb968c8d2f4890906735df40980000000002f2bf0e5fc508a8b095cd352c48000000018ad2e44adb535f872d79e1146537fffff805d604424154ac35549748edd0e3d800000018b39d57e148481179c35bf4f9a6a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000637fffffffffffffffffffffffffffffff650c800000000000000000000000000000cb2c0f7fffffffffffffffffffffffffff3c0ae9ea7fffffffffffffffffffffffffee1074d4f6800000000000000000000001c89dcf6c0ff58000000000000000000002e4fd3c8e3d6cb9⟩,55,89,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe068 : confirms patch068 z068 indicator .neg=true := by decide +kernel
lemma cell068 : Plane.Sweep system tests (Passed indicator .neg system tests) patch068 patch068 :=
  cell small checked068 rfl rfl probe068
def z069 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x9dcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000001334c38ea7ffffffffffffffffffffffffe6f04b436638000000000000000000000015506b36d7a867fffffffffffffffffffff3f34766a3d8011800000000000000000001aaebb983b798c9280000000000000000066a787d1c59ae037237fffffffffffffff580120bc7785fee03f9780000000000000a8d0740637edc82a89adcf7fffffffffff8a841ce495a249d1d2589f548000000000199156ac87aa433db19ff188538000000058c206cb0c0eb277303936bda6837fffff504ef46ceaec2000a81a3e75e9068280009d85def08a18ca9ca072f6d75c90e15b
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xe79c59c0d3f6780101e3cf064d7394f4
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000003ff55f297fffffffffffffffffffffffff8f9a942f7d8000000000000000000000007246681ce5687fffffffffffffffffffffae8162109c09a6800000000000000000001fa73eede50284e7800000000000000000108892e43413997e877fffffffffffffffce010863c010ab0e97468000000000000042d8689f51cb1718763fab7fffffffffffbaa46c957f95118a2b4684c980000000002e0810c6745a231e2d443e7064800000001957895d72493dd46321d8a27bac7fffff808f65e5dd9c9e2d521b77dbeea58d7ffffffd1dd6663eea97f6555e1c07322ad5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000637fffffffffffffffffffffffffffffff672f800000000000000000000000000000c812917fffffffffffffffffffffffffff3fe764ab7fffffffffffffffffffffffffeb35ac540a800000000000000000000001c7139643a7738000000000000000000002e6c513d7ea31e2⟩,8,13,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe069 : confirms patch069 z069 indicator .neg=true := by decide +kernel
lemma cell069 : Plane.Sweep system tests (Passed indicator .neg system tests) patch069 patch069 :=
  cell small checked069 rfl rfl probe069
end PL01.Family.TwoQuery.Slate.Profit.Alpha
