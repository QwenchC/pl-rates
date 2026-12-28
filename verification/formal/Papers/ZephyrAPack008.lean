import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z080 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xac4c0000000000000000000000000000, 0x2000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000de41f435e167ffffffffffffffffffffff93e6352d9f51e80000000000000000000025f9478ca1b08257fffffffffffffffffff8aae2b47721b73c07fffffffffffffffffdf205a35cb5b84d062800000000000000031586e04b9d7cc93d53c7fffffffffffffe0330c18638733d040c0ea8000000000000ed68671f03eba5e3e3e0c567ffffffffffb2e687feebf3737f311a4984680000000001e57f9522199710982e6c7f280800000016c7e086453c7ea48685765b758f37ffffeb5104c3da2ab484b57ed07adcc72e6800093dc2477d0fafe09e5dd04fa905e6b91
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xd4d4f00ca72dc4a275898893a087d064
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000003d44577ba307ffffffffffffffffffffffdc984c96063188000000000000000000000f056a25e78f8947fffffffffffffffffffba81ad58bab144f1800000000000000000034838bf3a92d13df080000000000000000c5ec50445e59fff59b97ffffffffffffff52ec354d9e539699cca5c800000000000069a738bd0e02f574cc8ee497ffffffffffca95cbe62a107f20c60726a268000000000fafd601a675a0449fae995e4a3800000008666aa07513118d401252e874ccf7fffff07d8bf148543ce1fc2ee92c500105b800000058e8542cb3eeb42d4e5f66634cc09, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffea80000000000000000000000000000000161f7ffffffffffffffffffffffffffffff0a0ce800000000000000000000000000009f08b637ffffffffffffffffffffffffffb95dca1de7fffffffffffffffffffffffff1f043c80a38000000000000000000000035babe82277248000000000000000000002ffd9402493ae4f⟩,41,71,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe080 : confirms patch080 z080 indicator .neg=true := by decide +kernel
lemma cell080 : Plane.Sweep system tests (Passed indicator .neg system tests) patch080 patch080 :=
  cell small checked080 rfl rfl probe080
def z081 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xae4c0000000000000000000000000000, 0x2000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000ceffb240a897ffffffffffffffffffffff9df59c9624162800000000000000000000218c2871f3ecba37fffffffffffffffffffa1021acd0ea67e137fffffffffffffffffdb670687fe5abd1718800000000000000030420596fe6d454937127fffffffffffffe188ba0bf0b943b137d1218000000000000e1bbd93287b8f27a05e67b37ffffffffffb76c2d3bfed1c11b62ede589080000000000ba3874702988dcb1b8896500a800000016cbcb94b90867c4b4eed369a8ca37ffffeb7e990596c73da292bf2971221a48780009292a15bac1ab9df982dd8f9ab2f135b
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xd2690667ec8c49f663fb1cd48d977d4c
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000003a7867923b27ffffffffffffffffffffffdf3f21542bea58000000000000000000000d9d13e32c7683a7fffffffffffffffffffc3440dc7990fef1b80000000000000000000f40ce4596247cc7d80000000000000000c8226ece3f03594f7297ffffffffffffff578a3ecad63b4bf7344058000000000000660d7ff5c42c9b931786cca7ffffffffffcc87312fab0537f651c369e398000000000ecfab045e2fd5f13c2a23e8223800000008a1407624219c88fa50e01d2ad937fffff08e94bd7d1b2ecc334b21bc368ed027fffffede690eaf68ac7102e739d65ca3294, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe98000000000000000000000000000000015957ffffffffffffffffffffffffffffff11ccd8000000000000000000000000000099fb3507ffffffffffffffffffffffffffbc6a743ad7fffffffffffffffffffffffff0f32e21c8280000000000000000000000354c3721c40ad8000000000000000000003033159023d9bef⟩,55,96,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe081 : confirms patch081 z081 indicator .neg=true := by decide +kernel
lemma cell081 : Plane.Sweep system tests (Passed indicator .neg system tests) patch081 patch081 :=
  cell small checked081 rfl rfl probe081
def z082 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xb04c0000000000000000000000000000, 0x2000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000bffaacb4d9d7ffffffffffffffffffffffa74f24b27af648000000000000000000001d89c7d878119c17fffffffffffffffffffb4b39aa2e0de78bf7fffffffffffffffffd86a99463fbb2ef5ca80000000000000002f10d5f3a5df5374fa0f7fffffffffffffe2d669f9e83583fc43fe7f8000000000000d68df2bb371f00f527fda047ffffffffffbbb8b195e499a2e68fc4f5de57ffffffffffa094d3d31ea16a44445e54b99800000016cc4f7c2b810d7fd8ee237a88fc57ffffebac31ad779f1d0cf074e8e8f518dc68000914bf7afe71a4f6d076d8fb1e89718e7
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xd00703ae621c682e286b2b7e54d6d505
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000378be8a51d17ffffffffffffffffffffffe1c00b0de08fd8000000000000000000000c51f3ac992c3887fffffffffffffffffffcb2f8f7d3a1826997ffffffffffffffffffee6e60e64f083392f80000000000000000c97472789a3ee678f887ffffffffffffff5c150e0797aaf2ba9840c8000000000000629d2100b09f94d5e9acf3b7ffffffffffce65274ad8b01bedf3a7dd8d28000000000df41fde30f71e2519e1168ab79800000008dbb96f55990a897f00ac376c6417fffff0a0134fc01270b892ea6898f951f9c7fffffffe4c7a7a2fe9d3c7823de8473b1ac, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe98000000000000000000000000000000015087ffffffffffffffffffffffffffffff194d78000000000000000000000000000095002297ffffffffffffffffffffffffffbf7cf78ff7ffffffffffffffffffffffffeffa094a7b88000000000000000000000034ccfa49f9bda80000000000000000000030681ebc40f7d48⟩,21,37,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe082 : confirms patch082 z082 indicator .neg=true := by decide +kernel
lemma cell082 : Plane.Sweep system tests (Passed indicator .neg system tests) patch082 patch082 :=
  cell small checked082 rfl rfl probe082
def z083 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xb24c0000000000000000000000000000, 0x2000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000b15ff74860f7ffffffffffffffffffffffaff6c793f7c0480000000000000000000019ea6917ddb4ef87fffffffffffffffffffc602f49c539a54c77fffffffffffffffffd61481703613db57a780000000000000002dca6a88570549fb4da37fffffffffffffe41b74411e6c1d74f1c4a08000000000000cbdb93d252b22e045c2fdd57ffffffffffbfce869c542b02060374a12db7fffffffffe97b5181344fddac1c1de0b666800000016c99fd5427c9e7d4d327f65ace6a7ffffebd9c821372298e5b57e15afa73b4f7800090082785887b345d8691098274484f59
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xcdaeb9cde07a73d1023cd43199296498
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000347fdfc2c857ffffffffffffffffffffffe42278dc34b2d8000000000000000000000b1f705a335d3137fffffffffffffffffffd25e51b3980b95bc7ffffffffffffffffffd1cb934dad5d4065a80000000000000000c9bd39ff67e2a6636857ffffffffffffff60b79988aaa26c29d703580000000000005f3e411f4f1dcac7f799bb17ffffffffffd0352b0aa1f15d39c95af54fa8000000000d2071977523baa7834f58848f680000000912cd0a8880cb9a1f0c2c69d33157fffff0b201ecafd6c4f99bf6ed9d2ab78108000000631b054754da2597e76aec9b03d17, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe88000000000000000000000000000000014787ffffffffffffffffffffffffffffff20a7d80000000000000000000000000000902ae937ffffffffffffffffffffffffffc270fcd6c7ffffffffffffffffffffffffef0f50a6b0d8000000000000000000000034508b4dd5096800000000000000000000309caebf01a6e1a⟩,9,16,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe083 : confirms patch083 z083 indicator .neg=true := by decide +kernel
lemma cell083 : Plane.Sweep system tests (Passed indicator .neg system tests) patch083 patch083 :=
  cell small checked083 rfl rfl probe083
def z084 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xb44c0000000000000000000000000000, 0x2000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000a350feefb907ffffffffffffffffffffffb7f2541c43fad80000000000000000000016a685d927f36897fffffffffffffffffffd52bac90b2c12cb77fffffffffffffffffd4505b09861105b65380000000000000002c73a30b6b0e22f795d77fffffffffffffe55755ad3e7d2b7564f72c8000000000000c1a164aea1ca067049184267ffffffffffc3b00dae1bc944182f488f82a7fffffffffd9ec34c330a9c8d9e122326610800000016c3eda85bb36c79b19bf17c0a4c57ffffec07562b2bf25f6f9c5c061fdf94e9e80008ec730871e1d7301093b86598031080e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xcb5ffb2aa81e27c8e6d30135b9be33c3
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000031651b082197ffffffffffffffffffffffe664bc913aad88000000000000000000000a047eda704ba2d7fffffffffffffffffffd8ddad6e4c90e30f7ffffffffffffffffffb8f7dc3c1e98e97b480000000000000000c91d2bfca4dc796eaa07ffffffffffffff6569c4ab92b3769ecb37180000000000005bf23442ab21e67d525500f7ffffffffffd1f7454587a4a61103a0272928000000000c54679c7d216cdccb57bf50f2b80000000946a1a4f329f3aefdf3c4ce9664a7fffff0c45b58416eca4c54f1bf2eb0ed30680000001ba909492f5a3a35108ff0b82bde5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe88000000000000000000000000000000013e47ffffffffffffffffffffffffffffff27d90800000000000000000000000000008b7b2177ffffffffffffffffffffffffffc547dc5cf7ffffffffffffffffffffffffee32240779f8000000000000000000000033d6b12981fd480000000000000000000030d0c3e200ebfad⟩,29,52,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe084 : confirms patch084 z084 indicator .neg=true := by decide +kernel
lemma cell084 : Plane.Sweep system tests (Passed indicator .neg system tests) patch084 patch084 :=
  cell small checked084 rfl rfl probe084
def z085 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xb64c0000000000000000000000000000, 0x2000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000095e59596e027ffffffffffffffffffffffbf48eec15bc0c80000000000000000000013b6df6957b16147fffffffffffffffffffe264a800b0ba34d47fffffffffffffffffd30bc4ce41924f5c5180000000000000002b10c439f0f517d288597fffffffffffffe689ab00258d6f0dfe19688000000000000b7dbe2735a9ccfdeb0f444b7ffffffffffc75f97026c84ef637942c8d127fffffffffcb4f2dea89c1ead4bb50adedfd800000016bb678a1c3b4deff2731254608db7ffffec34d5f545002c09f55e724134af55280008d8911fede978c29924cac3d133c836b
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xc91a9aa9b246b54537a0aab4641df5e3
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000002e4ba4208527ffffffffffffffffffffffe884cfe634606800000000000000000000090056c597c104e7fffffffffffffffffffdeb9e1846f44d6737ffffffffffffffffffa38dfd8a26940afcf80000000000000000c7bd9bb3ae08b8b76767ffffffffffffff6a1cba6802c82d2cc77ae800000000000058bd91ff0349aa5373e91ac7ffffffffffd3aaf6dc44c252f2f28f532468000000000b8f23b391f60fd942b856be91b80000000977e023f0cdd4f0cabf0d5843e587fffff0d71a5d06502abaf7501b330af31e67ffffffc911f0aabbc3161077ca0d92c026a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe880000000000000000000000000000000134f7ffffffffffffffffffffffffffffff2edb78000000000000000000000000000086ec2ee7ffffffffffffffffffffffffffc808e060c7ffffffffffffffffffffffffed604b4d71680000000000000000000000335be03c690cc80000000000000000000031045cf6019b753⟩,47,85,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe085 : confirms patch085 z085 indicator .neg=true := by decide +kernel
lemma cell085 : Plane.Sweep system tests (Passed indicator .neg system tests) patch085 patch085 :=
  cell small checked085 rfl rfl probe085
def z086 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xb7cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000008c4a381b7fffffffffffffffffffffffff88c4f050d580000000000000000000000046d8f78e7f977ffffffffffffffffffffff5944b147abcc07fffffffffffffffffffd26208a78262cf5f8000000000000000005401e01c54e49c38bc7fffffffffffffff9da3ecdaa71c4916f5e980000000000000586911a332be9a6854171c7fffffffffffca03c9ac942f4ab1955a61a17ffffffffff81e1d119823478cd940f31e16800000005acd0a3d59507d9b38c5a78587647fffff62b7491bff79d4788bdc45195f7a4580008c9c5885ab1f6c399649f2b4bc7721e5
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xc76c9d3aad3acf3f91479399f9c8f0e2
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000002c0115957fffffffffffffffffffffffffd40b9927b0800000000000000000000000212e4b01939b7ffffffffffffffffffffff15dc17d65247d7ffffffffffffffffffff95818b0613b47a480000000000000000018c9e4a6f11b7dd74d7fffffffffffffffdb66e5c53712c0addd13800000000000002b33df7a215ae1491c1dfa7fffffffffffd4e8269b2175607889d0a146800000000015fe3041a996dc764dc8ce9de380000000266df71118bb2ad7cc9eaf7629637fffff872b4a3f88a2e489c1c214e893463f7ffffffe3b4217243ec3da9b923423963a9e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000004b7fffffffffffffffffffffffffffffff99fe80000000000000000000000000000083936c7fffffffffffffffffffffffffff941ede6a7fffffffffffffffffffffffffb32515e72b80000000000000000000000197e8312a9016800000000000000000000312abd9f28ee008⟩,39,71,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe086 : confirms patch086 z086 indicator .neg=true := by decide +kernel
lemma cell086 : Plane.Sweep system tests (Passed indicator .neg system tests) patch086 patch086 :=
  cell small checked086 rfl rfl probe086
def z087 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xb8cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000861d074e7fffffffffffffffffffffffff8f332c6b2e80000000000000000000000041dd101dca4e7ffffffffffffffffffffff83f9e48b2c6f97fffffffffffffffffffd21067a28792f53c800000000000000000529399d9d08f23424a7fffffffffffffff9feaf982512924777d31800000000000005621c3584ac5ea2eb304917fffffffffffcbb81f0f68878e11c08a0d047ffffffffff74998af3b98e08e12de9c27dd800000005ab42419a64eca0956ad044b44397fffff636ccab498496a8b49c462fba6306d80008bff6a93b9d521aca82d44aac8dc4d61
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xc650ca912cd0881a182d11d3ade918a6
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000002a7f5d787fffffffffffffffffffffffffd5f7cc44c28000000000000000000000001f65e5788d1f7ffffffffffffffffffffff29d853fdf82ec7ffffffffffffffffffff8d093ff6339d2d280000000000000000018a587fc67f3c2d25c7fffffffffffffffdbfb6d356dd5fbe4c99f800000000000002a7050632b00644a3220107fffffffffffd5b74f198096385e51bdfac6800000000015421732ad781a2d5283c9dbdf8000000026c9f30cc35b4351aba010349a467fffff8778830fec94b2d0ac46e4ff880f6b7fffffff8cfa0cb1f521f008f872c2aa20c4, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000004a7fffffffffffffffffffffffffffffff9bac8000000000000000000000000000008161ec7fffffffffffffffffffffffffff96c58b867fffffffffffffffffffffffffb19fcdad5580000000000000000000000195eb21dbe78980000000000000000000031442c08627305a⟩,35,64,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe087 : confirms patch087 z087 indicator .neg=true := by decide +kernel
lemma cell087 : Plane.Sweep system tests (Passed indicator .neg system tests) patch087 patch087 :=
  cell small checked087 rfl rfl probe087
def z088 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xb9cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000801f96e27fffffffffffffffffffffffff9558680bdb8000000000000000000000003d2651b247767ffffffffffffffffffffffaba76dcce056a7fffffffffffffffffffd1d5f05be1a6ec0580000000000000000051232458fa54601a767fffffffffffffffa227fa2cb93a4092cfa88000000000000053e8013cfd92190097c14c7fffffffffffcd6131e25b8a11db6d482c967ffffffffff67bcf06b64b4bc315e6cbb069800000005a98ca8c25852dc573c62750981b7fffff6422180a228a8bb81514ef32b9fc5680008b633209a82da1b1b6585570e37729d0
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xc537368f8e15e418c763768f28cc3eee
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000029031cc57fffffffffffffffffffffffffd7d321784d8000000000000000000000001db156faf35f7ffffffffffffffffffffff3cc73c3f7884f7ffffffffffffffffffff853c6290d163824800000000000000000187d0b1b27a0290af67fffffffffffffffdc8f25846e64890306278000000000000029afe03f8d828f71bc5a8a7fffffffffffd6830a1eb85a2ce17b4be4ae80000000001488fb37505eac271c25c47391800000002723c6c3e95844dfe5227ea724737fffff87c670da68ca49aae3c2b08e3e696f80000001ea91a072a276e8e1260fba53c168, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000497fffffffffffffffffffffffffffffff9d548000000000000000000000000000007f37a57fffffffffffffffffffffffffff996344db7fffffffffffffffffffffffffb024a32b1680000000000000000000000193e91ad3327e800000000000000000000315d7acf7818377⟩,49,90,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe088 : confirms patch088 z088 indicator .neg=true := by decide +kernel
lemma cell088 : Plane.Sweep system tests (Passed indicator .neg system tests) patch088 patch088 :=
  cell small checked088 rfl rfl probe088
def z089 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xbacc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000007a5274987fffffffffffffffffffffffff9b36e3d1f580000000000000000000000038b1a5a411fc7ffffffffffffffffffffffd0778e512c09a7fffffffffffffffffffd1b0fa7d74cc25b28000000000000000004fb13236940b4915d07fffffffffffffffa45ae2080bdfabf2e4f68000000000000051bb8ee07503618d356f6a7fffffffffffceff454b612e1185973e04357ffffffffff5b49394795a008b03e704e160800000005a7b1181fbfd141a2fd02097392b7fffff64d72c49ce086ef62c9dda89659b6980008ac7aeb0c66014d56f283ef40f5b4b9c
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xc41fdbc8def7520fa81e4bdaeffb82ad
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000278b263d7fffffffffffffffffffffffffd99f76acdb8000000000000000000000001c0efc46c2967ffffffffffffffffffffff4eb64286b78417ffffffffffffffffffff7e1cc49aef88434800000000000000000184f7a8c3bedc122e57fffffffffffffffdd238edb5391e25c30c28000000000000028f119798cb4d2a928c71b7fffffffffffd74bce77ab6cc5a88b38d6f8800000000013d403e418e555b80c2b8daf2e800000002779a68961817a6fef9e85f924b07fffff88150ee51bc00bd09f75e619f3ea317ffffffcff93d08aabd0504258cd5909bc65, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000477fffffffffffffffffffffffffffffff9ef78000000000000000000000000000007d186c7fffffffffffffffffffffffffff9bed9d8c7fffffffffffffffffffffffffaeb7cfc0da80000000000000000000000191fa5854336e8000000000000000000003176a9d55a644c4⟩,45,83,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe089 : confirms patch089 z089 indicator .neg=true := by decide +kernel
lemma cell089 : Plane.Sweep system tests (Passed indicator .neg system tests) patch089 patch089 :=
  cell small checked089 rfl rfl probe089
end PL01.Family.TwoQuery.Slate.Profit.Alpha
