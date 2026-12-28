import Papers.ZephyrGProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Gamma
open PL01.Family.TwoQuery.Slate.Gamma
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z100 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x37a00000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001aa094747fffffffffffffffffffffffffe55546c57d7ffffffffffffffffffffffffd6c4768428380000000000000000000001fb7b46bdfb61e7fffffffffffffffffffe35d37a0b1b343c27ffffffffffffffffff8265a687d1fad7fde80000000000000002a88b26766e1b72103a27fffffffffffffdd2c1b0b561da3a38ff0897fffffffffffec247c5ddceb41101ec4e76580000000004aab38bc07d6d876dbbbfb1d387fffffffc9c1fe774de929ec51849ef234b27fffffa99d8fcacf76c003213fda153e79a38000eabdce512f991a6b1ccf64e1d4a3cfe0
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1b1911fbb3aa4c1b6a4fd16dfedc7ccc0
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000060fd9b67ffffffffffffffffffffffffff90f5fd2f48000000000000000000000000039f75dad16800000000000000000000007bd12beb7c4cf7ffffffffffffffffffff7a8fc86e4e1b7597fffffffffffffffffff4a7cb41dd67b442480000000000000000bc569dc5c36df276c3e7ffffffffffffff349a784327168b0410f437ffffffffffffd0481eb223217d525b11a3780000000001d55583de6c88a43d70c9d188d7fffffffdaa5a278818302269d22f5d760387fffffd11297d5c44603d21316846b9292878000000a661077826c3cef3d71f36ae2d1eb, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe180000000000000000000000000000000250380000000000000000000000000000002320a7fffffffffffffffffffffffffffa423495280000000000000000000000000a489ac3dcc800000000000000000000000baf95485d83780000000000000000000022c46a02723083f⟩,11,12,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe100 : confirms patch100 z100 indicator .falls=true := by decide +kernel
lemma cell100 : Plane.Sweep system tests (Passed indicator .falls system tests) patch100 patch100 :=
  cell small checked100 rfl rfl probe100
def z101 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x38200000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001aa338937fffffffffffffffffffffffffe694eff40c7ffffffffffffffffffffffffc4dcf78607080000000000000000000001f984b6be7b3fc7fffffffffffffffffffe47a28048066f0757ffffffffffffffffff745b8a395a4651ef680000000000000002a4ea778522703a84ce07fffffffffffffde2aa42b2af5ee13d5edfa7fffffffffffeb78d5cd031c86fb0ec4837e80000000004a5a71b822b11e2240d4f6008e7fffffffcaa187a2a29cc9776fa19b888f597fffffa931f3794d13a4decb3c1368a227258000ea6735ed901a6e15c53587d5b2d65d50
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1b06b20e3cb1c47a0da3d77789855ba20
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000061937807ffffffffffffffffffffffffff9579d56ba7fffffffffffffffffffffffffef21cb851f800000000000000000000007bebda7a8e8dc7ffffffffffffffffffff7edd6f7c453dc217fffffffffffffffffff08a66c644b70a03580000000000000000bc0c9778b9914f87fc57ffffffffffffff38f334011278bfbcf5d5b7ffffffffffffcc4df97fb26844dcd71eaf980000000001d4ad3d2a62d8647ffc1c9110a7fffffffdafec86cc2ca084a5d93d6667b317fffffd0c83c067e0e487c7e62401a9b8e127fffffff1949bd2d127ef303218abbf0eb7b, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe180000000000000000000000000000000244b80000000000000000000000000000002eb7e7fffffffffffffffffffffffffffa42f4bbf80000000000000000000000000a355eceb14800000000000000000000000bc249a08754b80000000000000000000022d02323cca91a1⟩,76,83,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe101 : confirms patch101 z101 indicator .falls=true := by decide +kernel
lemma cell101 : Plane.Sweep system tests (Passed indicator .falls system tests) patch101 patch101 :=
  cell small checked101 rfl rfl probe101
def z102 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x38a00000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000001a93fc587fffffffffffffffffffffffffe7d44c91b47ffffffffffffffffffffffffb3d12ed05b980000000000000000000001f6df6684732ab7fffffffffffffffffffe595cc2a405360007ffffffffffffffffff66df9725c7642caca80000000000000002a0e973beed11024e08f7fffffffffffffdf27beda64334541df60a97fffffffffffead22464bc2f3ffe08b6fe8080000000004a070606ae0ff78fe53a9093d97fffffffcb801a7cf21e2929f67a79fbe2b27fffffa8c8154522ab496329466be0898b4b8000ea1032ccd6d307311ea884f5c1f88ad5
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1af44778bf6dab8f3ea0735ab4d1d65c8
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000061e7ac87ffffffffffffffffffffffffff99ff6e6c57fffffffffffffffffffffffffa758539025800000000000000000000007bddee1faf1807ffffffffffffffffffff8326fa5bae606347ffffffffffffffffffec8da5d6820140a9f80000000000000000bbad8ef894e5cf446cd7ffffffffffffff3d4464954606b91f227f47ffffffffffffc864896cdb3d7df82e3b78e80000000001d40070eedeba842f2f3f1982c7fffffffdb58475838ba9895b8a431fc6fb57fffffd07e931ac620862232f68541a8dec580000000dae6325f6710c06b3e6e3d5e3e61, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007fffffffffffffffffffffffffffffffffe180000000000000000000000000000000239480000000000000000000000000000003a2327fffffffffffffffffffffffffffa43ee4fa80000000000000000000000000a216668540800000000000000000000000bd427445ca4780000000000000000000022dbee5ffa316bb⟩,32,35,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe102 : confirms patch102 z102 indicator .falls=true := by decide +kernel
lemma cell102 : Plane.Sweep system tests (Passed indicator .falls system tests) patch102 patch102 :=
  cell small checked102 rfl rfl probe102
def z103 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x39180000000000000000000000000000, 0x700000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000055479037ffffffffffffffffffffffffffab4561af77ffffffffffffffffffffffffe7f569c5c65800000000000000000000009644f746f23e87ffffffffffffffffffff7474c34fe0b2b827ffffffffffffffffffbf19c24f875a56b28800000000000000012c2af0f7209380bf1747fffffffffffffefa04e9518a3a7251684487ffffffffffff33cd33efbf62be52623011380000000003161c021184ba046f3d021964e7fffffffd86d2597059a7e5868f4ab390f4f7fffffb3599b54e511a0b712430b30e4e2448000e9be40794da0f16fbdbb5ff0de41fea5
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ae2fa50ff5e48b5de79497415ad68802
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000013bbe077ffffffffffffffffffffffffffe97fb3cc97fffffffffffffffffffffffffd7b51d9bb480000000000000000000000252db57c16e9c7ffffffffffffffffffffd67b78669f38ab07fffffffffffffffffff6f1560b44e204b3a800000000000000005406ff3ba675697bf597ffffffffffffff9e318edfae9ab813300bd7ffffffffffffdd4cb05578728af5380cbf780000000001390f4e9292fd3bc2a684ba3927fffffffe42fb416116823437e8ef99121bd7fffffd632e237709719e1c4756dda57a5a780000000906c171a5bc2e55ad06bfc9e0fc3, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007ffffffffffffffffffffffffffffffffff28000000000000000000000000000000011e88000000000000000000000000000000283b77fffffffffffffffffffffffffffc2939ff4800000000000000000000000007b35286ced800000000000000000000000a6839df7eddf80000000000000000000022e70d21d379c0d⟩,21,23,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe103 : confirms patch103 z103 indicator .falls=true := by decide +kernel
lemma cell103 : Plane.Sweep system tests (Passed indicator .falls system tests) patch103 patch103 :=
  cell small checked103 rfl rfl probe103
def z104 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x39880000000000000000000000000000, 0x700000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000054c5af27ffffffffffffffffffffffffffaf41d76567ffffffffffffffffffffffffe4675714c9d800000000000000000000009542a280b9f677ffffffffffffffffffff79b8c02d67093187ffffffffffffffffffbad27e6ba4f81efef800000000000000012a559346fac261706df7ffffffffffffff010879d7adece2cf406fa7ffffffffffff2ec0d9fd1cf0defd3b4e9c58000000000312e1127cbdeaa2fb581ca52a97fffffffd900fda1b8813cc98cdae3084cc07fffffb30b0991f55f16e02853dd3b84eab28000e97172b31d09b00f67d16871062d1cba
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1ad2ccbec0611ec601dfb26569a64b646
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000013b56bc7ffffffffffffffffffffffffffea69572447fffffffffffffffffffffffffc881e4989280000000000000000000000251519fe31d477ffffffffffffffffffffd7c46893eabbc087fffffffffffffffffff5a8328cab52b16738000000000000000053ce62c064fd8164c2d7ffffffffffffffa01f118e82c0f74fa87197ffffffffffffdb5ebe854293f702bfce9d980000000001389a8f078fb0f3c13ad29aadd7fffffffe46b95d050d72ebf3111317fbe2f7fffffd5fb7d5f19f861265bb8b3dddb67d180000004635345c0074646c3daa9b8bca2a3, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000008000000000000000000000000000000000007ffffffffffffffffffffffffffffffffff280000000000000000000000000000000119680000000000000000000000000000002de1d7fffffffffffffffffffffffffffc2a000e0800000000000000000000000007a5d98df88800000000000000000000000a75882502d5180000000000000000000022f17c247a0cc00⟩,31,34,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe104 : confirms patch104 z104 indicator .falls=true := by decide +kernel
lemma cell104 : Plane.Sweep system tests (Passed indicator .falls system tests) patch104 patch104 :=
  cell small checked104 rfl rfl probe104
end PL01.Family.TwoQuery.Slate.Profit.Gamma
