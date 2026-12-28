import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z150 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xf7cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000002426bac800000000000000000000000000182530aa07ffffffffffffffffffffffff9a5894c37c580000000000000000000000b757719b1c2cb7ffffffffffffffffffff0392c97fd923446800000000000000000127bc2dda10073ea0a7fffffffffffffffed202cc6df80388a8f77800000000000000eed0dcd27f2f127b1a3537ffffffffffffe848647d91de255053d3fa87fffffffffe3bcadee3e171fd9f3515571e9800000004a1d3a9a9f674605983dbb7446ec7fffff8c8956e56789fc88b39bcd123f264b80006ab28f0280d11befd31a3c5d99f99a59
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x8f1a066a65bb6d14d31fa1bdcdf3734c
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000001d3e78b7fffffffffffffffffffffffffff783530b97ffffffffffffffffffffffffe6f9b4e2d908000000000000000000000041ec54d3926fb7ffffffffffffffffffff974d9c3e149983c80000000000000000008a1c6080cce0093b47ffffffffffffffff50ef75cc39cd954e62d800000000000000d43cd5dc77f4a7d9f8ec27ffffffffffff4fd16b039475185e9cbcb327ffffffffff99e9eddc058d8a6bf7a78eff0800000002f64a8595557112baa33a4be76d47fffff9da013679d1d9b6d486efc15b635d580000006b966f60756893e38e835449b2ec8, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000167fffffffffffffffffffffffffffffffddef800000000000000000000000000000275de67ffffffffffffffffffffffffffffc917b317fffffffffffffffffffffffff8fc43bea4880000000000000000000000117653f5acfdf80000000000000000000036872342b56acfe⟩,5,12,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe150 : confirms patch150 z150 indicator .neg=true := by decide +kernel
lemma cell150 : Plane.Sweep system tests (Passed indicator .neg system tests) patch150 patch150 :=
  cell small checked150 rfl rfl probe150
def z151 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xf8cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000020853fb80000000000000000000000000019c0fa5cd7ffffffffffffffffffffffff9b6b2e9fc3380000000000000000000000b36435adc57d17ffffffffffffffffffff09f30de4e33fa6380000000000000000011ff25ceb1c39b9b427fffffffffffffffed9fd919272741718e2a800000000000000e7d4f92ecb1b8e1400fd17ffffffffffffece0ef21b71d48018538bdc7fffffffffe3b753d2ee7a95f6a19b69a9cb8000000049c86853b8bfb4278005c468b5637fffff8d1d3c8b02dd2bb18b350c943e66a380006a3f625a5c149419f80778794410e215
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x8e69f2600e6343a7a0b7fbedc0464b1b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000001b642f87fffffffffffffffffffffffffff8ddb81817ffffffffffffffffffffffffe68bd60e4708000000000000000000000041196be3916937ffffffffffffffffffff99601d89e66c6978000000000000000000872a79fb35d0c5a207ffffffffffffffff545f58620d19b49497a800000000000000d04d68092800eff769b837ffffffffffff543837dfdb29391af3308bd7ffffffffff966a772c09789679574230de9800000002f5e1cad1612d3b294f919743f827fffff9dfed5e61c9c7702cd37bc1ffa9b877ffffffc6269dbc7a061a5f2dc09a9e55b8d, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000167fffffffffffffffffffffffffffffffde8480000000000000000000000000000026894a7ffffffffffffffffffffffffffffd5f005d7fffffffffffffffffffffffff8fe0b8eee4800000000000000000000001159f15f603c580000000000000000000036988b9d5ae5cad⟩,22,53,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe151 : confirms patch151 z151 indicator .neg=true := by decide +kernel
lemma cell151 : Plane.Sweep system tests (Passed indicator .neg system tests) patch151 patch151 :=
  cell small checked151 rfl rfl probe151
def z152 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xf9cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000001d202eb8000000000000000000000000001b32a04467ffffffffffffffffffffffff9c8e8fc955280000000000000000000000af7c0929cdc087ffffffffffffffffffff102ff6761c9c3228000000000000000001185b006da332600747fffffffffffffffee1c2833cf3b9a33e4fb800000000000000e10853feec9c740450a4d7fffffffffffff15704f65bcc69cff657d627fffffffffe3b31b86c2243c18a3be29733b80000000497387b35e297f626f45aa86de6a7fffff8db0787d2608096c00a5e70620d30d800069ccc943059b76e74f98011930d06863
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x8dbb156fe8a17b4bc7fa3aeb41f5b863
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000019a31bc7fffffffffffffffffffffffffffa23bf7857ffffffffffffffffffffffffe629ac4e752800000000000000000000004046b09279b8f7ffffffffffffffffffff9b6556bc34b2176800000000000000000084505a29af57b1c257ffffffffffffffff57b3bfcae18b150bfc7800000000000000cc743f047fda16ef23b067ffffffffffff58959702ecc615e4822562a7ffffffffff92e548db1665d5dd5a8cba388800000002f585d63d03da4bbec420eb44ab47fffff9e5d8d79931037b6e15aa75dec99a47ffffffd12a7658ba6fbf3d63ebad9bad840, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000157fffffffffffffffffffffffffffffffdf1880000000000000000000000000000025b2997ffffffffffffffffffffffffffffe2e2cfc7fffffffffffffffffffffffff900521ed6e80000000000000000000000113bdef093b3f80000000000000000000036a9d5f96d3873a⟩,31,75,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe152 : confirms patch152 z152 indicator .neg=true := by decide +kernel
lemma cell152 : Plane.Sweep system tests (Passed indicator .neg system tests) patch152 patch152 :=
  cell small checked152 rfl rfl probe152
def z153 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xfacc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000019f421d8000000000000000000000000001c7ce2c837ffffffffffffffffffffffff9dc0f7fe10d80000000000000000000000ab9f8afdb68987ffffffffffffffffffff1649e9968c8e6ef800000000000000000110f4ff18d90fc37907fffffffffffffffee952fec2398b9f8896c800000000000000da69ae69de954d8fa93fa7fffffffffffff5ab8f133b37be4bb966f0f7fffffffffe3affc89c961de767204c5fbe680000000491e9c122e957e2ea61dd8b7fce17fffff8e430aa27b019dcf9857feeffd35fd8000695ac312bcb3d2dea3d486563f013103
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x8d0d6cbb200d722282db6203d53f7701
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000017f858e7fffffffffffffffffffffffffffb54c3e1d7ffffffffffffffffffffffffe5d823c9c9a800000000000000000000003f6ac9d5425347ffffffffffffffffffff9d6b29fc2069eeb8000000000000000000817bec8c03b32a3f17ffffffffffffffff5aff28c1a2cffdff6a3800000000000000c8a97c39a5050211442257ffffffffffff5cd75a71adef014328dc4c17ffffffffff8f8a52d3bdf039754688c0a93800000002f50516ba4dbd00881b77185afa67fffff9ebc384e3688717e2ed764d9e3cac97ffffff37918e091d3ae661102bcf1323154, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000157fffffffffffffffffffffffffffffffdfa980000000000000000000000000000024e4547ffffffffffffffffffffffffffffef338377fffffffffffffffffffffffff902814553780000000000000000000000111f971dd99a680000000000000000000036bb029013cb446⟩,7,17,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe153 : confirms patch153 z153 indicator .neg=true := by decide +kernel
lemma cell153 : Plane.Sweep system tests (Passed indicator .neg system tests) patch153 patch153 :=
  cell small checked153 rfl rfl probe153
def z154 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xfbcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000016fddfb8000000000000000000000000001da25a9597ffffffffffffffffffffffff9f00c463dd180000000000000000000000a7cf4929e06be7ffffffffffffffffffff1c4152f290dc335800000000000000000109bf42ec9517f45e87fffffffffffffffef0b059d1699e9911b61800000000000000d3f7d1af9c1565d469dd97fffffffffffff9df706a25306074499a65a7fffffffffe3adee9594dabd2915d3417dc78000000048c9a8af9fc855116081d21f81317fffff8ed4f2e843b8e657b23774e6d56b30800068e94f1faaa5db0d9e76c7b4dd900202
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x8c60f56b0ba01bdd951459358bb64167
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000001664f467fffffffffffffffffffffffffffc74794287ffffffffffffffffffffffffe58e189cdda800000000000000000000003e944244d4b777ffffffffffffffffffff9f5d9894a235b8a80000000000000000007ec640d364dfe4de87ffffffffffffffff5e288e8cbc27259e728800000000000000c4f6bad117a75cf54f8397ffffffffffff611911cf5e47f7d90efd47b7ffffffffff8c13bf23c91c9a0f5df11c17e800000002f4a742d1b0fd6d9d6306bb000ca7fffff9f1ad574c816ab4dc41b79dc0b5fd67ffffffe89c779c717714a51e298b1547251, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000157fffffffffffffffffffffffffffffffe03a800000000000000000000000000000240f477fffffffffffffffffffffffffffffbee6ab7fffffffffffffffffffffffff905776972780000000000000000000000110012db4745a80000000000000000000036cc111e8d3be60⟩,25,61,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe154 : confirms patch154 z154 indicator .neg=true := by decide +kernel
lemma cell154 : Plane.Sweep system tests (Passed indicator .neg system tests) patch154 patch154 :=
  cell small checked154 rfl rfl probe154
def z155 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xfccc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000143a5958000000000000000000000000001ea57aaa07ffffffffffffffffffffffffa04c6ddef8980000000000000000000000a40bc1de382957ffffffffffffffffffff2216a2ec90967ed800000000000000000102b8b959488576caa7fffffffffffffffef7dbe28b9ca975cd1a4800000000000000cdb18efb84dced08a33277fffffffffffffdf385ef08cd9d752218c5f7fffffffffe3ace99bb11ac5c46898710583800000004874b0b2a892532389fc6b2216cb7fffff8f663142286d779613f32af8ec0a16800068786cbfe932eef076a42197ea3b1fc7
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x8bb5acb117656934fbcc7be5ef2abb33
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000014e59727fffffffffffffffffffffffffffd80cfd897ffffffffffffffffffffffffe554042e09b800000000000000000000003db4091ee2a6d7ffffffffffffffffffffa1527e0275f237b80000000000000000007c132f20ead68a2ab7ffffffffffffffff614c670c73f6424db2b800000000000000c150ab3a4439bef6bcbe47ffffffffffff653c92f3bb8b53bef62a81c7ffffffffff88cec82c25f1a336d976c4c24800000002f41d007b1ae5d6506cf432217ab7fffff9f7962a4809cfc2adf61f6fc7b585a7ffffffbbee496d78f805ba1d132402d43af, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000147fffffffffffffffffffffffffffffffe0c68000000000000000000000000000002344498000000000000000000000000000007ebba67fffffffffffffffffffffffff90838e4e0c8000000000000000000000010e2eda1754f680000000000000000000036dd022944bfa5c⟩,20,49,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe155 : confirms patch155 z155 indicator .neg=true := by decide +kernel
lemma cell155 : Plane.Sweep system tests (Passed indicator .neg system tests) patch155 patch155 :=
  cell small checked155 rfl rfl probe155
def z156 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xfdcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000011a6a868000000000000000000000000001f88924597ffffffffffffffffffffffffa1a2877e37080000000000000000000000a0556487b17a77ffffffffffffffffffff27ca4e137083b908000000000000000000fbe053638252798557fffffffffffffffefed6df9c716a40a2dd9800000000000000c795bf37524bcc17fc9e5800000000000001e8a6bf1c8b4d635870cae7fffffffffe3ace5c42c0419d86c9b4d372980000000481fb72a6688d7e2cf37259122137fffff8ff6c5aa07580b34a60eec75092e3c800068081b4988e3a3b136c67f1ec27d29a8
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x8b0b8fc6ae3eaf19333046a7927c8ceb
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000137ada07fffffffffffffffffffffffffffe7d442147ffffffffffffffffffffffffe521c49b53a800000000000000000000003cd6df8cba9047ffffffffffffffffffffa33863a52d86e96800000000000000000079788f8de4c826a447ffffffffffffffff64550928e4bdb4e9df0800000000000000bdbf242a4a19172c784437ffffffffffff695b05928a9a26bbdcff04d7ffffffffff857cf62bf18ca6e5df6b34154800000002f3a6292405e8165f47f9e282f577fffff9fd7de8bb3182d94a77f1e49a6b28280000006f539d399e0ea5435791483ed9db0, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000147fffffffffffffffffffffffffffffffe1538000000000000000000000000000002275cf800000000000000000000000000001415f087fffffffffffffffffffffffff90b94136ae8000000000000000000000010c3a584c551080000000000000000000036edd5ae3e8d76b⟩,13,32,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe156 : confirms patch156 z156 indicator .neg=true := by decide +kernel
lemma cell156 : Plane.Sweep system tests (Passed indicator .neg system tests) patch156 patch156 :=
  cell small checked156 rfl rfl probe156
def z157 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xfecc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000000f400d4800000000000000000000000000204dcec5e7ffffffffffffffffffffffffa301bcfc261800000000000000000000009cac92ce659627ffffffffffffffffffff2d5ccca23b1f0888000000000000000000f53505c34bd1dbe457ffffffffffffffff05a290538991643a76d800000000000000c1a342dea28ed14574712800000000000005bfa44726a6295139694127fffffffffe3addb6c23ee9521b3cfb238cd8000000047cabf0ebf5ea091e19a711ae0657fffff9086b01fc59a1ad36403e7a03f0755800067985a1297261a364b2cb0e45a3907b9
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x8a629bed23b857f7fcab6a466a67ba0d
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000122211b7ffffffffffffffffffffffffffff6719c5d7ffffffffffffffffffffffffe500719a69a800000000000000000000003bed1e1a6bab97ffffffffffffffffffffa525cee040f93f8800000000000000000076d97d1abed4721b27ffffffffffffffff675f4e9a7189ea51af4800000000000000ba37c9ac2b0374403d1217ffffffffffff6d52e54c94a69a5f71ef1667ffffffffff827112136227ea393417ca132800000002f2ee6101d3da07dbdf72704cf5d7fffffa03647bd425515d1684759f246d8787ffffffabcd3c26d334740beb5efa9381732, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000137fffffffffffffffffffffffffffffffe1d980000000000000000000000000000021b5c4800000000000000000000000000001f3d1127fffffffffffffffffffffffff90e695cc0d8000000000000000000000010a84424e17a680000000000000000000036fe8bbf38d1ede⟩,17,42,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe157 : confirms patch157 z157 indicator .neg=true := by decide +kernel
lemma cell157 : Plane.Sweep system tests (Passed indicator .neg system tests) patch157 patch157 :=
  cell small checked157 rfl rfl probe157
def z158 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xffa60000000000000000000000000000, 0xb40000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000000031da480000000000000000000000000000aec39157fffffffffffffffffffffffffd49eb1c048800000000000000000000000673adc7eb2887fffffffffffffffffffff3b1b11b30588608000000000000000000145cc9f7f16f45d557ffffffffffffffffe26dd7b2c79be030b66800000000000000206dba7f7570ee8541b028000000000000022ea0a17709f73eaded7157ffffffffff6284a51b9c395682e6448ed0380000000235a6813b9120150b71ddff710487fffffb1f4813f6bcfedab6a88307b9a87a380006739a0c297464a5e7b5c3ceefbfed408
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x89d3a46eead63611f88c0b029d74ca29
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000003fb618000000000000000000000000000000bcb287ffffffffffffffffffffffffff3326e8c6980000000000000000000000027c3c5af4e167fffffffffffffffffffffaaacdca1d59e68800000000000000000009ea5d14a738e2cf07ffffffffffffffffeddbcbc72ec96236ecc8000000000000001f7f4d02735770e5ff89b7ffffffffffffdcf9f874859aea8267965477ffffffffffd36cbbaf05d26798b56ef5e4980000000174f9390c8366f518428314022207fffffbcdea6acbc626d2cd6dd5b44e93abb7fffffffd8b2d2f9cd376709d3e985090d40, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000027ffffffffffffffffffffffffffffffffae5800000000000000000000000000000081416800000000000000000000000000000e41c277fffffffffffffffffffffffffc92ae463f3800000000000000000000000ba43b75d03b7800000000000000000000370cafaff47c386⟩,25,62,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe158 : confirms patch158 z158 indicator .neg=true := by decide +kernel
lemma cell158 : Plane.Sweep system tests (Passed indicator .neg system tests) patch158 patch158 :=
  cell small checked158 rfl rfl probe158
end PL01.Family.TwoQuery.Slate.Profit.Alpha
