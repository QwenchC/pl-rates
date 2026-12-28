import Papers.ZephyrGProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Gamma
open PL01.Family.TwoQuery.Slate.Gamma
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z080 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2da00000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000069eba167fffffffffffffffffffffffffd27d0e81a18000000000000000000000001dc2b720bc6380000000000000000000001630aa5a3f7dc87fffffffffffffffffffceeb7c76e4d3fcfc80000000000000000010c6e0cfa3d13d8b7d800000000000000028af15e465cd4f836fb77fffffffffffffc923fbc907fbb912ac7ed27ffffffffffffdaf9b0ce79e2ec4a006d0be80000000004e5685faca901e02e0ca86e9cf7fffffffb7b85eb0eef12a53b81f119acf207fffffb37d1a78f58c4cc1a948e878a5fc578000f11f7799c96c2f00a0e4dd0e22f282fd
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1c7ca167efebc5f1493754f6ec2a1e0ad
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000000b5c9cd7ffffffffffffffffffffffffff53d7c62178000000000000000000000000827af954eac8000000000000000000000049b63b8b7bde27ffffffffffffffffffff31019a5582a4dc2800000000000000000060ac0916008a7f70380000000000000000a537af79a3b2e9443f07fffffffffffffee17301c58c5300c608e3d8000000000000311c970eb9ea1ac360a50d780000000001d2ec422dc8837c3fce2dc95607fffffffd3a6b89e4e231993b5fab30b685f7fffffd774e95ec05c479ef1ef6bf19beff580000000e694c75015b7352590a000d4aa36, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe58000000000000000000000000000000032ab7ffffffffffffffffffffffffffffff0cf4c7fffffffffffffffffffffffffffa5e4bec580000000000000000000000000bd2605f3f8800000000000000000000000a1e173cfb06680000000000000000000021e9dff42b57607⟩,81,86,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe080 : confirms patch080 z080 indicator .falls=true := by decide +kernel
lemma cell080 : Plane.Sweep system tests (Passed indicator .falls system tests) patch080 patch080 :=
  cell small checked080 rfl rfl probe080
def z081 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2e200000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000008a8e6fe7fffffffffffffffffffffffffd2d8d967628000000000000000000000001bcff92c3f8a8000000000000000000000175084821c75817fffffffffffffffffffcfb8506676c3744e8000000000000000000f416944004280e9628000000000000000291f2f2bbfdf8d0664bf7fffffffffffffca196beb5f8e72d133161f7ffffffffffffc9fb377ed4c9f46ebe0f17a80000000004e4b22fec23a53f27bd241e9c77fffffffb8a3523e4d11606b547a47436f977fffffb2ed762f966f3bbdf0391e99f6f8eb8000f0d2acbaf5118cd1796d0b9bc5391623
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1c6b87ad21879a7886db6252e9af7934d
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000135fec67ffffffffffffffffffffffffff547747e6580000000000000000000000007b298ccdb0a800000000000000000000004eb698c5089df7ffffffffffffffffffff3393397f46af8b680000000000000000005a48bcc44e8a7690f80000000000000000a7de06728d8314f122f7fffffffffffffee53942d6ab7b3a3aef8da80000000000002b883a9e6b5664ed27f422480000000001d3cfc8c0da6a0f275b29f16867fffffffd3ff91d3cdb45dbfb997a4791cca7fffffd71c8f5a6f3f2d716515cc9a5733eb800000084a9e2ef12ef3d06170152b61672b, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe580000000000000000000000000000000320d7ffffffffffffffffffffffffffffff1cd8b7fffffffffffffffffffffffffffa5ab71a180000000000000000000000000bbea70e180800000000000000000000000a33a1133f98180000000000000000000021f4090f0357620⟩,79,84,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe081 : confirms patch081 z081 indicator .falls=true := by decide +kernel
lemma cell081 : Plane.Sweep system tests (Passed indicator .falls system tests) patch081 patch081 :=
  cell small checked081 rfl rfl probe081
def z082 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2ea00000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000a95cde57fffffffffffffffffffffffffd34c6f0d0980000000000000000000000019e1b10cc9848000000000000000000000185cf8b17d49f67fffffffffffffffffffd08eeb951ba83f378000000000000000000dc27fe93a67b5482780000000000000002984b8f251cf11602e0c7fffffffffffffcb115cdfeee8afc62a3afd7ffffffffffffb949d701315255af9e1e60f80000000004e3b8a03543a1637e2a36489247fffffffb98e1d4ce66dad9641e71d80ca0d7fffffb25fa7a6ee49c4df4fc62b448561998000f0855322be733df2eb2d79d7d9061833
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1c5a5839388db6ae039eb6a77db89faef
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000001afcd3f7ffffffffffffffffffffffffff557a249b3800000000000000000000000073dc924e03b80000000000000000000000536bbe1f829cc7ffffffffffffffffffff36570583ec276a4800000000000000000053f7d38569ad4a0b880000000000000000aa52ef4b75294ad19fc7fffffffffffffee9166800b90318c35bf61800000000000026078d1fc45a2f61d52b3fb80000000001d493fc792c7cba700855621137fffffffd458532ffb62522488ebc4d5a61c7fffffd6c4e6e8ad60cdbf22d5ae2cf181ef80000004e3857e8ef1c3adc95707f0d4c123, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe480000000000000000000000000000000316c7ffffffffffffffffffffffffffffff2c82b7fffffffffffffffffffffffffffa575ccd180000000000000000000000000bab8064ea5800000000000000000000000a4970ed6107a80000000000000000000021fe47ddaf0718e⟩,31,33,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe082 : confirms patch082 z082 indicator .falls=true := by decide +kernel
lemma cell082 : Plane.Sweep system tests (Passed indicator .falls system tests) patch082 patch082 :=
  cell small checked082 rfl rfl probe082
def z083 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2f200000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000c6535fd7fffffffffffffffffffffffffd3d66eb57180000000000000000000000017f8dce6f97f8000000000000000000000195638860d06e07fffffffffffffffffffd16ea044ea90828a8000000000000000000c4a70412973930b92800000000000000029dfe226e2ef811b138c7fffffffffffffcc0b8fd57569f9c8de84457ffffffffffffa8e64dbf3968dad98331e5180000000004e27ce66eaf7793a929ef4bd197fffffffba78b357be8e2b7127d77407a8007fffffb1d3ae8170e6a8c13f003c3d15ef578000f0376ca6b99849d8f1476523ecee30d3
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1c4913a48fa0b2cc2c8d644aca3cdfe72
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000002232a667ffffffffffffffffffffffffff56d55799a80000000000000000000000006c9c43a52c98000000000000000000000057d90533774bd7ffffffffffffffffffff39436932f6831a680000000000000000004dbd44a128685a8fa80000000000000000ac9ce89bf56198a7ae47fffffffffffffeed0139fa838b310de3e7980000000000002099a47c4635acba9c04bc280000000001d54397b6cd2e32e84d712465b7fffffffd4b1454d1bb05ec698fb79cca4827fffffd66df04b5db301ca80c4b8da84809380000002952a0c5975b2e4dec7049b7be400, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe48000000000000000000000000000000030c87ffffffffffffffffffffffffffffff3bfb97fffffffffffffffffffffffffffa544209180000000000000000000000000b983b7dc19800000000000000000000000a5f069cb098480000000000000000000022089c441acb7f8⟩,76,81,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe083 : confirms patch083 z083 indicator .falls=true := by decide +kernel
lemma cell083 : Plane.Sweep system tests (Passed indicator .falls system tests) patch083 patch083 :=
  cell small checked083 rfl rfl probe083
def z084 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x2fa00000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000e1705ee7fffffffffffffffffffffffffd47575b82a80000000000000000000000016166bab65d280000000000000000000001a3c7f3ef258347fffffffffffffffffffd256c2a24e4267278000000000000000000ad9806724d728f57a80000000000000002a30dbb5d7c72230b1247fffffffffffffcd07c71a56dc5009163ca77ffffffffffff98d146add4d883bf7ca7e3680000000004e1003b51acd5ab2469679edd77fffffffbb63081439306524c6936b02bcf07fffffb1498a48c26158da8759f0f80e070d8000efe8fb1c1089f0529c9bf1d4c33b0df2
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1c37ba868da799dab7ea2d0d3a0a6bdf5
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000002901d957ffffffffffffffffffffffffff587f4bc5c8000000000000000000000000656ee5a1a07800000000000000000000005c01ca50001be7ffffffffffffffffffff3c50aac010acb918000000000000000000479bb591cb9f5a6b380000000000000000aec1707850038373d5a7fffffffffffffef0f2afb9442355465ad0280000000000001b3d53cb2c12d10fa3a7b0780000000001d5e71829cde3d892e430cd43c7fffffffd50aa4809c4db49bdfdf82fda7477fffffd617abc2b42ec7c26ffdf1db32e8908000000ab38acb23ac6fa2b72f4281c40b94, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe48000000000000000000000000000000030237ffffffffffffffffffffffffffffff4b4a77fffffffffffffffffffffffffffa516b17380000000000000000000000000b844ea412c800000000000000000000000a73f99c2538180000000000000000000022130620708b481⟩,89,95,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe084 : confirms patch084 z084 indicator .falls=true := by decide +kernel
lemma cell084 : Plane.Sweep system tests (Passed indicator .falls system tests) patch084 patch084 :=
  cell small checked084 rfl rfl probe084
def z085 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x30200000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000000fab423b7fffffffffffffffffffffffffd52820f16e800000000000000000000000143b3d09794d80000000000000000000001b1011247857457fffffffffffffffffffd346a918056ec0b5800000000000000000096ff120aa7281e21b80000000000000002a77d8639d4e39626d977fffffffffffffce05c6281c2accc58e39d27ffffffffffff890b59a8dea79e2465d941880000000004df43da1d03c590faf19bccba37fffffffbc4d0f729a84c0cc68df3dba53ab7fffffb0c13a6e2c6908b2325da5e16b8a608000ef9a00576abe866428ee7d24338d1638
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1c264d759d1d81eec79f56e18f0af721c
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000002f65ee17ffffffffffffffffffffffffff5a81555b780000000000000000000000005e50182efaa800000000000000000000005fde808723e3a7ffffffffffffffffffff3f8be639b34a1018000000000000000000418fefff59786d93380000000000000000b0b2c5c3cfca9bcca9c7fffffffffffffef4fbd5190cd51090fca1c800000000000015f6f733d74bf99348b67aa80000000001d6667bcb17576ee9ec06480a87fffffffd563aff4003dbc3dcaa608ec95ff7fffffd5c219cf81703b31070c2e05ee0339800000019d1304bb7da5db73858ce85c7690, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe3800000000000000000000000000000002f7b7ffffffffffffffffffffffffffffff5a5757fffffffffffffffffffffffffffa4ec862a80000000000000000000000000b715538cf6800000000000000000000000a897d9f844ff800000000000000000000221d8515d92c67b⟩,73,78,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe085 : confirms patch085 z085 indicator .falls=true := by decide +kernel
lemma cell085 : Plane.Sweep system tests (Passed indicator .falls system tests) patch085 patch085 :=
  cell small checked085 rfl rfl probe085
def z086 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x30a00000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000011220b957fffffffffffffffffffffffffd5ed0e1e5b80000000000000000000000012682171b42480000000000000000000001bd13aef81a3de7fffffffffffffffffffd43dac9dc66dd479800000000000000000080dfdf08f564999b880000000000000002ab50ca791b7bcd35c3b7fffffffffffffcf0551ae140b7e35f03e3c7ffffffffffff79950bd24f98543019bffc180000000004dd49004957b3c07b84801b6907fffffffbd36bd9e7919569a4b0dd01d31237fffffb03abe4b1475dba624524d66344c398000ef4a7e2cd4fa11a3aa038339c31a6ecd
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1c14cd0723ae245d47cee96cb24906c1b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000003561f8c7ffffffffffffffffffffffffff5ccad686480000000000000000000000005749ba902ac800000000000000000000006376b8cf42a207ffffffffffffffffffff42e5ba3fb2545a480000000000000000003b9eb877dcb800ee280000000000000000b27d780aa0a943b2ea77fffffffffffffef90cc0724e30f005ddf24800000000000010c36de3dbf9ab29524500d80000000001d6d6280f715a40602ba9b6ebc7fffffffd5bcffba85083d0c4d0a5fa3aa687fffffd56d3a7bfe8e80e2717bbecd5aca217ffffffe2cb9d6d0c02110ef46485c788fda, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe3800000000000000000000000000000002ed17ffffffffffffffffffffffffffffff6934c7fffffffffffffffffffffffffffa4c6552c80000000000000000000000000b5dfc5620e800000000000000000000000a9e9438992b480000000000000000000022281921837735a⟩,43,46,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe086 : confirms patch086 z086 indicator .falls=true := by decide +kernel
lemma cell086 : Plane.Sweep system tests (Passed indicator .falls system tests) patch086 patch086 :=
  cell small checked086 rfl rfl probe086
def z087 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x31200000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000000127b9d257fffffffffffffffffffffffffd6c2dd24ea800000000000000000000000109dda26745480000000000000000000001c8051315b65bb7fffffffffffffffffffd53b2901874a9f0a80000000000000000006b3dd2c903251832a80000000000000002ae8ae877bf730d57d247fffffffffffffd0062f9b16c1dc4782dc327ffffffffffff6a6ecff49843d8d80a2460b80000000004db10ed3f03960c54044580a487fffffffbe2006ff21b99141bb10960568a07fffffafb6152172d3d1101ec292a79490fe8000eefa766fa9a585f9e40acb6c61c3b7cc
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1c0339cf7a1f2aa91d5008a347520d5aa
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000003af7b237ffffffffffffffffffffffffff5f54385328000000000000000000000000505fcb78f608000000000000000000000066cd76d824a167ffffffffffffffffffff4658cf6a71e67b0800000000000000000035c96660803ce2e9f80000000000000000b425675bddd1fa819d57fffffffffffffefd211c10997667653769d80000000000000ba1a1eeb045509fb022f3b80000000001d73b79d5813ab0f012d827e5f7fffffffd616bb79a2e2cc1c8c8a7a91cac47fffffd5190e0dec18964fc0635c4b3d41e1800000062944a24804365da4e21e70d6a183, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe3800000000000000000000000000000002e257ffffffffffffffffffffffffffffff77e767fffffffffffffffffffffffffffa4a44b2880000000000000000000000000b49efc3343800000000000000000000000ab2f956ffaf68000000000000000000002232c209cc9e262⟩,14,15,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe087 : confirms patch087 z087 indicator .falls=true := by decide +kernel
lemma cell087 : Plane.Sweep system tests (Passed indicator .falls system tests) patch087 patch087 :=
  cell small checked087 rfl rfl probe087
def z088 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x31a00000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000013b84ad47fffffffffffffffffffffffffd7a831473a8000000000000000000000000edd195a643d80000000000000000000001d1dafbc7d1e7b7fffffffffffffffffffd63e7d2b6ffc72578000000000000000000561c01516a79b1f3380000000000000002b12f573a20b8cde0df07fffffffffffffd10827267082f786ad4f5c7ffffffffffff5b9906e7e652ce7155ee0e580000000004d89ce20d8567ad78b672498a07fffffffbf08e037ed8c56f3648aee0564017fffffaf333e1c4a67a1b95ad701489b4d538000eea9eaf2799d6d92db23700877406825
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1bf19461e485d43a88f7764075bcbf609
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000000402352c7ffffffffffffffffffffffffff6223f79528000000000000000000000000498feced8468000000000000000000000069dc50a489a557ffffffffffffffffffff49ef13965ac1c398000000000000000000300e503d7bb4f770d80000000000000000b59f16d741e4431a89b7ffffffffffffff01463c94ed861d1857ed080000000000000695ef7e69380cf133779c980000000001d782a58bc19c4b0442bcf20a97fffffffd6703c454421afbce71b98924dcc7fffffd4c594c75d6f6e25ccb2303a87780180000002b1d137b257bd6849e345ef3d4cd3, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe2800000000000000000000000000000002d777ffffffffffffffffffffffffffffff865ac7fffffffffffffffffffffffffffa485893280000000000000000000000000b3682c5867800000000000000000000000ac7b1f2672a8800000000000000000000223d7f922d4f866⟩,55,59,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe088 : confirms patch088 z088 indicator .falls=true := by decide +kernel
lemma cell088 : Plane.Sweep system tests (Passed indicator .falls system tests) patch088 patch088 :=
  cell small checked088 rfl rfl probe088
def z089 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x32200000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000014d87f857fffffffffffffffffffffffffd89bb241f48000000000000000000000000d26825baaa680000000000000000000001da9b90eb954757fffffffffffffffffffd7470b5c817b1a798000000000000000000417d2ef08f6f393ba80000000000000002b341a238cec571c71247fffffffffffffd20b00d7f6612bcc2f55897ffffffffffff4d13fffa117f06643f432a880000000004d5ee21248420030b1997fef247fffffffbff13e288abcaaa0c17a5c67e7227fffffaeb23850211257446a508079236bd18000ee58dd86f578a747145193b0e75fb0db
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1bdfdd508ac888d29a8f58bf7993ad0da
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000044e82a77ffffffffffffffffffffffffff652f078f0800000000000000000000000042dfbc73809800000000000000000000006ca87a7c96c947ffffffffffffffffffff4d9f62cdc0a202b80000000000000000002a6fcf8f95e13114380000000000000000b6f1f4b0dfc55ce6e7e7ffffffffffffff05735c2351f20f52781fd8000000000000019e45da14ca35581b8979580000000001d7b6fddc0fe013da7fa9c5bcb7fffffffd6c9d78427d987f4df8bdf919bb47fffffd472cec3778a44caa1c33af09e73408000000050d5e5b188a52c0f0f5a11fc87c6, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffe2800000000000000000000000000000002cc87ffffffffffffffffffffffffffffff949937fffffffffffffffffffffffffffa46a747a80000000000000000000000000b22fc7f3bb800000000000000000000000adc2f28ad88c8000000000000000000002248519725bb56e⟩,27,29,5⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe089 : confirms patch089 z089 indicator .falls=true := by decide +kernel
lemma cell089 : Plane.Sweep system tests (Passed indicator .falls system tests) patch089 patch089 :=
  cell small checked089 rfl rfl probe089
end PL01.Family.TwoQuery.Slate.Profit.Gamma
