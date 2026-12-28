import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z070 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x9ecc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000013158270f7ffffffffffffffffffffffffe7d619d0ca9800000000000000000000001441afbaf99987fffffffffffffffffffff4c319b2addd96880000000000000000000142285cf1c3bd13580000000000000000067627ee9247747222b7fffffffffffffff5ad26261df9c9fbb028380000000000000a4e8ec0168ae605db03ea97fffffffffff8dc66549754f786e6cf77c77800000000017c1f232c74cdbcd289f4c62d680000000590c00761408eaa8a5be81137dc67fffff5100c35bdda28101de7f834abcac3680009cd686c01a51b5137be3436bd0d36969
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xe63e553f40691707ea8a9f0758933a5b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000004194bfe97fffffffffffffffffffffffff9252eab5a78000000000000000000000006dc95e678ef07fffffffffffffffffffffb2b6aedc320cb0800000000000000000001ce4effd436f4417800000000000000000118f4d12b75227caf97fffffffffffffffce51f1e14b3d95e8d4b18000000000000041d6f158f8cb4edeb361367fffffffffffbbd9414c1494b058b1db680080000000002ce75af8b57c990aa9fbc15872800000001a01e8272bc0686663d34d38bc8e7fffff80c2bed080b1345691d886c4a0b33580000007128c2e13698f18944a9c4aea0bb1, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000637fffffffffffffffffffffffffffffff694c800000000000000000000000000000c4ff257fffffffffffffffffffffffffff43cbe7347fffffffffffffffffffffffffe858e48eb9800000000000000000000001c55a5f9d0bb18000000000000000000002e88b51cd3a0517⟩,49,80,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe070 : confirms patch070 z070 indicator .neg=true := by decide +kernel
lemma cell070 : Plane.Sweep system tests (Passed indicator .neg system tests) patch070 patch070 :=
  cell small checked070 rfl rfl probe070
def z071 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x9fcc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000012e6672b47ffffffffffffffffffffffffe8ba101b8df80000000000000000000000133ccaa8179a27fffffffffffffffffffff58889ecdb07806800000000000000000000e08461f2af574fb80000000000000000067eae00f647f58e98d7fffffffffffffff5da80da851e26d72747080000000000000a112597467103cbeda2aec7fffffffffff90f55260e169c98ae45287a3800000000015ff7007bb84545793173ed2d78000000059509f5a8020920b2c33b835f4207fffff51b320dceea86d349e9f2d6c48bfbd80009c27e0a6c70247d4044f1f69f32645cf
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xe4e3261aab7b50320daf591a9e49d6cd
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000042c478f97fffffffffffffffffffffffff952d50377d800000000000000000000000695ac71c7a847fffffffffffffffffffffb6c997bc2d9b78800000000000000000001a45305c2f848737800000000000000000127ce2e181fb6942057fffffffffffffffceb149139886c1d672408000000000000040cf10b9e6bce66d1bd8b17fffffffffffbd0deadd5d19797b8acd789c80000000002bcdcff4d9ca64cd26a894c9f2800000001aa2629a19b80a1c605b376884917fffff80f76411b825e18e2e428b67a3ea3f7ffffff71dc12734e549cfd1a967615d4160, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000627fffffffffffffffffffffffffffffff6b71800000000000000000000000000000c1fa6e7fffffffffffffffffffffffffff477d3a237fffffffffffffffffffffffffe5a92834c8800000000000000000000001c3e6cf9757bd8000000000000000000002ea4ff0872240e1⟩,36,59,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe071 : confirms patch071 z071 indicator .neg=true := by decide +kernel
lemma cell071 : Plane.Sweep system tests (Passed indicator .neg system tests) patch071 patch071 :=
  cell small checked071 rfl rfl probe071
def z072 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xa0cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000012a9735c97ffffffffffffffffffffffffe99b7c20823800000000000000000000001241a3ca31f557fffffffffffffffffffff643fa02a0a531580000000000000000000085a40f47edab619800000000000000000684423e245f94a59b97fffffffffffffff6080ccb71f48344aef92800000000000009d4cd2cb4934df0038c7367fffffffffff9411393195bd0c94d06bb8da800000000014498368169f36246b3d27e03e80000000599009abc27776584b15b9cc97707fffff52660260ea99ebd9d9c152ca73b3a880009b79ed2dd4513ae7ab087e84312756a1
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xe38ac66038f25604dcd8f296c0406102
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000000043a7467f7fffffffffffffffffffffffff980319a42580000000000000000000000065195aa9bb767fffffffffffffffffffffbaa9c2559d56068000000000000000000017c962b61c3767c1800000000000000000135b8ca4a390c71c847fffffffffffffffcf0df6404943f6c3d26a800000000000003fd2a6010cdac389248ae57fffffffffffbe38d961b860d796db386ae280000000002ab541bee569ea8b2ba7686607800000001b47babf8bc640e0d7ade22359987fffff812d4ec0249115c29c4d022db8967780000008ec1846e6280003c409266284d637, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000627fffffffffffffffffffffffffffffff6d89800000000000000000000000000000bef71a7fffffffffffffffffffffffffff4b531a9d7fffffffffffffffffffffffffe2e186d3df800000000000000000000001c20c6ff8344d8000000000000000000002ec12eaa52f1ba3⟩,17,28,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe072 : confirms patch072 z072 indicator .neg=true := by decide +kernel
lemma cell072 : Plane.Sweep system tests (Passed indicator .neg system tests) patch072 patch072 :=
  cell small checked072 rfl rfl probe072
def z073 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xa1cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000012607d1b77ffffffffffffffffffffffffea79c2e7df28000000000000000000000011501bc7c382e7fffffffffffffffffffff6f5cacadd35377800000000000000000000312f185c01b6d09800000000000000000687195fe7cb14635ef7fffffffffffffff635b616365a09167ed4b80000000000000999866b6b80d758a5054b37fffffffffff971a6f1edac0bf58650a68a58000000000129fe0e56bd767e5134fd3afd08000000059ca64b9023b311c92b6a7a098687fffff53195da42001e1da3888fdf2d5762380009accacd41d18e64f141195a3b856e198
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xe235301b29dc0a6c454dbfd011621c7f
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000442d42127fffffffffffffffffffffffff9af1667fb180000000000000000000000060e8f08f78ff7fffffffffffffffffffffbe68b5cca2ca7780000000000000000000156dc8c166dbd5ab80000000000000000014232f9a64b9b5e7d57fffffffffffffffcf77ac3efc86db5fac6a800000000000003ed08fc24cdc0d565d82d87fffffffffffbf6357a6bab4f29c0518c4d5800000000029a3be8499818f802f31baa61c800000001be38392f88a787a2991aea089787fffff8164781c611e1535fe078834ce0d7580000001a7014aaed42ee8007e3ff1f389d5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000617fffffffffffffffffffffffffffffff6fa8800000000000000000000000000000bc02bd7fffffffffffffffffffffffffff4ef764c97fffffffffffffffffffffffffe044c561e1800000000000000000000001c075ab101a608000000000000000000002edd43a89a722d5⟩,26,43,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe073 : confirms patch073 z073 indicator .neg=true := by decide +kernel
lemma cell073 : Plane.Sweep system tests (Passed indicator .neg system tests) patch073 patch073 :=
  cell small checked073 rfl rfl probe073
def z074 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xa2cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000120d31c407ffffffffffffffffffffffffeb545e8bccc8000000000000000000000010680d14442717fffffffffffffffffffff79e5bc32fd467b7ffffffffffffffffffffe2d092441fa88b1800000000000000000687656b35de782cf407fffffffffffffff6636a3fb005ea378fa3e8000000000000095f51cb65d057033d6b1b17fffffffffff9a1149c3398ceb5c59c72f0b800000000011023e675606115e6339087f618000000059ffd4f11c274315f3c3412dea087fffff53cd28ac9ac418363f8711ae35ef9080009a20200e5d863b215dc42933c0e9668f
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xe0e25d55ad82bd4f0f268bda14d6852d
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000000004469b54b7fffffffffffffffffffffffff9de5d5cbc98000000000000000000000005cd6c6b02dc47fffffffffffffffffffffc200259daf2d2480000000000000000000133226b18678c6a280000000000000000014d8cc8b5d7a6dafee7fffffffffffffffcfe6bd582aadc6354cd1800000000000003dd09aa8de7bcfee15ad4f7fffffffffffc0894dbabb26b2fba7588d7e80000000002896865296f4d375381f20f5bd800000001c7c2f3b175c880c23004b9fa2657fffff819cd911a00188a057552c17eee1767ffffffb4b31f864d284a260c9af6e50e9c6, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000607fffffffffffffffffffffffffffffff71c4800000000000000000000000000000b917637fffffffffffffffffffffffffff529052127fffffffffffffffffffffffffddb50c1f11800000000000000000000001bed77593c5098000000000000000000002ef93dd4acdf0e8⟩,56,93,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe074 : confirms patch074 z074 indicator .neg=true := by decide +kernel
lemma cell074 : Plane.Sweep system tests (Passed indicator .neg system tests) patch074 patch074 :=
  cell small checked074 rfl rfl probe074
def z075 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xa3cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000000011b118a9f7ffffffffffffffffffffffffec2adc5fee6800000000000000000000000f894ccda9fd27fffffffffffffffffffff83e0ad65e90d6d7ffffffffffffffffffff9a36e69341ca7d480000000000000000068555cb080067135737fffffffffffffff6911821b4e875a25c432800000000000009262f59c34e6591e222acc7fffffffffff9cf61ecdd212d1ffca0cad8f80000000000f70532c0e77b169511f342534800000005a307de6a5a0d94ab2082559e6e27fffff548159c8678b2845a0cbccfc250e888000997447477bf72835e50e9b0cae7a5524
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xdf924819a8766e0c3c6cb6aa4029bf9b
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000445d204b7fffffffffffffffffffffffffa0e5db244880000000000000000000000058dbf3085cdb7fffffffffffffffffffffc574ff1447c7af80000000000000000000111508ac4203e6fe800000000000000000157a88e400037744ec7fffffffffffffffd05f49397855107125ec800000000000003cce2360406ad045c29a7c7fffffffffffc1ad2ea4a14dd17982ff01668000000000278f784893696d201e5d18eab8800000001d0d96604345bc18280f23fb76a87fffff81d669caa466ab679f853a1a8867f87fffffe48cffa88d6599111f460fe1acc814, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000607fffffffffffffffffffffffffffffff73e3800000000000000000000000000000b639be7fffffffffffffffffffffffffff5604f7a57fffffffffffffffffffffffffdb44599839800000000000000000000001bd642119c9988000000000000000000002f151d53d1ab5a1⟩,3,5,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe075 : confirms patch075 z075 indicator .neg=true := by decide +kernel
lemma cell075 : Plane.Sweep system tests (Passed indicator .neg system tests) patch075 patch075 :=
  cell small checked075 rfl rfl probe075
def z076 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xa4cc0000000000000000000000000000, 0x1000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x800000000000000000000000000114d95acf7ffffffffffffffffffffffffecfcdb38957800000000000000000000000eb3ab864cd757fffffffffffffffffffff8d5342b0091f657ffffffffffffffffffff5713c44c9ab1a5c800000000000000000681176ac48a158a9257fffffffffffffff6beafd939fcee520ab49800000000000008ee1ec090e6d99faeb74757fffffffffff9fc943e230c4266f09d8254180000000000de9d7c87e23558ef4fd204045800000005a5c8253f0cc23ac080c7240ef687fffff5535e78bdf3ddbdf92dfd69a39e924800098c922e0d020704aba93800267344c4e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xde44ea717206f25611f2c3831985ea89
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000000442b2cdb7fffffffffffffffffffffffffa3cc48e9408000000000000000000000005514aaf3b2607fffffffffffffffffffffc8b9873bc084a7800000000000000000000f158ce87582eaad800000000000000000161477b2ebfcaedb847fffffffffffffffd0ceaacc130347a2c330800000000000003bdc16c927284c135948a07fffffffffffc2c5864a6781e1999716a8ae80000000002686c88553d5ad32f182a91b68800000001da87226176e1606752ca721d55b7fffff821127f1e3865273ad818213e78305800000022b7c1eb660745d0950984ede2c2f, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff80000000000000000000000000000000005f7fffffffffffffffffffffffffffffff75ed800000000000000000000000000000b356b57fffffffffffffffffffffffffff59b8c0b57fffffffffffffffffffffffffd8ab13e572800000000000000000000001bb54575271f08000000000000000000002f30e049216eeab⟩,37,62,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe076 : confirms patch076 z076 indicator .neg=true := by decide +kernel
lemma cell076 : Plane.Sweep system tests (Passed indicator .neg system tests) patch076 patch076 :=
  cell small checked076 rfl rfl probe076
def z077 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xa64c0000000000000000000000000000, 0x2000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x80000000000000000000000010ad2486cc267ffffffffffffffffffffff7175ecc2f8553800000000000000000000360f8ade16524c57fffffffffffffffffff35178615381397907fffffffffffffffffefbf9e0df985ec985f800000000000000033b7f4a9ce8f2dc364337fffffffffffffdc0b28247eee2b5c88772180000000000011380b69413aaba25cc983e07ffffffffffa3e58c7c304a78e9f33f32a9d80000000005da7bbbba2bbd57c5279939522800000016a58799aa06623808d46e7559cfc7ffffeac8aabf0de541cf34ee9b2d093f6ba800097c9bf395985cafcb848975de10107dc
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xdc55e923e3223406bff9a94de8ab08fc
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x8000000000000000000000000436a36745a77ffffffffffffffffffffffd41d8148ec3a680000000000000000000013e34a08a2b2b527fffffffffffffffffff9ad12167cf12ae668000000000000000000c4a52a9b8ee4ad4eb80000000000000000b6b282a1558614512707ffffffffffffff462d20d0658d3f06d9f01800000000000074ce0ef98422f87bec62cba7ffffffffffc4692e5c97dd006121eb38a938000000001283b1e76be00b3bc6cffbc9f5e8000000079f8fb8c041f5cc40be1933bf20d7fffff04d6c96bfa5ff087749a2ee00a38eb7ffffffb192ecc4b1b14cdf5942b0cf8bff9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffed80000000000000000000000000000000178e7fffffffffffffffffffffffffffffef20f780000000000000000000000000000af216507ffffffffffffffffffffffffffaf72626007fffffffffffffffffffffffff545215dc898000000000000000000000037193c5f7eceb8000000000000000000002f5a516b8129287⟩,51,86,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe077 : confirms patch077 z077 indicator .neg=true := by decide +kernel
lemma cell077 : Plane.Sweep system tests (Passed indicator .neg system tests) patch077 patch077 :=
  cell small checked077 rfl rfl probe077
def z078 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xa84c0000000000000000000000000000, 0x2000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000fc8108301ca7ffffffffffffffffffffff7da2c1025cf848000000000000000000003033302d5991fe47fffffffffffffffffff550566c02c2da85f7fffffffffffffffffe92fdf7375ed2d1b7e8000000000000000331af314ef49348ee9c67fffffffffffffdd7328ebd903b7f7cca8e0800000000000106488827ddd78f583643a6b7ffffffffffa925cb57f2270194355383dc38000000000474a873a458df034e5ba263f04800000016b4f90fbd78b37555a3989db080e7ffffeaf605f29ebcc5b4e5eee76c541584180009677b495bb278d1de206365d9ca78851
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xd9cb3268c5ee27038c5ada9cb05940de
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x800000000000000000000000041dddd9d05b7ffffffffffffffffffffffd701d9ef250e5800000000000000000000122808834e710e17fffffffffffffffffffa656fe79611e3ed580000000000000000008ebb83fc93c143bfc80000000000000000bd5ffee48bf215bfcc07ffffffffffffff4a3219aa525b13bdd4d5a800000000000071099c2bd2a0f29abf146257ffffffffffc686aee85466697e5507bfaf28000000001189a762e498c646db901a15776800000007e5b86926d6f8ea8f5790827873c7fffff05cf1e10fb27cdbbb2992b02badf9b8000000cdd0e2d088af6ab74be7efa5ffc43, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffec80000000000000000000000000000000171e7fffffffffffffffffffffffffffffefa29380000000000000000000000000000a99beba7ffffffffffffffffffffffffffb2e2fe0d77fffffffffffffffffffffffff41843693038000000000000000000000036a12229b91ba8000000000000000000002f9130527452ff4⟩,47,80,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe078 : confirms patch078 z078 indicator .neg=true := by decide +kernel
lemma cell078 : Plane.Sweep system tests (Passed indicator .neg system tests) patch078 patch078 :=
  cell small checked078 rfl rfl probe078
def z079 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0xaa4c0000000000000000000000000000, 0x2000000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x8000000000000000000000000ed865951e417ffffffffffffffffffffff891f62ea5370e8000000000000000000002ad900c9ed958e67fffffffffffffffffff7172a1433a7c4d467fffffffffffffffffe3af7dce46fa306d9b8000000000000000324dc6027cf0dd46da577fffffffffffffded6311dc5f6941c515eda8000000000000f99675f2fd76e6dd86c9db77ffffffffffae25415920356efd73a55a590800000000032353b5c086e1c511e57171d3c800000016c0580a90a7513e319cc386b64b27ffffeb237bec614c2c12c89f7aab1de564580009528808663354f77fcc630488f294a2e
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0xd74aef19739f34a6f7e85012fa49b8eb
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x80000000000000000000000003fc3a1cafd67ffffffffffffffffffffffd9d88a7362ff780000000000000000000010887f55410fcc87fffffffffffffffffffb0e38cc77097be5780000000000000000005edcbfb21e4c61c7380000000000000000c25dc5ba98a5e90c0807ffffffffffffff4e7a89b8916880726baaf80000000000006d4eea60b1210d6639b78517ffffffffffc89620b087240d92c24080f928000000001098ba2b2cff2a264920ef2190880000000827ac24025af66e6a989d53263347fffff06cfe578ed38dbceb1694eec9e34518000000b561f1fd2b89cbdfa6e721ea6069a, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffeb8000000000000000000000000000000016a27ffffffffffffffffffffffffffffff022ce80000000000000000000000000000a43feda7ffffffffffffffffffffffffffb62db288c7fffffffffffffffffffffffff2fd5e7ee7180000000000000000000000362e13d7a4bab8000000000000000000002fc79c741eacd86⟩,53,91,7⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe079 : confirms patch079 z079 indicator .neg=true := by decide +kernel
lemma cell079 : Plane.Sweep system tests (Passed indicator .neg system tests) patch079 patch079 :=
  cell small checked079 rfl rfl probe079
end PL01.Family.TwoQuery.Slate.Profit.Alpha
