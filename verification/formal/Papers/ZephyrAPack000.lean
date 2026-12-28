import Papers.ZephyrAProgram
namespace PL01.Family.TwoQuery.Slate.Profit.Alpha
open PL01.Family.TwoQuery.Slate.Alpha
set_option maxRecDepth 64000
set_option maxHeartbeats 300000000
def z000 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x640c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffd56ef3e800000000000000000000000000367cb8ffd7ffffffffffffffffffffffffe500b0841fa7ffffffffffffffffffffffd67416246f2548000000000000000000007762ab45e08dbac7ffffffffffffffffff6fcf6f3c2555209a18000000000000000033d671cdf9aa2dcc1e1800000000000000ad310ced78eb5ffaeb7bb7fffffffffffe43cb7c6971568c37c4045988000000000209390595c635a35ff0eecd43c8000000002375d4b8bc2410e5f72a9c852527fffff9a33f88b7d4447cac70b765588c9ff8000c8f3cc49c086964e489ba328eeecdba0
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x14bd4fe7bb40e3da24ed19149143dddea
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff5c12528000000000000000000000000000f659db847fffffffffffffffffffffffff54bda3d6057fffffffffffffffffffffff91d9053f23688000000000000000000001ff83c834b092577ffffffffffffffffffcfbcd0f61218c5a8b8000000000000000020ac6f1f146e723864c800000000000000218cc4a836f2c7d33736b7ffffffffffff64d30fc245aa040058de6a08000000000125637d61bf99f9d54112984d47ffffffff534ecebb4494929d71ad0f3115e7fffffc103853aa266899c2f1fcda46f3f2a80000000f75528405dff50949a1ef4f8f239, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffff97ffffffffffffffffffffffffffffffffcc5800000000000000000000000000000189e017fffffffffffffffffffffffffffc0da17ee800000000000000000000000004191da2401800000000000000000000000f4bb7ec894c380000000000000000000027997f4b3d4e0b1⟩,73,93,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe000 : confirms patch000 z000 indicator .neg=true := by decide +kernel
lemma cell000 : Plane.Sweep system tests (Passed indicator .neg system tests) patch000 patch000 :=
  cell small checked000 rfl rfl probe000
def z001 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x648c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffd61344d8000000000000000000000000003481bcff47ffffffffffffffffffffffffe74d20fd7377ffffffffffffffffffffffd571ad636379980000000000000000000075e823f882cb27f7ffffffffffffffffff7384a0877d9fd8d25800000000000000002ff21eebade49748415800000000000000ae5c59a5751d1b7c65a0d7fffffffffffe473067a4ac6c17a7b96116880000000002024efb6b1191ea86cfb14144780000000029871d55503a58b07d9f05539ce7fffff9a38c891ee79816e85a71a14a9c9088000c88e029a21274dc0893f9f30a1c3e978
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x14ac67f08375daf7c19a92eba04dc3703
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff5d71c28000000000000000000000000000eeeda73a7fffffffffffffffffffffffff5f09628ec57fffffffffffffffffffffff8b347a29863d8000000000000000000001fc07589c3849257ffffffffffffffffffd0b14d94ac71d31bf800000000000000001f624dc21db9123aa67800000000000000225a331988d2fda909f1e7ffffffffffff6559dba496d6e3e31a1b68580000000001230d59e03064c3bce27fc3c967ffffffff56faf27f730847841213e92b1c07fffffc0ee29a276f51f005146910a04cdf48000000364ddb32ed3849105aeef3acbe271, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffff97ffffffffffffffffffffffffffffffffc9f8000000000000000000000000000001890b27fffffffffffffffffffffffffffc1462bb08000000000000000000000000040a8b143f4800000000000000000000000f4ede563ed5d80000000000000000000027a8ccc56bdd96a⟩,47,60,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe001 : confirms patch001 z001 indicator .neg=true := by decide +kernel
lemma cell001 : Plane.Sweep system tests (Passed indicator .neg system tests) patch001 patch001 :=
  cell small checked001 rfl rfl probe001
def z002 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x650c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffd6c0726800000000000000000000000000328eaae457ffffffffffffffffffffffffe983f3c7b707ffffffffffffffffffffffd485d4aa1d5598000000000000000000007464ed269dcb9c97ffffffffffffffffff772dda52f907f72e2800000000000000002c2796a8b9d71943911800000000000000af7099f5e42da5d627ec37fffffffffffe4a9af18001eb29b0ef063ed80000000001fb729050f4034fdda674df90d8000000002f83bc3c5e821fe9b01e70aa72b7fffff9a3e59766af01ec441fe36122962b98000c8283e1b2e58c22cfd21a5066e96137d
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x149b8cd2644a565311df5a317b7031728
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff5f033e8000000000000000000000000000e78de6fd7fffffffffffffffffffffffff6907f5cbb37fffffffffffffffffffffff84f66cc039168000000000000000000001f84859754ad0547ffffffffffffffffffd1a4cdb799b445ec2800000000000000001e1e5503c55f1849002800000000000000231f4fd7fc56ac6a346b27ffffffffffff65e6d043624f6386bb368ec8000000000120b7b01d3c8b3c8a5e01d8b9d7ffffffff5a9c7ac511f1d91cded8ae7b8927fffffc0d942db7fc5270f0f2818be81332b80000001dda1d82ad0e18cf1597ff3c6ee4b, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffa7ffffffffffffffffffffffffffffffffc7a80000000000000000000000000000018826e7fffffffffffffffffffffffffffc1b1839c800000000000000000000000003fc39c66f6800000000000000000000000f523011732db80000000000000000000027b81d81a390474⟩,43,55,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe002 : confirms patch002 z002 indicator .neg=true := by decide +kernel
lemma cell002 : Plane.Sweep system tests (Passed indicator .neg system tests) patch002 patch002 :=
  cell small checked002 rfl rfl probe002
def z003 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x658c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffd77593a80000000000000000000000000030a3e785a7ffffffffffffffffffffffffeba582246727ffffffffffffffffffffffd3afb58a713f780000000000000000000072d9ce18ea430e57ffffffffffffffffff7acada449ccfbdb2f8000000000000000028768454c18e51b1624800000000000000b06e67a1594ede6d47d837fffffffffffe4e0aa83ea63ccfe9d62a0e380000000001f4a3d9dd7417b38a45cb365be800000000356bda6beb871bfa96defa3abe47fffff9a44a8a64b2b001cd90466cbf0325f8000c7c27f8c7c65261eb69ff82657913ff7
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x148abe9fc13d6ea3a5aed3bff626674e6
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff60be498000000000000000000000000000e04330167fffffffffffffffffffffffff72b689672c7fffffffffffffffffffffff7f17459322c08000000000000000000001f4589d1805c77e7ffffffffffffffffffd2960ecbc286d2b8c800000000000000001ce0f0e5076444bffff80000000000000023ddc12d2a9b8e60dd84a7ffffffffffff6675df960fb0201b786ca3b800000000011e64f014f66419509384f6ac97ffffffff5e3a9292d6f6fb88d90f72d97b77fffffc0c4d00444b15e45f3e200f014194980000003bd152c7f2b140e312cd7138e5eb9, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffa7ffffffffffffffffffffffffffffffffc568000000000000000000000000000001873967fffffffffffffffffffffffffffc21d3579800000000000000000000000003edda4c4b4800000000000000000000000f551d6e2082780000000000000000000027c77163d4bd095⟩,71,91,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe003 : confirms patch003 z003 indicator .neg=true := by decide +kernel
lemma cell003 : Plane.Sweep system tests (Passed indicator .neg system tests) patch003 patch003 :=
  cell small checked003 rfl rfl probe003
def z004 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x660c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffd831cac8000000000000000000000000002ec1cd11b7ffffffffffffffffffffffffedb2296f2297ffffffffffffffffffffffd2ee7d27a6f9d8000000000000000000007147869e31217287ffffffffffffffffff7e5b641eb6d6d569b8000000000000000024de9184791da62f0ca800000000000000b1565a68ff581587972e97fffffffffffe517f1d1f9b78755d297b45e80000000001ede2ebe5a021abb0fcbb906578000000003b3fa12019788471d8d138abd077fffff9a4bb3940b5d79347851b50933212e8000c75cc7ab0f806198074b0788ed4ad4a8
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1479fd6a4610149fe0b098b244649aae3
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff62aa068000000000000000000000000000d901d22a7fffffffffffffffffffffffff7c1ca2af6f7fffffffffffffffffffffff799f1cf986a08000000000000000000001f01b54d310fe407ffffffffffffffffffd38773969058446c6800000000000000001ba92bba178784ff6e1800000000000000249231289de18346814b57ffffffffffff670fae8571d5dfc2695178e800000000011c0fff14cd34e0a7815b8b4ec7ffffffff61c4f2d55aaac07788748c813d17fffffc0b0d04117c44723900d57f9e83f437ffffff855be997652ea36843ae735924ab3, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffa7ffffffffffffffffffffffffffffffffc348000000000000000000000000000001863657fffffffffffffffffffffffffffc286b99b800000000000000000000000003e01f115e8800000000000000000000000f58eeba953ef80000000000000000000027d6c84cde4c3e8⟩,74,95,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe004 : confirms patch004 z004 indicator .neg=true := by decide +kernel
lemma cell004 : Plane.Sweep system tests (Passed indicator .neg system tests) patch004 patch004 :=
  cell small checked004 rfl rfl probe004
def z005 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x668c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffd8f444d8000000000000000000000000002ce8ab9247ffffffffffffffffffffffffefaa4aab4527ffffffffffffffffffffffd2415c5d3e2558000000000000000000006faecf2c1a6ea777ffffffffffffffffff81df4184906f07e6080000000000000000215f663b9a745c90b39800000000000000b2290802b5d742fd8adea7fffffffffffe54f7e4539139e27edfc245580000000001e72fd889693f63ddc8faea8e180000000040ff39cdf7130bb3cfc3ac7da6c7fffff9a5377b752db956a1c7fdc94b330298000c6f7173160ef88803c4cde5f0a677acb
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x14694942e9e73a88fe63df95d6423fffc
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff64bd0a8000000000000000000000000000d1d3bd007fffffffffffffffffffffffff8536985b817fffffffffffffffffffffff74856788e8aa8000000000000000000001eba5a34666e3c07ffffffffffffffffffd477728d6871c1261800000000000000001a7791d3505b77a64ec800000000000000253e9d1b1706470d9375f7ffffffffffff67af417933a2bd62b8938e78000000000119bbe5e0c96a3a5e1b380f2d27ffffffff65446b34eeea33930b8c73aac147fffffc09d4256a909b5ea34c4b942a7d5ee7fffffe8b820b7a563177bebc35ec09ca615, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffa7ffffffffffffffffffffffffffffffffc138000000000000000000000000000001852547fffffffffffffffffffffffffffc2ef65c3800000000000000000000000003d2a5ec570800000000000000000000000f5cf3530cfc180000000000000000000027e6225a68048f6⟩,7,9,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe005 : confirms patch005 z005 indicator .neg=true := by decide +kernel
lemma cell005 : Plane.Sweep system tests (Passed indicator .neg system tests) patch005 patch005 :=
  cell small checked005 rfl rfl probe005
def z006 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x670c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffd9bc3978000000000000000000000000002b18c96de7fffffffffffffffffffffffff18e4a171ff7ffffffffffffffffffffffd1a787e1571ac8000000000000000000006e1059014548edb7ffffffffffffffffff855641c02ce688e27800000000000000001df8a9153fb98029b67800000000000000b2e70410250f26d7db1477fffffffffffe587494f29575e82d655d8f480000000001e08ab03f55813639d0a524d1280000000046aace1e71decae011bb5cc3a747fffff9a5bf28cfae66fbc5da57d66d366b08000c6916ed764376f013fa9b6a6cc5ffc04
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1458a239f26700a55f81c676c96279394
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff66d5aa8000000000000000000000000000cadfaca97fffffffffffffffffffffffff8df5480c0f7fffffffffffffffffffffff6fa4b4749a278000000000000000000001e75715a032cba97ffffffffffffffffffd55f00a60baeb551e80000000000000000194e548d141d061957580000000000000025ed9c4472cf7e5a8bf097ffffffffffff683aefc6689fc63ce7d64f08000000000117772149f2d588f5016df1b4a7ffffffff68e94366f128591b6b76951059a7fffffc08a26cfe7e4edcfb26d0e1de6264d80000005fdee8ce39950508ba467811300d5, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffa7ffffffffffffffffffffffffffffffffbf28000000000000000000000000000001842ac7fffffffffffffffffffffffffffc35eba8a800000000000000000000000003c36724f89800000000000000000000000f5d5f09c6e4a80000000000000000000027f57e8cc1865c6⟩,38,49,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe006 : confirms patch006 z006 indicator .neg=true := by decide +kernel
lemma cell006 : Plane.Sweep system tests (Passed indicator .neg system tests) patch006 patch006 :=
  cell small checked006 rfl rfl probe006
def z007 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x678c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffda88ead800000000000000000000000000295263e687fffffffffffffffffffffffff35e8ec4b027ffffffffffffffffffffffd1203862f78b28000000000000000000006c6cce4882c6d447ffffffffffffffffff88c039891d769ab37800000000000000001aa9ff6aa9a32102099800000000000000b390e016bf53b869f9e277fffffffffffe5bf4c8f19b085f2867c8d6380000000001d9f381e0087d7e79e22d8722d8000000004c4287e96b456f9f11ca4b775357fffff9a65219714d901546faf20273261db8000c62bcf528c51ba1b91f5ff74c3c56492
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1448085ef6c6c36b3424d29049cf9febb
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff6924f38000000000000000000000000000c3e71a367fffffffffffffffffffffffff96760dc7197fffffffffffffffffffffff6b3488cc41978000000000000000000001e2947530a18ed17ffffffffffffffffffd649fb9c6bccb26ed8000000000000000018297594495d5383083800000000000000268d8d178d1370ad693a17ffffffffffff68de37f5b4c3d5e0450cc11800000000011528edb51a86b2bd30ed6e21e7ffffffff6c61453ce8d2643ba3dadabd06e7fffffc0777b6a41665236a88b3018277dd47ffffffc696feee56d1aeebc97e8d332de1e, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffb7ffffffffffffffffffffffffffffffffbd38000000000000000000000000000001830917fffffffffffffffffffffffffffc3c7eaf3800000000000000000000000003b5da6b112800000000000000000000000f60aabe2d7888000000000000000000002804dda87d0ddd0⟩,24,31,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe007 : confirms patch007 z007 indicator .neg=true := by decide +kernel
lemma cell007 : Plane.Sweep system tests (Passed indicator .neg system tests) patch007 patch007 :=
  cell small checked007 rfl rfl probe007
def z008 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x680c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffdb59a538000000000000000000000000002795af9467fffffffffffffffffffffffff51b8237b2d7ffffffffffffffffffffffd0aaaaa4613158000000000000000000006ac4d23d0f6bd5f7ffffffffffffffffff8c1d02cc731b205248000000000000000017730d78797d24edf1c800000000000000b4272b78a663c6ddb0cf87fffffffffffe5f781d17da86cd7a2586b9980000000001d36a5ab1a1b1b21cafb682b7780000000051c69130f002ff0b17e371139fa7fffff9a6f025cefb9b9d1c6573d036148608000c5c63955d0e7cf12131223ca5335a220
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x14377bc0e2ddec5fbca47375edef2c776
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff6b8be98000000000000000000000000000bd0dca157fffffffffffffffffffffffff9eaabf479b7fffffffffffffffffffffff6712a8af5d858000000000000000000001ddb5ad4471dbfd7ffffffffffffffffffd731e2f367eb71d2e80000000000000000170b0426d995dce2f6d8000000000000002728203a291ec028c74af7ffffffffffff698189091e1b475c530d9888000000000112dead90413b74973f4f33ab17ffffffff6fd8a2dd637814142b7b2db3f657fffffc0653fb91d849eca5ac1b15965a54a7ffffff8f7b41d8914ae65fd9868312ea633, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffb7ffffffffffffffffffffffffffffffffbb5800000000000000000000000000000181e1e7fffffffffffffffffffffffffffc431d387800000000000000000000000003a822f178f800000000000000000000000f635cb4af4eb80000000000000000000028143f4af98d744⟩,17,22,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe008 : confirms patch008 z008 indicator .neg=true := by decide +kernel
lemma cell008 : Plane.Sweep system tests (Passed indicator .neg system tests) patch008 patch008 :=
  cell small checked008 rfl rfl probe008
def z009 : Patch (solo cfg) :=
  let A : Grid := ⟨13,1,128⟩
  ⟨0x688c0000000000000000000000000000, 0x800000000000000000000000000000, 0x400000000000000,
   (fun i => match i with
    | 0 => A.raw 0x7ffffffffffffffffffffffffffffdc2dbeb80000000000000000000000000025e2d8de87fffffffffffffffffffffffff6c59008f4b7ffffffffffffffffffffffd0461f91af9268000000000000000000006919014fa8c1bc17ffffffffffffffffff8f6c7c75d5bcbcebf800000000000000001453768266cb9b61b33800000000000000b4aa736e6b8d927cef1ee7fffffffffffe62fe30f411b4926e8e5336180000000001ccef4672f02299a582f4715a78000000005737141c9171bbf12554ee4b29b7fffff9a79926b1d3524b654fb932d2511698000c560ad91b393089a5e682ce647b68f62
    | _ => 0),
   (fun i => match i with
    | 0 => (fun i => match i with
      | 0 => 0x1426fc6dfa2968e025ccf5c96622ba19e
      | _ => 0)
    | _ => (fun _ => 0)),
   (fun i => match i with
    | 0 => ⟨⟨A.raw 0x7fffffffffffffffffffffffffffff6e073c8000000000000000000000000000b65541dd7fffffffffffffffffffffffffa694c315677fffffffffffffffffffffff633b2e8161348000000000000000000001d8bf440ca736297ffffffffffffffffffd8168c29be12259378000000000000000015f2ea3e755c70799ce80000000000000027bdbff52b1375ab81e2e7ffffffffffff6a243bc6ac2899c06689e188000000000110989e8f3d231ab12276829be7ffffffff73508d0bf4942c9aa691ea008e27fffffc05373095e23c87a272a107724510d7ffffffccc5e1ea2a41954afcbdf11b00ceb, A.unpack A.n 144 0 0x7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffff8000000000000000000000000000000000007ffffffffffffffffffffffffffffffffffb7ffffffffffffffffffffffffffffffffb98800000000000000000000000000000180b647fffffffffffffffffffffffffffc49ca3158000000000000000000000000039a35c06bd800000000000000000000000f655d69fdfce8000000000000000000002823a33e95a3535⟩,64,83,6⟩
    | _ => ⟨⟨0,0⟩,0,0,0⟩)⟩
theorem probe009 : confirms patch009 z009 indicator .neg=true := by decide +kernel
lemma cell009 : Plane.Sweep system tests (Passed indicator .neg system tests) patch009 patch009 :=
  cell small checked009 rfl rfl probe009
end PL01.Family.TwoQuery.Slate.Profit.Alpha
