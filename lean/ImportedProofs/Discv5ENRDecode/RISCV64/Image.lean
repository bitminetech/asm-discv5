import Models.Discv5LogDistanceRISCV64

namespace Discv5.ENRDecode.RISCV64

open Discv5.LogDistance.RISCV64 (Encoding encodingAt)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

inductive LinkedImage
  | runner
  | node
  deriving DecidableEq

def parserWord : LinkedImage → BitVec 32
  | .runner => 0x7ce090ef
  | .node => 0x46f090ef

def decompressWord : LinkedImage → BitVec 32
  | .runner => 0x13b060ef
  | .node => 0x5db060ef

def verifyWord : LinkedImage → BitVec 32
  | .runner => 0x2c7070ef
  | .node => 0x767070ef

/-- The three cross-object JALs depend on the linked Linux image. -/
def encodings (linked : LinkedImage) : List Encoding :=
  [.compressed 0x7119, .compressed 0xe006, .compressed 0xe422, .compressed 0xe826,
   .compressed 0xec4a, .compressed 0xf04e, .compressed 0xf452, .compressed 0xf856,
   .compressed 0xfc5a, .compressed 0xe0de, .compressed 0xe4e2, .compressed 0xe8e6,
   .compressed 0xecea, .compressed 0xf0ee, .compressed 0x84aa, .compressed 0x892e,
   .compressed 0x89b2, .compressed 0x4505, .base 0x00093283, .compressed 0x4895,
   .compressed 0x08ae, .base 0x3d12e163, .compressed 0x854e, .compressed 0x6585,
   .base 0xc8858593, .base 0xc69ff0ef, .base 0x0104b283, .base 0x3a028663,
   .base 0x12c00893, .base 0x3a58e263, .base 0x0084ba03, .compressed 0x9a26,
   .base 0x1e090593, .compressed 0x6289, .base 0x59828293, .base 0x0055b023,
   .compressed 0x8526, .base (parserWord linked), .base 0x38051363, .base 0x1e090313,
   .base 0x00833383, .base 0x00730ab3, .base 0x01033b03, .base 0x000ab283,
   .compressed 0x4889, .base 0x37129663, .compressed 0x4885, .base 0x3768f363,
   .base 0x020a8e13, .base 0x000e3283, .compressed 0x4885, .base 0x35129c63,
   .base 0x010e3283, .base 0x04000893, .base 0x35129663, .compressed 0xfcf2,
   .compressed 0x4889, .base 0x3568f263, .base 0x040a8e13, .base 0x000e3283,
   .compressed 0x4885, .base 0x33129b63, .base 0x008e3303, .compressed 0x9352,
   .base 0x010e3383, .compressed 0x42a1, .base 0x3272e363, .base 0x00038663,
   .base 0x00034283, .base 0x30028d63, .compressed 0x851a, .compressed 0x859e,
   .base 0xc47ff0ef, .base 0x04a9b423, .compressed 0x4b8d, .compressed 0x4c01,
   .compressed 0x4c81, .compressed 0x4d01, .base 0x256bfd63, .base 0x005b9e13,
   .compressed 0x9e56, .base 0x000e3283, .compressed 0x4885, .base 0x2f129963,
   .base 0x008e3f03, .compressed 0x9f52, .base 0x010e3f83, .base 0x020c0963,
   .compressed 0x77c6, .compressed 0x4281, .base 0x00f2e563, .base 0x03f7e363,
   .compressed 0xacd1, .base 0x2df2f963, .base 0x005c0333, .base 0x00034303,
   .base 0x005f03b3, .base 0x0003c383, .base 0x00736663, .base 0x2a63ed63,
   .compressed 0x0285, .compressed 0xbfe1, .compressed 0x8c7a, .compressed 0xf8fe,
   .base 0x08000893, .base 0x2b1cf563, .base 0x001b8e93, .base 0x2b6ef163,
   .base 0x005e9e13, .compressed 0x9e56, .compressed 0x42e1, .base 0x025c82b3,
   .base 0x08898813, .compressed 0x9816, .base 0x414f02b3, .base 0x00582023,
   .base 0x01f82223, .base 0x000e3283, .base 0x00582823, .base 0x008e3303,
   .base 0x010e3383, .compressed 0x4885, .base 0x03128363, .compressed 0x4285,
   .base 0x03700893, .base 0x0078f663, .compressed 0x871e, .compressed 0x0285,
   .compressed 0x8321, .compressed 0xff75, .base 0x40530333, .compressed 0x9396,
   .base 0x00682423, .base 0x00782623, .compressed 0xa271, .base 0x00682423,
   .base 0x00782623, .compressed 0x9352, .base 0x00000797, .base 0x26278793,
   .compressed 0x4889, .base 0x071f9163, .base 0x000f4283, .base 0x001f4703,
   .compressed 0x0722, .base 0x00e2e2b3, .base 0x0007d703, .base 0x02e29263,
   .compressed 0x4889, .base 0x21139c63, .base 0x00034683, .base 0x00134703,
   .compressed 0x0722, .compressed 0x8ed9, .base 0x0027d703, .base 0x20e69263,
   .base 0x001d6d13, .compressed 0xaa3d, .base 0x0047d703, .base 0x12e29c63,
   .compressed 0x4891, .base 0x13139963, .base 0x05098513, .compressed 0x859a,
   .compressed 0x4611, .base 0xa79ff0ef, .base 0x0789b683, .base 0x0016e693,
   .base 0x06d9bc23, .compressed 0xaa19, .compressed 0x488d, .base 0x071f9c63,
   .base 0x000f4283, .base 0x001f4703, .compressed 0x0722, .base 0x00e2e2b3,
   .base 0x002f4703, .compressed 0x0742, .base 0x00e2e2b3, .base 0x0087e703,
   .base 0x02e29863, .compressed 0x4289, .base 0x0e72e663, .base 0x00038663,
   .base 0x00034283, .base 0x0e028063, .compressed 0x851a, .compressed 0x859e,
   .base 0xacbff0ef, .base 0x04a9bc23, .base 0x0789b683, .base 0x0026e693,
   .base 0x06d9bc23, .compressed 0xa0d1, .base 0x00c7e703, .base 0x0ae29f63,
   .compressed 0x48c1, .base 0x0b139c63, .base 0x06098513, .compressed 0x859a,
   .compressed 0x4641, .base 0x9ffff0ef, .base 0x0789b683, .base 0x0046e693,
   .base 0x06d9bc23, .compressed 0xa871, .compressed 0x4891, .base 0x051f9d63,
   .base 0x000f4283, .base 0x001f4703, .compressed 0x0722, .base 0x00e2e2b3,
   .base 0x002f4703, .compressed 0x0742, .base 0x00e2e2b3, .base 0x003f4703,
   .compressed 0x0762, .base 0x00e2e2b3, .base 0x0107e703, .base 0x06e29763,
   .compressed 0x4289, .base 0x0672e463, .base 0x00038663, .base 0x00034283,
   .base 0x04028e63, .compressed 0x851a, .compressed 0x859e, .base 0xa47ff0ef,
   .base 0x06a9b823, .base 0x0789b683, .base 0x0086e693, .base 0x06d9bc23,
   .compressed 0xa081, .compressed 0x48a5, .base 0x031f9e63, .compressed 0x4281,
   .base 0x005f06b3, .base 0x0006c683, .base 0x00578733, .base 0x01874703,
   .base 0x02e69363, .compressed 0x0285, .compressed 0x48a5, .base 0xff12e4e3,
   .base 0x02100893, .base 0x0d139a63, .base 0x02098513, .compressed 0x859a,
   .base 0x02100613, .base 0x95bff0ef, .base 0x002d6d13, .compressed 0x0c85,
   .base 0x001b8e93, .base 0x005e9e13, .compressed 0x9e56, .base 0x018e3283,
   .base 0x005e8bb3, .compressed 0xb365, .compressed 0x488d, .base 0x0b1d1363,
   .base 0x0999b023, .base 0x02098513, .base 0x17890593, .base (decompressWord linked),
   .compressed 0xe949, .base 0x17890513, .base 0x04000593, .compressed 0x864e,
   .compressed 0x4685, .base 0xb09ff0ef, .compressed 0x7e66, .base 0x008e3283,
   .base 0x005a05b3, .base 0x00890513, .base 0x04000613, .base 0x903ff0ef,
   .compressed 0x7e66, .base 0x008e3b83, .base 0x040b8b93, .base 0x008ab283,
   .base 0x010ab303, .base 0x00628c33, .base 0x417c0c33, .base 0x04890513,
   .compressed 0x85e2, .base 0x0c000613, .base 0x9bbff0ef, .base 0x017a05b3,
   .compressed 0x8662, .base 0x8d1ff0ef, .base 0x04890593, .base 0x40b505b3,
   .base 0x04890513, .base 0x1b890613, .compressed 0x4685, .base 0xaabff0ef,
   .base 0x02098513, .base 0x1b890593, .base 0x00890613, .base 0x1d890693,
   .base (verifyWord linked), .compressed 0xe519, .base 0x1d893283, .base 0x00028463,
   .compressed 0x4501, .compressed 0xa011, .compressed 0x4511, .compressed 0x6082,
   .compressed 0x6422, .compressed 0x64c2, .compressed 0x6962, .compressed 0x7982,
   .compressed 0x7a22, .compressed 0x7ac2, .compressed 0x7b62, .compressed 0x6b86,
   .compressed 0x6c26, .compressed 0x6cc6, .compressed 0x6d66, .compressed 0x7d86,
   .compressed 0x6109, .compressed 0x8082]

def image (linked : LinkedImage) : List (BitVec 8) :=
  (encodings linked).flatMap Encoding.bytes

def extent : Nat := 1036

def starts : List Nat :=
  [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26,
   28, 30, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64,
   68, 72, 76, 80, 82, 86, 88, 92, 96, 98, 102, 106, 110, 114,
   118, 122, 126, 128, 132, 134, 138, 142, 146, 148, 152, 156, 160, 164,
   166, 168, 172, 176, 180, 182, 186, 190, 192, 196, 198, 202, 206, 210,
   214, 216, 218, 222, 226, 228, 230, 232, 234, 238, 242, 244, 248, 250,
   254, 258, 260, 264, 268, 270, 272, 276, 280, 282, 286, 290, 294, 298,
   302, 306, 310, 312, 314, 316, 318, 322, 326, 330, 334, 338, 340, 342,
   346, 350, 352, 356, 360, 364, 368, 372, 376, 380, 382, 386, 388, 392,
   396, 398, 400, 402, 404, 408, 410, 414, 418, 420, 424, 428, 430, 434,
   438, 440, 444, 448, 452, 454, 458, 462, 466, 468, 472, 476, 480, 482,
   484, 488, 492, 496, 498, 502, 506, 508, 512, 516, 518, 520, 524, 528,
   532, 536, 538, 540, 544, 548, 552, 554, 558, 562, 564, 568, 572, 576,
   578, 582, 586, 590, 594, 596, 598, 602, 606, 610, 614, 618, 620, 624,
   628, 630, 634, 638, 640, 642, 646, 650, 654, 658, 660, 662, 666, 670,
   674, 676, 680, 684, 686, 690, 694, 696, 700, 704, 708, 710, 714, 718,
   722, 726, 728, 730, 734, 738, 742, 746, 750, 752, 754, 758, 760, 764,
   768, 772, 776, 780, 782, 784, 788, 792, 796, 800, 802, 806, 810, 814,
   816, 820, 824, 826, 830, 834, 836, 838, 842, 846, 850, 854, 858, 860,
   864, 868, 870, 872, 876, 878, 882, 886, 890, 894, 898, 900, 904, 908,
   912, 916, 920, 924, 928, 930, 934, 938, 942, 944, 948, 952, 956, 960,
   964, 966, 970, 974, 978, 982, 986, 990, 992, 996, 1000, 1002, 1004, 1006,
   1008, 1010, 1012, 1014, 1016, 1018, 1020, 1022, 1024, 1026, 1028, 1030, 1032, 1034]

theorem image_extent (linked : LinkedImage) : (image linked).length = extent := by
  cases linked <;> decide +kernel

theorem instruction_encodings (linked : LinkedImage) :
    starts.map (encodingAt (image linked)) = (encodings linked).map some := by
  cases linked <;> decide +kernel

def keyOffset : Nat := 1040

def keyTable : List (BitVec 8) :=
  [0x69, 0x64, 0x76, 0x34, 0x69, 0x70, 0x00, 0x00, 0x75, 0x64,
   0x70, 0x00, 0x69, 0x70, 0x36, 0x00, 0x75, 0x64, 0x70, 0x36,
   0x00, 0x00, 0x00, 0x00, 0x73, 0x65, 0x63, 0x70, 0x32, 0x35,
   0x36, 0x6b, 0x31]

private def jalTarget (site : Nat) (encoding : Encoding) : Option (BitVec 64) :=
  match encoding with
  | .compressed _ => none
  | .base word =>
    if word.extractLsb' 0 12 != 0x0ef then none
    else
      let immediate := word.extractLsb' 31 1 ++ word.extractLsb' 12 8 ++
        word.extractLsb' 20 1 ++ word.extractLsb' 21 10 ++ 0#1
      some (BitVec.ofNat 64 site + immediate.signExtend 64)

def destination (linked : LinkedImage) (site : Nat) : Option (BitVec 64) :=
  (encodingAt (image linked) site).bind (jalTarget site)

def callOffsets (linked : LinkedImage) : List (Nat × BitVec 64) :=
  [(56, -0x360), (98, match linked with | .runner => 0x9830 | .node => 0x9cd0),
   (218, -0x2e0), (520, -0x380),
   (598, -0x2e0), (642, -0x380),
   (730, -0x2e0), (806, -0x380),
   (854, match linked with | .runner => 0x6c90 | .node => 0x7130), (872, -0x190),
   (894, -0x380), (934, -0x2a0),
   (944, -0x380), (966, -0x190),
   (986, match linked with | .runner => 0x7ea0 | .node => 0x8340)]

theorem linked_calls (linked : LinkedImage) :
    (starts.filterMap fun site => (destination linked site).map (site, ·)) = callOffsets linked := by
  cases linked <;> decide +kernel

end Discv5.ENRDecode.RISCV64
