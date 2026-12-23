import Proofs.Discv5ShellReceiveMacOSArm64AbsoluteArchive

namespace Discv5.ShellReceive.MacOS.ARM64.Linked

open Arm64 Discv5.Baseline

def base : Address := 0x100006a30

def words : List (BitVec 32) :=
  [0xa9af7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xaa0003f3,
   0xaa0103f4, 0xaa0203f5, 0x97ffff50, 0xaa0003f6, 0xf9400297, 0x910363e0,
   0x9400120e, 0xb940dfe9, 0xd288480a, 0xf2a001ea, 0x9b0a7d2a, 0x92800009,
   0x9aca0929, 0xeb0902ff, 0x54001248, 0xeb1602ff, 0x54001249, 0x94001200,
   0x295b2be9, 0xd288480b, 0xf2a001eb, 0x9b0b7d4a, 0x9b097c0b, 0x9aca096c,
   0xeb16019f, 0x54001123, 0x9b0a7ef7, 0xeb0b02eb, 0x540010c9, 0x9ac9096c,
   0x9b09ad8b, 0xf100017f, 0x9a8c058c, 0xab0c0018, 0x54000fc2, 0x52800000,
   0x910383e1, 0x940011fe, 0x940011e8, 0x37f80e80, 0xb900d3e0, 0x940011f7,
   0xf90083e0, 0x100015c9, 0xf90087ff, 0x910343ea, 0xa90eabe9, 0xf9400409,
   0xf9007fe9, 0x9103a3e9, 0xf9000409, 0xb940e3e0, 0xd2800001, 0x940011ee,
   0xd2800029, 0xf90023e9, 0x128000c9, 0x790093e9, 0x52800a29, 0x790097e9,
   0x52803109, 0xb9004fe9, 0xa9057ff8, 0xa9067fff, 0xb940d3e0, 0x910103e1,
   0x52800022, 0x9101c3e3, 0x52800024, 0x52800025, 0xd2800006, 0x940011c4,
   0x52800016, 0x37f80820, 0xf94043f7, 0xb5000857, 0xf9400269, 0xb900cbe9,
   0x52800029, 0xb900cfe9, 0xb900d7e9, 0x910323e0, 0x52800041, 0x12800002,
   0x940011c6, 0x37f806a0, 0x79419ff6, 0x350006d6, 0x7941afe9, 0x7100053f,
   0x54000660, 0x52800000, 0xd2800001, 0x940011c6, 0xb940cbe9, 0xb940d3ea,
   0x6b0a013f, 0x1a8a8138, 0x53057f00, 0x11000400, 0x52800081, 0x9400118b,
   0xb4000400, 0xf90087e0, 0xaa0003eb, 0xb940cbe9, 0x53057d2a, 0x5280002c,
   0x1ac9218c, 0xb82a596c, 0xb940d3e9, 0x53057d2a, 0x5280002c, 0x1ac9218c,
   0xb86a596d, 0x2a0c01ad, 0xb82a596d, 0xb940e3e0, 0xd2800001, 0x940011ac,
   0x11000700, 0xf94087e1, 0xd2800002, 0xd2800003, 0xd2800004, 0x940011b2,
   0x37f80180, 0xf94087eb, 0xb940cbe9, 0x53057d2a, 0xb86a596c, 0x1ac9258c,
   0x12000196, 0x14000008, 0x94000074, 0xb9400000, 0x2a0003f7, 0x14000007,
   0x94000070, 0xb9400000, 0x2a0003f7, 0x52800000, 0xd2800001, 0x94001194,
   0xf94083ea, 0xf9407fe9, 0xf9000549, 0x910343e0, 0x94000045, 0xb940e3e0,
   0xd2800001, 0x9400118c, 0x350002d6, 0xaa1703e9, 0x14000034, 0x52800016,
   0x9400005e, 0xb9400000, 0x2a0003f7, 0x17fffff6, 0x12800002, 0x14000002,
   0x52800002, 0xf9400269, 0xb900cbe9, 0x52800029, 0xb900cfe9, 0x910323e0,
   0x52800021, 0x94001171, 0x37f80420, 0x35000060, 0xd2800009, 0x14000021,
   0x52801009, 0xb900c3e9, 0xf9400260, 0x9100e2a1, 0xd280a002, 0x52801003,
   0x910103e4, 0x910303e5, 0x94001176, 0xb7f80280, 0xaa0003f6, 0x910103e0,
   0x910042a1, 0x97fffe73, 0xd28005e9, 0xb4000220, 0xf9001ab6, 0x9100fec9,
   0x927df129, 0xf90002a9, 0xd280002a, 0xf90006aa, 0x9100e2aa, 0x8b16014a,
   0x8b0902ab, 0xeb0b015f, 0x54000162, 0x3800155f, 0x17fffffd, 0x9400002f,
   0xb9400000, 0x2a0003e9, 0xd280030a, 0xf90002aa, 0xd280010a, 0xf90006aa,
   0xf9000aa9, 0xd2800000, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8d17bfd,
   0xd65f03c0, 0xf9401c09, 0xb940000a, 0xb40000a9, 0xa9bf7bea, 0xaa0903e0,
   0x94001124, 0xa8c17bea, 0x2a0a03e0, 0x14001115]

inductive Boundary where
  | timebase
  | continuous
  | disableAcquire
  | kqueue
  | self
  | enableWait
  | registerTimer
  | pollPair
  | disableSetAllocation
  | calloc
  | enableSelect
  | select
  | setAllocationError
  | timedError
  | disableRelease
  | enableReturn
  | queueAllocationError
  | pollSingle
  | recvfrom
  | recvError
  | free
  | close
  | now
  | endpoint

def Boundary.offset : Boundary → Nat
  | .timebase => 48
  | .continuous => 92
  | .disableAcquire => 172
  | .kqueue => 176
  | .self => 188
  | .enableWait => 236
  | .registerTimer => 308
  | .pollPair => 360
  | .disableSetAllocation => 396
  | .calloc => 428
  | .enableSelect => 500
  | .select => 524
  | .setAllocationError => 560
  | .timedError => 576
  | .disableRelease => 596
  | .enableReturn => 628
  | .queueAllocationError => 648
  | .pollSingle => 700
  | .recvfrom => 752
  | .recvError => 836
  | .free => 912
  | .close => 924
  | .now => 32
  | .endpoint => 772

def Boundary.target : Boundary → Address
  | .timebase => 0x10000b298
  | .continuous => 0x10000b28c
  | .disableAcquire => 0x10000b2d4
  | .kqueue => 0x10000b280
  | .self => 0x10000b2c8
  | .enableWait => 0x10000b2d4
  | .registerTimer => 0x10000b274
  | .pollPair => 0x10000b2b0
  | .disableSetAllocation => 0x10000b2d4
  | .calloc => 0x10000b208
  | .enableSelect => 0x10000b2d4
  | .select => 0x10000b304
  | .setAllocationError => 0x100006e30
  | .timedError => 0x100006e30
  | .disableRelease => 0x10000b2d4
  | .enableReturn => 0x10000b2d4
  | .queueAllocationError => 0x100006e30
  | .pollSingle => 0x10000b2b0
  | .recvfrom => 0x10000b2f8
  | .recvError => 0x100006e30
  | .free => 0x10000b250
  | .close => 0x10000b220
  | .now => 0x100006790
  | .endpoint => 0x100006700

def Boundary.instruction (site : Boundary) : Instr :=
  let displacement := site.target - (base + BitVec.ofNat 64 site.offset)
  match site with
  | .close => .b displacement
  | _ => .bl displacement

theorem length : words.length = 232 := by decide +kernel

theorem decodable : (words.map Arm64.decode).all Option.isSome = true := by decide +kernel

theorem bound_sites (site : Boundary) :
    (words[site.offset / 4]?).bind Arm64.decode = some site.instruction := by
  cases site <;> decide +kernel

end Discv5.ShellReceive.MacOS.ARM64.Linked
