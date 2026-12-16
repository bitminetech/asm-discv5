import Arm64.Trusted.ISA.Semantics

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev Addr := BitVec 64
abbrev Site := Fin 156

structure Children where
  copy : Addr
  storeBE : Addr
  ctr : Addr
  gcm : Addr

structure CallWords where
  copyIv : BitVec 32
  copyProtocol : BitVec 32
  copyNonce : BitVec 32
  copySource : BitVec 32
  copySignature : BitVec 32
  copyKey : BitVec 32
  copyRecord : BitVec 32
  copyIdNonce : BitVec 32
  storeSequence : BitVec 32
  copyMask : BitVec 32
  ctr : BitVec 32
  copyIvOut : BitVec 32
  copyMasked : BitVec 32
  gcm : BitVec 32
  copySealed : BitVec 32

def words (calls : CallWords) : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9, 0xa90573fb,
   0xd124c3ff, 0xaa0003f3, 0xaa0103f4, 0xaa0203f5, 0xaa0303f6, 0xaa0403f7, 0xf9401278,
   0xd28000c0, 0xd2800409, 0xf100031f, 0x54000140, 0xd2800309, 0xf100071f, 0x540000e0,
   0xf1000b1f, 0x54000fc1, 0xf9406e69, 0xf104b13f, 0x54000f68, 0x91020d29, 0x91009d39,
   0xaa1903fa, 0xf100071f, 0x54000080, 0xf9400ac9, 0x91004129, 0x8b09035a, 0xd28000c0,
   0xf114035f, 0x54000e08, 0xd2800020, 0xf94002e9, 0xf1006129, 0x54000d83, 0xeb1a013f,
   0x54000d43, 0x9108a27b, 0xaa1b03e0, 0x91000261, 0xd2800202, calls.copyIv, 0x10000d81,
   0xd28000c2, calls.copyProtocol, 0x52800009, 0x38001409, 0x52800029, 0x38001409, 0x38001418,
   0x91004261, 0xd2800182, calls.copyNonce, 0xd1009f29, 0xd348fd2a, 0x3800140a, 0x38001409,
   0xf100071f, 0x540002c0, 0x9100a261, 0xd2800402, calls.copySource, 0xf1000b1f, 0x540002e1,
   0x52800809, 0x38001409, 0x52800429, 0x38001409, 0x91018261, 0xd2800802, calls.copySignature,
   0x91028261, 0xd2800422, calls.copyKey, 0xf9406a61, 0x8b010261, 0x91032021, 0xf9406e62,
   calls.copyRecord, 0x14000007, 0x91012261, 0xd2800202, calls.copyIdNonce, 0xf9402e61,
   0xd2800102, calls.storeSequence, 0xf9011279, 0xd2804309, 0xf9010a69, 0xd2800309, 0xf9010e69,
   0xd1004329, 0xf9000be9, 0xd2804111, 0xf90003f1, 0xd2800311, 0xf90007f1, 0xf9010fff,
   0xd2804111, 0xf90107f1, 0xd2800311, 0xf9010bf1, 0x910063e0, 0x9108e261, 0xd1004322,
   calls.copyMask, 0xaa1403e0, 0x91000261, 0x910003e2, 0x910823e3, calls.ctr, 0xd2800309,
   0xf90006e9, 0xf9000afa, 0x910062e0, 0x91000261, 0xd2800202, calls.copyIvOut, 0x910883e1,
   0xd1004322, calls.copyMasked, 0xaa0003fb, 0xf100071f, 0x54000240, 0x911043e9, 0xf900093f,
   0xd280a311, 0xf9000131, 0xd2800311, 0xf9000531, 0xaa1503e0, 0x91004261, 0xaa1603e2,
   0x91084263, 0x911043e4, calls.gcm, 0xaa1b03e0, 0x9110a3e1, 0x911043e9, 0xf9400922,
   calls.copySealed, 0xd2800000, 0x9124c3ff, 0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5,
   0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

def protocolOffset : Addr := 624
def protocolBytes : List (BitVec 8) := [0x64, 0x69, 0x73, 0x63, 0x76, 0x35]

def program (base : Addr) (calls : CallWords) : Program := Program.ofWords base (words calls)

structure Relocations (base : Addr) (p : Children) (calls : CallWords) : Prop where
  copyIv : decode calls.copyIv = some (.bl (p.copy - (base + 188)))
  copyProtocol : decode calls.copyProtocol = some (.bl (p.copy - (base + 200)))
  copyNonce : decode calls.copyNonce = some (.bl (p.copy - (base + 232)))
  copySource : decode calls.copySource = some (.bl (p.copy - (base + 268)))
  copySignature : decode calls.copySignature = some (.bl (p.copy - (base + 304)))
  copyKey : decode calls.copyKey = some (.bl (p.copy - (base + 316)))
  copyRecord : decode calls.copyRecord = some (.bl (p.copy - (base + 336)))
  copyIdNonce : decode calls.copyIdNonce = some (.bl (p.copy - (base + 352)))
  storeSequence : decode calls.storeSequence = some (.bl (p.storeBE - (base + 364)))
  copyMask : decode calls.copyMask = some (.bl (p.copy - (base + 444)))
  ctr : decode calls.ctr = some (.bl (p.ctr - (base + 464)))
  copyIvOut : decode calls.copyIvOut = some (.bl (p.copy - (base + 492)))
  copyMasked : decode calls.copyMasked = some (.bl (p.copy - (base + 504)))
  gcm : decode calls.gcm = some (.bl (p.gcm - (base + 564)))
  copySealed : decode calls.copySealed = some (.bl (p.copy - (base + 584)))

private abbrev r : BitVec 5 → Reg := .gpr

def instructions (base : Addr) (p : Children) : List Instr :=
  [.stp .W64 (r 29) .lr (.PreIndex .sp (-96)), .addSubImm .W64 .ADD (r 29) .sp 0 false,
   .stp .W64 (r 19) (r 20) (.Offset .sp 16), .stp .W64 (r 21) (r 22) (.Offset .sp 32),
   .stp .W64 (r 23) (r 24) (.Offset .sp 48), .stp .W64 (r 25) (r 26) (.Offset .sp 64),
   .stp .W64 (r 27) (r 28) (.Offset .sp 80), .addSubImm .W64 .SUB .sp .sp 2352 false,
   .logicalShift .W64 .ORR (r 19) .xzr (r 0) .LSL 0,
   .logicalShift .W64 .ORR (r 20) .xzr (r 1) .LSL 0,
   .logicalShift .W64 .ORR (r 21) .xzr (r 2) .LSL 0,
   .logicalShift .W64 .ORR (r 22) .xzr (r 3) .LSL 0,
   .logicalShift .W64 .ORR (r 23) .xzr (r 4) .LSL 0,
   .ldr .W64 .X64 false (r 24) (.Offset (r 19) 32), .moveWide .W64 .MOVZ (r 0) 6 0,
   .moveWide .W64 .MOVZ (r 9) 32 0, .addSubImm .W64 .SUBS .xzr (r 24) 0 false, .bCond .EQ 40,
   .moveWide .W64 .MOVZ (r 9) 24 0, .addSubImm .W64 .SUBS .xzr (r 24) 1 false, .bCond .EQ 28,
   .addSubImm .W64 .SUBS .xzr (r 24) 2 false, .bCond .NE 504,
   .ldr .W64 .X64 false (r 9) (.Offset (r 19) 216), .addSubImm .W64 .SUBS .xzr (r 9) 300 false,
   .bCond .HI 492, .addSubImm .W64 .ADD (r 9) (r 9) 131 false,
   .addSubImm .W64 .ADD (r 25) (r 9) 39 false,
   .logicalShift .W64 .ORR (r 26) .xzr (r 25) .LSL 0,
   .addSubImm .W64 .SUBS .xzr (r 24) 1 false, .bCond .EQ 16,
   .ldr .W64 .X64 false (r 9) (.Offset (r 22) 16), .addSubImm .W64 .ADD (r 9) (r 9) 16 false,
   .addSubShift .W64 .ADD (r 26) (r 26) (r 9) .LSL 0, .moveWide .W64 .MOVZ (r 0) 6 0,
   .addSubImm .W64 .SUBS .xzr (r 26) 1280 false, .bCond .HI 448,
   .moveWide .W64 .MOVZ (r 0) 1 0, .ldr .W64 .X64 false (r 9) (.Offset (r 23) 0),
   .addSubImm .W64 .SUBS (r 9) (r 9) 24 false, .bCond .CC 432,
   .addSubShift .W64 .SUBS .xzr (r 9) (r 26) .LSL 0, .bCond .CC 424,
   .addSubImm .W64 .ADD (r 27) (r 19) 552 false,
   .logicalShift .W64 .ORR (r 0) .xzr (r 27) .LSL 0, .addSubImm .W64 .ADD (r 1) (r 19) 0 false,
   .moveWide .W64 .MOVZ (r 2) 16 0, .bl (p.copy - (base + 188)), .adr false (r 1) 432,
   .moveWide .W64 .MOVZ (r 2) 6 0, .bl (p.copy - (base + 200)), .moveWide .W32 .MOVZ (r 9) 0 0,
   .str .B8 (r 9) (.PostIndex .x0 1), .moveWide .W32 .MOVZ (r 9) 1 0,
   .str .B8 (r 9) (.PostIndex .x0 1), .str .B8 (r 24) (.PostIndex .x0 1),
   .addSubImm .W64 .ADD (r 1) (r 19) 16 false, .moveWide .W64 .MOVZ (r 2) 12 0,
   .bl (p.copy - (base + 232)), .addSubImm .W64 .SUB (r 9) (r 25) 39 false,
   .bitfield .W64 .UBFM (r 10) (r 9) 8 63, .str .B8 (r 10) (.PostIndex .x0 1),
   .str .B8 (r 9) (.PostIndex .x0 1), .addSubImm .W64 .SUBS .xzr (r 24) 1 false, .bCond .EQ 88,
   .addSubImm .W64 .ADD (r 1) (r 19) 40 false, .moveWide .W64 .MOVZ (r 2) 32 0,
   .bl (p.copy - (base + 268)), .addSubImm .W64 .SUBS .xzr (r 24) 2 false, .bCond .NE 92,
   .moveWide .W32 .MOVZ (r 9) 64 0, .str .B8 (r 9) (.PostIndex .x0 1),
   .moveWide .W32 .MOVZ (r 9) 33 0, .str .B8 (r 9) (.PostIndex .x0 1),
   .addSubImm .W64 .ADD (r 1) (r 19) 96 false, .moveWide .W64 .MOVZ (r 2) 64 0,
   .bl (p.copy - (base + 304)), .addSubImm .W64 .ADD (r 1) (r 19) 160 false,
   .moveWide .W64 .MOVZ (r 2) 33 0, .bl (p.copy - (base + 316)),
   .ldr .W64 .X64 false (r 1) (.Offset (r 19) 208),
   .addSubShift .W64 .ADD (r 1) (r 19) (r 1) .LSL 0,
   .addSubImm .W64 .ADD (r 1) (r 1) 200 false, .ldr .W64 .X64 false (r 2) (.Offset (r 19) 216),
   .bl (p.copy - (base + 336)), .b 28, .addSubImm .W64 .ADD (r 1) (r 19) 72 false,
   .moveWide .W64 .MOVZ (r 2) 16 0, .bl (p.copy - (base + 352)),
   .ldr .W64 .X64 false (r 1) (.Offset (r 19) 88), .moveWide .W64 .MOVZ (r 2) 8 0,
   .bl (p.storeBE - (base + 364)), .str .X64 (r 25) (.Offset (r 19) 544),
   .moveWide .W64 .MOVZ (r 9) 536 0, .str .X64 (r 9) (.Offset (r 19) 528),
   .moveWide .W64 .MOVZ (r 9) 24 0, .str .X64 (r 9) (.Offset (r 19) 536),
   .addSubImm .W64 .SUB (r 9) (r 25) 16 false, .str .X64 (r 9) (.Offset .sp 16),
   .moveWide .W64 .MOVZ (r 17) 520 0, .str .X64 (r 17) (.Offset .sp 0),
   .moveWide .W64 .MOVZ (r 17) 24 0, .str .X64 (r 17) (.Offset .sp 8),
   .str .X64 .xzr (.Offset .sp 536), .moveWide .W64 .MOVZ (r 17) 520 0,
   .str .X64 (r 17) (.Offset .sp 520), .moveWide .W64 .MOVZ (r 17) 24 0,
   .str .X64 (r 17) (.Offset .sp 528), .addSubImm .W64 .ADD (r 0) .sp 24 false,
   .addSubImm .W64 .ADD (r 1) (r 19) 568 false, .addSubImm .W64 .SUB (r 2) (r 25) 16 false,
   .bl (p.copy - (base + 444)), .logicalShift .W64 .ORR (r 0) .xzr (r 20) .LSL 0,
   .addSubImm .W64 .ADD (r 1) (r 19) 0 false, .addSubImm .W64 .ADD (r 2) .sp 0 false,
   .addSubImm .W64 .ADD (r 3) .sp 520 false, .bl (p.ctr - (base + 464)),
   .moveWide .W64 .MOVZ (r 9) 24 0, .str .X64 (r 9) (.Offset (r 23) 8),
   .str .X64 (r 26) (.Offset (r 23) 16), .addSubImm .W64 .ADD (r 0) (r 23) 24 false,
   .addSubImm .W64 .ADD (r 1) (r 19) 0 false, .moveWide .W64 .MOVZ (r 2) 16 0,
   .bl (p.copy - (base + 492)), .addSubImm .W64 .ADD (r 1) .sp 544 false,
   .addSubImm .W64 .SUB (r 2) (r 25) 16 false, .bl (p.copy - (base + 504)),
   .logicalShift .W64 .ORR (r 27) .xzr (r 0) .LSL 0, .addSubImm .W64 .SUBS .xzr (r 24) 1 false,
   .bCond .EQ 72, .addSubImm .W64 .ADD (r 9) .sp 1040 false, .str .X64 .xzr (.Offset (r 9) 16),
   .moveWide .W64 .MOVZ (r 17) 1304 0, .str .X64 (r 17) (.Offset (r 9) 0),
   .moveWide .W64 .MOVZ (r 17) 24 0, .str .X64 (r 17) (.Offset (r 9) 8),
   .logicalShift .W64 .ORR (r 0) .xzr (r 21) .LSL 0,
   .addSubImm .W64 .ADD (r 1) (r 19) 16 false,
   .logicalShift .W64 .ORR (r 2) .xzr (r 22) .LSL 0,
   .addSubImm .W64 .ADD (r 3) (r 19) 528 false, .addSubImm .W64 .ADD (r 4) .sp 1040 false,
   .bl (p.gcm - (base + 564)), .logicalShift .W64 .ORR (r 0) .xzr (r 27) .LSL 0,
   .addSubImm .W64 .ADD (r 1) .sp 1064 false, .addSubImm .W64 .ADD (r 9) .sp 1040 false,
   .ldr .W64 .X64 false (r 2) (.Offset (r 9) 16), .bl (p.copy - (base + 584)),
   .moveWide .W64 .MOVZ (r 0) 0 0, .addSubImm .W64 .ADD .sp .sp 2352 false,
   .ldp .W64 false (r 27) (r 28) (.Offset .sp 80),
   .ldp .W64 false (r 25) (r 26) (.Offset .sp 64),
   .ldp .W64 false (r 23) (r 24) (.Offset .sp 48),
   .ldp .W64 false (r 21) (r 22) (.Offset .sp 32),
   .ldp .W64 false (r 19) (r 20) (.Offset .sp 16),
   .ldp .W64 false (r 29) .lr (.PostIndex .sp 96), .ret .lr]

def sitePC (base : Addr) (i : Site) : Addr := base + BitVec.ofNat 64 (4*i.val)

def ImageLoaded (base : Addr) (calls : CallWords) (m : Memory) : Prop :=
  ∀ i : Site, let pc := sitePC base i
    pc.toNat%4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = (words calls)[i.val]!

theorem decode_image {base : Addr} {p : Children} {calls : CallWords}
    (h : Relocations base p calls) :
    (words calls).map decode = (instructions base p).map some := by
  simp only [words, instructions, List.map_cons, List.map_nil,
    h.copyIv, h.copyProtocol, h.copyNonce, h.copySource, h.copySignature,
    h.copyKey, h.copyRecord, h.copyIdNonce, h.storeSequence, h.copyMask,
    h.ctr, h.copyIvOut, h.copyMasked, h.gcm, h.copySealed]
  rfl

theorem fetch_image {base : Addr} {p : Children} {calls : CallWords} {m : Memory}
    (h : Relocations base p calls) (loaded : ImageLoaded base calls m) (i : Site) :
    (program base calls).fetchMem m (sitePC base i) = some (instructions base p)[i.val]! := by
  have n : i.val < (words calls).length := i.isLt
  have k : i.val < (instructions base p).length := i.isLt
  have eq := congrArg (fun l => l[i.val]?) (decode_image h)
  simp only [List.getElem?_map, List.getElem?_eq_getElem n, List.getElem?_eq_getElem k,
    Option.map_some, Option.some.injEq] at eq
  obtain ⟨aligned, executable, word⟩ := loaded i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word,
    getElem!_pos (words calls) i.val n, getElem!_pos (instructions base p) i.val k] using eq

end Discv5.PacketEncode.ARM64
