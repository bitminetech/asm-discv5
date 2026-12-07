import Models.Discv5BucketARM64
import Reference.Discv5LookupDistances

namespace Discv5.LookupDistances.ARM64

open Arm64 Discv5.Baseline

def words : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9,
   0xa90573fb, 0x97fff451, 0xaa0003f3, 0xaa0003f4, 0xd2800035, 0xd2800036,
   0xf1000ebf, 0x54000242, 0x8b160269, 0xf104013f, 0x540000a8, 0xd37ceeaa,
   0x9aca2129, 0xaa090294, 0x910006b5, 0xf1000ebf, 0x54000122, 0xeb160269,
   0x540000ad, 0xd37ceeaa, 0x9aca2129, 0xaa090294, 0x910006b5, 0x910006d6,
   0x17ffffee, 0xaa1403e0, 0xaa1503e1, 0xa94573fb, 0xa9446bf9, 0xa94363f7,
   0xa9425bf5, 0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

def instructions : List Instr :=
  [.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD (.gpr 29) .sp 0 false,
   .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .bl (-11964),
   .logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR (.gpr 20) .xzr .x0 .LSL 0,
   .moveWide .W64 .MOVZ (.gpr 21) 1 0,
   .moveWide .W64 .MOVZ (.gpr 22) 1 0,
   .addSubImm .W64 .SUBS .xzr (.gpr 21) 3 false,
   .bCond .CS 72,
   .addSubShift .W64 .ADD (.gpr 9) (.gpr 19) (.gpr 22) .LSL 0,
   .addSubImm .W64 .SUBS .xzr (.gpr 9) 256 false,
   .bCond .HI 20,
   .bitfield .W64 .UBFM (.gpr 10) (.gpr 21) 60 59,
   .dataProc2 .W64 .LSLV (.gpr 9) (.gpr 9) (.gpr 10),
   .logicalShift .W64 .ORR (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0,
   .addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 1 false,
   .addSubImm .W64 .SUBS .xzr (.gpr 21) 3 false,
   .bCond .CS 36,
   .addSubShift .W64 .SUBS (.gpr 9) (.gpr 19) (.gpr 22) .LSL 0,
   .bCond .LE 20,
   .bitfield .W64 .UBFM (.gpr 10) (.gpr 21) 60 59,
   .dataProc2 .W64 .LSLV (.gpr 9) (.gpr 9) (.gpr 10),
   .logicalShift .W64 .ORR (.gpr 20) (.gpr 20) (.gpr 9) .LSL 0,
   .addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 1 false,
   .addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 1 false,
   .b (-72),
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 20) .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr (.gpr 21) .LSL 0,
   .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96),
   .ret .lr]

def program (base : Address) : Program := Program.ofWords base words
def calleeAddress (base : Address) : Address := base - 11936
def resume (base : Address) : Address := base + 32
def callerCode (s : State) : Region := ⟨s.pc, 160⟩
def calleeCode (s : State) : Region := ⟨calleeAddress s.pc, 64⟩
abbrev stack (s : State) : Region := Discv5.Bucket.ARM64.stack s
def targetId (s : State) : Region := ⟨s.readReg64 .x0, 32⟩
def remoteId (s : State) : Region := ⟨s.readReg64 .x1, 32⟩
abbrev continuation (s : State) : Address := Discv5.Bucket.ARM64.continuation s

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ index : Fin 40,
    let address := base + BitVec.ofNat 64 (4 * index.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧ memory.read32 address = words[index.val]!

/-- The two ID loans may overlap. The private spill frame is separate from the
IDs, the two executable images, and the return instruction. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  calleeImage : Discv5.LogDistance.ARM64.ImageLoaded (calleeAddress s.pc) s.mem
  callerCodeValid : (callerCode s).Valid
  calleeCodeValid : (calleeCode s).Valid
  calleeBelow : 11936 ≤ s.pc.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackLower : 96 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  targetIdValid : (targetId s).Valid
  remoteIdValid : (remoteId s).Valid
  targetIdRead : ∀ i < 4, s.mem.canRead ((targetId s).base + BitVec.ofNat 64 (8 * i)) 8 = true
  remoteIdRead : ∀ i < 4, s.mem.canRead ((remoteId s).base + BitVec.ofNat 64 (8 * i)) 8 = true
  stackSeparate : ∀ a, (stack s).Contains a → ¬(callerCode s).Contains a ∧
    ¬(calleeCode s).Contains a ∧ ¬(targetId s).Contains a ∧ ¬(remoteId s).Contains a
  continuationAligned : (continuation s).toNat % 4 = 0
  continuationExec : s.mem.canExec (continuation s) 4 = true
  continuationOutsideStack : ∀ i < 4, ¬(stack s).Contains (continuation s + BitVec.ofNat 64 i)
  continuationSeparate : ¬(callerCode s).Contains (continuation s) ∧
    ¬(calleeCode s).Contains (continuation s)

abbrev Access := Discv5.Bucket.ARM64.Access
abbrev observe := Discv5.Bucket.ARM64.observe
abbrev logAccess := Discv5.Bucket.ARM64.logAccess

/-- This retirement relation fetches from live RAM. Both callers use the same
empty external-symbol table and the standard architecture instruction semantics. -/
abbrev Replay := Discv5.Bucket.ARM64.Replay

end Discv5.LookupDistances.ARM64
