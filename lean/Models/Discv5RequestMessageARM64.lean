import Models.Discv5RequestMessageARM64Image
import Models.Discv5MsgFinishARM64
import Models.Discv5StoreBEARM64
import Models.Discv5RLPUIntARM64
import Reference.Discv5RequestMessage

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline

abbrev g (n : BitVec 5) : Reg := .gpr n

def instructions : List Instr :=
  [.stp .W64 (g 29) .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD (g 29) .sp 0 false,
   .stp .W64 (g 19) (g 20) (.Offset .sp 16),
   .stp .W64 (g 21) (g 22) (.Offset .sp 32),
   .stp .W64 (g 23) (g 24) (.Offset .sp 48),
   .stp .W64 (g 25) (g 26) (.Offset .sp 64),
   .stp .W64 (g 27) (g 28) (.Offset .sp 80),
   .logicalShift .W64 .ORR (g 28) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR (g 19) .xzr .x1 .LSL 0,
   .moveWide .W64 .MOVZ (g 20) 11016 0,
   .addSubShift .W64 .ADD (g 20) (g 28) (g 20) .LSL 0,
   .moveWide .W32 .MOVZ (g 9) 136 0,
   .str .B8 (g 9) (.PostIndex (g 20) 1),
   .logicalShift .W64 .ORR .x0 .xzr (g 20) .LSL 0,
   .ldr .W64 .X64 false .x1 (.Offset (g 19) 104),
   .moveWide .W64 .MOVZ .x2 8 0,
   .bl (-10576),
   .addSubImm .W64 .ADD (g 20) (g 20) 8 false,
   .ldr .W32 .B8 false (g 9) (.Offset (g 19) 125),
   .addSubImm .W32 .SUBS .xzr (g 9) 1 false,
   .bCond .NE 32,
   .logicalShift .W64 .ORR .x0 .xzr (g 20) .LSL 0,
   .ldr .W64 .X64 false (g 9) (.Offset (g 28) 8),
   .ldr .W64 .X64 false .x1 (.Offset (g 9) 104),
   .bl (-10368),
   .logicalShift .W64 .ORR .x2 .xzr .x0 .LSL 0,
   .moveWide .W64 .MOVZ .x1 1 0,
   .b 80,
   .logicalShift .W64 .ORR (g 21) .xzr (g 20) .LSL 0,
   .addSubImm .W64 .ADD (g 20) (g 20) 1 false,
   .moveWide .W64 .MOVZ (g 22) 0 0,
   .ldr .W32 .B8 false (g 9) (.Offset (g 19) 136),
   .addSubShift .W64 .SUBS .xzr (g 22) (g 9) .LSL 0,
   .bCond .CS 32,
   .addSubImm .W64 .ADD (g 9) (g 19) 140 false,
   .ldr .W32 .H16 false .x1 (.RegOffset (g 9) (g 22) .UXTX 1),
   .logicalShift .W64 .ORR .x0 .xzr (g 20) .LSL 0,
   .bl (-10420),
   .logicalShift .W64 .ORR (g 20) .xzr .x0 .LSL 0,
   .addSubImm .W64 .ADD (g 22) (g 22) 1 false,
   .b (-36),
   .addSubShift .W64 .SUB (g 9) (g 20) (g 21) .LSL 0,
   .addSubImm .W64 .SUB (g 9) (g 9) 1 false,
   .addSubImm .W64 .ADD (g 9) (g 9) 192 false,
   .str .B8 (g 9) (.Offset (g 21) 0),
   .logicalShift .W64 .ORR .x2 .xzr (g 20) .LSL 0,
   .moveWide .W64 .MOVZ .x1 3 0,
   .logicalShift .W64 .ORR .x0 .xzr (g 28) .LSL 0,
   .bl (-1600),
   .ldp .W64 false (g 27) (g 28) (.Offset .sp 80),
   .ldp .W64 false (g 25) (g 26) (.Offset .sp 64),
   .ldp .W64 false (g 23) (g 24) (.Offset .sp 48),
   .ldp .W64 false (g 21) (g 22) (.Offset .sp 32),
   .ldp .W64 false (g 19) (g 20) (.Offset .sp 16),
   .ldp .W64 false (g 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 56

def sitePC (base : Address) (index : Site) : Address :=
  base + BitVec.ofNat 64 (4 * index.val)

def storeTarget (base : Address) : Address := base - 0x2910#64
def uintTarget (base : Address) : Address := base - 0x2820#64
def finishTarget (base : Address) : Address := base - 0x580#64

def program (base : Address) : Program := Program.ofWords base Image.arm64

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let p := sitePC base i
    p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ m.read32 p = Image.arm64[i.val]!

def scratch (s : State) : Address := s.readReg64 .x0
def request (s : State) : Address := s.readReg64 .x1
def requestIdValue (s : State) : Address := s.mem.read64 (request s + 104#64)
def requestType (s : State) : BitVec 8 := s.mem.read8 (request s + 125#64)
def context (s : State) : Address := s.mem.read64 (scratch s + 8#64)
def sequence (s : State) : Address := s.mem.read64 (context s + 104#64)
def distanceCount (s : State) : Nat := (s.mem.read8 (request s + 136#64)).toNat
def distances (s : State) : List (BitVec 16) :=
  (List.range (distanceCount s)).map (fun i => s.mem.read16 (request s + BitVec.ofNat 64 (140 + 2 * i)))

def callerCode (s : State) : Region := ⟨s.pc, Image.arm64.length * 4⟩
def storeCode (s : State) : Region := ⟨storeTarget s.pc, 28⟩
def uintCode (s : State) : Region := ⟨uintTarget s.pc, RLPUInt.ARM64.words.length * 4⟩
def finishCode (s : State) : Region := ⟨finishTarget s.pc, MsgFinish.Image.arm64.length * 4⟩
def headerCode (s : State) : Region := ⟨MsgFinish.ARM64.headerTarget (finishTarget s.pc), 76⟩
def copyCode (s : State) : Region := ⟨MsgFinish.ARM64.copyTarget (finishTarget s.pc), 48⟩
def code (s : State) : List Region :=
  [callerCode s, storeCode s, uintCode s, finishCode s, headerCode s, copyCode s]

def stack (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def nested (s : State) : Region := ⟨s.sp - 192#64, 96⟩
def returnPC (s : State) : Address := s.readReg64 .lr
def source (s : State) : Address := scratch s + BitVec.ofNat 64 MsgFinish.payloadOffset
def destination (s : State) : Address := scratch s + BitVec.ofNat 64 MsgFinish.messageOffset
def temporary (s : State) : Region := ⟨source s, 37⟩
def output (s : State) : Region := ⟨destination s, 1304⟩
def requestLoan (s : State) : Region := ⟨request s, 146⟩
def stateLoan (s : State) : Region := ⟨scratch s + 8#64, 8⟩
def sequenceLoan (s : State) : Region := ⟨context s + 104#64, 8⟩

/-- Output, temporary storage and each frame are independent ordinary RAM loans.
The public sequence and request data stay readable alongside the loaded call tree. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  storeImage : StoreBE.ARM64.HasImage (storeTarget s.pc) s.mem
  uintImage : RLPUInt.ARM64.ImageLoaded (uintTarget s.pc) s.mem
  finishImage : MsgFinish.ARM64.ImageLoaded (finishTarget s.pc) s.mem
  headerImage : RLPHeader.ARM64.ImageLoaded (MsgFinish.ARM64.headerTarget (finishTarget s.pc)) s.mem
  copyImage : Copy.ARM64.ImageLoaded (MsgFinish.ARM64.copyTarget (finishTarget s.pc)) s.mem
  callerValid : (callerCode s).Valid
  calleesBelow : 0x2a00 ≤ s.pc.toNat
  stackLower : 192 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  nestedRead : ∀ i < 96, s.mem.canRead ((nested s).base + BitVec.ofNat 64 i) 1 = true
  nestedWrite : s.mem.canWrite (nested s).base 96 = true
  scratchValid : (scratch s).toNat + MsgFinish.payloadOffset + 37 < 2^64
  requestValid : (requestLoan s).Valid
  stateValid : (stateLoan s).Valid
  sequenceValid : (sequenceLoan s).Valid
  requestRead : s.mem.canRead (requestLoan s).base (requestLoan s).size = true
  stateRead : s.mem.canRead (stateLoan s).base 8 = true
  sequenceRead : s.mem.canRead (sequenceLoan s).base 8 = true
  outputWrite : s.mem.canWrite (output s).base (output s).size = true
  temporaryWrite : s.mem.canWrite (temporary s).base (temporary s).size = true
  temporaryRead : s.mem.canRead (temporary s).base (temporary s).size = true
  distanceFits : requestType s ≠ 1#8 → distanceCount s ≤ 3
  separateStack : ∀ loan ∈ code s ++ [requestLoan s, stateLoan s, sequenceLoan s, output s, temporary s, nested s],
    loan.Disjoint (stack s)
  separateNested : ∀ loan ∈ code s ++ [requestLoan s, stateLoan s, sequenceLoan s, output s, temporary s],
    loan.Disjoint (nested s)
  outputSeparate : ∀ loan ∈ code s ++ [requestLoan s, stateLoan s, sequenceLoan s, temporary s],
    loan.Disjoint (output s)
  temporarySeparate : ∀ loan ∈ code s ++ [requestLoan s, stateLoan s, sequenceLoan s],
    loan.Disjoint (temporary s)
  returnOutside : ∀ loan ∈ code s, ¬loan.Contains (returnPC s)
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true

abbrev Access := Discv5.Bucket.ARM64.Access
abbrev observe := MsgFinish.ARM64.observe

/-- Each retirement reads concrete loaded instruction bytes. Callee instructions
use the same pinned ARM64 fetch and execution semantics as the caller. -/
inductive Replay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {i : Instr} {trace : List Access} :
      s.status = .Running → s.pc ≠ stop →
      (program base).fetchMem s.mem s.pc = some i →
      Replay base stop ((program base).evalInst i s) trace t →
      Replay base stop s (observe s i :: trace) t

end Discv5.RequestMessage.ARM64
