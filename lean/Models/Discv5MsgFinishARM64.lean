import Models.Discv5BucketARM64
import Models.Discv5RLPHeaderARM64
import Models.Discv5CopyARM64
import Models.Discv5MsgFinishImage
import Reference.Discv5MsgFinish

namespace Discv5.MsgFinish.ARM64

open Arm64 Discv5.Baseline

def instructions : List Instr :=
  [.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD (.gpr 29) .sp 0 false,
   .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .logicalShift .W64 .ORR (.gpr 28) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR (.gpr 19) .xzr .x1 .LSL 0,
   .moveWide .W64 .MOVZ (.gpr 9) 11016 0,
   .addSubShift .W64 .ADD (.gpr 9) (.gpr 28) (.gpr 9) .LSL 0,
   .addSubShift .W64 .SUB (.gpr 20) .x2 (.gpr 9) .LSL 0,
   .moveWide .W64 .MOVZ (.gpr 21) 5472 0,
   .addSubShift .W64 .ADD (.gpr 21) (.gpr 28) (.gpr 21) .LSL 0,
   .str .X64 .xzr (.Offset (.gpr 21) 16),
   .moveWide .W64 .MOVZ (.gpr 17) 1304 0,
   .str .X64 (.gpr 17) (.Offset (.gpr 21) 0),
   .moveWide .W64 .MOVZ (.gpr 17) 24 0,
   .str .X64 (.gpr 17) (.Offset (.gpr 21) 8),
   .addSubImm .W64 .ADD .x0 (.gpr 21) 24 false,
   .str .B8 (.gpr 19) (.PostIndex .x0 1),
   .logicalShift .W64 .ORR .x1 .xzr (.gpr 20) .LSL 0,
   .moveWide .W64 .MOVZ .x2 192 0,
   .bl (-9164),
   .moveWide .W64 .MOVZ .x1 11016 0,
   .addSubShift .W64 .ADD .x1 (.gpr 28) .x1 .LSL 0,
   .logicalShift .W64 .ORR .x2 .xzr (.gpr 20) .LSL 0,
   .bl (-9452),
   .addSubImm .W64 .ADD (.gpr 9) (.gpr 21) 24 false,
   .addSubShift .W64 .SUB (.gpr 9) .x0 (.gpr 9) .LSL 0,
   .str .X64 (.gpr 9) (.Offset (.gpr 21) 16),
   .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 38

def sitePC (base : Address) (i : Site) : Address :=
  base + BitVec.ofNat 64 (4 * i.val)

def headerTarget (base : Address) : Address := base - 0x2370#64
def copyTarget (base : Address) : Address := base - 0x2480#64

def program (base : Address) : Program := Program.ofWords base Image.arm64

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let p := sitePC base i
    p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ m.read32 p = Image.arm64[i.val]!

def callerCode (s : State) : Region := ⟨s.pc, Image.arm64.length * 4⟩
def headerCode (s : State) : Region := ⟨headerTarget s.pc, 76⟩
def copyCode (s : State) : Region := ⟨copyTarget s.pc, 48⟩
def code (s : State) : List Region := [callerCode s, headerCode s, copyCode s]

def stack (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def returnPC (s : State) : Address := s.readReg64 .lr
def scratch (s : State) : Address := s.readReg64 .x0
def kind (s : State) : Address := s.readReg64 .x1
def source (s : State) : Address := scratch s + BitVec.ofNat 64 payloadOffset
def destination (s : State) : Address := scratch s + BitVec.ofNat 64 messageOffset
def length (s : State) : Address := s.readReg64 .x2 - source s
def input (s : State) : Region := ⟨source s, (length s).toNat⟩
def output (s : State) : Region :=
  ⟨destination s, fixedSize + 1 + (header (length s)).length + (length s).toNat⟩
def readPayload (s : State) : List (BitVec 8) :=
  Copy.ARM64.readBytes s.mem (source s) (length s).toNat
def encoded (s : State) : List (BitVec 8) := reference (kind s) (readPayload s)

/-- The payload and text remain stable until return. The caller owns the entire
message and stack write spans, using ordinary RAM with no writable alias of a
stable loan. The whole encoded message must fit its ByteList. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  headerImage : RLPHeader.ARM64.ImageLoaded (headerTarget s.pc) s.mem
  copyImage : Copy.ARM64.ImageLoaded (copyTarget s.pc) s.mem
  callerValid : (callerCode s).Valid
  calleesBelow : 0x2480 ≤ s.pc.toNat
  stackLower : 96 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  inputBound : (scratch s).toNat + payloadOffset + (length s).toNat < 2^64
  lengthFits : fits (length s).toNat
  inputRead : ∀ i < (input s).size, s.mem.canRead ((input s).base + BitVec.ofNat 64 i) 1 = true
  outputWrite : s.mem.canWrite (output s).base (output s).size = true
  separateStack : ∀ loan ∈ code s ++ [input s, output s], loan.Disjoint (stack s)
  outputCode : ∀ loan ∈ code s, loan.Disjoint (output s)
  returnOutside : ∀ loan ∈ code s, ¬loan.Contains (returnPC s)
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true

abbrev Access := Discv5.Bucket.ARM64.Access

def observe (s : State) (i : Instr) : Access :=
  match i with
  | .ldr _ width _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, width.bytes), none⟩
  | .str width _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, width.bytes)⟩
  | _ => Discv5.Bucket.ARM64.observe s i

inductive Replay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {i : Instr} {trace : List Access} :
      s.status = .Running → s.pc ≠ stop →
      (program base).fetchMem s.mem s.pc = some i →
      Replay base stop ((program base).evalInst i s) trace t →
      Replay base stop s (observe s i :: trace) t

end Discv5.MsgFinish.ARM64
