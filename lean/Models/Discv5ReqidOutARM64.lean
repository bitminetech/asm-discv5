import Models.Discv5BucketARM64
import Models.Discv5RLPBytesARM64
import Models.Discv5ReqidOutImage
import Reference.Discv5ReqidOut

namespace Discv5.ReqidOut.ARM64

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
   .moveWide .W64 .MOVZ .x0 0x2b08 0,
   .addSubShift .W64 .ADD .x0 (.gpr 28) .x0 .LSL 0,
   .addSubImm .W64 .ADD .x1 (.gpr 28) 0x40 false,
   .ldr .W64 .X64 false .x2 (.Offset (.gpr 28) 0x48),
   .bl (-13120),
   .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 20

def sitePC (base : Address) (i : Site) : Address :=
  base + BitVec.ofNat 64 (4 * i.val)

def target (base : Address) : Address := base - 0x3310#64

def program (base : Address) : Program := Program.ofWords base Image.arm64

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let p := sitePC base i
    p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ m.read32 p = Image.arm64[i.val]!

def callerCode (s : State) : Region := ⟨s.pc, 80⟩
def calleeCode (s : State) : Region := ⟨target s.pc, 128⟩
def stack (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def returnPC (s : State) : Address := s.readReg64 .lr
def scratch (s : State) : Address := s.readReg64 .x0
def source (s : State) : Address := scratch s + BitVec.ofNat 64 sourceOffset
def destination (s : State) : Address := scratch s + BitVec.ofNat 64 destinationOffset
def lengthAddress (s : State) : Address := scratch s + BitVec.ofNat 64 lengthOffset
def length (s : State) : BitVec 64 := s.mem.read64 (lengthAddress s)
def identifier (s : State) : List (BitVec 8) := RLPBytes.ARM64.readBytes s.mem (source s) (length s).toNat
def encoded (s : State) : List (BitVec 8) := reference (identifier s)
def input (s : State) : Region := ⟨source s, (length s).toNat⟩
def lengthLoan (s : State) : Region := ⟨lengthAddress s, 8⟩
def output (s : State) : Region := ⟨destination s, (encoded s).length⟩

/-- The parsed context owns the received identifier and its length. Its identifier has
at most eight bytes, and the output scratch span and stack frame are exclusive.
Executable mappings and the borrowed identifier and length remain stable through return. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  calleeImage : RLPBytes.ARM64.ImageLoaded (target s.pc) s.mem
  callerValid : (callerCode s).Valid
  calleeBelow : 0x3310 ≤ s.pc.toNat
  stackLower : 96 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  scratchValid : (scratch s).toNat + destinationOffset + (encoded s).length < 2^64
  lengthBound : (length s).toNat ≤ requestIdCapacity
  lengthRead : s.mem.canRead (lengthAddress s) 8 = true
  inputRead : ∀ i < (input s).size, s.mem.canRead ((input s).base + BitVec.ofNat 64 i) 1 = true
  outputWrite : ∀ i < (output s).size, s.mem.canWrite ((output s).base + BitVec.ofNat 64 i) 1 = true
  separateStack : ∀ loan ∈ [callerCode s, calleeCode s, input s, lengthLoan s, output s],
    loan.Disjoint (stack s)
  outputCode : ∀ code ∈ [callerCode s, calleeCode s], code.Disjoint (output s)
  returnOutside : ∀ code ∈ [callerCode s, calleeCode s], ¬code.Contains (returnPC s)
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

end Discv5.ReqidOut.ARM64
