import Models.Discv5BucketARM64
import Models.Discv5ByteEqualARM64
import Models.Discv5SessionFindImage
import Reference.Discv5SessionFind
import Proofs.Baseline

namespace Discv5.SessionFind.ARM64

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
   .logicalShift .W64 .ORR (.gpr 20) .xzr .x2 .LSL 0,
   .ldr .W64 .X64 false (.gpr 21) (.Offset (.gpr 28) 8),
   .moveWide .W64 .MOVZ (.gpr 9) 0xdb0 0,
   .moveWide .W64 .MOVK (.gpr 9) 3 16,
   .moveWide .W64 .MOVK (.gpr 9) 0 32,
   .moveWide .W64 .MOVK (.gpr 9) 0 48,
   .addSubShift .W64 .ADD (.gpr 21) (.gpr 21) (.gpr 9) .LSL 0,
   .moveWide .W64 .MOVZ (.gpr 22) 256 0,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 21) 64),
   .cbz .W64 false (.gpr 9) 52,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 21) .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr (.gpr 19) .LSL 0,
   .moveWide .W64 .MOVZ .x2 32 0,
   .bl (-6776),
   .cbz .W64 false .x0 32,
   .addSubImm .W64 .ADD .x0 (.gpr 21) 32 false,
   .logicalShift .W64 .ORR .x1 .xzr (.gpr 20) .LSL 0,
   .moveWide .W64 .MOVZ .x2 32 0,
   .bl (-6796),
   .cbz .W64 false .x0 12,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 21) .LSL 0,
   .b 20,
   .addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 112 false,
   .addSubImm .W64 .SUBS (.gpr 22) (.gpr 22) 1 false,
   .bCond .NE (-64),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 42

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 (4 * i.val)
def target (base : Address) : Address := base - 6688#64
def compareSite (ep : Bool) : Site := if ep then 27 else 22
def afterCompare (ep : Bool) : Site := if ep then 28 else 23
def resume (base : Address) (ep : Bool) : Address := sitePC base (afterCompare ep)
def displacement (ep : Bool) : Address := if ep then -6796#64 else -6776#64

def fieldOffset (ep : Bool) : Address := if ep then 32#64 else 0#64

def program (base : Address) : Program := Program.ofWords base Image.arm64

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let p := sitePC base i
    p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ m.read32 p = Image.arm64[i.val]!

def callerCode (s : State) : Region := ⟨s.pc, 168⟩
def calleeCode (s : State) : Region := ⟨target s.pc, 44⟩
def stack (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def returnPC (s : State) : Address := s.readReg64 .lr
def context (s : State) : Address := s.readReg64 .x0 + 8#64
def needle (s : State) : Address := s.readReg64 .x1
def endpoint (s : State) : Address := s.readReg64 .x2
def peer (s : State) (ep : Bool) : Address := if ep then endpoint s else needle s
def table (s : State) : Address := s.mem.read64 (context s) + BitVec.ofNat 64 sessionsOffset
def slotAddress (base : Address) (index : Nat) : Address :=
  base + BitVec.ofNat 64 (index * slotSize)
def occupied (m : Memory) (p : Address) : Bool :=
  m.read64 (p + BitVec.ofNat 64 stateOffset) != 0#64
def readSlot (m : Memory) (p : Address) : Slot :=
  ⟨m.read64 (p + BitVec.ofNat 64 stateOffset),
    (fun i => m.read8 (p + BitVec.ofNat 64 identifierOffset + BitVec.ofNat 64 i)),
    fun i => m.read8 (p + BitVec.ofNat 64 endpointOffset + BitVec.ofNat 64 i)⟩
def request (s : State) : Nat → BitVec 8 := fun i => s.mem.read8 (needle s + BitVec.ofNat 64 i)
def endpointBytes (s : State) (i : Nat) : BitVec 8 := s.mem.read8 (endpoint s + BitVec.ofNat 64 i)
def inputBytes (s : State) (ep : Bool) : Nat → BitVec 8 := if ep then endpointBytes s else request s
def slotData (s : State) (index : Nat) : Slot := readSlot s.mem (slotAddress (table s) index)

abbrev Access := Discv5.Bucket.ARM64.Access

def observe (s : State) (i : Instr) : Access :=
  match i with
  | .ldr .W32 .B8 false _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 1), none⟩
  | _ => Discv5.Bucket.ARM64.observe s i

inductive Replay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {i : Instr} {trace : List Access} :
      s.status = .Running → s.pc ≠ stop →
      (program base).fetchMem s.mem s.pc = some i →
      Replay base stop ((program base).evalInst i s) trace t →
      Replay base stop s (observe s i :: trace) t

def contextLoan (s : State) : Region := ⟨context s, 8⟩
def needleLoan (s : State) : Region := ⟨needle s, 32⟩
def endpointLoan (s : State) : Region := ⟨endpoint s, 32⟩
def tableLoan (s : State) : Region := ⟨table s, slotCount * slotSize⟩

/-- The caller grants read-only access to the context word, identifier and occupied
node slots. The stack frame is exclusive. Code, data and stack extents
are stable under updates to independent ordinary memory. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  calleeImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (target s.pc) s.mem
  callerValid : (callerCode s).Valid
  calleeValid : (calleeCode s).Valid
  calleeBelow : 6688 ≤ s.pc.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackLower : 96 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  contextValid : (s.readReg64 .x0).toNat + 16 ≤ 2^64
  endpointValid : (endpointLoan s).Valid
  needleValid : (needleLoan s).Valid
  tableValid : (s.mem.read64 (context s)).toNat + sessionsOffset + slotCount * slotSize ≤ 2^64
  tableNonzero : table s ≠ 0#64
  contextRead : s.mem.canRead (context s) 8 = true
  needleRead : Discv5.Model.ByteEqual.ARM64.readable s.mem (needle s) 32
  endpointRead : Discv5.Model.ByteEqual.ARM64.readable s.mem (endpoint s) 32
  markerRead : ∀ i < slotCount, s.mem.canRead (slotAddress (table s) i + 64#64) 8 = true
  identifierRead : ∀ i < slotCount, occupied s.mem (slotAddress (table s) i) = true →
    Discv5.Model.ByteEqual.ARM64.readable s.mem (slotAddress (table s) i + 0#64) 32
  recordEndpointRead : ∀ i < slotCount, occupied s.mem (slotAddress (table s) i) = true →
    Discv5.Model.ByteEqual.ARM64.readable s.mem (slotAddress (table s) i + 32#64) 32
  stackCaller : (callerCode s).Disjoint (stack s)
  stackCallee : (calleeCode s).Disjoint (stack s)
  stackContext : (contextLoan s).Disjoint (stack s)
  stackNeedle : (needleLoan s).Disjoint (stack s)
  stackEndpoint : (endpointLoan s).Disjoint (stack s)
  stackTable : (tableLoan s).Disjoint (stack s)
  returnOutside : ¬(callerCode s).Contains (returnPC s) ∧ ¬(calleeCode s).Contains (returnPC s)
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true

end Discv5.SessionFind.ARM64
