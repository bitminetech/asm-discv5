import Models.Discv5BucketARM64
import Models.Discv5ByteEqualARM64
import Models.Discv5RequestFindImage
import Reference.Discv5RequestFind
import Proofs.Baseline

namespace Discv5.RequestFind.ARM64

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
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 8),
   .moveWide .W64 .MOVZ (.gpr 10) 0x8eb0 0,
   .moveWide .W64 .MOVK (.gpr 10) 3 16,
   .moveWide .W64 .MOVK (.gpr 10) 0 32,
   .moveWide .W64 .MOVK (.gpr 10) 0 48,
   .addSubShift .W64 .ADD (.gpr 20) (.gpr 9) (.gpr 10) .LSL 0,
   .moveWide .W64 .MOVZ (.gpr 21) 32 0,
   .ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 20) 124),
   .cbz .W32 false (.gpr 9) 32,
   .addSubImm .W64 .ADD .x0 (.gpr 20) 112 false,
   .logicalShift .W64 .ORR .x1 .xzr (.gpr 19) .LSL 0,
   .moveWide .W64 .MOVZ .x2 12 0,
   .bl (-7460),
   .cbz .W64 false .x0 12,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 20) .LSL 0,
   .b 20,
   .addSubImm .W64 .ADD (.gpr 20) (.gpr 20) 152 false,
   .addSubImm .W64 .SUBS (.gpr 21) (.gpr 21) 1 false,
   .bCond .NE (-44),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 36

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 (4 * i.val)
def target (base : Address) : Address := base - 7376#64
def resume (base : Address) : Address := base + 88#64

def program (base : Address) : Program := Program.ofWords base Image.arm64

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let p := sitePC base i
    p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ m.read32 p = Image.arm64[i.val]!

def callerCode (s : State) : Region := ⟨s.pc, 144⟩
def calleeCode (s : State) : Region := ⟨target s.pc, 44⟩
def stack (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def returnPC (s : State) : Address := s.readReg64 .lr
def context (s : State) : Address := s.readReg64 .x0 + 8#64
def needle (s : State) : Address := s.readReg64 .x1
def table (s : State) : Address := s.mem.read64 (context s) + BitVec.ofNat 64 requestsOffset
def slotAddress (base : Address) (index : Nat) : Address :=
  base + BitVec.ofNat 64 (index * slotSize)
def occupied (m : Memory) (p : Address) : Bool :=
  m.read8 (p + BitVec.ofNat 64 stateOffset) != 0#8
def readSlot (m : Memory) (p : Address) : Slot :=
  ⟨m.read8 (p + BitVec.ofNat 64 stateOffset),
    fun i => m.read8 (p + BitVec.ofNat 64 nonceOffset + BitVec.ofNat 64 i)⟩
def request (s : State) : Nat → BitVec 8 := fun i => s.mem.read8 (needle s + BitVec.ofNat 64 i)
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
def needleLoan (s : State) : Region := ⟨needle s, 12⟩
def tableLoan (s : State) : Region := ⟨table s, slotCount * slotSize⟩

/-- The caller grants read-only access to the context word, nonce and occupied
request slots. The stack frame is exclusive. Code, data and stack extents
are stable under updates to independent ordinary memory. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  calleeImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (target s.pc) s.mem
  callerValid : (callerCode s).Valid
  calleeValid : (calleeCode s).Valid
  calleeBelow : 7376 ≤ s.pc.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackLower : 96 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  contextValid : (s.readReg64 .x0).toNat + 16 ≤ 2^64
  needleValid : (needleLoan s).Valid
  tableValid : (s.mem.read64 (context s)).toNat + requestsOffset + slotCount * slotSize ≤ 2^64
  tableNonzero : table s ≠ 0#64
  contextRead : s.mem.canRead (context s) 8 = true
  needleRead : Discv5.Model.ByteEqual.ARM64.readable s.mem (needle s) 12
  markerRead : ∀ i < slotCount, s.mem.canRead (slotAddress (table s) i + 124#64) 1 = true
  nonceRead : ∀ i < slotCount, occupied s.mem (slotAddress (table s) i) = true →
    Discv5.Model.ByteEqual.ARM64.readable s.mem (slotAddress (table s) i + 112#64) 12
  stackCaller : (callerCode s).Disjoint (stack s)
  stackCallee : (calleeCode s).Disjoint (stack s)
  stackContext : (contextLoan s).Disjoint (stack s)
  stackNeedle : (needleLoan s).Disjoint (stack s)
  stackTable : (tableLoan s).Disjoint (stack s)
  returnOutside : ¬(callerCode s).Contains (returnPC s) ∧ ¬(calleeCode s).Contains (returnPC s)
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true

end Discv5.RequestFind.ARM64
