import Arm64.Trusted.ISA.Semantics
import Models.Discv5NodeRemoveImage
import Proofs.Baseline
import Reference.Discv5NodeRemove

namespace Discv5.Model.NodeRemove.ARM64

open Arm64 Discv5.Baseline
open Discv5.Reference.NodeCount (slots slotSize slotAddress)

def move (dst src : BitVec 5) : Instr :=
  .logicalShift .W64 .ORR (.gpr dst) .xzr (.gpr src) .LSL 0

def constant (dst : BitVec 5) (value : BitVec 16) : Instr :=
  .moveWide .W64 .MOVZ (.gpr dst) value 0

def add (dst src : BitVec 5) (value : BitVec 12) : Instr :=
  .addSubImm .W64 .ADD (.gpr dst) (.gpr src) value false

def compare (a b : BitVec 5) : Instr :=
  .addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0

def compareByte (a b : BitVec 5) : Instr :=
  .addSubShift .W32 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0

def compareImm (src : BitVec 5) (v : BitVec 12) : Instr :=
  .addSubImm .W32 .SUBS .xzr (.gpr src) v false

def instructions : List Instr :=
  [.ldr .W32 .B8 false (.gpr 3) (.Offset (.gpr 1) 104),
   .ldr .W32 .B8 false (.gpr 4) (.Offset (.gpr 1) 105),
   .str .B8 .xzr (.Offset (.gpr 1) 104),
   compareImm 3 1, .bCond .NE 108,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 8),
   add 10 9 2096, constant 11 442, constant 12 0,
   .ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 104),
   compareImm 9 2, .bCond .NE 40,
   .ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 105),
   compareByte 9 4, .bCond .NE 28, .cbz .W64 false (.gpr 12) 20,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 10) 120),
   .ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 12) 120),
   compare 9 13, .bCond .CC 8, move 12 10,
   add 10 10 448, .addSubImm .W64 .SUBS (.gpr 11) (.gpr 11) 1 false,
   .bCond .NE (-56#64), .cbz .W64 false (.gpr 12) 28, .moveWide .W32 .MOVZ (.gpr 9) 1 0,
   .str .B8 (.gpr 9) (.Offset (.gpr 12) 104), .str .B8 .xzr (.Offset (.gpr 12) 106),
   .str .B8 .xzr (.Offset (.gpr 12) 107),
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 24),
   .str .X64 (.gpr 9) (.Offset (.gpr 12) 128), .ret (.gpr 30)]

def program (base : Address) : Program :=
  Program.ofWords base Image.arm64Words [] noSyscalls

def sitePC (base : Address) (site : Fin 32) : Address :=
  base + BitVec.ofNat 64 (4 * site.val)

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ site : Fin 32,
    let address := sitePC base site
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = Image.arm64Words[site.val]!

def scratch (s : State) : Address := s.readReg64 (.gpr 0)
def removed (s : State) : Address := s.readReg64 (.gpr 1)
def link (s : State) : Address := s.readReg64 (.gpr 30)
def currentTime (s : State) : Address := s.mem.read64 (scratch s + 24#64)
def tableBase (s : State) : Address := s.mem.read64 (scratch s + 8#64) + 2096#64

def slotAt (memory : Memory) (table : Address) (index : Nat) : Reference.NodeCount.Slot :=
  let slot := Reference.NodeCount.slotAddress table index
  ⟨memory.read8 (slot + 104#64), memory.read8 (slot + 105#64), memory.read64 (slot + 120#64)⟩

def clear (s : State) : Memory := s.mem.write8 (removed s + 104#64) 0

def applyStore (m : Memory) : Reference.NodeRemove.Store → Memory
  | .byte address value => m.write8 address value
  | .word address value => m.write64 address value

inductive Access where
  | read (address : Address) (width : Nat)
  | write (address : Address) (width : Nat)
  deriving DecidableEq

abbrev Observation := Address × Option Access

def observe (instruction : Instr) (s : State) : Observation :=
  (s.pc, match instruction with
    | .ldr _ width _ _ address => some (.read (evalAddrMode s address).1 width.bytes)
    | .str width _ address => some (.write (evalAddrMode s address).1 width.bytes)
    | _ => none)

def ambient (s : State) : State :=
  { s with pc := 0, regs := RegFile.empty, pstate := PState.zero, mem := Memory.empty }

def clobbered (i : BitVec 5) : Prop := i = 3 ∨ i = 4 ∨ 9 ≤ i.toNat ∧ i.toNat ≤ 13

structure Preserves (s final : State) : Prop where
  ambientEq : ambient final = ambient s
  registers : ∀ reg : BitVec 5, ¬ clobbered reg → final.regs.read reg = s.regs.read reg

inductive Replay (base : Address) : State → List Observation → State → Prop where
  | done (s : State) : Replay base s [] s
  | next {s final : State} {tail : List Observation} (site : Fin 32)
      (here : s.pc = sitePC base site) (live : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[site.val]!)
      (rest : Replay base ((program base).evalInst instructions[site.val]! s) tail final) :
      Replay base s (observe instructions[site.val]! s :: tail) final

structure Cursor (base : Address) (site : Fin 32) (s : State) : Prop where
  loaded : ImageLoaded base s.mem
  here : s.pc = sitePC base site
  live : s.status = .Running

def initialMarker (s : State) : BitVec 8 := s.mem.read8 (removed s + 104#64)
def initialBucket (s : State) : BitVec 8 := s.mem.read8 (removed s + 105#64)

structure PromotionGrants (m : Memory) (a : Address) : Prop where
  marker : m.canWrite (a + 104#64) 1 = true
  live : m.canWrite (a + 106#64) 1 = true
  fails : m.canWrite (a + 107#64) 1 = true
  check : m.canWrite (a + 128#64) 8 = true

def codeExtent (base : Address) : Region := ⟨base, 128⟩
def scratchExtent (s : State) : Region := ⟨scratch s, 32⟩
def tableExtent (table : Address) : Region := ⟨table, slots * slotSize⟩

abbrev inputData (s : State) := slotAt s.mem (tableBase s)

structure CallEntry (s : State) (index : Nat) : Prop where
  start : Cursor s.pc 0 s
  selected : removed s = slotAddress (tableBase s) index
  inside : index < slots
  codeValid : (codeExtent s.pc).Valid
  scratchValid : (scratchExtent s).Valid
  tableValid : (tableExtent (tableBase s)).Valid
  codeTable : (codeExtent s.pc).Disjoint (tableExtent (tableBase s))
  scratchTable : (scratchExtent s).Disjoint (tableExtent (tableBase s))
  tableNonzero : tableBase s ≠ 0#64
  stateRead : s.mem.canRead (scratch s + 8#64) 8 = true
  nowRead : s.mem.canRead (scratch s + 24#64) 8 = true
  markerRead : ∀ i < slots, s.mem.canRead (slotAddress (tableBase s) i + 104#64) 1 = true
  bucketRead : ∀ i < slots, s.mem.canRead (slotAddress (tableBase s) i + 105#64) 1 = true
  addedRead : ∀ i < slots, s.mem.canRead (slotAddress (tableBase s) i + 120#64) 8 = true
  write : ∀ i < slots, PromotionGrants s.mem (slotAddress (tableBase s) i)

end Discv5.Model.NodeRemove.ARM64
