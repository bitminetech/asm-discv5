import Arm64.Trusted.ISA.Semantics
import Models.Discv5NodeCountImage
import Proofs.Baseline
import Reference.Discv5NodeCount

namespace Discv5.Model.NodeCount.ARM64

open Arm64 Discv5.Baseline

def move (dst src : BitVec 5) : Instr :=
  .logicalShift .W64 .ORR (.gpr dst) .xzr (.gpr src) .LSL 0

def constant (dst : BitVec 5) (value : BitVec 16) : Instr :=
  .moveWide .W64 .MOVZ (.gpr dst) value 0

def add (dst src : BitVec 5) (value : BitVec 12) : Instr :=
  .addSubImm .W64 .ADD (.gpr dst) (.gpr src) value false

def compare (a b : BitVec 5) : Instr :=
  .addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0

def instructions : List Instr :=
  [.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 8),
   add 10 9 2096, constant 11 442, constant 0 0, constant 12 0, constant 13 0,
   .ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 104),
   .cbz .W32 true (.gpr 9) 16, .cbz .W64 true (.gpr 12) 60, move 12 10, .b 52,
   compare 9 2, .bCond .NE 44,
   .ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 105),
   compare 9 1, .bCond .NE 32,
   add 0 0 1, .cbz .W64 false (.gpr 13) 20,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 10) 120),
   .ldr .W64 .X64 false (.gpr 14) (.Offset (.gpr 13) 120),
   compare 9 14, .bCond .CS 8, move 13 10, add 10 10 448,
   .addSubImm .W64 .SUBS (.gpr 11) (.gpr 11) 1 false, .bCond .NE (-76#64),
   move 1 12, move 2 13, .ret (.gpr 30)]

def program (base : Address) : Program :=
  Program.ofWords base Image.arm64Words [] noSyscalls

def sitePC (base : Address) (site : Fin 29) : Address :=
  base + BitVec.ofNat 64 (4 * site.val)

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ site : Fin 29,
    let address := sitePC base site
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = Image.arm64Words[site.val]!

def tableBase (s : State) : Address :=
  s.mem.read64 (s.readReg64 (.gpr 0) + BitVec.ofNat 64 Reference.NodeCount.statePointerOffset) +
    BitVec.ofNat 64 Reference.NodeCount.tableOffset

def slotAt (memory : Memory) (table : Address) (index : Nat) : Reference.NodeCount.Slot :=
  let slot := Reference.NodeCount.slotAddress table index
  ⟨memory.read8 (slot + BitVec.ofNat 64 Reference.NodeCount.stateOffset),
    memory.read8 (slot + BitVec.ofNat 64 Reference.NodeCount.bucketOffset),
    memory.read64 (slot + BitVec.ofNat 64 Reference.NodeCount.addedOffset)⟩

abbrev Observation := Address × Option (Address × Nat)

def observe (instruction : Instr) (s : State) : Observation :=
  (s.pc, match instruction with
    | .ldr _ width _ _ address => some ((evalAddrMode s address).1, width.bytes)
    | _ => none)

def ambient (s : State) : State :=
  { s with pc := 0, regs := RegFile.empty, pstate := PState.zero }

def clobbered (i : BitVec 5) : Prop := i = 0 ∨ i = 1 ∨ i = 2 ∨ 9 ≤ i.toNat ∧ i.toNat ≤ 14

structure Preserves (s final : State) : Prop where
  ambientEq : ambient final = ambient s
  registers : ∀ reg : BitVec 5, ¬ clobbered reg → final.regs.read reg = s.regs.read reg

inductive Replay (base : Address) : State → List Observation → State → Prop where
  | done (s : State) : Replay base s [] s
  | next {s final : State} {tail : List Observation} (site : Fin 29)
      (here : s.pc = sitePC base site) (live : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[site.val]!)
      (rest : Replay base ((program base).evalInst instructions[site.val]! s) tail final) :
      Replay base s (observe instructions[site.val]! s :: tail) final

end Discv5.Model.NodeCount.ARM64
