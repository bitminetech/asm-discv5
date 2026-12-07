import Arm64.Trusted.ISA.Semantics
import Models.Discv5MsgFieldImage
import Proofs.Baseline
import Reference.Discv5MsgField

namespace Discv5.Model.MsgField.ARM64

open Arm64 Discv5.Baseline

def move (dst src : BitVec 5) : Instr :=
  .logicalShift .W64 .ORR (.gpr dst) .xzr (.gpr src) .LSL 0

def constant (dst : BitVec 5) (value : BitVec 16) : Instr :=
  .moveWide .W64 .MOVZ (.gpr dst) value 0

def addShift (dst left right : BitVec 5) (shift : Nat := 0) : Instr :=
  .addSubShift .W64 .ADD (.gpr dst) (.gpr left) (.gpr right) .LSL shift

def compare (a b : BitVec 5) : Instr :=
  .addSubShift .W64 .SUBS .xzr (.gpr a) (.gpr b) .LSL 0

def instructions : List Instr :=
  [constant 9 23776, addShift 9 0 9, .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 9) 8),
   addShift 9 9 10, .ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 9) 24), constant 10 1,
   compare 10 11, .bCond .CS 28, addShift 12 9 10 5, .cbz .W64 false (.gpr 1) 28,
   .addSubImm .W64 .SUB (.gpr 1) (.gpr 1) 1 false,
   .ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 12) 24), addShift 10 10 13, .b (-28#64),
   constant 0 0, .ret (.gpr 30), move 0 12, .ret (.gpr 30)]

def program (base : Address) : Program :=
  Program.ofWords base Image.arm64Words [] noSyscalls

def sitePC (base : Address) (site : Fin 18) : Address :=
  base + BitVec.ofNat 64 (4 * site.val)

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ site : Fin 18,
    let address := sitePC base site
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = Image.arm64Words[site.val]!

open Discv5.Reference.MsgField

def header (s : State) : Address := s.readReg64 (.gpr 0) + BitVec.ofNat 64 itemsOffset

def relativeRecords (s : State) : Address := s.mem.read64 (header s + 8#64)

def tableBase (s : State) : Address := header s + relativeRecords s

def subtreeCount (memory : Memory) (base : Address) (i : Nat) : Address :=
  memory.read64 (recordAddress base i + 24#64)

abbrev Observation := Address × Option (Address × Nat)

def observe (instruction : Instr) (s : State) : Observation :=
  (s.pc, match instruction with
    | .ldr _ width _ _ address => some ((evalAddrMode s address).1, width.bytes)
    | _ => none)

def ambient (s : State) : State :=
  { s with pc := 0, regs := RegFile.empty, pstate := PState.zero }

def clobbered (i : BitVec 5) : Prop := i = 0 ∨ i = 1 ∨ 9 ≤ i.toNat ∧ i.toNat ≤ 13

structure Preserves (s final : State) : Prop where
  ambientEq : ambient final = ambient s
  registers : ∀ reg : BitVec 5, ¬ clobbered reg → final.regs.read reg = s.regs.read reg

inductive Replay (base : Address) : State → List Observation → State → Prop where
  | done (s : State) : Replay base s [] s
  | next {s final : State} {tail : List Observation} (site : Fin 18)
      (here : s.pc = sitePC base site) (live : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[site.val]!)
      (rest : Replay base ((program base).evalInst instructions[site.val]! s) tail final) :
      Replay base s (observe instructions[site.val]! s :: tail) final

end Discv5.Model.MsgField.ARM64
