import Arm64.Trusted.ISA.Semantics
import Models.Discv5ResultRecordImage
import Proofs.Baseline
import Reference.Discv5ResultRecord

namespace Discv5.Model.ResultRecord.ARM64

open Arm64 Discv5.Baseline Discv5.Reference.ResultRecord

def add (dst src : BitVec 5) (amount : BitVec 12) : Instr :=
  .addSubImm .W64 .ADD (.gpr dst) (.gpr src) amount false

def instructions : List Instr :=
  [.cbz .W64 true (.gpr 1) 20,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 8),
   .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 9) 184), add 0 9 192, .ret (.gpr 30),
   add 0 1 144, .ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 136), .ret (.gpr 30)]

def program (base : Address) : Program :=
  Program.ofWords base Image.arm64Words [] noSyscalls

def sitePC (base : Address) (site : Fin 8) : Address :=
  base + BitVec.ofNat 64 (4 * site.val)

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ site : Fin 8,
    let address := sitePC base site
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = Image.arm64Words[site.val]!

abbrev Observation := Address × Option (Address × Nat)

def observe (instruction : Instr) (s : State) : Observation :=
  (s.pc, match instruction with
    | .ldr _ width _ _ address => some ((evalAddrMode s address).1, width.bytes)
    | _ => none)

def ambient (s : State) : State :=
  { s with pc := 0, regs := RegFile.empty, pstate := PState.zero }

def clobbered (i : BitVec 5) : Prop := i = 0 ∨ i = 1 ∨ i = 9

structure Preserves (s final : State) : Prop where
  ambientEq : ambient final = ambient s
  registers : ∀ reg : BitVec 5, ¬ clobbered reg → final.regs.read reg = s.regs.read reg

inductive Replay (base : Address) : State → List Observation → State → Prop where
  | done (s : State) : Replay base s [] s
  | next {s final : State} {tail : List Observation} (site : Fin 8)
      (here : s.pc = sitePC base site) (live : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[site.val]!)
      (rest : Replay base ((program base).evalInst instructions[site.val]! s) tail final) :
      Replay base s (observe instructions[site.val]! s :: tail) final

def scratch (s : State) : Address := s.readReg64 (.gpr 0)
def selected (s : State) : Address := s.readReg64 (.gpr 1)
def stateBase (s : State) : Address := s.mem.read64 (scratch s + 8#64)
def link (s : State) : Address := s.readReg64 (.gpr 30)

def callTrace (s : State) : List Observation :=
  (sitePC s.pc 0, none) ::
  (if selected s = 0#64 then
    [(sitePC s.pc 1, some (scratch s + 8#64, 8)),
     (sitePC s.pc 2, some (stateBase s + 184#64, 8)),
     (sitePC s.pc 3, none), (sitePC s.pc 4, none)]
  else
    [(sitePC s.pc 5, none), (sitePC s.pc 6, some (selected s + 136#64, 8)), (sitePC s.pc 7, none)])

def outcome (s : State) : Address × Address :=
  access s.mem.read64 (scratch s) (selected s)

end Discv5.Model.ResultRecord.ARM64
