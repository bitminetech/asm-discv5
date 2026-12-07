import Arm64.Trusted.ISA.Semantics
import Models.Discv5ENREndpointImage
import Reference.Discv5ENREndpoint

namespace Discv5.ENREndpoint.ARM64

open Arm64

abbrev Addr := BitVec 64

def instructionWords : List (BitVec 32) := Image.arm64

def instructions : List Instr :=
  [.stp .W64 .xzr .xzr (.Offset (.gpr 1) 0),
   .stp .W64 .xzr .xzr (.Offset (.gpr 1) 16),
   .ldr .W64 .X64 false (.gpr 9) (.Offset .x0 120),
   .logicalImm .W64 .AND (.gpr 10) (.gpr 9) 3,
   .addSubImm .W64 .SUBS .xzr (.gpr 10) 3 false,
   .bCond .NE 40,
   .ldr .W64 .X64 false (.gpr 10) (.Offset .x0 88),
   .cbz .W64 false (.gpr 10) 32,
   .str .X64 (.gpr 10) (.Offset (.gpr 1) 0),
   .moveWide .W64 .MOVZ (.gpr 10) 4 0,
   .str .X64 (.gpr 10) (.Offset (.gpr 1) 8),
   .ldr .W32 .W32 false (.gpr 10) (.Offset .x0 80),
   .str .W32 (.gpr 10) (.Offset (.gpr 1) 16),
   .moveWide .W64 .MOVZ .x0 1 0,
   .ret .lr,
   .tbz .W32 false (.gpr 9) 2 56,
   .tbz .W32 true (.gpr 9) 3 16,
   .tbz .W32 false (.gpr 9) 1 48,
   .ldr .W64 .X64 false (.gpr 10) (.Offset .x0 88),
   .b 8,
   .ldr .W64 .X64 false (.gpr 10) (.Offset .x0 112),
   .cbz .W64 false (.gpr 10) 32,
   .str .X64 (.gpr 10) (.Offset (.gpr 1) 0),
   .moveWide .W64 .MOVZ (.gpr 10) 6 0,
   .str .X64 (.gpr 10) (.Offset (.gpr 1) 8),
   .ldp .W64 false (.gpr 10) (.gpr 11) (.Offset .x0 96),
   .stp .W64 (.gpr 10) (.gpr 11) (.Offset (.gpr 1) 16),
   .moveWide .W64 .MOVZ .x0 1 0,
   .ret .lr,
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

abbrev Site := Fin 31

def instructionAt (i : Site) : Instr := instructions[i.val]'(by exact i.isLt)
def sitePC (base : Addr) (i : Site) : Addr := base + BitVec.ofNat 64 (4 * i.val)
def program (base : Addr) : Program := Program.ofWords base instructionWords [] noSyscalls

def ImageLoaded (base : Addr) (memory : Memory) : Prop :=
  ∀ index : Site,
    let pc := sitePC base index
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = instructionWords[index.val]!

def fields (m : Memory) (p : Addr) : RecordFields :=
  ⟨m.read64 (p + 120), m.read32 (p + 80), m.read64 (p + 88),
   m.read64 (p + 96), m.read64 (p + 104), m.read64 (p + 112)⟩

def Volatile (r : BitVec 5) : Prop := r = 0#5 ∨ r = 9#5 ∨ r = 10#5 ∨ r = 11#5

def kept (s : State) : State :=
  { s with
    pc := 0
    pstate := default
    mem := default
    regs := ⟨fun r => if r = 0#5 ∨ r = 9#5 ∨ r = 10#5 ∨ r = 11#5 then 0 else s.regs.read r⟩ }

structure Observation where
  pc : Addr
  instruction : Instr
  read : Option (Addr × Nat)
  write : Option (Addr × Nat)

def observe (s : State) (i : Instr) : Observation :=
  match i with
  | .ldr _ width _ _ mode => ⟨s.pc, i, some ((evalAddrMode s mode).1, width.bytes), none⟩
  | .ldp .W64 _ _ _ mode => ⟨s.pc, i, some ((evalAddrMode s mode).1, 16), none⟩
  | .str width _ mode => ⟨s.pc, i, none, some ((evalAddrMode s mode).1, width.bytes)⟩
  | .stp .W64 _ _ mode => ⟨s.pc, i, none, some ((evalAddrMode s mode).1, 16)⟩
  | _ => ⟨s.pc, i, none, none⟩

inductive Replay (base stop : Addr) : State → List Observation → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s final : State} {i : Instr} {tail : List Observation} :
      s.status = .Running → s.pc ≠ stop →
      (program base).fetchMem s.mem s.pc = some i →
      Replay base stop ((program base).evalInst i s) tail final →
      Replay base stop s (observe s i :: tail) final

end Discv5.ENREndpoint.ARM64
