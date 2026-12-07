import Arm64.Trusted.ISA.Semantics
import Models.Discv5ByteEqualImage

namespace Discv5.Model.ByteEqual.ARM64

open Arm64

def setup : Instr :=
  .moveWide .W64 .MOVZ (.gpr 4) 0 0

def guard : Instr :=
  .cbz .W64 false (.gpr 2) 28

def body : List Instr :=
  [.ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 0) 1),
   .ldr .W32 .B8 false (.gpr 5) (.PostIndex (.gpr 1) 1),
   .logicalShift .W32 .EOR (.gpr 3) (.gpr 3) (.gpr 5) .LSL 0,
   .logicalShift .W64 .ORR (.gpr 4) (.gpr 4) (.gpr 3) .LSL 0,
   .addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 1 false,
   .b (-24#64)]

def finish : List Instr :=
  [.addSubImm .W64 .SUBS .xzr (.gpr 4) 0 false,
   .condSelect .W64 .CSINC (.gpr 0) .xzr .xzr .NE,
   .ret (.gpr 30)]

def instructions : List Instr := [setup, guard] ++ body ++ finish

def execute (instructions : List Instr) (start : State) : State :=
  instructions.foldl (fun state instruction => execInstWithSvc noSyscalls instruction state) start

/-- Execute the decoded schedule with one iteration for each remaining byte. The
control-flow proof must establish that each instruction in this schedule is fetched. -/
def executeLoop : Nat → State → State
  | 0, state => execute (guard :: finish) state
  | remaining + 1, state => executeLoop remaining (execute (guard :: body) state)

def executeCall (start : State) : State :=
  executeLoop (start.regs.read 2).toNat (execute [setup] start)

def readable (memory : Memory) (base : BitVec 64) (count : Nat) : Prop :=
  ∀ i, i < count → memory.canRead (base + BitVec.ofNat 64 i) 1 = true

def sameBytes (memory : Memory) (left right : BitVec 64) (count : Nat) : Prop :=
  ∀ i, i < count →
    memory.read8 (left + BitVec.ofNat 64 i) = memory.read8 (right + BitVec.ofNat 64 i)

def program (base : BitVec 64) : Program :=
  Program.ofWords base Image.arm64Words [] noSyscalls

/-- The executable words are present in modeled memory at the relocated entry address. -/
def ImageLoaded (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ index, index < Image.arm64Words.length →
    let address := base + BitVec.ofNat 64 (4 * index)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = Image.arm64Words[index]!

end Discv5.Model.ByteEqual.ARM64
