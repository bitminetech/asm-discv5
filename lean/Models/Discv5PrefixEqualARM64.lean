import Arm64.Trusted.ISA.Semantics
import Models.Discv5PrefixEqualImage

namespace Discv5.Model.PrefixEqual.ARM64

open Arm64

def setup : Instr :=
  .logicalShift .W32 .ORR (.gpr 6) .xzr .xzr .LSL 0

def guard : List Instr :=
  [.addSubImm .W64 .SUBS .xzr (.gpr 2) 8 false, .bCond .CC 28]

def leftLoad (mode : AddrMode) : Instr :=
  .ldr .W32 .B8 false (.gpr 3) mode

def rightLoad (mode : AddrMode) : Instr :=
  .ldr .W32 .B8 false (.gpr 4) mode

def difference : Instr :=
  .logicalShift .W32 .EOR (.gpr 3) (.gpr 3) (.gpr 4) .LSL 0

def accumulate : Instr :=
  .logicalShift .W32 .ORR (.gpr 6) (.gpr 6) (.gpr 3) .LSL 0

def body : List Instr :=
  [leftLoad (.PostIndex (.gpr 0) 1), rightLoad (.PostIndex (.gpr 1) 1),
   difference, accumulate, .addSubImm .W64 .SUB (.gpr 2) (.gpr 2) 8 false, .b (-28#64)]

def remainderGuard : Instr :=
  .cbz .W64 false (.gpr 2) 32

def remainderBody : List Instr :=
  [leftLoad (.Offset (.gpr 0) 0), rightLoad (.Offset (.gpr 1) 0), difference,
   .moveWide .W64 .MOVZ (.gpr 5) 8 0,
   .addSubShift .W64 .SUB (.gpr 5) (.gpr 5) (.gpr 2) .LSL 0,
   .dataProc2 .W32 .LSRV (.gpr 3) (.gpr 3) (.gpr 5), accumulate]

def finish : List Instr :=
  [.addSubImm .W32 .SUBS .xzr (.gpr 6) 0 false,
   .condSelect .W64 .CSINC (.gpr 0) .xzr .xzr .NE, .ret (.gpr 30)]

def instructions : List Instr :=
  [setup] ++ guard ++ body ++ [remainderGuard] ++ remainderBody ++ finish

def execute (instructions : List Instr) (start : State) : State :=
  instructions.foldl (fun state instruction => execInstWithSvc noSyscalls instruction state) start

def program (base : BitVec 64) : Program :=
  Program.ofWords base Image.arm64Words [] noSyscalls

def ImageLoaded (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ index, index < Image.arm64Words.length →
    let address := base + BitVec.ofNat 64 (4 * index)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = Image.arm64Words[index]!

end Discv5.Model.PrefixEqual.ARM64
