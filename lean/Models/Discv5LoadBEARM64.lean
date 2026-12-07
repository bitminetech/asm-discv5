import Arm64.Trusted.ISA.Semantics
import Models.Discv5LoadBEImage

namespace Discv5.LoadBE.ARM64

open Arm64

/-- Instruction words at the local symbol, in execution-image order. -/
abbrev words := Image.arm64Words

def instructions : List Instr :=
  [.moveWide .W64 .MOVZ (.gpr 2) 0 0,
   .cbz .W64 false (.gpr 1) 20,
   .ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 0) 1),
   .logicalShift .W64 .ORR (.gpr 2) (.gpr 3) (.gpr 2) .LSL 8,
   .addSubImm .W64 .SUB (.gpr 1) (.gpr 1) 1 false,
   .b 0xfffffffffffffff0,
   .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 2) .LSL 0,
   .ret (.gpr 30)]

def program (base : BitVec 64) : Program := Program.ofWords base words

/-- The expected words are resident at the addresses where the pinned model fetches them. -/
def ImageLoaded (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ index : Fin 8,
    let pc := base + BitVec.ofNat 64 (4 * index.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[index.val]!

end Discv5.LoadBE.ARM64
