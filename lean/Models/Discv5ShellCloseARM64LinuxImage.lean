import Proofs.Baseline
import Arm64.Trusted.ISA.Semantics

namespace Discv5.ShellClose.ARM64.Linux

open Arm64 Discv5.Baseline

def words : List (BitVec 32) :=
  [0xaa0003e9, 0xf9400120, 0xb100041f, 0x540000a0, 0x9280000a,
   0xf900012a, 0xd2800728, 0xd4000001, 0xd2800000, 0xd65f03c0]

def image : List UInt8 := arm64Image words

private abbrev g : BitVec 5 → Reg := .gpr

def instructions : List Instr :=
  [.logicalShift .W64 .ORR (g 9) .xzr .x0 .LSL 0,
   .ldr .W64 .X64 false .x0 (.Offset (g 9) 0),
   .addSubImm .W64 .ADDS .xzr .x0 1 false,
   .bCond .EQ 20,
   .moveWide .W64 .MOVN (g 10) 0 0,
   .str .X64 (g 10) (.Offset (g 9) 0),
   .moveWide .W64 .MOVZ (g 8) 57 0,
   .system false 0,
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr]

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

def sitePC (base : Address) (site : Nat) : Address := base + BitVec.ofNat 64 (4 * site)

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ site : Fin 10, (sitePC base site).toNat % 4 = 0 ∧ memory.canExec (sitePC base site) 4 = true ∧
    memory.read32 (sitePC base site) = words[site.val]!

end Discv5.ShellClose.ARM64.Linux
