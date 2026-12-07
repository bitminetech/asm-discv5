import Proofs.Baseline
import Arm64.Trusted.ISA.Semantics

namespace Discv5.ShellNow.ARM64.Linux

open Arm64 Discv5.Baseline

def words : List (BitVec 32) :=
  [0xd10043ff, 0xd2800020, 0x910003e1, 0xd2800e28, 0xd4000001,
   0xaa0003e9, 0xd2800000, 0xb5000109, 0xa9402be9, 0xd2807d0b,
   0x9b0b7d20, 0xd288480b, 0xf2a001eb, 0x9acb094a, 0x8b0a0000, 0x910043ff,
   0xd65f03c0]

def image : List UInt8 := arm64Image words

private abbrev g : BitVec 5 → Reg := .gpr

def instructions : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 16 false,
   .moveWide .W64 .MOVZ .x0 1 0,
   .addSubImm .W64 .ADD .x1 .sp 0 false,
   .moveWide .W64 .MOVZ (g 8) 113 0,
   .system false 0,
   .logicalShift .W64 .ORR (g 9) .xzr .x0 .LSL 0,
   .moveWide .W64 .MOVZ .x0 0 0,
   .cbz .W64 true (g 9) 32,
   .ldp .W64 false (g 9) (g 10) (.Offset .sp 0),
   .moveWide .W64 .MOVZ (g 11) 1000 0,
   .dataProc3 .W64 .MADD .x0 (g 9) (g 11) .xzr,
   .moveWide .W64 .MOVZ (g 11) 16960 0,
   .moveWide .W64 .MOVK (g 11) 15 16,
   .dataProc2 .W64 .UDIV (g 10) (g 10) (g 11),
   .addSubShift .W64 .ADD .x0 .x0 (g 10) .LSL 0,
   .addSubImm .W64 .ADD .sp .sp 16 false,
   .ret .lr]

theorem image_decode : words.map decode = instructions.map some := by decide +kernel

def sitePC (base : Address) (site : Nat) : Address := base + BitVec.ofNat 64 (4 * site)

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ site : Fin 17, (sitePC base site).toNat % 4 = 0 ∧ memory.canExec (sitePC base site) 4 = true ∧
    memory.read32 (sitePC base site) = words[site.val]!

end Discv5.ShellNow.ARM64.Linux
