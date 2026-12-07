import Proofs.Baseline
import Arm64.Trusted.ISA.Semantics

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline

inductive Profile where
  | linux | windows | macos
  deriving DecidableEq, Repr

def linuxWords : List (BitVec 32) :=
  [0xa9007c3f, 0xa9017c3f, 0x7940040a, 0x5ac0054a, 0xf900002a, 0x79400009,
   0x7100093f, 0x54000061, 0xb940040b, 0x1400000c, 0x7100293f, 0x540002a1,
   0xf940040b, 0x7940200c, 0x7940240d, 0xaa0c016b, 0xb500014b, 0x529fffec,
   0x6b0c01bf, 0x540000e1, 0xb940140b, 0xb900102b, 0xd2800089, 0xf9000429,
   0xd2800020, 0xd65f03c0, 0xa940b00b, 0xa901302b, 0xd28000c9, 0xf9000429,
   0xd2800020, 0xd65f03c0, 0xd2800000, 0xd65f03c0]

def words : Profile → List (BitVec 32)
  | .linux => linuxWords
  | .windows => linuxWords.set 10 0x71005d3f
  | .macos => (linuxWords.set 5 0x39400409).set 10 0x7100793f

def image (profile : Profile) : List UInt8 := arm64Image (words profile)

theorem word_count (profile : Profile) : (words profile).length = 34 := by cases profile <;> decide +kernel

def inet6 : Profile → BitVec 12
  | .linux => 10
  | .windows => 23
  | .macos => 30

private def g : BitVec 5 → Reg := .gpr

def instructions (profile : Profile) : List Instr :=
  let familyLoad := if profile = .macos then .ldr .W32 .B8 false (g 9) (.Offset .x0 1)
    else .ldr .W32 .H16 false (g 9) (.Offset .x0 0)
  [.stp .W64 .xzr .xzr (.Offset .x1 0), .stp .W64 .xzr .xzr (.Offset .x1 16),
   .ldr .W32 .H16 false (g 10) (.Offset .x0 2), .dataProc1 .W32 .REV16 (g 10) (g 10),
   .str .X64 (g 10) (.Offset .x1 0), familyLoad,
   .addSubImm .W32 .SUBS .xzr (g 9) 2 false, .bCond .NE 12,
   .ldr .W32 .W32 false (g 11) (.Offset .x0 4), .b 48,
   .addSubImm .W32 .SUBS .xzr (g 9) (inet6 profile) false, .bCond .NE 84,
   .ldr .W64 .X64 false (g 11) (.Offset .x0 8), .ldr .W32 .H16 false (g 12) (.Offset .x0 16),
   .ldr .W32 .H16 false (g 13) (.Offset .x0 18), .logicalShift .W64 .ORR (g 11) (g 11) (g 12) .LSL 0,
   .cbz .W64 true (g 11) 40, .moveWide .W32 .MOVZ (g 12) 65535 0,
   .addSubShift .W32 .SUBS .xzr (g 13) (g 12) .LSL 0, .bCond .NE 28,
   .ldr .W32 .W32 false (g 11) (.Offset .x0 20), .str .W32 (g 11) (.Offset .x1 16),
   .moveWide .W64 .MOVZ (g 9) 4 0, .str .X64 (g 9) (.Offset .x1 8),
   .moveWide .W64 .MOVZ .x0 1 0, .ret .lr,
   .ldp .W64 false (g 11) (g 12) (.Offset .x0 8), .stp .W64 (g 11) (g 12) (.Offset .x1 16),
   .moveWide .W64 .MOVZ (g 9) 6 0, .str .X64 (g 9) (.Offset .x1 8),
   .moveWide .W64 .MOVZ .x0 1 0, .ret .lr, .moveWide .W64 .MOVZ .x0 0 0, .ret .lr]

theorem image_decode (profile : Profile) : (words profile).map decode = (instructions profile).map some := by
  cases profile <;> decide +kernel

def program (profile : Profile) (pc : Address) : Program := Program.ofWords pc (words profile) [] noSyscalls

def sitePC (pc : Address) (i : Nat) : Address := pc + BitVec.ofNat 64 (4 * i)

def ImageLoaded (profile : Profile) (pc : Address) (memory : Memory) : Prop :=
  ∀ i : Fin 34, (sitePC pc i).toNat % 4 = 0 ∧ memory.canExec (sitePC pc i) 4 = true ∧
    memory.read32 (sitePC pc i) = (words profile)[i.val]!

end Discv5.ShellEndpoint.ARM64
