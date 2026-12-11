import Proofs.Baseline
import Arm64.Trusted.ISA.Semantics

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline

inductive Target where
  | windows
  | macos
  deriving DecidableEq

private def enterWords : List (BitVec 32) :=
  [0xa9bc7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7]

private def leaveWords : List (BitVec 32) :=
  [0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c47bfd, 0xd65f03c0]

def words : Target → List (BitVec 32)
  | .windows => enterWords ++
      [0xd10043ff, 0x910003e0, 0x9400037a, 0xf94003e0, 0xd284e209, 0x9ac90800, 0x910043ff] ++ leaveWords
  | .macos => enterWords ++
      [0xd2800080, 0x94000009, 0xd2884809, 0xf2a001e9, 0x9ac90800] ++ leaveWords

def importWords : Target → List (BitVec 32)
  | .windows => [0xb0000010, 0xf945a610, 0xd61f0200]
  | .macos => [0xd0000050, 0xf9400e10, 0xd61f0200]

def image (target : Target) : List UInt8 := arm64Image (words target)
def importImage (target : Target) : List UInt8 := arm64Image (importWords target)

def callSite : Target → Nat
  | .windows => 7
  | .macos => 6

def branchDelta : Target → Address
  | .windows => 0xde8
  | .macos => 0x24

def slotPageDelta : Target → Address
  | .windows => 0x1000
  | .macos => 0xa000

def slotInPage : Target → Address
  | .windows => 0xb48
  | .macos => 0x18

def sitePC (base : Address) (site : Nat) : Address := base + BitVec.ofNat 64 (4 * site)
def importPC (target : Target) (base : Address) : Address :=
  sitePC base (callSite target) + branchDelta target
def slotPage (target : Target) (base : Address) : Address :=
  (importPC target base &&& 0xfffffffffffff000#64) + slotPageDelta target
def slot (target : Target) (base : Address) : Address :=
  slotPage target base + slotInPage target
def resume (target : Target) (base : Address) : Address :=
  sitePC base (callSite target + 1)

private abbrev g : BitVec 5 → Reg := .gpr

def enterInstructions : List Instr :=
  [.stp .W64 (g 29) .lr (.PreIndex .sp (-64)),
   .addSubImm .W64 .ADD (g 29) .sp 0 false,
   .stp .W64 (g 19) (g 20) (.Offset .sp 16),
   .stp .W64 (g 21) (g 22) (.Offset .sp 32),
   .stp .W64 (g 23) (g 24) (.Offset .sp 48)]

def leaveInstructions : List Instr :=
  [.ldp .W64 false (g 23) (g 24) (.Offset .sp 48),
   .ldp .W64 false (g 21) (g 22) (.Offset .sp 32),
   .ldp .W64 false (g 19) (g 20) (.Offset .sp 16),
   .ldp .W64 false (g 29) .lr (.PostIndex .sp 64),
   .ret .lr]

def instructions (target : Target) : List Instr :=
  enterInstructions ++
    (match target with
     | .windows =>
       [.addSubImm .W64 .SUB .sp .sp 16 false, .addSubImm .W64 .ADD .x0 .sp 0 false,
        .bl (branchDelta target), .ldr .W64 .X64 false .x0 (.Offset .sp 0),
        .moveWide .W64 .MOVZ (g 9) 10000 0, .dataProc2 .W64 .UDIV .x0 .x0 (g 9),
        .addSubImm .W64 .ADD .sp .sp 16 false]
     | .macos =>
       [.moveWide .W64 .MOVZ .x0 4 0, .bl (branchDelta target),
        .moveWide .W64 .MOVZ (g 9) 16960 0,
        .moveWide .W64 .MOVK (g 9) 15 16,
        .dataProc2 .W64 .UDIV .x0 .x0 (g 9)]) ++ leaveInstructions

def importInstructions (target : Target) : List Instr :=
  [.adr true (g 16) (slotPageDelta target),
   .ldr .W64 .X64 false (g 16) (.Offset (g 16) (slotInPage target)),
   .br (g 16)]

def program (target : Target) (base : Address) : Program := Program.ofWords base (words target) [] noSyscalls

theorem decoded (target : Target) : (words target).map decode = (instructions target).map some := by
  cases target <;> decide +kernel

theorem import_decoded (target : Target) :
    (importWords target).map decode = (importInstructions target).map some := by
  cases target <;> decide +kernel

def Loaded (programWords : List (BitVec 32)) (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin programWords.length, (sitePC base i.val).toNat % 4 = 0 ∧
    m.canExec (sitePC base i.val) 4 = true ∧ m.read32 (sitePC base i.val) = programWords[i.val]

end Discv5.ShellNow.ARM64.System
