import Arm64.Trusted.ISA.Semantics
import Models.Discv5ShellSockaddrARM64Image

namespace Discv5.ShellSockaddr.ARM64

open Arm64 Discv5.Baseline

private def mov (width : RegWidth) (dst : Reg) (value : BitVec 16) : Instr :=
  .moveWide width .MOVZ dst value 0

private def cmp (src : Reg) (value : BitVec 12) : Instr :=
  .addSubImm .W64 .SUBS .xzr src value false

private def header (profile : Profile) (v6 : Bool) : List Instr :=
  match profile with
  | .macos =>
    [mov .W32 (.gpr 11) (if v6 then 28 else 16), .str .B8 (.gpr 11) (.Offset .x2 0),
     mov .W32 (.gpr 11) (if v6 then 30 else 2), .str .B8 (.gpr 11) (.Offset .x2 1)]
  | .linux | .windows =>
    [mov .W32 (.gpr 11) (if v6 then if profile = .linux then 10 else 23 else 2),
     .str .H16 (.gpr 11) (.Offset .x2 0)]

private def portStore : Instr := .str .H16 (.gpr 10) (.Offset .x2 2)
private def ip4Load : Instr := .ldr .W32 .W32 false (.gpr 11) (.Offset .x0 16)
private def finish (length : BitVec 16) : List Instr := [mov .W64 .x0 length, .ret .lr]

def instructions (profile : Profile) : List Instr :=
  let mac := profile = .macos
  [.ldr .W64 .X64 false (.gpr 9) (.Offset .x0 8), .ldr .W64 .X64 false (.gpr 10) (.Offset .x0 0),
   .dataProc1 .W32 .REV16 (.gpr 10) (.gpr 10), .stp .W64 .xzr .xzr (.Offset .x2 0),
   .stp .W64 .xzr .xzr (.Offset .x2 16), cmp .x1 4, .bCond .NE (if mac then 48 else 40),
   cmp (.gpr 9) 4, .bCond .NE (if mac then 124 else 108)] ++
  header profile false ++ [portStore, ip4Load, .str .W32 (.gpr 11) (.Offset .x2 4)] ++ finish 16 ++
  [cmp .x1 6, .bCond .NE (if mac then 80 else 72)] ++ header profile true ++
  [portStore, cmp (.gpr 9) 6, .bCond .NE 20,
   .ldp .W64 false (.gpr 11) (.gpr 12) (.Offset .x0 16),
   .stp .W64 (.gpr 11) (.gpr 12) (.Offset .x2 8)] ++ finish 28 ++
  [cmp (.gpr 9) 4, .bCond .NE 28, mov .W32 (.gpr 11) 65535,
   .str .H16 (.gpr 11) (.Offset .x2 18), ip4Load, .str .W32 (.gpr 11) (.Offset .x2 20)] ++
  finish 28 ++ finish 0

theorem image_decode (profile : Profile) : profile.words.map decode = (instructions profile).map some := by
  cases profile <;> decide +kernel

def program (profile : Profile) (base : Address) : Program :=
  Program.ofWords base profile.words [] noSyscalls

def sitePC (base : Address) (site : Nat) : Address := base + BitVec.ofNat 64 (4 * site)

def ImageLoaded (profile : Profile) (base : Address) (m : Memory) : Prop :=
  ∀ site : Fin profile.words.length, let pc := sitePC base site.val
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = profile.words[site.val]

structure Observation where
  pc : Address
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  deriving DecidableEq

def observe (i : Instr) (s : State) : Observation :=
  match i with
  | .ldr _ width _ _ addr => ⟨s.pc, some ((evalAddrMode s addr).1, width.bytes), none⟩
  | .ldp width _ _ _ addr => ⟨s.pc, some ((evalAddrMode s addr).1, width.bits / 4), none⟩
  | .str width _ addr => ⟨s.pc, none, some ((evalAddrMode s addr).1, width.bytes)⟩
  | .stp width _ _ addr => ⟨s.pc, none, some ((evalAddrMode s addr).1, width.bits / 4)⟩
  | _ => ⟨s.pc, none, none⟩

inductive Completed (profile : Profile) (base stop : Address) : State → List Observation → State → Prop
  | returned {s : State} (atReturn : s.pc = stop) : Completed profile base stop s [] s
  | next {s final : State} {trace : List Observation} {ins : Instr}
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (readWord : (program profile base).fetchMem s.mem s.pc = some ins)
      (rest : Completed profile base stop ((program profile base).evalInst ins s) trace final) :
      Completed profile base stop s (observe ins s :: trace) final

end Discv5.ShellSockaddr.ARM64
