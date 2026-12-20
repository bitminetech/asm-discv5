import ImportedProofs.Secp256k1Sign.RecordChangeMountRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

open Crypto.RISCV64.SailPort
attribute [local irreducible] execute

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {source current : ReadByte} {before saved : StateBytes} {s t : CPU}

structure Dock (base : Address) (s t : CPU) : Prop where
  pc : t.pc = base + RecordChange.RISCV64.relative .build
  link : t.reg 1 = base + 118
  arg : statePtr t = s.reg 18
  stack : t.reg 2 = s.reg 2
  root : t.reg 18 = s.reg 18
  backup : t.reg 19 = s.reg 19
  scratch : t.reg 26 = s.reg 26

theorem toBuild_saved (s : CPU) (base : Addr) :
    (toBuild base s).reg 18 = s.reg 18 ∧ (toBuild base s).reg 19 = s.reg 19 ∧
    (toBuild base s).reg 26 = s.reg 26 := by
  simp (config := {decide := true}) [toBuild,entryState,Instruction.step,CPU.reg,CPU.put,CPU.advance]

theorem dock (pc : s.pc = base + 102)
    (accepted : Accepted x req sk before saved source current (s.reg 18))
    (stable : Same (stateAt s.mem (s.reg 18)) (window current (s.reg 18))) :
    let t := toBuild base (execute (adjust true) s)
    Dock base s t ∧ BuildStart x req sk before saved t.mem (statePtr t) := by
  obtain ⟨ip,back,arg,sp,data⟩ := start_build pc accepted stable
  refine ⟨⟨ip,back,arg,sp,?_,?_,?_⟩,data⟩
  all_goals obtain ⟨root,tmp,scratch⟩ := toBuild_saved (execute (adjust true) s) base
  · exact root.trans ((adjust_effect true s).2.2 18 (by decide))
  · exact tmp.trans ((adjust_effect true s).2.2 19 (by decide))
  · exact scratch.trans ((adjust_effect true s).2.2 26 (by decide))

theorem Dock.public {s' t' : CPU} {other : Vector UInt8 32} (a : Dock base s t) (b : Dock base s' t')
    (root : s.reg 18 = s'.reg 18) (stack : s.reg 2 = s'.reg 2)
    (release : RecordBuild.reference x sk = RecordBuild.reference x other) :
    Public t t' x sk other :=
  ⟨a.arg.trans (root.trans b.arg.symm),
    a.stack.trans (stack.trans b.stack.symm),a.link.trans b.link.symm,release⟩

theorem Dock.returned {out : CPU} (a : Dock base s t) (h : WrapperReturnABI t out) :
    out.pc = base + 118 ∧ out.reg 2 = s.reg 2 ∧
    out.reg 18 = s.reg 18 ∧ out.reg 19 = s.reg 19 ∧ out.reg 26 = s.reg 26 := by
  refine ⟨h.continuation.trans a.link,h.stack.trans a.stack,?_,?_,?_⟩
  · exact Eq.trans (show out.reg 18 = t.reg 18 from (h.saves (18,24) (by decide))) a.root
  · exact Eq.trans (show out.reg 19 = t.reg 19 from (h.saves (19,32) (by decide))) a.backup
  · exact Eq.trans (show out.reg 26 = t.reg 26 from (h.saves (26,88) (by decide))) a.scratch

end Discv5.RecordChange.RISCV64
