import ImportedProofs.Secp256k1Sign.RecordChangeInvokeRISCV64

import ImportedProofs.Secp256k1Sign.RecordChangeSchedule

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

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {s : CPU}




/-- The loader can quantify over these native registers and retained
    addresses independently of the ENR, private key or signing result. -/
structure BuildSite (s u : CPU) (text : Address → Prop) : Prop where
  pc : u.pc = s.pc + RecordChange.RISCV64.relative .build
  back : u.reg 1 = s.pc + 118
  stack : u.reg 2 = frameSP s
  state : statePtr u = rootPtr s
  loaded : Retained text s.mem.read8 u.mem.read8

variable {t w : CPU} {sk : Vector UInt8 32} {text : Address → Prop}

theorem Progress.build_site {ep : Bool}
    (h : Progress s.pc ep t w x req sk (stateAt s.mem (rootPtr s))
      (window t.mem.read8 (tmpPtr s)))
    (reach : Reached s (afterSetter ep w) (signingCall s.pc (afterSetter ep w)) x req sk)
    (loaded : Retained text s.mem.read8 (signingCall s.pc (afterSetter ep w)).mem.read8) :
    BuildSite s (signingCall s.pc (afterSetter ep w)) text := by
  have d := reach.dock
  have top := d.stack.trans reach.stack
  have ptr := d.arg.trans reach.root
  obtain ⟨_,_,_,branch⟩ := h
  rcases branch with ⟨_,pc,_⟩ | ⟨bad,_⟩
  case inr => simp [reach.data.room] at bad
  let v := afterSetter ep w
  have loc : (RecordBuild.RISCV64.execute (adjust true) v).pc = s.pc + 112 := by
    rw [(adjust_effect true v).1,pc,BitVec.add_assoc];rfl
  exact ⟨(enter_build _ _ loc).1,d.link,top,ptr,loaded⟩

end Discv5.RecordChange.RISCV64
