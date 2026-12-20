import ImportedProofs.Secp256k1Sign.RecordChangeFullARM64

import ImportedProofs.Secp256k1Sign.RecordChangeSchedule

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : State}

/-- Actual state after testing the setter's status and at entry to RecordBuild.
    The snapshot is read from the signing state's memory. -/
structure Reached (s t u : State) (x : Input) (req : Request) (sk : Vector UInt8 32) : Prop where
  dock : Dock s.pc t u
  stack : t.sp = s.sp - 96
  root : t.readReg64 .x20 = rootPtr s
  tmp : t.readReg64 .x21 = tmpPtr s
  scratch : t.readReg64 .x28 = s.readReg64 .x0
  data : BuildStart x req sk (stateAt s.mem (rootPtr s))
    (window u.mem.read8 (u.readReg64 .x21)) u.mem (statePtr u)

variable {q t u v : State} {sk : Vector UInt8 32} {keep : Address → Prop}

theorem Progress.sign {ep : Bool}
    (h : Progress s.pc ep q v x req sk (stateAt s.mem (rootPtr s))
      (window q.mem.read8 (tmpPtr s)))
    (start : AfterSave s q x req sk)
    (frame : Retained keep q.mem.read8 v.mem.read8)
    (journal : covers keep (tmpPtr s) 1544)
    (off : ∀ a, keep a → ∀ j : Fin 8, a ≠ rootPtr s + 104 + BitVec.ofNat 64 j.val)
    (room : full x req.writes = false) :
    Reached s (afterSetter ep v) (signingCall (afterSetter ep v)) x req sk ∧
    Retained keep q.mem.read8 (signingCall (afterSetter ep v)).mem.read8 := by
  rcases h.route start frame journal off with ⟨_,dock,stable,data⟩ | ⟨bad,_⟩
  · have ptr := h.2.2.1
    exact ⟨⟨dock,h.1.trans start.regs.2.1,
      ptr.root.trans start.regs.2.2.2.2.1,ptr.tmp.trans start.regs.2.2.2.2.2,
      ptr.scratch.trans start.regs.2.2.1,data⟩,stable⟩
  · simp [room] at bad

theorem Recovery.EntryFallback.sign {snapshot tr} {e : EntrySet.Entry} {live : Address → Prop}
    (a : Recovery.EntryFallback s x e sk live keep)
    (r : EntryRound s q v x e sk snapshot tr)
    (room : full x (Request.entry e).writes = false) :
    Reached s (afterSetter false v) (signingCall (afterSetter false v)) x (.entry e) sk ∧
    Retained keep q.mem.read8 (signingCall (afterSetter false v)).mem.read8 := by
  have frame := r.frame a.openCall (fun q exec => a.closeCall.retained q (a.openCall.code q exec)) a.apart
  have prog := r.launch a.openCall a.closeCall.seq
  exact prog.sign r.start frame.bytes a.closeCall.journal a.closeCall.off room

theorem Recovery.EndpointFallback.sign {snapshot tr} {live : Address → Prop}
    (a : Recovery.EndpointFallback s x req sk live keep)
    (r : EndpointRound s q v x req sk snapshot tr)
    (room : full x req.writes = false) :
    Reached s (afterSetter true v) (signingCall (afterSetter true v)) x req sk ∧
    Retained keep q.mem.read8 (signingCall (afterSetter true v)).mem.read8 := by
  have frame := r.frame a.openCall (fun q exec => a.closeCall.retained q (a.openCall.code q exec)) a.apart
  have prog := r.launch a.openCall a.closeCall.seq
  exact prog.sign r.start frame.bytes a.closeCall.journal a.closeCall.off room

end Discv5.RecordChange.ARM64
