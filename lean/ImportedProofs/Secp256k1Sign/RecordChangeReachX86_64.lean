import ImportedProofs.Secp256k1Sign.RecordChangeFullX86_64

import ImportedProofs.Secp256k1Sign.RecordChangeSchedule

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {base : Address} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Crypto.Baseline (AccessEvent)
variable {parent : Address} {s : Cpu}

/-- Actual state after testing the setter's status and at entry to RecordBuild.
    The snapshot is read from the signing state's memory. -/
structure Reached (s t u : Cpu) (x : Input) (req : Request) (sk : Vector UInt8 32) : Prop where
  dock : Dock s.rip t u
  stack : t.regs.rsp = s.regs.rsp - 56
  root : t.regs.rbp = rootPtr s
  tmp : t.regs.r12 = tmpPtr s
  scratch : t.regs.r15 = s.regs.rdi
  data : BuildStart x req sk (stateAt (byteView s.mem) (rootPtr s))
    (window u.mem.read (u.regs.r12)) (byteView u.mem) (statePtr u)

variable {q t u v : Cpu} {sk : Vector UInt8 32} {keep : Address → Prop}

theorem Progress.sign {ep : Bool}
    (h : Progress s.rip ep q v x req sk (stateAt (byteView s.mem) (rootPtr s))
      (window q.mem.read (tmpPtr s)))
    (start : AfterSave s q x req sk)
    (frame : Retained keep q.mem.read v.mem.read)
    (journal : covers keep (tmpPtr s) 1544)
    (off : ∀ a, keep a → 8 ≤ (a - (rootPtr s + 104)).toNat)
    (push : ∀ a, keep a → 8 ≤ (a - (s.regs.rsp - 56 - 8)).toNat)
    (room : full x req.writes = false) :
    Reached s (afterSetter ep v) (signingCall (afterSetter ep v)) x req sk ∧
    Retained keep q.mem.read (signingCall (afterSetter ep v)).mem.read := by
  rcases h.route start frame journal off push with ⟨_,dock,stable,data⟩ | ⟨bad,_⟩
  · have ptr := h.2.2.1
    exact ⟨⟨dock,h.1.trans start.stack,
      ptr.root.trans start.regs.2.2.2.2.1,ptr.tmp.trans start.regs.2.2.2.2.2,
      ptr.scratch.trans start.regs.2.2.1,data⟩,stable⟩
  · simp [room] at bad

theorem Recovery.EntryFallback.sign {g : EntrySet.X86_64.Grants} {snapshot tr} {e : EntrySet.Entry} {live : Address → Prop}
    (a : Recovery.EntryFallback g s x e sk live keep)
    (r : EntryRound g s q v x e sk snapshot tr)
    (room : full x (Request.entry e).writes = false) :
    Reached s (afterSetter false v) (signingCall (afterSetter false v)) x (.entry e) sk ∧
    Retained keep q.mem.read (signingCall (afterSetter false v)).mem.read := by
  have frame := r.frame a.openCall a.closeCall.push a.apart
  have prog := r.launch a.openCall a.closeCall.normal a.closeCall.target a.closeCall.build
  exact prog.sign r.start frame a.closeCall.journal a.closeCall.off a.closeCall.push room

theorem Recovery.EndpointFallback.sign {g : EntrySet.X86_64.Grants} {snapshot tr} {live : Address → Prop}
    (a : Recovery.EndpointFallback g s x req sk live keep)
    (r : EndpointRound g s q v x req sk snapshot tr)
    (room : full x req.writes = false) :
    Reached s (afterSetter true v) (signingCall (afterSetter true v)) x req sk ∧
    Retained keep q.mem.read (signingCall (afterSetter true v)).mem.read := by
  have frame := r.frame a.openCall a.closeCall.push a.apart
  have prog := r.launch a.openCall a.closeCall.normal a.closeCall.target a.closeCall.build
  exact prog.sign r.start frame a.closeCall.journal a.closeCall.off a.closeCall.push room

end Discv5.RecordChange.X86_64
