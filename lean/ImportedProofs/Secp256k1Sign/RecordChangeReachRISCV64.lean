import ImportedProofs.Secp256k1Sign.RecordChangeFullRISCV64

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

/-- Actual state after testing the setter's status and at entry to RecordBuild.
    The snapshot is read from the signing state's memory. -/
structure Reached (s t u : CPU) (x : Input) (req : Request) (sk : Vector UInt8 32) : Prop where
  dock : Dock s.pc t u
  stack : t.reg 2 = frameSP s
  root : t.reg 18 = rootPtr s
  tmp : t.reg 19 = tmpPtr s
  scratch : t.reg 26 = s.reg 10
  data : BuildStart x req sk (stateAt s.mem (rootPtr s))
    (window u.mem.read8 (u.reg 19)) u.mem (statePtr u)

variable {q t u v : CPU} {sk : Vector UInt8 32} {keep : Address → Prop}

theorem Progress.sign {ep : Bool}
    (h : Progress s.pc ep q v x req sk (stateAt s.mem (rootPtr s))
      (window q.mem.read8 (tmpPtr s)))
    (start : AfterSave s q x req sk)
    (frame : Retained keep q.mem.read8 v.mem.read8)
    (journal : covers keep (tmpPtr s) 1544)
    (off : ∀ a, keep a → ∀ j : Fin 8, a ≠ rootPtr s + 104 + BitVec.ofNat 64 j.val)
    (room : full x req.writes = false) :
    Reached s (afterSetter ep v) (signingCall s.pc (afterSetter ep v)) x req sk ∧
    Retained keep q.mem.read8 (signingCall s.pc (afterSetter ep v)).mem.read8 := by
  rcases h.route start frame journal off with ⟨_,dock,stable,data⟩ | ⟨bad,_⟩
  · have ptr := h.2.2.1
    exact ⟨⟨dock,h.1.trans start.regs.1,
      ptr.root.trans start.regs.2.2.2.1,ptr.tmp.trans start.regs.2.2.2.2,
      ptr.scratch.trans start.regs.2.1,data⟩,stable⟩
  · simp [room] at bad

theorem Recovery.EntryFallback.sign {env : TranslatedMemory} {b : Bucket.RISCV64.Placement} {m k out : RegisterMachine}
    {rc tr} {e : EntrySet.Entry} {live : Address → Prop}
    (a : Recovery.EntryFallback env b p s m k x e sk live keep)
    (r : EntryRound b s q k out x e sk rc tr)
    (one : VirtualState env k (toEntry s.pc q)) (two : VirtualState env out v)
    (room : full x (Request.entry e).writes = false) :
    Reached s (afterSetter false v) (signingCall s.pc (afterSetter false v)) x (.entry e) sk ∧
    Retained keep q.mem.read8 (signingCall s.pc (afterSetter false v)).mem.read8 := by
  have frame := r.frame a.openCall one two a.closeCall.seen (fun q hq => a.apart q (.inr hq))
  have prog := r.launch a.openCall one two
  exact prog.sign r.start frame a.closeCall.journal a.closeCall.off room

theorem Recovery.EndpointFallback.sign {env : TranslatedMemory} {b : Bucket.RISCV64.Placement} {m k out : RegisterMachine}
    {rc tr} {live : Address → Prop}
    (a : Recovery.EndpointFallback env b p s m k x req sk live keep)
    (r : EndpointRound b s q k out x req sk rc tr)
    (one : VirtualState env k (toEndpoint s.pc q)) (two : VirtualState env out v)
    (room : full x req.writes = false) :
    Reached s (afterSetter true v) (signingCall s.pc (afterSetter true v)) x req sk ∧
    Retained keep q.mem.read8 (signingCall s.pc (afterSetter true v)).mem.read8 := by
  have frame := r.frame a.openCall one two a.closeCall.seen (fun q hq => a.apart q (.inr hq))
  have prog := r.launch a.openCall one two
  exact prog.sign r.start frame a.closeCall.journal a.closeCall.off room

end Discv5.RecordChange.RISCV64
