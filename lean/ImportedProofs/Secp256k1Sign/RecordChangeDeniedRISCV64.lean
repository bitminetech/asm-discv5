import ImportedProofs.Secp256k1Sign.RecordChangeFullRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeRolledRISCV64

namespace Discv5.RecordChange.RISCV64.Recovery

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (read8_write64_outside_ne)
open Discv5.Baseline (Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.Copy.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxRecDepth 40000
set_option maxHeartbeats 3000000

open Discv5.RecordBuild (stateAt)

open Discv5.Bucket.RISCV64 (view)

variable {s t v y : CPU} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {e : EntrySet.Entry} {live keep stack : Addr → Prop} {key : Fn}
    {layout : TranslatedMemory} {p : Bucket.RISCV64.Placement} {c : Placement}
    {m n k out call last : RegisterMachine}

theorem EntryFallback.returned {snapshot tr rc events}
    (a : EntryFallback layout p c s m k x e sk live keep)
    (loan : StackLoan layout c s m stack) (sub : ∀ q, stack q → keep q)
    (save : Saved c s m n snapshot) (ahead : EntryTransit layout p s t n k live)
    (h : EntryRound p s t k out x e sk rc tr)
    (ret : RestoreTransit layout c s v out call false live)
    (bad : full x (Request.entry e).writes = true)
    (run : Restored c s.pc (afterSetter false v) call last events)
    (mapped : VirtualState layout last y) (gp : y.reg 3 = s.reg 3) (tp : y.reg 4 = s.reg 4)
    (used : Nat) (val : key.val = ofBytesBE sk.toList) :
    RolledBack s t y stack x (.entry e) sk key used ∧
    (fullJourney s t v y false).Valid (Positioned (addresses s)) false (route x (.entry e) sk) := by
  obtain ⟨failure,grant⟩ := a.establish save ahead h ret bad
  have start := h.started ahead.mapping ret.returned
  have frame := h.frame a.openCall ahead.mapping ret.returned a.closeCall.seen
    (fun q hq => a.apart q (.inr hq))
  have prog := h.launch a.openCall ahead.mapping ret.returned
  have prior : Retained stack t.mem.read8 (afterSetter false v).mem.read8 := by
    rw [prog.2.1]
    exact frame.restrict sub
  have post := run.rollback used loan save prior failure grant ahead.mapped mapped gp tp h.decision.ordered val
  refine ⟨post,?_⟩
  exact start.full_path bad failure post.exit.last

theorem EndpointFallback.returned {snapshot tr rc events}
    (a : EndpointFallback layout p c s m k x req sk live keep)
    (loan : StackLoan layout c s m stack) (sub : ∀ q, stack q → keep q)
    (save : Saved c s m n snapshot) (ahead : EndpointTransit layout p s t n k live)
    (h : EndpointRound p s t k out x req sk rc tr)
    (ret : RestoreTransit layout c s v out call true live)
    (bad : full x req.writes = true)
    (run : Restored c s.pc (afterSetter true v) call last events)
    (mapped : VirtualState layout last y) (gp : y.reg 3 = s.reg 3) (tp : y.reg 4 = s.reg 4)
    (used : Nat) (val : key.val = ofBytesBE sk.toList) :
    RolledBack s t y stack x req sk key used ∧
    (fullJourney s t v y true).Valid (Positioned (addresses s)) true (route x req sk) := by
  obtain ⟨failure,grant⟩ := a.establish save ahead h ret bad
  have start := h.started a.openCall.endpoint ahead.mapping ret.returned
  have frame := h.frame a.openCall ahead.mapping ret.returned a.closeCall.seen
    (fun q hq => a.apart q (.inr hq))
  have prog := h.launch a.openCall ahead.mapping ret.returned
  have prior : Retained stack t.mem.read8 (afterSetter true v).mem.read8 := by
    rw [prog.2.1]
    exact frame.restrict sub
  have post := run.rollback used loan save prior failure grant ahead.mapped mapped gp tp h.decision.ordered val
  refine ⟨post,?_⟩
  have failed : Failed s (afterSetter req.endpoint v) x req sk := by
    rw [a.openCall.endpoint];exact failure
  have positions := start.full_path bad failed post.exit.last
  rw [a.openCall.endpoint] at positions
  exact positions

end Discv5.RecordChange.RISCV64.Recovery
