import ImportedProofs.Secp256k1Sign.RecordChangeFullARM64
import ImportedProofs.Secp256k1Sign.RecordChangeRolledARM64

namespace Discv5.RecordChange.ARM64.Recovery

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Discv5.Copy.ARM64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
attribute [local irreducible] runDecoded

open Discv5.RecordBuild (stateAt)

variable {s t v y : State} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {e : EntrySet.Entry} {live keep stack : Address → Prop} {key : Fn}


theorem EntryFallback.returned {snapshot tr events}
    (a : EntryFallback s x e sk live keep)
    (loan : StackLoan s stack) (sub : ∀ q, stack q → keep q)
    (h : EntryRound s t v x e sk snapshot tr)
    (bad : full x (Request.entry e).writes = true)
    (run : Restored s.pc (afterSetter false v) y events)
    (used : Nat) (val : key.val = ofBytesBE sk.toList) :
    RolledBack s t y stack x (.entry e) sk key used ∧
    (fullJourney s t v y false).Valid (Positioned (addresses s) x (.entry e) sk) false (route x (.entry e) sk) := by
  obtain ⟨failure,grant⟩ := a.establish h bad
  have start := h.started a.openCall
  have frame := h.frame a.openCall (fun q exec => a.closeCall.retained q (a.openCall.code q exec)) a.apart
  have prog := h.launch a.openCall a.closeCall.seq
  have prior : Retained stack t.mem.read8 (afterSetter false v).mem.read8 := by
    rw [prog.2.1]
    exact frame.bytes.restrict sub
  have reads : Reads s.mem (afterSetter false v).mem := by
    rw [prog.2.1]
    exact fun q w ok => frame.reads q w ((a.openCall.start h.save).2.reads q w ok)
  have post := run.rollback used loan h.save prior failure grant (fun i => reads _ _ (loan.read i)) h.decision.ordered val
  refine ⟨post,?_⟩
  exact start.full_path bad failure post.exit.last

theorem EndpointFallback.returned {snapshot tr events}
    (a : EndpointFallback s x req sk live keep)
    (loan : StackLoan s stack) (sub : ∀ q, stack q → keep q)
    (h : EndpointRound s t v x req sk snapshot tr)
    (bad : full x req.writes = true)
    (run : Restored s.pc (afterSetter true v) y events)
    (used : Nat) (val : key.val = ofBytesBE sk.toList) :
    RolledBack s t y stack x req sk key used ∧
    (fullJourney s t v y true).Valid (Positioned (addresses s) x req sk) true (route x req sk) := by
  obtain ⟨failure,grant⟩ := a.establish h bad
  have start := h.started a.openCall
  have frame := h.frame a.openCall (fun q exec => a.closeCall.retained q (a.openCall.code q exec)) a.apart
  have prog := h.launch a.openCall a.closeCall.seq
  have prior : Retained stack t.mem.read8 (afterSetter true v).mem.read8 := by
    rw [prog.2.1]
    exact frame.bytes.restrict sub
  have reads : Reads s.mem (afterSetter true v).mem := by
    rw [prog.2.1]
    exact fun q w ok => frame.reads q w ((a.openCall.start h.save).2.reads q w ok)
  have post := run.rollback used loan h.save prior failure grant (fun i => reads _ _ (loan.read i)) h.decision.ordered val
  refine ⟨post,?_⟩
  have failed : Failed s (afterSetter req.endpoint v) x req sk := by
    rw [a.openCall.endpoint];exact failure
  have positions := start.full_path bad failed post.exit.last
  rw [a.openCall.endpoint] at positions
  exact positions

end Discv5.RecordChange.ARM64.Recovery
