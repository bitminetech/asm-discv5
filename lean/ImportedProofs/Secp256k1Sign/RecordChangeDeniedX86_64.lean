import ImportedProofs.Secp256k1Sign.RecordChangeFullX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeRolledX86_64

namespace Discv5.RecordChange.X86_64.Recovery

open X86
open Crypto.X86_64 (byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address Region)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.Copy.X86_64

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
attribute [local irreducible] execute


open Crypto.Poly1305.X86_64 (move_effect)

open Crypto.X86_64 (byteView)
open Discv5.RecordBuild (stateAt)

variable {s t v y : Cpu} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {e : EntrySet.Entry} {live keep stack : Address → Prop} {key : Fn}
    {g : Grants}

theorem EntryFallback.returned {snapshot tr events}
    (a : EntryFallback g s x e sk live keep)
    (loan : StackLoan g s stack) (sub : ∀ q, stack q → keep q)
    (h : EntryRound g s t v x e sk snapshot tr)
    (bad : full x (Request.entry e).writes = true)
    (run : Restored s.rip (afterSetter false v) y events)
    (used : Nat) (val : key.val = ofBytesBE sk.toList) :
    RolledBack s t y stack x (.entry e) sk key used ∧
    (fullJourney s t v y false).Valid (Positioned (addresses s)) false (route x (.entry e) sk) := by
  obtain ⟨failure,grant⟩ := a.establish h bad
  have start := h.started a.openCall a.closeCall.normal
  have frame := h.frame a.openCall a.closeCall.push a.apart
  have prog := h.launch a.openCall a.closeCall.normal a.closeCall.target a.closeCall.build
  have prior : Retained stack t.mem.read (afterSetter false v).mem.read := by
    rw [prog.2.1]
    exact frame.restrict sub
  have post := run.rollback used loan h.save prior failure grant h.decision.ordered val
  refine ⟨post,?_⟩
  exact start.full_path bad failure post.exit.last

theorem EndpointFallback.returned {snapshot tr events}
    (a : EndpointFallback g s x req sk live keep)
    (loan : StackLoan g s stack) (sub : ∀ q, stack q → keep q)
    (h : EndpointRound g s t v x req sk snapshot tr)
    (bad : full x req.writes = true)
    (run : Restored s.rip (afterSetter true v) y events)
    (used : Nat) (val : key.val = ofBytesBE sk.toList) :
    RolledBack s t y stack x req sk key used ∧
    (fullJourney s t v y true).Valid (Positioned (addresses s)) true (route x req sk) := by
  obtain ⟨failure,grant⟩ := a.establish h bad
  have start := h.started a.openCall a.closeCall.normal
  have frame := h.frame a.openCall a.closeCall.push a.apart
  have prog := h.launch a.openCall a.closeCall.normal a.closeCall.target a.closeCall.build
  have prior : Retained stack t.mem.read (afterSetter true v).mem.read := by
    rw [prog.2.1]
    exact frame.restrict sub
  have post := run.rollback used loan h.save prior failure grant h.decision.ordered val
  refine ⟨post,?_⟩
  have failed : Failed s (afterSetter req.endpoint v) x req sk := by
    rw [a.openCall.endpoint];exact failure
  have positions := start.full_path bad failed post.exit.last
  rw [a.openCall.endpoint] at positions
  exact positions

end Discv5.RecordChange.X86_64.Recovery
