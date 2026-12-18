import ImportedProofs.Secp256k1ECDH.ARM64.Platform

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (Word)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Baseline (BorrowScope CallAccess)
open Discv5.DeriveKeys (Input)
open Crypto.ARM64.Imported (observedAccessEvent)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.P256.ModPow.ARM64 (SystemFrame)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
attribute [local irreducible] instructionLimit outputBytes

/-- Certificate exported to the handshake caller. The trace records the
specific replay used to establish the return, including both rejection paths. -/
structure Call (s t : State) (events : List InstructionObservation) (i : Input) : Prop where
  entry : Resources s
  peer : peerPoint s = i.lift
  key : (scalarWords s).value = i.scalar
  run : LinkedExecution (images s.pc) s events t
  trace : Execution s t events i
  result : SerialResult s t i
  bound : events.length ≤ instructionLimit
  first : ∀ e ∈ events, e.pc ≠ s.readReg64 .lr
  platform : SystemFrame s t
  accesses : ∀ {parent : BorrowScope}, ScopedPermissions parent s.mem →
    ∀ e ∈ events, CallAccess parent (observedAccessEvent e)

theorem Resources.call {s : State} {i : Input} (h : Resources s)
    (peer : peerPoint s = i.lift) (key : (scalarWords s).value = i.scalar)
    (outside : ¬ (linked s).Contains (s.readReg64 .lr)) :
    ∃ t events, Call s t events i := by
  obtain ⟨t, events, run, trace, result, bound⟩ := h.serial peer key
  exact ⟨t, events, h, peer, key, run, trace, result, bound,
    h.entry.before_return run outside, serial_platform run, fun rights => run.borrowed_accesses rights⟩

theorem Call.public {s t u v : State} {left right : List InstructionObservation} {i j : Input}
    (l : Call s u left i) (k : Call t v right j)
    (p : PublicInputs s t) (link : s.readReg64 .lr = t.readReg64 .lr) :
    left = right ∧ Discv5.DeriveKeys.ecdhStatus i = Discv5.DeriveKeys.ecdhStatus j :=
  l.trace.public k.trace p l.entry k.entry l.peer k.peer l.key k.key
    (l.result.pc.trans (link.trans k.result.pc.symm))

end Discv5.Imported.Secp256k1ECDH.ARM64
