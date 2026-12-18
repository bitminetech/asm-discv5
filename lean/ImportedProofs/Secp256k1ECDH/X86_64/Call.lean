import ImportedProofs.Secp256k1ECDH.X86_64.Platform

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.Baseline (BorrowScope CallAccess)
open Discv5.DeriveKeys (Input)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (ReportedAccess platformState)
open Secp256k1LiftX.X86_64 (returnPC)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
attribute [local irreducible] instructionLimit outputBytes

/-- Certificate exported to the handshake caller. The trace records the
specific replay used to establish the return, including both rejection paths. -/
structure Call (s t : Cpu) (a : Authority) (events : List Event) (i : Input) : Prop where
  entry : Resources s a
  peer : peerPoint s = i.lift
  key : (scalarWords s).value = i.scalar
  run : LinkedReplay (familyAt s.rip) a s events t
  trace : Execution s t a events i
  result : SerialResult s t i
  bound : events.length ≤ instructionLimit
  first : ∀ e ∈ events, e.1 ≠ returnPC s
  platform : platformState t = platformState s
  accesses : ∀ e ∈ events, CallAccess (scope s) (ReportedAccess e.1 e.2.1 e.2.2)

theorem Resources.call {s : Cpu} {a : Authority} {i : Input} (h : Resources s a)
    (peer : peerPoint s = i.lift) (key : (scalarWords s).value = i.scalar) :
    ∃ t events, Call s t a events i := by
  obtain ⟨t, events, run, trace, result, bound⟩ := h.serial peer key
  exact ⟨t, events, h, peer, key, run, trace, result, bound,
    h.entry.before_return run h.entry.outsideLink, run.keeps_platform, run.borrowed_accesses h.rights⟩

theorem Call.public {s t u v : Cpu} {a b : Authority} {left right : List Event} {i j : Input}
    (l : Call s u a left i) (k : Call t v b right j)
    (p : PublicInputs s t) :
    left = right ∧ Discv5.DeriveKeys.ecdhStatus i = Discv5.DeriveKeys.ecdhStatus j :=
  l.trace.public k.trace p l.entry k.entry l.peer k.peer l.key k.key

end Discv5.Imported.Secp256k1ECDH.X86_64
