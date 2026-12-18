import ImportedProofs.Secp256k1ECDH.RISCV64.Platform

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64 (Access)
open Crypto.Baseline (BorrowScope CallAccess)
open Discv5.DeriveKeys (Input)
open Crypto.RISCV64 (Reg memoryEvent)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
attribute [local irreducible] instructionLimit outputBytes

/-- Certificate exported to the handshake caller. The trace records the
specific replay used to establish the return, including both rejection paths. -/
structure Call (s t : CPU) (events : List (List Access)) (i : Input) : Prop where
  entry : Resources s
  peer : peerPoint s = i.lift
  key : (scalarWords s).value = i.scalar
  run : Path s.pc s events t
  trace : Execution s t events i
  result : SerialResult s t i
  bound : events.length ≤ instructionLimit
  first : Before (s.reg 1) events
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r
  accesses : ∀ {parent : BorrowScope}, ScopedPermissions parent s.mem →
    ∀ group ∈ events, ∀ a ∈ group, CallAccess parent (memoryEvent a)

theorem Resources.call {s : CPU} {i : Input} (h : Resources s)
    (peer : peerPoint s = i.lift) (key : (scalarWords s).value = i.scalar) :
    ∃ t events, Call s t events i := by
  obtain ⟨t, events, trace, result, bound⟩ := h.serial peer key
  have run := trace.path
  exact ⟨t, events, h, peer, key, run, trace, result, bound,
    run.before h.entry h.entry.outLink, run.platform (.start h.entry h.text), fun rights => run.borrowed rights⟩

theorem Call.public {s t u v : CPU} {left right : List (List Access)} {i j : Input}
    (l : Call s u left i) (k : Call t v right j)
    (p : PublicInputs s t) :
    left = right ∧ Discv5.DeriveKeys.ecdhStatus i = Discv5.DeriveKeys.ecdhStatus j :=
  l.trace.public k.trace p l.entry k.entry l.peer k.peer l.key k.key

end Discv5.Imported.Secp256k1ECDH.RISCV64
