import ImportedProofs.Secp256k1Sign.RecordLocalCallsARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Discv5.Baseline (Address Region)
set_option maxRecDepth 42000
set_option maxHeartbeats 3200000

variable {work state base addr : Address} {i s t : State} {x : Input}
    {sk : Vector UInt8 32} {l : LinkLayout}

theorem SignGrant.buffer_access (h : SignGrant state work addr i) : BufferAccess work i.mem :=
  ⟨h.bufferRead.read,h.bufferWrite.write⟩

theorem PayloadRun.enclose {history trace}
    (run : PayloadRun l x sk i s trace history)
    (fit : (payload x).length ≤ 233) (room : SignSpace (statePtr i) (workPtr i) 2032)
    (grant : SignGrant (statePtr i) (workPtr i) addr i)
    (header : HeaderAsset l i.pc (workPtr i) .content i.mem)
    (body : BodyAsset l i.pc (workPtr i) .content i.mem) :
    ∃ t u xs ys, Enclosed l i.pc (statePtr i) (workPtr i) x sk i s t u xs ys := by
  have measured := run.outcome.1
  have kept := run.storage room
  have window := (grant.buffer_access.updated kept).header (header.updated kept) room
    (measured.proceed fit) measured.stack measured.live
  apply measured.enclose fit room.toSpace window
  intro t xs first
  have step := kept.trans (widen_local (first.local_write fit) room (by intro no;contradiction))
  have pc : t.pc = i.pc + bodyStart .content := by rw [first.pc,first.start,BitVec.add_assoc];rfl
  exact (grant.buffer_access.updated step).body (body.updated step) room pc first.stack first.done.restored.2.2.1

end Discv5.RecordBuild.ARM64
