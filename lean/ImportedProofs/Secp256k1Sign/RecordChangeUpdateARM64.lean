import ImportedProofs.Secp256k1Sign.RecordChangeSetter
import Equal.Discv5EntrySetARM64
import Equal.Discv5SetEndpointARM64

namespace Discv5.RecordChange.ARM64

open Discv5.Baseline (Address)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change (Setter)
open Discv5.EntrySet.ARM64

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

variable {s t : Arm64.State} {seq : UInt64}

theorem entry_completed {tr : List Event} (entry : Entry s)
    (run : Completed s t tr) :
    Setter ⟨seq,oldEntries s⟩ [input s] (oldByte s s.mem) (oldByte s t.mem)
      (some (t.readReg64 .x0)) (t.mem.read64 (countAddress s)) := by
  have h := _root_.ARM64.discv5_entry_set.equal.reference s t tr entry run
  have len : (oldEntries s).length = count s := by
    simp [oldEntries,entries]
  exact Setter.single returnCode (by intro e; cases e <;> rfl) len
    (congrArg some h.1) h.2.1 h.2.2.2.1

theorem endpoint_completed {tr : List SetEndpoint.ARM64.Event}
    (entry : SetEndpoint.ARM64.Entry s)
    (run : SetEndpoint.ARM64.Completed s t tr) :
    Setter ⟨seq,oldEntries s⟩ (SetEndpoint.ARM64.requestedEntries s)
      (oldByte s s.mem) (oldByte s t.mem) (some (t.readReg64 .x0))
      (t.mem.read64 (countAddress s)) := by
  obtain ⟨h,bytes⟩ := _root_.ARM64.discv5_set_endpoint.equal.reference s t tr entry run
  exact ⟨congrArg some h.1,h.2.1,bytes⟩

end Discv5.RecordChange.ARM64
