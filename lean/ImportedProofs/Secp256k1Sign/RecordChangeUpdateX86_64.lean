import ImportedProofs.Secp256k1Sign.RecordChangeSetter
import Equal.Discv5EntrySetX86_64
import Equal.Discv5SetEndpointX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.Baseline (Address)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change (Setter)
open Discv5.EntrySet.X86_64

set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

variable {s t : X86.Cpu} {g : Grants} {seq : UInt64}

theorem entry_completed {tr : List Event} (entry : Entry g s)
    (run : Completed s t tr) :
    Setter ⟨seq,oldEntries s⟩ [input s] (slotByte s s.mem) (slotByte s t.mem)
      (some t.regs.rax) (t.mem.readSize .q (countAddress s)) := by
  have h := _root_.X86_64.discv5_entry_set.equal.reference.1 g s t tr entry run
  have len : (oldEntries s).length = count s := by
    simp [oldEntries,entries]
  exact Setter.single returnCode (by intro e; cases e <;> rfl) len
    (congrArg some h.1) h.2.1 h.2.2.2.1

theorem endpoint_completed {tr : List SetEndpoint.X86_64.Event}
    (entry : SetEndpoint.X86_64.Entry g s)
    (run : SetEndpoint.X86_64.Completed g s t tr) :
    Setter ⟨seq,oldEntries s⟩ (SetEndpoint.X86_64.requestedEntries s)
      (slotByte s s.mem) (slotByte s t.mem) (some t.regs.rax)
      (t.mem.readSize .q (countAddress s)) := by
  obtain ⟨h,bytes⟩ := _root_.X86_64.discv5_set_endpoint.equal.reference g s t tr entry run
  exact ⟨congrArg some h.1,h.2.1,bytes⟩

end Discv5.RecordChange.X86_64
