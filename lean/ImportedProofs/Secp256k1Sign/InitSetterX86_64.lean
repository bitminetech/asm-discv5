import ImportedProofs.Secp256k1Sign.InitApplied
import ImportedProofs.Secp256k1Sign.RecordChangeEntryAccessX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeEndpointAccessX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeDispatchX86_64

namespace Discv5.Init.X86_64

open Discv5.RecordChange.X86_64 (Incoming entry_update endpoint_update)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (window Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 2600000

variable {s t : Cpu} {g : Grants}

variable {m n : Arm64.Memory} {c : Config} {d : Fn} {xs : List EntrySet.Entry}

theorem incoming (h : PartialTable m (stateAddress s) c d xs)
    (keep : Same (window s.mem.read (stateAddress s)) (stateAt m (stateAddress s))) :
    Incoming m ⟨c.seq,xs⟩ c.key s := ⟨h.data,h.order.2,keep⟩

theorem entry_applied {item : EntrySet.Entry} {tr : List Event} (entry : Entry g s)
    (run : Completed s t tr)
    (fits : (stateAddress s).toNat + 2096 ≤ 2^64)
    (apart : ∀ i < 2096, ¬(stack s).Contains (stateAddress s + BitVec.ofNat 64 i))
    (h : PartialTable m (stateAddress s) c d xs)
    (payload : input s = item)
    (before : Same (window s.mem.read (stateAddress s)) (stateAt m (stateAddress s)))
    (after : Same (window t.mem.read (stateAddress s)) (stateAt n (stateAddress s))) :
    Applied m n (stateAddress s) xs [item] (some t.regs.rax) := by
  have ready := incoming h before
  have table : oldEntries s = xs := ready.table
  have change := entry_update (seq := 0) entry run fits apart
  rw [table,payload] at change
  exact applied change before after

theorem endpoint_applied {tr : List SetEndpoint.X86_64.Event} (entry : SetEndpoint.X86_64.Entry g s)
    (run : SetEndpoint.X86_64.Completed g s t tr)
    (fits : (stateAddress s).toNat + 2096 ≤ 2^64)
    (apart : ∀ i < 2096, ¬(SetEndpoint.X86_64.stack s).Contains (stateAddress s + BitVec.ofNat 64 i))
    (h : PartialTable m (stateAddress s) c d xs)
    (payload : SetEndpoint.X86_64.requestedEntries s = c.writes)
    (before : Same (window s.mem.read (stateAddress s)) (stateAt m (stateAddress s)))
    (after : Same (window t.mem.read (stateAddress s)) (stateAt n (stateAddress s))) :
    Applied m n (stateAddress s) xs c.writes (some t.regs.rax) := by
  have ready := incoming h before
  have table : oldEntries s = xs := ready.table
  have change := endpoint_update (seq := 0) entry run fits apart
  rw [table,payload] at change
  exact applied change before after

end Discv5.Init.X86_64
