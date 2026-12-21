import ImportedProofs.Secp256k1Sign.InitApplied
import ImportedProofs.Secp256k1Sign.RecordChangeEntryAccessARM64
import ImportedProofs.Secp256k1Sign.RecordChangeEndpointAccessARM64
import ImportedProofs.Secp256k1Sign.RecordChangeDispatchARM64

namespace Discv5.Init.ARM64

open Discv5.RecordChange.ARM64 (Incoming entry_update endpoint_update)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (window Same field)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 2600000

variable {s t : State}

theorem field_read (m : Memory) (a : Address) (n : Nat) :
    readBytes m a n = field m.read8 a n := by
  unfold readBytes
  have h := RecordBuild.ARM64.octets_read m a n
  unfold RLPBytes.ARM64.readBytes at h
  rw [h,List.map_map]
  change _ = AES128GHASH.RV64.octets m a n
  simp [Function.comp_def]

variable {m n : Arm64.Memory} {c : Config} {d : Fn} {xs : List EntrySet.Entry}

theorem incoming (h : PartialTable m (stateAddress s) c d xs)
    (keep : Same (window s.mem.read8 (stateAddress s)) (stateAt m (stateAddress s))) :
    Incoming m ⟨c.seq,xs⟩ c.key s := ⟨h.data,h.order.2,keep⟩

theorem entry_applied {item : EntrySet.Entry} {tr : List Event} (entry : Entry s)
    (run : Completed s t tr)
    (fits : (stateAddress s).toNat + 2096 ≤ 2^64)
    (apart : ∀ i < 2096, ¬(stack s).Contains (stateAddress s + BitVec.ofNat 64 i))
    (h : PartialTable m (stateAddress s) c d xs)
    (payload : input s = item)
    (before : Same (window s.mem.read8 (stateAddress s)) (stateAt m (stateAddress s)))
    (after : Same (window t.mem.read8 (stateAddress s)) (stateAt n (stateAddress s))) :
    Applied m n (stateAddress s) xs [item] (some (t.readReg64 .x0)) := by
  have ready := incoming h before
  have table : oldEntries s = xs := ready.table
  have change := entry_update (seq := 0) entry run fits apart
  rw [table,payload] at change
  exact applied change before after

theorem endpoint_applied {tr : List SetEndpoint.ARM64.Event} (entry : SetEndpoint.ARM64.Entry s)
    (run : SetEndpoint.ARM64.Completed s t tr)
    (fits : (stateAddress s).toNat + 2096 ≤ 2^64)
    (apart : ∀ i < 2096, ¬(SetEndpoint.ARM64.stack s).Contains (stateAddress s + BitVec.ofNat 64 i))
    (h : PartialTable m (stateAddress s) c d xs)
    (payload : SetEndpoint.ARM64.requestedEntries s = c.writes)
    (before : Same (window s.mem.read8 (stateAddress s)) (stateAt m (stateAddress s)))
    (after : Same (window t.mem.read8 (stateAddress s)) (stateAt n (stateAddress s))) :
    Applied m n (stateAddress s) xs c.writes (some (t.readReg64 .x0)) := by
  have ready := incoming h before
  have table : oldEntries s = xs := ready.table
  have change := endpoint_update (seq := 0) entry run fits apart
  rw [table,payload] at change
  exact applied change before after

end Discv5.Init.ARM64
