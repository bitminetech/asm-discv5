import ImportedProofs.Secp256k1Sign.RecordChangeHandoff
import ImportedProofs.Secp256k1Sign.RecordChangeStageARM64
import ImportedProofs.Secp256k1Sign.RecordReadARM64

namespace Discv5.RecordChange.ARM64

open Discv5.Baseline (Address)
open Discv5.RecordBuild (location slot)
open Discv5.RecordBuild.Change (field row Rows rows rows_enr Update)
open Discv5.EntrySet.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {s t : State}

private theorem field_read (m : Memory) (a : Address) (n : Nat) :
    readBytes m a n = field m.read8 a n := by
  unfold readBytes
  have h := RecordBuild.ARM64.octets_read m a n
  unfold RLPBytes.ARM64.readBytes at h
  rw [h,List.map_map]
  change _ = AES128GHASH.RV64.octets m a n
  simp [Function.comp_def]

theorem read_row (s t : State) (i : Nat) :
    readSlot s t.mem i = row t.mem.read8 (location (stateAddress s) i) := by
  have addr : slotAddress s i = location (stateAddress s) i := by
    simp only [slotAddress,tableAddress,location,slot,BitVec.ofNat_add,← BitVec.add_assoc]
  simp [readSlot,oldByte,field_read,addr,row,EntrySet.keyOffset,EntrySet.valueOffset]

theorem entry_rows {tr : List Event} (entry : Entry s)
    (run : Completed s t tr) :
    Rows t.mem.read8 (stateAddress s) (EntrySet.update (oldEntries s) (input s)).2 := by
  have h := _root_.ARM64.discv5_entry_set.equal.reference s t tr entry run
  exact rows_enr (read_row s t) h.2.2.1

theorem endpoint_rows {tr : List SetEndpoint.ARM64.Event} (entry : SetEndpoint.ARM64.Entry s)
    (run : SetEndpoint.ARM64.Completed s t tr) :
    Rows t.mem.read8 (stateAddress s) (SetEndpoint.update (oldEntries s) (SetEndpoint.ARM64.requestedEntries s)).2 := by
  have h := _root_.ARM64.discv5_set_endpoint.equal.reference s t tr entry run
  exact rows (read_row s t) h.1.2.2.1

variable {seq : UInt64}

theorem entry_update {tr : List Event} (entry : Entry s)
    (run : Completed s t tr)
    (fits : (stateAddress s).toNat + 2096 ≤ 2^64)
    (apart : ∀ i < 2096, ¬(stack s).Contains (stateAddress s + BitVec.ofNat 64 i)) :
    Update ⟨seq,oldEntries s⟩ [input s]
      s.mem.read8 t.mem.read8 (stateAddress s)
      (some (t.readReg64 .x0)) := by
  refine ⟨entry_staged entry run fits apart,?_⟩
  simp only [RecordBuild.Change.next,RecordBuild.Change.singleton]
  exact entry_rows entry run

theorem endpoint_update {tr : List SetEndpoint.ARM64.Event} (entry : SetEndpoint.ARM64.Entry s)
    (run : SetEndpoint.ARM64.Completed s t tr)
    (fits : (stateAddress s).toNat + 2096 ≤ 2^64)
    (apart : ∀ i < 2096, ¬(SetEndpoint.ARM64.stack s).Contains (stateAddress s + BitVec.ofNat 64 i)) :
    Update ⟨seq,oldEntries s⟩ (SetEndpoint.ARM64.requestedEntries s)
      s.mem.read8 t.mem.read8 (stateAddress s)
      (some (t.readReg64 .x0)) := by
  refine ⟨endpoint_staged entry run fits apart,?_⟩
  exact endpoint_rows entry run

end Discv5.RecordChange.ARM64
