import ImportedProofs.Secp256k1Sign.RecordChangeStaging
import ImportedProofs.Secp256k1Sign.RecordChangeUpdateARM64

namespace Discv5.RecordChange.ARM64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (Staged slots window read_count off_table)
open Discv5.EntrySet.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {s t : State} {seq : UInt64}

theorem slot_view (s : State) (m : Memory) :
    oldByte s m = slots (window m.read8 (stateAddress s)) := by
  funext i j
  simp only [oldByte,slotAddress,tableAddress,EntrySet.entriesOffset,EntrySet.slotSize,
    slots,window,BitVec.ofNat_add,← BitVec.add_assoc,Nat.mul_comm 96 i]
  apply UInt8.toBitVec_inj.mp; simp

theorem count_view (s t : State) (j : Nat) (hj : j < 8) :
    window t.mem.read8 (stateAddress s) (496+j) = Action.littleByte (t.mem.read64 (countAddress s)) j := by
  rw [window,BitVec.ofNat_add,← BitVec.add_assoc]
  exact read_count t.mem (countAddress s) j hj

theorem entry_staged {tr : List Event} (entry : Entry s)
    (run : Completed s t tr)
    (fits : (stateAddress s).toNat + 2096 ≤ 2^64)
    (apart : ∀ i < 2096, ¬(stack s).Contains (stateAddress s + BitVec.ofNat 64 i)) :
    Staged ⟨seq,oldEntries s⟩ [input s]
      (window s.mem.read8 (stateAddress s)) (window t.mem.read8 (stateAddress s))
      (some (t.readReg64 .x0)) := by
  have update := entry_completed (seq := seq) entry run
  rw [slot_view,slot_view] at update
  refine ⟨_,update,count_view s t,?_⟩
  intro i hi off
  have frame := (_root_.ARM64.discv5_entry_set.equal.reference s t tr entry run).2.2.2.2
  exact Crypto.ARM64.Imported.read8_of_cell _ (frame _ (apart i hi) (off_table fits i hi off))

theorem endpoint_staged {tr : List SetEndpoint.ARM64.Event} (entry : SetEndpoint.ARM64.Entry s)
    (run : SetEndpoint.ARM64.Completed s t tr)
    (fits : (stateAddress s).toNat + 2096 ≤ 2^64)
    (apart : ∀ i < 2096, ¬(SetEndpoint.ARM64.stack s).Contains (stateAddress s + BitVec.ofNat 64 i)) :
    Staged ⟨seq,oldEntries s⟩ (SetEndpoint.ARM64.requestedEntries s)
      (window s.mem.read8 (stateAddress s)) (window t.mem.read8 (stateAddress s))
      (some (t.readReg64 .x0)) := by
  have update := endpoint_completed (seq := seq) entry run
  rw [slot_view,slot_view] at update
  refine ⟨_,update,count_view s t,?_⟩
  intro i hi off
  have frame := (_root_.ARM64.discv5_set_endpoint.equal.reference s t tr entry run).1.2.2.2.outside
  exact Crypto.ARM64.Imported.read8_of_cell _ (frame _ (apart i hi) (off_table fits i hi off))

end Discv5.RecordChange.ARM64
