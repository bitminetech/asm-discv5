import ImportedProofs.Secp256k1Sign.RecordChangeHandoff
import ImportedProofs.Secp256k1Sign.RecordChangeStageX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.Baseline (Address)
open Discv5.RecordBuild (location slot)
open Discv5.RecordBuild.Change (field row Rows rows rows_enr Update)
open Discv5.EntrySet.X86_64
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {s t : Cpu} {g : Grants}

theorem read_row (s t : Cpu) (i : Nat) :
    readSlot s t.mem i = row t.mem.read (location (stateAddress s) i) := by
  have addr : slotAddress s i = location (stateAddress s) i := by
    simp only [slotAddress,entriesAddress,location,slot,BitVec.ofNat_add,← BitVec.add_assoc,Nat.mul_comm i EntrySet.slotSize]
  simp [readSlot,slotByte,addr,row,EntrySet.keyOffset,EntrySet.valueOffset]
  exact ⟨rfl,rfl⟩

theorem entry_rows {tr : List Event} (entry : Entry g s)
    (run : Completed s t tr) :
    Rows t.mem.read (stateAddress s) (EntrySet.update (oldEntries s) (input s)).2 := by
  have h := _root_.X86_64.discv5_entry_set.equal.reference.1 g s t tr entry run
  exact rows_enr (read_row s t) h.2.2.1

theorem endpoint_rows {tr : List SetEndpoint.X86_64.Event} (entry : SetEndpoint.X86_64.Entry g s)
    (run : SetEndpoint.X86_64.Completed g s t tr) :
    Rows t.mem.read (stateAddress s) (SetEndpoint.update (oldEntries s) (SetEndpoint.X86_64.requestedEntries s)).2 := by
  have h := _root_.X86_64.discv5_set_endpoint.equal.reference g s t tr entry run
  exact rows (read_row s t) h.1.2.2.1

variable {seq : UInt64}

theorem entry_update {tr : List Event} (entry : Entry g s)
    (run : Completed s t tr)
    (fits : (stateAddress s).toNat + 2096 ≤ 2^64)
    (apart : ∀ i < 2096, ¬(stack s).Contains (stateAddress s + BitVec.ofNat 64 i)) :
    Update ⟨seq,oldEntries s⟩ [input s]
      s.mem.read t.mem.read (stateAddress s)
      (some t.regs.rax) := by
  refine ⟨entry_staged entry run fits apart,?_⟩
  simp only [RecordBuild.Change.next,RecordBuild.Change.singleton]
  exact entry_rows entry run

theorem endpoint_update {tr : List SetEndpoint.X86_64.Event} (entry : SetEndpoint.X86_64.Entry g s)
    (run : SetEndpoint.X86_64.Completed g s t tr)
    (fits : (stateAddress s).toNat + 2096 ≤ 2^64)
    (apart : ∀ i < 2096, ¬(SetEndpoint.X86_64.stack s).Contains (stateAddress s + BitVec.ofNat 64 i)) :
    Update ⟨seq,oldEntries s⟩ (SetEndpoint.X86_64.requestedEntries s)
      s.mem.read t.mem.read (stateAddress s)
      (some t.regs.rax) := by
  refine ⟨endpoint_staged entry run fits apart,?_⟩
  exact endpoint_rows entry run

end Discv5.RecordChange.X86_64
