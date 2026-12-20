import ImportedProofs.Secp256k1Sign.RecordChangeStaging
import ImportedProofs.Secp256k1Sign.RecordChangeUpdateX86_64
import Proofs.X86_64.Memory64

namespace Discv5.RecordChange.X86_64

open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (Staged slots window read_count off_table)
open Discv5.EntrySet.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {s t : Cpu} {g : Grants} {seq : UInt64}

theorem slot_view (s : Cpu) (m : Mem) :
    slotByte s m = slots (window m.read (stateAddress s)) := by
  funext i j
  simp only [slotByte,slotAddress,entriesAddress,EntrySet.entriesOffset,EntrySet.slotSize,
    slots,window,BitVec.ofNat_add,← BitVec.add_assoc,Nat.mul_comm i 96]

theorem count_view (s t : Cpu) (j : Nat) (hj : j < 8) :
    window t.mem.read (stateAddress s) (496+j) = Action.littleByte (t.mem.readSize .q (countAddress s)) j := by
  rw [window,BitVec.ofNat_add,← BitVec.add_assoc,byteView_read64]
  exact read_count (byteView t.mem) (countAddress s) j hj

theorem entry_staged {tr : List Event} (entry : Entry g s)
    (run : Completed s t tr)
    (fits : (stateAddress s).toNat + 2096 ≤ 2^64)
    (apart : ∀ i < 2096, ¬(stack s).Contains (stateAddress s + BitVec.ofNat 64 i)) :
    Staged ⟨seq,oldEntries s⟩ [input s]
      (window s.mem.read (stateAddress s)) (window t.mem.read (stateAddress s))
      (some t.regs.rax) := by
  have update := entry_completed (seq := seq) entry run
  rw [slot_view,slot_view] at update
  refine ⟨_,update,count_view s t,?_⟩
  intro i hi off
  have frame := (_root_.X86_64.discv5_entry_set.equal.reference.1 g s t tr entry run).2.2.2.2
  exact frame _ (apart i hi) (off_table fits i hi off)

theorem endpoint_staged {tr : List SetEndpoint.X86_64.Event} (entry : SetEndpoint.X86_64.Entry g s)
    (run : SetEndpoint.X86_64.Completed g s t tr)
    (fits : (stateAddress s).toNat + 2096 ≤ 2^64)
    (apart : ∀ i < 2096, ¬(SetEndpoint.X86_64.stack s).Contains (stateAddress s + BitVec.ofNat 64 i)) :
    Staged ⟨seq,oldEntries s⟩ (SetEndpoint.X86_64.requestedEntries s)
      (window s.mem.read (stateAddress s)) (window t.mem.read (stateAddress s))
      (some t.regs.rax) := by
  have update := endpoint_completed (seq := seq) entry run
  rw [slot_view,slot_view] at update
  refine ⟨_,update,count_view s t,?_⟩
  intro i hi off
  have frame := (_root_.X86_64.discv5_set_endpoint.equal.reference g s t tr entry run).1.2.2.2
  exact frame _ (apart i hi) (off_table fits i hi off)

end Discv5.RecordChange.X86_64
