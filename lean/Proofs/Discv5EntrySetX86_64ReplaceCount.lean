import Proofs.Discv5EntrySetX86_64Universal
import Proofs.Discv5EntrySetX86_64CountMemory

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

theorem replacement_count {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (same : (scan (input s).key (oldEntries s)).2 = true)
    (done : Completed s t events) :
    t.mem.readSize .q (countAddress s) = BitVec.ofNat 64 (update (oldEntries s) (input s)).2.length := by
  obtain ⟨u,v,_,outside,complete,_,_,_,mem,_⟩ := replace_run entry _root_.X86_64.discv5_copy.equal same
  obtain ⟨rfl,_⟩ := completed_unique entry done complete
  have fit := selected_found entry same
  rw [mem,sample_write_count entry _ fit false,sample_write_count entry _ fit true,
    length_write_count entry _ fit,count_of_stack_frame entry outside]
  have outcome := outcome_native s
  rw [same] at outcome
  simp only [if_true] at outcome
  unfold update
  rw [outcome]
  simp [oldEntries,entries,count,BitVec.ofNat_toNat]

end Discv5.EntrySet.X86_64
