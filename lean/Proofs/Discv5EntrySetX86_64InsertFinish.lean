import Proofs.Discv5EntrySetX86_64InsertPrelude
import Proofs.Discv5EntrySetX86_64Restore

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

/-- A new entry with available room terminates through the native return. -/
theorem insert_run {g : Grants} {s : Cpu} (entry : Entry g s) (checked : CheckedCopy)
    (newKey : (scan (input s).key (oldEntries s)).2 = false) (room : count s < capacity) :
    ∃ t events, Completed s t events ∧ t.regs.rax = 0#64 ∧
      t.regs.rsp = s.regs.rsp+8#64 ∧ keptABI s t ∧ DataFrame s t.mem ∧
      t.mem.readSize .q (countAddress s) = BitVec.ofNat 64 (count s+1) := by
  obtain ⟨u,events,body,pc,live,sp,code,frame,counted,saved⟩ := insert_to_epilogue entry checked newKey room
  have ready : Cursor s.rip 73 u := ⟨frame.caller entry,live,pc⟩
  obtain ⟨t,tail,tpc,tlive,tsp,abi,mem,rax⟩ := finish entry ready sp saved (return_word_of_frame entry frame)
  refine ⟨t,events++finishTrace s,⟨body.append tail,tpc,tlive⟩,rax.trans code,tsp,abi,?_,?_⟩
  · rw [mem]; exact frame
  · rw [mem]; exact counted

end Discv5.EntrySet.X86_64
