import Proofs.Discv5EntrySetX86_64SavedMemory
import Proofs.Discv5EntrySetX86_64Restore

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

set_option maxRecDepth 7000
set_option maxHeartbeats 2000000

def replaceEvents (s : Cpu) : List Event :=
  entrySearchEvents s ++ installEvents s (selected s) ++ finishTrace s

theorem replace_run {g : Grants} {s : Cpu} (entry : Entry g s) (checked : CheckedCopy)
    (same : (scan (input s).key (oldEntries s)).2 = true) :
    ∃ u t, Replay s.rip (continuation s) s (entrySearchEvents s) u ∧
      (∀ a, ¬(stack s).Contains a → u.mem.read a = s.mem.read a) ∧
      Completed s t (replaceEvents s) ∧ t.regs.rax = 0#64 ∧
      t.regs.rsp = s.regs.rsp+8#64 ∧ keptABI s t ∧
      t.mem = sampleWrite s (sampleWrite s (lengthWritten s (selected s) u.mem) (selected s) true) (selected s) false ∧
      DataFrame s t.mem := by
  obtain ⟨u,search,pc,live,index,args,dir,words,_,outside⟩ := search_from_entry entry
  have datum : DataFrame s u.mem := ⟨fun a hs _ => outside a hs⟩
  have start : Cursor s.rip 56 u := ⟨datum.caller entry,live,by simpa [searchExit,same] using pc⟩
  have fit := selected_found entry same
  obtain ⟨v,path,vpc,vlive,sp,code,mem,frame⟩ := install_run entry checked datum start args fit index dir
  have saved : ∀ i < 6, v.mem.readN (saveAddress s i) 8 = s.regs.get saves[i]! := by
    intro i hi
    rw [mem,sample_write_saved entry fit false hi,sample_write_saved entry fit true hi,
      length_write_saved entry fit hi]
    exact words i hi
  have ready : Cursor s.rip 73 v := ⟨frame.caller entry,vlive,vpc⟩
  obtain ⟨t,rest,tpc,tlive,tsp,abi,tm,rax⟩ := finish entry ready sp saved (return_word_of_frame entry frame)
  refine ⟨u,t,search,outside,⟨?_,tpc,tlive⟩,rax.trans code,tsp,abi,tm.trans mem,?_⟩
  · simpa only [replaceEvents,List.append_assoc] using search.append (path.append rest)
  · rw [tm]; exact frame

end Discv5.EntrySet.X86_64
