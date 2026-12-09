import Proofs.Discv5EntrySetX86_64SearchRun
import Proofs.Discv5EntrySetX86_64Restore
import Proofs.Discv5EntrySetX86_64Status

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

set_option maxRecDepth 7000
set_option maxHeartbeats 2000000

def fullEvents (s : Cpu) : List Event :=
  let append := (scan (input s).key (oldEntries s)).1 = count s
  entrySearchEvents s ++
    [.caller ⟨sitePC s.rip (capacitySite append),5,some (frame s,8),none⟩,
      marked s.rip (capacityBranch append),marked s.rip 72] ++ finishTrace s

/-- A full table rejects a new key without changing any caller-owned byte. -/
theorem full_run {g : Grants} {s : Cpu} (entry : Entry g s)
    (full : count s = capacity) (newKey : (scan (input s).key (oldEntries s)).2 = false) :
    ∃ t, Completed s t (fullEvents s) ∧ t.regs.rax = 1#64 ∧
      t.regs.rsp = s.regs.rsp+8#64 ∧ keptABI s t ∧
      ∀ a, ¬(stack s).Contains a → t.mem.read a = s.mem.read a := by
  obtain ⟨u,search,pc,live,index,args,dir,words,counted,outside⟩ := search_from_entry entry
  let append := (scan (input s).key (oldEntries s)).1 = count s
  have start : Cursor s.rip (capacitySite append) u := by
    refine ⟨(show DataFrame s u.mem from ⟨fun a hs _ => outside a hs⟩).caller entry,live,?_⟩
    simpa [searchExit,capacitySite,append,newKey] using pc
  let v := capacityChoice s.rip u append
  have space : 16#64 ≤ u.mem.readSize .q u.regs.rsp := by
    rw [args.sp,counted,full]
    decide
  have vpc : v.rip = sitePC s.rip 72 := by simp [v,capacityChoice,space]
  have branch := capacity_check entry append start
  rw [args.sp] at branch
  have vc : Cursor s.rip 72 v := ⟨start.loaded,live,vpc⟩
  let w := movePC v .rax 1#64 (sitePC s.rip 73)
  have status := full_status entry vc
  have wc : Cursor s.rip 73 w := ⟨start.loaded,live,rfl⟩
  have returnWord : w.mem.readSize .q s.regs.rsp = continuation s := by
    change u.mem.readN s.regs.rsp 8 = s.mem.readN s.regs.rsp 8
    apply Mem.readN_congr
    intro i hi
    apply outside
    intro hit
    have retHit : (returnSlot s).Contains (s.regs.rsp + BitVec.ofNat 64 i) :=
      offset_in (entry.readValid (returnSlot s) (by simp [readRegions])) hi
    exact entry.stackApart (returnSlot s) (by simp) _ hit retHit
  obtain ⟨t,rest,tpc,tlive,tsp,abi,mem,code⟩ := finish entry wc args.sp words returnWord
  refine ⟨t,⟨?_,tpc,tlive⟩,?_,tsp,abi,?_⟩
  · simpa only [fullEvents,List.append_assoc] using search.append (branch.append (status.append rest))
  · exact code
  · intro a ha
    rw [mem]
    exact outside a ha

end Discv5.EntrySet.X86_64
