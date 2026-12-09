import Proofs.Discv5EntrySetX86_64Prologue

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

set_option maxRecDepth 7000
set_option maxHeartbeats 2000000

def searchExit (s : Cpu) : Site :=
  let selected := scan (input s).key (oldEntries s)
  if selected.2 then 56 else if selected.1 = count s then 37 else 40

def entrySearchEvents (s : Cpu) : List Event :=
  prologueEvents s ++ searchEvents s ++ scanRetirement s (input s).key 0 (oldEntries s)

theorem search_from_entry {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∃ t, Replay s.rip (continuation s) s (entrySearchEvents s) t ∧
      t.rip = sitePC s.rip (searchExit s) ∧ t.ms = none ∧
      t.regs.r15 = BitVec.ofNat 64 (scan (input s).key (oldEntries s)).1 ∧
      LiveArguments s t ∧ t.flags.df = false ∧
      (∀ i < 6, t.mem.readN (saveAddress s i) 8 = s.regs.get saves[i]!) ∧
      t.mem.readSize .q (frame s) = BitVec.ofNat 64 (count s) ∧
      ∀ a, ¬(stack s).Contains a → t.mem.read a = s.mem.read a := by
  obtain ⟨a,first,at12,args,dir,outside,saved⟩ := prologue entry
  obtain ⟨data,expected,second,ready,live,searchDir,words,retained⟩ := start_search entry at12 args dir outside saved
  obtain ⟨t,scanned,pc,alive,mem,index,r1,r2,r3,r4,r5,r6,df⟩ :=
    scan_table entry data (count s) ready (by omega) (by omega)
  rw [expected] at scanned pc index
  simp only [List.drop_zero,Nat.zero_add] at scanned pc index
  have arguments : LiveArguments s t :=
    ⟨r6.trans live.sp,r1.trans live.state,r2.trans live.key,r3.trans live.keyLen,
      r4.trans live.value,r5.trans live.valLen⟩
  refine ⟨t,?_,?_,alive,index,arguments,df.trans searchDir,?_,?_,?_⟩
  · simpa only [entrySearchEvents,List.append_assoc] using first.append (second.append scanned)
  · exact pc
  · rw [mem]; exact words
  · rw [mem,← live.sp]
    exact ready.available
  · intro addr h
    rw [mem]
    exact retained addr h

end Discv5.EntrySet.X86_64
