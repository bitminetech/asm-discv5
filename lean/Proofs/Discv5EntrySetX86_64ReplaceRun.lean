import Proofs.Discv5EntrySetX86_64SearchRun
import Proofs.Discv5EntrySetX86_64InstallRun

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

set_option maxRecDepth 7000
set_option maxHeartbeats 2000000

def selected (s : Cpu) : Nat := (scan (input s).key (oldEntries s)).1

theorem selected_found {g : Grants} {s : Cpu} (entry : Entry g s)
    (same : (scan (input s).key (oldEntries s)).2 = true) : selected s < capacity := by
  have found := (scan_same (input s).key (oldEntries s)).mp same
  have length : (oldEntries s).length = count s := by simp [oldEntries,entries]
  have inside : selected s < count s := by
    apply Classical.byContradiction
    intro no
    have empty : (oldEntries s)[selected s]? = none := List.getElem?_eq_none (by omega)
    change ((oldEntries s)[selected s]?).map Discv5.EntrySet.Entry.key = some (input s).key at found
    rw [empty] at found
    contradiction
  exact Nat.lt_of_lt_of_le inside entry.countBound

/-- The replacement path reaches its epilogue with the exact two payload copies. -/
theorem replace_to_epilogue {g : Grants} {s : Cpu} (entry : Entry g s) (checked : CheckedCopy)
    (same : (scan (input s).key (oldEntries s)).2 = true) :
    ∃ u t, Replay s.rip (continuation s) s (entrySearchEvents s) u ∧
      Replay s.rip (continuation s) u (installEvents s (selected s)) t ∧
      t.rip = sitePC s.rip 73 ∧ t.ms = none ∧ t.regs.rsp = frame s ∧ t.regs.rax = 0#64 ∧
      t.mem = sampleWrite s (sampleWrite s (lengthWritten s (selected s) u.mem) (selected s) true) (selected s) false ∧
      DataFrame s t.mem := by
  obtain ⟨u,search,pc,live,index,args,dir,_,_,outside⟩ := search_from_entry entry
  have datum : DataFrame s u.mem := ⟨fun a hs _ => outside a hs⟩
  have start : Cursor s.rip 56 u := ⟨datum.caller entry,live,by simpa [searchExit,same] using pc⟩
  obtain ⟨t,path,tpc,tlive,sp,code,mem,frame⟩ :=
    install_run entry checked datum start args (selected_found entry same) index dir
  exact ⟨u,t,search,path,tpc,tlive,sp,code,mem,frame⟩

end Discv5.EntrySet.X86_64
