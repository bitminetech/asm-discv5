import Proofs.Discv5EntrySetRISCV64ScanLoop
import Proofs.Discv5EntrySetRISCV64SlotNoWrite

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem nowrite_scan_advance {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (exit : CompareExit p initial base i .lt s)
    (inside : i < count p initial) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 2 ∧ NoWrites trace ∧ ScanHead p initial base (i+1) t := by
  obtain ⟨a,ca⟩ := exit.cursor.addAt (j := (41 : SiteIndex)) entry .x22 .x22 (BitVec.ofNat 64 i) 1
    (by simpa [prepared,Gpr.read,read_put_other] using exit.index) rfl rfl
  obtain ⟨b,cb⟩ := ca.jumpAt (j := (21 : SiteIndex)) entry (-70) rfl rfl
  refine ⟨_,_,a.append b,by rfl,by simp only [NoWrites,List.forall_mem_append,List.forall_mem_cons]; exact ⟨⟨rfl,by simp⟩,rfl,by simp⟩,cb,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [prepared,writeAdvance,jumpTo,Gpr.read,Gpr.write,read_put_other,read_put,
    exit.index,exit.length,exit.state,exit.key,exit.keySize,exit.value,exit.valueSize,BitVec.ofNat_add]
  all_goals try exact exit.memory
  intro addr readable away
  exact exit.unchanged addr readable away


private theorem nowrite_old_length (p : Placement) (s : Machine) : (oldEntries p s).length = count p s := by
  simp [oldEntries,entries]

private theorem nowrite_old_get {p : Placement} {s : Machine} {i : Nat} (fit : i < count p s) :
    (oldEntries p s)[i]'(by simpa [nowrite_old_length] using fit) = readSlot p s s i := by
  simp [oldEntries,entries]

theorem nowrite_scan_loop {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (head : ScanHead p initial base i s) (fuel : Nat)
    (enough : count p initial - i ≤ fuel) :
    let answer := scan (input p initial).key ((oldEntries p initial).drop i)
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length ≤ 180 * fuel + 1 ∧ NoWrites trace ∧
      ScanExit p initial base (i + answer.1) answer.2 t := by
  induction fuel generalizing i s with
  | zero =>
    have done : i = count p initial := by have h := head.indexBound; omega
    have empty : (oldEntries p initial).drop i = [] := List.drop_eq_nil_iff.mpr (by rw [nowrite_old_length]; omega)
    obtain ⟨run,cursor⟩ := scan_end entry head done
    simp only [empty,scan,Prod.fst,Prod.snd,Nat.add_zero]
    refine ⟨_,_,run,by simp,by simp only [NoWrites,List.forall_mem_cons]; exact ⟨rfl,by simp⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [finalSite,done] using cursor
    all_goals try simp [jumpTo,read_put_other,head.index,head.length,head.state,head.key,
      head.keySize,head.value,head.valueSize]
    all_goals try exact head.memory
    exact head.unchanged
  | succ fuel ih =>
    by_cases done : i = count p initial
    · have empty : (oldEntries p initial).drop i = [] := List.drop_eq_nil_iff.mpr (by rw [nowrite_old_length]; omega)
      obtain ⟨run,cursor⟩ := scan_end entry head done
      simp only [empty,scan,Prod.fst,Prod.snd,Nat.add_zero]
      refine ⟨_,_,run,by simp,by simp only [NoWrites,List.forall_mem_cons]; exact ⟨rfl,by simp⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa [finalSite,done] using cursor
      all_goals try simp [jumpTo,read_put_other,head.index,head.length,head.state,head.key,
        head.keySize,head.value,head.valueSize]
      all_goals try exact head.memory
      exact head.unchanged
    · have inside : i < count p initial := by have h := head.indexBound; omega
      have drop : (oldEntries p initial).drop i = readSlot p initial initial i :: (oldEntries p initial).drop (i+1) := by
        rw [List.drop_eq_getElem_cons (show i < (oldEntries p initial).length by rw [nowrite_old_length]; exact inside)]
        rw [nowrite_old_get inside]
      obtain ⟨trace,u,run,len,writeTrace,comp⟩ := nowrite_compare_slot entry head inside
      cases result : keyScan (readSlot p initial initial i).key (input p initial).key with
      | lt =>
        have comp' : CompareExit p initial base i .lt u := by simpa [result] using comp
        obtain ⟨more,v,advance,lenMore,writeMore,next⟩ := nowrite_scan_advance entry comp' inside
        obtain ⟨last,t,finish,lenLast,writeLast,exit⟩ := ih next (by omega)
        refine ⟨trace ++ more ++ last,t,(run.append advance).append finish,by simp only [List.length_append]; omega,by
          intro e member
          rcases List.mem_append.mp member with left | right
          · rcases List.mem_append.mp left with a | b
            · exact writeTrace e a
            · exact writeMore e b
          · exact writeLast e right,?_⟩
        simpa [drop,scan,result,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using exit
      | eq =>
        have comp' : CompareExit p initial base i .eq u := by simpa [result] using comp
        simp only [drop,scan,result,Prod.fst,Prod.snd,Nat.add_zero]
        refine ⟨trace,u,run,by omega,writeTrace,?_,comp'.index,comp'.length,comp'.state,comp'.key,comp'.keySize,
          comp'.value,comp'.valueSize,comp'.memory,comp'.unchanged⟩
        simpa [finalSite,resultSite] using comp'.cursor
      | gt =>
        have comp' : CompareExit p initial base i .gt u := by simpa [result] using comp
        simp only [drop,scan,result,Prod.fst,Prod.snd,Nat.add_zero]
        refine ⟨trace,u,run,by omega,writeTrace,?_,comp'.index,comp'.length,comp'.state,comp'.key,comp'.keySize,
          comp'.value,comp'.valueSize,comp'.memory,comp'.unchanged⟩
        simpa [finalSite,resultSite,show i ≠ count p initial by omega] using comp'.cursor



end Discv5.EntrySet.RISCV64
