import Proofs.Discv5EntrySetRISCV64CompareLoop

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

theorem scan_advance {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (exit : CompareExit p initial base i .lt s)
    (inside : i < count p initial) :
    ∃ trace t, Replay base (link initial) s trace t ∧ ScanHead p initial base (i+1) t := by
  obtain ⟨a,ca⟩ := exit.cursor.addAt (j := (41 : SiteIndex)) entry .x22 .x22 (BitVec.ofNat 64 i) 1
    (by simpa [prepared,Gpr.read,read_put_other] using exit.index) rfl rfl
  obtain ⟨b,cb⟩ := ca.jumpAt (j := (21 : SiteIndex)) entry (-70) rfl rfl
  refine ⟨_,_,a.append b,cb,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [prepared,writeAdvance,jumpTo,Gpr.read,Gpr.write,read_put_other,read_put,
    exit.index,exit.length,exit.state,exit.key,exit.keySize,exit.value,exit.valueSize,BitVec.ofNat_add]
  all_goals try exact exit.memory
  intro addr readable away
  exact exit.unchanged addr readable away


def finalSite (initial : Machine) (p : Placement) (index : Nat) (same : Bool) : SiteIndex :=
  if same then 60 else if index = count p initial then 42 else 45

structure ScanExit (p : Placement) (initial : Machine) (base : Address) (index : Nat) (same : Bool)
    (s : Machine) : Prop where
  cursor : Cursor p initial base (finalSite initial p index same) s
  index : s.regs.get? .x22 = some (BitVec.ofNat 64 index)
  length : s.regs.get? .x23 = some (mappedBytes (view p initial) (countAddress initial) 8)
  state : s.regs.get? .x9 = some (stateAddress initial)
  key : s.regs.get? .x18 = some (keyLoan initial).base
  keySize : s.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan initial).size)
  value : s.regs.get? .x20 = some (valueLoan initial).base
  valueSize : s.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan initial).size)
  memory : s.mem = (spillMemory p initial 13).mem
  unchanged : ∀ a, Readable initial a → ¬(stack initial).Contains a →
    (view p s).byteAt a = (view p initial).byteAt a

private theorem old_length (p : Placement) (s : Machine) : (oldEntries p s).length = count p s := by
  simp [oldEntries,entries]

private theorem old_get {p : Placement} {s : Machine} {i : Nat} (fit : i < count p s) :
    (oldEntries p s)[i]'(by simpa [old_length] using fit) = readSlot p s s i := by
  simp [oldEntries,entries]

theorem scan_loop {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (head : ScanHead p initial base i s) (fuel : Nat)
    (enough : count p initial - i ≤ fuel) :
    let answer := scan (input p initial).key ((oldEntries p initial).drop i)
    ∃ trace t, Replay base (link initial) s trace t ∧
      ScanExit p initial base (i + answer.1) answer.2 t := by
  induction fuel generalizing i s with
  | zero =>
    have done : i = count p initial := by have h := head.indexBound; omega
    have empty : (oldEntries p initial).drop i = [] := List.drop_eq_nil_iff.mpr (by rw [old_length]; omega)
    obtain ⟨run,cursor⟩ := scan_end entry head done
    simp only [empty,scan,Prod.fst,Prod.snd,Nat.add_zero]
    refine ⟨_,_,run,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [finalSite,done] using cursor
    all_goals try simp [jumpTo,read_put_other,head.index,head.length,head.state,head.key,
      head.keySize,head.value,head.valueSize]
    all_goals try exact head.memory
    exact head.unchanged
  | succ fuel ih =>
    by_cases done : i = count p initial
    · have empty : (oldEntries p initial).drop i = [] := List.drop_eq_nil_iff.mpr (by rw [old_length]; omega)
      obtain ⟨run,cursor⟩ := scan_end entry head done
      simp only [empty,scan,Prod.fst,Prod.snd,Nat.add_zero]
      refine ⟨_,_,run,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa [finalSite,done] using cursor
      all_goals try simp [jumpTo,read_put_other,head.index,head.length,head.state,head.key,
        head.keySize,head.value,head.valueSize]
      all_goals try exact head.memory
      exact head.unchanged
    · have inside : i < count p initial := by have h := head.indexBound; omega
      have drop : (oldEntries p initial).drop i = readSlot p initial initial i :: (oldEntries p initial).drop (i+1) := by
        rw [List.drop_eq_getElem_cons (show i < (oldEntries p initial).length by rw [old_length]; exact inside)]
        rw [old_get inside]
      obtain ⟨trace,u,run,comp⟩ := compare_slot entry head inside
      cases result : keyScan (readSlot p initial initial i).key (input p initial).key with
      | lt =>
        have comp' : CompareExit p initial base i .lt u := by simpa [result] using comp
        obtain ⟨more,v,advance,next⟩ := scan_advance entry comp' inside
        obtain ⟨last,t,finish,exit⟩ := ih next (by omega)
        refine ⟨trace ++ more ++ last,t,(run.append advance).append finish,?_⟩
        simpa [drop,scan,result,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using exit
      | eq =>
        have comp' : CompareExit p initial base i .eq u := by simpa [result] using comp
        simp only [drop,scan,result,Prod.fst,Prod.snd,Nat.add_zero]
        refine ⟨trace,u,run,?_,comp'.index,comp'.length,comp'.state,comp'.key,comp'.keySize,
          comp'.value,comp'.valueSize,comp'.memory,comp'.unchanged⟩
        simpa [finalSite,resultSite] using comp'.cursor
      | gt =>
        have comp' : CompareExit p initial base i .gt u := by simpa [result] using comp
        simp only [drop,scan,result,Prod.fst,Prod.snd,Nat.add_zero]
        refine ⟨trace,u,run,?_,comp'.index,comp'.length,comp'.state,comp'.key,comp'.keySize,
          comp'.value,comp'.valueSize,comp'.memory,comp'.unchanged⟩
        simpa [finalSite,resultSite,show i ≠ count p initial by omega] using comp'.cursor


/-- Native scanning reaches the reference insertion index and match result. -/
theorem scan_from_entry {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧
      ScanExit p s base (insertionIndex (oldEntries p s) (input p s).key)
        (scan (input p s).key (oldEntries p s)).2 t := by
  obtain ⟨start,u,run,head⟩ := initial_head entry
  obtain ⟨rest,t,follow,exit⟩ := scan_loop entry head (count p s) (by omega)
  simp only [List.drop_zero,Nat.zero_add] at exit
  rw [scan_index] at exit
  exact ⟨_,t,run.append follow,exit⟩

end Discv5.EntrySet.RISCV64
