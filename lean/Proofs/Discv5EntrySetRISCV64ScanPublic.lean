import Proofs.Discv5EntrySetRISCV64ProbePublic
import Proofs.Discv5EntrySetRISCV64ScanLoopCount

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def slotPublicTrace (p : Placement) (s : Machine) (base : Address) (i : Nat) : List Access :=
  (probeSetupTrace s base ++ [slotLengthEvent s base i,observation s base 27,observation s base 28]) ++
    comparisonTrace p s base i 0 ((keyLoan s).size+1)

def scanPublicTrace (p : Placement) (s : Machine) (base : Address) (i : Nat) : Nat → List Access
  | 0 => [observation s base 21]
  | fuel+1 => if i < count p s then
      slotPublicTrace p s base i ++
        (if keyScan (readSlot p s s i).key (input p s).key = .lt then
          [observation s base 40,observation s base 41] ++ scanPublicTrace p s base (i+1) fuel else [])
    else [observation s base 21]

theorem public_scan_advance {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (exit : CompareExit p initial base i .lt s)
    (inside : i < count p initial) :
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length = 2 ∧ trace = [observation initial base 40,observation initial base 41] ∧ ScanHead p initial base (i+1) t := by
  obtain ⟨a,ca⟩ := exit.cursor.addAt (j := (41 : SiteIndex)) entry .x22 .x22 (BitVec.ofNat 64 i) 1
    (by simpa [prepared,Gpr.read,read_put_other] using exit.index) rfl rfl
  obtain ⟨b,cb⟩ := ca.jumpAt (j := (21 : SiteIndex)) entry (-70) rfl rfl
  refine ⟨_,_,a.append b,by rfl,by congr 1 <;> first | exact plain_compare_event _ _ base 40 (by decide) | exact plain_compare_event _ _ base 41 (by decide),cb,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [prepared,writeAdvance,jumpTo,Gpr.read,Gpr.write,read_put_other,read_put,
    exit.index,exit.length,exit.state,exit.key,exit.keySize,exit.value,exit.valueSize,BitVec.ofNat_add]
  all_goals try exact exit.memory
  intro addr readable away
  exact exit.unchanged addr readable away


private theorem public_old_length (p : Placement) (s : Machine) : (oldEntries p s).length = count p s := by
  simp [oldEntries,entries]

private theorem public_old_get {p : Placement} {s : Machine} {i : Nat} (fit : i < count p s) :
    (oldEntries p s)[i]'(by simpa [public_old_length] using fit) = readSlot p s s i := by
  simp [oldEntries,entries]

theorem public_scan_loop {p : Placement} {initial s : Machine} {base : Address} {i : Nat}
    (entry : Entry p initial base) (head : ScanHead p initial base i s) (fuel : Nat)
    (enough : count p initial - i ≤ fuel) :
    let answer := scan (input p initial).key ((oldEntries p initial).drop i)
    ∃ trace t, Replay base (link initial) s trace t ∧ trace.length ≤ 180 * fuel + 1 ∧ trace = scanPublicTrace p initial base i fuel ∧
      ScanExit p initial base (i + answer.1) answer.2 t := by
  induction fuel generalizing i s with
  | zero =>
    have done : i = count p initial := by have h := head.indexBound; omega
    have empty : (oldEntries p initial).drop i = [] := List.drop_eq_nil_iff.mpr (by rw [public_old_length]; omega)
    obtain ⟨run,cursor⟩ := scan_end entry head done
    simp only [empty,scan,Prod.fst,Prod.snd,Nat.add_zero]
    refine ⟨_,_,run,by simp,by simp [scanPublicTrace,done,plain_probe_event s initial base 21 (by decide)],?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [finalSite,done] using cursor
    all_goals try simp [jumpTo,read_put_other,head.index,head.length,head.state,head.key,
      head.keySize,head.value,head.valueSize]
    all_goals try exact head.memory
    exact head.unchanged
  | succ fuel ih =>
    by_cases done : i = count p initial
    · have empty : (oldEntries p initial).drop i = [] := List.drop_eq_nil_iff.mpr (by rw [public_old_length]; omega)
      obtain ⟨run,cursor⟩ := scan_end entry head done
      simp only [empty,scan,Prod.fst,Prod.snd,Nat.add_zero]
      refine ⟨_,_,run,by simp,by simp [scanPublicTrace,done,plain_probe_event s initial base 21 (by decide)],?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · simpa [finalSite,done] using cursor
      all_goals try simp [jumpTo,read_put_other,head.index,head.length,head.state,head.key,
        head.keySize,head.value,head.valueSize]
      all_goals try exact head.memory
      exact head.unchanged
    · have inside : i < count p initial := by have h := head.indexBound; omega
      have drop : (oldEntries p initial).drop i = readSlot p initial initial i :: (oldEntries p initial).drop (i+1) := by
        rw [List.drop_eq_getElem_cons (show i < (oldEntries p initial).length by rw [public_old_length]; exact inside)]
        rw [public_old_get inside]
      obtain ⟨trace,u,run,len,shape,comp⟩ := public_compare_slot entry head inside
      cases result : keyScan (readSlot p initial initial i).key (input p initial).key with
      | lt =>
        have comp' : CompareExit p initial base i .lt u := by simpa [result] using comp
        obtain ⟨more,v,advance,lenMore,moreShape,next⟩ := public_scan_advance entry comp' inside
        obtain ⟨last,t,finish,lenLast,lastShape,exit⟩ := ih next (by omega)
        refine ⟨trace ++ more ++ last,t,(run.append advance).append finish,by simp only [List.length_append]; omega,by simp [scanPublicTrace,inside,result,slotPublicTrace,shape,moreShape,lastShape,List.append_assoc],?_⟩
        simpa [drop,scan,result,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using exit
      | eq =>
        have comp' : CompareExit p initial base i .eq u := by simpa [result] using comp
        simp only [drop,scan,result,Prod.fst,Prod.snd,Nat.add_zero]
        refine ⟨trace,u,run,by omega,by simp [scanPublicTrace,inside,result,slotPublicTrace,shape],?_,comp'.index,comp'.length,comp'.state,comp'.key,comp'.keySize,
          comp'.value,comp'.valueSize,comp'.memory,comp'.unchanged⟩
        simpa [finalSite,resultSite] using comp'.cursor
      | gt =>
        have comp' : CompareExit p initial base i .gt u := by simpa [result] using comp
        simp only [drop,scan,result,Prod.fst,Prod.snd,Nat.add_zero]
        refine ⟨trace,u,run,by omega,by simp [scanPublicTrace,inside,result,slotPublicTrace,shape],?_,comp'.index,comp'.length,comp'.state,comp'.key,comp'.keySize,
          comp'.value,comp'.valueSize,comp'.memory,comp'.unchanged⟩
        simpa [finalSite,resultSite,show i ≠ count p initial by omega] using comp'.cursor




theorem slot_trace_public {p q : Placement} {s t : Machine} {base : Address} {i : Nat}
    (pub : SamePublic p q s t) (inside : i < count p s) :
    slotPublicTrace p s base i = slotPublicTrace q t base i := by
  have slot : slotAddress s i = slotAddress t i := by simp [slotAddress,tableAddress,pub.state]
  have comp := comparison_trace_public (base := base) pub inside 0 ((keyLoan s).size+1)
  rw [pub.keyLoan] at comp
  unfold slotPublicTrace probeSetupTrace slotLengthEvent
  rw [slot,pub.keyLoan,comp]
  repeat first
    | rw [plain_probe_event s t base 21 (by decide)]
    | rw [plain_probe_event s t base 22 (by decide)]
    | rw [plain_probe_event s t base 23 (by decide)]
    | rw [plain_probe_event s t base 24 (by decide)]
    | rw [plain_probe_event s t base 25 (by decide)]
    | rw [plain_probe_event s t base 27 (by decide)]
    | rw [plain_probe_event s t base 28 (by decide)]

theorem scan_trace_public {p q : Placement} {s t : Machine} {base : Address}
    (pub : SamePublic p q s t) (i fuel : Nat) :
    scanPublicTrace p s base i fuel = scanPublicTrace q t base i fuel := by
  induction fuel generalizing i with
  | zero => simpa [scanPublicTrace] using congrArg (fun e => [e]) (plain_probe_event s t base 21 (by decide))
  | succ fuel ih =>
    simp only [scanPublicTrace]
    have counts := public_count pub
    rw [counts]
    by_cases inside : i < count q t
    · simp only [inside,if_true]
      have leftInside : i < count p s := by omega
      rw [slot_trace_public pub leftInside,public_slot_key pub leftInside,pub.key]
      repeat first
        | rw [plain_compare_event s t base 40 (by decide)]
        | rw [plain_compare_event s t base 41 (by decide)]
      rw [ih]
    · simp only [inside,if_false]
      exact congrArg (fun e => [e]) (plain_probe_event s t base 21 (by decide))


theorem public_scan_from_entry {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧
      trace = ((spillsTrace p s base 13 (by decide) ++ setupTrace s base) ++ scanStartTrace s base) ++
        scanPublicTrace p s base 0 (count p s) ∧
      ScanExit p s base (insertionIndex (oldEntries p s) (input p s).key)
        (scan (input p s).key (oldEntries p s)).2 t := by
  obtain ⟨start,u,run,shape,cursor,state,key,keySize,value,valueSize,index,length,memory,unchanged⟩ := scan_start_trace_witness entry
  have head : ScanHead p s base 0 u := ⟨cursor,Nat.zero_le _,index,length,state,key,keySize,value,valueSize,memory,unchanged⟩
  obtain ⟨rest,t,follow,_,restShape,exit⟩ := public_scan_loop entry head (count p s) (by omega)
  simp only [List.drop_zero,Nat.zero_add] at exit
  rw [scan_index] at exit
  exact ⟨_,t,run.append follow,by rw [shape,restShape],exit⟩

theorem scan_answer_public {p q : Placement} {s t : Machine} (pub : SamePublic p q s t) :
    scan (input p s).key (oldEntries p s) = scan (input q t).key (oldEntries q t) := by
  have go (key : List UInt8) (a b : List Discv5.EntrySet.Entry)
      (same : a.map Discv5.EntrySet.Entry.key = b.map Discv5.EntrySet.Entry.key) : scan key a = scan key b := by
    induction a generalizing b with
    | nil => cases b <;> simp_all [scan]
    | cons x xs ih =>
      cases b with
      | nil => simp at same
      | cons y ys =>
        simp only [List.map_cons,List.cons.injEq] at same
        have recursive := ih ys same.2
        simp only [scan,same.1,recursive]
  simpa [pub.key] using go (input p s).key (oldEntries p s) (oldEntries q t) pub.keys

theorem scan_entry_trace_public {p q : Placement} {s t : Machine} {base : Address} (pub : SamePublic p q s t) :
    ((spillsTrace p s base 13 (by decide) ++ setupTrace s base) ++ scanStartTrace s base) ++ scanPublicTrace p s base 0 (count p s) =
    ((spillsTrace q t base 13 (by decide) ++ setupTrace t base) ++ scanStartTrace t base) ++ scanPublicTrace q t base 0 (count q t) := by
  rw [spills_trace_public pub,setup_trace_public s t base,scan_start_trace_public pub,public_count pub,scan_trace_public pub]

end Discv5.EntrySet.RISCV64
