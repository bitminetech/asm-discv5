import Proofs.Discv5SetEndpointRISCV64Finish
import Models.Discv5SetEndpointRISCV64Reference
import Proofs.Discv5SetEndpointABI

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.EntrySet (capacity slotSize)
open Discv5.EntrySet.RISCV64 (slotAddress tableAddress countAddress slotByte oldEntries count input)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

theorem outputByte_agrees (outcome : Discv5.EntrySet.Outcome)
    (entry : Discv5.EntrySet.Entry) (left right : Nat → Nat → UInt8) (count slot off : Nat)
    (slotFit : slot < Discv5.EntrySet.capacity) (offFit : off < Discv5.EntrySet.slotSize)
    (same : ∀ i < Discv5.EntrySet.capacity, ∀ j < Discv5.EntrySet.slotSize, left i j = right i j) :
    Discv5.EntrySet.outputByte outcome entry left count slot off =
      Discv5.EntrySet.outputByte outcome entry right count slot off := by
  cases outcome with
  | full => exact same slot slotFit off offFit
  | replaced i =>
    by_cases h : slot = i
    · subst i
      simp [Discv5.EntrySet.outputByte, Discv5.EntrySet.overwriteByte, same slot slotFit off offFit]
    · simp [Discv5.EntrySet.outputByte, h, same slot slotFit off offFit]
  | inserted i =>
    by_cases h : slot = i
    · subst i
      simp [Discv5.EntrySet.outputByte, Discv5.EntrySet.overwriteByte, same slot slotFit off offFit]
    · by_cases shift : i < slot ∧ slot ≤ count
      · have fit : slot - 1 < Discv5.EntrySet.capacity := by omega
        simp [Discv5.EntrySet.outputByte, h, shift, same (slot-1) fit off offFit]
      · simp [Discv5.EntrySet.outputByte, h, shift, same slot slotFit off offFit]

theorem first_raw_bytes {p : Placement} {s first old : Machine} {base : Address}
    (entry : Entry p s base) (state : first.regs.get? .x10 = some (stateAddress s))
    (memory : first.mem = (spillMemory p s 13).mem)
    (result : Discv5.EntrySet.RISCV64.Result p first old) :
    ∀ slot < capacity, ∀ off < slotSize,
      slotByte p s old slot off =
        Discv5.EntrySet.outputByte (Discv5.EntrySet.update (oldEntries p s) (input p first)).1
          (input p first) (slotByte p s s) (count p s) slot off := by
  intro slot fit off within
  have entries := child_old_entries entry state memory
  have counts := child_count_eq entry state memory
  have sameSlot : ∀ current i off, slotByte p first current i off = slotByte p s current i off := by
    intro current i off
    simp [slotByte,slotAddress,tableAddress,child_state_eq state]
  have sameOld : ∀ i < capacity, ∀ j < slotSize, slotByte p first first i j = slotByte p s s i j := by
    intro i hi j hj
    rw [sameSlot]
    unfold slotByte
    exact congrArg UInt8.ofBitVec (parent_slot_byte_preserved entry memory (by simpa [capacity] using hi) (by simpa [slotSize] using hj))
  have raw := result.2.2.2 slot fit off within
  rw [sameSlot,entries,counts] at raw
  exact raw.trans (outputByte_agrees _ _ _ _ _ _ _ fit within sameOld)

theorem second_raw_bytes {p : Placement} {s first old second mid : Machine} {base : Address}
    (entry : Entry p s base) (firstState : first.regs.get? .x10 = some (stateAddress s))
    (secondState : second.regs.get? .x10 = some (stateAddress s))
    (memory : first.mem = (spillMemory p s 13).mem)
    (same : ∀ a, (table s).Contains a → (view p second).byteAt a = (view p old).byteAt a)
    (ready : Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base))
    (firstResult : Discv5.EntrySet.RISCV64.Result p first old)
    (result : Discv5.EntrySet.RISCV64.Result p second mid) :
    ∀ slot < capacity, ∀ off < slotSize,
      slotByte p s mid slot off =
        (Discv5.SetEndpoint.rawUpdate (oldEntries p s) (slotByte p s s)
          [input p first,input p second]).bytes slot off := by
  intro slot fit off within
  have firstBytes := first_raw_bytes entry firstState memory firstResult
  have firstRows := child_old_entries entry firstState memory
  have rows := (retained_table_view entry firstState secondState same ready firstResult).2.2.2
  rw [firstRows] at rows
  have countRows : count p second = (Discv5.EntrySet.update (oldEntries p s) (input p first)).2.length := by
    have size : (oldEntries p second).length = count p second := by simp [oldEntries,Discv5.EntrySet.RISCV64.entries]
    rw [rows] at size
    exact size.symm
  have rebase : ∀ current i off, slotByte p second current i off = slotByte p s current i off := by
    intro current i off
    simp [slotByte,slotAddress,tableAddress,child_state_eq secondState]
  have sameOld : ∀ i < capacity, ∀ j < slotSize, slotByte p second second i j = slotByte p s old i j := by
    intro i hi j hj
    rw [rebase]
    unfold slotByte
    exact congrArg UInt8.ofBitVec (same _ (parent_slot_byte_in_table entry (by simpa [capacity] using hi) (by simpa [slotSize] using hj)))
  have raw := result.2.2.2 slot fit off within
  rw [rebase,rows,countRows] at raw
  have firstSize : (oldEntries p s).length = count p s := by simp [oldEntries,Discv5.EntrySet.RISCV64.entries]
  change slotByte p s mid slot off =
    Discv5.EntrySet.outputByte (Discv5.EntrySet.update (Discv5.EntrySet.update (oldEntries p s) (input p first)).2 (input p second)).1
      (input p second)
      (Discv5.EntrySet.outputByte (Discv5.EntrySet.update (oldEntries p s) (input p first)).1
        (input p first) (slotByte p s s) (oldEntries p s).length)
      (Discv5.EntrySet.update (oldEntries p s) (input p first)).2.length slot off
  rw [firstSize]
  exact raw.trans ((outputByte_agrees _ _ _ _ _ _ _ fit within sameOld).trans
    (outputByte_agrees _ _ _ _ _ _ _ fit within firstBytes))

theorem result_code (outcome : Discv5.EntrySet.Outcome) :
    Discv5.EntrySet.RISCV64.returnCode outcome = resultCode (decide (outcome = .full)) := by
  cases outcome <;> rfl

theorem zero_reference {p : Placement} {s first old t : Machine} {base : Address}
    (entry : Entry p s base) (firstState : first.regs.get? .x10 = some (stateAddress s))
    (memory : first.mem = (spillMemory p s 13).mem)
    (ready : Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base))
    (result : Discv5.EntrySet.RISCV64.Result p first old)
    (finalMem : t.mem = old.mem) (code : t.regs.get? .x10 = some (firstCode p first))
    (writes : requestedEntries p s = [input p first]) :
    Result p s t ∧ ∀ slot < capacity, ∀ off < slotSize,
      slotByte p s t slot off =
        (Discv5.SetEndpoint.rawUpdate (oldEntries p s) (slotByte p s s) (requestedEntries p s)).bytes slot off := by
  have firstRows := child_old_entries entry firstState memory
  have updated := child_updated_view ready result
  have memView : view p t = view p old := by cases t with | mk => cases old with | mk => simp_all [view]
  have rows : Discv5.SetEndpoint.update (oldEntries p s) (requestedEntries p s) =
      (decide ((Discv5.EntrySet.update (oldEntries p first) (input p first)).1 = .full),
        (Discv5.EntrySet.update (oldEntries p first) (input p first)).2) := by
    rw [writes, ← firstRows]
    rfl
  constructor
  · unfold Result
    rw [rows]
    refine ⟨?_,?_,?_⟩
    · simpa [firstCode,result_code] using code
    · rw [memView]
      simpa [countAddress,child_state_eq firstState] using updated.1
    · rw [← table_entries_rebase firstState]
      have sameEntries : ∀ n, Discv5.EntrySet.RISCV64.entries p first t n =
          Discv5.EntrySet.RISCV64.entries p first old n := by
        intro n
        simp [Discv5.EntrySet.RISCV64.entries,Discv5.EntrySet.RISCV64.readSlot,slotByte,
          Discv5.EntrySet.RISCV64.bytes,memView]
      rw [sameEntries]
      exact updated.2.1
  · intro slot fit off inside
    have raw := first_raw_bytes entry firstState memory result slot fit off inside
    have same : slotByte p s t slot off = slotByte p s old slot off := by
      simp [slotByte,memView]
    rw [same,writes]
    have size : (oldEntries p s).length = count p s := by simp [oldEntries,Discv5.EntrySet.RISCV64.entries]
    change slotByte p s old slot off = Discv5.EntrySet.outputByte
      (Discv5.EntrySet.update (oldEntries p s) (input p first)).1 (input p first)
      (slotByte p s s) (oldEntries p s).length slot off
    rw [size]
    exact raw

theorem two_codes (first second : Discv5.EntrySet.Outcome) :
    Discv5.EntrySet.RISCV64.returnCode first ||| Discv5.EntrySet.RISCV64.returnCode second =
      resultCode (decide (first = .full) || decide (second = .full)) := by
  cases first <;> cases second <;> simp [Discv5.EntrySet.RISCV64.returnCode,resultCode]

theorem nonzero_reference {p : Placement} {s first old second mid t : Machine} {base : Address}
    (entry : Entry p s base) (firstState : first.regs.get? .x10 = some (stateAddress s))
    (secondState : second.regs.get? .x10 = some (stateAddress s))
    (memory : first.mem = (spillMemory p s 13).mem)
    (ready : Discv5.EntrySet.RISCV64.Entry p first (entrySetPC base))
    (secondReady : Discv5.EntrySet.RISCV64.Entry p second (entrySetPC base))
    (firstResult : Discv5.EntrySet.RISCV64.Result p first old)
    (result : Discv5.EntrySet.RISCV64.Result p second mid)
    (tableSame : ∀ a, (table s).Contains a → (view p second).byteAt a = (view p old).byteAt a)
    (finalMem : t.mem = mid.mem)
    (code : t.regs.get? .x10 = some (firstCode p first ||| firstCode p second))
    (writes : requestedEntries p s = [input p first,input p second]) :
    Result p s t ∧ ∀ slot < capacity, ∀ off < slotSize,
      slotByte p s t slot off =
        (Discv5.SetEndpoint.rawUpdate (oldEntries p s) (slotByte p s s) (requestedEntries p s)).bytes slot off := by
  have firstRows := child_old_entries entry firstState memory
  have retained := (retained_table_view entry firstState secondState tableSame ready firstResult).2.2.2
  have updated := child_updated_view secondReady result
  have memView : view p t = view p mid := by cases t with | mk => cases mid with | mk => simp_all [view]
  have rows : Discv5.SetEndpoint.update (oldEntries p s) (requestedEntries p s) =
      (decide ((Discv5.EntrySet.update (oldEntries p first) (input p first)).1 = .full) ||
       decide ((Discv5.EntrySet.update (oldEntries p second) (input p second)).1 = .full),
       (Discv5.EntrySet.update (oldEntries p second) (input p second)).2) := by
    rw [writes, ← firstRows,retained]
    rfl
  constructor
  · unfold Result
    rw [rows]
    refine ⟨?_,?_,?_⟩
    · simpa only [firstCode,two_codes] using code
    · rw [memView]
      simpa [countAddress,child_state_eq secondState] using updated.1
    · rw [← table_entries_rebase secondState]
      have sameEntries : ∀ n, Discv5.EntrySet.RISCV64.entries p second t n =
          Discv5.EntrySet.RISCV64.entries p second mid n := by
        intro n
        simp [Discv5.EntrySet.RISCV64.entries,Discv5.EntrySet.RISCV64.readSlot,slotByte,
          Discv5.EntrySet.RISCV64.bytes,memView]
      rw [sameEntries]
      exact updated.2.1
  · intro slot fit off inside
    have raw := second_raw_bytes entry firstState secondState memory tableSame ready firstResult result slot fit off inside
    have same : slotByte p s t slot off = slotByte p s mid slot off := by simp [slotByte,memView]
    rw [same,writes]
    exact raw

theorem ipv4_reference_execution {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family4 : family p s = 4#64) :
    ∃ t trace, Completed p base s t trace ∧ Frame p s t ∧ Result p s t ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr s i) ∧
      ∀ slot < capacity, ∀ off < slotSize,
        slotByte p s t slot off =
          (Discv5.SetEndpoint.rawUpdate (oldEntries p s) (slotByte p s s) (requestedEntries p s)).bytes slot off := by
  by_cases zero : port p s = 0#64
  · obtain ⟨first,old,t,trace,path,frame,pc,code,stack,saved,firstFrame,loans,memory,state,ready,result,mem⟩ :=
      ipv4_zero_returns entry family4 zero
    have inputRow := first_input4 entry firstFrame loans
    have writes : requestedEntries p s = [input p first] := by
      rw [inputRow]
      simp [requestedEntries,family4,zero,Discv5.SetEndpoint.abiIPv4Entries,Discv5.SetEndpoint.ipv4_entries]
    have ref := zero_reference entry state memory ready result mem code writes
    exact ⟨t,trace,⟨path,pc⟩,frame,ref.1,stack,saved,ref.2⟩
  · obtain ⟨first,old,storeInput,second,mid,t,trace,path,frame,pc,code,stack,saved,firstFrame,loans,memory,state,ready,firstResult,secondFrame,secondState,key,keySize,value,valueSize,secondReady,result,mem,same,pointer,storeValue,storeLength,bytes⟩ :=
      ipv4_nonzero_returns entry family4 zero
    have firstRow := first_input4 entry firstFrame loans
    have secondRow := second_input4 entry secondFrame zero key keySize value valueSize pointer storeValue storeLength bytes
    have writes : requestedEntries p s = [input p first,input p second] := by
      rw [firstRow,secondRow]
      simp [requestedEntries,family4,zero,Discv5.SetEndpoint.abiIPv4Entries,Discv5.SetEndpoint.ipv4_entries]
    have ref := nonzero_reference entry state secondState memory ready secondReady firstResult result same mem code writes
    exact ⟨t,trace,⟨path,pc⟩,frame,ref.1,stack,saved,ref.2⟩

theorem ipv6_reference_execution {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (family6 : family p s = 6#64) :
    ∃ t trace, Completed p base s t trace ∧ Frame p s t ∧ Result p s t ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr s i) ∧
      ∀ slot < capacity, ∀ off < slotSize,
        slotByte p s t slot off =
          (Discv5.SetEndpoint.rawUpdate (oldEntries p s) (slotByte p s s) (requestedEntries p s)).bytes slot off := by
  by_cases zero : port p s = 0#64
  · obtain ⟨first,old,t,trace,path,frame,pc,code,stack,saved,firstFrame,loans,memory,state,ready,result,mem⟩ :=
      ipv6_zero_returns entry family6 zero
    have inputRow := first_input6 entry firstFrame loans
    have writes : requestedEntries p s = [input p first] := by
      rw [inputRow]
      simp [requestedEntries,family6,zero,Discv5.SetEndpoint.abiIPv6Entries,Discv5.SetEndpoint.ipv6_entries]
    have ref := zero_reference entry state memory ready result mem code writes
    exact ⟨t,trace,⟨path,pc⟩,frame,ref.1,stack,saved,ref.2⟩
  · obtain ⟨first,old,storeInput,second,mid,t,trace,path,frame,pc,code,stack,saved,firstFrame,loans,memory,state,ready,firstResult,secondFrame,secondState,key,keySize,value,valueSize,secondReady,result,mem,same,pointer,storeValue,storeLength,bytes⟩ :=
      ipv6_nonzero_returns entry family6 zero
    have firstRow := first_input6 entry firstFrame loans
    have secondRow := second_input6 entry secondFrame zero key keySize value valueSize pointer storeValue storeLength bytes
    have writes : requestedEntries p s = [input p first,input p second] := by
      rw [firstRow,secondRow]
      simp [requestedEntries,family6,zero,Discv5.SetEndpoint.abiIPv6Entries,Discv5.SetEndpoint.ipv6_entries]
    have ref := nonzero_reference entry state secondState memory ready secondReady firstResult result same mem code writes
    exact ⟨t,trace,⟨path,pc⟩,frame,ref.1,stack,saved,ref.2⟩

theorem unsupported_reference_execution {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (not4 : family p s ≠ 4#64) (not6 : family p s ≠ 6#64) :
    ∃ t trace, Completed p base s t trace ∧ Frame p s t ∧ Result p s t ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr s i) ∧
      ∀ slot < capacity, ∀ off < slotSize,
        slotByte p s t slot off =
          (Discv5.SetEndpoint.rawUpdate (oldEntries p s) (slotByte p s s) (requestedEntries p s)).bytes slot off := by
  obtain ⟨t,trace,path,frame,pc,code,stack,saved,mem⟩ := unsupported_returns entry not4 not6
  have same : ∀ a, (table s).Contains a → (view p t).byteAt a = (view p s).byteAt a :=
    fun a hit => before_first_call_table entry mem hit
  have countSame : mappedBytes (view p t) (countAddress s) 8 = mappedBytes (view p s) (countAddress s) 8 := by
    apply mappedBytes_congr_at
    intro i hi
    apply same
    have valid := entry.readValid (table s) (by simp [readRegions])
    have span : Span (table s) (countAddress s) 8 := by
      have h := Discv5.RISCV64.LinkedFetch.region_span valid (offset := 0) (width := 8) (by simp [table,Discv5.EntrySet.RISCV64.table])
      simpa [table,Discv5.EntrySet.RISCV64.table] using h
    exact span i hi
  have entriesSame := table_entries_same entry same (by simpa [capacity] using entry.countBound) entry.slotsValid
  refine ⟨t,trace,⟨path,pc⟩,frame,?_,stack,saved,?_⟩
  · simp only [Result,requestedEntries,not4,not6,if_false,Discv5.SetEndpoint.update,List.foldl_nil,resultCode]
    refine ⟨?_,?_,?_⟩
    · exact code
    · simpa [oldEntries,Discv5.EntrySet.RISCV64.entries,count] using countSame
    · simpa [oldEntries,Discv5.EntrySet.RISCV64.entries] using entriesSame
  · intro slot fit off inside
    simp only [requestedEntries,not4,not6,if_false,Discv5.SetEndpoint.rawUpdate,List.foldl_nil]
    unfold slotByte
    exact congrArg UInt8.ofBitVec (same _ (parent_slot_byte_in_table entry (by simpa [capacity] using fit) (by simpa [slotSize] using inside)))

theorem reference_execution {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ t trace, Completed p base s t trace ∧ Frame p s t ∧ Result p s t ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr s i) ∧
      ∀ slot < capacity, ∀ off < slotSize,
        slotByte p s t slot off =
          (Discv5.SetEndpoint.rawUpdate (oldEntries p s) (slotByte p s s) (requestedEntries p s)).bytes slot off := by
  by_cases four : family p s = 4#64
  · exact ipv4_reference_execution entry four
  · by_cases six : family p s = 6#64
    · exact ipv6_reference_execution entry six
    · exact unsupported_reference_execution entry four six

end Discv5.SetEndpoint.RISCV64
