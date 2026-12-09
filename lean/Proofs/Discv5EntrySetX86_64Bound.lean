import Proofs.Discv5EntrySetX86_64Trace

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

private theorem key_length (base a b : Address) (x y : List UInt8) (i n : Nat) :
    (keyRetirement base a b x y i n).length ≤ 11*n+4 := by
  induction n generalizing i with
  | zero => unfold keyRetirement; split <;> simp
  | succ n ih =>
    simp only [keyRetirement,List.length_append,List.length_map,List.length_cons,List.length_nil]
    split <;> split <;> simp only [List.length_append,List.length_cons,List.length_nil] <;>
      have rest := ih (i+1) <;> omega

private theorem scan_length (s : Cpu) (key : List UInt8) (entries : List Discv5.EntrySet.Entry)
    (bounded : key.length ≤ 16) (i : Nat) :
    (scanRetirement s key i entries).length ≤ 189*entries.length+2 := by
  induction entries generalizing i with
  | nil => simp [scanRetirement]
  | cons e es ih =>
    simp only [scanRetirement,List.length_append,List.length_cons,List.length_nil]
    have compared := key_length s.rip (slotAddress s i+8#64) (keyLoan s).base e.key key 0 (min e.key.length key.length)
    have fuel : min e.key.length key.length ≤ 16 := Nat.le_trans (Nat.min_le_right ..) bounded
    split
    · simp only [List.length_append,List.length_cons,List.length_nil]
      have rest := ih (i+1)
      omega
    · simp only [List.length_nil]
      omega

private theorem call_length (base dst src stack : Address) (n : Nat) :
    (Discv5.Copy.X86_64.callTrace base dst src stack n).length = n+4 := by
  simp [Discv5.Copy.X86_64.callTrace,Discv5.Copy.X86_64.copyTrace]

private theorem shift_length (s : Cpu) (top n : Nat) :
    (shiftEvents s top n).length ≤ 115*n+2 := by
  induction n generalizing top with
  | zero => simp [shiftEvents,shiftGateEvents]
  | succ n ih =>
    simp only [shiftEvents,shiftNextEvents,shiftGateEvents,shiftCopyEvents,List.length_append,
      List.length_map,List.length_cons,List.length_nil,call_length,slotSize]
    have rest := ih (top-1)
    omega

theorem execution_bound {g : Grants} {s : Cpu} (entry : Entry g s) :
    (executionEvents s).length ≤ 6500 := by
  have keySize : keyLength s ≤ 16 := entry.keys.2
  have valueSize : valueLength s ≤ 64 := entry.values
  have occupancy : count s ≤ 16 := entry.countBound
  have newKey : (input s).key.length ≤ 16 := by simpa [input,byteList,keyLoan] using keySize
  have scanned := scan_length s (input s).key (oldEntries s) newKey 0
  rw [show (oldEntries s).length = count s from entries_count _ _ _] at scanned
  have search : (entrySearchEvents s).length ≤ 3050 := by
    simp only [entrySearchEvents,List.length_append]
    have pro : (prologueEvents s).length ≤ 12 := by simp [prologueEvents,saveTrace]
    have pre : (searchEvents s).length ≤ 3 := by simp [searchEvents]
    omega
  have place (i : Nat) : (installEvents s i).length ≤ 110 := by
    simp only [installEvents,installPrefixEvents,leafPayloadEvents,List.length_append,List.length_map,
      List.length_cons,List.length_nil,call_length]
    simp [inputRegion,keyLoan,valueLoan]
    omega
  have reserve : (reserveEvents s).length ≤ 1850 := by
    unfold reserveEvents
    split
    · simp
    · simp only [List.length_append,List.length_cons,List.length_nil]
      have h := shift_length s (count s) (count s-selected s)
      omega
  have final : (finishTrace s).length ≤ 20 := by simp [finishTrace,restoreTrace]
  unfold executionEvents
  split
  · simp only [replaceEvents,List.length_append]
    have p := place (selected s)
    omega
  · split
    · simp only [insertionEvents,List.length_append]
      have p := place (selected s)
      have c : (countEvents s).length = 3 := rfl
      omega
    · simp only [fullEvents,List.length_append,List.length_cons,List.length_nil]
      omega

theorem bounded_termination {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∃ t events, Completed s t events ∧ events.length ≤ 6500 ∧
      ∀ u other, Completed s u other → u = t ∧ other = events := by
  obtain ⟨t,events,done,_,_⟩ := exists_and_abi entry _root_.X86_64.discv5_copy.equal
  refine ⟨t,events,done,?_,?_⟩
  · rw [every_run_trace entry done]
    exact execution_bound entry
  · intro u other completed
    exact completed_unique entry completed done

end Discv5.EntrySet.X86_64
