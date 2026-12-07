import Proofs.Discv5EntrySetARM64Run

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline

private theorem compare_length (pc a b : Address) (x y : BitVec 8) :
    (byteCompareEvents pc a b x y).length ≤ 5 := by
  unfold byteCompareEvents
  split <;> simp

private theorem key_length (s : State) (a b : Address) (x y : List UInt8) (i n : Nat) :
    (keyRetirement s a b x y i n).length ≤ 11*n + 4 := by
  induction n generalizing i with
  | zero => unfold keyRetirement; split <;> simp
  | succ n ih =>
    simp only [keyRetirement, List.length_append, List.length_map, List.length_cons, List.length_nil]
    have retired := compare_length s.pc (a + BitVec.ofNat 64 i) (b + BitVec.ofNat 64 i)
      (x[i]!).toBitVec (y[i]!).toBitVec
    split
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have rest := ih (i+1)
      omega
    · simp only [List.length_nil]
      omega

private theorem table_length (s : State) (key : List UInt8) (keys : List (List UInt8))
    (bounded : key.length ≤ 16) (i : Nat) :
    (tableRetirement s key i keys).length ≤ 191 * keys.length + 2 := by
  induction keys generalizing i with
  | nil => simp [tableRetirement]
  | cons x xs ih =>
    simp only [tableRetirement, List.length_append, List.length_map, List.length_cons, List.length_nil]
    have compared := key_length s (slotAddress s i + BitVec.ofNat 64 keyOffset) (keyLoan s).base x key 0
      (min x.length key.length)
    have fuel : min x.length key.length ≤ 16 := Nat.le_trans (Nat.min_le_right ..) bounded
    split
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have rest := ih (i+1)
      omega
    · simp only [List.length_nil]
      omega

private theorem shift_length (s : State) (top n : Nat) :
    (shiftRetirement s top n).length ≤ 87*n+2 := by
  induction n generalizing top with
  | zero => simp [shiftRetirement]
  | succ n ih =>
    simp only [shiftRetirement, List.length_append, List.length_map, List.length_cons, List.length_nil,
      Discv5.Copy.ARM64.callTrace_length]
    have rest := ih (top-1)
    change 9 + (6 * (96 / 8) + 5 * (96 % 8) + 4) + 2 +
      (shiftRetirement s (top-1) n).length ≤ 87 * (n+1) + 2
    omega

theorem retirement_bound {s : State} (entry : Entry s) :
    let o := decideUpdate (oldEntries s) (input s).key
    (bodyRetirement s o ++ finalRetirement s o).length ≤ 6500 := by
  have keySize : keyLength s ≤ 16 := entry.keySize.2
  have valueSize : valueLength s ≤ 64 := entry.valueSize
  have occupancy : count s ≤ 16 := entry.countBound
  have newKey : (input s).key.length ≤ 16 := by simpa [input, readBytes_length] using keySize
  have scanned := table_length s (input s).key ((oldEntries s).map Discv5.EntrySet.Entry.key) newKey 0
  rw [List.length_map, show (oldEntries s).length = count s from entries_count _ _ _] at scanned
  have scans : (scanRetirement s).length ≤ 3072 := by
    unfold scanRetirement prepareTrace
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    have prep : (Discv5.Bucket.ARM64.setupTrace s).length = 7 := rfl
    omega
  have place (i : Nat) : (placeRetirement s i).length ≤ 160 := by
    simp only [placeRetirement, installTrace, List.length_append, List.length_map, List.length_cons,
      List.length_nil, Discv5.Copy.ARM64.callTrace_length]
    omega
  have reserve (i : Nat) : (reserveRetirement s i).length ≤ 1400 := by
    unfold reserveRetirement
    split
    · simp
    · simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
      have h := shift_length s (count s) (count s-i)
      omega
  dsimp only
  generalize decideUpdate (oldEntries s) (input s).key = o
  have tail : (finishTrace s).length = 7 := rfl
  cases o with
  | full =>
    simp only [bodyRetirement, finalRetirement, if_true, List.length_append, List.length_cons, List.length_nil,
      List.length_map, tail]
    split <;> simp only [List.length_map, List.length_cons, List.length_nil] <;> omega
  | replaced i =>
    simp only [bodyRetirement, finalRetirement, reduceCtorEq, if_false, List.length_append, List.length_cons,
      List.length_nil, List.length_map, tail]
    have bound := place i
    omega
  | inserted i =>
    simp only [bodyRetirement, finalRetirement, reduceCtorEq, if_false, List.length_append, List.length_cons,
      List.length_nil, List.length_map, tail]
    have bound := place i
    have room := reserve i
    omega

end Discv5.EntrySet.ARM64
