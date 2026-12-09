import Proofs.Discv5EntrySetX86_64ReplaceOther

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Copy.X86_64 (readBytes writeBytes writeBytes_frame)

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

private theorem offset_next (base : Val) (i : Nat) :
    base + 1#64 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (i+1) := by
  rw [BitVec.add_assoc, Nat.add_comm i 1]
  change base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i) = _
  rw [← BitVec.ofNat_add]

theorem native_octet (m : Mem) (base : Val) (n i : Nat) (fit : i < n) :
    (readBytes m base n)[i]! = m.read (base + BitVec.ofNat 64 i) := by
  induction n generalizing i base with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      change (readBytes m (base + 1#64) n)[i]! = _
      rw [ih _ _ (by omega), offset_next]

theorem offset_inj {base : Val} {i j : Nat} (fi : i < 2^64) (fj : j < 2^64)
    (eq : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j) : i = j := by
  have same := (BitVec.add_right_inj base).mp eq
  have values := congrArg BitVec.toNat same
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fi, Nat.mod_eq_of_lt fj] using values

theorem read_written (m : Mem) (dst : Val) (bytes : List (BitVec 8))
    (valid : bytes.length ≤ 2 ^ 64) :
    readBytes (writeBytes m dst bytes) dst bytes.length = bytes := by
  induction bytes generalizing m dst with
  | nil => rfl
  | cons b rest ih =>
    have apart (i : Nat) (hi : i < rest.length) : dst ≠ dst + 1#64 + BitVec.ofNat 64 i := by
      intro eq
      rw [offset_next] at eq
      have same := offset_inj (base:=dst) (i:=0) (j:=i+1) (by decide) (by simp only [List.length_cons] at valid; omega) (by simpa using eq)
      omega
    have head : (writeBytes (m.write dst b) (dst + 1#64) rest).read dst = b := by
      rw [writeBytes_frame _ _ _ _ apart, Mem.read_write_same]
    have tail := ih (m.write dst b) (dst + 1#64) (by simp only [List.length_cons] at valid; omega)
    change (writeBytes (m.write dst b) (dst + 1#64) rest).read dst ::
      readBytes (writeBytes (m.write dst b) (dst + 1#64) rest) (dst + 1#64) rest.length = b :: rest
    rw [head, tail]

theorem patch_octet (m : Mem) (base : Val) (start : Nat) (data : List (BitVec 8))
    (fits : start + data.length ≤ 2^64) (i : Nat) (finite : i < 2^64) :
    (writeBytes m (base + BitVec.ofNat 64 start) data).read (base + BitVec.ofNat 64 i) =
      if start ≤ i ∧ i < start + data.length then data[i-start]!
      else m.read (base + BitVec.ofNat 64 i) := by
  by_cases hit : start ≤ i ∧ i < start + data.length
  · rw [if_pos hit]
    have index : i - start < data.length := by omega
    have address : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 start + BitVec.ofNat 64 (i-start) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show start + (i-start) = i by omega]
    rw [address, ← native_octet _ _ _ _ index, read_written _ _ _ (by omega)]
  · rw [if_neg hit, writeBytes_frame]
    intro j hj eq
    apply hit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
    have offsets := offset_inj finite (by omega : start + j < 2^64) eq
    omega

theorem source_octet {g : Grants} {s : Cpu} {m : Mem} (entry : Entry g s)
    (frame : DataFrame s m) (key : Bool) {i : Nat} (fit : i < (inputRegion s key).size) :
    UInt8.ofBitVec ((readBytes m (inputRegion s key).base (inputRegion s key).size)[i]!) =
      (if key then (input s).key else (input s).value)[i]! := by
  let r := inputRegion s key
  have permitted : r ∈ readRegions s := by cases key <;> simp [r,inputRegion,readRegions]
  have hit := Discv5.Bucket.X86_64.offset_in (entry.readValid r permitted) fit
  have clearStack : ¬ (stack s).Contains (r.base + BitVec.ofNat 64 i) := by
    intro h
    exact entry.stackApart r (by cases key <;> simp [r,inputRegion]) _ h hit
  have clearTable : ¬ (table s).Contains (r.base + BitVec.ofNat 64 i) := by
    intro h
    exact entry.tableApart r (by cases key <;> simp [r,inputRegion]) _ h hit
  rw [native_octet _ _ _ _ fit, frame.exterior _ clearStack clearTable]
  cases key
  · change i < valueLength s at fit
    change UInt8.ofBitVec (s.mem.read (s.regs.rcx + BitVec.ofNat 64 i)) = (byteList s.mem s.regs.rcx (valueLength s))[i]!
    unfold byteList
    rw [getElem!_pos _ _ (by simpa using fit), List.getElem_map, List.getElem_range]
  · change i < keyLength s at fit
    change UInt8.ofBitVec (s.mem.read (s.regs.rsi + BitVec.ofNat 64 i)) = (byteList s.mem s.regs.rsi (keyLength s))[i]!
    unfold byteList
    rw [getElem!_pos _ _ (by simpa using fit), List.getElem_map, List.getElem_range]

theorem sample_write_here {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem)
    (frame : DataFrame s m) {i off : Nat} (fit : i < capacity) (inside : off < slotSize) (key : Bool) :
    slotByte s (sampleWrite s m i key) i off =
      if writeIndex key ≤ off ∧ off < writeIndex key + (inputRegion s key).size then
        (if key then (input s).key else (input s).value)[off-writeIndex key]!
      else slotByte s m i off := by
  have hit := slot_byte_inside entry fit inside
  have tableHit := slot_subset entry fit (off:=0) (n:=slotSize) (by simp) (by decide) _ hit
  have stackAway (a : Nat) (ha : a < 8) :
      slotAddress s i + BitVec.ofNat 64 off ≠ (stack s).base + BitVec.ofNat 64 a := by
    intro same
    have stackHit := Discv5.Bucket.X86_64.offset_in (entry.readValid (stack s) (by simp [readRegions])) (by change a < 80; omega)
    exact entry.stackApart (table s) (by simp) _ (same.symm ▸ stackHit) tableHit
  have len := Discv5.Copy.X86_64.readBytes_length m (inputRegion s key).base (inputRegion s key).size
  have bound : writeIndex key + (inputRegion s key).size ≤ 2^64 := by
    cases key
    · have size := entry.values
      change valueLength s ≤ 64 at size
      change 24+valueLength s ≤ 2^64
      omega
    · have size := entry.keys.2
      change keyLength s ≤ 16 at size
      change 8+keyLength s ≤ 2^64
      omega
  have finite : off < 2^64 := by change off < 96 at inside; omega
  unfold slotByte sampleWrite
  rw [patch_octet _ _ _ _ (by rw [len]; exact bound) _ finite, len]
  split
  · rename_i h
    exact source_octet entry frame key (by omega)
  · rw [Discv5.Bucket.X86_64.writeN_outside _ _ _ _ _ stackAway]

theorem length_write_frame {g : Grants} {s : Cpu} (entry : Entry g s) {m : Mem}
    (datum : DataFrame s m) {i : Nat} (fit : i < capacity) : DataFrame s (lengthWritten s i m) := by
  have ws : Span (stack s) (frame s+16#64) 8 := workspace_span entry (by decide)
  have byteSpan (off : Nat) (h : off < 2) : Span (table s) (slotAddress s i+BitVec.ofNat 64 off) 1 := by
    intro a ha
    have z : a = 0 := by omega
    subst a
    simp only [BitVec.add_zero]
    apply slot_subset entry fit (off:=0) (n:=slotSize) (by simp) (by decide)
    exact slot_byte_inside entry fit (by change off < 96; omega)
  have first := datum.store (frame s+16#64) (slotAddress s i) 8 (Or.inl ws)
  have second := first.store (slotAddress s i) (Value.trunc .b s.regs.rdx) 1
    (Or.inr (by simpa using byteSpan 0 (by decide)))
  have third := second.store (slotAddress s i+1#64) (Value.trunc .b s.regs.r8) 1
    (Or.inr (by simpa using byteSpan 1 (by decide)))
  exact third

theorem sample_write_frame {g : Grants} {s : Cpu} (entry : Entry g s) {m : Mem}
    (datum : DataFrame s m) {i : Nat} (fit : i < capacity) (key : Bool) : DataFrame s (sampleWrite s m i key) := by
  have stackSpan : Span (stack s) (stack s).base 8 := by
    intro i hi
    exact Discv5.Bucket.X86_64.offset_in (entry.readValid (stack s) (by simp [readRegions])) (by change i < 80; omega)
  have saved := datum.store (stack s).base (sitePC s.rip (payloadNext key)) 8 (Or.inl stackSpan)
  unfold sampleWrite
  apply saved.copyWrite
  simpa [Discv5.Copy.X86_64.readBytes_length] using payload_in_table entry fit key

theorem length_write_here {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem)
    {i off : Nat} (fit : i < capacity) (inside : off < slotSize) :
    slotByte s (lengthWritten s i m) i off =
      if off = 0 then UInt8.ofBitVec ((Value.trunc .b s.regs.rdx).setWidth 8)
      else if off = 1 then UInt8.ofBitVec ((Value.trunc .b s.regs.r8).setWidth 8)
      else slotByte s m i off := by
  have hit := slot_byte_inside entry fit inside
  have tableHit := slot_subset entry fit (off:=0) (n:=slotSize) (by simp) (by decide) _ hit
  have stackAway : ∀ a < 8, slotAddress s i+BitVec.ofNat 64 off ≠ frame s+16#64+BitVec.ofNat 64 a := by
    intro a ha eq
    exact entry.stackApart (table s) (by simp) _
      (eq.symm ▸ workspace_span entry (off:=16) (by decide) a ha) tableHit
  have finite : off < 2^64 := by change off < 96 at inside; omega
  let base := slotAddress s i
  let mem := m.writeN (frame s+16#64) base 8
  have first : mem.writeN base (Value.trunc .b s.regs.rdx) 1 =
      writeBytes mem (base+BitVec.ofNat 64 0) [(Value.trunc .b s.regs.rdx).setWidth 8] := by
    simp [Mem.writeN,writeBytes]
  have second (n : Mem) : n.writeN (base+1#64) (Value.trunc .b s.regs.r8) 1 =
      writeBytes n (base+BitVec.ofNat 64 1) [(Value.trunc .b s.regs.r8).setWidth 8] := by
    simp [Mem.writeN,writeBytes]
  change UInt8.ofBitVec (((mem.writeN base (Value.trunc .b s.regs.rdx) 1).writeN
    (base+1#64) (Value.trunc .b s.regs.r8) 1).read (base+BitVec.ofNat 64 off)) = _
  rw [first,second,patch_octet _ _ 1 _ (by simp) _ finite,
    patch_octet _ _ 0 _ (by simp) _ finite]
  have memAway : mem.read (base+BitVec.ofNat 64 off) = m.read (base+BitVec.ofNat 64 off) :=
    Discv5.Bucket.X86_64.writeN_outside _ _ _ _ _ stackAway
  rw [memAway]
  by_cases z : off = 0
  · subst off; simp
  · by_cases o : off = 1
    · subst off; simp
    · simp [z,o,slotByte,base,show ¬ (1 ≤ off ∧ off < 1 + 1) by omega]

theorem install_here {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem)
    (datum : DataFrame s m) {i off : Nat} (fit : i < capacity) (inside : off < slotSize) :
    slotByte s (sampleWrite s (sampleWrite s (lengthWritten s i m) i true) i false) i off =
      overwriteByte (input s) (slotByte s m i) off := by
  have lenFrame := length_write_frame entry datum fit
  have keyFrame := sample_write_frame entry lenFrame fit true
  rw [sample_write_here entry _ keyFrame fit inside false,
    sample_write_here entry _ lenFrame fit inside true,
    length_write_here entry _ fit inside]
  have keyLen : (input s).key.length = keyLength s := by simp [input,byteList,keyLoan]
  have valLen : (input s).value.length = valueLength s := by simp [input,byteList,valueLoan]
  have keyBound := entry.keys.2
  have valBound := entry.values
  change keyLength s ≤ 16 at keyBound
  change valueLength s ≤ 64 at valBound
  unfold overwriteByte
  rw [keyLen,valLen]
  simp only [writeIndex,inputRegion,keyLoan,valueLoan,ite_true]
  by_cases z : off = 0
  · subst off
    simp [keyOffset,valueOffset,keyLength, Value.trunc, Size.mask, UInt8.ofNat]
    bv_decide
  · by_cases o : off = 1
    · subst off
      simp [keyOffset,valueOffset,valueLength, Value.trunc, Size.mask, UInt8.ofNat]
      bv_decide
    · by_cases v : 24 ≤ off ∧ off < 24 + valueLength s
      · have noKey : ¬ (8 ≤ off ∧ off < 8 + keyLength s) := by omega
        simp [z,o,v,noKey,keyOffset,valueOffset]
      · by_cases k : 8 ≤ off ∧ off < 8 + keyLength s
        · simp [z,o,v,k,keyOffset,valueOffset]
        · simp [z,o,v,k,keyOffset,valueOffset]

/-- Every completed replacement has the reference byte effect in its selected slot. -/
theorem replacement_selected_slot {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (same : (scan (input s).key (oldEntries s)).2 = true)
    (done : Completed s t events) {off : Nat} (inside : off < slotSize) :
    slotByte s t.mem (selected s) off = overwriteByte (input s) (slotByte s s.mem (selected s)) off := by
  obtain ⟨u,v,_,outside,complete,_,_,_,mem,_⟩ := replace_run entry _root_.X86_64.discv5_copy.equal same
  obtain ⟨rfl,_⟩ := completed_unique entry done complete
  have fit := selected_found entry same
  have datum : DataFrame s u.mem := ⟨fun a hs _ => outside a hs⟩
  rw [mem,install_here entry _ datum fit inside]
  have original : slotByte s u.mem (selected s) off = slotByte s s.mem (selected s) off := by
    unfold slotByte
    rw [outside]
    intro stackHit
    have hit := slot_byte_inside entry fit inside
    have tableHit := slot_subset entry fit (off:=0) (n:=slotSize) (by simp) (by decide) _ hit
    exact entry.stackApart (table s) (by simp) _ stackHit tableHit
  unfold overwriteByte
  split <;> simp_all

end Discv5.EntrySet.X86_64
