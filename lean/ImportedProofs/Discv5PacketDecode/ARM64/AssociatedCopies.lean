import ImportedProofs.Discv5PacketDecode.ARM64.Associated
import ImportedProofs.Discv5PacketDecode.ARM64.CopySlices

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Baseline (Region CallAccess)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside EncodedByteList)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Discv5.Bucket.ARM64 (write64_outside)
open Discv5.Copy.ARM64 (size kept)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

def associatedTailOps : List Instr := [moveRegister .x1 .x24, addImmediate .x2 .x26 23]

def associatedTail (s : State) : State :=
  ((s.writeReg64 .x1 (s.readReg64 .x24)).writeReg64 .x2 (s.readReg64 .x26 + 23#64)).setPC (s.pc + 8#64)

theorem associated_tail_effect (s : State) : runDecoded associatedTailOps s = associatedTail s := by
  simp [associatedTailOps, associatedTail, moveRegister, addImmediate, runDecoded,
    execInstWithSvc, execLogicalShift, execAddSubImm, evalLogical, evalAddSub, shiftVal, shift64,
    State.writeReg, State.writeReg64, State.readReg, State.readReg64, State.advancePC, State.setPC,
    RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc]

theorem associated_tail_trace (s : State) :
    decodedEvents associatedTailOps s = [sequential s.pc s.sp, sequential (s.pc + 4#64) s.sp] := by
  simp [associatedTailOps, decodedEvents, instructionObservation, sequential, dataAccesses, execInstWithSvc,
    moveRegister, addImmediate, execLogicalShift, execAddSubImm, evalLogical, evalAddSub, shiftVal, shift64,
    State.advancePC, State.readReg, State.readReg64, State.writeReg, State.writeReg64, RegFile.read, RegFile.write,
    BitVec.add_assoc]

theorem associated_tail_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 356 associatedTailOps = true := rfl

private theorem iv_call_decoded (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 352 = decode calls.copyIv := by
  change decode (calls.copyIv.extractLsb' 24 8 ++ calls.copyIv.extractLsb' 16 8 ++
    calls.copyIv.extractLsb' 8 8 ++ calls.copyIv.extractLsb' 0 8) = decode calls.copyIv
  rw [unpack_word]

private theorem associated_call_decoded (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 364 = decode calls.copyAssociated := by
  change decode (calls.copyAssociated.extractLsb' 24 8 ++ calls.copyAssociated.extractLsb' 16 8 ++
    calls.copyAssociated.extractLsb' 8 8 ++ calls.copyAssociated.extractLsb' 0 8) = decode calls.copyAssociated
  rw [unpack_word]

theorem list_header_frame (m : Memory) (base cap count : Addr) (p : Addr)
    (off : ¬ Discv5.Copy.ARM64.Within base 24 p) : (listHeader m base cap count).cells p = m.cells p := by
  have apart (delta : Nat) (fits : delta + 8 ≤ 24) :
      ¬ Discv5.Copy.ARM64.Within (base + BitVec.ofNat 64 delta) 8 p := by
    rintro ⟨i, inside, eq⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
    exact off ⟨delta + i, by omega, eq⟩
  unfold listHeader
  rw [write64_outside _ _ _ _ (apart 8 (by decide)),
    write64_outside _ _ _ _ (by simpa using apart 0 (by decide)),
    write64_outside _ _ _ _ (apart 16 (by decide))]

theorem encoded_list_bytes {m : Memory} {p : Addr} {capacity : Nat} {bytes : List UInt8}
    (cap : m.read64 p = BitVec.ofNat 64 capacity) (offset : m.read64 (p + 8#64) = 24#64)
    (count : m.read64 (p + 16#64) = BitVec.ofNat 64 bytes.length)
    (payload : Bytes m (p + 24#64) bytes) : EncodedByteList m p ⟨capacity, 24, ⟨bytes.toArray⟩⟩ := by
  refine ⟨cap, offset, ?_, ?_⟩
  · simpa only [List.size_toArray] using count
  · intro i
    have hi : i.val < bytes.length := by simpa only [List.size_toArray] using i.isLt
    let data : ByteArray := ⟨bytes.toArray⟩
    change m.read8 (p + BitVec.ofNat 64 (24 + i.val)) = data[i.val]!.toBitVec
    rw [getElem!_pos data i.val i.isLt, BitVec.ofNat_add, ← BitVec.add_assoc]
    change m.read8 (p + 24#64 + BitVec.ofNat 64 i.val) = bytes.toArray[i.val].toBitVec
    rw [List.getElem_toArray]
    exact payload i.val hi

theorem Bytes.append {m : Memory} {base : Addr} {left right : List UInt8}
    (a : Bytes m base left) (b : Bytes m (base + BitVec.ofNat 64 left.length) right) :
    Bytes m base (left ++ right) := by
  intro i hi
  by_cases h : i < left.length
  · rw [List.getElem_append_left h]
    exact a i h
  · rw [List.getElem_append_right (Nat.le_of_not_lt h)]
    have index : i - left.length < right.length := by simp only [List.length_append] at hi; omega
    have byteAt := b (i - left.length) index
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le (Nat.le_of_not_lt h)] at byteAt

structure AssociatedResult (s t : State) (iv clear : List UInt8) (n : Nat) : Prop where
  stack : t.sp = s.sp
  header : t.readReg64 .x21 = s.readReg64 .x21
  clearPtr : t.readReg64 .x24 = s.readReg64 .x24
  flag : t.readReg64 .x25 = s.readReg64 .x25
  count : t.readReg64 .x26 = s.readReg64 .x26
  encoded : EncodedByteList t.mem (s.readReg64 .x21 + 528#64) ⟨536, 24, ⟨(iv ++ clear.take (23 + n)).toArray⟩⟩
  frame : ∀ p, ¬(⟨s.readReg64 .x21 + 528#64, 63 + n⟩ : Region).Contains p → t.mem.cells p = s.mem.cells p

def associatedTrace (base sp copy header masked : Addr) (count : Nat) : List InstructionObservation :=
  associatedSetupTrace (base + 312#64) sp header ++
  headerCopyTrace (base + 352#64) sp copy header (header + 552#64) 16 ++
  [sequential (base + 356#64) sp, sequential (base + 360#64) sp] ++
  headerCopyTrace (base + 364#64) sp copy masked (header + 568#64) (23 + count)

theorem Entry.associated_copies {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {packet : ByteList} {nodeId : NodeId} {trace : List InstructionObservation}
    {iv clear : List UInt8} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s trace t)
    (pc : t.pc = base + 312#64) (live : t.status = .Running) (sp : t.sp = localBase s)
    (header : t.readReg64 .x21 = s.readReg64 .x2) (clearPtr : t.readReg64 .x24 = localBase s + 544#64)
    (ivLength : iv.length = 16) (ivBytes : Bytes t.mem (s.readReg64 .x2) iv)
    (plain : Bytes t.mem (t.readReg64 .x24) clear)
    (bound : (t.readReg64 .x26).toNat ≤ 473)
    (enough : 23 + (t.readReg64 .x26).toNat ≤ clear.length) :
    ∃ out events, LinkedExecution (imageAt base copy ctr loadBE calls) t events out ∧
      events.length ≤ 102 + 5 * (23 + (t.readReg64 .x26).toNat) ∧
      out.pc = base + 368#64 ∧ out.status = .Running ∧
      AssociatedResult t out iv clear (t.readReg64 .x26).toNat ∧
      events = associatedTrace base (localBase s) copy (s.readReg64 .x2)
        ((stackBuffer s).base + 1968#64) (t.readReg64 .x26).toNat := by
  let n := (t.readReg64 .x26).toNat
  let wr := associatedArgs t
  have writable (off : Nat) (fit : off + 8 ≤ 1064) :
      t.mem.canWrite (t.readReg64 .x21 + BitVec.ofNat 64 off) 8 = true := by
    rw [header]
    exact linked_preserves_write run _ _ (caller_region_write _ _ entry.headerAccess.valid entry.headerAccess.writes off 8 fit)
  obtain ⟨before, descriptors, beforeLen, callPC, descTrace⟩ := associated_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    pc (run.keeps_code entry.wrapperImage) live (writable 528 (by decide)) (writable 536 (by decide)) (writable 544 (by decide))
  have args := associated_args t
  have ivCall := (iv_call_decoded calls).trans entry.relocations.copyIv
  have ivResume : decodeAt (fun addr => program addr calls) 356 = some (moveRegister .x1 .x24) := rfl
  obtain ⟨u, ivEvents, ivRun, ivCost, ivResult, _, ivTrace⟩ := entry.header_header_copy placed (run.append descriptors) callPC
    (by decide) ivCall ivResume (show wr.status = .Running from live) (args.2.2.2.2.2.2.2.1.trans sp)
    0 552 16 (by decide) (by decide) (.inl (by decide))
    ⟨args.1.trans (by rw [header]; rfl), args.2.1.trans (by rw [header]; simp [headerBuffer]), by
      change (wr.readReg64 .x2).toNat = 16; rw [args.2.2.1]; rfl⟩
  have uPc : u.pc = base + 356#64 := by rw [ivResult.returned, callPC, BitVec.add_assoc]; rfl
  let v := associatedTail u
  have staged := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) (associated_tail_checked calls) uPc
    ((run.append (descriptors.append ivRun)).keeps_code entry.wrapperImage)
    (show (runDecoded associatedTailOps u).status = .Running by rw [associated_tail_effect]; exact ivResult.live)
  rw [associated_tail_effect] at staged
  have vPc : v.pc = base + 364#64 := by change u.pc + 8#64 = _; rw [uPc, BitVec.add_assoc]; rfl
  have countReg : u.readReg64 .x26 = t.readReg64 .x26 := (ivResult.reg 26 (by decide) (by decide)).trans args.2.2.2.2.2.2.1
  have sourceReg : u.readReg64 .x24 = t.readReg64 .x24 := (ivResult.reg 24 (by decide) (by decide)).trans args.2.2.2.2.1
  have sourceAddress : t.readReg64 .x24 = (stackBuffer s).base + 1968#64 := by rw [clearPtr, local_base_eq, BitVec.add_assoc]; rfl
  have vStack : v.sp = localBase s := by
    have save := congrArg State.sp ivResult.preserved
    exact save.trans (args.2.2.2.2.2.2.2.1.trans sp)
  have ptrResult : u.readReg64 .x0 = s.readReg64 .x2 + 568#64 := by
    rw [ivResult.destination]
    change s.readReg64 .x2 + 552#64 + 16#64 = _
    rw [BitVec.add_assoc]
    rfl
  have vArgs : v.readReg64 .x0 = s.readReg64 .x2 + 568#64 ∧
      v.readReg64 .x1 = (stackBuffer s).base + 1968#64 ∧ size v = 23 + n := by
    have rv : v.readReg64 .x0 = u.readReg64 .x0 ∧ v.readReg64 .x1 = u.readReg64 .x24 ∧
        v.readReg64 .x2 = u.readReg64 .x26 + 23#64 := by
      simp [v, associatedTail, State.writeReg64, State.readReg64, State.setPC, RegFile.read, RegFile.write]
    refine ⟨rv.1.trans ptrResult, rv.2.1.trans (sourceReg.trans sourceAddress), ?_⟩
    change (v.readReg64 .x2).toNat = _
    rw [rv.2.2, countReg, BitVec.toNat_add]
    change (n + 23) % 2^64 = _
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have clearCall := (associated_call_decoded calls).trans entry.relocations.copyAssociated
  have clearResume : decodeAt (fun addr => program addr calls) 368 = some (addImmediate .x10 .x21 200) := rfl
  obtain ⟨out, clearEvents, clearRun, clearCost, clearResult, _, clearTrace⟩ :=
    entry.stack_header_copy placed (run.append (descriptors.append (ivRun.append staged))) vPc (by decide)
      clearCall clearResume (show v.status = .Running from ivResult.live) vStack 1968 568 (23 + n)
      (by omega) (by omega) vArgs
  have outPC : out.pc = base + 368#64 := by rw [clearResult.returned, vPc, BitVec.add_assoc]; rfl
  let h := s.readReg64 .x2
  have memory : wr.mem = listHeader t.mem (h + 528#64) 536#64 (t.readReg64 .x26 + 39#64) := by rw [args.2.2.2.2.2.2.2.2, header]
  have ivSrc : Bytes wr.mem h iv := by
    intro i inside
    have cells : wr.mem.cells (h + BitVec.ofNat 64 i) = t.mem.cells (h + BitVec.ofNat 64 i) := by
      rw [memory]
      apply list_header_frame
      simpa only [BitVec.add_zero] using outside_slots h 0 16 24 528 (.inl (by decide)) (by decide) (by decide)
        i (by rwa [ivLength] at inside)
    rw [read8_of_cell _ cells]
    exact ivBytes i inside
  have firstIv : Bytes u.mem (h + 552#64) iv := ivResult.bytes (by simpa [regionSlice, headerBuffer, h] using ivSrc) ivLength.symm
  have secondStable (p : Addr) (away : ¬(regionSlice (headerBuffer s) 568 (23 + n)).Contains p) :
      out.mem.cells p = u.mem.cells p := clearResult.frame p away
  have outIv : Bytes out.mem (h + 552#64) iv := by
    intro i inside
    have avoid : ¬(regionSlice (headerBuffer s) 568 (23 + n)).Contains (h + 552#64 + BitVec.ofNat 64 i) := by
      intro hit
      exact outside_slots h 552 16 (23+n) 568 (.inl (by decide)) (by decide) (by omega) i
        (by rwa [ivLength] at inside) (region_within hit)
    rw [read8_of_cell _ (secondStable _ avoid)]
    exact firstIv i inside
  have clearSrc : Bytes u.mem (t.readReg64 .x24) (clear.take (23+n)) := by
    intro i inside
    have fit : i < clear.length := by rw [List.length_take] at inside; omega
    have lo : i < 23 + n := by rw [List.length_take] at inside; omega
    let p := t.readReg64 .x24 + BitVec.ofNat 64 i
    have inStack : (stackBuffer s).Contains p := by
      unfold p
      rw [sourceAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ entry.stackAccess.valid _ (by change 1968 + i < 2560; omega)
    have offHeader := fun k => entry.headerStack p ⟨k, inStack⟩
    have stableIv := ivResult.frame p (fun hit => offHeader
      (regionSlice_inside (headerBuffer s) 552 16 entry.headerAccess.valid (by change 568 ≤ 1064; decide) p hit))
    have stableWr : wr.mem.cells p = t.mem.cells p := by
      rw [memory]
      refine list_header_frame _ _ _ _ p (fun hit => offHeader ?_)
      apply regionSlice_inside (headerBuffer s) 528 24 entry.headerAccess.valid (by change 552 ≤ 1064; decide) p
      exact within_region (regionSlice_valid (headerBuffer s) 528 24 entry.headerAccess.valid (by change 552 ≤ 1064; decide)) hit
    rw [read8_of_cell p (stableIv.trans stableWr), List.getElem_take]
    exact plain i fit
  have clearLength : (clear.take (23 + n)).length = 23 + n := by rw [List.length_take, Nat.min_eq_left enough]
  have clearPart : Bytes out.mem (h + 568#64) (clear.take (23 + n)) :=
    clearResult.bytes (by change Bytes u.mem ((stackBuffer s).base + 1968#64) _; rwa [← sourceAddress]) clearLength.symm
  have payload : Bytes out.mem (h + 552#64) (iv ++ clear.take (23 + n)) :=
    outIv.append (by rw [ivLength, BitVec.add_assoc]; exact clearPart)
  have descriptorsStable (off : Nat) (fit : off + 8 ≤ 552) :
      out.mem.read64 (h + BitVec.ofNat 64 off) = wr.mem.read64 (h + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    have avoids (a count : Nat) (ha : 552 ≤ a) (fits : a + count ≤ 1064) :
        ¬(regionSlice (headerBuffer s) a count).Contains (h + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) :=
      fun hit => outside_slots h off 8 count a (.inl (by omega)) (by omega) (by omega) i.val i.isLt (region_within hit)
    exact (secondStable _ (avoids 568 (23+n) (by decide) (by omega))).trans
      (ivResult.frame _ (avoids 552 16 (by decide) (by decide)))
  have fields := listHeader_fields t.mem (h + 528#64) 536#64 (t.readReg64 .x26 + 39#64)
  have num : t.readReg64 .x26 + 39#64 = BitVec.ofNat 64 (iv ++ clear.take (23 + n)).length := by
    rw [List.length_append, ivLength, clearLength, BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc]
    change t.readReg64 .x26 + 39#64 = 39#64 + BitVec.ofNat 64 n
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm]
  refine ⟨out, _, descriptors.append (ivRun.append (staged.append clearRun)), ?_, outPC, clearResult.live, ?_, ?_⟩
  · simp only [List.length_append, beforeLen]
    change 10 + (ivEvents.length + (2 + clearEvents.length)) ≤ _
    omega
  · have registers (r : Fin 31) (atLeast : 4 ≤ r.val) (notLR : r.val ≠ 30) :
        out.readReg64 (.gpr r.val) = wr.readReg64 (.gpr r.val) := by
      have h := (clearResult.reg r atLeast notLR).trans (show v.readReg64 (.gpr r.val) = u.readReg64 (.gpr r.val) by
        have h1 : BitVec.ofNat 5 r.val ≠ 1#5 := by intro q; have e := congrArg BitVec.toNat q; simp at e; omega
        have h2 : BitVec.ofNat 5 r.val ≠ 2#5 := by intro q; have e := congrArg BitVec.toNat q; simp at e; omega
        simp [v, associatedTail, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC, h1, h2])
      exact h.trans (ivResult.reg r atLeast notLR)
    have stack : out.sp = t.sp := by
      have a := congrArg State.sp clearResult.preserved
      have b := congrArg State.sp ivResult.preserved
      exact a.trans (b.trans args.2.2.2.2.2.2.2.1)
    refine ⟨stack,
      (registers 21 (by decide) (by decide)).trans args.2.2.2.1,
      (registers 24 (by decide) (by decide)).trans args.2.2.2.2.1,
      (registers 25 (by decide) (by decide)).trans args.2.2.2.2.2.1,
      (registers 26 (by decide) (by decide)).trans args.2.2.2.2.2.2.1,
      ?_, ?_⟩
    · rw [header]
      apply encoded_list_bytes
      · rw [descriptorsStable 528 (by decide), memory]; exact fields.1
      · change out.mem.read64 (h + 528#64 + 8#64) = _
        rw [BitVec.add_assoc]
        change out.mem.read64 (h + BitVec.ofNat 64 536) = _
        rw [descriptorsStable 536 (by decide), memory]
        simpa only [BitVec.add_assoc] using fields.2.1
      · change out.mem.read64 (h + 528#64 + 16#64) = _
        rw [BitVec.add_assoc]
        change out.mem.read64 (h + BitVec.ofNat 64 544) = _
        rw [descriptorsStable 544 (by decide), memory]
        simpa only [BitVec.add_assoc] using fields.2.2.trans num
      · rw [BitVec.add_assoc]; exact payload
    · intro p no
      rw [header] at no
      have area : (⟨h + 528#64, 63 + n⟩ : Region).Valid :=
        regionSlice_valid (headerBuffer s) 528 (63+n) entry.headerAccess.valid (by change 528 + (63+n) ≤ 1064; omega)
      have off (delta count : Nat) (covers : delta + count ≤ 63 + n) :
          ¬Discv5.Copy.ARM64.Within (h + 528#64 + BitVec.ofNat 64 delta) count p := by
        rintro ⟨i, fit, eq⟩
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
        exact no (within_region area ⟨delta + i, by change delta + i < 63 + n; omega, eq⟩)
      have ivOff : ¬(regionSlice (headerBuffer s) 552 16).Contains p := fun hit =>
        off 24 16 (by omega) (by rw [BitVec.add_assoc]; exact region_within hit)
      have clearOff : ¬(regionSlice (headerBuffer s) 568 (23+n)).Contains p := fun hit =>
        off 40 (23+n) (by omega) (by rw [BitVec.add_assoc]; exact region_within hit)
      apply (secondStable p clearOff).trans ((ivResult.frame p ivOff).trans ?_)
      rw [memory]
      exact list_header_frame _ _ _ _ p (by simpa only [BitVec.add_zero] using off 0 24 (by omega))
  · have uStack : u.sp = localBase s := vStack
    unfold associatedTrace
    rw [descTrace, ivTrace, associated_tail_trace, clearTrace, callPC, args.2.2.2.2.2.2.2.1, sp,
      header, uPc, uStack, vPc, vStack, BitVec.add_assoc]
    simp only [headerBuffer, BitVec.add_zero, List.append_assoc]
    rfl

end Discv5.PacketDecode.ARM64
