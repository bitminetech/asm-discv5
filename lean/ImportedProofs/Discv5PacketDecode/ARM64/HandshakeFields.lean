import ImportedProofs.Discv5PacketDecode.ARM64.RecordCopy

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside EncodedByteList)
open Crypto.Poly1305.ARM64 (decodeAt)
open Discv5.Bucket.ARM64 (write64_outside read64_write64 read64_write64_disjoint)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

theorem CopyResult.stack {copy : Addr} {s t : State} {src dst : Region}
    (c : CopyResult copy s t src dst) : t.sp = s.sp := by
  have h := congrArg State.sp c.preserved
  exact h

theorem CopyResult.fixed_reg {copy : Addr} {s t : State} {src dst : Region}
    {outOff inOff : BitVec 12} {count : BitVec 16}
    (c : CopyResult copy (fixedCopyArgs s outOff inOff count) t src dst)
    (r : Fin 31) (lower : 4 ≤ r.val) (notLR : r.val ≠ 30) :
    t.readReg64 (.gpr r.val) = s.readReg64 (.gpr r.val) := by
  have neq (n : Nat) (bound : n < 3) : BitVec.ofNat 5 r.val ≠ BitVec.ofNat 5 n := by
    intro same
    have h := congrArg BitVec.toNat same
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := r.isLt; omega : r.val < 2^5),
      Nat.mod_eq_of_lt (by omega : n < 2^5)] at h
    omega
  rw [c.reg r lower notLR]
  simp [fixedCopyArgs, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write,
    neq 0 (by decide), neq 1 (by decide), neq 2 (by decide)]

theorem Entry.copy_keeps_stack_bytes {base copy ctr loadBE : Addr} {calls : CallWords} {s t u : State}
    {packet : ByteList} {nodeId : NodeId} {off count : Nat} {start : Addr} {data : List UInt8}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (frame : ∀ p, ¬(regionSlice (headerBuffer s) off count).Contains p → u.mem.cells p = t.mem.cells p)
    (fit : off + count ≤ 1064)
    (read : Bytes t.mem start data) (valid : (⟨start, data.length⟩ : Region).Valid)
    (apart : ∀ p, (⟨start, data.length⟩ : Region).Contains p → (stackBuffer s).Contains p) :
    Bytes u.mem start data :=
  read.stays (fun p h => frame p (fun hit => entry.headerStack p
    ⟨regionSlice_inside (headerBuffer s) off count entry.headerAccess.valid fit p hit, apart p h⟩)) valid

theorem Entry.handshake_source_stays {base copy ctr loadBE : Addr} {calls : CallWords} {s t u : State}
    {packet : ByteList} {nodeId : NodeId} {off count : Nat} {data : List UInt8}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (frame : ∀ p, ¬(regionSlice (headerBuffer s) off count).Contains p → u.mem.cells p = t.mem.cells p)
    (fit : off + count ≤ 1064) (dataFit : data.length ≤ 473)
    (read : Bytes t.mem ((stackBuffer s).base + 1991#64) data) :
    Bytes u.mem ((stackBuffer s).base + 1991#64) data :=
  entry.copy_keeps_stack_bytes frame fit read
    (regionSlice_valid (stackBuffer s) 1991 data.length entry.stackAccess.valid (by change 1991 + data.length ≤ 2560; omega))
    (regionSlice_inside (stackBuffer s) 1991 data.length entry.stackAccess.valid (by change 1991 + data.length ≤ 2560; omega))

theorem Bytes.header_slice_stays {s t u : State} {dst count off : Nat} {data : List UInt8}
    (bytes : Bytes t.mem ((headerBuffer s).base + BitVec.ofNat 64 off) data)
    (frame : ∀ p, ¬(regionSlice (headerBuffer s) dst count).Contains p → u.mem.cells p = t.mem.cells p)
    (apart : off + data.length ≤ dst ∨ dst + count ≤ off)
    (dataFit : off + data.length ≤ 1064) (sliceFit : dst + count ≤ 1064) :
    Bytes u.mem ((headerBuffer s).base + BitVec.ofNat 64 off) data := by
  intro i inside
  rw [read8_of_cell _ (frame _ (fun hit => outside_slots (headerBuffer s).base off data.length count dst
    apart (by omega) (by omega) i inside (region_within hit)))]
  exact bytes i inside

theorem write_count_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 540#64) (loaded : (program base calls).CodeLoaded s.mem)
    (live : s.status = .Running) (write : s.mem.canWrite (s.readReg64 .x21 + 216#64) 8 = true) :
    let t := (s.setMem (s.mem.write64 (s.readReg64 .x21 + 216#64) (s.readReg64 .x9))).advancePC
    ∃ events, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧ events.length = 1 ∧ t.pc = base + 544#64 ∧
      events = [⟨base + 540#64, base + 544#64, s.sp, s.sp, [⟨true, s.readReg64 .x21 + 216#64, 8⟩]⟩] := by
  let op := storeWord .x9 .x21 216#64
  have effect := store_word_effect s .x9 .x21 216#64 (by decide) write
  have run := one_step (copy := copy) (ctr := ctr) (loadBE := loadBE) pc (by decide)
    (show decodeAt (fun addr => program addr calls) 540 = some op from rfl) loaded (.localStep (by rfl)) live
    (by rw [effect]; exact live)
  rw [effect] at run
  have next : s.pc + 4#64 = base + 544#64 := by rw [pc, BitVec.add_assoc]; rfl
  refine ⟨_, run, rfl, next, ?_⟩
  unfold instructionObservation
  rw [show execInstWithSvc noSyscalls op s = (s.setMem
    (s.mem.write64 (s.readReg64 .x21 + 216#64) (s.readReg64 .x9))).advancePC from effect]
  change [(⟨s.pc, s.pc + 4#64, s.sp, s.sp, [⟨true, s.readReg64 .x21 + 216#64, 8⟩]⟩ : InstructionObservation)] = _
  rw [next, pc]

theorem handshake_call_decoded (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 556 = decode calls.copyHandshakeId ∧
    decodeAt (fun addr => program addr calls) 572 = decode calls.copySignature ∧
    decodeAt (fun addr => program addr calls) 588 = decode calls.copyKey := by
  constructor
  · change decode (calls.copyHandshakeId.extractLsb' 24 8 ++ calls.copyHandshakeId.extractLsb' 16 8 ++
      calls.copyHandshakeId.extractLsb' 8 8 ++ calls.copyHandshakeId.extractLsb' 0 8) = decode calls.copyHandshakeId
    rw [unpack_word]
  constructor
  · change decode (calls.copySignature.extractLsb' 24 8 ++ calls.copySignature.extractLsb' 16 8 ++
      calls.copySignature.extractLsb' 8 8 ++ calls.copySignature.extractLsb' 0 8) = decode calls.copySignature
    rw [unpack_word]
  · change decode (calls.copyKey.extractLsb' 24 8 ++ calls.copyKey.extractLsb' 16 8 ++
      calls.copyKey.extractLsb' 8 8 ++ calls.copyKey.extractLsb' 0 8) = decode calls.copyKey
    rw [unpack_word]

structure HandshakeFields (m : Memory) (h : Addr) (data : List UInt8) : Prop where
  id : Bytes m (h + 40#64) (data.take 32)
  signature : Bytes m (h + 96#64) ((data.drop 34).take 64)
  key : Bytes m (h + 160#64) ((data.drop 98).take 33)
  record : EncodedByteList m (h + 200#64) ⟨324, 24, ⟨(data.drop 131).toArray⟩⟩

def handshakeFieldsTrace (base sp copy input header : Addr) (recordCount : Nat) :
    List InstructionObservation :=
  [⟨base + 540#64, base + 544#64, sp, sp, [⟨true, header + 216#64, 8⟩]⟩] ++
    fixedAuthCopyTrace (base + 544#64) sp copy (input + 1991#64) (header + 40#64) 32 ++
    fixedAuthCopyTrace (base + 560#64) sp copy (input + 2025#64) (header + 96#64) 64 ++
    fixedAuthCopyTrace (base + 576#64) sp copy (input + 2089#64) (header + 160#64) 33 ++
    recordCopyTrace base sp copy (input + 2122#64) header recordCount

theorem Entry.handshake_fields {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {packet : ByteList} {nodeId : NodeId} {trace : List InstructionObservation} {data : List UInt8}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s trace t)
    (pc : t.pc = base + 540#64) (live : t.status = .Running) (stack : t.sp = localBase s)
    (header : t.readReg64 .x21 = s.readReg64 .x2)
    (source : t.readReg64 .x24 = (stackBuffer s).base + 1991#64)
    (enough : 131 ≤ data.length) (limit : data.length ≤ 431)
    (plain : Bytes t.mem (t.readReg64 .x24) data)
    (count : t.readReg64 .x9 = BitVec.ofNat 64 (data.length - 131))
    (cap : t.mem.read64 (s.readReg64 .x2 + 200#64) = 324#64)
    (offset : t.mem.read64 (s.readReg64 .x2 + 208#64) = 24#64) :
    ∃ out events, LinkedExecution (imageAt base copy ctr loadBE calls) t events out ∧
      events.length ≤ 678 + 5 * (data.length - 131) ∧ out.pc = base + 608#64 ∧
      out.status = .Running ∧ out.sp = localBase s ∧ HandshakeFields out.mem (s.readReg64 .x2) data ∧
      (∀ p, ¬(regionSlice (headerBuffer s) 40 484).Contains p → out.mem.cells p = t.mem.cells p) ∧
      events = handshakeFieldsTrace base (localBase s) copy (stackBuffer s).base (s.readReg64 .x2)
        (data.length - 131) := by
  let h := s.readReg64 .x2
  let u := (t.setMem (t.mem.write64 (t.readReg64 .x21 + 216#64) (t.readReg64 .x9))).advancePC
  have canWrite : t.mem.canWrite (t.readReg64 .x21 + 216#64) 8 = true := by
    rw [header]
    exact linked_preserves_write run _ _ (caller_region_write _ _ entry.headerAccess.valid entry.headerAccess.writes
      216 8 (by change 224 ≤ 1064; decide))
  obtain ⟨start, store, len, uPc, storeTrace⟩ := write_count_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    pc (run.keeps_code entry.wrapperImage) live canWrite
  have wordFrame (p : Addr) (outside : ¬(regionSlice (headerBuffer s) 216 8).Contains p) :
      u.mem.cells p = t.mem.cells p := by
    change (t.mem.write64 (t.readReg64 .x21 + 216#64) (t.readReg64 .x9)).cells p = _
    rw [header]
    exact write64_outside _ _ _ _ (fun hit => outside (within_region
      (regionSlice_valid (headerBuffer s) 216 8 entry.headerAccess.valid (by change 224 ≤ 1064; decide)) hit))
  have uPlain : Bytes u.mem ((stackBuffer s).base + 1991#64) data :=
    entry.handshake_source_stays wordFrame (by decide) (by omega) (by rwa [source] at plain)
  have stages := handshake_call_decoded calls
  have idCall := stages.1.trans entry.relocations.copyHandshakeId
  have sigCall := stages.2.1.trans entry.relocations.copySignature
  have keyCall := stages.2.2.trans entry.relocations.copyKey
  have idCont : decodeAt (fun addr => program addr calls) 560 = some (addImmediate .x0 .x21 96) := rfl
  have sigCont : decodeAt (fun addr => program addr calls) 576 = some (addImmediate .x0 .x21 160) := rfl
  have keyCont : decodeAt (fun addr => program addr calls) 592 = some (addImmediate .x0 .x21 224) := rfl
  obtain ⟨a, idEvents, idRun, idCost, idResult, idTrace⟩ := entry.fixed_auth_copy placed (run.append store)
    uPc (by decide) 40 0 32 (by rfl) idCall idCont live stack header source (by decide) (by decide)
  have aPc : a.pc = base + 560#64 := idResult.returned_from_fixed uPc
  have aStack : a.sp = localBase s := idResult.stack.trans stack
  have aHeader : a.readReg64 .x21 = h := (idResult.fixed_reg 21 (by decide) (by decide)).trans header
  have aSource : a.readReg64 .x24 = (stackBuffer s).base + 1991#64 :=
    (idResult.fixed_reg 24 (by decide) (by decide)).trans source
  have aPlain := entry.handshake_source_stays idResult.frame (by decide) (by omega : data.length ≤ 473) uPlain
  have throughId := store.append idRun
  obtain ⟨b, sigEvents, sigRun, sigCost, sigResult, sigTrace⟩ := entry.fixed_auth_copy placed (run.append throughId)
    aPc (by decide) 96 34 64 (by rfl) sigCall sigCont idResult.live aStack aHeader aSource (by decide) (by decide)
  have bPc : b.pc = base + 576#64 := sigResult.returned_from_fixed aPc
  have bStack := sigResult.stack.trans aStack
  have bHeader := (sigResult.fixed_reg 21 (by decide) (by decide)).trans aHeader
  have bSource := (sigResult.fixed_reg 24 (by decide) (by decide)).trans aSource
  have bPlain := entry.handshake_source_stays sigResult.frame (by decide) (by omega : data.length ≤ 473) aPlain
  have throughSig := throughId.append sigRun
  obtain ⟨c, keyEvents, keyRun, keyCost, keyResult, keyTrace⟩ := entry.fixed_auth_copy placed (run.append throughSig)
    bPc (by decide) 160 98 33 (by rfl) keyCall keyCont sigResult.live bStack bHeader bSource (by decide) (by decide)
  have cPc : c.pc = base + 592#64 := keyResult.returned_from_fixed bPc
  have cStack := keyResult.stack.trans bStack
  have cHeader := (keyResult.fixed_reg 21 (by decide) (by decide)).trans bHeader
  have cSource : c.readReg64 .x24 = (stackBuffer s).base + 1991#64 := (keyResult.fixed_reg 24 (by decide) (by decide)).trans bSource
  have cPlain := entry.handshake_source_stays keyResult.frame (by decide) (by omega : data.length ≤ 473) bPlain
  have throughKey := throughSig.append keyRun
  have descriptor (off : Nat) (low : 200 ≤ off) (high : off + 8 ≤ 224) :
      c.mem.read64 (h + BitVec.ofNat 64 off) = u.mem.read64 (h + BitVec.ofNat 64 off) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    have apart (start n : Nat) (earlier : start + n ≤ 200) (p : Addr)
        (point : p = h + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val) :
        ¬(regionSlice (headerBuffer s) start n).Contains p := by
      rw [point]
      exact fun hit => outside_slots h off 8 n start (.inr (by omega)) (by omega) (by omega)
        i.val i.isLt (region_within hit)
    exact (keyResult.frame _ (apart 160 33 (by decide) _ rfl)).trans
      ((sigResult.frame _ (apart 96 64 (by decide) _ rfl)).trans (idResult.frame _ (apart 40 32 (by decide) _ rfl)))
  have beforeCount : u.mem = t.mem.write64 (h + 216#64) (t.readReg64 .x9) := by
    change t.mem.write64 (t.readReg64 .x21 + 216#64) (t.readReg64 .x9) = _
    rw [header]
  have savedCap : c.mem.read64 (h + 200#64) = 324#64 := by
    rw [descriptor 200 (by decide) (by decide), beforeCount, read64_write64_disjoint]
    · exact cap
    · exact fun i hi => outside_slots h 200 8 8 216 (.inl (by decide)) (by decide) (by decide) i hi
  have savedOffset : c.mem.read64 (h + 208#64) = 24#64 := by
    rw [descriptor 208 (by decide) (by decide), beforeCount, read64_write64_disjoint]
    · exact offset
    · exact fun i hi => outside_slots h 208 8 8 216 (.inl (by decide)) (by decide) (by decide) i hi
  have tailLen : (data.drop 131).length = data.length - 131 := List.length_drop
  have savedCount : c.mem.read64 (h + 216#64) = BitVec.ofNat 64 (data.drop 131).length := by
    rw [descriptor 216 (by decide) (by decide), beforeCount, read64_write64, count, tailLen]
  have tailBytes : Bytes c.mem (c.readReg64 .x24 + 131#64) (data.drop 131) := by
    rw [cSource]
    have hs := cPlain.slice 131 (data.length - 131) (by omega)
    rw [← tailLen, List.take_length] at hs
    exact hs
  obtain ⟨out, recEvents, recRun, recCost, outPC, outLive, outStack, record, recFrame, recTrace⟩ :=
    entry.record_copy placed (run.append throughKey) cPc keyResult.live cStack cHeader cSource
      savedCap savedOffset savedCount (by rw [tailLen]; omega) tailBytes
  have idLen : (data.take 32).length = 32 := by simp only [List.length_take]; omega
  have sigLen : ((data.drop 34).take 64).length = 64 := by simp only [List.length_take, List.length_drop]; omega
  have keyLen : ((data.drop 98).take 33).length = 33 := by simp only [List.length_take, List.length_drop]; omega
  have idPlain : Bytes a.mem (h + 40#64) (data.take 32) := idResult.bytes
    (by simpa only [List.drop_zero, BitVec.add_zero] using uPlain.slice 0 32 (by omega)) idLen.symm
  have sigPlain : Bytes b.mem (h + 96#64) ((data.drop 34).take 64) := sigResult.bytes
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using aPlain.slice 34 64 (by omega)) sigLen.symm
  have keyPlain : Bytes c.mem (h + 160#64) ((data.drop 98).take 33) := keyResult.bytes
    (by simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using bPlain.slice 98 33 (by omega)) keyLen.symm
  have idB := idPlain.header_slice_stays (s := s) (off := 40) sigResult.frame (.inl (by rw [idLen]; decide)) (by omega) (by decide)
  have idC := idB.header_slice_stays (s := s) (off := 40) keyResult.frame (.inl (by rw [idLen]; decide)) (by omega) (by decide)
  have idOut := idC.header_slice_stays (s := s) (off := 40) recFrame (.inl (by omega)) (by omega) (by omega)
  have sigC := sigPlain.header_slice_stays (s := s) (off := 96) keyResult.frame (.inl (by rw [sigLen]; decide)) (by omega) (by decide)
  have sigOut := sigC.header_slice_stays (s := s) (off := 96) recFrame (.inl (by omega)) (by omega) (by omega)
  have keyOut := keyPlain.header_slice_stays (s := s) (off := 160) recFrame (.inl (by omega)) (by omega) (by omega)
  refine ⟨out, _, throughKey.append recRun, ?_, outPC, outLive, outStack, ⟨idOut, sigOut, keyOut, record⟩, ?_, ?_⟩
  · simp only [List.length_append, len]
    change idEvents.length ≤ 168 at idCost
    change sigEvents.length ≤ 328 at sigCost
    change keyEvents.length ≤ 173 at keyCost
    rw [tailLen] at recCost
    omega
  · intro p outside
    have cover (off count : Nat) (lo : 40 ≤ off) (hi : off + count ≤ 524) :
        ¬(regionSlice (headerBuffer s) off count).Contains p := by
      intro inSmall
      obtain ⟨i, within, eq⟩ := region_within inSmall
      change i < count at within
      change p = h + BitVec.ofNat 64 off + BitVec.ofNat 64 i at eq
      have addr : p = h + 40#64 + BitVec.ofNat 64 (off - 40 + i) := by
        rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
          ← Nat.add_assoc, Nat.add_sub_of_le lo]
      exact outside (within_region (regionSlice_valid (headerBuffer s) 40 484 entry.headerAccess.valid
        (by change 524 ≤ 1064; decide)) ⟨off - 40 + i, by change off - 40 + i < 484; omega, addr⟩)
    exact (recFrame p (cover 224 _ (by decide) (by omega))).trans
      ((keyResult.frame p (cover 160 33 (by decide) (by decide))).trans
        ((sigResult.frame p (cover 96 64 (by decide) (by decide))).trans
         ((idResult.frame p (cover 40 32 (by decide) (by decide))).trans
          (wordFrame p (cover 216 8 (by decide) (by decide))))))
  · have uSP : u.sp = localBase s := stack
    have idTrace' : idEvents = fixedAuthCopyTrace (base + 544#64) (localBase s) copy
        ((stackBuffer s).base + 1991#64) (s.readReg64 .x2 + 40#64) 32 := by
      rw [idTrace, uPc]
      change fixedAuthCopyTrace _ u.sp _ _ _ _ = _
      rw [uSP]
      rfl
    simp only [handshakeFieldsTrace, List.append_assoc, storeTrace, idTrace', sigTrace, keyTrace, recTrace,
      aPc, bPc, aStack, bStack, stack, header, tailLen]
    rfl

end Discv5.PacketDecode.ARM64
