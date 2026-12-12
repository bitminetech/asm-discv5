import ImportedProofs.Discv5PacketDecode.ARM64.HandshakeGuards

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice EncodedByteList)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Discv5.Bucket.ARM64 (read64_write64)
open Discv5.Copy.ARM64 (size)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

def recordCopyOps : List Instr :=
  [addImmediate .x0 .x21 224, addImmediate .x1 .x24 131, .ldr .W64 .X64 false .x2 (.Offset .x21 216#64)]

def recordCopyArgs (s : State) : State :=
  (((s.writeReg64 .x0 (s.readReg64 .x21 + 224#64)).writeReg64 .x1 (s.readReg64 .x24 + 131#64)).writeReg64 .x2
    (s.mem.read64 (s.readReg64 .x21 + 216#64))).setPC (s.pc + 12#64)

theorem record_copy_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 592 recordCopyOps = true := rfl

theorem record_copy_effect (s : State) (read : s.mem.canRead (s.readReg64 .x21 + 216#64) 8 = true) :
    runDecoded recordCopyOps s = recordCopyArgs s := by
  have grant : s.mem.canRead (s.regs.regs 21#5 + 216#64) 8 = true := read
  simp [recordCopyOps, recordCopyArgs, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
    execLdr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, addImmediate, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setPC,
    State.advancePC, RegFile.read, RegFile.write, addWithCarry64_add, Memory.readSized, grant,
    BitVec.add_assoc]

def recordCopySetupTrace (pc sp header : Addr) : List InstructionObservation :=
  [sequential pc sp, sequential (pc + 4#64) sp,
   ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨false, header + 216#64, 8⟩]⟩]

theorem record_copy_setup_trace (s : State) (read : s.mem.canRead (s.readReg64 .x21 + 216#64) 8 = true) :
    decodedEvents recordCopyOps s = recordCopySetupTrace s.pc s.sp (s.readReg64 .x21) := by
  have grant : s.mem.canRead (s.regs.regs 21#5 + 216#64) 8 = true := read
  simp [recordCopyOps, recordCopySetupTrace, decodedEvents, instructionObservation, sequential, dataAccesses, MemWidth.bytes,
    execInstWithSvc, execAddSubImm, evalAddSub, execLdr, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned,
    evalAddrMode, addImmediate, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, RegFile.read, RegFile.write, addWithCarry64_add, grant, BitVec.add_assoc]

def recordCopyTrace (base sp copy input header : Addr) (count : Nat) : List InstructionObservation :=
  recordCopySetupTrace (base + 592#64) sp header ++
    headerCopyTrace (base + 604#64) sp copy input (header + 224#64) count

private theorem record_call_decoded (calls : CallWords) :
    decodeAt (fun addr => program addr calls) 604 = decode calls.copyRecord := by
  change decode (calls.copyRecord.extractLsb' 24 8 ++ calls.copyRecord.extractLsb' 16 8 ++
    calls.copyRecord.extractLsb' 8 8 ++ calls.copyRecord.extractLsb' 0 8) = decode calls.copyRecord
  rw [unpack_word]

theorem Entry.record_copy {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {packet : ByteList} {nodeId : NodeId} {trace : List InstructionObservation} {data : List UInt8}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s trace t)
    (pc : t.pc = base + 592#64) (live : t.status = .Running) (stack : t.sp = localBase s)
    (header : t.readReg64 .x21 = s.readReg64 .x2) (source : t.readReg64 .x24 = (stackBuffer s).base + 1991#64)
    (capacity : t.mem.read64 (s.readReg64 .x2 + 200#64) = 324#64)
    (offset : t.mem.read64 (s.readReg64 .x2 + 208#64) = 24#64)
    (count : t.mem.read64 (s.readReg64 .x2 + 216#64) = BitVec.ofNat 64 data.length)
    (limit : data.length ≤ 300) (payload : Bytes t.mem (t.readReg64 .x24 + 131#64) data) :
    ∃ out events, LinkedExecution (imageAt base copy ctr loadBE calls) t events out ∧
      events.length ≤ 5 * data.length + 8 ∧ out.pc = base + 608#64 ∧ out.status = .Running ∧ out.sp = localBase s ∧
      EncodedByteList out.mem (s.readReg64 .x2 + 200#64) ⟨324, 24, ⟨data.toArray⟩⟩ ∧
      (∀ p, ¬(regionSlice (headerBuffer s) 224 data.length).Contains p → out.mem.cells p = t.mem.cells p) ∧
      events = recordCopyTrace base (localBase s) copy ((stackBuffer s).base + 2122#64)
        (s.readReg64 .x2) data.length := by
  let u := recordCopyArgs t
  let h := s.readReg64 .x2
  have read : t.mem.canRead (t.readReg64 .x21 + 216#64) 8 = true := by
    rw [header]
    exact linked_preserves_read run _ _ (caller_region_read _ _ entry.headerAccess.valid entry.headerAccess.bytes
      216 8 (by change 224 ≤ 1064; decide))
  have effect := record_copy_effect t read
  have staged := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) (record_copy_checked calls) pc
    (run.keeps_code entry.wrapperImage) (show (runDecoded recordCopyOps t).status = .Running by rw [effect]; exact live)
  rw [effect] at staged
  have uPc : u.pc = base + 604#64 := by change t.pc + 12#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have args : u.readReg64 .x0 = h + 224#64 ∧ u.readReg64 .x1 = (stackBuffer s).base + 2122#64 ∧
      size u = data.length := by
    have a : u.readReg64 .x0 = t.readReg64 .x21 + 224#64 ∧
        u.readReg64 .x1 = t.readReg64 .x24 + 131#64 ∧ u.readReg64 .x2 = t.mem.read64 (t.readReg64 .x21 + 216#64) := by
      simp [u, recordCopyArgs, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
    refine ⟨a.1.trans (congrArg (· + 224#64) header), ?_, ?_⟩
    · rw [a.2.1, source, BitVec.add_assoc]; rfl
    · change (u.readReg64 .x2).toNat = _
      rw [a.2.2, header, count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have decoded := (record_call_decoded calls).trans entry.relocations.copyRecord
  have cont : decodeAt (fun addr => program addr calls) 608 = some (moveImmediate .x0 0) := rfl
  obtain ⟨out, tail, copied, steps, result, _, exactTrace⟩ := entry.stack_header_copy placed (run.append staged) uPc (by decide)
    decoded cont (show u.status = .Running from live) (show u.sp = localBase s from stack)
    2122 224 data.length (by omega) (by omega) args
  have outPc : out.pc = base + 608#64 := by rw [result.returned, uPc, BitVec.add_assoc]; rfl
  have outStack := congrArg State.sp result.preserved
  have recordBytes : Bytes out.mem (h + 224#64) data := result.bytes
    (by rw [source, BitVec.add_assoc] at payload; exact payload) rfl
  have stable (off : Nat) (fit : off + 8 ≤ 224) :
      out.mem.read64 (h + BitVec.ofNat 64 off) = t.mem.read64 (h + BitVec.ofNat 64 off) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    exact result.frame _ (fun hit => outside_slots h off 8 data.length 224 (.inl fit)
      (by omega) (by omega) i.val i.isLt (region_within hit))
  refine ⟨out, _, staged.append copied, ?_, outPc, result.live, outStack.trans stack, ?_, result.frame, ?_⟩
  · rw [List.length_append]
    change 3 + tail.length ≤ _
    omega
  · apply encoded_list_bytes
    · exact (stable 200 (by decide)).trans capacity
    · rw [BitVec.add_assoc]; exact (stable 208 (by decide)).trans offset
    · rw [BitVec.add_assoc]; exact (stable 216 (by decide)).trans count
    · rw [BitVec.add_assoc]; exact recordBytes
  · have uSP : u.sp = t.sp := rfl
    rw [recordCopyTrace, record_copy_setup_trace t read, exactTrace, pc, uPc, uSP, stack, header]
    rfl

end Discv5.PacketDecode.ARM64
