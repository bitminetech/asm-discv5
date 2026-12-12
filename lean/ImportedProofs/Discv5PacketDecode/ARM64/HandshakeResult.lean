import ImportedProofs.Discv5PacketDecode.ARM64.AuthResult

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

def handshakeAuthTrace (base sp copy input header : Addr) (data : List UInt8) : List InstructionObservation :=
  handshakeGuardTrace base sp (input + 1991#64) (data[32]?.getD 0).toBitVec (data[33]?.getD 0).toBitVec
    (BitVec.ofNat 64 data.length - 131#64) ++
  (if (v4Auth 2 data).isSome then handshakeFieldsTrace base sp copy input header (data.length - 131) else [])

theorem Entry.handshake_auth {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {packet : ByteList} {nodeId : NodeId} {trace : List InstructionObservation} {data : List UInt8}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (placed : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s trace t)
    (pc : t.pc = base + 504#64) (live : t.status = .Running) (stack : t.sp = localBase s)
    (header : t.readReg64 .x21 = s.readReg64 .x2)
    (source : t.readReg64 .x24 = (stackBuffer s).base + 1991#64)
    (enough : 131 ≤ data.length) (available : (t.readReg64 .x26).toNat = data.length)
    (plain : Bytes t.mem (t.readReg64 .x24) data) (reject : t.readReg64 .x0 = 6#64)
    (cap : t.mem.read64 (s.readReg64 .x2 + 200#64) = 324#64)
    (offset : t.mem.read64 (s.readReg64 .x2 + 208#64) = 24#64) :
    ∃ out events, LinkedExecution (imageAt base copy ctr loadBE calls) t events out ∧
      events.length ≤ 2187 ∧ AuthResult base t out (s.readReg64 .x2) (v4Auth 2 data) ∧
      events = handshakeAuthTrace base (localBase s) copy (stackBuffer s).base (s.readReg64 .x2) data := by
  have validRead (i : Nat) (fits : i < 34) : t.mem.canRead (t.readReg64 .x24 + BitVec.ofNat 64 i) 1 = true := by
    rw [source, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact linked_preserves_read run _ _ (caller_region_read _ _ entry.stackAccess.valid entry.stackAccess.bytes
      (1991 + i) 1 (by change 1991 + i + 1 ≤ 2560; omega))
  obtain ⟨u, first, guards, guardCost, result, guardsTrace⟩ := handshake_guards_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    pc (run.keeps_code entry.wrapperImage) live (validRead 32 (by decide)) (validRead 33 (by decide))
  have read32 := plain 32 (by omega)
  have read33 := plain 33 (by omega)
  have countWord : t.readReg64 .x26 = BitVec.ofNat 64 data.length := by
    rw [← available, BitVec.ofNat_toNat]
    simp
  have exactGuards : first = handshakeGuardTrace base (localBase s) ((stackBuffer s).base + 1991#64)
      (data[32]?.getD 0).toBitVec (data[33]?.getD 0).toBitVec (BitVec.ofNat 64 data.length - 131#64) := by
    rw [guardsTrace, stack, read32, read33, source, authRecordCount, countWord,
      getElem?_pos data 32 (by omega), getElem?_pos data 33 (by omega)]
    rfl
  have checks := handshake_checks_agree plain enough available
  by_cases failed : handshakeFailure t
  · have auth : v4Auth 2 data = none := handshake_invalid enough (checks.mp failed)
    refine ⟨u, first, guards, by omega, ⟨?_, result.stack, result.live, ?_, ?_, ?_⟩, ?_⟩
    · rw [auth, result.pc, if_pos failed]
      rfl
    · intro _
      rw [result.regs .x0 (by simp), reject]
    · intro a some
      rw [auth] at some
      contradiction
    · intro _ _
      rw [result.memory]
    · simp [handshakeAuthTrace, auth, exactGuards]
  · have ok := not_or.mp (mt checks.mpr failed)
    have sizes := not_or.mp ok.2
    have sig : data[32]'(by omega) = 64 := Classical.byContradiction ok.1
    have key : data[33]'(by omega) = 33 := Classical.byContradiction sizes.1
    have limit : data.length ≤ 431 := Nat.le_of_not_gt sizes.2
    have countNat : (authRecordCount t).toNat = data.length - 131 := by
      unfold authRecordCount
      rw [BitVec.toNat_sub_of_le (by change 131 ≤ (t.readReg64 .x26).toNat; rwa [available]), available]
      rfl
    have count : u.readReg64 .x9 = BitVec.ofNat 64 (data.length - 131) := by
      rw [result.count failed, ← countNat]
      simp
    have uPc : u.pc = base + 540#64 := by rw [result.pc, if_neg failed]
    have uHeader := (result.regs .x21 (by simp)).trans header
    have uSource := (result.regs .x24 (by simp)).trans source
    have bytes : Bytes u.mem (u.readReg64 .x24) data := by rw [result.memory, result.regs .x24 (by simp)]; exact plain
    obtain ⟨out, later, suffix, finishCost, finishPc, finishLive, finishStack, fields, frame, fieldsTrace⟩ :=
      entry.handshake_fields placed (run.append guards) uPc result.live (result.stack.trans stack) uHeader uSource
        enough limit bytes count (by rw [result.memory]; exact cap) (by rw [result.memory]; exact offset)
    obtain ⟨id, idBytes, ref⟩ := handshake_reference enough limit sig key
    refine ⟨out, _, guards.append suffix, ?_, ⟨?_, finishStack.trans stack.symm, finishLive, ?_, ?_, ?_⟩, ?_⟩
    · rw [List.length_append]
      omega
    · rwa [ref]
    · intro impossible
      rw [ref] at impossible
      contradiction
    · intro auth accepted
      rw [ref] at accepted
      cases Option.some.inj accepted
      refine ⟨⟨by rw [idBytes]; exact fields.id, ?_, ?_, fields.record⟩, trivial⟩
      · simpa only [List.toList_toArray] using fields.signature
      · simpa only [List.toList_toArray] using fields.key
    · intro p outside
      exact (frame p outside).trans (by rw [result.memory])
    · simp [handshakeAuthTrace, ref, exactGuards, fieldsTrace]

end Discv5.PacketDecode.ARM64
