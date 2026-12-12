import ImportedProofs.Discv5PacketDecode.ARM64.HandshakeResult

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid EncodedByteList)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

theorem cover_header_slice {s : State} (valid : (headerBuffer s).Valid) {p : Addr}
    (away : ¬(regionSlice (headerBuffer s) 40 484).Contains p)
    (off n : Nat) (low : 40 ≤ off) (high : off + n ≤ 524) :
    ¬(regionSlice (headerBuffer s) off n).Contains p := by
  intro hit
  obtain ⟨i, hi, eq⟩ := region_within hit
  change i < n at hi
  change p = s.readReg64 .x2 + BitVec.ofNat 64 off + BitVec.ofNat 64 i at eq
  have addr : p = s.readReg64 .x2 + 40#64 + BitVec.ofNat 64 (off - 40 + i) := by
    rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc,
      Nat.add_sub_of_le low]
  exact away (within_region (regionSlice_valid (headerBuffer s) 40 484 valid
    (by change 524 ≤ 1064; decide)) ⟨off - 40 + i, by change off - 40 + i < 484; omega, addr⟩)

private theorem record_fields_stay {s : State} {a b : Memory}
    (cap : a.read64 (s.readReg64 .x2 + 200#64) = 324#64)
    (off : a.read64 (s.readReg64 .x2 + 208#64) = 24#64)
    (count : a.read64 (s.readReg64 .x2 + 216#64) = 0#64)
    {dst len : Nat} (before : dst + len ≤ 200)
    (frame : ∀ p, ¬(regionSlice (headerBuffer s) dst len).Contains p → b.cells p = a.cells p) :
    EncodedByteList b (s.readReg64 .x2 + 200#64) ⟨324, 24, ByteArray.empty⟩ := by
  have saved (offset : Nat) (low : 200 ≤ offset) (high : offset ≤ 216) :
      b.read64 (s.readReg64 .x2 + BitVec.ofNat 64 offset) = a.read64 (s.readReg64 .x2 + BitVec.ofNat 64 offset) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    exact frame _ (fun h => outside_slots (s.readReg64 .x2) offset 8 len dst (.inr (by omega))
      (by omega) (by omega) i.val i.isLt (region_within h))
  exact auth_empty_record ((saved 200 (by decide) (by decide)).trans cap)
    ((saved 208 (by decide) (by decide)).trans off) ((saved 216 (by decide) (by decide)).trans count)

def authRouteTrace (base sp copy loadBE input header address : Addr) (data : List UInt8) :
    List InstructionObservation :=
  let offset := address - base
  if offset = 416#64 then authMessageTrace base sp copy (input + 1991#64) header
  else if offset = 452#64 then authChallengeTrace base sp copy loadBE (input + 1991#64) header
  else if offset = 504#64 then handshakeAuthTrace base sp copy input header data
  else []

def authenticateTrace (base sp copy loadBE input header : Addr) (flag : UInt8) (data : List UInt8) :
    List InstructionObservation :=
  let tag := flag.toBitVec.zeroExtend 64
  let n := BitVec.ofNat 64 data.length
  recordSetupTrace (base + 368#64) sp header ++ authDispatchTrace base sp tag n ++
    authRouteTrace base sp copy loadBE input header (base + BitVec.ofNat 64 (authDispatchOffset tag n)) data

theorem Entry.authenticate {base copy ctr loadBE : Addr} {calls : CallWords} {s t : State}
    {packet : ByteList} {nodeId : NodeId} {trace : List InstructionObservation} {flag : UInt8} {data : List UInt8}
    (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (copyPlaced : (⟨copy, 48⟩ : Region).Disjoint (imageRegion base))
    (bePlaced : (⟨loadBE, 32⟩ : Region).Disjoint (imageRegion base))
    (run : LinkedExecution (imageAt base copy ctr loadBE calls) s trace t)
    (pc : t.pc = base + 368#64) (live : t.status = .Running) (stack : t.sp = localBase s)
    (header : t.readReg64 .x21 = s.readReg64 .x2)
    (clearPtr : t.readReg64 .x24 = localBase s + 544#64)
    (tag : t.readReg64 .x25 = flag.toBitVec.zeroExtend 64) (num : (t.readReg64 .x26).toNat = data.length)
    (limit : data.length ≤ 473) (plain : Bytes t.mem (t.readReg64 .x24 + 23#64) data) :
    ∃ out events, LinkedExecution (imageAt base copy ctr loadBE calls) t events out ∧
      events.length ≤ 2203 ∧ AuthResult base t out (s.readReg64 .x2) (v4Auth flag data) ∧
      events = authenticateTrace base (localBase s) copy loadBE (stackBuffer s).base (s.readReg64 .x2) flag data := by
  let h := s.readReg64 .x2
  let u := recordSetup t
  have write (off : Nat) (fit : off + 8 ≤ 1064) :
      t.mem.canWrite (t.readReg64 .x21 + BitVec.ofNat 64 off) 8 = true := by
    rw [header]
    exact linked_preserves_write run _ _ (caller_region_write _ _ entry.headerAccess.valid entry.headerAccess.writes off 8 fit)
  obtain ⟨first, setup, cost₁, uPc, setupTrace⟩ := record_linked (copy := copy) (ctr := ctr) (loadBE := loadBE) pc
    (run.keeps_code entry.wrapperImage) live (write 200 (by decide)) (write 208 (by decide)) (write 216 (by decide))
  have regs := record_setup t
  have pointer : t.readReg64 .x24 + 23#64 = (stackBuffer s).base + 1991#64 := by
    rw [clearPtr, local_base_eq, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have initialMemory : u.mem = listHeader t.mem (h + 200#64) 324#64 0#64 := by rw [regs.2.2.2.2.2.2.2, header]
  have wood (p : Addr) (away : ¬(regionSlice (headerBuffer s) 200 24).Contains p) :
      u.mem.cells p = t.mem.cells p := by
    rw [initialMemory]
    exact list_header_frame _ _ _ _ p (fun hit => away (within_region
      (regionSlice_valid (headerBuffer s) 200 24 entry.headerAccess.valid (by change 224 ≤ 1064; decide)) hit))
  have uPlain := entry.handshake_source_stays wood (by decide) limit
    (show Bytes t.mem ((stackBuffer s).base + 1991#64) data by rwa [pointer] at plain)
  obtain ⟨ready, second, dispatched, cost₂, pass, route, dispatchTrace⟩ := auth_dispatch_linked (copy := copy) (ctr := ctr) (loadBE := loadBE)
    uPc (setup.keeps_code (run.keeps_code entry.wrapperImage)) (show u.status = .Running from live)
  let a := ready
  have stage := setup.append dispatched
  have prior := run.append stage
  have aLive : a.status = .Running := pass.live.trans live
  have aStack : a.sp = localBase s := pass.stack.trans stack
  have aHeader : a.readReg64 .x21 = h := (pass.reg .x21 (by decide)).trans (regs.2.1.trans header)
  have aSrc : a.readReg64 .x24 = (stackBuffer s).base + 1991#64 :=
    (pass.reg .x24 (by decide)).trans (regs.2.2.1.trans pointer)
  have aReject : a.readReg64 .x0 = 6#64 := (pass.reg .x0 (by decide)).trans regs.1
  have aPlain : Bytes a.mem (a.readReg64 .x24) data := by rw [aSrc, pass.memory]; exact uPlain
  have aNum : (a.readReg64 .x26).toNat = data.length := by rw [pass.reg .x26 (by decide), regs.2.2.2.2.1, num]
  have tagEq (n : UInt8) : u.readReg64 .x25 = n.toBitVec.zeroExtend 64 ↔ flag = n := by
    rw [regs.2.2.2.1, tag, tag_number]
  have countEq (i : Nat) (fit : i < 2^64) : u.readReg64 .x26 = BitVec.ofNat 64 i ↔ data.length = i :=
    count_number _ _ _ (by rw [regs.2.2.2.2.1, num]) fit
  have path : a.pc = base + BitVec.ofNat 64 (authDispatchOffset (u.readReg64 .x25) (u.readReg64 .x26)) := route
  have tagU : u.readReg64 .x25 = flag.toBitVec.zeroExtend 64 := regs.2.2.2.1.trans tag
  have countU : u.readReg64 .x26 = BitVec.ofNat 64 data.length := by
    rw [regs.2.2.2.2.1, ← num]
    simp
  have publicPC : a.pc = base + BitVec.ofNat 64 (authDispatchOffset (flag.toBitVec.zeroExtend 64)
      (BitVec.ofNat 64 data.length)) := by rw [← tagU, ← countU]; exact path
  have prefixTrace : ∀ suffix,
      first ++ second ++ suffix = authenticateTrace base (localBase s) copy loadBE (stackBuffer s).base
        (s.readReg64 .x2) flag data ↔
      suffix = authRouteTrace base (localBase s) copy loadBE (stackBuffer s).base (s.readReg64 .x2) a.pc data := by
    intro suffix
    have uStack : u.sp = localBase s := regs.2.2.2.2.2.1.trans stack
    dsimp only [authenticateTrace]
    rw [setupTrace, dispatchTrace, tagU, countU, uStack, stack, header, ← publicPC]
    exact ⟨List.append_cancel_left, congrArg _⟩
  have fields := listHeader_fields t.mem (h + 200#64) 324#64 0#64
  have cap : a.mem.read64 (h + 200#64) = 324#64 := by rw [pass.memory, initialMemory]; exact fields.1
  have offset : a.mem.read64 (h + 208#64) = 24#64 := by
    rw [pass.memory, initialMemory]
    simpa only [BitVec.add_assoc] using fields.2.1
  have count : a.mem.read64 (h + 216#64) = 0#64 := by
    rw [pass.memory, initialMemory]
    simpa only [BitVec.add_assoc] using fields.2.2
  have stable (p : Addr) (away : ¬(regionSlice (headerBuffer s) 40 484).Contains p) :
      a.mem.cells p = t.mem.cells p := by
    rw [pass.memory]
    exact wood p (cover_header_slice entry.headerAccess.valid away 200 24 (by decide) (by decide))
  have fail (exit : a.pc = base + 612#64) (ref : v4Auth flag data = none) :
      ∃ out events, LinkedExecution (imageAt base copy ctr loadBE calls) t events out ∧
      events.length ≤ 2203 ∧ AuthResult base t out h (v4Auth flag data) ∧
      events = authenticateTrace base (localBase s) copy loadBE (stackBuffer s).base h flag data := by
    refine ⟨a, _, stage, by rw [List.length_append, cost₁]; omega,
      ⟨by rw [ref]; exact exit, aStack.trans stack.symm, aLive, fun _ => aReject,
      fun x hx => by rw [ref] at hx; contradiction, stable⟩, ?_⟩
    have tail : [] = authRouteTrace base (localBase s) copy loadBE (stackBuffer s).base h a.pc data := by
      rw [exit, authRouteTrace, address_delta]
      rfl
    simpa only [List.append_nil] using (prefixTrace []).mpr tail
  by_cases zero : flag = 0
  · have tz : u.readReg64 .x25 = 0#64 := (tagEq 0).mpr zero
    by_cases width : data.length = 32
    · have eq : u.readReg64 .x26 = 32#64 := (countEq 32 (by decide)).mpr width
      have atMessage : a.pc = base + 416#64 := by simpa only [authDispatchOffset, tz, eq, if_true] using path
      obtain ⟨out, third, ran, thirdCost, outPc, outLive, outSp, result, frame, suffixTrace⟩ :=
        entry.auth_message copyPlaced prior atMessage aLive aStack aHeader aSrc width aPlain
      obtain ⟨id, encoded, value⟩ := vectorOf_exists (n := 32) width
      have ref : v4Auth flag data = some (.message id) := by rw [zero, v4_message, encoded]; rfl
      refine ⟨out, _, stage.append ran, by simp only [List.length_append, cost₁]; omega,
        ⟨by rw [ref]; exact outPc, outSp.trans stack.symm, outLive, ?_, ?_, ?_⟩, ?_⟩
      · intro wrong; rw [ref] at wrong; contradiction
      · intro val success
        rw [ref] at success
        cases Option.some.inj success
        exact ⟨by change Bytes out.mem (h + 40#64) id.toList; rw [value]; exact result,
          record_fields_stay cap offset count (by decide) frame⟩
      · intro p away
        exact (frame p (cover_header_slice entry.headerAccess.valid away 40 32 (by decide) (by decide))).trans (stable p away)
      · apply (prefixTrace third).mpr
        rw [suffixTrace, atMessage, authRouteTrace, address_delta]
        rfl
    · have eq : u.readReg64 .x26 ≠ 32#64 := mt (countEq 32 (by decide)).mp width
      exact fail (by simpa [authDispatchOffset, tz, eq] using path)
        (by rw [zero, v4_message, vectorOf_none width]; rfl)
  · have nz : u.readReg64 .x25 ≠ 0#64 := mt (tagEq 0).mp zero
    by_cases one : flag = 1
    · have tOne : u.readReg64 .x25 = 1#64 := (tagEq 1).mpr one
      by_cases width : data.length = 24
      · have eq : u.readReg64 .x26 = 24#64 := (countEq 24 (by decide)).mpr width
        have atChallenge : a.pc = base + 452#64 := by simpa [authDispatchOffset, nz, tOne, eq] using path
        obtain ⟨out, third, ran, thirdCost, outPc, outLive, outSp, nonce, seq, frame, suffixTrace⟩ :=
          entry.auth_challenge copyPlaced bePlaced prior atChallenge aLive aStack aHeader aSrc width aPlain
        obtain ⟨idNonce, encoded, value⟩ := vectorOf_exists (n := 16) (bytes := data.take 16) (by simp [width])
        have ref : v4Auth flag data = some (.whoareyou idNonce (UInt64.ofNat (EthLibPacket.Base.ByteOrder.ofBE (data.drop 16)))) := by
          rw [one, v4_challenge, if_pos width, encoded]; rfl
        refine ⟨out, _, stage.append ran, by simp only [List.length_append, cost₁]; omega,
          ⟨by rw [ref]; exact outPc, outSp.trans stack.symm, outLive, ?_, ?_, ?_⟩, ?_⟩
        · intro wrong; rw [ref] at wrong; contradiction
        · intro val success
          rw [ref] at success
          cases Option.some.inj success
          exact ⟨⟨by rw [value]; exact nonce, seq⟩, record_fields_stay cap offset count (by decide) frame⟩
        · intro p away
          exact (frame p (cover_header_slice entry.headerAccess.valid away 72 24 (by decide) (by decide))).trans (stable p away)
        · apply (prefixTrace third).mpr
          rw [suffixTrace, atChallenge, authRouteTrace, address_delta]
          rfl
      · have eq : u.readReg64 .x26 ≠ 24#64 := mt (countEq 24 (by decide)).mp width
        exact fail (by simpa [authDispatchOffset, nz, tOne, eq] using path)
          (by rw [one, v4_challenge, if_neg width])
    · have noOne : u.readReg64 .x25 ≠ 1#64 := mt (tagEq 1).mp one
      by_cases two : flag = 2
      · have tTwo : u.readReg64 .x25 = 2#64 := (tagEq 2).mpr two
        have numU : (u.readReg64 .x26).toNat = data.length := by rw [regs.2.2.2.2.1, num]
        by_cases width : 131 ≤ data.length
        · have fits : 131 ≤ (u.readReg64 .x26).toNat := by rwa [numU]
          have atHandshake : a.pc = base + 504#64 := by simpa [authDispatchOffset, nz, noOne, tTwo, fits] using path
          obtain ⟨out, third, ran, thirdCost, result, suffixTrace⟩ := entry.handshake_auth copyPlaced prior atHandshake
            aLive aStack aHeader aSrc width aNum aPlain aReject cap offset
          refine ⟨out, _, stage.append ran, by simp only [List.length_append, cost₁]; omega, ?_, ?_⟩
          · rw [two]
            exact ⟨result.pc, result.stack.trans (aStack.trans stack.symm), result.live, result.reject, result.encode,
              fun p away => (result.scope p away).trans (stable p away)⟩
          · apply (prefixTrace third).mpr
            rw [suffixTrace, atHandshake, authRouteTrace, address_delta]
            rfl
        · have short : ¬ 131 ≤ (u.readReg64 .x26).toNat := by rwa [numU]
          exact fail (by simpa [authDispatchOffset, nz, noOne, tTwo, short] using path)
            (by rw [two]; exact handshake_too_short data (by omega))
      · have noTwo : u.readReg64 .x25 ≠ 2#64 := mt (tagEq 2).mp two
        exact fail (by simpa [authDispatchOffset, nz, noOne, noTwo] using path)
          (v4_unknown flag data ⟨zero, one, two⟩)

end Discv5.PacketDecode.ARM64
