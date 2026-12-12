import ImportedProofs.Discv5PacketDecode.ARM64.AuthChallenge

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt)
open Discv5.Model.NodeRemove.ARM64 (compare32 compare32_zero eval_compareImm byte_match)

set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

def handshakeByteState (s : State) (off : Addr) (b : BitVec 8) : State :=
  let actual := (s.mem.read8 (s.readReg64 .x24 + off)).zeroExtend 64
  ((s.writeReg64 .x9 actual).setPState (compare32 actual (b.zeroExtend 64))).setPC (s.pc + 8#64)

def handshakeByteTrace (pc sp src target : Addr) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, src, 1⟩]⟩,
   sequential (pc + 4#64) sp, ⟨pc + 8#64, target, sp, sp, []⟩]

theorem handshake_byte_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {i : Nat} {off delta : Addr} {b : BitVec 8}
    (pc : s.pc = base + BitVec.ofNat 64 i) (fit : i + 8 < 2^64)
    (loaded : (program base calls).CodeLoaded s.mem) (live : s.status = .Running)
    (checked : checkStraightLine (fun addr => program addr calls) i
      [byte .x9 .x24 off, Discv5.Model.NodeRemove.ARM64.compareImm 9 (b.zeroExtend 12)] = true)
    (decoded : decodeAt (fun addr => program addr calls) (i + 8) = some (.bCond .NE delta))
    (read : s.mem.canRead (s.readReg64 .x24 + off) 1 = true) :
    ∃ t events, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧ events.length = 3 ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ r ∈ ([Reg.x0, .x21, .x24, .x25, .x26] : List Reg), t.readReg64 r = s.readReg64 r) ∧
      t.pc = (if s.mem.read8 (s.readReg64 .x24 + off) = b then base + BitVec.ofNat 64 (i+12)
        else base + (BitVec.ofNat 64 (i+8) + delta)) ∧
      events = handshakeByteTrace s.pc s.sp (s.readReg64 .x24 + off) t.pc := by
  let ops := [byte .x9 .x24 off, Discv5.Model.NodeRemove.ARM64.compareImm 9 (b.zeroExtend 12)]
  let u := handshakeByteState s off b
  let a := (s.writeReg64 .x9 ((s.mem.read8 (s.readReg64 .x24 + off)).zeroExtend 64)).advancePC
  have readEffect : execute (byte .x9 .x24 off) s = a := byte_effect s _ _ _ (by decide) read
  have compareEffect : execute (Discv5.Model.NodeRemove.ARM64.compareImm 9 (b.zeroExtend 12)) a = u := by
    change execInstWithSvc noSyscalls _ _ = _
    rw [eval_compareImm]
    simp [a, u, handshakeByteState, State.setPC, State.setPState, State.advancePC, State.readReg64,
      State.writeReg64, RegFile.read, RegFile.write, BitVec.zeroExtend,
      BitVec.add_assoc]
  have effect : runDecoded ops s = u := by
    change execute (Discv5.Model.NodeRemove.ARM64.compareImm 9 (b.zeroExtend 12)) (execute (byte .x9 .x24 off) s) = _
    rw [readEffect, compareEffect]
  have first := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) checked pc loaded
    (show (runDecoded ops s).status = .Running by rw [effect]; exact live)
  rw [effect] at first
  have uPc : u.pc = base + BitVec.ofNat 64 (i+8) := by
    change s.pc + 8#64 = _
    rw [pc, BitVec.ofNat_add, BitVec.add_assoc]
  have jump := branch_ne (copy := copy) (ctr := ctr) (loadBE := loadBE)
    uPc fit (first.keeps_code loaded) (show u.status = .Running from live) decoded
  let t := comparisonFailed u delta
  have flags : u.pstate.z = decide (s.mem.read8 (s.readReg64 .x24 + off) = b) := by
    change (compare32 ((s.mem.read8 (s.readReg64 .x24 + off)).zeroExtend 64) (b.zeroExtend 64)).z = _
    simp only [compare32_zero, byte_match]
  refine ⟨t, _, first.append jump, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold t comparisonFailed; split <;> rfl
  · unfold t comparisonFailed; split <;> rfl
  · unfold t comparisonFailed; split <;> exact live
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      unfold t comparisonFailed <;> split <;>
      simp [u, handshakeByteState, State.writeReg64, State.readReg64, State.setPC, State.advancePC, State.setPState,
        RegFile.read, RegFile.write]
  · unfold t comparisonFailed
    rw [flags]
    by_cases same : s.mem.read8 (s.readReg64 .x24 + off) = b
    · rw [decide_eq_true same, if_pos rfl, if_pos same]
      change u.pc + 4#64 = _
      rw [uPc]
      simp only [BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    · rw [decide_eq_false same, if_neg Bool.false_ne_true, if_neg same]
      change u.pc + delta = _
      rw [uPc, BitVec.add_assoc]
  · rw [ne_observation]
    simp only [decodedEvents, instructionObservation, show execInstWithSvc noSyscalls = execute from rfl,
      readEffect, compareEffect]
    change _ = handshakeByteTrace s.pc s.sp (s.readReg64 .x24 + off) (comparisonFailed u delta).pc
    simp [handshakeByteTrace, sequential, dataAccesses, byte,
      Discv5.Model.NodeRemove.ARM64.compareImm, evalAddrMode, MemWidth.bytes, a, u, handshakeByteState,
      State.writeReg64, State.readReg64, State.setPC, State.setPState, State.advancePC, RegFile.read, RegFile.write,
      BitVec.add_assoc]

def authRecordCount (s : State) : Addr := s.readReg64 .x26 - 131#64
def authRecordPrep (s : State) : State := (s.writeReg64 .x9 (authRecordCount s)).advancePC
def authRecordSub : Instr := .addSubImm .W64 .SUB .x9 .x26 131 false

theorem auth_record_effect (s : State) : execute authRecordSub s = authRecordPrep s := by
  change (s.writeReg64 .x9 (AddWithCarry64 (s.readReg64 .x26) (~~~(131#64)) true).1).advancePC = _
  rw [addWithCarry64_sub]
  rfl

def handshakeFailure (s : State) : Prop :=
  s.mem.read8 (s.readReg64 .x24 + 32#64) ≠ 64#8 ∨
  s.mem.read8 (s.readReg64 .x24 + 33#64) ≠ 33#8 ∨ 300 < (authRecordCount s).toNat

instance (s : State) : Decidable (handshakeFailure s) :=
  inferInstanceAs (Decidable (s.mem.read8 (s.readReg64 .x24 + 32#64) ≠ 64#8 ∨
  s.mem.read8 (s.readReg64 .x24 + 33#64) ≠ 33#8 ∨ 300 < (authRecordCount s).toNat))

structure HandshakeGuardResult (base : Addr) (s t : State) : Prop where
  pc : t.pc = if handshakeFailure s then base + 612#64 else base + 540#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = .Running
  regs : ∀ r ∈ ([Reg.x0, .x21, .x24, .x25, .x26] : List Reg), t.readReg64 r = s.readReg64 r
  count : ¬ handshakeFailure s → t.readReg64 .x9 = authRecordCount s

def handshakeGuardTrace (base sp masked : Addr) (sig key : BitVec 8) (recordCount : Addr) :
    List InstructionObservation :=
  handshakeByteTrace (base + 504#64) sp (masked + 32#64)
    (if sig = 64#8 then base + 516#64 else base + 612#64) ++
  (if sig = 64#8 then
    handshakeByteTrace (base + 516#64) sp (masked + 33#64)
      (if key = 33#8 then base + 528#64 else base + 612#64) else []) ++
  (if sig = 64#8 ∧ key = 33#8 then
    [sequential (base + 528#64) sp] ++ comparisonTrace (base + 532#64) sp
      (if 300 < recordCount.toNat then base + 612#64 else base + 540#64) else [])

theorem handshake_guards_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 504#64) (loaded : (program base calls).CodeLoaded s.mem)
    (live : s.status = .Running)
    (sigRead : s.mem.canRead (s.readReg64 .x24 + 32#64) 1 = true)
    (keyRead : s.mem.canRead (s.readReg64 .x24 + 33#64) 1 = true) :
    ∃ t events, LinkedExecution (imageAt base copy ctr loadBE calls) s events t ∧ events.length ≤ 9 ∧
      HandshakeGuardResult base s t ∧ events = handshakeGuardTrace base s.sp (s.readReg64 .x24)
        (s.mem.read8 (s.readReg64 .x24 + 32#64)) (s.mem.read8 (s.readReg64 .x24 + 33#64)) (authRecordCount s) := by
  obtain ⟨u, a, first, lenA, memA, stackA, liveA, regsA, pcA, traceA⟩ := handshake_byte_linked
    (copy := copy) (ctr := ctr) (loadBE := loadBE) (i := 504) (off := 32#64) (b := 64#8) (delta := 100#64)
    pc (by decide) loaded live (by rfl) (by rfl) sigRead
  by_cases sig : s.mem.read8 (s.readReg64 .x24 + 32#64) = 64#8
  · have uPc : u.pc = base + 516#64 := by simpa [sig] using pcA
    obtain ⟨v, b, second, lenB, memB, stackB, liveB, regsB, pcB, traceB⟩ := handshake_byte_linked
      (copy := copy) (ctr := ctr) (loadBE := loadBE) (i := 516) (off := 33#64) (b := 33#8) (delta := 88#64)
      uPc (by decide) (first.keeps_code loaded) liveA (by rfl) (by rfl) (by rw [memA, regsA .x24 (by simp)]; exact keyRead)
    have memV := memB.trans memA
    have stackV := stackB.trans stackA
    have regsV (r : Reg) (h : r ∈ ([Reg.x0, .x21, .x24, .x25, .x26] : List Reg)) :
        v.readReg64 r = s.readReg64 r := (regsB r h).trans (regsA r h)
    rw [memA, regsA .x24 (by simp)] at pcB
    have throughKey := first.append second
    by_cases key : s.mem.read8 (s.readReg64 .x24 + 33#64) = 33#8
    · have vPc : v.pc = base + 528#64 := by simpa [key] using pcB
      have sub := one_step (copy := copy) (ctr := ctr) (loadBE := loadBE) vPc (by decide)
        (show decodeAt (fun addr => program addr calls) 528 = some authRecordSub by rfl)
        (throughKey.keeps_code loaded) (.localStep (by rfl)) liveB (by rw [auth_record_effect]; exact liveB)
      rw [auth_record_effect] at sub
      let w := authRecordPrep v
      have wPc : w.pc = base + 532#64 := by change v.pc + 4#64 = _; rw [vPc, BitVec.add_assoc]; rfl
      have count : w.readReg64 .x9 = authRecordCount s := by
        simp [w, authRecordPrep, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
        unfold authRecordCount
        rw [regsV .x26 (by simp)]
      obtain ⟨t, c, cap, lenC, frame, last, traceC⟩ := cmp_branch (copy := copy) (ctr := ctr) (loadBE := loadBE)
        (i := 532) (r := .x9) (num := 300) (cond := .HI) (delta := 76#64)
        wPc (by decide) ((throughKey.append sub).keeps_code loaded) (show w.status = .Running from liveB)
        (by rfl) (by rfl) (by rw [count]; exact comparison_hi (authRecordCount s) 300#64)
      refine ⟨t, _, throughKey.append (sub.append cap), ?_, ⟨?_, frame.memory.trans memV, frame.stack.trans stackV,
        frame.live.trans liveB, ?_, fun _ => (frame.reg .x9 (by decide)).trans count⟩, ?_⟩
      · simp [lenA, lenB, lenC]
      · by_cases wide : 300 < (authRecordCount s).toNat <;> simpa [handshakeFailure, sig, key, wide] using last
      · intro r h
        have before := regsV r h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl <;>
          rw [frame.reg _ (by decide)] <;>
          simpa [w, authRecordPrep, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write] using before
      · have outPC : t.pc = if 300 < (authRecordCount s).toNat then base + 612#64 else base + 540#64 := by
          simpa using last
        have subTrace : instructionObservation authRecordSub v = sequential (base + 528#64) s.sp := by
          unfold instructionObservation sequential
          rw [show execInstWithSvc noSyscalls authRecordSub v = authRecordPrep v from auth_record_effect v,
            vPc]
          change (⟨base + 528#64, v.pc + 4#64, v.sp, v.sp, []⟩ : InstructionObservation) = _
          rw [vPc, stackV]
        have wStack : w.sp = s.sp := stackV
        change (a ++ b) ++ ([instructionObservation authRecordSub v] ++ c) = _
        simp only [handshakeGuardTrace, sig, key, and_self, ↓reduceIte, traceA, traceB, traceC,
          pc, uPc, vPc, wPc, stackA, wStack, regsA .x24 (by simp), subTrace, outPC]
    · have failure : handshakeFailure s := .inr (.inl key)
      refine ⟨v, _, throughKey, by simp [lenA, lenB],
        ⟨by simpa [failure, key] using pcB, memV, stackV, liveB, regsV, fun impossible => (impossible failure).elim⟩, ?_⟩
      have exit : v.pc = base + 612#64 := by simpa [key] using pcB
      change a ++ b = _
      simp only [handshakeGuardTrace, sig, key, and_false, ↓reduceIte, List.append_nil,
        traceA, traceB, pc, uPc, stackA, regsA .x24 (by simp), exit]
  · have failure : handshakeFailure s := .inl sig
    refine ⟨u, a, first, by omega,
      ⟨by simpa [failure, sig] using pcA, memA, stackA, liveA, regsA, fun impossible => (impossible failure).elim⟩, ?_⟩
    have exit : u.pc = base + 612#64 := by simpa [sig] using pcA
    simp only [handshakeGuardTrace, sig, false_and, ↓reduceIte, List.append_nil, traceA, pc, exit]

end Discv5.PacketDecode.ARM64
