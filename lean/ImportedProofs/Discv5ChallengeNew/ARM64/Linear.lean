import ImportedProofs.Discv5ChallengeNew.ARM64.Compose

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.Poly1305.ARM64 (checkStraightLine)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000
set_option linter.unusedSimpArgs false

structure StageRegisters (v t : State) : Prop where
  slot : t.readReg64 .x19 = v.readReg64 .x19
  root : t.readReg64 .x21 = v.readReg64 .x21
  header : t.readReg64 .x22 = v.readReg64 .x22
  context : t.readReg64 .x28 = v.readReg64 .x28

macro "solve_preserved" args:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| constructor <;>
    simp (config := {decide := true}) [$args,*, mov, add, literal, strb, runDecoded,
      Crypto.ChaCha20.ARM64.execute, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      execAddSubImm, evalAddSub, execLdr, execStr, execMoveWide, checkRegSPAligned, checkAddrSPAligned,
      evalAddrMode, AddrMode.baseReg, Memory.readSized, Memory.writeSized, MemWidth.bytes,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.setPC,
      State.advancePC, State.setMem, RegFile.read, RegFile.write, canWrite_write8,
      State.setStatus, carry_add, BitVec.add_assoc, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x28, Reg.x9])

theorem endpoint_registers (v : State) : StageRegisters v (runDecoded endpointCode v) := by
  solve_preserved endpointCode

theorem first_registers (v : State)
    (r : v.mem.canRead (v.readReg64 .x28 + 24#64) 8 = true)
    (w : v.mem.canWrite (v.readReg64 .x19 + 64#64) 8 = true) :
    StageRegisters v (runDecoded firstDrawCode v) := by
  simp (config := {decide := true}) [State.readReg64, State.readReg, Reg.x19, Reg.x28, RegFile.read] at r w
  solve_preserved firstDrawCode, r, w

theorem protocol_registers (v : State) (delta : Word) :
    StageRegisters v (runDecoded (protocolSetup delta) v) := by
  solve_preserved protocolSetup

theorem nonce_registers (v : State)
    (w0 : v.mem.canWrite (v.readReg64 .x0) 1 = true)
    (w1 : v.mem.canWrite (v.readReg64 .x0 + 1#64) 1 = true)
    (w2 : v.mem.canWrite (v.readReg64 .x0 + 2#64) 1 = true) :
    StageRegisters v (runDecoded nonceCode v) := by
  simp (config := {decide := true}) [State.readReg64, State.readReg, RegFile.read] at w0 w1 w2
  solve_preserved nonceCode, w0, w1, w2

theorem second_registers (v : State)
    (w0 : v.mem.canWrite (v.readReg64 .x0) 1 = true)
    (w1 : v.mem.canWrite (v.readReg64 .x0 + 1#64) 1 = true) :
    StageRegisters v (runDecoded secondDrawCode v) := by
  simp (config := {decide := true}) [State.readReg64, State.readReg, RegFile.read] at w0 w1
  solve_preserved secondDrawCode, w0, w1

theorem lookup_registers (v : State) : StageRegisters v (runDecoded lookupCode v) := by
  solve_preserved lookupCode

theorem sequence_registers (v : State) : StageRegisters v (runDecoded sequenceCode v) := by
  solve_preserved sequenceCode

theorem after_linear {s v : State} {sha calls off span} {ops : List Instr}
    {x0 x1 x2 : Word} {m : Memory}
    (entry : Entry s sha calls) (phase : Phase s v off)
    (checked : checkStraightLine program off ops = true)
    (safe : ops.all NodeAdd.ARM64.supportedInstruction = true)
    (args : Args v (runDecoded ops v) x0 x1 x2 span m)
    (kept : StageRegisters v (runDecoded ops v)) (frame : Frame s m)
    (reads : ReadsKept v.mem m) :
    Replay s.pc v (decodedEvents ops v) (runDecoded ops v) ∧
      Phase s (runDecoded ops v) (off + span) := by
  have live := args.live.trans phase.live
  refine ⟨native_fragment checked phase.pc (frame_keeps_wrapper entry phase.mem) live, ?_⟩
  refine ⟨?_, live, args.sp.trans phase.sp, args.mem ▸ frame,
    args.mem ▸ phase.reads.trans reads, kept.slot.trans phase.x19, kept.root.trans phase.x21,
    kept.header.trans phase.x22, kept.context.trans phase.x28,
    phase.preserved.trans (decoded_preserved ops v safe)⟩
  rw [args.pc, phase.pc, site, site, site, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem Frame.writeBytes_slot {s : State} {m : Memory} {sha calls off}
    (entry : Entry s sha calls) (frame : Frame s m)
    (data : List Byte) (fit : off + data.length ≤ 135) :
    Frame s (m.writeBytes ((regionSlice (slotLoan s) off data.length).base) data) := by
  have valid := regionSlice_valid (slotLoan s) off data.length entry.slotValid
    (by change off + data.length ≤ 136; omega)
  apply frame.advance _ (fun p => Copy.ARM64.writeBytes_perm _ _ p _)
  intro p outside
  apply Copy.ARM64.writeBytes_outside
  intro hit
  exact outside (slot_in_written entry fit (within_region valid hit))

theorem slot_writable {s v : State} {sha calls off len} (entry : Entry s sha calls)
    (frame : Frame s v.mem) (fit : off + len ≤ 136) :
    v.mem.canWrite (challenge s + BitVec.ofNat 64 off) len = true :=
  frame.write_slice entry entry.slotValid (fun p hit => ⟨slotLoan s, by simp, hit⟩) off len fit

theorem timestamp_frame {s v : State} {sha calls} (entry : Entry s sha calls)
    (frame : Frame s v.mem) (stamp : Word) : Frame s (v.mem.write64 (sentAddress s) stamp) := by
  have valid := regionSlice_valid (slotLoan s) 64 8 entry.slotValid (by change 64+8≤136; decide)
  apply frame.advance _ (fun p => by rw [Discv5.Bucket.ARM64.write64_bytes]; exact Copy.ARM64.writeBytes_perm _ _ p _)
  intro p away
  apply Discv5.Bucket.ARM64.write64_outside
  intro hit
  exact away (slot_in_written entry (offset := 64) (n := 8) (by decide) (within_region valid hit))

end Discv5.ChallengeNew.ARM64
