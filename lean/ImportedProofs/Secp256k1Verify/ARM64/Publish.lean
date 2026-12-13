import ImportedProofs.Secp256k1Verify.ARM64.Reject

namespace Discv5.Imported.Secp256k1Verify.ARM64

set_option maxRecDepth 12000

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length frameMem savedRegister
  writeWords writeWords_word)
open Secp256k1Decompress.ARM64 (serial_readable)

def publish : List Instr := [.str .X64 .x23 (.Offset .x22 0), movz .x0 0]

theorem publish_checked : checkStraightLine image 0x2f8 publish = true := by decide +kernel

structure Published (s t : State) : Prop where
  pc : t.pc = s.pc + 8#64
  memory : t.mem = s.mem.write64 (s.readReg64 .x22) (s.readReg64 .x23)
  stack : t.sp = s.sp
  live : t.status = s.status
  status : t.readReg64 .x0 = 0#64

open Arm64 in
theorem publish_effect (s : State) (writable : s.mem.canWrite (s.readReg64 .x22) 8 = true) :
    Published s (runDecoded publish s) := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at writable
  constructor <;>
    simp (config := {decide := true}) [publish, movz, runDecoded, execInstWithSvc, execMoveWide, execStr,
      State.writeReg, State.readReg64, State.writeReg64, checkAddrSPAligned, checkRegSPAligned,
      AddrMode.baseReg, evalAddrMode, MemWidth.bytes, Memory.writeSized, writable, State.advancePC, RegFile.write,
      RegFile.read, BitVec.add_assoc]

theorem publish_step {base : Word} {s : State} (pc : s.pc = base + 0x2f8#64)
    (loaded : (image base).CodeLoaded s.mem) (live : s.status = .Running)
    (writable : s.mem.canWrite (s.readReg64 .x22) 8 = true) :
    LinkedExecution (images base) s (decodedEvents publish s) (runDecoded publish s) :=
  fragment publish_checked pc loaded ((publish_effect s writable).live.trans live)

theorem Entry.outputFrame {s : State} (h : Entry s) (m : Arm64.Memory) (result p : Word)
    (outside : ¬ (output s).Contains p) :
    (m.write64 (s.readReg64 .x3) result).cells p = m.cells p := by
  exact write64_cells_outside _ _ _ _
    (caller_outside_delta (output s) h.outputGrant.toReadable.valid p outside)

theorem Entry.publicationAccess {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t)
    (dest : t.readReg64 .x22 = s.readReg64 .x3) :
    t.mem.canWrite (t.readReg64 .x22) 8 = true := by
  rw [dest]
  have access := caller_region_write t.mem (output s) h.outputGrant.toReadable.valid (fun p hp => by
    have perm := run.keeps_permissions p
    simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, ← perm] using
      h.outputGrant.writes p hp ) 0 8 (by change 0 + 8 ≤ 8; decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using access

private theorem read_written (m : Arm64.Memory) (p v : Word) :
    (m.write64 p v).read64 p = v := by
  have same := writeWords_word m p (fun _ => v) 1 0 (by decide) (by decide)
  simpa only [writeWords, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same

def PublishedTrace (s out : State) (events : List InstructionObservation) : Prop :=
  s.mem.canWrite (s.readReg64 .x22) 8 = true ∧
  ExitAccess (runDecoded publish s) ∧ out = runDecoded leave (runDecoded publish s) ∧
  events = decodedEvents publish s ++ decodedEvents leave (runDecoded publish s)

set_option maxHeartbeats 3500000 in
theorem Entry.publishReturn {s t : State} {events : List InstructionObservation} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) (pc : t.pc = s.pc + 0x2f8#64)
    (sp : t.sp = s.sp - 928#64) (live : t.status = .Running)
    (dest : t.readReg64 .x22 = s.readReg64 .x3)
    (spill : ∀ p, (spilled s).Contains p → t.mem.cells p = (frameMem s 96#64).cells p)
    (frame : ∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → t.mem.cells p = s.mem.cells p) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length = 10 ∧
      out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.sp = s.sp ∧ out.readReg64 .x0 = 0#64 ∧
      out.mem.read64 (s.readReg64 .x3) = t.readReg64 .x23 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (output s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      PublishedTrace t out tail := by
  let u := runDecoded publish t
  have writable := h.publicationAccess run dest
  have effect : Published t u := publish_effect t writable
  have publishRun := publish_step pc (run.keeps_code (h.code .verify)) live writable
  have nextPC : u.pc = s.pc + 0x300#64 := by
    rw [effect.pc, pc, BitVec.add_assoc]
    rfl
  have changed : u.mem = t.mem.write64 (s.readReg64 .x3) (t.readReg64 .x23) := by
    rw [effect.memory, dest]
  have kept p (outside : ¬ (output s).Contains p) : u.mem.cells p = t.mem.cells p := by
    rw [changed]
    exact h.outputFrame _ _ _ outside
  have nextSP := effect.stack.trans sp
  obtain ⟨guard, saved⟩ := h.restoreSpills nextSP (fun p hp =>
    (kept p (fun hit => h.stackOutput p ⟨h.spillInside p hp, hit⟩)).trans (spill p hp))
  have exit := exit_effect u guard
  have leaveRun := exit_step nextPC ((run.append publishRun).keeps_code (h.code .verify))
    (effect.live.trans live) guard
  refine ⟨decodedEvents publish t ++ decodedEvents leave u, _, run.append (publishRun.append leaveRun), ?_,
    exit.pc.trans ?_, exit.live.trans (effect.live.trans live), exit.stack.trans ?_,
    exit.status.trans effect.status, ?_, fun i => (exit.saved i).trans (saved i), ?_, ⟨writable, guard, rfl, rfl⟩⟩
  · rw [List.length_append, decodedEvents_length, decodedEvents_length]
    rfl
  · simpa only [BitVec.add_assoc] using saved 1
  · rw [nextSP, BitVec.sub_add_cancel]
  · rw [exit.memory, changed, read_written]
  · intro p hs ho
    rw [exit.memory, kept p ho]
    exact frame p hs ho

end Discv5.Imported.Secp256k1Verify.ARM64
