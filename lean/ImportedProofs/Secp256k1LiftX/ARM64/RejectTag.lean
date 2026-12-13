import ImportedProofs.Secp256k1LiftX.ARM64.Children
import ImportedProofs.Secp256k1LiftX.ARM64.Entry
import ImportedProofs.Secp256k1LiftX.ARM64.Exit

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (saveCode frameMem decodedEvents savedRegister writeWords_canRead
  writeWords_outside writeWords_word)

def rejectedTag (s : Arm64.State) : Prop :=
  s.mem.read8 (s.readReg64 .x1) ≠ 2#8 ∧ s.mem.read8 (s.readReg64 .x1) ≠ 3#8

def afterTag (s : Arm64.State) := runDecoded Block.tag.ops s
def afterTagReject (s : Arm64.State) := runDecoded Block.leave.ops (afterTag s)

structure PrefixEntry (s : Arm64.State) : Prop where
  live : s.status = .Running
  loaded : (image s.pc).CodeLoaded s.mem
  stackWrites : SaveAccess s
  stackReads : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  inputReads : s.mem.canRead (s.readReg64 .x1) 1 = true
  inputOutsideSave : 96 ≤ (s.readReg64 .x1 - (s.sp - 96#64)).toNat

theorem reads_saved_byte (s : Arm64.State) (p : Word)
    (away : 96 ≤ (p - (s.sp - 96#64)).toNat) :
    (frameMem s 96#64).cells p = s.mem.cells p := by
  unfold frameMem
  exact writeWords_outside _ _ _ _ _ away

structure TagOutcome (s t : Arm64.State) : Prop where
  pc : t.pc = s.pc +
    if s.mem.read8 (s.readReg64 .x1) = 2#8 ∨ s.mem.read8 (s.readReg64 .x1) = 3#8
    then 0x40#64 else 0x1bc#64
  stack : t.sp = s.sp - 288#64
  memory : t.mem = frameMem s 96#64
  live : t.status = .Running
  status : t.readReg64 .x0 = 5#64
  output : t.readReg64 .x19 = s.readReg64 .x0
  input : t.readReg64 .x20 = s.readReg64 .x1
  tag : t.readReg64 .x21 = (s.mem.read8 (s.readReg64 .x1)).setWidth 64
  modulus : t.readReg64 .x28 = s.pc + BitVec.ofNat 64 modulusOffset

theorem tag_outcome (s : Arm64.State) (admission : PrefixEntry s) : TagOutcome s (afterTag s) := by
  have splitTag : afterTag s = runDecoded testTag (runDecoded (saveCode 96 ++ setup) s) := by
    rw [afterTag, tag_code, run_append]
  let opened := runDecoded (saveCode 96 ++ setup) s
  have frame : Opened s opened := open_frame s admission.stackWrites
  have reads : opened.mem.canRead (opened.readReg64 .x20) 1 = true := by
    rw [frame.memory, frame.input]
    exact writeWords_canRead _ _ _ _ _ _ admission.inputReads
  have observed := read_tag opened reads
  have tag : opened.mem.read8 (opened.readReg64 .x20) = s.mem.read8 (s.readReg64 .x1) := by
    rw [frame.memory, frame.input]
    unfold Arm64.Memory.read8
    rw [reads_saved_byte s _ admission.inputOutsideSave]
  rw [splitTag]
  refine ⟨?_, observed.sp.trans frame.sp, observed.memory.trans frame.memory,
    observed.running.trans (frame.running.trans admission.live), observed.x0.trans frame.statusCode,
    observed.x19.trans frame.output, observed.x20.trans frame.input, ?_, observed.x28.trans frame.modulus⟩
  · rw [observed.pc, frame.pc, tag, BitVec.add_assoc]
    split <;> rfl
  · rw [observed.x21, tag]

structure FrameOnlyReturned (s t : Arm64.State) : Prop where
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  live : t.status = .Running
  status : t.readReg64 .x0 = 5#64
  nonvolatile : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    s.readReg64 (savedRegister i.val)
  outsideSave : ∀ p, 96 ≤ (p - (s.sp - 96#64)).toNat →
    t.mem.cells p = s.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5000000 in
theorem frame_only_exit (s before : Arm64.State) (admission : PrefixEntry s)
    (sp : before.sp = s.sp - 288#64) (mem : before.mem = frameMem s 96#64)
    (live : before.status = .Running) (status : before.readReg64 .x0 = 5#64) :
    FrameOnlyReturned s (runDecoded Block.leave.ops before) := by
  have saveBase : before.sp + 192#64 = s.sp - 96#64 := by rw [sp]; bv_omega
  have access : ExitAccess before := by
    constructor
    · rw [saveBase]
      exact admission.stackWrites.frameAligned
    · intro i
      rw [mem, saveBase]
      exact writeWords_canRead _ _ _ _ _ _ (admission.stackReads i)
  have decoded := exit_effect _ access
  have saved (i : Fin 12) :
      before.mem.read64 (before.sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.readReg64 (savedRegister i.val) := by
    rw [mem, saveBase]
    exact writeWords_word _ _ _ 12 _ i.isLt (by decide)
  refine ⟨?_, ?_, decoded.status.trans live,
    decoded.statusCode.trans status, fun i => (decoded.saved i).trans (saved i), ?_⟩
  · have link := saved ⟨1, by decide⟩
    change before.mem.read64 (before.sp + 192#64 + 8#64) = s.readReg64 .lr at link
    rw [BitVec.add_assoc] at link
    exact decoded.pc.trans link
  · rw [decoded.stack, sp, BitVec.sub_add_cancel]
  · intro p away
    rw [decoded.memory, mem]
    exact reads_saved_byte s p away

structure InvalidTagResult (s : Arm64.State) : Prop where
  native : LinkedExecution (images s.pc) s
    (decodedEvents Block.tag.ops s ++ decodedEvents Block.leave.ops (afterTag s)) (afterTagReject s)
  returned : FrameOnlyReturned s (afterTagReject s)

theorem invalid_tag_replay (s : Arm64.State) (admission : PrefixEntry s)
    (rejected : rejectedTag s) : InvalidTagResult s := by
  have outcome := tag_outcome s admission
  have bad (v : s.mem.read8 (s.readReg64 .x1) = 2#8 ∨ s.mem.read8 (s.readReg64 .x1) = 3#8) : False :=
    v.elim rejected.1 rejected.2
  have pc : (afterTag s).pc = s.pc + 0x1bc#64 := by rw [outcome.pc, if_neg bad]
  have done : FrameOnlyReturned s (afterTagReject s) :=
    frame_only_exit s (afterTag s) admission outcome.stack outcome.memory outcome.live outcome.status
  have enterRun := Block.tag.replay (images s.pc) .lift rfl (by simp [Block.extent]) admission.loaded outcome.live
  have endRun := Block.leave.replay (images s.pc) .lift rfl pc (enterRun.keeps_code admission.loaded) done.live
  exact ⟨enterRun.append endRun, done⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
