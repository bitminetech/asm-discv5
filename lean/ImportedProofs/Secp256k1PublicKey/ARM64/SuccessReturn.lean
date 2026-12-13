import ImportedProofs.Secp256k1PublicKey.ARM64.Children
import ImportedProofs.Secp256k1PublicKey.ARM64.Output

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem savedRegister writeWords_word decodedEvents_length)

def tagWrite (s : State) : Arm64.Memory :=
  s.mem.write8 (s.readReg64 .x20) (((s.mem.read64 (s.sp + 256#64) &&& 1#64) ||| 2#64).setWidth 8)

structure SuccessReturnAdmission (base : BitVec 64) (initial s : State) : Prop where
  code : (program base).CodeLoaded s.mem
  aligned : s.spAligned = true
  y : s.mem.canRead (s.sp + 256#64) 8 = true
  tag : s.mem.canWrite (s.readReg64 .x20) 1 = true
  out : WriteBlock s.mem (s.readReg64 .x20 + 1#64)
  x : ReadBlock (tagWrite s) (s.sp + 224#64)
  xKept : readLimbs (tagWrite s) (s.sp + 224#64) = readLimbs s.mem (s.sp + 224#64)
  savedReads : ∀ i : Fin 12,
    (publishedMemory s).canRead (s.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  savedWords : ∀ i : Fin 12,
    (publishedMemory s).read64 (s.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) =
      (frameMem initial 96).read64 (initial.sp - 96#64 + BitVec.ofNat 64 (8 * i.val))
  codeKept : (program base).CodeLoaded (publishedMemory s)

structure ReturnedSuccess (initial t : State) (d : Nat) : Prop where
  status : t.readReg64 .x0 = 0#64
  stack : t.sp = initial.sp
  pc : t.pc = initial.readReg64 .lr
  live : t.status = .Running
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val)
  output : Matches d (.valid (compressedAt t.mem (initial.readReg64 .x1)))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
theorem success_return_traced {base : BitVec 64} {initial caller s : State}
    (call : ChildResult base caller s d)
    (stack : caller.sp = initial.sp - 384#64) (out : caller.readReg64 .x20 = initial.readReg64 .x1)
    (admitted : SuccessReturnAdmission base initial s) :
    ∃ events t, LinkedExecution (images base) s events t ∧ events.length = 23 ∧ ReturnedSuccess initial t d ∧
      events = decodedEvents publish s ++ decodedEvents closeFrame (runDecoded publish s) := by
  let p := runDecoded publish s
  let t := runDecoded closeFrame p
  have output := publish_effect s admitted.aligned admitted.y admitted.tag admitted.out admitted.x admitted.xKept
  have pPC : p.pc = base + 0x128#64 := by
    rw [show p.pc = _ from output.pc, call.pc]
    simp [BitVec.add_assoc]
  have pLive : p.status = .Running := output.live.trans call.live
  have pAligned : p.spAligned = true := by
    change (p.sp &&& 15#64 == 0#64) = true
    rw [show p.sp = _ from output.sp]
    exact admitted.aligned
  have pReads (i : Fin 12) : p.mem.canRead (p.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [show p.mem = _ from output.memory, show p.sp = _ from output.sp]
    exact admitted.savedReads i
  have closed := closed_frame p pAligned pReads
  have emitted := wrapper_fragment publish_code.1 call.pc admitted.code pLive
  have unwound := wrapper_fragment publish_code.2 pPC
    (by rw [show p.mem = _ from output.memory]; exact admitted.codeKept) (closed.live.trans pLive)
  refine ⟨_, t, emitted.append unwound, ?_, ?_, rfl⟩
  · simp only [List.length_append, decodedEvents_length]
    decide +kernel
  refine ⟨closed.code.trans output.status, ?_, ?_, closed.live.trans pLive, ?_, ?_⟩
  · rw [closed.stack, show p.sp = _ from output.sp, call.sp, stack, BitVec.sub_add_cancel]
  · rw [closed.pc, show p.mem = _ from output.memory, show p.sp = _ from output.sp,
      show s.sp + 296#64 = s.sp + 288#64 + BitVec.ofNat 64 (8 * (1 : Fin 12).val) by simp [BitVec.add_assoc],
      admitted.savedWords 1]
    exact writeWords_word _ _ _ 12 1 (by decide) (by decide)
  · intro i
    rw [closed.registers, show p.mem = _ from output.memory, show p.sp = _ from output.sp,
      admitted.savedWords i]
    exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
  · rw [closed.memory, show p.mem = _ from output.memory, ← out, ← call.destination, published_bytes]
    exact call.point

theorem success_return {base : BitVec 64} {initial caller s : State}
    (call : ChildResult base caller s d)
    (stack : caller.sp = initial.sp - 384#64) (out : caller.readReg64 .x20 = initial.readReg64 .x1)
    (admitted : SuccessReturnAdmission base initial s) :
    ∃ events t, LinkedExecution (images base) s events t ∧ events.length = 23 ∧ ReturnedSuccess initial t d := by
  obtain ⟨events, t, run, count, returned, _⟩ := success_return_traced call stack out admitted
  exact ⟨events, t, run, count, returned⟩

end Discv5.Imported.Secp256k1PublicKey.ARM64
