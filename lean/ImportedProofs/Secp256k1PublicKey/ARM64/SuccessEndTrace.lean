import ImportedProofs.Secp256k1PublicKey.ARM64.SuccessReturn
import ImportedProofs.Secp256k1PublicKey.ARM64.SuccessTrace
import ImportedProofs.Secp256k1PublicKey.ARM64.ReturnTrace

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents writeWords_word)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

def successfulExitEvents (s : State) : List InstructionObservation :=
  decodedEvents publish s ++ decodedEvents closeFrame (runDecoded publish s)

private theorem publish_closing {base : BitVec 64} {initial caller s : State} {d : Nat}
    (call : ChildResult base caller s d) (admitted : SuccessReturnAdmission base initial s) :
    decodedEvents closeFrame (runDecoded publish s) =
      closingEvents (base + 0x128#64) s.sp (initial.readReg64 .lr) := by
  let out := runDecoded publish s
  have effect := publish_effect s admitted.aligned admitted.y admitted.tag admitted.out admitted.x admitted.xKept
  have pc : out.pc = base + 0x128#64 := by
    rw [show out.pc = _ from effect.pc, call.pc]
    simp [BitVec.add_assoc]
  have aligned : out.spAligned = true := by
    change (out.sp &&& 15#64 == 0#64) = true
    rw [show out.sp = _ from effect.sp]
    exact admitted.aligned
  have reads (i : Fin 12) : out.mem.canRead (out.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [show out.mem = _ from effect.memory, show out.sp = _ from effect.sp]
    exact admitted.savedReads i
  have link : out.mem.read64 (out.sp + 296#64) = initial.readReg64 .lr := by
    rw [show out.mem = _ from effect.memory, show out.sp = _ from effect.sp,
      show s.sp + 296#64 = s.sp + 288#64 + BitVec.ofNat 64 (8 * (1 : Fin 12).val) by simp [BitVec.add_assoc],
      admitted.savedWords 1]
    exact writeWords_word _ _ _ 12 1 (by decide) (by decide)
  rw [close_trace out aligned reads, pc, link, show out.sp = _ from effect.sp]

theorem successful_exit_public {base : BitVec 64} {startS startT beforeS beforeT s t : State}
    {d₁ d₂ : Nat} (same : PublicRegisters [20] s t)
    (links : startS.readReg64 .lr = startT.readReg64 .lr)
    (left : ChildResult base beforeS s d₁) (right : ChildResult base beforeT t d₂)
    (ls : SuccessReturnAdmission base startS s) (lt : SuccessReturnAdmission base startT t) :
    successfulExitEvents s = successfulExitEvents t := by
  have l := publish_effect s ls.aligned ls.y ls.tag ls.out ls.x ls.xKept
  have r := publish_effect t lt.aligned lt.y lt.tag lt.out lt.x lt.xKept
  have writes := (publication_trace_public same left.pc ls.code lt.code
    (l.live.trans left.live) (r.live.trans right.live)).1
  unfold successfulExitEvents
  rw [writes, publish_closing left ls, publish_closing right lt, same.stack, links]

end Discv5.Imported.Secp256k1PublicKey.ARM64
