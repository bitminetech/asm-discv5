import ImportedProofs.Secp256k1Sign.RecordChangeRetain
import ImportedProofs.Secp256k1Sign.RecordChangeReturnARM64
import ImportedProofs.Secp256k1Sign.RecordRestoreARM64

namespace Discv5.RecordChange.ARM64

set_option maxRecDepth 42000
set_option maxHeartbeats 4500000

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (savedRegister read64_eq_of_cells frameMem writeWords_word)
variable {s v : State}

open Discv5.RecordBuild.ARM64 (Returned)
open Discv5.RecordBuild.Change

def StackSaved (s v : State) :=
  ∀ i < 96, v.mem.read8 (s.sp - 96 + BitVec.ofNat 64 i) =
    (frameMem s 96).read8 (s.sp - 96 + BitVec.ofNat 64 i)

theorem frame_slots (h : StackSaved s v) (top : v.sp = s.sp - 96) (i : Fin 12) :
    v.mem.read64 (v.sp + BitVec.ofNat 64 (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
  rw [top]
  have keep : Retained (fun a => v.mem.read8 a = (frameMem s 96).read8 a)
      (frameMem s 96).read8 v.mem.read8 := fun _ eq => eq
  refine (keep.word ?_).trans ?_
  · intro j hj
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact h _ (by have := i.isLt; omega)
  · exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)

theorem finish_frame (h : StackSaved s v) (top : v.sp = s.sp - 96)
    (live : v.status = .Running) (aligned : v.sp &&& 15#64 = 0#64)
    (readable : ∀ i : Fin 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Returned s (runDecoded leave v) ∧ (runDecoded leave v).mem = v.mem := by
  obtain ⟨sp,pc,ok,mem,regs⟩ := leave_effect v aligned readable
  refine ⟨⟨?_,pc.trans (frame_slots h top 1),ok.trans live,
    fun i => (regs i).trans (frame_slots h top i)⟩,mem⟩
  rw [sp,top,BitVec.sub_add_cancel]

end Discv5.RecordChange.ARM64
