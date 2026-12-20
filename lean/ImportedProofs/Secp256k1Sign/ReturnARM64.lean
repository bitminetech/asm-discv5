import ImportedProofs.Secp256k1Sign.LaunchARM64

namespace Discv5.IDSign.ARM64
open Crypto.Secp256k1.Sign.ARM64
open Discv5.Imported.Secp256k1Sign.Supplier (Writes status)

set_option maxHeartbeats 5000000
set_option maxRecDepth 26000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Discv5.IDVerify.ARM64 (leave ExitAccess exit_effect)

def doneState (s : State) := runDecoded leave s

structure Frame (entry body : State) : Prop where
  stack : body.sp = entry.sp - 288
  saved : ∀ i : Fin 12, body.mem.read64 (body.sp + 192 + BitVec.ofNat 64 (8 * i.val)) =
    entry.readReg64 (savedRegister i.val)
  access : ExitAccess body

theorem Resumed.returned {fast os base start s x} {c : Call fast os base}
    {out : Crypto.ARM64.CallFrame.State} {entry : State}
    (h : Resumed start s x c out) (frame : Frame entry (translate out.cpu)) :
    let final := doneState (translate out.cpu)
    final.pc = entry.readReg64 .lr ∧ final.sp = entry.sp ∧
    (∀ i : Fin 12, final.readReg64 (savedRegister i.val) = entry.readReg64 (savedRegister i.val)) ∧
    final.readReg64 .x0 = BitVec.ofNat 64 (status (reference x)) ∧
    Writes c.cpu.mem final.mem (s.readReg64 .x24) (out.cpu.readReg64 .x0) (reference x) ∧
    final.status = out.cpu.status := by
  have e := exit_effect _ frame.access
  unfold doneState
  refine ⟨?_,?_,fun i => (e.saved i).trans (frame.saved i),e.status.trans h.result,?_,
    e.live.trans (status_effect out.cpu).2.2.2.2⟩
  · have link := frame.saved 1
    change (translate out.cpu).mem.read64 ((translate out.cpu).sp + 192#64 + 8#64) =
      entry.readReg64 .lr at link
    rw [BitVec.add_assoc] at link
    exact e.pc.trans link
  · rw [e.stack,frame.stack,BitVec.sub_add_cancel]
  · rw [e.memory]
    exact h.written

end Discv5.IDSign.ARM64
