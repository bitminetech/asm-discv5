import ImportedProofs.Secp256k1Sign.StepSuccessX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Crypto.X86_64 (savedReg)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (returnCode savedBase savedOffset restored_stack_and_link
  restored_register restored_status restored_live)



attribute [local irreducible] Crypto.HMACSHA256.X86_64.restoredState

set_option maxHeartbeats 2000000 in
theorem leave_effect (s body : Cpu) (live : body.ms = none)
    (target : canonical (returnPC s) = true)
    (stack : body.regs.get .rsp = s.regs.get .rsp - 72#64)
    (link : body.mem.readSize .q (s.regs.get .rsp) = returnPC s)
    (saved : ∀ i : Fin 6, body.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i)) : Returned s body (execute leaveOps body) := by
  have top : body.regs.get .rsp + 24#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have writable : canonical (body.mem.readSize .q (body.regs.get .rsp + 24#64 + 48#64)) = true := by
    rw [top, link]
    exact target
  rw [leaveOps, caller_leave_execution body 24#64 4 live writable]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link body 24#64 4
  refine ⟨?_, ?_, ?_, restored_status _ _ _, memory, (restored_live _ _ _).trans live⟩
  · exact pc.trans ((congrArg (body.mem.readSize .q) top).trans link)
  · rw [sp, stack]
    bv_omega
  · intro i
    have address : body.regs.get .rsp + 24#64 + BitVec.ofNat 64 (savedOffset i) =
        savedBase s + BitVec.ofNat 64 (savedOffset i) := by
      rw [stack, savedBase]
      bv_omega
    exact (restored_register body 24#64 4 i).trans
      ((congrArg (body.mem.readSize .q) address).trans (saved i))


def restored (s : Cpu) := execute leaveOps s

def HeldStack (P : Word → Prop) (s : Cpu) :=
  RecordBuild.Change.covers P (savedBase s) 56

theorem restore_abi (beginning : Begin l A base s)
    (span : HeldStack P s) (save : Stable P (opened s) t)
    (top : t.regs.rsp = s.regs.rsp - 72)
    (active : t.ms = none) (target : canonical (returnPC s) = true) :
    Returned s t (restored t) := by
  have stack : RecordBuild.X86_64.Saved s t := by
    intro j hj
    refine (save _ (span j hj)).trans ?_
    have mem := (open_frame s beginning.live).memory
    exact congrArg (fun m => m.read (savedBase s + BitVec.ofNat 64 j)) mem
  obtain ⟨link,slots⟩ := stack.slots beginning.live
  exact leave_effect s t active target top link slots

end Discv5.Step.X86_64
