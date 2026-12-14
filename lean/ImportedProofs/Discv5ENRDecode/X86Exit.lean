import ImportedProofs.Discv5ENRDecode.X86Block
import ImportedProofs.Secp256k1Verify.X86_64.Exit

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode savedBase savedOffset restored_stack_and_link
  restored_register restored_status restored_live)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants caller_leave_execution)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

def leave : List Instr := returnCode 56#64 4

attribute [local irreducible] Crypto.HMACSHA256.X86_64.restoredState

set_option maxHeartbeats 2000000 in
theorem leave_effect (s body : Cpu) (live : body.ms = none)
    (target : canonical (returnPC s) = true)
    (stack : body.regs.get .rsp = s.regs.get .rsp - 104#64)
    (link : body.mem.readSize .q (s.regs.get .rsp) = returnPC s)
    (saved : ∀ i : Fin 6, body.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      s.regs.get (savedReg i)) : Returned s body (execute leave body) := by
  have top : body.regs.get .rsp + 56#64 + 48#64 = s.regs.get .rsp := by rw [stack]; bv_omega
  have writable : canonical (body.mem.readSize .q (body.regs.get .rsp + 56#64 + 48#64)) = true := by
    rw [top, link]
    exact target
  rw [leave, caller_leave_execution body 56#64 4 live writable]
  obtain ⟨sp, pc, memory⟩ := restored_stack_and_link body 56#64 4
  refine ⟨?_, ?_, ?_, restored_status _ _ _, memory, (restored_live _ _ _).trans live⟩
  · exact pc.trans ((congrArg (body.mem.readSize .q) top).trans link)
  · rw [sp, stack]
    bv_omega
  · intro i
    have address : body.regs.get .rsp + 56#64 + BitVec.ofNat 64 (savedOffset i) =
        savedBase s + BitVec.ofNat 64 (savedOffset i) := by
      rw [stack, savedBase]
      bv_omega
    exact (restored_register body 56#64 4 i).trans
      ((congrArg (body.mem.readSize .q) address).trans (saved i))


theorem leave_checked (layout : LinkLayout) : checkPath layout 1163 leave = true := by
  exact Block.checked .at1163 layout

theorem leave_replay {base : Val} {layout : LinkLayout} {s : Cpu} {a : Authority}
    (pc : s.rip = base + 1163#64)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a)
    (grants : DataGrants a leave s) (live : (execute leave s).ms = none) :
    LinkedReplay (family base layout) a s (parentTrace leave s) (execute leave s) :=
  path_replay (leave_checked layout) pc image code grants live

end Discv5.ENRDecode.X86_64
