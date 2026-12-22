import Proofs.Discv5IDVerifyReference
import Proofs.Discv5IDVerifyOctets
import Proofs.Discv5IDVerifyX86Verify
import Proofs.Discv5IDVerifyX86Tail

namespace Discv5.IDVerify.X86_64

set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
attribute [local irreducible] Supplier.X86_64.value

open X86
open Crypto.X86_64 (byteView byteView_read savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open CallerABI (returnPC Returned)
open Discv5.Imported
open AES128GHASH.RV64 (octets)

theorem returned_reference {input : Input} {s out : Cpu}
    (same : Supplier.X86_64.value s = reference input)
    (native : Supplier.X86_64.NativeResult s out)
    (target : canonical (out.rip + 10#64) = true) :
    let final := statusRoute out
    final.rip = out.rip + 10#64 ∧ final.regs.get .rax = BitVec.ofNat 64 (status (reference input)) ∧
    match reference input with
    | .invalidKey => ∀ p, (Supplier.X86_64.output s).Contains p →
        final.mem.read p = s.mem.read p
    | .checked valid => final.mem.readSize .q (s.regs.get .rcx) = if valid then 1#64 else 0#64 := by
  have code := native.status
  have data := native.result
  rw [same] at code data
  rw [status_effect out native.live target]
  cases result : reference input <;>
    simpa [result, code, status, Secp256k1Verify.Result.status, afterTest] using data

theorem tail_reference {input : Input} {initial child returned : Cpu}
    (same : Supplier.X86_64.value child = reference input)
    (native : Supplier.X86_64.NativeResult child returned)
    (target : canonical (returned.rip + 10#64) = true)
    (linkTarget : canonical (returnPC initial) = true)
    (stack : returned.regs.get .rsp = initial.regs.get .rsp - 248#64)
    (link : returned.mem.readSize .q (initial.regs.get .rsp) = returnPC initial)
    (saved : ∀ i : Fin 6, returned.mem.readSize .q (savedBase initial + BitVec.ofNat 64 (savedOffset i)) =
      initial.regs.get (savedReg i)) :
    let final := execute leave (statusRoute returned)
    Returned initial (statusRoute returned) final ∧
    final.regs.get .rax = BitVec.ofNat 64 (status (reference input)) ∧
    match reference input with
    | .invalidKey => ∀ p, (Supplier.X86_64.output child).Contains p →
        final.mem.read p = child.mem.read p
    | .checked valid => final.mem.readSize .q (child.regs.get .rcx) = if valid then 1#64 else 0#64 := by
  have routed := status_effect returned native.live target
  have routeRunning : (statusRoute returned).ms = none := by rw [routed]; exact native.live
  have routeStack : (statusRoute returned).regs.get .rsp = returned.regs.get .rsp := by
    rw [routed]
    exact Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rsp)
  have routeMemory : (statusRoute returned).mem = returned.mem := by rw [routed]; rfl
  have abi := leave_effect initial (statusRoute returned) routeRunning linkTarget (routeStack.trans stack)
    (routeMemory ▸ link) (routeMemory ▸ saved)
  obtain ⟨_, state, memory⟩ := returned_reference same native target
  rcases abi with ⟨pc, sp, registers, statusKept, memoryKept, live⟩
  refine ⟨⟨pc, sp, registers, statusKept, memoryKept, live⟩, statusKept.trans state, ?_⟩
  rw [memoryKept]
  exact memory

end Discv5.IDVerify.X86_64
