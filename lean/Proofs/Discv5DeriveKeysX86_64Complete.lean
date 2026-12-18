import Proofs.Discv5DeriveKeysX86_64Stage

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open AES128GHASH.RV64 (octets)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Authority)
variable {s t u : Cpu} {layout : LinkLayout} {a : Authority}

theorem Published.spills (done : Published t u) (h : Active s t) (valid : Layout s) :
    Saved s u.mem := by
  apply h.spills.keep
  rw [done.memory, h.destination]
  intro k _ right
  apply publish_outside
  apply caller_outside_delta _ valid.buffersValid.keys
  intro hit
  apply valid.buffersValid.distinct _ ⟨?_, hit⟩
  have inside := caller_region_contains_offset _ valid.valid (1272 + k)
    (by change 1272 + k < 2088; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc,
    show (Discv5.DeriveKeys.X86_64.stack s).base + BitVec.ofNat 64 1272 = frameSP s by
      change frameSP s - 1272#64 + 1272#64 = _; bv_omega] at inside
  exact inside

theorem Published.outcome (done : Published t u) (h : Active s t) (valid : Layout s)
    {secret : ByteArray} (answer : (reference (inputs s)).map encode = some (material (inputs s) secret))
    (data : octets (byteView t.mem) (workspace s + 720#64) 32 = (material (inputs s) secret).data.toList) :
    Outcome (buffers s) (Discv5.DeriveKeys.X86_64.stack s) (byteView s.mem) (byteView u.mem) (u.regs.get .rax) := by
  rw [done.memory, h.destination, h.work_eq]
  exact Outcome.published valid.buffersValid answer done.code data h.outside

def written (t : Cpu) := execute publishCode t

def successTail (t : Cpu) := execute successJump (written t)

theorem Active.complete (h : Active s t) (initial : Admitted layout s a)
    (pc : t.rip = s.rip + 383#64) (skip : canonical (s.rip + 439#64) = true)
    {secret : ByteArray} (answer : (reference (inputs s)).map encode = some (material (inputs s) secret))
    (data : octets (byteView t.mem) (workspace s + 720#64) 32 = (material (inputs s) secret).data.toList) :
    Published t (written t) ∧ ReadyToLeave s (successTail t) ∧
      Completed s (execute leave (successTail t)) := by
  have away : OutputAway (work t) (t.regs.get .r14) := by
    rw [h.work_eq, h.destination]
    exact initial.geometry.outputAway
  have done : Published t (written t) := publish_effect t h.live away
  have spills := done.spills h initial.geometry
  have out := done.outcome h initial.geometry answer data
  have ready : ReadyToLeave s (successTail t) := by
    have target : canonical ((written t).rip + 7#64) = true := by
      rw [done.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
      exact skip
    rw [successTail, skip_effect _ done.live target]
    refine ⟨?_, done.stack.trans h.stack, spills, out, done.live⟩
    change (written t).rip + 7#64 = _
    rw [done.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  exact ⟨done, ready, ready.finish initial.target⟩

end Discv5.DeriveKeys.X86_64
