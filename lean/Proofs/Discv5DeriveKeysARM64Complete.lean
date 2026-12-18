import Proofs.Discv5DeriveKeysARM64Stage

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open AES128GHASH.RV64 (octets)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock)
variable {s t u : State} {layout : LinkLayout}

theorem Published.spills (done : Published t u) (h : Active s t) (valid : Layout s) :
    Saved s u.mem := by
  apply h.spills.keep
  rw [done.memory, h.destination]
  intro k _ right
  apply publish_outside
  apply caller_outside_delta _ valid.buffersValid.keys
  intro hit
  apply valid.buffersValid.distinct _ ⟨?_, hit⟩
  have inside := caller_region_contains_offset _ valid.valid (1312 + k)
    (by change 1312 + k < 2160; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc,
    show (Discv5.DeriveKeys.ARM64.stack s).base + BitVec.ofNat 64 1312 = frameSP s by
      change frameSP s - 1312#64 + 1312#64 = _; bv_omega] at inside
  exact inside

theorem Published.outcome (done : Published t u) (h : Active s t) (valid : Layout s)
    {secret : ByteArray} (answer : (reference (inputs s)).map encode = some (material (inputs s) secret))
    (data : octets t.mem (workspace s + 720#64) 32 = (material (inputs s) secret).data.toList) :
    Outcome (buffers s) (Discv5.DeriveKeys.ARM64.stack s) s.mem u.mem (u.readReg64 .x0) := by
  rw [done.memory, h.destination, h.work_eq]
  exact Outcome.published valid.buffersValid answer done.code data h.outside

theorem Active.mayPublish (h : Active s t) (g : Grants layout s) :
    ReadBlock t.mem (t.sp + 720#64) ∧ WriteBlock t.mem (t.readReg64 .x23) := by
  have read (i : Nat) (limit : i + 8 ≤ 32) :
      t.mem.canRead (t.sp + 720#64 + BitVec.ofNat 64 i) 8 = true := by
    apply h.progress.read
    have can := caller_region_read s.mem (Discv5.DeriveKeys.ARM64.stack s) g.stackWrite.valid g.stackWrite.bytes
      (2032 + i) 8 (by change 2032 + i + 8 ≤ 2160; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc,
      show (Discv5.DeriveKeys.ARM64.stack s).base + BitVec.ofNat 64 2032 = t.sp + 720#64 by
        rw [h.stack]; change frameSP s - 1312#64 + 2032#64 = _; bv_omega] at can
    exact can
  have write (i : Nat) (limit : i + 8 ≤ 32) :
      t.mem.canWrite (t.readReg64 .x23 + BitVec.ofNat 64 i) 8 = true := by
    rw [h.progress.write, h.destination]
    exact caller_region_write s.mem _ g.output.valid g.output.writes i 8 limit
  exact ⟨⟨by simpa using read 0 (by decide), read 8 (by decide), read 16 (by decide), read 24 (by decide)⟩,
    ⟨by simpa using write 0 (by decide), write 8 (by decide), write 16 (by decide), write 24 (by decide)⟩⟩

theorem Published.forward (done : Published t u) : Forward t.mem u.mem := by
  rw [done.memory]
  exact Forward.words _ _ _ _

def written (t : State) := runDecoded publishCode t

def successTail (t : State) := written t

theorem Active.complete (h : Active s t) (initial : Admitted layout s)
    (pc : t.pc = s.pc + 312#64)
    {secret : ByteArray} (answer : (reference (inputs s)).map encode = some (material (inputs s) secret))
    (data : octets t.mem (workspace s + 720#64) 32 = (material (inputs s) secret).data.toList) :
    Published t (written t) ∧ ReadyToLeave s (successTail t) ∧
      Completed s (runDecoded leave (successTail t)) := by
  have away : OutputAway (work t) (t.readReg64 .x23) := by
    rw [h.work_eq, h.destination]
    exact initial.geometry.outputAway
  obtain ⟨read, write⟩ := h.mayPublish initial.grants
  have done : Published t (written t) := publish_effect t read write away
  have spills := done.spills h initial.geometry
  have out := done.outcome h initial.geometry answer data
  have ready : ReadyToLeave s (successTail t) := by
    refine ⟨?_, done.stack.trans h.stack, spills, out, done.live.trans h.live⟩
    change (written t).pc = _
    rw [done.pc, pc, BitVec.add_assoc]
    rfl
  exact ⟨done, ready, ready.finish initial.geometry initial.grants (h.progress.trans done.forward)⟩

end Discv5.DeriveKeys.ARM64
