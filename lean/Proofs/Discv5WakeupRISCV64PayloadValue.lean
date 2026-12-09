import Proofs.Discv5WakeupRISCV64Run

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view patchWord)
open Discv5.Action.RISCV64 (patch_word_byte)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

/-- A successful payload store publishes exactly the computed deadline. -/
theorem payload_word {p : Placement} {initial before after : Machine} {base address value : Address}
    (entry : FrameEntry p initial base)
    (owned : ∀ i < 8, CanWrite p initial (address + BitVec.ofNat 64 i))
    (aligned : address.toNat % 8 = 0)
    (memory : after.mem = (patchWord before (p.physical address) value).mem) :
    readWord p after address = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit fit
  have within : bit / 8 < 8 := by omega
  have low : bit % 8 < 8 := by omega
  have relation : 8 * (bit / 8) + bit % 8 = bit := by omega
  have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
    (Discv5.IPLAN.RISCV64.mapped_octet (view p after) address (bit / 8) within)
  dsimp only at octet
  rw [BitVec.getLsbD_extractLsb'] at octet
  simp only [low, decide_true, Bool.true_and, relation] at octet
  unfold readWord Discv5.Action.RISCV64.readWord
  rw [octet]
  change ((after.mem[(p.physical (address + BitVec.ofNat 64 (bit / 8))).toNat]?).getD (0#8)).getLsbD
    (bit % 8) = _
  rw [memory, entry.platform.contiguous address owned aligned (bit / 8) within,
    patch_word_byte _ _ _ _ within]
  simp [low, relation]

/-- The value returned by the nested action points at the published deadline. -/
theorem result_deadline {p : Placement} {actual : Nat} {initial before after final : Machine}
    {base result : Address} (entry : FrameEntry p initial base)
    (callee : Discv5.Action.RISCV64.Entry p actual before (target base))
    (loan : Discv5.Action.RISCV64.bufferLoan p before = outputLoan p initial)
    (size : Discv5.Action.RISCV64.size before = 24)
    (outReg : Gpr.read after .a0 = some result)
    (resultProof : Discv5.Action.RISCV64.Result p before after)
    (nonzero : result ≠ 0#64)
    (memory : final.mem = (patchWord after (p.physical (result + 16#64))
      (nextDeadline p initial (statePointer p initial))).mem) :
    readWord p final (result + 16#64) = nextDeadline p initial (statePointer p initial) := by
  obtain ⟨owned, aligned, apart⟩ := action_payload_grants entry callee loan size result outReg resultProof
  exact payload_word entry (owned nonzero) (aligned nonzero) memory

end Discv5.Wakeup.RISCV64
