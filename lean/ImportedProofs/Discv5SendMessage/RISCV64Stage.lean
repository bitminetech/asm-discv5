import ImportedProofs.Discv5SendMessage.RISCV64Invoke
import ImportedProofs.Discv5SendMessage.FindScope

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

def FindArgs (s : Machine) (l : Layout) :=
  s.regs.get? .x10 = some l.scratch.base ∧ s.regs.get? .x11 = some l.target.base ∧
  s.regs.get? .x12 = some l.endpoint.base

def SendArgs (s : Machine) (l : Layout) :=
  s.regs.get? .x10 = some l.scratch.base ∧ s.regs.get? .x11 = some l.endpoint.base

theorem stage_find {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 28))
    (aligned : Sail.BitVec.access (childPC base .find) 0 = 0#1)
    (live : Live s l) (code : Address → Prop) :
    let t := sendFind s base l.scratch.base l.target.base l.endpoint.base
    BodyReplay base stop s (findTrace base) t ∧
    FieldCall p s t l .find base 32 code ∧ FindArgs t l := by
  have path := send_find region pc live.work live.peer live.endpoint aligned
  refine ⟨path.1,?_,?_⟩
  · unfold sendFind called
    constructor
    · exact read_put _ _ _
    · rw [read_put_other _ _ _ _ (by decide)]
      exact read_put _ _ _
    case memory => exact .refl _ _ _
    all_goals
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    · exact live.work
    · exact live.peer
    · exact live.endpoint
    · exact live.state
    · exact live.head
    · exact live.sp
  · unfold FindArgs sendFind called
    refine ⟨?_,?_,?_⟩
    all_goals
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    · exact advance_value _ _ _ _ (by decide)
    · exact advance_value _ _ _ _ (by decide)
    · exact advance_value _ _ _ _ (by decide)

theorem stage_send {base stop : Address}
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 94))
    (aligned : Sail.BitVec.access (childPC base .send) 0 = 0#1)
    (live : Live s l) (code : Address → Prop) :
    let t := sendSend s base l.scratch.base l.endpoint.base
    BodyReplay base stop s (sendTrace base) t ∧
    FieldCall p s t l .send base 97 code ∧ SendArgs t l := by
  have path := send_send region pc live.work live.endpoint aligned
  refine ⟨path.1,?_,?_⟩
  · unfold sendSend called
    constructor
    · exact read_put _ _ _
    · rw [read_put_other _ _ _ _ (by decide)]
      exact read_put _ _ _
    case memory => exact .refl _ _ _
    all_goals
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    · exact live.work
    · exact live.peer
    · exact live.endpoint
    · exact live.state
    · exact live.head
    · exact live.sp
  · unfold SendArgs sendSend called
    refine ⟨?_,?_⟩
    all_goals
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    · exact advance_value _ _ _ _ (by decide)
    · exact advance_value _ _ _ _ (by decide)

end Discv5.SendMessage.RISCV64
