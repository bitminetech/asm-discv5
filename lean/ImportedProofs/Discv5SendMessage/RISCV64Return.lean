import Proofs.Discv5SendMessageRISCV64Status
import ImportedProofs.Discv5SendMessage.RISCV64Converge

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

variable {t : Machine} {status base : Address} {m : Arm64.Memory}

theorem encode_live (live : Live s l)
    (restore : PacketEncode.RISCV64.Restored (encodeStart p base l i s) t)
    (stack : t.regs.get? .x2 = some l.childSP) :
    Live t l := by
  have reg := restore.2.2.1
  refine ⟨?_,?_,?_,?_,?_,stack⟩
  case' refine_1 =>
    refine Eq.trans (reg 11 (by decide)) ?_
    change (encodeStart p base l i s).regs.get? .x26 = some l.scratch.base
  case' refine_2 =>
    refine Eq.trans (reg 2 (by decide)) ?_
    change (encodeStart p base l i s).regs.get? .x9 = some l.target.base
  case' refine_3 =>
    refine Eq.trans (reg 3 (by decide)) ?_
    change (encodeStart p base l i s).regs.get? .x18 = some l.endpoint.base
  case' refine_4 =>
    refine Eq.trans (reg 6 (by decide)) ?_
    change (encodeStart p base l i s).regs.get? .x21 = some l.state
  case' refine_5 =>
    refine Eq.trans (reg 5 (by decide)) ?_
    change (encodeStart p base l i s).regs.get? .x20 = some l.header.base
  all_goals
    unfold encodeStart sendEncode called outputHeader
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [store_other _ _ _ _ _ _ _ (by decide) (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · exact live.head
  · exact live.state
  · exact live.endpoint
  · exact live.peer
  · exact live.work

theorem check_status {stop : Address}
    (live : Live s l) (encoded : Dispatch l i m (ramView p s) status)
    (reg : s.regs.get? .x10 = some status)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 93)) :
    let t := statusBranch base status s
    BodyReplay base stop s (statusTrace base) t ∧
      t.regs.get? .PC = some (sitePC base (statusTarget status)) ∧
      Live t l ∧ Dispatch l i m (ramView p t) status ∧ (ramView p t) = (ramView p s) := by
  obtain ⟨run,_,dest⟩ := status_branch region pc reg
  refine ⟨run,dest,?_,encoded,rfl⟩
  unfold statusBranch branchState
  constructor
  all_goals repeat rw [read_put_other _ _ _ _ (by decide)]
  · exact live.work
  · exact live.peer
  · exact live.endpoint
  · exact live.state
  · exact live.head
  · exact live.sp

end Discv5.SendMessage.RISCV64
