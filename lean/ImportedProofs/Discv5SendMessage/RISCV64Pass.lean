import ImportedProofs.Discv5SendMessage.RISCV64Exit
import ImportedProofs.Discv5SendMessage.Routed
import Proofs.Discv5SendMessageRISCV64Route
import Proofs.Discv5SendMessageRISCV64FinalCalls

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

def Routed (s : Machine) (l : Layout) (i : Input) :=
  s.regs.get? .x23 = some (secretPtr l i) ∧ s.regs.get? .x24 = some (bodyPtr l i)

theorem hit_route (base : Address) (l : Layout) (hit : selected i = some j) :
    Routed (matched base (l.slot j).base l.scratch.base s) l i := by
  obtain ⟨key,msg⟩ := hit_ptrs l hit
  unfold Routed matched branchState
  rw [key,msg]
  constructor
  all_goals
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)

theorem miss_route (base : Address) (l : Layout) (miss : selected i = none) :
    Routed (unmatched base l.scratch.base l.probeData.base s) l i := by
  obtain ⟨key,msg⟩ := miss_ptrs l miss
  unfold Routed unmatched
  rw [key,msg]
  constructor
  all_goals
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact advance_value _ _ _ _ (by decide)

end Discv5.SendMessage.RISCV64
