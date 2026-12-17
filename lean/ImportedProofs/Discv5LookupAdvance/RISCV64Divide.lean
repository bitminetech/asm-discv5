import ImportedProofs.Discv5LookupAdvance.RISCV64Guard
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

theorem lookup_difference (l : Layout) (k : Fin 4) :
    (lookupArea l k).base - (l.state + 238000) = BitVec.ofNat 64 (1848*k.val) := by
  change l.state + BitVec.ofNat 64 (238000 + 1848*k.val) - (l.state + 238000) = _
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  change ((l.state + 238000) + BitVec.ofNat 64 (1848*k.val) - (l.state + 238000)) = _
  rw [BitVec.add_comm (l.state + 238000),BitVec.add_sub_cancel]

theorem slot_quotient (l : Layout) (k : Fin 4) :
    BitVec.ofNat 64 (((lookupArea l k).base - (l.state + 238000)).toNat / 1848) =
      BitVec.ofNat 64 k.val := by
  rw [lookup_difference]
  exact (show ∀ j : Fin 4,
      BitVec.ofNat 64 ((BitVec.ofNat 64 (1848*j.val)).toNat / 1848) = BitVec.ofNat 64 j.val
    by decide +kernel) k

end Discv5.LookupAdvance.RISCV64
