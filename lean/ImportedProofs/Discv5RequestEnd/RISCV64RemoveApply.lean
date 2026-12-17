import ImportedProofs.Discv5RequestEnd.RISCV64RemoveEntry
noncomputable section

namespace Discv5.RequestEnd.RISCV64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem apply_eviction (o : Start p base l i book d code initial) (baseAddr : i.nodes = l.state+2096)
    (xs : List Reference.NodeRemove.Store)
    (m : Machine) (ok : ∀ w ∈ xs, Permitted l i w) :
    Applied l code (ramView p m) (ramView p (xs.foldl (Model.NodeRemove.RISCV64.applyStore (removalMap p)) m)) xs := by
  induction xs generalizing m with
  | nil => exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  | cons w xs ih =>
    have next := ih (Model.NodeRemove.RISCV64.applyStore (removalMap p) m w) (fun z hz => ok z (.tail _ hz))
    refine Applied.append (xs := [w]) ?_ next
    cases ok w (.head _) with
    | @byte q v area =>
      apply Applied.octet o.space area
      have map := o.linear.mapped o.space area (by decide) (Nat.mod_one _)
      have h := RequestDispatch.RISCV64.store1 (l := l) (code := reserve l code) m q (v.zeroExtend 64) map
      rw [show (v.zeroExtend 64).setWidth 8 = v by simp [BitVec.zeroExtend]] at h
      exact h
    | @word a v small area =>
      apply Applied.word o.space area
      have map := o.linear.mapped o.space area (by decide) (o.aligned_stamp baseAddr small)
      exact RequestDispatch.RISCV64.stored m (peerBase i a+128) v 8 (by decide) v map (fun _ _ => rfl)

end Discv5.RequestEnd.RISCV64
