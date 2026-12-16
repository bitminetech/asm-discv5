import ImportedProofs.Discv5Reply.Frame
import ImportedProofs.Discv5Reply.RISCV64Map

noncomputable section

namespace Discv5.Reply.RISCV64
open SendMessage (Layout Input Word)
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

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

/-- Address translation is injective over all borrowed ranges, including
    the parent stack and child stack. -/
def Unique (p : Placement) (l : Layout) (code : Address → Prop) :=
  ∀ a b, footprint l code a → footprint l code b → p.physical a = p.physical b → a = b

theorem finish_effect {xs} (h : Args l r s) (g : Space l i r code)
    (distinct : Unique p l code)
    (entry : MsgFinish.RISCV64.Entry p s (childPC base .finishMessage)) (run : MsgFinish.RISCV64.Completed (childPC base .finishMessage) s t xs) :
    PartialFrame l code (ramView p s) (ramView p t) := by
  have safe := links.finish.memorySafety p s (childPC base .finishMessage) t xs entry run
  intro q area st free
  have away {b} (hit : (MsgFinish.RISCV64.output s).Contains b) : l.plaintext.Contains b :=
    g.prefixBytes.2 b ((h.write g b).mp hit)
  have before := safe.2.2 (p.physical q) (by
    rintro ⟨b,hit,eq⟩
    rcases hit with stack|write
    · have mem := h.stack_in g stack
      have equal := distinct q b area (.inr (.inr (.inl mem))) eq
      exact st (equal.symm ▸ mem)
    · have mem := away write
      have equal := distinct q b area (.inr (.inr (.inr (.inr (.inl (g.destination.2 b mem)))))) eq
      exact free (equal.symm ▸ mem))
  exact congrArg (fun v => Option.getD v 0) before

end Discv5.Reply.RISCV64
