import ImportedProofs.Discv5RequestEnd.RISCV64Pins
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

def Guard (p : Placement) (base : Address) (initial s : Machine) :=
  ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)

theorem Start.text (o : Start p base l i book d code initial) :
    ∀ q, code q → (ramView p (pushState p initial base 13)).read8 q = (ramView p initial).read8 q :=
  fun q hit => o.save.keep o.envelope q hit

theorem Pinned.text {next : Address} (h : Pinned p base l code initial next s)
    (o : Start p base l i book d code initial) : ∀ q, code q → (ramView p s).read8 q = (ramView p initial).read8 q := by
  intro q hit
  apply Eq.trans _ (o.text q hit)
  exact h.frame q (.inl hit)

end Discv5.RequestEnd.RISCV64
