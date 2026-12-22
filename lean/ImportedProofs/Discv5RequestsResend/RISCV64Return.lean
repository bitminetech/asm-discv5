import ImportedProofs.Discv5RequestsResend.RISCV64Exit
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

structure ResultState (l : Layout) (i : Input) (a : Fin 32) (code : Address → Prop)
    (p : Placement) (initial t : Machine) : Prop where
  abi : Returned initial t
  effect : Round l code a (ramView p initial) (ramView p t) i 32
  ambient : ResendStores p l initial → PacketEncode.RISCV64.Ambient p initial t

theorem exit_exit (o : Start p base l i a code initial)
    (h : Pinned p base l a code initial 32 (sitePC base 52) s)
    (_guard : Guard p base initial s)
    (access : ExitPlatform p initial s base) :
    ∃ v, BodyReplay base (link initial) s (exitTrace initial base) v ∧ (ramView p v) = (ramView p s) ∧
      Returned initial v ∧ (ResendStores p l initial → PacketEncode.RISCV64.Ambient p initial v) := by
  have ep : Epilogue base l initial s := by
    exact ⟨h.pc,h.sp,h.fixed⟩
  obtain ⟨v,run,mem,abi,native,_⟩ := leave o ep ⟨o.space.upper_valid,h.frame.saved⟩ access
  have unchanged : (ramView p v) = (ramView p s) := by
    change v.mem = s.mem at mem
    unfold ramView view; rw [mem]
  exact ⟨v,run,unchanged,abi,fun ram => (h.ambient ram).trans native⟩


end Discv5.RequestsResend.RISCV64
