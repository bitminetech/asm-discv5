import ImportedProofs.Discv5HandleMessage.RISCV64FieldStep

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

structure Restorable (p : Placement) (base : Address) (code : Word → Prop) (initial s : Machine) : Prop where
  atExit : s.regs.get? .PC = some (sitePC base 95)
  saved : Shield code (ramView p (pushState p initial base 13)) (ramView p s)
  stack : s.regs.get? .x2 = some (stack initial).base
  fixed : fixedRegs s = fixedRegs initial

theorem Station.close (here : Station p base l code initial s) (pc : s.regs.get? .PC = some (sitePC base 95)) :
    Restorable p base code initial s :=
  ⟨pc,here.saved,here.stack,here.fixed⟩

theorem Restorable.finish (frame : Restorable p base code initial s) (o : Origin p base l code d initial plaintext offset)
    (platform : ExitPlatform p initial s base) :
    ∃ v, BodyReplay base (link initial) s (exitTrace initial base) v ∧
      v.mem = s.mem ∧ OnPing.RISCV64.Returned initial v :=
  leave o.entry frame.atExit frame.stack frame.fixed frame.saved o.saved o.distinct platform

theorem Station.noHandler (here : Station p base l code initial s)
    (region : RegionReady p s base (link initial))
    (pc : s.regs.get? .PC = some (sitePC base 75)) (held : Tagged l tag s)
    (selected : handler tag = none) :
    ∃ t, BodyReplay base (link initial) s (toHandler base none) t ∧
      t.mem = s.mem ∧ Station p base l code initial t ∧ Restorable p base code initial t := by
  obtain ⟨u,trace,path,_,schedule,eq,_,same,done⟩ :=
    unsupported region pc held.work held.label selected
  subst u
  rw [schedule] at path
  obtain ⟨sp,regs⟩ := unsupported_frame base l.scratch.base tag.toBitVec s
  have frame : Station p base l code initial (routeState base l.scratch.base tag.toBitVec s none) := by
    refine ⟨?_,?_,sp.trans here.stack,regs.trans here.fixed,?_⟩
    · simp only [ramView,view,same]
      exact here.data
    · simp only [ramView,view,same]
      exact here.saved
    · simp only [routeState,skipPingState,skipPongState,skipFindNodeState,skipNodesState,
        skipTalkReqState,handlerArgsState]
      with_reducible
        repeat first | apply Resident.advance | apply Resident.branch
      exact here.resident
  exact ⟨_,path,same,frame,frame.close done⟩

end Discv5.HandleMessage.RISCV64
