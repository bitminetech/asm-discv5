import Proofs.Discv5ShellReceiveMacOSArm64PairCut
import Proofs.Discv5ShellReceiveMacOSArm64SelectAllocate

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


theorem maximum_stage (h : Active c s) (pc : s.pc = sitePC c.base 100)
    (first : s.mem.canRead (c.sp+200) 4 = true) (second : s.mem.canRead (c.sp+208) 4 = true)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    let x := s.mem.read32 (c.sp+200)
    let y := s.mem.read32 (c.sp+208)
    ∃ trace t, trace.length = 4 ∧ Segment c.base c.stop s trace t ∧ Active c t ∧
      t.pc = sitePC c.base 104 ∧ Frame s t ∧
      t.readReg32 (.gpr 24) = highFD x y ∧ t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ Stage watch c s t l l 4 [] := by
  let x := s.mem.read32 (c.sp+200)
  let y := s.mem.read32 (c.sp+208)
  let a := put32 s 9 x
  let b := put32 a 10 y
  have p := h.step pc (loadFD 9 200) (by decide) (by decide +kernel)
  rw [stack_fd c s _ _ h first] at p
  have ha : Active c a := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have na : a.pc = sitePC c.base 101 := advance pc
  have q := ha.step na (loadFD 10 208) (by decide) (by decide +kernel)
  rw [stack_fd c a _ _ ha second] at q
  have hb : Active c b := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nb : b.pc = sitePC c.base 102 := advance na
  let d := (linkedProgram c.base).evalInst cmpFD b
  have r := hb.step nb cmpFD (by decide) (by decide +kernel)
  have hd : Active c d := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nd : d.pc = sitePC c.base 103 := advance nb
  have k := hd.step nd chooseFD (by decide) (by decide +kernel)
  have left : b.readReg32 (.gpr 9) = x := placed_low s 9 x (by decide)
  have right := placed_low a 10 y (by decide)
  rw [choose_fd _ _ _ _ left right] at k
  let t := put32 d 24 (highFD x y)
  have f : Frame s t := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,t,rfl,((p.append q).append r).append k,h.keep f h.live,advance nd,f,
    placed_low d 24 _ (by decide),rfl,rfl,?_⟩
  refine Stage.segment (((p.append q).append r).append k) current (current.same f.memory) area ?_
  intro addr m o j
  have frame : Apart addr s.sp 272 := by rw [h.stack];exact (area.data _ m).1
  simp only [List.mem_append,List.mem_singleton] at j
  rcases j with ((rfl|rfl)|rfl)|rfl
  · exact DataApart.load (frame.subspan 200 4 (by decide))
  · exact DataApart.load (frame.subspan 208 4 (by decide))
  all_goals exact DataApart.quiet

end Timer

end Discv5.ShellReceive.MacOS.ARM64
