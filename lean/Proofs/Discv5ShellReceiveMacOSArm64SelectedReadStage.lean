import Proofs.Discv5ShellReceiveMacOSArm64SelectCut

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


open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Zero.ARM64 (fill)
variable {p : Address} {x y : BitVec 32} {old : CancelState} {q : Queue}

theorem read_selected_stage (h : Active c s) (pc : s.pc = sitePC c.base 133)
    (slot : s.mem.canRead (c.sp+264) 8 = true) (ptr : s.mem.read64 (c.sp+264) = p)
    (read : s.mem.canRead (c.sp+200) 4 = true) (fd : s.mem.read32 (c.sp+200) = x)
    (word : s.mem.canRead (setAddress p (x.toNat/32)) 4 = true)
    (current : LoadedAt c s l) (area : LoadArea watch c) (heap : BitmapArea watch c p x y) :
    ∃ tr t, tr.length = 4 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      t.pc = sitePC c.base 137 ∧ Frame s t ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.readReg32 (.gpr 9) = x ∧ t.readReg32 (.gpr 12) = readSet s.mem p (x.toNat/32) ∧
      Stage watch c s t l l 4 [] := by
  let a := (s.writeReg64 (.gpr 11) p).advancePC
  let b := put32 a 9 x
  let d := put32 b 10 (x >>> 5)
  let t := put32 d 12 (readSet s.mem p (x.toNat/32))
  let get : Instr := .ldr .W64 .X64 false (.gpr 11) (.Offset .sp 264)
  have effect : (linkedProgram c.base).evalInst get s = a := by
    unfold a
    rw [← ptr,← h.stack]
    exact stackLoad64 c.base s _ _ h.aligned (by rw [h.stack]; exact slot)
  have first := h.step pc get (by decide) (by decide +kernel)
  rw [effect] at first
  have ha : Active c a := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have na : a.pc = sitePC c.base 134 := advance pc
  have second := ha.step na (loadFD 9 200) (by decide) (by decide +kernel)
  rw [stack_fd c a _ _ ha read,show a.mem.read32 (c.sp+200) = x from fd] at second
  have hb : Active c b := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nb : b.pc = sitePC c.base 135 := advance na
  have third := hb.step nb (quotient 10 9) (by decide) (by decide +kernel)
  have value : b.readReg32 (.gpr 9) = x := placed_low a 9 x (by decide)
  rw [shift_fd _ _ _ _ value] at third
  have hd : Active c d := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nd : d.pc = sitePC c.base 136 := advance nb
  have last := hd.step nd (.ldr .W32 .W32 false (.gpr 12) setMode) (by decide) (by decide +kernel)
  have index : d.readReg32 (.gpr 10) = x >>> 5 := placed_low b 10 _ (by decide)
  rw [set_load _ _ (show d.readReg64 (.gpr 11) = p from rfl) index word] at last
  have f : Frame s t := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,t,rfl,((first.append second).append third).append last,h.keep f h.live,advance nd,
    f,rfl,value,placed_low d 12 _ (by decide),?_⟩
  refine Stage.segment (((first.append second).append third).append last)
    current (current.same f.memory) area ?_
  intro addr m o j
  have frame : Apart addr s.sp 272 := by rw [h.stack];exact (area.data _ m).1
  simp only [List.mem_append,List.mem_singleton] at j
  rcases j with ((rfl|rfl)|rfl)|rfl
  · exact DataApart.load (frame.subspan 264 8 (by decide))
  · exact DataApart.load (frame.subspan 200 4 (by decide))
  · exact DataApart.quiet
  · exact DataApart.load (heap.word m (show d.readReg64 (.gpr 11) = p from rfl) index (x_fit x y))

theorem test_selected_stage (h : Active c s) (pc : s.pc = sitePC c.base 137)
    (current : LoadedAt c s l) (area : LoadArea watch c) :
    ∃ tr t, tr.length = 3 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      t.pc = sitePC c.base 147 ∧ Frame s t ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
      t.readReg32 (.gpr 22) =
        (if (s.readReg32 (.gpr 12)).getLsbD ((s.readReg32 (.gpr 9)).toNat % 32) then 1 else 0) ∧ Stage watch c s t l l 3 [] := by
  let a := (linkedProgram c.base).evalInst shiftResult s
  let b := (linkedProgram c.base).evalInst testResult a
  let t := b.setPC (b.pc+32)
  have first := h.step pc shiftResult (by decide) (by decide +kernel)
  have ha : Active c a := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have na : a.pc = sitePC c.base 138 := advance pc
  have second := ha.step na testResult (by decide) (by decide +kernel)
  have hb : Active c b := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nb : b.pc = sitePC c.base 139 := advance na
  have third := hb.step nb (.b 32) (by decide) (by decide +kernel)
  have f : Frame s t := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,t,rfl,(first.append second).append third,h.keep f h.live,?_,f,rfl,
    select_mask_execution c.base s,?_⟩
  · change b.pc+32 = _
    rw [nb];simp [sitePC,BitVec.add_assoc]
  · refine Stage.silent ((first.append second).append third) current area f.memory rfl ?_
    intro o m
    simp only [List.mem_append,List.mem_singleton] at m
    rcases m with (rfl|rfl)|rfl <;> exact ⟨rfl,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
