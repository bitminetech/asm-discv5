import Proofs.Discv5ShellReceiveMacOSArm64AllocatedStage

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

theorem bitmap_mask_stage {slot : Nat} {off : Address} (i : MaskSite slot off)
    (h : Active c s) (pc : s.pc = sitePC c.base slot) (read : s.mem.canRead (c.sp+off) 4 = true)
    (current : LoadedAt c s l) (area : LoadArea watch c)
    (offset : ∃ i : Nat, off = BitVec.ofNat 64 i ∧ i+4 ≤ 272) :
    let x := s.mem.read32 (c.sp+off)
    ∃ tr t, tr.length = 4 ∧ Segment c.base c.stop s tr t ∧ Active c t ∧
      t.pc = sitePC c.base (slot+4) ∧ StableSet s t ∧ t.readReg32 (.gpr 10) = x >>> 5 ∧
      t.readReg32 (.gpr 12) = maskWord x.toNat ∧ Stage watch c s t l l 4 [] := by
  have fit := i.fit
  let x := s.mem.read32 (c.sp+off)
  let a := put32 s 9 x
  let b := put32 a 10 (x >>> 5)
  let d := put32 b 12 1
  let t := put32 d 12 (maskWord x.toNat)
  have first := h.step pc _ (by omega) i.load
  rw [stack_fd c s _ _ h read] at first
  have ha : Active c a := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have na : a.pc = sitePC c.base (slot+1) := advance pc
  have second := ha.step na _ (by omega) i.index
  have fd : a.readReg32 (.gpr 9) = x := placed_low s 9 x (by decide)
  rw [shift_fd _ _ _ _ fd] at second
  have hb : Active c b := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nb : b.pc = sitePC c.base (slot+2) := advance na
  have third := hb.step nb _ (by omega) i.one
  have hd : Active c d := h.keep ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩ h.live
  have nd : d.pc = sitePC c.base (slot+3) := advance nb
  have last := hd.step nd _ fit i.shift
  rw [shift_bit _ d x fd (placed_low b 12 1 (by decide))] at last
  have f : Frame s t := ⟨rfl,⟨rfl,rfl,rfl⟩,rfl⟩
  refine ⟨_,t,rfl,((first.append second).append third).append last,h.keep f h.live,advance nd,
    ⟨f,rfl,rfl,rfl,rfl⟩,placed_low a 10 _ (by decide),placed_low d 12 _ (by decide),?_⟩
  refine Stage.segment (((first.append second).append third).append last)
    current (current.same f.memory) area ?_
  intro addr m o j
  have frame : Apart addr s.sp 272 := by rw [h.stack];exact (area.data _ m).1
  simp only [List.mem_append,List.mem_singleton] at j
  rcases j with ((rfl|rfl)|rfl)|rfl
  · obtain ⟨pos,rfl,ok⟩ := offset
    exact DataApart.load (frame.subspan pos 4 ok)
  all_goals exact DataApart.quiet

end Timer

end Discv5.ShellReceive.MacOS.ARM64
