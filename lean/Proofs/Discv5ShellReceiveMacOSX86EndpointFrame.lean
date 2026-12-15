import Proofs.Discv5ShellReceiveMacOSX86EndpointPeer

namespace Discv5.ShellReceive.MacOS.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.ShellSend.X86_64.Linux (patch_outside patch_readN)

set_option maxRecDepth 7000
set_option maxHeartbeats 2500000

namespace Endpoint
open Discv5.ShellEndpoint.X86_64

variable {s t : Cpu} {a base stop : Val} {g : Discv5.Zero.X86_64.Grants}
    {xs : List Access}

structure Elsewhere (s : Cpu) (a : Val) : Prop where
  text : ¬ (code .macos s).Contains a
  sender : ¬ (inputRegion s).Contains a
  event : ¬ (outputRegion s).Contains a
  link : ¬ (returnSlot s).Contains a

theorem Elsewhere.link_same (away : Elsewhere s a) (e : Entry .macos g s) (b : BitVec 8) :
    continuation (patch s a b) = continuation s := by
  apply patch_readN
  intro j small eq
  exact away.link (eq.symm ▸ Discv5.ENREndpoint.X86_64.region_offset _ e.stackValid j small)

theorem Elsewhere.entry (away : Elsewhere s a) (e : Entry .macos g s) (b : BitVec 8) :
    Entry .macos g (patch s a b) := by
  have link := away.link_same e b
  refine ⟨?_,e.running,e.codeValid,e.inputValid,e.outputValid,e.stackValid,e.stackAligned,
    e.resumedSPCanonical,e.codeGrant,e.readGrant,e.writeGrant,e.codeApart,e.inputApart,e.stackApart,
    ?_,?_,?_⟩
  · change memoryImage .macos s.rip (patch s a b).mem = _
    refine Eq.trans ?_ e.image
    unfold memoryImage
    apply List.map_congr_left
    intro j member
    apply congrArg UInt8.ofBitVec
    apply patch_outside
    intro eq
    exact away.text (eq ▸ Discv5.ENREndpoint.X86_64.region_offset _ e.codeValid j
      (List.mem_range.mp member))
  · rw [link]; exact e.returnOutside
  · rw [link]; exact e.returnCanonical
  · rw [link]; exact e.returnExec

theorem completed_segment (h : Completed .macos base stop s xs t) :
    Segment .macos base stop s xs t ∧ t.rip = stop := by
  induction h with
  | returned eq => exact ⟨.nil _,eq⟩
  | next live away fetch _ ih => exact ⟨.next live away fetch ih.1,ih.2⟩

theorem Elsewhere.commute (away : Elsewhere s a) (e : Entry .macos g s) (b : BitVec 8)
    (h : Completed .macos s.rip (continuation s) s xs t) :
    Completed .macos s.rip (continuation s) (patch s a b) xs (patch t a b) := by
  obtain ⟨run,ret⟩ := completed_segment h
  exact (prefix_patch e a b away.text away.sender away.event away.link run).finish ret

end Endpoint

end Discv5.ShellReceive.MacOS.X86_64
