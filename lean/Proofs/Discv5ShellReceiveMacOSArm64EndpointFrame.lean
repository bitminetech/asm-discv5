import Proofs.Discv5ShellReceiveMacOSArm64EndpointPeer

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation)

set_option maxRecDepth 7000
set_option maxHeartbeats 2500000

namespace Endpoint
open Discv5.ShellEndpoint.ARM64

variable {s t : State} {a base stop : Address}
    {xs : List Observation}

structure Elsewhere (s : State) (a : Address) : Prop where
  code : Apart a s.pc 136
  sender : Apart a (input s) 24
  event : Apart a (output s) 32

theorem Elsewhere.entry (away : Elsewhere s a) (e : Entry .macos s) (b : BitVec 8) :
    Entry .macos (patch s a b) := by
  refine ⟨?_,e.running,e.codeValid,e.inputValid,e.outputValid,?_,?_,e.inputApart,e.codeApart,
    e.returnOutside,e.returnAligned,?_,e.stackAligned⟩
  · intro i
    obtain ⟨aligned,exec,raw⟩ := e.imageLoaded i
    have disjoint : Apart a (sitePC s.pc i) 4 := by
      intro j small
      rw [sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
      exact away.code _ (by have := i.isLt; omega)
    obtain ⟨perm,word⟩ := patch_image_word (s := s) b disjoint
    exact ⟨aligned,perm.trans exec,word.trans raw⟩
  · exact (patch_readable s.mem a _ b 24 away.sender).trans e.inputRead
  · change (s.mem.write8 a b).canWrite (output s) 32 = true
    unfold Memory.canWrite
    rw [patch_allPerm]
    exact e.outputWrite
  · change (s.mem.write8 a b).canExec (continuation s) 4 = true
    unfold Memory.canExec
    rw [patch_allPerm]
    exact e.returnExecutable

theorem completed_segment (h : Completed .macos base stop s xs t) :
    Segment .macos base stop s xs t ∧ t.pc = stop := by
  induction h with
  | returned eq => exact ⟨.nil _,eq⟩
  | next live away fetch _ ih => exact ⟨.next live away fetch ih.1,ih.2⟩

theorem Elsewhere.commute (away : Elsewhere s a) (e : Entry .macos s) (b : BitVec 8)
    (h : Completed .macos s.pc (continuation s) s xs t) :
    Completed .macos s.pc (continuation s) (patch s a b) xs (patch t a b) := by
  obtain ⟨run,ret⟩ := completed_segment h
  exact (endpoint_prefix_patch e run away.code away.sender away.event b).finish ret

end Endpoint

end Discv5.ShellReceive.MacOS.ARM64
