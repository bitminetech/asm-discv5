import Proofs.Discv5ShellReceiveMacOSArm64Ambient
import Proofs.Discv5ShellReceiveMacOSArm64DatagramReplay

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

variable {s t : State} {base stop slide : Address} {tr : List Observation}

theorem wrapper_classified :
    Linked.words.all (fun w => ((decode w).map classified).getD false) = true := by decide +kernel

theorem imports_classified :
    armImages.all (fun i => (importSites i).all
      (fun site => ((decode site.2).map classified).getD false)) = true := by decide +kernel

theorem Segment.ambient (run : Segment base stop s tr t) : Ambient s t := by
  induction run with
  | done => exact .refl _
  | step slot _ _ _ dec _ _ ih =>
    have check := List.all_eq_true.mp wrapper_classified _ (List.getElem_mem slot.isLt)
    rw [dec] at check
    exact (classified_ambient check).trans ih

theorem ImportedExec.ambient {i : Image (BitVec 32)} (run : ImportedExec base slide i s tr t)
    (member : i ∈ armImages) : Ambient s t := by
  induction run with
  | done => exact .refl _
  | step site _ _ dec _ _ ih =>
    have check := List.all_eq_true.mp (List.all_eq_true.mp imports_classified i member) _ site
    dsimp only at check
    rw [dec] at check
    exact (classified_ambient check).trans ih

theorem endpoint_ambient (entry : Discv5.ShellEndpoint.ARM64.Entry .macos s)
    (target : s.pc = LocalCall.endpoint.target base)
    (link : s.readReg64 .lr = LocalCall.endpoint.link base)
    (done : Discv5.ShellEndpoint.ARM64.Completed .macos (LocalCall.endpoint.target base)
      (LocalCall.endpoint.link base) s tr t) : Ambient s t := by
  rw [← target,← link] at done
  let checked := _root_.ARM64.MacOS.discv5_shell_endpoint.equal
  have abi := checked.abi _ _ _ entry done
  have same := checked.effects _ _ _ entry done
  have tls := congrArg State.tpidrEl0 same
  refine ⟨tls,?_,?_⟩
  · intro r _ _
    have vector := congrArg (fun v : State => (v.vregs.read r).truncate 64) same
    exact vector
  · intro r kept
    obtain ⟨_,h0,h9,h10,h11,h12,h13,_⟩ := unspilled_range kept
    simp only [State.readReg64,abi.2.2.2 r h0 h9 h10 h11 h12 h13]

end Discv5.ShellReceive.MacOS.ARM64
