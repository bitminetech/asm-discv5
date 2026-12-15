import Proofs.Discv5ShellReceiveMacOSX86Opening
import Proofs.Discv5ShellReceiveMacOSX86Measured

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

namespace Timer

variable {tr more : Trace}

namespace Exchange

variable {i : Input}


def Inspected (i : Input) (c : ClockReply) (tr : Trace) (t : Cpu) (limit : Nat) :=
  Measured i.s i.exports i.api c tr t limit ∧
    ∀ actions, Execution i.s i.exports i.api c tr actions t →
      Opening i.s i.exports i.api c tr actions t

theorem inspect (g : Loans i) (layout : ExportLayout i.s.rip i.exports)
    {limit : Nat} (m : Measured i.s i.exports i.api c tr t limit)
    (last : ExternalPC i.s.rip t.rip) : Inspected i c tr t limit :=
  ⟨m,fun _ h => h.opening g.entry layout last⟩

theorem completed_opening (g : Loans i) (layout : ExportLayout i.s.rip i.exports)
    (outside : ExternalPC i.s.rip (continuation i.s)) (r : Response i c) :
    ∃ tr v event, r.run tr v ∧ r.finish = .returned event ∧ Final i c tr v event ∧
      r.resources ∧ ReturnABI i.s v ∧ Inspected i c tr v 228 := by
  obtain ⟨tr,v,event,path,finish,final,res,abi,m⟩ := completed_replay g layout outside r
  exact ⟨tr,v,event,path,finish,final,res,abi,inspect g layout m (by rw [abi.pc]; exact outside)⟩

theorem paused_opening (g : Loans i) (layout : ExportLayout i.s.rip i.exports)
    (p : Pause i c) :
    ∃ tr v, p.path tr v ∧ Inspected i c tr v 164 ∧ p.ownership v ∧
      ClockGranted i.s i.api i.rights tr.clock ∧ v.ms = none ∧ p.cleanup v ∧ Ambient i.s v ∧ v.flags.df = false := by
  obtain ⟨tr,v,path,m,rest⟩ := paused_replay g layout p
  obtain ⟨op,pc⟩ := pause_target p path
  exact ⟨tr,v,path,inspect g layout m (by rw [pc]; exact layout op),rest⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
