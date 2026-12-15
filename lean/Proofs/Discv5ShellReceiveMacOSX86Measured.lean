import Proofs.Discv5ShellReceiveMacOSX86ReplayBound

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

def Measured (s : Cpu) (exports : String → Val) (api : Val)
    (c : ClockReply) (tr : Trace) (t : Cpu) (limit : Nat) :=
  tr.length ≤ limit ∧ ∃ actions, Execution s exports api c tr actions t ∧
    (∀ other v, Execution s exports api c other actions v → ExternalPC s.rip v.rip →
      v = t ∧ other.length = tr.length) ∧
    (∀ prefixTrace used v, Execution s exports api c prefixTrace used v →
      (∃ remaining, actions = used ++ remaining) → prefixTrace.length ≤ limit ∧
      ∃ remaining tail, actions = used ++ remaining ∧ Replay s.rip (continuation s) exports v tail remaining t)

theorem measure (e : EntryLoans s exports)
    (layout : ExportLayout s.rip exports) {limit : Nat} (n : tr.length ≤ limit)
    (run : ∃ actions, Execution s exports api c tr actions t) (last : ExternalPC s.rip t.rip) :
    Measured s exports api c tr t limit := by
  obtain ⟨schedule,path⟩ := run
  refine ⟨n,schedule,path,?_,?_⟩
  · intro other v alternative outside
    have eq := Execution.unique e layout alternative path outside last
    refine ⟨eq.2.2.2,Nat.le_antisymm ?_ ?_⟩
    · exact (Execution.bounded e layout path last alternative ⟨[],(List.append_nil _).symm⟩).1
    · exact (Execution.bounded e layout alternative outside path ⟨[],(List.append_nil _).symm⟩).1
  · intro seen used v part fits
    obtain ⟨k,_,_,suffix,rest,_,inputs,back⟩ := Execution.bounded e layout path last part fits
    exact ⟨Nat.le_trans k n,rest,suffix,inputs,back⟩

namespace Exchange

variable {i : Input}

theorem completed_replay (g : Loans i) (layout : ExportLayout i.s.rip i.exports)
    (outside : ExternalPC i.s.rip (continuation i.s)) (r : Response i c) :
    ∃ tr v event, r.run tr v ∧ r.finish = .returned event ∧ Final i c tr v event ∧
      r.resources ∧ ReturnABI i.s v ∧ Measured i.s i.exports i.api c tr v 228 := by
  obtain ⟨tr,v,event,path,finish,final,res,abi⟩ := completed_abi g r
  exact ⟨tr,v,event,path,finish,final,res,abi,
    measure g.entry.start.entry layout final.bound ((response_journey r path).recorded)
      (by rw [abi.pc]; exact outside)⟩

theorem paused_replay (g : Loans i) (layout : ExportLayout i.s.rip i.exports)
    (p : Pause i c) :
    ∃ tr v, p.path tr v ∧ Measured i.s i.exports i.api c tr v 164 ∧ p.ownership v ∧
      ClockGranted i.s i.api i.rights tr.clock ∧ v.ms = none ∧ p.cleanup v ∧ Ambient i.s v ∧ v.flags.df = false := by
  obtain ⟨tr,v,path,n,grant,live,owner,safe⟩ := paused_abi g p
  obtain ⟨op,pc⟩ := pause_target p path
  exact ⟨tr,v,path,measure g.entry.start.entry layout n
    ((pause_journey p path).recorded) (by rw [pc]; exact layout op),owner,grant,live,safe⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
