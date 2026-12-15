import Proofs.Discv5ShellReceiveMacOSX86Attach

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Fresh reserve)
variable {req : ReceiveRequest} {rights : Clock.Rights} {due : Nat} {table : DescriptorTable}
    {q : Queue} {r : QueueOutput} {reg : Registration c.value.toNat due}
    {poll : PairPollResult due c.value.toNat}

def Loader.polled (l : Loader) (s : Cpu) (exports : String → Val) :=
  ((l.setup s exports).advance s exports Site.arm.image).advance s exports Site.pair.image

def pollChecks (s : Cpu) (p : ProcessView) (old : CancelState) (q : Queue)
    (abi : PollABI) (r : QueueOutput) {origin due : Nat} {reg : Registration origin due}
    (result : RegisterOutput reg) {poll : PairPollResult due origin} (out : PairOutput poll) :=
  setupChecks s p old abi.timer.setup r ++
    [registerCheck s p q result abi.timer.register,pairCheck s p out abi.wait]

theorem poll_stage (e : Entry s exports p api rights req) (t : Targets s)
    (d : Decision s exports c u) (mode : waitPlan s c = .timer due)
    (old : CancelState) (abi : PollABI) (opened : r.opened q) (loc : Location s p q)
    (fresh : Fresh table q) (owner : Owns table req.socket)
    (result : RegisterOutput reg) (ok : reg.copyout = some (registrationReceipt 0))
    (out : PairOutput poll) (current : LoadedAt s u exports l) (area : LoadArea watch s p)
    (handler : HandlerArea watch s p) (socket : SocketArea watch s) :
    ∃ v, Held s p old q 0 v.mem ∧ Armed old table q due ∧ Owns (reserve table q) req.socket ∧
      reg.timer.Due due ∧ reg.timer.ActivationValid c.value.toNat ∧
      PairRoute s exports p v poll ∧ v.regs.r13 = 0 ∧
      Stage watch s exports u v l (l.polled s exports) 95 (pollChecks s p old q abi r result out) ∧
      ∃ w x y, w.regs.r15.toNat = due ∧ Held s p old q 0 w.mem ∧
        x.mem = registerMemory s p (pushed s 304 (registerInput s w)) reg ∧
        v.mem = pairMemory s p (pushed s 383 (pairRecord s x.mem)) poll ∧
        PairRun s x exports p q abi.wait out y v := by
  obtain ⟨_,_,_,w,_,_,_,ready,tick,held,first⟩ :=
    setup_stage e.layout d mode e.failed old abi.timer.setup opened loc current area handler
  obtain ⟨_,_,_,x,_,_,_,kept,zero,dest,mem,second⟩ :=
    registration_stage e.layout t ready held result abi.timer.register first.loaded area
  obtain ⟨site,clean⟩ := installed_timer dest ok
  obtain ⟨y,v,body,_,keep,route,err,after,last⟩ :=
    pair_stage e.layout t site kept zero clean abi.wait out second.loaded area socket
  obtain ⟨time,valid⟩ := Registration.active_or_enqueued ok
  exact ⟨v,keep,⟨owns_queue old fresh,.arm ..⟩,
    MacOSQueue.reserve_preserves_socket table q req.socket fresh owner,time,valid,route,err,
    (first.append second).append last,w,x,y,tick,held,mem,after,body⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
