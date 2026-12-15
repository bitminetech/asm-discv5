import Proofs.Discv5ShellReceiveMacOSX86PairIdle
import Proofs.Discv5ShellReceiveMacOSX86ReceiveCancel

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


open Discv5.ShellReceive (Event)
variable {event : Event}


def AtPair (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val) (c : ClockReply)
    (old : CancelState) (abi : TimerABI) (r : QueueOutput) (q : Queue) (result : RegisterOutput reg)
    (tr : Trace) (v : Cpu) :=
  ∃ front mid tail x y z, tr.timed = front ++ mid ++ tail ∧
    RegistrationRun s exports p api c old abi r q result {tr with timed := front} x y ∧
    PairSetup s y q mid z ∧ Call s exports Site.pair z (pairArgs s) tail v

theorem pair_prefix (e : Entry s exports process api rights req) (t : Targets s)
    (mode : waitPlan s c = .timer due) (old : CancelState) (abi : TimerABI) (opened : r.opened q)
    (loc : Location s process q) {table : DescriptorTable} (fresh : Fresh table q)
    (owner : Owns table req.socket) {reg : Registration c.value.toNat due}
    (result : RegisterOutput reg) (ok : reg.copyout = some (registrationReceipt 0)) :
    ∃ tr v, AtPair s exports process api c old abi r q result tr v ∧ tr.length ≤ 84 ∧
      ClockGranted s api rights tr.clock ∧ Held s process old q 0 v.mem ∧
      PairInput s q v.mem ∧ Armed old table q due ∧ Owns (reserve table q) req.socket ∧
      reg.timer.Due due ∧ reg.timer.ActivationValid c.value.toNat ∧
      (old = .enabled → Ownership old ⟨.armed q due,reserve table q,old,q.handler⟩
        ⟨.cancelled,table,.enabled,q.previousHandler⟩) := by
  obtain ⟨start,x,y,run,n,grant,_,held,owns,kept,_,dest,_⟩ :=
    registration e t mode old abi opened loc fresh owner result
  obtain ⟨site,_⟩ := installed_timer dest ok
  obtain ⟨mid,z,body,k,point,keep,_,_,_,arg⟩ := pair_setup e.layout site held
  have call := enter point e.layout Site.pair _ arg
  have steps : (path Site.pair z).length = 2 := rfl
  obtain ⟨time,valid⟩ := Registration.active_or_enqueued ok
  refine ⟨{start with timed := start.timed ++ mid ++ path Site.pair z},_,
    ⟨start.timed,mid,_,x,y,z,rfl,run,body,call⟩,?_,grant,?_,?_,⟨owns,.arm ..⟩,
    kept,time,valid,fun enabled => Lifetime.cancel_armed due enabled fresh⟩
  · simp only [Trace.length,List.length_append] at *;omega
  · rw [call.memory]; exact keep.keep ((QueueFrame.refl _ _ _).push e.layout 383)
  · rw [call.memory];exact body.2

end Timer

end Discv5.ShellReceive.MacOS.X86_64
