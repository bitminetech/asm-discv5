import Proofs.Discv5ShellReceiveMacOSX86PairReceiving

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

open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellReceive (received)
variable {g : Grants} {table : DescriptorTable}


theorem receive_datagram (e : Entry s exports process api rights req) (h : At s exports u 741)
    (layout : Sender.Layout s g) (receive lookup : NativeVolatile)
    (reply : NativeReceive req) (copy : NativeCopy reply) :
    ∃ tr v, DatagramReplay s u exports process receive lookup reply tr v ∧ tr.length ≤ 73 ∧
      Restored s v ∧ EventImage s v (received .macos req reply.reply) := by
  have grants := (h.toContext.receive_loans e.start.setup.receive).2
  have rights := sender_grants h.toContext h.site e.start.setup.receive e.start.layout layout receive reply copy
  exact datagram_replay (datagram_entry e h) grants receive lookup reply rights.native g rights.child

def PairDatagram (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val) (c : ClockReply)
    (old : CancelState) (abi : ExitABI) (r : QueueOutput) (q : Queue) (result : RegisterOutput reg)
    (out : PairOutput poll) (receive : NativeVolatile) (reply : NativeReceive req) (tr : Trace) (v : Cpu) :=
  ∃ front tail w, tr.timed = front ++ tail ∧
    PairReceiving s exports p api c old abi r q result out {tr with timed := front} w ∧
    DatagramReplay s w exports p receive abi.lookup reply tail v

theorem pair_datagram (e : Entry s exports process api rights req) (t : Targets s)
    (back : CleanupTargets s) (mode : waitPlan s c = .timer due) (old : CancelState) (abi : ExitABI)
    (opened : r.opened q) (loc : Location s process q) (fresh : Fresh table q)
    (owner : Owns table req.socket) {reg : Registration c.value.toNat due}
    (result : RegisterOutput reg) (ok : reg.copyout = some (registrationReceipt 0))
    {nonzero : socket ≠ 0}
    (out : PairOutput (PairPollResult.socket (due := due) (origin := c.value.toNat) socket flags nonzero))
    (layout : Sender.Layout s g) (receive : NativeVolatile) (reply : NativeReceive req)
    (copy : NativeCopy reply) :
    ∃ tr v, PairDatagram s exports process api c old abi r q result out receive reply tr v ∧
      tr.length ≤ 185 ∧ ClockGranted s api rights tr.clock ∧ Restored s v ∧
      EventImage s v (received .macos req reply.reply) ∧
      Completion req (waitPlan s c) c.value.toNat (received .macos req reply.reply) ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧ reg.timer.Due due ∧
      reg.timer.ActivationValid c.value.toNat ∧ Disarmed old table q due ∧ Owns table req.socket := by
  obtain ⟨start,w,run,n,grant,site,_,owns,kept,time,valid,last,retained⟩ :=
    pair_receiving e t back mode old abi opened loc fresh owner result ok out
  obtain ⟨tail,v,body,k,restored,image⟩ := receive_datagram e site layout receive abi.lookup reply copy
  have ready : UInt16.ofBitVec socket ≠ 0 := fun zero => nonzero (congrArg UInt16.toBitVec zero)
  refine ⟨{start with timed := start.timed ++ tail},v,⟨start.timed,tail,w,rfl,run,body⟩,?_,
    grant,restored,image,.socket _ ready _ reply.accepted,owns,kept,time,valid,last,retained⟩
  simp only [Trace.length,List.length_append] at *
  omega

def PairSuspended (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val) (c : ClockReply)
    (old : CancelState) (abi : ExitABI) (r : QueueOutput) (q : Queue) (result : RegisterOutput reg)
    (out : PairOutput poll) (req : ReceiveRequest) (tr : Trace) (v : Cpu) :=
  ∃ front tail w, tr.timed = front ++ tail ∧
    PairReceiving s exports p api c old abi r q result out {tr with timed := front} w ∧
    ReceivePrefix s w exports req tail v

theorem pair_suspended (e : Entry s exports process api rights req) (t : Targets s)
    (back : CleanupTargets s) (mode : waitPlan s c = .timer due) (old : CancelState) (abi : ExitABI)
    (opened : r.opened q) (loc : Location s process q) (fresh : Fresh table q)
    (owner : Owns table req.socket) {reg : Registration c.value.toNat due}
    (result : RegisterOutput reg) (ok : reg.copyout = some (registrationReceipt 0))
    {nonzero : socket ≠ 0}
    (out : PairOutput (PairPollResult.socket (due := due) (origin := c.value.toNat) socket flags nonzero)) :
    ∃ tr v, PairSuspended s exports process api c old abi r q result out req tr v ∧
      tr.length ≤ 121 ∧ ClockGranted s api rights tr.clock ∧ v.ms = none ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧ reg.timer.Due due ∧
      reg.timer.ActivationValid c.value.toNat ∧ Disarmed old table q due ∧ Owns table req.socket := by
  obtain ⟨start,w,run,n,grant,site,_,owns,kept,time,valid,last,retained⟩ :=
    pair_receiving e t back mode old abi opened loc fresh owner result ok out
  obtain ⟨tail,v,body,k,live⟩ := receive_prefix (datagram_entry e site)
  refine ⟨{start with timed := start.timed ++ tail},v,⟨start.timed,tail,w,rfl,run,body⟩,?_,
    grant,live,owns,kept,time,valid,last,retained⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.X86_64
