import Proofs.Discv5ShellReceiveMacOSX86Interrupted

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError Event received)
open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState Ownership Fresh reserve)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer.Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

/-- A blocked system call leaves a live machine state at the actual import.
The queue and optional descriptor set remain protected until cleanup. -/
theorem suspended (g : Loans i) (pause : Pause i c) :
    ∃ tr v, pause.path tr v ∧ tr.length ≤ 164 ∧ ClockGranted i.s i.api i.rights tr.clock ∧
      v.ms = none ∧ pause.ownership v := by
  cases pause with
  | single mode =>
    obtain ⟨tr,w,run,n,grant,_,live⟩ := single_wait g mode
    exact ⟨tr,pollAt i.exports w,⟨w,run,rfl⟩,by omega,grant,live,g.socket⟩
  | singleSocket mode flags ready out ok abi =>
    obtain ⟨tr,v,path,n,grant,live⟩ := single_receiving g mode flags ready out ok abi
    exact ⟨tr,v,path,by omega,grant,live,g.socket⟩
  | registration due mode q abi =>
    obtain ⟨tr,v,path,n,grant,live,held,owns,retained⟩ := registration_prefix g mode q abi
    exact ⟨tr,v,path,by omega,grant,live,owns,⟨retained,held,by simp [reserve]⟩,
      Lifetime.no_buffer i.old i.owners q.fresh g.socket,
      fun enabled => Lifetime.cancel_before_arm enabled q.fresh⟩
  | pair due mode r =>
    obtain ⟨tr,v,path,n,grant,held,_,armed,retained,d,valid,cancel⟩ :=
      pair_prefix g.entry g.targets mode i.old r.abi.poll.timer r.valid r.loc r.fresh
        g.socket r.result r.ok
    have live : v.ms = none := by
      obtain ⟨_,_,_,_,_,_,_,_,_,call⟩ := path
      exact call.live
    exact ⟨tr,v,path,by omega,grant,live,⟨⟨armed,d,valid⟩,⟨retained,held,by simp [reserve]⟩,cancel⟩,
      Lifetime.no_buffer i.old i.owners r.fresh g.socket⟩
  | pairSocket due mode r x y ready out =>
    obtain ⟨tr,v,path,n,grant,live,armed,_,d,valid,closed,socket⟩ :=
      pair_suspended g.entry g.targets g.set.toCleanupTargets mode i.old r.abi r.valid r.loc r.fresh
        g.socket r.result r.ok out
    exact ⟨tr,v,path,by omega,grant,live,⟨armed,d,valid⟩,closed,socket⟩
  | selected due mode r a =>
    obtain ⟨tr,v,path,n,grant,ready,armed,d,valid⟩ :=
      select_prefix (r.loans g) mode r.fallback a.space a.abi.enable
    have live : v.ms = none := by
      obtain ⟨_,_,_,_,_,_,_,_,call⟩ := path
      exact call.live
    have retained := MacOSQueue.reserve_preserves_socket _ _ _ r.fresh g.socket
    exact ⟨tr,v,path,by omega,grant,live,
      ⟨⟨armed,d,valid⟩,⟨retained,ready.queue,by simp [reserve]⟩,
        fun enabled => Lifetime.cancel_armed due enabled r.fresh⟩,
      a.space.nonnull,a.lifetime i.old (r.loans g)⟩
  | selectedSocket due mode r a timer out =>
    obtain ⟨tr,v,path,n,grant,live,armed,d,valid,closed⟩ :=
      selected_suspended (r.loans g) mode r.fallback a out
    exact ⟨tr,v,path,n,grant,live,⟨armed,d,valid⟩,closed,g.socket⟩

end Timer.Exchange

end Discv5.ShellReceive.MacOS.X86_64
