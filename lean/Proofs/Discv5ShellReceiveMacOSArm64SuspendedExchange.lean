import Proofs.Discv5ShellReceiveMacOSArm64Interrupted

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer


open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns Event validError received)
open Discv5.ShellReceive.MacOSQueue (Queue Ownership Fresh reserve)
open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult pollCompletion)
open Now (savedBase ReturnedFrame)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}


theorem suspended (g : Grants i) (pause : Pause i samples) :
    ∃ tr v, pause.path tr v ∧ tr.length ≤ 240 ∧ pause.ownership v := by
  cases pause with
  | single mode =>
    obtain ⟨tr,u,v,path,n⟩ := single_prefix g.entry.wait g.buffers mode
    exact ⟨tr,v,⟨u,path⟩,by omega,g.socket⟩
  | singleSocket mode flags ready out ok abi =>
    obtain ⟨tr,v,path,n⟩ :=
      single_receiving g.entry.wait g.buffers g.entry.tls mode flags ready out ok abi
    exact ⟨tr,v,path,by omega,g.socket⟩
  | registration due mode q =>
    obtain ⟨tr,v,path,n,ready,owned,retained,cancel⟩ :=
      registration_prefix g.entry mode q.layout g.frame q.fresh g.socket i.old q.abi.setup q.opened q.valid
    exact ⟨tr,v,path,by omega,⟨owned,⟨retained,ready,by simp [reserve]⟩,
      Lifetime.no_buffer i.old i.owners q.fresh g.socket,cancel⟩⟩
  | pair due mode r =>
    obtain ⟨tr,v,path,n,ready,owned,retained,_,_,cancel⟩ :=
      pair_prefix g.entry mode r.layout g.frame g.buffers g.apart r.fresh g.socket i.old r.abi
        r.opened r.valid r.reg r.result r.receipt
    exact ⟨tr,v,path,by omega,⟨⟨owned,⟨retained,ready,by simp [reserve]⟩,cancel⟩,
      Lifetime.no_buffer i.old i.owners r.fresh g.socket⟩⟩
  | pairSocket due mode r x y ready out =>
    obtain ⟨tr,v,path,n,owned,retained,closed,socket,free⟩ :=
      pair_receiving g.entry mode i.table r.layout g.frame g.buffers g.apart r.fresh g.socket i.old
        r.abi r.opened r.valid r.reg r.result r.receipt r.wait x y ready out
    exact ⟨tr,v,path,by omega,⟨⟨owned,retained,closed,free⟩,socket⟩⟩
  | selected due mode r a =>
    have loans := g.select r a
    obtain ⟨tr,v,path,n,ready,nonnull,owned,retained,cancel⟩ := select_prefix loans mode (r.fallback a)
    exact ⟨tr,v,path,by omega,⟨⟨owned,⟨retained,ready,by simp [reserve]⟩,cancel⟩,nonnull,
      loans.lifetime i.old i.owners a.identity a.available⟩⟩
  | selectedSocket due mode r a timer out =>
    have loans := g.select r a
    obtain ⟨tr,v,path,n,owned,retained,closed,socket,free⟩ :=
      selected_receiving loans a.separate mode (r.fallback a) timer out
    exact ⟨tr,v,path,n,⟨⟨owned,retained,closed,free⟩,socket,
      loans.lifetime i.old i.owners a.identity a.available⟩⟩

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
