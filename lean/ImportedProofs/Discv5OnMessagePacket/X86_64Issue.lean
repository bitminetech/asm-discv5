import ImportedProofs.Discv5OnMessagePacket.X86_64Finish

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)
open RequestDispatch (Chain)
open Crypto.X86_64 (byteView)
open PacketEncode.X86_64 (fixedRegs)


variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}

variable {j : Nat} {m : Arm64.Memory}

theorem complete_create (env : Boundary c i) (hj : j < 32)
    (branch : reference i = .create j)
    (head : Positioned c i (.create j :: (route l initial).send j true)
      (challengeSlot l j).base .create s)
    (prior : Reply.Stable l (byteView initial.mem) m)
    (checked : Survey l i m (byteView s.mem)) :
    Done c i ((route l initial).create j ++ (route l initial).send j true) s (Result c i) := by
  obtain ⟨a,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have current := checked.advance env.valid stable
  have host := env.host.mint a j entered.visit hj call
  obtain ⟨entry,t,ys,path,_,_,safe,record,stamp,counter,back,keep,fx⟩ :=
    ChallengeNew.X86_64.packet_mint env.valid env.arch hj call current.table
      current.source env.udp host
  have seg := create_segment (c := c) (i := i) (j := j) entry path safe
  have ready := Progress.advance entered seg (keep.areas env.valid hj).2.2 fx
  have issued := current.created env.valid hj record stamp counter keep
  have pending : PendingReply l i j true (outgoing i j true) (byteView initial.mem) (byteView t.mem) :=
    ⟨issued.state.initial prior.state,issued.queue,prior.actions.trans issued.unchanged⟩
  apply (launch.append seg).prepend
  exact complete_send env ⟨ready,⟨back.pc,back.live,env.host.platform.image _ ready.visit⟩,
    back.sp,back.ctx,back.retained rfl⟩ pending branch

theorem perform_scan (env : Boundary c i) {pass : Pass} {more : List (Part Access)}
    (head : Positioned c i (.scan pass :: more) 0 pass.port s)
    (data : ChallengeView l i (pass.slots i) (byteView s.mem)) :
    ∃ t, Segment c i [.native ((route l initial).call pass.port),.scan pass] s t ∧
      Progress c i more t ∧ Resume initial.rip l 0 pass.port t ∧
      t.regs.rax = choice l (pass.result i) ∧
      ScanFrame l (byteView s.mem) (byteView t.mem) ∧
      (∀ k < 32, (byteView t.mem).read64 ((challengeSlot l k).base + 64) = pass.sent i k) := by
  obtain ⟨a,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  obtain ⟨entry,t,ys,path,limit,value,back,safe,frame,saves,sent,fx⟩ :=
    call.scan_run (pass := pass) env.valid env.arch (data.stable env.valid (stable.stable env.valid))
      (env.host.scan _ pass entered.visit call)
  have seg := scan_segment (c := c) (i := i) (pass := pass) entry path limit safe
  exact ⟨t,launch.append seg,Progress.advance entered seg saves fx,back,value,
    stable.scan.trans frame,sent⟩

theorem complete_allocate (env : Boundary c i) (hj : j < 32)
    (branch : reference i = .create j) (miss : (probe i).selected = none)
    (hit : (allocate i).selected = some j)
    (head : Positioned c i (.scan .allocate :: ((route l initial).create j ++ (route l initial).send j true)) 0 .allocate s)
    (prior : Reply.Stable l (byteView initial.mem) m)
    (checked : Survey l i m (byteView s.mem)) :
    Done c i ((route l initial).allocate ++ ((route l initial).create j ++ (route l initial).send j true)) s (Result c i) := by
  obtain ⟨t,seg,ready,back,value,frame,sent⟩ :=
    perform_scan env (pass := .allocate) head checked.table
  have ptr : choice l (Pass.allocate.result i) = (challengeSlot l j).base := by
    change choice l (allocate i) = _
    rw [choice,hit]
    rfl
  rw [ptr] at value
  apply seg.prepend
  exact complete_create env hj branch ⟨ready,⟨back.pc,back.live,env.host.platform.image _ ready.visit⟩,
    back.sp,back.ctx,value⟩ prior (checked.next env.valid miss frame sent)

end Discv5.OnMessagePacket.X86_64
