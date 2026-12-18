import ImportedProofs.Discv5OnMessagePacket.RISCV64Finish

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)
open RequestDispatch (Chain)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)
open PacketEncode.RISCV64 (ramView)
open PacketEncode.RISCV64 (fixedRegs)


variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

variable {j : Nat} {m : Arm64.Memory}

theorem complete_create (env : Boundary c i) (hj : j < 32)
    (branch : reference i = .create j)
    (head : Positioned c i (.create j :: (route linked l initial).send j true)
      (challengeSlot l j).base .create s)
    (prior : Reply.Stable l (ramView p initial) m)
    (checked : Survey l i m (ramView p s)) :
    Done c i ((route linked l initial).create j ++ (route linked l initial).send j true) s (Result c i) := by
  obtain ⟨a,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  have current := checked.advance env.valid stable
  obtain ⟨proj,seen,host⟩ := env.host.mint a j entered.visit hj call
  obtain ⟨entry,t,ys,path,limit,_,_,_,_,safe,record,stamp,counter,back,keep,fx⟩ :=
    ChallengeNew.RISCV64.packet_mint env.valid env.arch hj call current.table
      proj seen current.source env.udp host
  have seg := create_segment (c := c) (i := i) (j := j) entry path limit safe
  have ready := Progress.advance entered seg (keep.areas env.valid hj).2.2 fx
  have issued := current.created env.valid hj record stamp counter keep
  have pending : PendingReply l i j true (outgoing i j true) (ramView p initial) (ramView p t) :=
    ⟨issued.state.initial prior.state,issued.queue,prior.actions.trans issued.unchanged⟩
  apply (launch.append seg).prepend
  exact complete_send env ⟨ready,back.pc,
    back.sp,back.ctx,back.retained rfl⟩ pending branch

theorem perform_scan (env : Boundary c i) {pass : Pass} {more : List (Part Access)}
    (head : Positioned c i (.scan pass :: more) 0 pass.port s)
    (data : ChallengeView l i (pass.slots i) (ramView p s)) :
    ∃ t, Segment c i [.native ((route linked l initial).call pass.port),.scan pass] s t ∧
      Progress c i more t ∧ Resume (MessageDecrypt.RISCV64.callerAddress linked) l 0 pass.port t ∧
      t.regs.get? .x10 = some (choice l (pass.result i)) ∧
      ScanFrame l (ramView p s) (ramView p t) ∧
      (∀ k < 32, (ramView p t).read64 ((challengeSlot l k).base + 64) = pass.sent i k) := by
  obtain ⟨a,launch,entered,call,stable⟩ := head.invoke env.valid env.arch env.host.platform
  obtain ⟨entry,t,ys,path,limit,value,back,safe,frame,saves,sent,fx⟩ :=
    call.scan_run (pass := pass) env.valid env.arch (data.stable env.valid (stable.stable env.valid))
      env.host.platform.unique (env.host.scan _ pass entered.visit call)
  have seg := scan_segment (c := c) (i := i) (pass := pass) entry path limit safe
  exact ⟨t,launch.append seg,Progress.advance entered seg saves fx,back,value,
    stable.scan.trans frame,sent⟩

theorem complete_allocate (env : Boundary c i) (hj : j < 32)
    (branch : reference i = .create j) (miss : (probe i).selected = none)
    (hit : (allocate i).selected = some j)
    (head : Positioned c i (.scan .allocate :: ((route linked l initial).create j ++ (route linked l initial).send j true)) 0 .allocate s)
    (prior : Reply.Stable l (ramView p initial) m)
    (checked : Survey l i m (ramView p s)) :
    Done c i ((route linked l initial).allocate ++ ((route linked l initial).create j ++ (route linked l initial).send j true)) s (Result c i) := by
  obtain ⟨t,seg,ready,back,value,frame,sent⟩ :=
    perform_scan env (pass := .allocate) head checked.table
  have ptr : choice l (Pass.allocate.result i) = (challengeSlot l j).base := by
    change choice l (allocate i) = _
    rw [choice,hit]
    rfl
  rw [ptr] at value
  apply seg.prepend
  exact complete_create env hj branch ⟨ready,back.pc,
    back.sp,back.ctx,value⟩ prior (checked.next env.valid miss frame sent)

end Discv5.OnMessagePacket.RISCV64
