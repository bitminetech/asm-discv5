import ImportedProofs.Discv5OnMessagePacket.RISCV64Unlock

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
open Discv5.Bucket.RISCV64 (pushState)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

/-- Run the linked wrapper from its first instruction. The session search
    determines whether an authenticated open is attempted. -/
theorem packet_complete (env : Boundary c i) :
    Done c i ((route linked l initial).parts i) initial (Result c i) := by
  let rest := match session i with
    | none => (route linked l initial).finish (reference i)
    | some k => (route linked l initial).decrypt k ++ (route linked l initial).finish (reference i)
  have loader := env.host.platform
  obtain ⟨path,pc,sp,arg,frame⟩ := begin_packet env.valid env.arch loader.origin
    loader.entry loader.work (fun q h b hb => loader.unique q (.inl h) b (.inl hb))
  have first := native_segment (c := c) (i := i) path (.save (setup loader.entry).2)
  have start : Reached c i ((route linked l initial).parts i) initial := ⟨[],[],rfl,.nil _⟩
  have head : Positioned c i (.session :: .native (route linked l initial).key :: rest) 0 .session
      (pushState p initial (MessageDecrypt.RISCV64.callerAddress linked) 13) :=
    ⟨⟨Reached.advance start first,⟨(saves_inside env.valid).1,fun _ _ => rfl⟩,
       start_fixed loader.entry⟩,pc,sp,arg⟩
  obtain ⟨m,launch,entered,call,same⟩ := head.invoke env.valid env.arch loader
  obtain ⟨text,sep,host⟩ := env.host.session m entered.visit call
  have intact := frame.trans same
  obtain ⟨entry,t,ys,run,limit,value,back,safe,held,save,fx⟩ :=
    call.session_run env.valid sep env.arch env.reply env.peer
      ((intact.stable env.valid).before env.valid env.ingress.outbound) loader.unique host
  have check := session_segment (c := c) (i := i) entry run limit safe
  have ready := Progress.advance entered check save fx
  obtain ⟨jump,next,stay,result⟩ := after_session
    (loader.region _ ready.visit) back.pc
    back.ctx value
  obtain ⟨progress,memory⟩ := ready.localStep jump stay.memory stay.kept
  apply Block.prepend (more := rest)
    (first.append (launch.append (check.append (native_segment jump (.same stay.memory stay.kept)))))
  unfold rest at progress ⊢
  have branch : located l i = 0#64 ↔ session i = none := env.peer.branch env.valid
  cases hit : session i with
  | none =>
    rw [hit] at progress
    rw [if_pos (branch.mpr hit)] at next
    exact complete_probe env (.inl hit) progress next (stay.stack.trans back.sp)
      stay.context (by rw [memory]; exact (intact.trans held).stable env.valid)
  | some k =>
    rw [hit] at progress
    have ne : located l i ≠ 0#64 := fun h => by
      have miss := branch.mp h
      rw [hit] at miss
      contradiction
    rw [if_neg ne] at next
    exact complete_decrypt env hit ⟨progress,next,stay.stack.trans back.sp,stay.context,result⟩
      (by rw [memory]; exact intact.trans held)

end Discv5.OnMessagePacket.RISCV64
