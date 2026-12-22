import ImportedProofs.Discv5OnMessagePacket.RISCV64Issue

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

theorem probe_to (env : Boundary c i) {more : List (Part Access)}
    (start : Progress c i ((route linked l initial).probe ++ more) s)
    (pc : s.regs.get? .PC = some (sitePC (MessageDecrypt.RISCV64.callerAddress linked) (entrySite .probe)))
    (ptr : s.regs.get? .x2 = some (resumeSP l)) (ctx : Context l.scratch.base s)
    (prior : Reply.Stable l (ramView p initial) (ramView p s)) :
    ∃ t, Segment c i (route linked l initial).probe s t ∧ Progress c i more t ∧
      t.regs.get? .PC = some (sitePC (MessageDecrypt.RISCV64.callerAddress linked) (if choice l (probe i) = 0 then entrySite .allocate else entrySite .send)) ∧
      t.regs.get? .x2 = some (resumeSP l) ∧ Context l.scratch.base t ∧
      t.regs.get? .x19 = some (choice l (probe i)) ∧ Survey l i (ramView p s) (ramView p t) := by
  have data := env.ingress.advance env.valid prior
  have queue := (queue_data env.valid env.capacity env.used data.outbound.queue).1
  obtain ⟨m,path,ready,back,value,frame,sent⟩ :=
    perform_scan (more := .native (route linked l initial).slot :: more) env (pass := .probe)
      ⟨start,pc,ptr,ctx⟩ data.scan
  have checked := survey env.valid data queue frame sent
  have host := env.host.platform
  obtain ⟨jump,next,stay,saved⟩ := after_probe
    (host.region _ ready.visit) back.pc back.ctx value
  obtain ⟨progress,memory⟩ :=
    ready.localStep jump stay.memory stay.kept
  refine ⟨_,path.append (native_segment jump (.same stay.memory stay.kept)),progress,next,stay.stack.trans back.sp,
    stay.context,saved,?_⟩
  rw [memory]
  exact checked

theorem complete_probe (env : Boundary c i) (failed : NoKey i)
    (start : Progress c i ((route linked l initial).finish (reference i)) s)
    (pc : s.regs.get? .PC = some (sitePC (MessageDecrypt.RISCV64.callerAddress linked) (entrySite .probe)))
    (ptr : s.regs.get? .x2 = some (resumeSP l)) (ctx : Context l.scratch.base s)
    (prior : Reply.Stable l (ramView p initial) (ramView p s)) :
    Done c i ((route linked l initial).finish (reference i)) s (Result c i) := by
  have fallbackEq := fallback (Classical.choice env.decoded) failed
  cases selected : (probe i).selected with
  | none =>
    obtain ⟨j,hit,eq,hj,_⟩ := create_path selected
    have branch := fallbackEq.trans eq
    rw [branch,Route.finish] at start ⊢
    obtain ⟨t,path,ready,next,sp,context,_,checked⟩ := probe_to env start pc ptr ctx prior
    rw [if_pos ((choice_zero env.valid).2 selected)] at next
    exact path.prepend (complete_allocate env hj branch selected hit
      ⟨ready,next,sp,context⟩ prior checked)
  | some j =>
    have branch := fallbackEq.trans (reuse_path selected).1
    rw [branch,Route.finish] at start ⊢
    obtain ⟨t,path,ready,next,sp,context,saved,checked⟩ := probe_to env start pc ptr ctx prior
    have nz : choice l (probe i) ≠ 0 := fun h => by
      have no := (choice_zero env.valid).1 h
      rw [selected] at no
      contradiction
    rw [if_neg nz] at next
    rw [choice,selected] at saved
    have pending := checked.pending env.valid (env.ingress.advance env.valid prior).pending selected
    apply path.prepend
    exact complete_send (issue := false) env ⟨ready,next,sp,context,saved⟩
      ⟨pending.state.initial prior.state,pending.queue,prior.actions.trans pending.unchanged⟩ branch

end Discv5.OnMessagePacket.RISCV64
