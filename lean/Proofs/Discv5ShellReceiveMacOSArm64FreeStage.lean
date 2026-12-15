import Proofs.Discv5ShellReceiveMacOSArm64FreeCallStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)


namespace Cleanup

open Timer
open Discv5.Zero.ARM64 (Within)

variable {c : Context} {s t : State} {l : Loader}

theorem clear_pair {stack a : Address} (free : Binding.Clear stack a) :
    Apart a (stack-16) 16 := by
  intro i hi eq
  by_cases small : i < 8
  · exact free.2 ⟨i,small,eq.symm⟩
  apply free.1
  refine ⟨i-8,by omega,?_⟩
  rw [BitVec.add_assoc,show (8 : Address) = BitVec.ofNat 64 8 from rfl,← BitVec.ofNat_add,
    Nat.add_sub_of_le (by omega : 8 ≤ i),eq]

theorem free_run_stage {top : Address} (e : Entry c s) (pc : s.pc = sitePC c.base 226)
    (a : Access c s.mem) (area : Area c) (align : s.spAligned = true)
    (scratch : Scratch c s.mem s.sp) (abi : FreeABI)
    (pos : s.sp = top) (current : LoadedAt (callbackContext c top) s l) (load : LoadArea watch (callbackContext c top))
    (room : NestedArea (callbackContext c top)) (write : NestedWrite (callbackContext c top) s.mem) :
    ∃ tr t, FreeRun c s (s.readReg64 (.gpr 9)) abi tr t ∧ tr.length = 7 ∧ Entry c t ∧
      t.pc = sitePC c.base 230 ∧ Saved s t ∧ t.sp = s.sp ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      t.readReg64 (.gpr 10) = s.readReg64 (.gpr 10) ∧ t.mem = afterFree c s abi ∧ Access c t.mem ∧
      Stage watch (callbackContext c top) s t l (l.nested (callbackContext c top) freeSite.image) 15 [freeCheck (callbackContext c top) (s.readReg64 (.gpr 9)) abi] := by
  obtain ⟨front,n,run,h,site,_,kept,writes,args⟩ := free_args e pc a align scratch
  let r := abi.reply c (freeArgs s).mem
  let v := Timer.next c freeSite (freeArgs s) abi.completion r
  obtain ⟨stub,k,call,post⟩ := Service.invoke freeSite abi.completion r h.image h.outside h.imports
    h.slide site h.live
  have invoke : Invocation c freeSite (freeArgs s) (.common (.release (s.readReg64 (.gpr 9))))
      abi.completion r stub v := ⟨site,call,call.args.trans args,rfl⟩
  have mem : v.mem = afterFree c s abi := post.memory
  have sp : v.sp = s.sp-16 := post.sp
  have aligned : v.spAligned = true := by unfold State.spAligned; rw [sp]; exact free_aligned s align
  obtain ⟨access,first,second,fd,link⟩ := recover_pair a area scratch abi
  rw [← mem] at access first second fd link
  rw [← sp] at first second fd link
  have awake : Entry c v := from_access access e post.active
  obtain ⟨pop,live,dest,save,stack,same,lr,word⟩ := pop_pair awake post.pc aligned first second
  have regs : Saved (freeArgs s) v := post.kept
  obtain ⟨xs,len,safe,lead⟩ := free_lead e pc a align scratch pos current load
  have delta : Changes (Within (top-16) 16) s.mem (freeArgs s).mem := by
    rw [writes,← pos];exact spill_delta ..
  have start : LoadedAt (callbackContext c top) (freeArgs s) l := current.spilled load delta
  have loadedCall : Invocation (callbackContext c top) freeSite (freeArgs s)
      (.common (.release (s.readReg64 (.gpr 9)))) abi.completion r stub v :=
    ⟨invoke.start,invoke.run,invoke.args,invoke.finish⟩
  have grant := free_call_stage (free := abi) loadedCall (callback_entry_at h top) (show (freeArgs s).sp = top-16 from
    congrArg (fun x : Address => x-16) pos) (free_aligned s align) start load room (write.keep delta)
  have endRun := LinkedRun.changes pop.block (edits := (l.nested (callbackContext c top) freeSite.image).writes) (by
    intro w m o ho
    obtain rfl := List.mem_singleton.mp ho
    change Independent w.1 ⟨v.pc,some (v.sp,16),none⟩
    rw [show v.pc = sitePC c.base 229 from post.pc,sp,pos]
    refine ⟨load.code _ (grant.loaded.support w m) ⟨229,by decide⟩,?_,by simp⟩
    intro p n eq
    cases eq
    exact clear_pair (load.nested_clear l freeSite.member
      (fun lazy => ((current.table _ freeSite.member).mapping lazy).lazySlot) w m))
  refine ⟨_,_,⟨front,stub,v,rfl,run,invoke,pop⟩,by simp [k,n],live,dest,(kept.trans regs).trans save,
    ?_,lr.trans link,word.trans fd,same.trans mem,by rw [same];exact access,?_⟩
  · rw [stack,sp,BitVec.sub_add_cancel]
  obtain ⟨ys,es,bound,steps⟩ := grant.path
  refine ⟨rfl,grant.loaded.same same,_,_,?_,.join (.block lead safe) (.join steps (.block endRun ?_))⟩
  · simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  intro o ho d hd
  obtain rfl := List.mem_singleton.mp ho
  change Independent d ⟨v.pc,some (v.sp,16),none⟩
  rw [show v.pc = sitePC c.base 229 from post.pc,sp,pos]
  refine ⟨load.guardCode _ hd ⟨229,by decide⟩,?_,by simp⟩
  intro p n eq
  cases eq
  exact (load.routes.ordinary _ hd _ freeSite.member).parcel

end Cleanup

end Discv5.ShellReceive.MacOS.ARM64
