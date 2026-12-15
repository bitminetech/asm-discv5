import Proofs.Discv5ShellReceiveMacOSArm64FreeSave

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOS.Imports (armImages Image)

namespace Cleanup

variable {c : Timer.Context} {s t u : State}

open Timer (Access Area Invocation)
open Discv5.Bucket.ARM64 (read64_write64)

open Discv5.ENREndpoint.ARM64 (canRead_slice)

/-- The result register of the void call is unconstrained. A changed errno
is harmless because the caller keeps its event code in a saved register. -/
structure FreeABI where
  completion : ABICompletion
  value : Address
  errno : BitVec 32

def FreeABI.reply (abi : FreeABI) (c : Timer.Context) (m : Memory) : ServiceReturn :=
  ⟨abi.value,m.write32 c.process.errnoAddress abi.errno⟩

def afterFree (c : Timer.Context) (s : State) (abi : FreeABI) :=
  (spills s.mem s.sp (s.readReg64 (.gpr 10)) (s.readReg64 .lr)).write32 c.process.errnoAddress abi.errno

theorem recover_pair (a : Access c s.mem) (area : Area c) (scratch : Scratch c s.mem s.sp)
    (abi : FreeABI) :
    let m := afterFree c s abi
    Access c m ∧ m.canRead (s.sp-16) 8 = true ∧ m.canRead (s.sp-16+8) 8 = true ∧
      m.read64 (s.sp-16) = s.readReg64 (.gpr 10) ∧ m.read64 (s.sp-16+8) = s.readReg64 .lr := by
  let fd := s.readReg64 (.gpr 10)
  let link := s.readReg64 .lr
  have access := spill_access a scratch fd link
  have slots := (spill_delta s.mem s.sp fd link).readable _ _ scratch.read
  have read := readable_word slots c.process.errnoAddress abi.errno
  have first := canRead_slice _ _ 0 8 16 (by decide) read
  obtain ⟨left,right⟩ := spilled s.mem s.sp fd link
  refine ⟨access.word abi.errno area.errno,by simpa using first,canRead_slice _ _ 8 8 16 (by decide) read,
    Eq.trans (same_word ?_) left,Eq.trans (same_word ?_) right⟩
  · exact fun i hi => word_outside _ _ (scratch.tls i (by omega))
  · intro i hi
    have free := scratch.tls (8+i) (by omega)
    rw [BitVec.ofNat_add] at free
    rw [BitVec.add_assoc]
    exact word_outside _ _ free

def FreeRun (c : Timer.Context) (s : State) (p : Address) (abi : FreeABI)
    (trace : List Observation) (t : State) :=
  ∃ setup stub v, trace = setup ++ [observe (invocationInstruction freeSite.image) (freeArgs s)] ++
    stub ++ [observe callbackRestore v] ∧ Segment c.base c.stop s setup (freeArgs s) ∧
    Invocation c freeSite (freeArgs s) (.common (.release p)) abi.completion
      (abi.reply c (freeArgs s).mem) stub v ∧ Segment c.base c.stop v [observe callbackRestore v] t

theorem free_run (e : Entry c s) (pc : s.pc = sitePC c.base 226)
    (a : Access c s.mem) (area : Area c) (align : s.spAligned = true)
    (scratch : Scratch c s.mem s.sp) (abi : FreeABI) :
    ∃ tr t, FreeRun c s (s.readReg64 (.gpr 9)) abi tr t ∧ tr.length = 7 ∧ Entry c t ∧
      t.pc = sitePC c.base 230 ∧ Saved s t ∧ t.sp = s.sp ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      t.readReg64 (.gpr 10) = s.readReg64 (.gpr 10) ∧ t.mem = afterFree c s abi ∧ Access c t.mem := by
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
  refine ⟨_,_,⟨front,stub,v,rfl,run,invoke,pop⟩,by simp [k,n],live,dest,(kept.trans regs).trans save,
    ?_,lr.trans link,word.trans fd,same.trans mem,by rw [same];exact access⟩
  rw [stack,sp,BitVec.sub_add_cancel]

end Cleanup

end Discv5.ShellReceive.MacOS.ARM64
