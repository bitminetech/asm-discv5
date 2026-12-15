import Proofs.Discv5ShellReceiveMacOSArm64BindingPeer
import Proofs.Discv5ShellReceiveMacOSArm64Replay

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellEndpoint.ARM64 (continuation)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Binding

variable {slide binder api : Address} {i : Image (BitVec 32)} {s t : State}

/-- The reply carries its own post-call memory. This comparison therefore
keeps the loader's updated import slot and any native copyout explicit. -/
structure Arguments (s t : State) : Prop where
  stack : t.sp = s.sp
  link : continuation t = continuation s
  args : ∀ op, request op t = request op s
  reply : ∀ abi r, resume t abi r = resume s abi r

theorem bound_arguments (slide binder api : Address) (i : Image (BitVec 32)) (s : State) :
    Arguments s (boundState slide binder api i s) := by
  obtain ⟨_,_,stack,_,_,_,regs⟩ :=
    bound_registers (slide := slide) (binder := binder) (api := api) (i := i) (s := s)
  refine ⟨stack,regs 30 (by decide) (by decide),?_,?_⟩
  · intro op
    cases op with
    | timebase => exact congrArg Request.timebase (regs 0 (by decide) (by decide))
    | continuous => rfl
    | common service =>
      cases service <;> simp only [request,regs 0 (by decide) (by decide),regs 1 (by decide) (by decide),
        regs 2 (by decide) (by decide),regs 3 (by decide) (by decide),regs 4 (by decide) (by decide),
        regs 5 (by decide) (by decide),regs 6 (by decide) (by decide)]
  · intro abi r
    simp [resume,nativeReturn,Discv5.ShellNow.ARM64.System.Completion.state,boundState,
      binderReturn,beforeBinder,binderState,binderParcel,Discv5.Bucket.ARM64.savePair,beforeCommon,
      helperState,State.writeReg64,State.setPC,State.setMem,State.readReg64,RegFile.read,
      RegFile.write,BitVec.sub_add_cancel]
    funext j
    by_cases first : j = 16#5
    · subst j
      simp
    by_cases second : j = 17#5
    · subst j
      simp
    simp [first,second]

theorem stub_arguments (api : Address) (s : State) :
    Arguments s ((s.writeReg64 (.gpr 16) api).setPC api) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro op
    cases op with
    | common service => cases service <;> rfl
    | _ => rfl
  · intro abi r
    simp [resume,nativeReturn,Discv5.ShellNow.ARM64.System.Completion.state,
      State.setMem,State.setPC,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]
    funext j
    by_cases h : j = 16#5
    · subst j
      simp
    simp [h]

theorem Arguments.perform {base : Address} {exports : String → Address} {op : NativeService}
    (same : Arguments s t) (target : t.pc = exports op.symbol) (abi : ABICompletion) (r : ServiceReturn) :
    Perform base exports t (.native op (request op s) s.sp (continuation s) abi r) [] (resume s abi r) := by
  rw [← same.args,← same.stack,← same.link,← same.reply]
  exact .native target

end Binding

end Discv5.ShellReceive.MacOS.ARM64
