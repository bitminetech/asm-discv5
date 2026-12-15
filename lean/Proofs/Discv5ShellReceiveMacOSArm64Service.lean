import Proofs.Discv5ShellReceiveMacOSArm64NativePoll

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOS.Imports (Image armImages)

namespace Service

structure Site (slot : Nat) (op : NativeService) where
  image : Image (BitVec 32)
  member : image ∈ armImages
  offset : image.callOffset = 4 * slot
  name : serviceAt image.callOffset = some op
  ordinary : tailImport image = false
  fits : slot < Linked.words.length

variable {slot : Nat} {op : NativeService} {base stop : Address}
    {exports : String → Address} {s : State}

def branch (i : Site slot op) (base : Address) (s : State) :=
  (linkedProgram base).evalInst (invocationInstruction i.image) s

def platform (i : Site slot op) (base : Address) (exports : String → Address) (s : State) :=
  atPlatform i.image exports (branch i base s)

def returned (i : Site slot op) (base : Address) (exports : String → Address) (s : State)
    (abi : ABICompletion) (reply : ServiceReturn) :=
  resume (platform i base exports s) abi reply

structure Call (i : Site slot op) (base stop : Address) (exports : String → Address)
    (s : State) (trace : List Observation) : Prop where
  transfer : Segment base stop s [observe (invocationInstruction i.image) s] (branch i base s)
  stub : ImportedExec base (base - Linked.base) i.image (branch i base s) trace
    (platform i base exports s)
  target : (platform i base exports s).pc = exports op.symbol
  args : request op (platform i base exports s) = request op s
  memory : (platform i base exports s).mem = s.mem
  stack : (platform i base exports s).sp = s.sp
  link : (platform i base exports s).readReg64 .lr = sitePC base (slot+1)

structure Post (base : Address) (slot : Nat) (s t : State) (reply : ServiceReturn) : Prop where
  pc : t.pc = sitePC base (slot+1)
  active : t.status = .Running
  sp : t.sp = s.sp
  memory : t.mem = reply.memory
  value : t.readReg64 .x0 = reply.value
  kept : ∀ i : BitVec 5, 18 ≤ i.toNat → i ≠ 30 → t.regs.read i = s.regs.read i

theorem enter (i : Site slot op)
    (image : Loaded Linked.words base s.mem) (outside : ∀ j : Slot, sitePC base j.val ≠ stop)
    (mapped : ResolvedImports (base - Linked.base) exports s.mem)
    (slide : (base - Linked.base) &&& 0xfff#64 = 0)
    (pc : s.pc = sitePC base slot) (live : s.status = .Running) :
    ∃ tr, tr.length = 3 ∧ Call i base stop exports s tr ∧
      (platform i base exports s).status = .Running := by
  have site : s.pc = base + BitVec.ofNat 64 i.image.callOffset := by rw [i.offset]; exact pc
  obtain ⟨tr,path,stub,n,target,stack,memory,running,link⟩ := invocation_transfer
    i.member image mapped slide site live (pc ▸ outside ⟨slot,i.fits⟩ : s.pc ≠ stop)
  obtain ⟨actual,named,symbol⟩ := native_service_identity i.member
  rw [i.name] at named
  cases named
  have lr : (platform i base exports s).readReg64 .lr = sitePC base (slot+1) := by
    rw [i.ordinary,pc] at link
    rw [sitePC,Nat.mul_add,BitVec.ofNat_add,← BitVec.add_assoc]
    exact link
  refine ⟨tr,n,⟨path,stub,?_,?_,memory,stack,lr⟩,running.trans live⟩
  · exact target.trans (congrArg exports symbol.symm)
  · simp only [platform,branch,invocationInstruction,i.ordinary,Bool.false_eq_true,if_false]
    cases op with
    | common f => cases f <;> rfl
    | _ => rfl

theorem invoke (i : Site slot op) (abi : ABICompletion) (reply : ServiceReturn)
    (image : Loaded Linked.words base s.mem) (outside : ∀ j : Slot, sitePC base j.val ≠ stop)
    (mapped : ResolvedImports (base - Linked.base) exports s.mem)
    (slide : (base - Linked.base) &&& 0xfff#64 = 0)
    (pc : s.pc = sitePC base slot) (live : s.status = .Running) :
    ∃ tr, tr.length = 3 ∧ Call i base stop exports s tr ∧
      Post base slot s (returned i base exports s abi reply) reply := by
  obtain ⟨tr,n,call,running⟩ := enter i image outside mapped slide pc live
  obtain ⟨resumePC,sp,value,mem,status,regs⟩ :=
    native_return_aapcs {abi with value := reply.value} (platform i base exports s) reply.memory
  refine ⟨tr,n,call,⟨resumePC.trans call.link,status.trans running,sp.trans call.stack,mem,value,?_⟩⟩
  · intro j hj ne
    refine (regs j hj ne).trans ?_
    change j ≠ 30#5 at ne
    have not16 : j ≠ 16#5 := by intro h; rw [h] at hj; contradiction
    simp [platform,branch,invocationInstruction,i.ordinary,atPlatform,Program.evalInst,
      execInstWithSvc,State.writeReg64,State.setPC,RegFile.write,RegFile.read,not16,ne]

end Service

end Discv5.ShellReceive.MacOS.ARM64
