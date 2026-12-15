import Proofs.Discv5ShellReceiveMacOSX86BindingPeer
import Proofs.Discv5ShellReceiveMacOSX86Replay

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellEndpoint.X86_64 (continuation)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Binding

variable {base api : Val} {i : Image UInt8} {s t : Cpu}

/-- The reply carries its own post-call memory. Only kevent64 needs the
additional argument above the Intel return address. -/
structure Arguments (s t : Cpu) (op : Service) : Prop where
  stack : t.regs.rsp = s.regs.rsp
  link : continuation t = continuation s
  args : request op t = request op s
  reply : ∀ abi r, resume t abi r = resume s abi r

def StackLoans (base : Val) (i : Image UInt8) (s : Cpu) (op : Service) : Prop :=
  (∀ j < 8, Outside base i s (s.regs.rsp + BitVec.ofNat 64 j)) ∧
    (op = .armQueue → ∀ j < 8, Outside base i s (s.regs.rsp + 8 + BitVec.ofNat 64 j))

theorem bound_arguments (api : Val) {op : Service} (loans : StackLoans base i s op) :
    Arguments s (boundState base api i s) op := by
  let t := boundState base api i s
  have sp : t.regs.rsp = s.regs.rsp := by simp only [t,boundState]
  have link : t.mem.readSize .q t.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [sp]
    exact bound_read api _ loans.1
  refine ⟨sp,link,?_,?_⟩
  · cases op
    case armQueue =>
      have arg : t.mem.readSize .q (t.regs.rsp + 8) = s.mem.readSize .q (s.regs.rsp+8) := by
        rw [sp]
        exact bound_read api _ (loans.2 rfl)
      change request .armQueue t = _
      simp only [request,arg]
      simp only [t,boundState]
    all_goals simp only [request,boundState]
  · intro abi r
    change resume t abi r = _
    simp only [resume,nativeReturn,link]
    simp only [t,boundState]

theorem stub_arguments (api : Val) (s : Cpu) (op : Service) :
    Arguments s (s.setRip api) op := by
  refine ⟨rfl,rfl,?_,fun _ _ => rfl⟩
  cases op <;> rfl

theorem Arguments.perform {exports : String → Val} {op : Service}
    (same : Arguments s t op) (target : t.rip = exports op.symbol) (abi : NativeVolatile) (r : Return) :
    Perform base exports t (.native op (request op s) s.regs.rsp (continuation s) abi r) [] (resume s abi r) := by
  rw [← same.args,← same.stack,← same.link,← same.reply]
  exact .native target

end Binding

end Discv5.ShellReceive.MacOS.X86_64
