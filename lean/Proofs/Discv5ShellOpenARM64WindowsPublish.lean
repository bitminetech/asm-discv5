import Proofs.Discv5ShellOpenARM64WindowsEndpointFrame

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellEndpoint (Sockaddr)
open Discv5.ShellClose.Windows (ResourceState)

theorem convert (e : Entry ep s) (p : Path s c t u v 85 n effects)
    (bytes : NameBytes s c) (memory : NameMemory s u c) {addr : Sockaddr}
    (valid : LocalAddress ep addr) (reply : c.replies.name = .ok addr) :
    ∃ z, Path s c t z (withEndpoint v (Discv5.ShellEndpoint.reference addr).2)
      88 (n + 29) effects ∧ z.readReg64 (.gpr 22) = u.readReg64 (.gpr 22) := by
  have a85 := p.next (z := (p.state.writeReg64 .x0 ((p.state.readReg64 .sp) + 0#64)).advancePC)
    e 86 (.addSubImm .W64 .ADD .x0 .sp 0 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc p.state .x0 .sp 0) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a86 := a85.next (z := (a85.state.writeReg64 .x1 ((a85.state.readReg64 (.gpr 21)) + 24#64)).advancePC)
    e 87 (.addSubImm .W64 .ADD .x1 (.gpr 21) 24 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc a85.state .x1 (.gpr 21) 24) rfl rfl rfl rfl rfl rfl rfl (by decide)
  let start := (a86.state.writeReg64 .lr (pcAt s.pc 88)).setPC (endpointBase s.pc)
  have step : (userProgram s.pc).evalInst (.bl (-668)) a86.state = start := by
    change (a86.state.writeReg64 .lr (a86.state.pc + 4#64)).setPC (a86.state.pc + (-668#64)) = _
    have pos : a86.state.pc = pcAt s.pc 87 := a86.pc
    rw [pos]
    simp only [start, pcAt, endpointBase, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have args : EndpointInput s start :=
    ⟨rfl, rfl, by change u.sp + 0#64 = _; rw [p.work.stack, BitVec.add_zero]; rfl,
      by change u.readReg64 (.gpr 21) + 24#64 = _; rw [p.work.eventAddr]⟩
  have w : Working s start v := a86.work.same rfl a86.work.running rfl rfl rfl rfl
  obtain ⟨last, adapter, keep⟩ := endpointAdapter e w args bytes memory valid reply
  have one := retire (c := c) e a86.work.frame a86.pc a86.work.running (by decide +kernel) (by decide) step
    (progress := by
      have next := congrArg State.pc step
      exact next.symm)
  obtain ⟨_, initialRun, len⟩ := a86.run
  obtain ⟨_, childRun, childLen⟩ := adapter.run
  have replay := (initialRun.append one).append childRun
  rw [List.append_nil, List.append_nil] at replay
  exact ⟨last, ⟨adapter.work, adapter.pc, _, replay, by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩, keep⟩

open Discv5.ShellOpen.Linux (allocated)

theorem publish (e : Entry ep s) (p : Path s c s u (started ep) 85 n effects)
    (fit : n ≤ 132) (fd : u.readReg64 (.gpr 22) = (allocated c.replies).fd)
    (bytes : NameBytes s c) (mem : NameMemory s u c) {addr : Sockaddr}
    (valid : LocalAddress ep addr) (reply : c.replies.name = .ok addr) :
    Completes ep s c effects (inspectName .windows c.replies (allocated c.replies)) [] := by
  obtain ⟨_, adapter, keep⟩ := convert e p bytes mem valid reply
  have stored := adapter.store e 89 .fd (allocated c.replies).fd (.gpr 22) 20 0
    (by decide +kernel) (keep.trans fd) (by rw [adapter.work.contextAddr]; rfl) (by decide)
  have done := stored.jump e 107 72 (by decide +kernel) (by decide)
  have view : put (withEndpoint (started ep) (Discv5.ShellEndpoint.reference addr).2)
      .fd (allocated c.replies).fd = resultView ep (inspectName .windows c.replies (allocated c.replies)).output := by
    unfold inspectName
    rw [reply]
    funext i
    cases i <;> rfl
  rw [view] at done
  unfold Completes stream
  rw [record, List.append_nil]
  exact finish e done (by omega)

end Discv5.ShellOpen.ARM64.Windows
