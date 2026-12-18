import Proofs.Discv5ShellOpenARM64LinuxEndpointFrame

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Exchange}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellEndpoint (Sockaddr)
open Discv5.ShellClose.Windows (ResourceState)

theorem convert (e : Entry ep s) (p : Path s c t u v 67 n effects)
    (bytes : NameBytes s c) (memory : NameMemory s u c) {addr : Sockaddr}
    (valid : LocalAddress ep addr) (reply : c.replies.name = .ok addr) :
    ∃ z, Path s c t z (withEndpoint v (Discv5.ShellEndpoint.reference addr).2)
      70 (n + 29) effects ∧ z.readReg64 (.gpr 22) = u.readReg64 (.gpr 22) := by
  have a67 := p.next (z := (p.state.writeReg64 .x0 ((p.state.readReg64 .sp) + 64#64)).advancePC)
    e 68 (.addSubImm .W64 .ADD .x0 .sp 64 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc p.state .x0 .sp 64) rfl rfl rfl rfl rfl rfl rfl (by decide)
  have a68 := a67.next (z := (a67.state.writeReg64 .x1 ((a67.state.readReg64 (.gpr 21)) + 24#64)).advancePC)
    e 69 (.addSubImm .W64 .ADD .x1 (.gpr 21) 24 false) (by decide +kernel) (by decide)
    (Discv5.Bucket.ARM64.add_imm s.pc a67.state .x1 (.gpr 21) 24) rfl rfl rfl rfl rfl rfl rfl (by decide)
  let start := (a68.state.writeReg64 .lr (pcAt s.pc 70)).setPC (endpointBase s.pc)
  have step : (userProgram s.pc).evalInst (.bl (-596)) a68.state = start := by
    change (a68.state.writeReg64 .lr (a68.state.pc + 4#64)).setPC (a68.state.pc + (-596#64)) = _
    have pos : a68.state.pc = pcAt s.pc 69 := a68.pc
    rw [pos]
    simp only [start, pcAt, endpointBase, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have args : EndpointInput s start :=
    ⟨rfl, rfl, by change u.sp + 64#64 = _; rw [p.work.stack]; rfl,
      by change u.readReg64 (.gpr 21) + 24#64 = _; rw [p.work.eventAddr]⟩
  have w : Working s start v := a68.work.same rfl a68.work.running rfl rfl rfl rfl
  obtain ⟨last, adapter, keep⟩ := endpointAdapter e w args bytes memory valid reply
  have one := retire (c := c) e a68.work.frame a68.pc a68.work.running (by decide +kernel) (by decide) step
    (progress := by
      have next := congrArg State.pc step
      exact next.symm)
  obtain ⟨_, initialRun, len⟩ := a68.run
  obtain ⟨_, childRun, childLen⟩ := adapter.run
  have replay := (initialRun.append one).append childRun
  rw [List.append_nil, List.append_nil] at replay
  exact ⟨last, ⟨adapter.work, adapter.pc, _, replay, by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩, keep⟩

theorem publish {owner : Nat} {r : ResourceState} (e : Entry ep s)
    (env : Available ep owner r c) (bytes : NameBytes s c) (name : ReadyEndpoint ep s c) :
    Done ep s c := by
  obtain ⟨bound, ⟨addr, reply⟩, _, p, fd, mem⟩ := name
  have valid := env.ready.name
  rw [reply] at valid
  obtain ⟨_, adapter, keep⟩ := convert e p bytes mem valid reply
  have stored := adapter.store e 71 .fd (allocated c.replies).fd (.gpr 22) 20 0
    (by decide +kernel) (keep.trans fd) (by rw [adapter.work.contextAddr]; rfl) (by decide)
  have done := stored.jump e 79 32 (by decide +kernel) (by decide)
  have view : put (withEndpoint (initial ep) (Discv5.ShellEndpoint.reference addr).2)
      .fd (allocated c.replies).fd = resultView ep (reference .linux ep c.replies).output := by
    rw [(nameProjection bound).1]
    unfold inspectName
    rw [reply]
    funext i
    cases i <;> rfl
  rw [view] at done
  have log := (nameProjection bound).2
  rw [reply] at log
  change _ = throughName s ep c ++ [] at log
  rw [List.append_nil] at log
  unfold Done
  rw [log]
  exact finish e done (by decide)

/-- Every permitted synchronous response schedule has a fetched execution.
The budget includes both real child traces and all supervisor calls. -/
theorem execute {owner : Nat} {r : ResourceState} (e : Entry ep s)
    (env : Available ep owner r c) (bytes : NameBytes s c) : Done ep s c := by
  rcases configure e env with done | config
  · exact done
  rcases boundOrFailed e env config with done | bound
  · exact done
  rcases nameResult e env bound with done | name
  · exact done
  exact publish e env bytes name

end Discv5.ShellOpen.ARM64.Linux
