import Proofs.Discv5SessionPutX86_64FindAllStack
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySimpa false

theorem find_input_upper (s : Cpu) (lower : 128 ≤ s.regs.rsp.toNat) :
    (findInput s).regs.rsp.toNat + 8 < 2^64 := by
  have enough : (64#64).toNat ≤ s.regs.rsp.toNat := by change 64 ≤ s.regs.rsp.toNat; omega
  rw [(find_input_registers s).1, BitVec.toNat_sub_of_le enough]
  change s.regs.rsp.toNat - 64 + 8 < 2^64
  have bound := s.regs.rsp.isLt
  omega

theorem find_parent_prefix_stack {base stop : Address} {a : Discv5.SessionFind.X86_64.Authority}
    {initial final u : Cpu} {trace events : List Access}
    (entry : Discv5.SessionFind.X86_64.Entry a initial)
    (baseEq : initial.rip = findTarget base) (upper : initial.regs.rsp.toNat + 8 < 2^64)
    (child : Discv5.SessionFind.X86_64.Completed initial final trace)
    (outside : ¬Discv5.SessionFind.X86_64.CodeRegion initial stop)
    (segment : Replay base stop initial events u) (short : events.length ≤ trace.length) :
    initial.regs.rsp.toNat - 64 ≤ u.regs.rsp.toNat ∧ u.regs.rsp.toNat ≤ initial.regs.rsp.toNat + 8 := by
  obtain ⟨v, before, after⟩ := Discv5.SessionFind.X86_64.Replay.split_put child.1 events.length short
  have grants : ∀ e ∈ trace, Discv5.SessionFind.X86_64.Granted a initial e :=
    (X86_64.discv5_session_find.equal.memorySafety a initial final trace entry child).1
  have prefixGrants : ∀ e ∈ trace.take events.length, Discv5.SessionFind.X86_64.Granted a initial e := by
    intro e member; exact grants e (List.mem_of_mem_take member)
  have lifted := find_replay_lift_at_stop entry baseEq (by simpa only [baseEq] using before)
    (fun _ _ => rfl) prefixGrants outside
  have same : u = v := (segment.same_length lifted (by simp [short])).1
  subst u
  exact Discv5.SessionFind.X86_64.put_all_prefix_stack X86_64.discv5_equal.equal entry baseEq upper before
end Discv5.SessionPut.X86_64
