import Proofs.Discv5SetEndpointX86_64PeerMemory

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

inductive PeerInstruction : Instr → Prop where
  | plain {i : Instr} (p : Discv5.IPLAN.X86_64.ReadOnly i)
      (reads : ∀ s, (Discv5.IPLAN.X86_64.observe s i).read = (observe s i).read) : PeerInstruction i
  | push (r : GPR) (n : Nat) : PeerInstruction ⟨.push .q (.reg r), n⟩
  | pop (r : GPR) (n : Nat) (notSP : GPR.rsp ≠ r) : PeerInstruction ⟨.pop .q (.reg r), n⟩
  | call (d : Val) (n : Nat) : PeerInstruction ⟨.call (.rel d), n⟩
  | cmov (cc : Cc) (dst src : GPR) (n : Nat) : PeerInstruction ⟨.cmov cc .q dst (.reg src), n⟩

set_option maxRecDepth 8192 in
theorem wrapper_instructions_peer {i : Instr} (listed : i ∈ instructions) : PeerInstruction i := by
  simp only [instructions, encodings, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact .push _ _ | exact .pop _ _ (by decide) | exact .call _ _ | exact .cmov _ _ _ _ | exact .plain (by constructor) (fun _ => rfl)

theorem peer_cmov {s t : Cpu} {a : Val} {b : BitVec 8} (cc : Cc) (dst src : GPR) (len : Nat)
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b)) :
    step ⟨.cmov cc .q dst (.reg src),len⟩ t =
      {step ⟨.cmov cc .q dst (.reg src),len⟩ s with mem := (step ⟨.cmov cc .q dst (.reg src),len⟩ t).mem} ∧
    PeerReadEq (step ⟨.cmov cc .q dst (.reg src),len⟩ t).mem
      ((step ⟨.cmov cc .q dst (.reg src),len⟩ s).mem.write a b) := by
  rw [regs]
  simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable,
    Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.halt,
    wellFormed2, Operand.isMem, Operand.locked, Bool.false_and, Bool.false_or, Bool.not_false]
  repeat' first | exact ⟨rfl, memory⟩ | split

/-- Concrete wrapper instructions preserve a peer patch outside their accesses. -/
theorem peer_wrapper_step {s t : Cpu} {a : Val} {b : BitVec 8} {i : Instr}
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (live : s.ms = none) (allowed : PeerInstruction i)
    (noRead : ∀ p n, (observe s i).read = some (p,n) → ∀ k < n, p + BitVec.ofNat 64 k ≠ a)
    (noWrite : ∀ p n, (observe s i).write = some (p,n) → ∀ k < n, a ≠ p + BitVec.ofNat 64 k)
    :
    step i t = {step i s with mem := (step i t).mem} ∧
      PeerReadEq (step i t).mem ((step i s).mem.write a b) := by
  cases allowed with
  | plain ordinary reads =>
    apply peer_readOnly_step regs memory ordinary
    intro p n observed k fit
    rw [reads] at observed
    exact noRead p n observed k fit
  | push r n =>
    apply peer_push r n regs memory live
    exact noWrite _ _ rfl
  | pop r n notSP =>
    apply peer_pop r n regs memory live notSP
    exact noRead _ _ rfl
  | call d n =>
    apply peer_call d n regs memory live
    exact noWrite _ _ rfl
  | cmov cc dst src n => exact peer_cmov cc dst src n regs memory

end Discv5.SetEndpoint.X86_64
