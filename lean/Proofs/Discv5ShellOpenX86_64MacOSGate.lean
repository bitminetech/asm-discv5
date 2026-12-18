import Proofs.Discv5ShellOpenX86_64MacOSNativeMemory

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

def delta (op : Operation) : Val :=
  ((route .pinned op).stub - linkBase .pinned) - BitVec.ofNat 64 offsets[(linkSlot op).val]!

def outgoing (s t : Cpu) (op : Operation) :=
  called t (pcAt s.rip (linkSlot op)) (stub s.rip op)

def gate (s t : Cpu) (flags : Clobbers) (op : Operation) := atApi s (outgoing s t op) flags op

def finish (s t : Cpu) (c : Exchange) (flags : Clobbers) (op : Operation) :=
  resume c flags op (gate s t flags op)

theorem Path.outgoing (p : Path ep s c flags t v (callSite op) n log) (e : Entry g ep s) :
    CallFacts ep s t c flags (callSite op) (pcAt s.rip (linkSlot op)) (stub s.rip op) := by
  have enc : instruction (callSite op) = ⟨.call (.rel (delta op)), 5⟩ := by
    cases op <;> decide +kernel
  have edge : pcAt s.rip (callSite op) + 5 = pcAt s.rip (linkSlot op) := by
    rw [pcAt,pcAt,BitVec.add_assoc]
    cases op <;> rfl
  have dest : pcAt s.rip (linkSlot op) + delta op = stub s.rip op := by
    rw [pcAt,delta,BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 _),BitVec.sub_add_cancel]
    rfl
  exact p.call e _ _ _ enc edge dest (loaderBase e (stubMember s op) (by change 0 < 6; decide))
    (by cases op <;> rfl) (by cases op <;> rfl) (by cases op <;> rfl)

theorem gate_pc (s t : Cpu) (flags : Clobbers) (op : Operation) :
    (gate s t flags op).rip = host.exportPC op := by
  unfold gate atApi
  split
  · rfl
  · rename_i no
    change initialTarget s.rip op = _
    exact if_neg no

theorem gate_stack (w : Working s t v) (flags : Clobbers) (op : Operation) :
    (gate s t flags op).regs.rsp = s.regs.rsp - 208 := by
  unfold gate atApi
  split
  · change s.regs.rsp - 224 + 16 = _
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  · change t.regs.rsp - 8 = _
    rw [w.stack,localBase,BitVec.sub_sub]; rfl

theorem gate_live (s t : Cpu) (flags : Clobbers) (op : Operation) :
    (gate s t flags op).ms = t.ms := by unfold gate atApi; split <;> rfl

theorem gate_rbx (s t : Cpu) (flags : Clobbers) (op : Operation) :
    (gate s t flags op).regs.rbx = t.regs.rbx := by unfold gate atApi; split <;> rfl

theorem gate_rbp (s t : Cpu) (flags : Clobbers) (op : Operation) :
    (gate s t flags op).regs.rbp = t.regs.rbp := by unfold gate atApi; split <;> rfl

theorem gate_r12 (s t : Cpu) (flags : Clobbers) (op : Operation) :
    (gate s t flags op).regs.r12 = t.regs.r12 := by unfold gate atApi; split <;> rfl

theorem gate_r13 (s t : Cpu) (flags : Clobbers) (op : Operation) :
    (gate s t flags op).regs.r13 = t.regs.r13 := by unfold gate atApi; split <;> rfl

theorem gate_r14 (s t : Cpu) (flags : Clobbers) (op : Operation) :
    (gate s t flags op).regs.r14 = t.regs.r14 := by unfold gate atApi; split <;> rfl

theorem gate_r15 (s t : Cpu) (flags : Clobbers) (op : Operation) :
    (gate s t flags op).regs.r15 = t.regs.r15 := by unfold gate atApi; split <;> rfl

theorem gate_rdi (s t : Cpu) (flags : Clobbers) (op : Operation) :
    (gate s t flags op).regs.rdi = t.regs.rdi := by unfold gate atApi; split <;> rfl

theorem gate_rsi (s t : Cpu) (flags : Clobbers) (op : Operation) :
    (gate s t flags op).regs.rsi = t.regs.rsi := by unfold gate atApi; split <;> rfl

theorem gate_rdx (s t : Cpu) (flags : Clobbers) (op : Operation) :
    (gate s t flags op).regs.rdx = t.regs.rdx := by unfold gate atApi; split <;> rfl

theorem gate_rcx (s t : Cpu) (flags : Clobbers) (op : Operation) :
    (gate s t flags op).regs.rcx = t.regs.rcx := by unfold gate atApi; split <;> rfl

theorem gate_r8 (s t : Cpu) (flags : Clobbers) (op : Operation) :
    (gate s t flags op).regs.r8 = t.regs.r8 := by unfold gate atApi; split <;> rfl

theorem Path.link (p : Path ep s c flags t v (callSite op) n log) (e : Entry g ep s) :
    (finish s t c flags op).rip = pcAt s.rip (linkSlot op) := by
  have call := p.outgoing e
  change continuation (gate s t flags op) = _
  refine Eq.trans ?_ call.stored
  unfold continuation
  rw [gate_stack p.work,call.stack]
  apply read_word_unchanged
  exact fun _ hi => (apiFrame e (MacOS.outgoing s t op) flags op).caller e (by simp) (stackLink e hi)

end Discv5.ShellOpen.X86_64.MacOS
