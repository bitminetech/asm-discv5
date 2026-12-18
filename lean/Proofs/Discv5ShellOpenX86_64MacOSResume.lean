import Proofs.Discv5ShellOpenX86_64MacOSGate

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

def record (s : Cpu) (ep : UDPEndpoint) (c : Exchange) (op : Operation) :=
  observed c op (asked s ep c op)

omit host in
theorem visited_record (log : List Receipt) (s : Cpu) (ep : UDPEndpoint) (c : Exchange) (op : Operation) :
    visited (log ++ [record s ep c op]) = visited log ++ [op] := by
  rw [visited,List.map_append]; cases op <;> rfl

def edited (s t : Cpu) (c : Exchange) (flags : Clobbers) (op : Operation) :=
  let a := gate s t flags op
  {a with mem := applyWrites a.mem (writes c (arguments a op))}

theorem patch (e : Entry g ep s) (args : arguments (gate s t flags op) op = asked s ep c op) :
    Confined s (gate s t flags op).mem (edited s t c flags op).mem := by
  apply edits_confined
  rw [args]
  exact fun _ _ => request_inside e c op

theorem Path.workAfter (p : Path ep s c flags t v (callSite op) n log) (e : Entry g ep s)
    (args : arguments (gate s t flags op) op = asked s ep c op) :
    Working s (finish s t c flags op) v := by
  let a := gate s t flags op
  let b := MacOS.outgoing s t op
  let d := edited s t c flags op
  have w : Working s {t with mem := b.mem} v :=
    p.work.confined e p.work.live rfl rfl rfl rfl (p.outgoing e).confined
  have w' : Working s {t with mem := a.mem} v :=
    w.system e (apiFrame e b flags op) p.work.live rfl rfl rfl rfl
  have w'' : Working s {t with mem := d.mem} v :=
    w'.confined e p.work.live rfl rfl rfl rfl (patch e args)
  have stack : a.regs.rsp + 8 = t.regs.rsp := by
    rw [show a.regs.rsp = _ from gate_stack p.work flags op, p.work.stack,localBase,
      BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]; rfl
  exact w''.system e (tlsStore e d.mem _) ((gate_live s t flags op).trans p.work.live)
    stack (gate_rbx s t flags op) (gate_rbp s t flags op) (gate_r12 s t flags op)

theorem Path.pendingAfter (p : Path ep s c flags t v (callSite op) n log) (e : Entry g ep s)
    (args : arguments (gate s t flags op) op = asked s ep c op) :
    Pending s (finish s t c flags op) (log ++ [record s ep c op]) := by
  let b := MacOS.outgoing s t op
  have start : Pending s b log := p.pending.local e (p.outgoing e).confined.localFrame
  have mid : Pending s (gate s t flags op) (log ++ [record s ep c op]) := by
    intro k fresh
    rw [visited_record,List.mem_append,List.mem_singleton,not_or] at fresh
    exact (apiOther e b flags op k fresh.2).trans (start k fresh.1)
  have last : Pending s (edited s t c flags op) (log ++ [record s ep c op]) :=
    mid.local e (patch e args).localFrame
  intro k fresh
  refine Eq.trans ?_ (last k fresh)
  apply read_word_unchanged
  intro j hj
  apply writeN_outside
  intro i hi same
  exact (e.slotApart k).2.1 _ (slotInside e k hj) (same.symm ▸ systemInside e (tlsMember s) hi)

theorem low (s t : Cpu) (c : Exchange) (flags : Clobbers) (op : Operation) :
    (finish s t c flags op).regs.rax.truncate 32 = (returned c op).truncate 32 := by
  change (result c flags op).truncate 32 = _
  unfold result
  split
  · rfl
  · exact BitVec.setWidth_append_eq_right

end Discv5.ShellOpen.X86_64.MacOS
