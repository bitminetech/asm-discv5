import Requirements.Discv5CopyX86_64

namespace Discv5.PacketEncode.X86_64
open Discv5.Baseline
open X86
open Discv5.Copy.X86_64

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

private theorem copy_at {m u : Mem} {dst src : Val} {n : Nat}
    (same : readBytes u dst n = readBytes m src n) :
    ∀ j < n, u.read (dst + BitVec.ofNat 64 j) = m.read (src + BitVec.ofNat 64 j) := by
  induction n generalizing dst src with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [readBytes,readBytes,List.cons.injEq] at same
    intro j hj
    cases j with
    | zero => simpa using same.1
    | succ j =>
      have step := ih same.2 j (by omega)
      rw [BitVec.add_assoc,BitVec.add_assoc] at step
      have add : (1 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (j+1) := by
        rw [BitVec.add_comm,BitVec.ofNat_add]; rfl
      rw [add] at step
      exact step

structure CopyEffect (g : Grants) (s t : Cpu) (trace : List Observation) : Prop where
  run : Completed s t trace
  steps : trace.length = s.regs.rdx.toNat + 4
  bytes : ∀ j < s.regs.rdx.toNat, t.mem.read (s.regs.rdi + BitVec.ofNat 64 j) =
    s.mem.read (s.regs.rsi + BitVec.ofNat 64 j)
  cursor : t.regs.rax = s.regs.rdi + s.regs.rdx
  keep : kept t = kept s
  sp : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = none
  frame : ∀ a, ¬(destination s).Contains a → t.mem.read a = s.mem.read a
  access : ∀ event ∈ trace, Granted g s event
  entry : Entry g s

theorem copy_effect (proof : Equal Copy.X86_64.requirements) {g : Grants} {s : Cpu}
    (entry : Entry g s) : ∃ t trace, CopyEffect g s t trace := by
  have termination := proof.termination
  have reference := proof.reference
  have safety := proof.memorySafety
  have abi := proof.abi
  simp only [Copy.X86_64.requirements] at termination reference safety abi
  obtain ⟨t,trace,run,live,steps⟩ := (termination g s entry).1
  obtain ⟨bytes,cursor⟩ := reference g s t trace entry run
  obtain ⟨access,frame⟩ := safety g s t trace entry run
  obtain ⟨keep,sp,_⟩ := abi g s t trace entry run
  exact ⟨t,trace,run,steps,copy_at bytes,cursor,keep,sp,live,frame,access,entry⟩

end Discv5.PacketEncode.X86_64
