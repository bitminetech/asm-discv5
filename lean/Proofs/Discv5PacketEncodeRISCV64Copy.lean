import Requirements.Discv5CopyRISCV64

namespace Discv5.PacketEncode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.Copy.RISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

private theorem copy_at {p : Placement} {m u : Machine} {dst src : Address} {n : Nat}
    (same : inputBytes p u n dst = inputBytes p m n src) :
    ∀ j < n, virtualMemory p u (dst + BitVec.ofNat 64 j) = virtualMemory p m (src + BitVec.ofNat 64 j) := by
  induction n generalizing dst src with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [inputBytes,inputBytes,List.cons.injEq] at same
    intro j hj
    cases j with
    | zero => simpa using same.1
    | succ j =>
      have step := ih same.2 j (by omega)
      rw [BitVec.add_assoc,BitVec.add_assoc] at step
      have add : 1#64 + BitVec.ofNat 64 j = BitVec.ofNat 64 (j+1) := by
        rw [BitVec.add_comm,BitVec.ofNat_add]
      rw [add] at step
      exact step

structure CopyEffect (p : Placement) (base : Address) (s t : Machine) (trace : List Access) : Prop where
  run : Call base s t trace
  steps : trace.length = 7 * (output s).size + 2
  bytes : ∀ j < (output s).size, virtualMemory p t ((pointer s) + BitVec.ofNat 64 j) =
    virtualMemory p s ((sourcePointer s) + BitVec.ofNat 64 j)
  cursor : t.regs.get? .x10 = some (pointer s + count s)
  keep : Kept s t
  sp : t.regs.get? .x2 = s.regs.get? .x2
  frame : ∀ physical, ¬outputBacking p s physical → t.mem[physical]? = s.mem[physical]?
  ram : RAMFrame p.ordinary s t
  entry : Entry p base s

theorem copy_effect (proof : Equal Copy.RISCV64.requirements) {p : Placement} {base : Address} {s : Machine}
    (entry : Entry p base s) : ∃ t trace, CopyEffect p base s t trace := by
  have termination := proof.termination
  have reference := proof.reference
  have safety := proof.memorySafety
  have abi := proof.abi
  simp only [Copy.RISCV64.requirements] at termination reference safety abi
  obtain ⟨t,trace,run,steps⟩ := (termination p base s entry).1
  obtain ⟨bytes,cursor⟩ := reference p base s t trace entry run
  obtain ⟨_,_,_,frame,ram⟩ := safety p base s t trace entry run
  obtain ⟨keep,sp,_⟩ := abi p base s t trace entry run
  exact ⟨t,trace,run,steps,copy_at (p := p) bytes,cursor,keep,sp,frame,ram,entry⟩

end Discv5.PacketEncode.RISCV64
