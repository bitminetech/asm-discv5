import Proofs.Discv5ShellClockX86_64WindowsReturned

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants)
open Discv5.ENREndpoint.X86_64 (region_offset)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem writes_outside (base : Val) (m : Mem) (writes : List (UInt8 × Nat))
    (a : Val) (outside : ∀ pair ∈ writes, base + BitVec.ofNat 64 pair.2 ≠ a) :
    (writes.foldl (fun memory (byte, i) => memory.write (base + BitVec.ofNat 64 i) byte.toBitVec) m).read a = m.read a := by
  induction writes generalizing m with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldl_cons, ih _ (fun pair member => outside pair (List.mem_cons_of_mem _ member))]
    exact Mem.read_write_ne _ _ _ _ (Ne.symm (outside head (List.mem_cons_self ..)))

theorem entropy_outside (r : RandomCompletion) (base a : Val) (m : Mem)
    (outside : ∀ i < 32, base + BitVec.ofNat 64 i ≠ a) :
    (r.writeEntropy base m).read a = m.read a := by
  unfold RandomCompletion.writeEntropy
  apply writes_outside
  rintro ⟨byte, i⟩ member
  have found := List.mk_mem_zipIdx_iff_getElem?.mp member
  have lt := (List.getElem?_eq_some_iff.mp found).1
  have bound := r.bounded
  exact outside i (by omega)

private theorem home_writes_outside (base : Val) (m : Mem) (writes : List (Fin 32 × BitVec 8))
    (a : Val) (outside : ∀ pair ∈ writes, base + 8 + BitVec.ofNat 64 pair.1.val ≠ a) :
    (writes.foldl (fun memory (i, byte) => memory.write (base + 8 + BitVec.ofNat 64 i.val) byte) m).read a = m.read a := by
  induction writes generalizing m with
  | nil => rfl
  | cons head tail ih =>
    rw [List.foldl_cons, ih _ (fun pair member => outside pair (List.mem_cons_of_mem _ member))]
    exact Mem.read_write_ne _ _ _ _ (Ne.symm (outside head (List.mem_cons_self ..)))

theorem home_outside (r : RandomCompletion) (sp a : Val) (m : Mem)
    (outside : ∀ i < 32, sp + 8 + BitVec.ofNat 64 i ≠ a) :
    (r.writeHome sp m).read a = m.read a := by
  unfold RandomCompletion.writeHome
  apply home_writes_outside
  rintro ⟨i, byte⟩ _
  exact outside i.val i.isLt

theorem tick_entropy_inside {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (entry : Entry g clockAPI rngAPI s) (i : Nat) (fit : i < 32) :
    (tick s).Contains (output s + 8#64 + BitVec.ofNat 64 i) := by
  have hit := region_offset _ (entry.valid (tick s) (by simp)) (i + 8) (by change i + 8 < 40; omega)
  have addr : output s + 8#64 + BitVec.ofNat 64 i = output s + BitVec.ofNat 64 (i+8) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  rw [addr]
  exact hit

theorem home_inside {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (entry : Entry g clockAPI rngAPI s) (i : Nat) (fit : i < 32) :
    (frame s.regs.rsp).Contains (s.regs.rsp - 96#64 + 8#64 + BitVec.ofNat 64 i) := by
  have hit := region_offset _ (entry.valid (frame s.regs.rsp) (by simp)) (i + 8) (by change i + 8 < 96; omega)
  have addr : s.regs.rsp - 96#64 + 8#64 + BitVec.ofNat 64 i =
      (frame s.regs.rsp).base + BitVec.ofNat 64 (i + 8) := by
    simp [frame, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm]
  rw [addr]
  exact hit

theorem returned_memory {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (random : RandomCompletion) (live : t.ms = none)
    (stack : t.regs.rsp = s.regs.rsp - 88#64)
    {a : Val} (outsideFrame : ¬(frame s.regs.rsp).Contains a) (outsideTick : ¬(tick s).Contains a) :
    (returned rngAPI random s t).mem.read a = t.mem.read a := by
  have dest : (ready rngAPI s t).regs.rdx = output s + 8#64 := by
    simpa [ready, called, Cpu.setRip, Cpu.push, CallPermitted] using (called_permitted s t live).2.1
  have sp : (ready rngAPI s t).regs.rsp = s.regs.rsp - 96#64 := by
    simp [ready, called, argFlags, argLength, argPointer, zeroHandle, stored, afterNops,
      Cpu.setReg, Cpu.setRip, Cpu.push, Regs.set, Regs.get, Value.writeView, stack, BitVec.sub_sub]
  change (random.writeEntropy (ready rngAPI s t).regs.rdx
    (random.writeHome (ready rngAPI s t).regs.rsp (ready rngAPI s t).mem)).read a = t.mem.read a
  rw [dest, sp, entropy_outside, home_outside]
  · exact called_memory entry live stack outsideFrame outsideTick
  · intro i hi eq
    exact outsideFrame (eq ▸ home_inside entry i hi)
  · intro i hi eq
    exact outsideTick (eq ▸ tick_entropy_inside entry i hi)

theorem returned_stable {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (random : RandomCompletion) (live : t.ms = none)
    (stack : t.regs.rsp = s.regs.rsp - 88#64) (hprot : Protected s t) :
    CodeStable s (returned rngAPI random s t) := by
  intro a code
  have outside (r : Region) (hr : r ∈ [frame s.regs.rsp, childFrame s.regs.rsp, tick s]) : ¬ r.Contains a :=
    (entry.stable r hr (text s.rip) (by simp)) a code
  rw [returned_memory entry random live stack (outside _ (by simp)) (outside _ (by simp)),
    hprot a (outside _ (by simp)) (outside _ (by simp))]

end Discv5.ShellClock.X86_64.Windows
