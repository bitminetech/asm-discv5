import Proofs.Discv5ShellOpenX86_64MacOSTest

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.Bucket.X86_64 (readN_bit read_written_byte)
open Discv5.ShellReceive.X86_64.Linux (store)

omit host in
theorem storedDword (m : Mem) (a x : Val) :
    ((m.writeSize .d a x).readSize .d a).truncate 32 = x.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 8 * (i / 8) + i % 8 = i := by omega
  have b : i / 8 < 4 := by omega
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  change ((m.writeN a x 4).readN a 4).getLsbD i = x.getLsbD i
  calc
    ((m.writeN a x 4).readN a 4).getLsbD i =
        ((m.writeN a x 4).readN a 4).getLsbD (8 * (i / 8) + i % 8) := by rw [h]
    _ = x.getLsbD i := by
      rw [readN_bit _ _ 4 _ _ b (by omega) (by omega), read_written_byte _ _ _ 4 _ b (by decide),
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      simp [show i % 8 < 8 by omega, h]

theorem Path.storeDword (p : Path ep s c flags t v i n log) (e : Entry g ep s)
    (j : Slot) (off : Nat) (x : Val)
    (meaning : instruction i = ⟨store .d .rsp (BitVec.ofNat 64 off) (.imm x), 11⟩)
    (small : Value.trunc .d x = x := by rfl)
    (fits : off + 4 ≤ 152 := by decide)
    (offset : offsets[i.val]! + 11 = offsets[j.val]! := by rfl)
    (width : widths[i.val]! = 11 := by rfl)
    (rd : (layout ep s).read i.val = none := by rfl)
    (wr : (layout ep s).write i.val = some (localBase s + BitVec.ofNat 64 off, 4) := by rfl)
    (user : regular i.val = true := by rfl)
    (succ : next (layout ep s) c.replies i.val = j.val := by rfl) :
    ∃ u, Path ep s c flags u v j (n + 1) log ∧ u.regs = t.regs ∧
      (u.mem.readSize .d (localBase s + BitVec.ofNat 64 off)).truncate 32 = x.truncate 32 := by
  let u := (t.writeMem .d (localBase s + BitVec.ofNat 64 off) x).setRip (t.rip + 11)
  have work : Working s u v := p.work.confined e p.work.live rfl rfl rfl rfl (confinedStore e fits _ _)
  refine ⟨u, p.advance e j _ meaning ?_ work (p.stride j 11 offset) ?_ ?_ user succ
    (confinedStore e fits _ x).localFrame, rfl, storedDword _ _ _⟩
  · simp [step, Cpu.stopped, p.work.live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      store, Discv5.ShellSend.X86_64.memoryOperand, Ea.addr, Ea.offset, Regs.get, p.work.stack, small, u]
  · change Access.mk t.rip 11 none (some (t.regs.rsp + 0#64 + BitVec.ofNat 64 off, 4)) = _
    rw [p.pc, BitVec.add_zero, p.work.stack, projected, width, rd, wr]; rfl
  · exact AccessWithin.writeOnly rd wr (stackWrite e off 4 fits)

end Discv5.ShellOpen.X86_64.MacOS
