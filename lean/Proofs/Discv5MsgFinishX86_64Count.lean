import Proofs.Discv5MsgFinishX86_64Copy

namespace Discv5.MsgFinish.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 4096

def messageLength (s : Cpu) : Nat := 1 + (header (length s)).length + (length s).toNat

def outputMemory (s : Cpu) : Mem :=
  (afterCopyMemory s).writeSize .q (destination s + 16#64) (BitVec.ofNat 64 (messageLength s))

def countTrace (s : Cpu) : List Access :=
  [event s.rip 25, event s.rip 26, writeEvent s.rip 27 (destination s + 16#64) 8]

structure Counted (initial s : Cpu) : Prop where
  cursor : Cursor initial 28 s
  sp : s.regs.rsp = spillAddress initial 7
  memory : s.mem = outputMemory initial

theorem set_count {a : Authority} {initial s : Cpu} (entry : Entry a initial) (after : AfterCopy initial s) :
    ∃ t, Replay initial.rip (continuation initial) s (countTrace initial) t ∧ Counted initial t := by
  obtain ⟨h25, c26⟩ := after.cursor.leaAt (j := 26) entry .rcx .r12 24 5 rfl rfl
  obtain ⟨h26, c27⟩ := c26.subAt (j := 27) entry .rax .rcx rfl rfl
  have lo : 24 ≤ (output initial).size := by change 24 ≤ 24 + 1 + _ + _; omega
  obtain ⟨h27, c28⟩ := c27.storeReg (j := 28) entry .q .rax 16 5 after.messageReg lo rfl rfl
  refine ⟨_, h25.append (h26.append h27), c28, after.sp, ?_⟩
  change s.mem.writeSize .q (destination initial + 16#64)
    (Value.trunc .q (s.regs.rax - (s.regs.r12 + 24#64))) = outputMemory initial
  have value : s.regs.rax - (s.regs.r12 + 24#64) = BitVec.ofNat 64 (messageLength initial) := by
    rw [after.dst, after.messageReg]
    let d := destination initial + 24#64
    let h := (header (length initial)).length
    let n := (length initial).toNat
    have addr : headerAddress initial = d + 1#64 := by
      unfold headerAddress d
      rw [BitVec.add_assoc]
      rfl
    rw [payloadStart, addr]
    change (d + BitVec.ofNat 64 1 + BitVec.ofNat 64 h + length initial) - d =
      BitVec.ofNat 64 (1 + h + n)
    have sum : d + BitVec.ofNat 64 1 + BitVec.ofNat 64 h + length initial =
        BitVec.ofNat 64 (1 + h + n) + d := by
      have len : BitVec.ofNat 64 n = length initial := BitVec.ofNat_toNat 64 (length initial)
      calc
        _ = ((BitVec.ofNat 64 1 + BitVec.ofNat 64 h) + BitVec.ofNat 64 n) + d := by
          rw [len]
          rw [BitVec.add_assoc d, BitVec.add_assoc d, BitVec.add_comm d]
        _ = _ := by rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    rw [sum, BitVec.add_sub_cancel]
  rw [value, after.memory]
  simp [outputMemory, Value.trunc, Size.mask,
    show ∀ x : Val, x &&& 0xffffffffffffffff#64 = x from fun _ => BitVec.and_allOnes]

end Discv5.MsgFinish.X86_64
