import ImportedProofs.Secp256k1PointMul.X86_64.Entry

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (writes)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X25519.Invert.X86_64 (copyPrefix)

def zeroWord (off len : Nat) : Instr :=
  ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 off}) (.imm 0), len⟩

def zeroWidth (off : Nat) : Nat := if off = 0 then 8 else 9

def zeroBlock (offset : Nat) : Nat → List Instr
  | 0 => []
  | n + 1 => zeroBlock offset n ++ [zeroWord (offset + 8 * n) (zeroWidth (offset + 8 * n))]

def oneCode : List Instr := copyPrefix .r15 .rsp 40 32 (fun _ => 4) (fun _ => 5) 4
def counterCode : List Instr := [⟨.mov .d (.reg .r12) (.imm 255), 6⟩]

theorem initializeX_decodes : checkFragment 0xad (zeroBlock 0 4) = true := by decide +kernel
theorem initializeY_decodes : checkFragment 0xd0 oneCode = true := by decide +kernel
theorem initializeZ_decodes : checkFragment 0xf4 (zeroBlock 64 4) = true := by decide +kernel
theorem index_decodes : checkFragment 0x118 counterCode = true := by decide +kernel

theorem zero_effect (s : Cpu) (off : Nat) (live : s.ms = none) :
    step (zeroWord off (zeroWidth off)) s =
      { s with
        mem := s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 off) 0#64
        rip := s.rip + BitVec.ofNat 64 (zeroWidth off) } := by
  simp [zeroWord, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem,
    Cpu.setRip, Ea.addr, Ea.offset, wellFormed2, Operand.isMem, Value.trunc, Size.mask]

theorem zero_accesses (s : Cpu) (off : Nat) :
    wrapperAccesses s (zeroWord off (zeroWidth off)) =
      some [⟨true, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩] := by
  have differs : zeroWord off (zeroWidth off) ≠ negMask := by
    intro h
    have shape := congrArg Instr.op h
    cases shape
  simp only [wrapperAccesses, if_neg differs]
  change some [Crypto.ARM64.Imported.DataAccess.mk true
    (s.regs.get .rsp + 0#64 + BitVec.ofNat 64 off) 8] = _
  rw [BitVec.add_zero]

def zeroPC (offset : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => zeroPC offset n + zeroWidth (offset + 8 * n)

structure Zeroed (s t : Cpu) (offset count : Nat) : Prop where
  pc : t.rip = s.rip + BitVec.ofNat 64 (zeroPC offset count)
  live : t.ms = none
  regs : t.regs = s.regs
  memory : t.mem = writes s.mem (s.regs.get .rsp + BitVec.ofNat 64 offset) (fun _ => 0#64) count

theorem zero_block {a : Authority} (s : Cpu) (offset count : Nat) (live : s.ms = none)
    (grant : ∀ i < count, ∀ p, DataByte ⟨true, s.regs.get .rsp + BitVec.ofNat 64 (offset + 8 * i), 8⟩ p →
      canonical p = true ∧ a.writable p) :
    WrapperGrants a (zeroBlock offset count) s ∧ Zeroed s (execute (zeroBlock offset count) s) offset count := by
  induction count with
  | zero => exact ⟨trivial, ⟨(BitVec.add_zero _).symm, live, rfl, rfl⟩⟩
  | succ i ih =>
    obtain ⟨first, e⟩ := ih (fun j hj p hit => grant j (Nat.lt_trans hj (Nat.lt_succ_self _)) p hit)
    let before := execute (zeroBlock offset i) s
    have legal : WrapperGrants a [zeroWord (offset + 8*i) (zeroWidth (offset + 8*i))] before := by
      refine ⟨⟨_, zero_accesses before _, ?_⟩, trivial⟩
      intro access member p hit
      obtain rfl := List.mem_singleton.mp member
      change canonical p = true ∧ a.writable p
      apply grant i (Nat.lt_succ_self _) p
      rwa [← e.regs]
    rw [zeroBlock, grants_append, execute_append]
    refine ⟨⟨first, legal⟩, ?_⟩
    change Zeroed s (step _ before) offset (i + 1)
    rw [zero_effect _ _ e.live]
    refine ⟨?_, e.live, e.regs, ?_⟩
    · change before.rip + BitVec.ofNat 64 (zeroWidth (offset + 8*i)) = _
      rw [e.pc, BitVec.add_assoc, ← BitVec.ofNat_add, zeroPC]
    · change before.mem.writeSize .q (before.regs.get .rsp + BitVec.ofNat 64 (offset + 8*i)) 0#64 = _
      rw [e.memory, e.regs, writes, BitVec.ofNat_add, BitVec.add_assoc, Nat.mul_comm i 8]

end Discv5.Imported.Secp256k1PointMul.X86_64
