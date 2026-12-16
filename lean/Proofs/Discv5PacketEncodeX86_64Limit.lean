import Proofs.Discv5PacketEncodeX86_64Total

namespace Discv5.PacketEncode.X86_64
open X86
open Discv5.Bucket.X86_64 (writeN_outside read_write_word read_word_unchanged)

set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

def limitReady (s : Cpu) := saveSize s 2352

def limitState (base : Val) (s : Cpu) :=
  selected (limitReady s) (s.regs.rcx) 1280
    (sitePC base (if 1280#64 < s.regs.rcx then 146 else 35))

def limitTrace (s : Cpu) : List (Cpu × Instr) :=
  [(s,⟨.mov .q (.mem (atReg .rsp 2352)) (.reg .rcx),8⟩)] ++
    compareTrace (limitReady s) .rcx 1280 .a 577 7 6

theorem limit_path (rel : Relocations base p calls) (start : Cursor base calls 32 s)
    (canon : ∀ i, canonical (sitePC base i) = true)
    (free : SeparateWord base (s.regs.rsp+2352#64)) :
    Path base s (limitTrace s) (limitState base s) ∧
    Cursor base calls (if 1280#64 < s.regs.rcx then 146 else 35) (limitState base s) := by
  obtain ⟨prepare,ca⟩ := save_size_path (j := 33) rel start 2352 rfl rfl free
  unfold limitState
  by_cases large : 1280#64 < s.regs.rcx
  · rw [if_pos large]
    have test := compare_branch rel ca 34 146 .rcx 1280 .a 577 7 6 true rfl rfl
      (by rw [is_higher]; exact decide_eq_true large) rfl rfl (canon _)
    exact ⟨prepare.append test.1,test.2⟩
  · rw [if_neg large]
    have test := compare_branch rel ca 34 35 .rcx 1280 .a 577 7 6 false rfl rfl
      (by rw [is_higher]; exact decide_eq_false large) rfl rfl (canon _)
    exact ⟨prepare.append test.1,test.2⟩

theorem limit_result (base : Val) (s : Cpu) :
    let t := limitState base s
    t.regs.rcx = s.regs.rcx ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.rsp = s.regs.rsp ∧
    t.mem.readSize .q (s.regs.rsp+2352#64) = s.regs.rcx ∧
    t.mem.readSize .q (s.regs.rsp+2344#64) = s.mem.readSize .q (s.regs.rsp+2344#64) ∧
    t.mem = s.mem.writeSize .q (s.regs.rsp+2352#64) s.regs.rcx := by
  refine ⟨rfl,rfl,rfl,read_write_word _ _ _,?_,rfl⟩
  apply read_word_unchanged
  intro i hi
  apply writeN_outside _ _ _ _ 8
  intro j hj eq
  rw [BitVec.add_assoc,BitVec.add_assoc] at eq
  have off := (BitVec.add_right_inj _).mp eq
  have ni : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have nj : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have same := congrArg BitVec.toNat off
  rw [BitVec.toNat_add,BitVec.toNat_add,ni,nj] at same
  change (2344+i) % 2^64 = (2352+j) % 2^64 at same
  omega

end Discv5.PacketEncode.X86_64
