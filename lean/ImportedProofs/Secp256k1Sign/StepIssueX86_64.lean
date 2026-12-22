import ImportedProofs.Secp256k1Sign.StepDispatchCodeX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open Crypto.Poly1305.X86_64 (move_effect)
open Discv5.Bucket.X86_64 (read_write_word read_word_unchanged writeN_outside)

def savedEvent (s : Cpu) :=
  s.mem.writeSize .q (s.regs.rsp+16) (position s)

def SlotApart (s : Cpu) (p : Word) :=
  ∀ j < 8, ∀ k < 8, p+BitVec.ofNat 64 j ≠ s.regs.rsp+16+BitVec.ofNat 64 k

theorem SlotApart.read {s : Cpu} {p : Word} (h : SlotApart s p) :
    (savedEvent s).readSize .q p = s.mem.readSize .q p :=
  read_word_unchanged _ (fun j hj => writeN_outside _ _ _ _ _ (h j hj))

structure Issued (base : Word) (s t : Cpu) : Prop where
  pc : t.rip = base+636
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  memory : t.mem = savedEvent s
  regs : t.regs = (((s.regs.set .r15 (position s + sizeWord s)).set
    .rsi (position s)).set .rax (kindWord s)).set .rdi s.regs.r13

theorem issue_effect (s : Cpu) (base : Word) (pc : s.rip = base+616)
    (live : s.ms = none) (size : SlotApart s (position s)) (kind : SlotApart s (position s+8)) :
    Issued base s (execute issue s) := by
  have save : step ⟨.mov .q (.mem (fromReg .rsp 16)) (.reg .r15),5⟩ s =
      {s with mem := savedEvent s, rip := s.rip+5} := by
    rw [step_mov_mem_reg .q _ .r15 live rfl]
    simp [Ea.addr,Ea.offset,fromReg,Regs.get,savedEvent,position,Cpu.getReg]
  have read : (savedEvent s).readSize .q (s.regs.rsp+16) = position s :=
    read_write_word _ _ _
  simp only [issue,execute,List.foldl_cons,List.foldl_nil]
  rw [save,advance_effect _ (by exact live),step_mov_reg_mem .q .rsi _ (by exact live) rfl,
    step_mov_reg_mem .q .rax _ (by exact live) rfl,move_effect _ .rdi .r13 (by exact live)]
  refine ⟨?_,live,rfl,rfl,?_⟩
  · simp [advanced,pc,BitVec.add_assoc]
  · have a := size.read
    have b := kind.read
    simp [advanced,Ea.addr,Ea.offset,fromReg,Regs.get,Regs.set,Value.writeView_q,
      sizeWord,position,kindWord] at a b read ⊢
    rw [a,read,b]
    exact ⟨rfl,rfl,rfl⟩

theorem Issued.stop {base : Word} {s t : Cpu} (h : Issued base s t) : limit t = limit s := by
  have sep : SlotApart s s.regs.rsp := by
    intro j hj k hk eq
    have e : BitVec.ofNat 64 j = BitVec.ofNat 64 (16+k) := by
      rw [BitVec.ofNat_add]
      rw [BitVec.add_assoc,BitVec.add_right_inj] at eq
      exact eq
    have := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [limit,limit,h.memory,h.regs]
  exact sep.read

end Discv5.Step.X86_64
