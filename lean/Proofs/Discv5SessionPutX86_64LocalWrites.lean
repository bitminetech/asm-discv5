import Proofs.Discv5SessionPutX86_64ChildWrites
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.ExpectedX86_64
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 8000

theorem private_stack_spill (s : Cpu) (lower : 128 ≤ s.regs.rsp.toNat) (k j : Nat)
    (hk : k < 8) (hj : j < 8) :
    (privateStack s).Contains (spillAddress s (k + 1) + BitVec.ofNat 64 j) := by
  have pos := spill_nat s (by omega) (n := k + 1) (by omega)
  have lim := s.regs.rsp.isLt
  change (s.regs.rsp - 128#64).toNat ≤
    (spillAddress s (k + 1) + BitVec.ofNat 64 j).toNat ∧
    (spillAddress s (k + 1) + BitVec.ofNat 64 j).toNat <
      (s.regs.rsp - 128#64).toNat + 128
  rw [BitVec.toNat_sub_of_le (by change 128 ≤ s.regs.rsp.toNat; omega),
    BitVec.toNat_add, pos]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * (k + 1) + j < 2^64 by omega)]
  change s.regs.rsp.toNat - 128 ≤ s.regs.rsp.toNat - 8 * (k + 1) + j ∧
    s.regs.rsp.toNat - 8 * (k + 1) + j < s.regs.rsp.toNat - 128 + 128
  omega

theorem prologue_event_bound (s : Cpu) (lower : 128 ≤ s.regs.rsp.toNat)
    (k : Nat) (hk : k < 6) : WriteBound s (prologueEvent s k) := by
  intro p n write j hj
  simp only [prologueEvent, Option.some.injEq, Prod.mk.injEq] at write
  obtain ⟨rfl, rfl⟩ := write
  exact Or.inl (private_stack_spill s lower k j (by omega) hj)

theorem prologue_trace_bound (s : Cpu) (lower : 128 ≤ s.regs.rsp.toNat) (n : Nat) (hn : n ≤ 6) :
    ∀ e ∈ prologueTrace s n, WriteBound s e := by
  induction n with
  | zero => simp [prologueTrace]
  | succ n ih =>
    intro e member
    simp only [prologueTrace, List.mem_append, List.mem_singleton] at member
    rcases member with prior | rfl
    · exact ih (by omega) e prior
    · exact prologue_event_bound s lower n (by omega)

theorem call_slot_bound (s : Cpu) (lower : 128 ≤ s.regs.rsp.toNat) (pc : Address) (n : Nat) :
    WriteBound s ⟨pc, n, none, some ((findInput s).regs.rsp, 8)⟩ := by
  intro p width write j hj
  simp only [Option.some.injEq, Prod.mk.injEq] at write
  obtain ⟨rfl, rfl⟩ := write
  have eq : (findInput s).regs.rsp = spillAddress s 8 := by
    rw [(find_input_registers s).1]
    rfl
  rw [eq]
  exact Or.inl (private_stack_spill s lower 7 j (by decide) hj)

theorem tail_event_bound (s : Cpu) (valid : (outputSlot s).Valid) (pc : Address) (n : Nat)
    (off : Address) (member : off ∈ [64#64, 72#64, 80#64, 88#64, 96#64, 104#64]) :
    WriteBound s ⟨pc, n, none, some (selectedAddress s + off, 8)⟩ := by
  intro p width write j hj
  simp only [Option.some.injEq, Prod.mk.injEq] at write
  obtain ⟨rfl, rfl⟩ := write
  exact Or.inr (tail_byte_in_output s valid off member j hj)

end Discv5.SessionPut.X86_64
