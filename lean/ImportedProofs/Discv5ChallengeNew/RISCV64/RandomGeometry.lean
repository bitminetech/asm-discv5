import ImportedProofs.Discv5ChallengeNew.RISCV64.RandomPlatform

namespace Discv5.ChallengeNew.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (VirtualState TranslatedMemory)
open Discv5.MessageDecrypt.RISCV64 (childView child_byte restoreRights restore_permission restore_lazy)
open Discv5.Random.RISCV64 (entered entry_registers counterRegion outputRegion wholeFrame remaining)

theorem random_stack_loan {initial current : CPU} {linked : LinkedImage}
    (depth : 800 ≤ (initial.reg 2).toNat) (sp : current.reg 2 = frame initial) (a : Addr) :
    (wholeFrame (entered linked current)).Contains a →
      (wholeStack initial).Contains a := by
  have childSP : (entered linked current).reg 2 = initial.reg 2 - 320#64 := by
    have enteredSP : (entered linked current).reg 2 = Discv5.Reseed.RISCV64.frame current :=
      (entry_registers linked current).1
    rw [enteredSP, Discv5.Reseed.RISCV64.frame, sp, frame]
    have shift (word : BitVec 64) : word + (-112#64) - 208#64 = word - 320#64 := by bv_decide
    exact shift _
  have bottom : (entered linked current).reg 2 - 480#64 = initial.reg 2 - 800#64 := by
    rw [childSP]
    have shift (word : BitVec 64) : word - 320#64 - 480#64 = word - 800#64 := by bv_decide
    exact shift _
  have base : (initial.reg 2 - 800#64).toNat = (initial.reg 2).toNat - 800 :=
    BitVec.toNat_sub_of_le depth
  intro inChild
  change ((entered linked current).reg 2 - 480#64).toNat ≤ a.toNat ∧
    a.toNat < ((entered linked current).reg 2 - 480#64).toNat + 688 at inChild
  change (initial.reg 2 - 800#64).toNat ≤ a.toNat ∧
    a.toNat < (initial.reg 2 - 800#64).toNat + 800
  rw [bottom] at inChild
  exact ⟨inChild.1, by omega⟩

theorem random_counter_loan {initial current : CPU} {linked : LinkedImage}
    (root : current.reg 10 = cpuRoot initial) (a : Addr) :
    (counterRegion (entered linked current)).Contains a →
      (counter initial).Contains a := by
  have key : (entered linked current).reg 9 = current.reg 10 :=
    (entry_registers linked current).2.1
  change ((entered linked current).reg 9 + 144#64).toNat ≤ a.toNat ∧
    a.toNat < ((entered linked current).reg 9 + 144#64).toNat + 8 → _
  rw [key, root]
  exact id

theorem random_output_loan {current : CPU} {linked : LinkedImage}
    {base : Addr} (pointer : current.reg 11 = base) (count : current.reg 12 = 16#64) :
    outputRegion (entered linked current) = ⟨base, 16⟩ := by
  unfold outputRegion remaining
  have destination : (entered linked current).reg 18 = current.reg 11 :=
    (entry_registers linked current).2.2.1
  rw [destination, pointer]
  have length : (entered linked current).reg 19#5 = current.reg 12 :=
    (entry_registers linked current).2.2.2.1
  rw [length, count]
  rfl

theorem random_writes_covered {initial current : CPU} {linked : LinkedImage}
    (depth : 800 ≤ (initial.reg 2).toNat) (sp : current.reg 2 = frame initial)
    (root : current.reg 10 = cpuRoot initial)
    (output : ∀ a, (outputRegion (entered linked current)).Contains a → (slot initial).Contains a) :
    ∀ a, randomWrites linked current a → InLoans (writeLoans initial) a := by
  intro a loan
  rcases loan with child | ctr | dst
  · exact ⟨_, by simp [writeLoans], random_stack_loan depth sp a child⟩
  · exact ⟨_, by simp [writeLoans], random_counter_loan root a ctr⟩
  · exact ⟨_, by simp [writeLoans], output a dst⟩

theorem child_restores_parent_view {layout : TranslatedMemory} {m : RegisterMachine}
    {current completed : CPU} (view : VirtualState layout m completed) :
    VirtualState layout m (restoreRights current completed) :=
  ⟨⟨view.regs.pc, view.regs.gprs⟩, view.ram⟩

theorem random_preserves_read_loans {layout ordinary p linked initial machine}
    {current completed : CPU}
    (caller : Entry layout ordinary p linked initial machine)
    (resources : StageResources linked initial current)
    (scope : Crypto.Baseline.BorrowScope)
    (writes : ∀ a, randomWrites linked (childView scope current) a → InLoans (writeLoans initial) a)
    (finished : Discv5.Random.RISCV64.WrapperEffect linked (childView scope current) completed) :
    StageResources linked initial (restoreRights current completed) := by
  refine ⟨fun a => (resources.permits a).trans (restore_permission current completed a),
    fun a _ => restore_lazy current completed a, ?_⟩
  intro a loan
  have outside : ¬randomWrites linked (childView scope current) a :=
    fun hit => caller.separated a (writes a hit) loan
  have unchanged := finished.frame a
    (fun hit => outside (Or.inl hit)) (fun hit => outside (Or.inr (Or.inl hit)))
    (fun hit => outside (Or.inr (Or.inr hit)))
  change completed.mem.read8 a = initial.mem.read8 a
  rw [unchanged, child_byte]
  exact resources.readOnly a loan

theorem random_chunk_is_slot {initial current : CPU} {linked : LinkedImage}
    (slotFits : (slot initial).Valid) {offset : Nat} (space : offset + 16 ≤ 136)
    (pointer : current.reg 11 = initial.reg 11 + BitVec.ofNat 64 offset)
    (count : current.reg 12 = 16#64) :
    ∀ a, (outputRegion (entered linked current)).Contains a → (slot initial).Contains a := by
  rw [random_output_loan pointer count]
  have fit : (initial.reg 11).toNat + 136 ≤ 2^64 := slotFits
  have offsetFit : offset < 2^64 := by omega
  have sum : (initial.reg 11).toNat + offset < 2^64 := by omega
  have value : (initial.reg 11 + BitVec.ofNat 64 offset).toNat = (initial.reg 11).toNat + offset := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt offsetFit, Nat.mod_eq_of_lt sum]
  intro a within
  change (initial.reg 11 + BitVec.ofNat 64 offset).toNat ≤ a.toNat ∧
    a.toNat < (initial.reg 11 + BitVec.ofNat 64 offset).toNat + 16 at within
  change (initial.reg 11).toNat ≤ a.toNat ∧ a.toNat < (initial.reg 11).toNat + 136
  rw [value] at within
  exact ⟨by omega, by omega⟩

end Discv5.ChallengeNew.RISCV64
