import ImportedProofs.Discv5RandomRISCV64.Prepare

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (keyOps key_effect copyWord copyWord_register read64_write64_apart)

set_option maxRecDepth 1000000
set_option maxHeartbeats 8500000

def scratchApart (s : CPU) : Prop :=
  ∀ i < 208, ∀ j < 40,
    s.reg 2 + BitVec.ofNat 64 i ≠ s.reg 9 + BitVec.ofNat 64 (112 + j)

theorem stack_write_preserves_state (s : CPU) (apart : scratchApart s) (m : Memory)
    (i j : Nat) (stackFit : i + 8 ≤ 208) (stateFit : j + 8 ≤ 40) (v : Addr) :
    (m.write64 (s.reg 2 + BitVec.ofNat 64 i) v).read64 (s.reg 9 + BitVec.ofNat 64 (112 + j)) =
      m.read64 (s.reg 9 + BitVec.ofNat 64 (112 + j)) := by
  apply read64_write64_apart
  intro a b eq
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add,Nat.add_assoc] at eq
  have := a.isLt
  have := b.isLt
  exact apart _ (by omega) _ (by omega) eq.symm

abbrev goldWord (s : CPU) (i : Nat) : Addr := s.mem.read64 (s.reg 9 + BitVec.ofNat 64 (112 + i))
abbrev stageWord (s : CPU) (ram : Memory) (i : Nat) : Memory :=
  ram.write64 (s.reg 2 + BitVec.ofNat 64 (136 + i)) (goldWord s i)

theorem key_fold (s t : CPU) (apart : scratchApart s) (stack : t.reg 2 = s.reg 2)
    (state : t.reg 9 = s.reg 9)
    (same : ∀ j, j + 8 ≤ 40 → goldWord t j = goldWord s j)
    (offs : List Nat) (valid : ∀ x ∈ offs, x + 8 ≤ 32) :
    let out := offs.foldl copyWord t
    out.mem = offs.foldl (stageWord s) t.mem ∧
      ∀ j, j + 8 ≤ 40 → goldWord out j = goldWord s j := by
  induction offs generalizing t with
  | nil => exact ⟨rfl,same⟩
  | cons i tail ih =>
    have bound := valid i List.mem_cons_self
    have stepStack := (copyWord_register t i 2 (by decide) (by decide)).trans stack
    have stepKey := (copyWord_register t i 9 (by decide) (by decide)).trans state
    have first : (copyWord t i).mem = stageWord s t.mem i := by
      change t.mem.write64 (t.reg 2 + BitVec.ofNat 64 (136 + i)) (goldWord t i) = _
      rw [stack,same i (by omega)]
    have firstReads (j : Nat) (jFit : j + 8 ≤ 40) : goldWord (copyWord t i) j = goldWord s j := by
      change (copyWord t i).mem.read64 ((copyWord t i).reg 9 + BitVec.ofNat 64 (112+j)) = _
      rw [first,stepKey,stack_write_preserves_state s apart _ _ _ (by omega) jFit]
      have eq := same j jFit
      change t.mem.read64 (t.reg 9 + BitVec.ofNat 64 (112+j)) = _ at eq
      rw [state] at eq
      exact eq
    obtain ⟨mem,read⟩ := ih (copyWord t i) stepStack stepKey firstReads
      (fun x h => valid x (List.mem_cons_of_mem _ h))
    exact ⟨mem.trans (congrArg (fun m => tail.foldl (stageWord s) m) first),read⟩

theorem header_reads (s : CPU) (apart : scratchApart s) (j : Nat) (fits : j + 8 ≤ 40) :
    goldWord (afterHeader s) j = goldWord s j := by
  change (run headerOps s).mem.read64 ((run headerOps s).reg 9 + BitVec.ofNat 64 (112+j)) = _
  have pointer : (run headerOps s).reg 9 = s.reg 9 := header_registers s 9 (by decide) (by decide)
  rw [header_memory,pointer]
  change (Arm64.Memory.write64
    (Arm64.Memory.write64 (s.mem.write64 (s.reg 2 + BitVec.ofNat 64 112) 64#64)
      (s.reg 2 + BitVec.ofNat 64 120) 24#64)
    (s.reg 2 + BitVec.ofNat 64 128) 40#64).read64 _ = _
  rw [stack_write_preserves_state s apart _ 128 j (by decide) fits,
      stack_write_preserves_state s apart _ 120 j (by decide) fits,
      stack_write_preserves_state s apart _ 112 j (by decide) fits]

def staged (linked : LinkedImage) (s : CPU) : CPU :=
  run ((prepareBlock linked).filterMap projectedInstruction) s

def stagedPrefix (s : CPU) : CPU := run keyOps (afterHeader s)

theorem staged_prefix (s : CPU) (apart : scratchApart s) :
    (stagedPrefix s).mem = ([0,8,16,24] : List Nat).foldl (stageWord s) (afterHeader s).mem ∧
    (stagedPrefix s).reg 2 = s.reg 2 ∧ (stagedPrefix s).reg 9 = s.reg 9 ∧
    ∀ j, j + 8 ≤ 40 → goldWord (stagedPrefix s) j = goldWord s j := by
  have regs := Discv5.Reseed.RISCV64.reg_key
  have sp : (afterHeader s).reg 2 = s.reg 2 := header_registers s 2 (by decide) (by decide)
  have key : (afterHeader s).reg 9 = s.reg 9 := header_registers s 9 (by decide) (by decide)
  have offsets : ∀ j ∈ ([0,8,16,24] : List Nat), j + 8 ≤ 32 := by decide +kernel
  obtain ⟨mem,reads⟩ := key_fold s (afterHeader s) apart sp key (header_reads s apart) _ offsets
  rw [← key_effect] at mem reads
  exact ⟨mem,(regs _ 2 (by decide) (by decide)).trans sp,
    (regs _ 9 (by decide) (by decide)).trans key,reads⟩

theorem stage_memory (linked : LinkedImage) (s : CPU) (apart : scratchApart s) :
    let old := goldWord s 32
    let keyed :=  ([0,8,16,24] : List Nat).foldl (stageWord s) (afterHeader s).mem
    (staged linked s).mem = (keyed.write64 (s.reg 2 + 168#64) old).write64
      (s.reg 9 + 144#64) (old + 1#64) := by
  obtain ⟨mem,sp,key,read⟩ := staged_prefix s apart
  unfold staged
  rw [prepare_instructions,Discv5.Reseed.RISCV64.run_append,
    (sha_arguments _).2.2,Discv5.Reseed.RISCV64.run_append,Discv5.Reseed.RISCV64.run_append]
  change (run counterOps (stagedPrefix s)).mem = _
  rw [counter_memory]
  have known : (stagedPrefix s).mem.read64 ((stagedPrefix s).reg 9 + 144#64) = goldWord s 32 :=
    read 32 (by decide)
  rw [known,mem,sp,key]

end Discv5.Random.RISCV64
