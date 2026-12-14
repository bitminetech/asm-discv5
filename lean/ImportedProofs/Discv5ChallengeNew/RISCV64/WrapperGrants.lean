import ImportedProofs.Discv5ChallengeNew.RISCV64.Regions

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Reseed.RISCV64 (saveLocations SamePermission)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

theorem loanAt {spans : List Region} {r : Region} (member : r ∈ spans) (valid : r.Valid)
    {i : Nat} (within : i < r.size) : InLoans spans (r.base + BitVec.ofNat 64 i) :=
  ⟨r, member, region_contains_offset r valid i within⟩

theorem save_locations_fit :
    ∀ x ∈ saveLocations, x.2 + 8 ≤ 112 ∧ x.2 % 8 = 0 := by decide +kernel

theorem stack_geometry {s : CPU} (depth : 800 ≤ (s.reg 2).toNat)
    (aligned : (s.reg 2).toNat % 16 = 0) :
    (wholeStack s).Valid ∧ (saveStack s).Valid ∧ (frame s).toNat % 16 = 0 ∧
      ∀ a, (saveStack s).Contains a → (wholeStack s).Contains a := by
  have frameNat : (frame s).toNat = (s.reg 2).toNat - 112 := by
    unfold frame
    rw [← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le]
    · rfl
    · change 112 ≤ (s.reg 2).toNat
      omega
  have stackNat : ((wholeStack s).base).toNat = (s.reg 2).toNat - 800 := by
    unfold wholeStack
    rw [BitVec.toNat_sub_of_le]
    · rfl
    · exact depth
  have range := (s.reg 2).isLt
  refine ⟨?_, ?_, by omega, ?_⟩
  · change ((wholeStack s).base).toNat + 800 ≤ 2^64
    omega
  · change (frame s).toNat + 112 ≤ 2^64
    omega
  · intro a witness
    change (frame s).toNat ≤ a.toNat ∧ a.toNat < (frame s).toNat + 112 at witness
    change ((wholeStack s).base).toNat ≤ a.toNat ∧ a.toNat < ((wholeStack s).base).toNat + 800
    omega

theorem read_span (mem : Memory) (a : Addr) (n : Nat)
    (bytes : ∀ i < n, mem.canRead (a + BitVec.ofNat 64 i) 1 = true) :
    mem.canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have head := bytes 0 (by omega)
    change mem.canRead (a + 0#64) 1 = true at head
    rw [BitVec.add_zero] at head
    have tail : mem.canRead (a + 1#64) n = true := by
      apply ih
      intro i within
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact bytes (1 + i) (by omega)
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_true, Bool.and_eq_true] at head tail ⊢
    exact ⟨⟨head.1, tail.1⟩, head.2, tail.2⟩

theorem write_span (mem : Memory) (a : Addr) (n : Nat)
    (bytes : ∀ i < n, mem.canWrite (a + BitVec.ofNat 64 i) 1 = true) :
    mem.canWrite a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have head := bytes 0 (by omega)
    change mem.canWrite (a + 0#64) 1 = true at head
    rw [BitVec.add_zero] at head
    have tail : mem.canWrite (a + 1#64) n = true := by
      apply ih
      intro i within
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact bytes (1 + i) (by omega)
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true, Bool.and_eq_true] at head tail ⊢
    exact ⟨head, tail⟩

theorem root_aligned {layout ordinary p linked s m} (entry : Entry layout ordinary p linked s m)
    (alignment : (s.reg 10).toNat % 8 = 0) :
    ((s.reg 10) + 8#64).toNat % 8 = 0 := by
  have h := entry.scratchFits
  rw [BitVec.toNat_add]
  change (((s.reg 10).toNat + 8) % 2^64) % 8 = 0
  omega

theorem entry_root_readable {layout ordinary p linked s m} (entry : Entry layout ordinary p linked s m)
    (scratchAligned : (s.reg 10).toNat % 8 = 0) :
    (Access.read (s.reg 10 + 8#64) .double).permitted s.mem = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨root_aligned entry scratchAligned, read_span _ _ _ ?_⟩
  intro i within
  have position : InLoans (dataLoans linked s) (s.reg 10 + 8#64 + BitVec.ofNat 64 i) :=
    loanAt (by simp [dataLoans]) (entry.inputFits (rootLoan s) (by simp [dataLoans])) within
  obtain ⟨r, member, inside⟩ := position
  exact entry.canRead _ ⟨r, by simp [readLoans, member], inside⟩

theorem save_granted {layout ordinary p linked s m} (entry : Entry layout ordinary p linked s m)
    (location : Reg × Nat) (saved : location ∈ saveLocations) :
    (Access.write (frame s + BitVec.ofNat 64 location.2) .double).permitted s.mem = true := by
  obtain ⟨_, valid, stackAligned, contained⟩ := stack_geometry entry.stackDepth entry.stackAligned
  obtain ⟨fit, offsetAligned⟩ := save_locations_fit location saved
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, write_span _ _ _ ?_⟩
  · have max : (frame s).toNat + 112 ≤ 2^64 := valid
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : location.2 < 2^64),
      Nat.mod_eq_of_lt (by omega : (frame s).toNat + location.2 < 2^64)]
    omega
  · intro i within
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine entry.canWrite _ ⟨wholeStack s, by simp [writeLoans], contained _ ?_⟩
    exact region_contains_offset (saveStack s) valid (location.2 + i) (by change _ < 112; omega)

theorem prologue_replay {layout ordinary p linked s m} (entry : Entry layout ordinary p linked s m)
    (scratchAligned : (s.reg 10).toNat % 8 = 0) :
    let out := execBlock prologueBlock s
    LocalPath (wrappedAddress linked) s (prologueBlock.map (·.instr)) (fetchData prologueBlock s) out ∧
      out.pc = callPC linked 0 ∧ WrapperLoaded (wrappedAddress linked) out.mem ∧
      out.mem.canExec (wrappedAddress linked) 220 = true := by
  obtain ⟨fit, alignment⟩ := code_geometry linked
  have access : ∀ a ∈ dataTrace (prologueBlock.filterMap Discv5.Random.RISCV64.projectedInstruction) s,
      a.permitted s.mem = true := by
    rw [prologue_accesses]
    intro a used
    rcases List.mem_append.mp used with spill | load
    · obtain ⟨r, present, rfl⟩ := List.mem_map.mp spill
      exact save_granted entry r present
    · rcases List.mem_singleton.mp load with rfl
      exact entry_root_readable entry scratchAligned
  exact linear_replay block_spans.1 (fun _ present => List.mem_of_mem_take present) fit alignment
    (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using entry.pc) entry.loaded entry.executable access

end Discv5.ChallengeNew.RISCV64
