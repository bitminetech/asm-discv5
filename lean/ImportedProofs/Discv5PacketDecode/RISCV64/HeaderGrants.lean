import ImportedProofs.Discv5PacketDecode.RISCV64.AuthCompletion

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Crypto.Reference (ByteList)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 18000

theorem header_write_word {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
    (entry : Entry linked initial packet node) (same : Discv5.Reseed.RISCV64.SamePermission initial s)
    (i : Nat) (alignment : i % 8 = 0) (range : i + 8 ≤ 1064) :
    (Access.write (initial.reg 12 + BitVec.ofNat 64 i) .double).permitted s.mem = true := by
  have baseAligned := entry.argumentsAligned 12 (by decide)
  have iFits : i < 2^64 := by omega
  have atAligned : (initial.reg 12 + BitVec.ofNat 64 i).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt iFits]
    omega
  have write := Crypto.ARM64.Imported.caller_region_write initial.mem (headerBuffer initial) entry.headerAccess.valid
    entry.headerAccess.writes i 8 range
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨atAligned, ?_⟩
  apply (Crypto.ARM64.Imported.allPerm_true_iff s.mem (fun p => p.w && !p.x) _ _).mpr
  intro j width
  rw [← same (initial.reg 12 + BitVec.ofNat 64 i + BitVec.ofNat 64 j)]
  exact (Crypto.ARM64.Imported.allPerm_true_iff initial.mem (fun p => p.w && !p.x) _ _).mp write j width

private theorem all_no_lazy {m : Memory} (a : Addr) (n : Nat)
    (eager : ∀ j < n, m.isLazyFree (a + BitVec.ofNat 64 j) = false) :
    m.allNoLazyFree a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have head : m.isLazyFree a = false := by simpa using eager 0 (by omega)
    have tail : m.allNoLazyFree (a + 1#64) n = true := by
      apply ih
      intro j small
      rw [BitVec.add_assoc, show (1#64) = BitVec.ofNat 64 1 by rfl, ← BitVec.ofNat_add]
      exact eager (1+j) (by omega)
    simp [Arm64.Memory.allNoLazyFree, head, tail]

theorem header_read_word {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
    (entry : Entry linked initial packet node) (same : Discv5.Reseed.RISCV64.SamePermission initial s)
    (i : Nat) (alignment : i % 8 = 0) (range : i + 8 ≤ 1064)
    (eager : ∀ j < 8, s.mem.isLazyFree (initial.reg 12 + BitVec.ofNat 64 i + BitVec.ofNat 64 j) = false) :
    (Access.read (initial.reg 12 + BitVec.ofNat 64 i) .double).permitted s.mem = true := by
  have baseAligned := entry.argumentsAligned 12 (by decide)
  have iFits : i < 2^64 := by omega
  have atAligned : (initial.reg 12 + BitVec.ofNat 64 i).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt iFits]
    omega
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq, Arm64.Memory.canRead]
  refine ⟨atAligned, ?_, all_no_lazy _ 8 eager⟩
  apply (Crypto.ARM64.Imported.allPerm_true_iff s.mem (fun p => p.r) _ _).mpr
  intro j width
  rw [← same (initial.reg 12 + BitVec.ofNat 64 i + BitVec.ofNat 64 j)]
  have read := Crypto.ARM64.Imported.caller_region_read initial.mem (headerBuffer initial)
    entry.headerAccess.valid entry.headerAccess.bytes i 8 range
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at read
  exact (Crypto.ARM64.Imported.allPerm_true_iff initial.mem (fun p => p.r) _ _).mp read.1 j width

end Discv5.PacketDecode.RISCV64
