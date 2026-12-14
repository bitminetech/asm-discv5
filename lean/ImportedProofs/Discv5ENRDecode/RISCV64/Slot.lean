import ImportedProofs.Discv5ENRDecode.RISCV64.Signature

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.ARM64.Imported (caller_region_write caller_outside_delta write64_cells_outside
  read8_of_cell canRead_write64)
open Rlp.Reference (Record recordAt)

variable {s u v : CPU} {linked : LinkedImage} {rows : Array Record} {size : Nat} {input : ByteList}

def localWord (s : CPU) (d : Nat) := regionSlice (stackBuffer s) (1936 + d) 8

theorem local_base (s : CPU) (d : Nat) :
    (localWord s d).base = frameBase s + BitVec.ofNat 64 d := by
  simp [localWord, stackBuffer, Crypto.HMACSHA256.stackRegion, regionSlice, frameBase,
    BitVec.sub_eq_add_neg, BitVec.ofNat_add, ← BitVec.add_assoc]
  rw [BitVec.add_assoc]; rfl

theorem Buffers.local_inside (b : Buffers s input size) {d : Nat} (fit : d + 8 ≤ 128) :
    ∀ a, (localWord s d).Contains a → (stackBuffer s).Contains a :=
  regionSlice_inside _ _ _ b.stack.valid (by change 1936 + d + 8 ≤ 2064; omega)

theorem Buffers.local_valid (b : Buffers s input size) {d : Nat} (fit : d + 8 ≤ 128) :
    (localWord s d).Valid :=
  regionSlice_valid _ _ _ b.stack.valid (by change 1936 + d + 8 ≤ 2064; omega)

theorem Buffers.local_write (b : Buffers s input size) (perms : SamePermission s u) (d : Nat)
    (fit : d + 8 ≤ 128) (alignment : d % 8 = 0) :
    (Access.write (frameBase s + BitVec.ofNat 64 d) .double).permitted u.mem = true := by
  have w := caller_region_write _ _ (b.local_valid fit)
    (fun a hit => b.stack.writes a (b.local_inside fit _ hit)) 0 8 (by exact Nat.le_refl _)
  rw [BitVec.add_zero, local_base] at w
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  constructor
  · have aligned := b.frame_aligned
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · have stable (a : Addr) (n : Nat) : u.mem.canWrite a n = s.mem.canWrite a n := by
      induction n generalizing a with
      | zero => rfl
      | succ n ih =>
        simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm] at ih ⊢
        rw [ih, perms]
    rwa [stable]

theorem Buffers.local_outside (b : Buffers s input size) {d : Nat} (fit : d + 8 ≤ 128)
    (m : Memory) (value a : Addr) (away : ¬(stackBuffer s).Contains a) :
    (m.write64 (frameBase s + BitVec.ofNat 64 d) value).cells a = m.cells a := by
  have sep := caller_outside_delta _ (b.local_valid fit) a fun hit => away (b.local_inside fit a hit)
  rw [local_base] at sep
  exact write64_cells_outside _ _ _ _ sep

theorem ExitFrame.store (f : ExitFrame s u) (sp : v.reg 2 = u.reg 2)
    (d : Nat) (value : Addr) (fit : 104 ≤ d ∧ d + 8 ≤ 128)
    (mem : v.mem = u.mem.write64 (frameBase s + BitVec.ofNat 64 d) value) : ExitFrame s v := by
  refine ⟨sp.trans f.stack, ?_, ?_⟩
  · intro i hi
    rw [mem]
    exact (write64_keeps_slot _ _ (8 * i) d _ (.inl (by omega)) (by constructor <;> omega)).trans
      (f.values i hi)
  · intro i hi
    have r := f.reads i hi
    simp only [Access.permitted, Bool.and_eq_true] at r ⊢
    rw [mem]
    exact ⟨r.1, canRead_write64 _ _ _ _ _ r.2⟩

theorem Table.local_store (h : Table s u rows) (b : Buffers s input size) (enough : 10240 ≤ size)
    (d : Nat) (value : Addr) (fit : d + 8 ≤ 128)
    (mem : v.mem = u.mem.write64 (frameBase s + BitVec.ofNat 64 d) value) : Table s v rows := by
  refine ⟨h.contents.transport ?_, h.access.valid, ?_⟩
  · intro a hit
    rw [mem]
    exact (read8_of_cell _ (b.local_outside fit _ value a
      (fun inside => b.scratchStack a ⟨b.table_inside enough a hit, inside⟩))).symm
  · intro a hit
    rw [mem]
    exact canRead_write64 _ _ _ _ _ (h.access.reads a hit)

end Discv5.ENRDecode.RISCV64
