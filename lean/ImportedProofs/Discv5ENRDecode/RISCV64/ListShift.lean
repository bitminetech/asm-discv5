import ImportedProofs.Discv5ENRDecode.RISCV64.PairHead
import ImportedProofs.Discv5ENRDecode.RISCV64.LongList
import Proofs.Discv5RLPHeaderRISCV64Execute

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Rlp.Reference (Record recordAt WellFormed)
open Portable (sequenceShape acceptedPrefix)

variable {linked : LinkedImage} {s u v : CPU} {size : Nat} {input : ByteList} {rows : Array Record}

open Portable (wireRowBytes)
open EthLib.Networking.Enr (keyLt)
variable {prev key : Record} {wire : ByteArray}

open Portable (SlotView pairRowWords rowValueFields listHeaderSize truncateWord)
open Crypto.ARM64.Imported (read32_write32 read32_write32_disjoint write32_cells_outside
  caller_outside_delta caller_region_write entry_read64_cells)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

variable {n i : Nat} {value : Record} {m m' : Memory}

open Discv5.RLPHeader (lengthBytes lengthBytes_bound lengthBytes_positive)
open Discv5.RLPHeader.RISCV64 (lengthBytes_shift lengthBytes_zero)

def plan386 (linked : LinkedImage) : Plan :=
  ⟨3, fetchGranules (linkedAddress linked + 386#64) 2 ++
    fetchGranules (linkedAddress linked + 388#64) 4 ++
    fetchGranules (linkedAddress linked + 392#64) 4⟩

def plan396 (linked : LinkedImage) : Plan :=
  ⟨1, fetchGranules (linkedAddress linked + 396#64) 2⟩

def plan398 (linked : LinkedImage) : Plan :=
  ⟨3, fetchGranules (linkedAddress linked + 398#64) 2 ++
    fetchGranules (linkedAddress linked + 400#64) 2 ++
    fetchGranules (linkedAddress linked + 402#64) 2⟩

def shiftPlan (linked : LinkedImage) : Nat → Plan
  | 0 => ⟨0, []⟩
  | 1 => plan398 linked
  | n + 2 => plan398 linked +++ shiftPlan linked (n + 1)

theorem shift_steps (linked : LinkedImage) (n : Nat) : (shiftPlan linked n).steps = 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [shiftPlan]
      change 3 + _ = _
      rw [ih]
      omega

structure HeaderPath (linked : LinkedImage) (u : CPU) (p : Plan) (v : CPU) : Prop where
  path : Follows linked u p v
  image : Resident linked v
  mem : v.mem = u.mem
  kept : ∀ x, x ≠ 5#5 → x ≠ 14#5 → x ≠ 17#5 → v.reg x = u.reg x

theorem HeaderPath.join {p q : Plan} {t : CPU}
    (h : HeaderPath linked u p v) (g : HeaderPath linked v q t) : HeaderPath linked u (p +++ q) t :=
  ⟨h.path.thenPath g.path, g.image, g.mem.trans h.mem,
    fun x a b c => (g.kept x a b c).trans (h.kept x a b c)⟩

theorem shift_round (image : Resident linked u) (pc : u.pc = linkedAddress linked + 398#64) :
    HeaderPath linked u (plan398 linked) (Block.at398.out linked u) := by
  have run := ready398 image pc
  refine ⟨run.follows rfl ?_, run.loaded, (values398 linked u).2.1,
    fun x a b _ => kept398 linked u x a b⟩
  rw [trace398, pc]; simp [plan398, BitVec.add_assoc]

theorem shift_loop (linked : LinkedImage) (n : Nat) :
    ∀ u : CPU, Resident linked u → u.pc = linkedAddress linked + 398#64 →
      lengthBytes (u.reg 14#5) = n + 1 →
      ∃ v, HeaderPath linked u (shiftPlan linked (n + 1)) v ∧ v.pc = linkedAddress linked + 404#64 ∧
        v.reg 5#5 = u.reg 5#5 + BitVec.ofNat 64 (n + 1) := by
  induction n with
  | zero =>
    intro u image pc len
    have first := shift_round image pc
    obtain ⟨next, _, count, _⟩ := values398 linked u
    have z : u.reg 14#5 >>> 8 = 0#64 := (lengthBytes_zero _).mp (by rw [lengthBytes_shift, len])
    refine ⟨_, first, next.trans ?_, count⟩
    simp [z, Branch.taken, pc, BitVec.add_assoc]
  | succ n ih =>
    intro u image pc len
    have first := shift_round image pc
    obtain ⟨next, _, count, shift⟩ := values398 linked u
    have rest : lengthBytes (u.reg 14#5 >>> 8) = n + 1 := by rw [lengthBytes_shift, len]; omega
    have ne : u.reg 14#5 >>> 8 ≠ 0#64 := fun eq => by
      have bad := (lengthBytes_zero _).mpr eq
      omega
    have back : (Block.at398.out linked u).pc = linkedAddress linked + 398#64 := by
      rw [next]
      simp [Branch.taken, ne, pc]
    obtain ⟨v, path, endPC, size⟩ := ih _ first.image back (shift.symm ▸ rest)
    refine ⟨_, first.join path, endPC, size.trans ?_⟩
    rw [count, BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 by rfl, ← BitVec.ofNat_add,
      Nat.add_comm 1]

end Discv5.ENRDecode.RISCV64
