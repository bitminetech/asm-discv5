import ImportedProofs.Discv5LookupStart.ARM64Store

namespace Discv5.CandidateInsert.ARM64
open Arm64 Discv5.Baseline
open Discv5.PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (write64_outside)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {initial s t : State} {op : Instr} {a q : Address}

theorem instruction_index {b pc : Address} {n : Nat}
    (start : b.toNat % 4 = 0) (aligned : pc.toNat % 4 = 0)
    (hit : (⟨b,4*n⟩ : Region).Contains pc) :
    ∃ i : Fin n, pc = b+BitVec.ofNat 64 (4 * i.val) := by
  change b.toNat ≤ pc.toNat ∧ pc.toNat < b.toNat + 4*n at hit
  refine ⟨⟨(pc.toNat-b.toNat)/4,by omega⟩,?_⟩
  apply BitVec.eq_of_toNat_eq
  have eq : 4*((pc.toNat-b.toNat)/4) = pc.toNat-b.toNat := by omega
  change pc.toNat = (b + BitVec.ofNat 64 (4*((pc.toNat-b.toNat)/4))).toNat
  rw [eq,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem fetched_original (entry : Entry initial) (same : OutsideWrites initial s)
    (fetch : (program initial.pc).fetchMem s.mem s.pc = some op)
    (grant : Granted initial (observe initial.pc s op)) :
    s.pc.toNat % 4 = 0 ∧ inCode initial s.pc ∧ decode (initial.mem.read32 s.pc) = some op := by
  have text := grant.2.1
  rw [access_pc] at text
  have byte (j : Nat) (bound : j < 4) :
      s.mem.read8 (s.pc+BitVec.ofNat 64 j) = initial.mem.read8 (s.pc+BitVec.ofNat 64 j) := by
    obtain ⟨r,b,hit⟩ := text j bound
    obtain ⟨stack,table⟩ := entry.writableSeparate r (List.mem_append_left _ b)
    apply Crypto.ARM64.Imported.read8_of_cell
    exact same _ fun bad => bad.elim (stack _ hit) (table _ hit)
  have zero := byte 0 (by decide)
  have inside := text 0 (by decide)
  simp only [BitVec.add_zero] at zero inside
  have eq : s.mem.read32 s.pc = initial.mem.read32 s.pc := by
    simp only [Memory.read32,BitVec.add_zero,zero,byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]
  unfold Program.fetchMem at fetch
  split at fetch
  · contradiction
  split at fetch
  · contradiction
  next aligned =>
    split at fetch
    · contradiction
    rw [eq] at fetch
    exact ⟨of_not_not aligned,inside,fetch⟩

end Discv5.CandidateInsert.ARM64
