import ImportedProofs.Discv5ENRDecode.RISCV64.HashID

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
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell entry_read64_cells caller_region_read)
open Rlp.Reference (Record recordAt)
open AES128GHASH.RV64 (octets)
open EthLib.Networking.Enr (Enr)
open EthLib.Serialization.Rlp (Item)
variable {s u v t a : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {record : Enr} {key : ByteArray} {bytes : List UInt8} {m m' last : Memory} {spans : List PairSpan}
  {n j i k len width : Nat} {pairs : List (ByteArray × Item)}

namespace HashCall
open Crypto.Keccak256.RISCV64 (initializationCode fullBlocksCode finalBlockCode body)
open EthLib.Cryptography.Hash.Keccak (RATE_256)
open Discv5.Hash.RISCV64 (prefixBlock digestArgsBlock restoreBlock message_size SameHashPublic)
open Discv5.IDVerify.RISCV64 (hashSetupSteps)

def time (linked : LinkedImage) (n : Nat) : Nat :=
  let kind := binding linked
  let setup := (prefixBlock kind).length + 1 + (7 * n + 2) + (digestArgsBlock kind).length + 2
  let code := initializationCode ++ fullBlocksCode body (n / RATE_256) ++
    finalBlockCode body (n % RATE_256) ++ Crypto.Keccak256.RISCV64.returnCode
  setup + code.length + (restoreBlock kind).length + 1

def limit (linked : LinkedImage) : Nat :=
  ((List.range 305).map (time linked)).foldr Nat.max 0

private theorem maximum {x : Nat} {xs : List Nat} (mem : x ∈ xs) :
    x ≤ xs.foldr Nat.max 0 := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

variable {which : Purpose}

theorem time_bound (linked : LinkedImage) (small : n ≤ 304) :
    time linked n ≤ limit linked :=
  maximum (List.mem_map.mpr ⟨n, List.mem_range.mpr (by omega), rfl⟩)

theorem At.duration (h : At linked s which n u) :
    cost (binding linked) u = time linked n := by
  simp only [cost, hashSetupSteps, digestSteps, Crypto.Keccak256.RISCV64.callCode, message_size, h.count, time]

theorem At.public (h : At linked s which n u) (k : At linked t which n v) (same : s.regs = t.regs) :
    SameHashPublic u v := by
  have src : which.src s = which.src t := by cases which <;> simp [Purpose.src, CPU.reg, same]
  have dst : which.dst s = which.dst t := by cases which <;> simp [Purpose.dst, CPU.reg, same]
  have stack : frameBase s = frameBase t := by simp [frameBase, CPU.reg, same]
  exact ⟨h.src.trans (src.trans k.src.symm), h.len.trans k.len.symm, h.dst.trans (dst.trans k.dst.symm),
    by rw [h.mode, k.mode], h.sp.trans (stack.trans k.sp.symm), h.link.trans k.link.symm⟩

end HashCall

end Discv5.ENRDecode.RISCV64
