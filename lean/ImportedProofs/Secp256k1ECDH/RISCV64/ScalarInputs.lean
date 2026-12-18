import ImportedProofs.Secp256k1ECDH.RISCV64.Scalar
import Proofs.P256PointLoad.WordMemory

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice regionSlice_valid)
open Crypto.P256.PointLoad (read_be_limbs_on)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow.RISCV64 (read_limbs_of_agreement)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Secp256k1PublicKey.RISCV64 (readScalar)

set_option maxRecDepth 18000

theorem PeerReady.outside {s u : CPU} (r : PeerReady s u) (h : Entry s)
    (p : Addr) (away : ¬ (Secp256k1ECDH.RISCV64.stack s).Contains p) : u.mem.cells p = s.mem.cells p := by
  refine (r.frame p ?_ ?_).trans (h.lift_outside p away)
  · rw [child_stack]
    exact fun hit => away (regionSlice_inside _ _ _ h.stackRead.extent (by change 480 + 512 ≤ 1392; decide) p hit)
  · rw [child_output]
    exact fun hit => away (regionSlice_inside _ _ _ h.stackRead.extent (by change 1024 + 96 ≤ 1392; decide) p hit)

theorem PeerReady.key {s u : CPU} (r : PeerReady s u) (h : Entry s) :
    digestWords u.mem (u.reg 9) = digestWords s.mem (s.reg 11) := by
  have same p (hit : (secret s).Contains p) := r.outside h p (fun scratch => h.stackSecret p ⟨scratch, hit⟩)
  rw [r.scalarKey]
  simpa only [secret, BitVec.add_zero] using read_be_limbs_on h.secretValid same 0 (by decide : 0 + 32 ≤ 32)

theorem order_location {u : CPU} {base : Addr} (pc : u.pc = base + 0x2c#64) :
    (atCompare u).reg 30 = base + BitVec.ofNat 64 orderOffset ∧ (atCompare u).mem = u.mem := by
  let t := runDecoded (readScalar 0) u
  have read := read_scalar u
  have table := order_address t
  refine ⟨?_, table.2.2.1.trans read.memory⟩
  rw [show (atCompare u).reg 30 = _ from table.2.1, show t.pc = _ from read.pc, pc]
  simp [orderOffset, BitVec.add_assoc]

theorem PeerReady.order {s u : CPU} (r : PeerReady s u) (h : Entry s)
    (pc : u.pc = s.pc + 0x2c#64)
    (value : (readLimbs s.mem (s.pc + BitVec.ofNat 64 orderOffset)).value = Secp256k1PublicKey.order) :
    (orderWordsAt (atCompare u)).value = Secp256k1PublicKey.order := by
  have same p (hit : (linked s).Contains p) := r.outside h p (fun scratch => h.stackImage p ⟨scratch, hit⟩)
  have fit : orderOffset + 32 ≤ (linked s).bytes := by change orderOffset + 32 ≤ 0x28e8; decide
  have table := read_limbs_of_agreement s.mem u.mem (regionSlice (linked s) orderOffset 32)
    (regionSlice_valid _ _ _ h.imageRead.extent fit) (by change 32 ≤ 32; decide)
    (fun p hit => same p (regionSlice_inside _ _ _ h.imageRead.extent fit p hit))
  rw [orderWordsAt, (order_location pc).1, (order_location pc).2]
  exact (congrArg (·.value) table).trans value

end Discv5.Imported.Secp256k1ECDH.RISCV64
