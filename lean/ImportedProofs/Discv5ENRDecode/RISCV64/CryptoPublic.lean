import ImportedProofs.Discv5ENRDecode.RISCV64.VerifyStage
import ImportedProofs.Discv5ENRDecode.RISCV64.HashLimit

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

open Discv5.Imported.Secp256k1Verify.RISCV64 (nativeInput)
variable {g h : List (List Access)} {d e : Decision} {other : CPU}

theorem RequiredRecord.unique {wire k l : ByteArray} {r q : Enr}
    (first : RequiredRecord wire rows r k) (last : RequiredRecord wire rows q l) :
    r = q ∧ k = l := by
  have eq := Except.ok.inj (first.decoded.symm.trans last.decoded)
  subst q
  have same := Option.some.inj (first.publicKey.symm.trans last.publicKey)
  exact ⟨rfl, by cases same; rfl⟩

theorem Verifier.Arguments.rebase (b : Verifier.Arguments linked other v)
    (regs : s.regs = other.regs) : Verifier.Arguments linked s v := by
  obtain ⟨pc, link, sp, src, digest, sig, dst⟩ := b
  refine ⟨pc, link, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [frameBase, fieldPtr, scratchPtr, CPU.reg, regs] at *; assumption

theorem Point.Arguments.common (a : Point.Arguments linked s u) (b : Point.Arguments linked other v)
    (regs : s.regs = other.regs) (xs : publishedKey s u.mem = key.data.toList)
    (ys : publishedKey other v.mem = key.data.toList) :
    Discv5.Imported.Secp256k1Decompress.RISCV64.SamePublic u v := by
  have alt : Point.Arguments linked s v := by
    obtain ⟨pc, link, sp, src, dst⟩ := b
    refine ⟨pc, link, ?_, ?_, ?_⟩
    all_goals simp only [frameBase, fieldPtr, CPU.reg, regs] at *; assumption
  apply a.public alt
  rw [xs, ← ys]
  simp only [publishedKey, outputBytes, fieldPtr, CPU.reg, regs]

theorem Verification.common (x : Verification linked s u record key g d)
    (y : Verification linked other v record key h e) (regs : s.regs = other.regs) :
    d = e ∧ ∃ common l r, Verifier.Path (verifyEntry linked u) common l ∧
      Verifier.Path (verifyEntry linked v) common r := by
  obtain ⟨data, encoded, args, yes⟩ := x.preimage
  obtain ⟨data', encoded', args', yes'⟩ := y.preimage
  cases Except.ok.inj (encoded.symm.trans encoded')
  have agree := args.trans args'.symm
  obtain ⟨l, left, ra, fa⟩ := x.run
  obtain ⟨r, right, rb, fb⟩ := y.run
  have same := x.ready.public (y.ready.rebase regs) agree
  refine ⟨?_, Verifier.paired left.entry right.entry same x.curve y.curve⟩
  have status : l.reg 10#5 = r.reg 10#5 := by
    change l.reg 10 = r.reg 10
    rw [ra.status, rb.status, agree]
  rw [status] at fa
  have failed := fa.trans fb.symm
  have accepted := yes.trans yes'.symm
  revert failed accepted
  cases d <;> cases e <;> decide

end Discv5.ENRDecode.RISCV64
