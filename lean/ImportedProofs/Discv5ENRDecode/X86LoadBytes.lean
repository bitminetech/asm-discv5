import ImportedProofs.Discv5ENRDecode.X86LoadEntry

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Discv5.Baseline (Region)
open Discv5.Bucket.X86_64 (offset_in writeN_outside)
open Discv5.LoadBE.X86_64 (inputBytes payload)
open Rlp.Reference (Record)

def rowBytes (wire : ByteArray) (row : Record) :=
  (List.range row.length).map fun i => wire.data[row.offset + i]!

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu}
  {e : Edge} {n : Nat} {ptr : Val}

variable {wire : ByteArray} {off extent : Nat} {m : Mem} {row : Record}

theorem Payload.readable (p : Payload a m ptr wire)
    (valid : ptr.toNat + wire.size ≤ 2^64)
    (fit : row.offset + row.length ≤ wire.size) :
    Readable a (ptr + BitVec.ofNat 64 row.offset) row.length := by
  let start := ptr + BitVec.ofNat 64 row.offset
  have addr : start.toNat ≤ ptr.toNat + row.offset := by
    unfold start
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    exact (Nat.mod_le _ _).trans (Nat.add_le_add_left (Nat.mod_le _ _) _)
  have size : start.toNat + row.length ≤ 2^64 := by omega
  refine ⟨size, ?_⟩
  intro q inside
  change start.toNat ≤ q.toNat ∧ q.toNat < start.toNat + row.length at inside
  let i := q.toNat - start.toNat
  have index : i < row.length := by unfold i; omega
  have loc : q = ptr + BitVec.ofNat 64 (row.offset + i) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change q = start + BitVec.ofNat 64 i
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : start.toNat + i < 2^64)]
    unfold i; omega
  exact (p.read _ (by omega : row.offset + i < wire.size) q
    ⟨0, (by decide : 0 < 1), by simpa using loc⟩).2

private theorem input_eq {bytes : List UInt8}
    (held : ∀ i, ∀ hi : i < bytes.length, m.read (ptr + BitVec.ofNat 64 i) = bytes[i].toBitVec) :
    inputBytes m ptr bytes.length = bytes := by
  induction bytes generalizing ptr with
  | nil => rfl
  | cons hd tl ih =>
    have first : m.read ptr = hd.toBitVec := by simpa using held 0 (by simp)
    simp only [List.length_cons, inputBytes, first, UInt8.ofBitVec_toBitVec]
    apply congrArg (hd :: ·)
    apply ih
    intro i hi
    have atByte := held (1 + i) (by simp only [List.length_cons]; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at atByte
    simpa only [Nat.add_comm 1 i, List.getElem_cons_succ] using atByte

theorem Payload.input (p : Payload a m ptr wire)
    (fit : row.offset + row.length ≤ wire.size) :
    inputBytes m (ptr + BitVec.ofNat 64 row.offset) row.length = rowBytes wire row := by
  have length : (rowBytes wire row).length = row.length := by simp [rowBytes]
  rw [← length]
  apply input_eq
  intro i inside
  have hi : row.offset + i < wire.size := by omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, p.bytes _ hi]
  simp only [rowBytes, List.getElem_map, List.getElem_range, getElem!_pos wire.data (row.offset + i) (show
    row.offset + i < wire.data.size from hi)]
  rfl

theorem Payload.push (p : Payload a t.mem (dataBase s off) wire)
    (h : ParseMapping base layout a s extent off wire)
    (w : WireRights s a base layout off wire) (r : ParseRegisters s t) (e : Edge) :
    Payload a (e.enter layout base t).mem (dataBase s off) wire := by
  refine ⟨?_, p.read⟩
  intro i hi
  rw [← p.bytes i hi, Edge.enter]
  dsimp only
  rw [r.push, Mem.writeSize]
  apply writeN_outside
  intro j hj eq
  apply (w.protectedPayload i hi).1
  rw [eq]
  exact h.placement.2.2.2.2.1 _ (offset_in h.linkValid hj)

end Discv5.ENRDecode.X86_64
