import ImportedProofs.Discv5ENRDecode.RISCV64.FieldTrace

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

open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {value : Record} {a : Addr} {p q : Plan} {t : CPU} {i : Nat}

theorem Literals.secp_byte (k : Literals linked u) (i : Nat) (fit : i < 9) :
    let p := keysBase linked + BitVec.ofNat 64 i + 24#64
    (Access.read p .byte).permitted u.mem = true ∧
    u.mem.read8 p = keySecp256k1.data[i]!.toBitVec := by
  have same : ∀ j : Fin 9, keyTable[j.val + 24]! = keySecp256k1.data[j.val]!.toBitVec := by decide +kernel
  have pos : keysBase linked + BitVec.ofNat 64 i + 24#64 =
      keysBase linked + BitVec.ofNat 64 (i + 24) := by rw [BitVec.ofNat_add, BitVec.add_assoc]
  dsimp only
  rw [pos]
  exact ⟨k.byte _ (by omega), (k.bytes _ (by omega)).trans (same ⟨i,fit⟩)⟩

theorem Wire.at_key (w : Wire s u input) (fit : key.offset + key.length ≤ input.bytes.size)
    (i : Nat) (hi : i < key.length) :
    let p := payloadStart s input key + BitVec.ofNat 64 i
    (Access.read p .byte).permitted u.mem = true ∧
    u.mem.read8 p = input.bytes.data[key.offset + i]!.toBitVec := by
  dsimp only [payloadStart]
  rw [wire_shift]
  refine ⟨?_, w.bytes _ (by omega)⟩
  simp [Access.permitted, Width.bytes, w.read _ (show key.offset + i < input.bytes.size by omega)]
  omega

theorem byte_ne {m : Memory} {p q : Addr} {x y : UInt8} (hx : m.read8 p = x.toBitVec)
    (hy : m.read8 q = y.toBitVec) :
    Branch.taken .ne (Width.load .byte m p) (Width.load .byte m q) = true ↔ x ≠ y := by
  apply branch_mismatch
  simp only [Width.load, hx, hy]
  constructor
  · intro eq
    apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simpa using congrArg BitVec.toNat eq
  · intro eq; rw [eq]

theorem FieldAt.secp_octet (f : FieldAt linked s u input key value)
    (pc : u.pc = linkedAddress linked + 760#64) (width : key.length = 9)
    (idx : u.reg 5#5 = BitVec.ofNat 64 i) (fit : i < 9) :
    let v := Block.at760.out linked u
    Selected linked u (plan760 linked (payloadStart s input key) i) v ∧
      v.reg 5#5 = BitVec.ofNat 64 i ∧
      v.pc = if input.bytes.data[key.offset + i]! = keySecp256k1.data[i]!
        then linkedAddress linked + 780#64 else linkedAddress linked + 814#64 := by
  obtain ⟨gr, left⟩ := f.wire.at_key f.keyFit i (by omega)
  obtain ⟨gl, right⟩ := f.constants.secp_byte i fit
  have run := ready760 f.image pc (by rw [f.keyArgs.ptr, idx]; exact gr) (by rw [f.keys, idx]; exact gl)
  refine ⟨selected760 run pc f.keyArgs.ptr f.keys idx,
    (kept760 linked u 5 (by decide) (by decide)).trans idx, (values760 linked u).1.trans ?_⟩
  rw [f.keyArgs.ptr, f.keys, idx]
  simp only [byte_ne left right]
  simp only [ne_eq, ite_not, pc, BitVec.add_assoc, BitVec.reduceAdd]

theorem FieldAt.secp_next (f : FieldAt linked s u input key value)
    (pc : u.pc = linkedAddress linked + 780#64) (idx : u.reg 5#5 = BitVec.ofNat 64 i) (fit : i < 9) :
    let v := Block.at780.out linked u
    Selected linked u (plan780 linked) v ∧ v.reg 5#5 = BitVec.ofNat 64 (i + 1) ∧
      v.pc = if i + 1 < 9 then linkedAddress linked + 760#64 else linkedAddress linked + 788#64 := by
  have run := ready780 f.image pc
  obtain ⟨next, _, count, _⟩ := values780 linked u
  have eq : u.reg 5#5 + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [idx, BitVec.ofNat_add]
  refine ⟨selected780 run pc, count.trans eq, next.trans ?_⟩
  have lt := width_ltu eq (show 9#64 = BitVec.ofNat 64 9 from rfl) (by omega) (by decide)
  simp only [lt, pc, BitVec.add_assoc]
  split <;> rfl

end Discv5.ENRDecode.RISCV64
