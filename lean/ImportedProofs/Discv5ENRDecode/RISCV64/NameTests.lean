import ImportedProofs.Discv5ENRDecode.RISCV64.SelectNine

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

theorem FieldAt.name444 (f : FieldAt linked s u input key value)
    (pc : u.pc = linkedAddress linked + 444#64) (width : key.length = 2) :
    let v := Block.at444.out linked u
    Selected linked u (plan444 linked (payloadStart s input key)) v ∧
    v.reg 5#5 = name2 input.bytes key ∧
    v.pc = if wireRowBytes input.bytes key = KEY_ID
      then linkedAddress linked + 466#64 else linkedAddress linked + 498#64 := by
  obtain ⟨g0, v0⟩ := f.wire.at_key f.keyFit 0 (by omega)
  obtain ⟨g1, v1⟩ := f.wire.at_key f.keyFit 1 (by omega)
  rw [BitVec.add_zero] at g0 v0
  obtain ⟨h, g⟩ := f.constants.half 0 (by decide) (by decide)
  have check := f.constants.match0 f.keyFit width
  rw [BitVec.add_zero] at h g check
  have run := ready444 f.image pc
    (by rw [f.keyArgs.ptr]; exact g0)
    (by rw [f.keyArgs.ptr]; exact g1)
    (by rw [f.keys]; exact h) (by rw [f.keys]; exact g)
  obtain ⟨branch, _, data, _⟩ := values444 linked u
  have packed : (Block.at444.out linked u).reg 5#5 = name2 input.bytes key := by
    rw [data, f.keyArgs.ptr]
    simp only [Width.load, v0, v1, name2, pack2]
  refine ⟨selected444 run pc f.keyArgs.ptr f.keys, packed, branch.trans ?_⟩
  rw [← data, packed, f.keys]
  simp only [check, ne_eq, ite_not, pc, BitVec.add_assoc, BitVec.reduceAdd]


theorem FieldAt.name472 (f : FieldAt linked s u input key value)
    (pc : u.pc = linkedAddress linked + 472#64) (width : value.length = 2) :
    let v := Block.at472.out linked u
    Selected linked u (plan472 linked (payloadStart s input value)) v ∧
    v.reg 13#5 = name2 input.bytes value ∧
    v.pc = if wireRowBytes input.bytes value = schemeV4
      then linkedAddress linked + 492#64 else linkedAddress linked + 1004#64 := by
  obtain ⟨g0, v0⟩ := f.wire.at_key f.valFit 0 (by omega)
  obtain ⟨g1, v1⟩ := f.wire.at_key f.valFit 1 (by omega)
  rw [BitVec.add_zero] at g0 v0
  obtain ⟨h, g⟩ := f.constants.half 2 (by decide) (by decide)
  have check := f.constants.match2 f.valFit width
  have run := ready472 f.image pc
    (by rw [f.ptr]; exact g0)
    (by rw [f.ptr]; exact g1)
    (by rw [f.keys]; exact h) (by rw [f.keys]; exact g)
  obtain ⟨branch, _, data, _⟩ := values472 linked u
  have packed : (Block.at472.out linked u).reg 13#5 = name2 input.bytes value := by
    rw [data, f.ptr]
    simp only [Width.load, v0, v1, name2, pack2]
  refine ⟨selected472 run pc f.ptr f.keys, packed, branch.trans ?_⟩
  rw [← data, packed, f.keys]
  simp only [check, ne_eq, ite_not, pc, BitVec.add_assoc, BitVec.reduceAdd]


theorem FieldAt.name544 (f : FieldAt linked s u input key value)
    (pc : u.pc = linkedAddress linked + 544#64) (width : key.length = 3) :
    let v := Block.at544.out linked u
    Selected linked u (plan544 linked (payloadStart s input key)) v ∧
    v.reg 5#5 = name3 input.bytes key ∧
    v.pc = if wireRowBytes input.bytes key = KEY_UDP
      then linkedAddress linked + 576#64 else linkedAddress linked + 620#64 := by
  obtain ⟨g0, v0⟩ := f.wire.at_key f.keyFit 0 (by omega)
  obtain ⟨g1, v1⟩ := f.wire.at_key f.keyFit 1 (by omega)
  obtain ⟨g2, v2⟩ := f.wire.at_key f.keyFit 2 (by omega)
  rw [BitVec.add_zero] at g0 v0
  have g := f.constants.word 8 (by decide) (by decide)
  have check := f.constants.match8 f.keyFit width
  have run := ready544 f.image pc
    (by rw [f.keyArgs.ptr]; exact g0)
    (by rw [f.keyArgs.ptr]; exact g1)
    (by rw [f.keyArgs.ptr]; exact g2)
    (by rw [f.keys]; exact g)
  obtain ⟨branch, _, data, _⟩ := values544 linked u
  have packed : (Block.at544.out linked u).reg 5#5 = name3 input.bytes key := by
    rw [data, f.keyArgs.ptr]
    simp only [Width.load, v0, v1, v2, name3, pack3]
  refine ⟨selected544 run pc f.keyArgs.ptr f.keys, packed, branch.trans ?_⟩
  rw [← data, packed, f.keys]
  simp only [check, ne_eq, ite_not, pc, BitVec.add_assoc, BitVec.reduceAdd]


theorem FieldAt.name666 (f : FieldAt linked s u input key value)
    (pc : u.pc = linkedAddress linked + 666#64) (width : key.length = 4) :
    let v := Block.at666.out linked u
    Selected linked u (plan666 linked (payloadStart s input key)) v ∧
    v.reg 5#5 = name4 input.bytes key ∧
    v.pc = if wireRowBytes input.bytes key = KEY_UDP6
      then linkedAddress linked + 708#64 else linkedAddress linked + 814#64 := by
  obtain ⟨g0, v0⟩ := f.wire.at_key f.keyFit 0 (by omega)
  obtain ⟨g1, v1⟩ := f.wire.at_key f.keyFit 1 (by omega)
  obtain ⟨g2, v2⟩ := f.wire.at_key f.keyFit 2 (by omega)
  obtain ⟨g3, v3⟩ := f.wire.at_key f.keyFit 3 (by omega)
  rw [BitVec.add_zero] at g0 v0
  have g := f.constants.word 16 (by decide) (by decide)
  have check := f.constants.match16 f.keyFit width
  have run := ready666 f.image pc
    (by rw [f.keyArgs.ptr]; exact g0)
    (by rw [f.keyArgs.ptr]; exact g1)
    (by rw [f.keyArgs.ptr]; exact g2)
    (by rw [f.keyArgs.ptr]; exact g3)
    (by rw [f.keys]; exact g)
  obtain ⟨branch, _, data, _⟩ := values666 linked u
  have packed : (Block.at666.out linked u).reg 5#5 = name4 input.bytes key := by
    rw [data, f.keyArgs.ptr]
    simp only [Width.load, v0, v1, v2, v3, name4, pack4]
  refine ⟨selected666 run pc f.keyArgs.ptr f.keys, packed, branch.trans ?_⟩
  rw [← data, packed, f.keys]
  simp only [check, ne_eq, ite_not, pc, BitVec.add_assoc, BitVec.reduceAdd]

end Discv5.ENRDecode.RISCV64
