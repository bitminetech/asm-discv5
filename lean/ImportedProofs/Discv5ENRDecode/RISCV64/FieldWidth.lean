import ImportedProofs.Discv5ENRDecode.RISCV64.SecpName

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

theorem size_ne (x : Nat) (bound : x ≤ 300) (y : Nat) (small : y ≤ 300) :
    Branch.taken .ne (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = true ↔ x ≠ y := by
  apply branch_mismatch
  constructor
  · intro h
    have eq := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2^64 by omega),
      Nat.mod_eq_of_lt (show y < 2^64 by omega)] at eq
  · intro h; rw [h]

theorem FieldAt.key_bound (f : FieldAt linked s u input key value) : key.length ≤ 300 := by
  have := f.keyFit
  have := f.small
  omega

theorem FieldAt.value_bound (f : FieldAt linked s u input key value) : value.length ≤ 300 := by
  have := f.valFit
  have := f.small
  omega

theorem FieldAt.test538 (f : FieldAt linked s u input key value) (pc : u.pc = linkedAddress linked + 538#64) :
    let v := Block.at538.out linked u
    Selected linked u (plan538 linked) v ∧ v.pc =
      if key.length = 3 then linkedAddress linked + 544#64 else linkedAddress linked + 660#64 := by
  refine ⟨selected538 (ready538 f.image pc) pc, (values538 linked u).1.trans ?_⟩
  rw [f.keyArgs.width]
  simp only [size_ne _ f.key_bound 3 (by decide), ne_eq, ite_not, pc, BitVec.add_assoc, BitVec.reduceAdd]

theorem FieldAt.test660 (f : FieldAt linked s u input key value) (pc : u.pc = linkedAddress linked + 660#64) :
    let v := Block.at660.out linked u
    Selected linked u (plan660 linked) v ∧ v.pc =
      if key.length = 4 then linkedAddress linked + 666#64 else linkedAddress linked + 752#64 := by
  refine ⟨selected660 (ready660 f.image pc) pc, (values660 linked u).1.trans ?_⟩
  rw [f.keyArgs.width]
  simp only [size_ne _ f.key_bound 4 (by decide), ne_eq, ite_not, pc, BitVec.add_assoc, BitVec.reduceAdd]

theorem FieldAt.test752 (f : FieldAt linked s u input key value) (pc : u.pc = linkedAddress linked + 752#64) :
    let v := Block.at752.out linked u
    Selected linked u (plan752 linked) v ∧ v.pc =
      if key.length = 9 then linkedAddress linked + 758#64 else linkedAddress linked + 814#64 := by
  refine ⟨selected752 (ready752 f.image pc) pc, (values752 linked u).1.trans ?_⟩
  rw [f.keyArgs.width]
  simp only [size_ne _ f.key_bound 9 (by decide), ne_eq, ite_not, pc, BitVec.add_assoc, BitVec.reduceAdd]

theorem FieldAt.test466 (f : FieldAt linked s u input key value) (pc : u.pc = linkedAddress linked + 466#64) :
    let v := Block.at466.out linked u
    Selected linked u (plan466 linked) v ∧ v.pc =
      if value.length = 2 then linkedAddress linked + 472#64 else linkedAddress linked + 1004#64 := by
  refine ⟨selected466 (ready466 f.image pc) pc, (values466 linked u).1.trans ?_⟩
  rw [f.len]
  simp only [size_ne _ f.value_bound 2 (by decide), ne_eq, ite_not, pc, BitVec.add_assoc, BitVec.reduceAdd]

theorem FieldAt.test506 (f : FieldAt linked s u input key value) (pc : u.pc = linkedAddress linked + 506#64) :
    let v := Block.at506.out linked u
    Selected linked u (plan506 linked) v ∧ v.pc =
      if value.length = 4 then linkedAddress linked + 512#64 else linkedAddress linked + 814#64 := by
  refine ⟨selected506 (ready506 f.image pc) pc, (values506 linked u).1.trans ?_⟩
  rw [f.len]
  simp only [size_ne _ f.value_bound 4 (by decide), ne_eq, ite_not, pc, BitVec.add_assoc, BitVec.reduceAdd]

theorem FieldAt.test628 (f : FieldAt linked s u input key value) (pc : u.pc = linkedAddress linked + 628#64) :
    let v := Block.at628.out linked u
    Selected linked u (plan628 linked) v ∧ v.pc =
      if value.length = 16 then linkedAddress linked + 634#64 else linkedAddress linked + 814#64 := by
  refine ⟨selected628 (ready628 f.image pc) pc, (values628 linked u).1.trans ?_⟩
  rw [f.len]
  simp only [size_ne _ f.value_bound 16 (by decide), ne_eq, ite_not, pc, BitVec.add_assoc, BitVec.reduceAdd]

theorem FieldAt.test788 (f : FieldAt linked s u input key value) (pc : u.pc = linkedAddress linked + 788#64) :
    let v := Block.at788.out linked u
    Selected linked u (plan788 linked) v ∧ v.pc =
      if value.length = 33 then linkedAddress linked + 796#64 else linkedAddress linked + 1004#64 := by
  refine ⟨selected788 (ready788 f.image pc) pc, (values788 linked u).1.trans ?_⟩
  rw [f.len]
  simp only [size_ne _ f.value_bound 33 (by decide), ne_eq, ite_not, pc, BitVec.add_assoc, BitVec.reduceAdd]

end Discv5.ENRDecode.RISCV64
