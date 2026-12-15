import ImportedProofs.Discv5ENRDecode.RISCV64.FieldSelect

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

def leadingValid (wire : ByteArray) (row : Record) :=
  row.length = 0 ∨ wire.data[row.offset]! ≠ 0

def canonicalPort (wire : ByteArray) (value : Record) := value.length ≤ 2 ∧ leadingValid wire value

instance (wire : ByteArray) (value : Record) : Decidable (canonicalPort wire value) := by
  unfold canonicalPort leadingValid
  infer_instance

theorem FieldAt.empty (f : FieldAt linked s u input key value) :
    Branch.taken .eq (u.reg 7#5) 0#64 = true ↔ value.length = 0 := by
  have bound := f.value_bound
  rw [f.len]
  simp only [Branch.taken, beq_iff_eq, ← nat_zero, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show value.length < 2^64 by omega)]

def portPlan576 (linked : LinkedImage) (s : CPU) (input : ByteList) (value : Record) : Plan :=
  let start := plan576 linked
  let both := start +++ plan582 linked
  if 2 < value.length then start
  else if value.length = 0 then both else both +++ plan586 linked (payloadStart s input value)

theorem FieldAt.port576 (f : FieldAt linked s u input key value)
    (pc : u.pc = linkedAddress linked + 576#64) :
    ∃ v, Selected linked u (portPlan576 linked s input value) v ∧
      v.pc = if canonicalPort input.bytes value then linkedAddress linked + 594#64
        else linkedAddress linked + 814#64 := by
  have first := selected576 (ready576 f.image pc) pc
  have next := (values576 linked u).1
  have gt := width_ltu (show 2#64 = BitVec.ofNat 64 2 from rfl) f.len (by decide) f.value_bound
  simp only [gt, pc, BitVec.add_assoc, BitVec.reduceAdd] at next
  by_cases wide : 2 < value.length
  · have no : ¬canonicalPort input.bytes value := fun h => Nat.not_lt_of_ge h.1 wide
    simp only [portPlan576, if_pos wide, if_neg no]
    exact ⟨_, first, next.trans (if_pos wide)⟩
  rw [if_neg wide] at next
  have mid := f.keep first
  have second := selected582 (ready582 first.image next) next
  have branch := (values582 linked (Block.at576.out linked u)).1
  simp only [mid.empty, next, BitVec.add_assoc, BitVec.reduceAdd] at branch
  have both := first.join second
  by_cases z : value.length = 0
  · have ok : canonicalPort input.bytes value := ⟨Nat.le_of_not_gt wide, .inl z⟩
    simp only [portPlan576, if_neg wide, if_pos z, if_pos ok]
    exact ⟨_, both, branch.trans (if_pos z)⟩
  rw [if_neg z] at branch
  have here := f.keep both
  obtain ⟨grant, byte⟩ := here.wire.at_key f.valFit 0 (by omega)
  rw [BitVec.add_zero] at grant byte
  have run := ready586 here.image branch (by rw [here.ptr]; exact grant)
  have last := selected586 run branch here.ptr
  simp only [portPlan576, if_neg wide, if_neg z]
  refine ⟨_, both.join last, (values586 linked _).1.trans ?_⟩
  rw [here.ptr]
  simp only [byte_zero _ _ _ byte, Nat.add_zero, branch, BitVec.add_assoc, BitVec.reduceAdd]
  simp [canonicalPort, leadingValid, z, Nat.le_of_not_gt wide]

def portPlan708 (linked : LinkedImage) (s : CPU) (input : ByteList) (value : Record) : Plan :=
  let start := plan708 linked
  let both := start +++ plan714 linked
  if 2 < value.length then start
  else if value.length = 0 then both else both +++ plan718 linked (payloadStart s input value)

theorem FieldAt.port708 (f : FieldAt linked s u input key value)
    (pc : u.pc = linkedAddress linked + 708#64) :
    ∃ v, Selected linked u (portPlan708 linked s input value) v ∧
      v.pc = if canonicalPort input.bytes value then linkedAddress linked + 726#64
        else linkedAddress linked + 814#64 := by
  have first := selected708 (ready708 f.image pc) pc
  have next := (values708 linked u).1
  have gt := width_ltu (show 2#64 = BitVec.ofNat 64 2 from rfl) f.len (by decide) f.value_bound
  simp only [gt, pc, BitVec.add_assoc, BitVec.reduceAdd] at next
  by_cases wide : 2 < value.length
  · have no : ¬canonicalPort input.bytes value := fun h => Nat.not_lt_of_ge h.1 wide
    simp only [portPlan708, if_pos wide, if_neg no]
    exact ⟨_, first, next.trans (if_pos wide)⟩
  rw [if_neg wide] at next
  have mid := f.keep first
  have second := selected714 (ready714 first.image next) next
  have branch := (values714 linked (Block.at708.out linked u)).1
  simp only [mid.empty, next, BitVec.add_assoc, BitVec.reduceAdd] at branch
  have both := first.join second
  by_cases z : value.length = 0
  · have ok : canonicalPort input.bytes value := ⟨Nat.le_of_not_gt wide, .inl z⟩
    simp only [portPlan708, if_neg wide, if_pos z, if_pos ok]
    exact ⟨_, both, branch.trans (if_pos z)⟩
  rw [if_neg z] at branch
  have here := f.keep both
  obtain ⟨grant, byte⟩ := here.wire.at_key f.valFit 0 (by omega)
  rw [BitVec.add_zero] at grant byte
  have run := ready718 here.image branch (by rw [here.ptr]; exact grant)
  have last := selected718 run branch here.ptr
  simp only [portPlan708, if_neg wide, if_neg z]
  refine ⟨_, both.join last, (values718 linked _).1.trans ?_⟩
  rw [here.ptr]
  simp only [byte_zero _ _ _ byte, Nat.add_zero, branch, BitVec.add_assoc, BitVec.reduceAdd]
  simp [canonicalPort, leadingValid, z, Nat.le_of_not_gt wide]

end Discv5.ENRDecode.RISCV64
