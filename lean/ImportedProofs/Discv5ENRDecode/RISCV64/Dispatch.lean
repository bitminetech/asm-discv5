import ImportedProofs.Discv5ENRDecode.RISCV64.FieldDecision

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


def action (input : ByteList) (key value : Record) : Action :=
  if value.kind = .bytes then byteAction input (wireRowBytes input.bytes key) value else .ignore

def dispatchPlan (linked : LinkedImage) (s : CPU) (input : ByteList) (key value : Record) : Plan :=
  if value.kind = .bytes then selectPlan linked s input key +++
    decidePlan linked s input (wireRowBytes input.bytes key) value
  else ⟨0, []⟩

theorem decision_bound (linked : LinkedImage) (s : CPU) (input : ByteList) (name : ByteArray)
    (value : Record) : (decidePlan linked s input name value).steps ≤ 8 := by
  unfold decidePlan
  split_ifs
  · unfold identityPlan
    split <;> simp only [Plan.join, plan466, plan472] <;> decide
  · exact show 2 ≤ 8 by decide
  · unfold portPlan576
    split_ifs <;> simp only [Plan.join, plan576, plan582, plan586] <;> decide
  · exact show 2 ≤ 8 by decide
  · unfold portPlan708
    split_ifs <;> simp only [Plan.join, plan708, plan714, plan718] <;> decide
  · exact show 2 ≤ 8 by decide
  · exact show 0 ≤ 8 by decide

theorem dispatch_bound (linked : LinkedImage) (s : CPU) (input : ByteList) (key value : Record) :
    (dispatchPlan linked s input key value).steps ≤ 87 := by
  unfold dispatchPlan
  split
  · exact Nat.add_le_add (selection_bound linked s input key) (decision_bound linked s input _ value)
  · exact Nat.zero_le _

theorem Reading.dispatch (r : Reading linked s input rows u) (exit : valueExit linked s u input key value)
    (consts : Literals linked u) (wire : Wire s u input) (k : key.offset + key.length ≤ input.bytes.size)
    (val : value.kind = .bytes → value.offset + value.length ≤ input.bytes.size) (small : input.bytes.size ≤ 300) :
    ∃ v, Selected linked u (dispatchPlan linked s input key value) v ∧
      v.pc = Action.pc linked (action input key value) ∧ Reading linked s input rows v ∧
      (value.kind = .bytes → FieldAt linked s v input key value) := by
  by_cases bytes : value.kind = .bytes
  · rw [valueExit, if_pos bytes] at exit
    have f : FieldAt linked s u input key value :=
      ⟨r.image, consts, wire, exit.keyArgs, exit.ptr, exit.len, exit.keys, k, val bytes, small⟩
    obtain ⟨t, first, pc⟩ := f.select exit.pc
    obtain ⟨v, last, next⟩ := (f.keep first).decide_field _ pc
    have run := first.join last
    simp only [dispatchPlan, action, if_pos bytes]
    exact ⟨_, run, next, ⟨run.image, run.pair.cursor r.cursor, r.data.keep run.mem⟩, fun _ => f.keep run⟩
  · rw [valueExit, if_neg bytes] at exit
    simp only [dispatchPlan, action, if_neg bytes]
    exact ⟨_, Selected.stay r.image, exit, r, fun h => False.elim (bytes h)⟩

end Discv5.ENRDecode.RISCV64
