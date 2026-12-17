import Proofs.Discv5LogDistanceEthLib
import ImportedProofs.Discv5OnFindNode.Patch

namespace Discv5.OnFindNode
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open SendMessage (Within offset_within offsets_apart offset_nat workPrefix)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open NodesSend (selectorAt)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {q : Word} {k j : Nat}

open NodesPack (outer Unchanged)

variable {code : Address → Prop} {w : Word} {ds : List Nat} {ys : List Selector}

abbrev num (n : Nat) : Word := BitVec.ofNat 64 n

theorem num_nat (fit : j ≤ 1280) : (num j).toNat = j :=
  Nat.mod_eq_of_lt (by omega)

theorem num_add (j k : Nat) : num j + num k = num (j+k) :=
  (BitVec.ofNat_add _ _).symm

theorem num_inc (j : Nat) : num j + 1 = num (j+1) := num_add j 1

theorem end_index {a : Query} {xs : List Item} (ok : operands a = some xs) :
    num (first a) + num (1+childrenRecords xs) = num (limit a) := by
  rw [num_add,limit_eq ok,Nat.add_assoc]

theorem valid_value {v : Nat} (h : Valid ds) (hit : ds[j]? = some v) : v ≤ 256 :=
  h.range v (List.mem_of_getElem? hit)

theorem peer_range (i : Input) (j : Nat) : distance i j ≤ 256 :=
  LogDistance.reference_le_256 _ _

theorem request_count (l : Layout) (i : Input) (ok : selected i = some ys) (w : Word) :
    (request l i w).hi = num ys.length := by
  simp only [NodesSend.Request.hi,NodesSend.Request.stop,request,ok,Option.getD_some,
    List.length_map,Nat.zero_add]

theorem no_list (i : Input) (miss : operands i.query = none) : selected i = none := by
  rw [selected_eq,accepted,descriptors,miss]
  rfl

theorem scalar_flag {z : Item} : (if (scalar z).isSome then 1#64 else 0#64) = 0 ↔
    scalar z = none := by
  cases scalar z <;> simp

end Discv5.OnFindNode
