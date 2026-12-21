import ImportedProofs.Secp256k1Sign.InitStaging
import ImportedProofs.Secp256k1Sign.InitSeed

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1 (Fn Point)
open RecordBuild (stateAt StateInput)
open RecordBuild.Change (Rows Sequence Same window ReadByte tableByte encoded_count)
open Discv5.Baseline (Address)
open Arm64 (Memory)

set_option maxRecDepth 28000
set_option maxHeartbeats 1900000
attribute [local irreducible] Point.mul RecordBuild.reference

def stage (c : Config) (d : Fn) := (start c d ByteArray.empty).staged c

theorem stage_wire (c : Config) (d : Fn) (wire : ByteArray) :
    stage c d = (start c d wire).staged c := rfl

variable {m : Memory} {p : Address} {c : Config} {d : Fn}

theorem stage_key (h : Same (stateAt m p) (stage c d)) :
    Slice m p 32 (octet c.key.toArray) := by
  intro i hi
  change stateAt m p i = _
  rw [h i (by omega),stage,Node.staged,tableByte,if_neg (by omega),if_neg (by omega),
    Node.fields,if_pos hi]
  rfl

theorem stage_sequence (h : Same (stateAt m p) (stage c d)) :
    Sequence (stateAt m p) c.seq := by
  intro j hj
  rw [h _ (by omega),stage,Node.staged,tableByte,if_neg (by omega),if_neg (by omega),
    Node.fields,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_pos (by omega),show 104+j-104 = j by omega]
  rfl

theorem stage_count (ok : c.scalar = some d) (h : Same (stateAt m p) (stage c d)) :
    (m.read64 (p + 496)).toNat = (c.record d).entries.length := by
  have encoded : m.read64 (p + 496) = BitVec.ofNat 64 (c.record d).entries.length := by
    apply encoded_count
    intro j hj
    rw [h _ (by omega),stage,Node.staged,tableByte,if_pos (by omega),
      show 496+j-496 = j by omega,(table_exact ok ByteArray.empty).2]
    rfl
  have small := (room ok).2.1
  rw [encoded,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem build_input {read : ReadByte} (ok : c.scalar = some d)
    (h : Same (stateAt m p) (stage c d)) (rows : Rows read p (c.record d).entries)
    (keep : ∀ j, 496 ≤ j → j < 2040 → window read p j = stateAt m p j) :
    StateInput m p (c.record d) c.key := by
  have valid := (ordered ok).1
  exact ⟨valid,(stage_key h).octets,(stage_sequence h).word,stage_count ok h,rows.table_slot valid keep⟩

end Discv5.Init
