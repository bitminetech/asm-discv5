import ImportedProofs.Discv5OnPong.Retain

namespace Discv5.OnPong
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

open Reference.MsgField (EncodedTail recordAddress)
open Copy.ARM64 (readBytes readBytes_length)

variable {a : Query} {x : Item}

def ipRoot (l : Layout) (a : Query) := field l a 2

def Suitable (l : Layout) (a : Query) (m : Memory) :=
  ipRoot l a ≠ 0#64 ∧ m.read64 (ipRoot l a) = 1#64 ∧
    (width m (ipRoot l a) = 4#64 ∨ width m (ipRoot l a) = 16#64)

theorem Decoded.missing (h : Decoded m l a) (v : l.Valid d)
    (zero : ipRoot l a = 0#64) : ip a = none := by
  cases e : a.children[2]? with
  | none => simp [ip,e,bind,Option.bind]
  | some x => exact False.elim (h.field_nonzero v (r := 2) e zero)

theorem Decoded.present (h : Decoded m l a) (live : ipRoot l a ≠ 0#64) :
    ∃ x, a.children[2]? = some x ∧ (describe x).payload.length ≤ 1280 ∧
      Describes l m (ipRoot l a) x := by
  cases e : a.children[2]? with
  | none => exact False.elim (live (field_missing l (r := 2) e))
  | some x => exact ⟨x,rfl,h.child 2 x e⟩

theorem Decoded.bad_kind (h : Decoded m l a) (live : ipRoot l a ≠ 0#64)
    (bad : m.read64 (ipRoot l a) ≠ 1#64) : ip a = none := by
  obtain ⟨x,hit,_,info⟩ := h.present live
  cases x with
  | list => simp [ip,hit,bind,Option.bind]
  | bytes => exact False.elim (bad info.kind)

theorem Decoded.string (h : Decoded m l a) (live : ipRoot l a ≠ 0#64)
    (kind : m.read64 (ipRoot l a) = 1#64) :
    ∃ b, a.children[2]? = some (.bytes b) ∧
      (width m (ipRoot l a)).toNat = (MsgFinish.nativeBytes b).length ∧
      Describes l m (ipRoot l a) (.bytes b) := by
  obtain ⟨x,hit,small,info⟩ := h.present live
  cases x with
  | list =>
    have bad : (1 : Word) = 2 := kind.symm.trans info.kind
    contradiction
  | bytes b =>
    refine ⟨b,hit,?_,info⟩
    rw [info.size kind]
    change (MsgFinish.nativeBytes b).length ≤ 1280 at small
    change (BitVec.ofNat 64 (MsgFinish.nativeBytes b).length).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Decoded.bad_width (h : Decoded m l a) (live : ipRoot l a ≠ 0#64)
    (kind : m.read64 (ipRoot l a) = 1#64)
    (v4 : width m (ipRoot l a) ≠ 4#64) (v6 : width m (ipRoot l a) ≠ 16#64) :
    ip a = none := by
  obtain ⟨b,e,len,_⟩ := h.string live kind
  have bad : ¬ ((MsgFinish.nativeBytes b).length = 4 ∨ (MsgFinish.nativeBytes b).length = 16) := by
    rw [← len]
    exact fun h => h.elim (fun eq => v4 (BitVec.eq_of_toNat_eq eq))
      (fun eq => v6 (BitVec.eq_of_toNat_eq eq))
  simp only [ip,e,bind,Option.bind,if_neg bad]

theorem Decoded.usable (h : Decoded m l a) (v : l.Valid d) (ok : Suitable l a m) :
    ip a = some (payload l m (ipRoot l a)) ∧
      Within ⟨addr l m (ipRoot l a),(width m (ipRoot l a)).toNat⟩ l.scratch ∧
      ((payload l m (ipRoot l a)).length = 4 ∨ (payload l m (ipRoot l a)).length = 16) := by
  obtain ⟨live,kind,len⟩ := ok
  obtain ⟨b,e,size,info⟩ := h.string live kind
  have short : Short m (ipRoot l a) := by
    refine ⟨kind,?_⟩
    rcases len with eq|eq <;> rw [eq] <;> decide
  have bytes : payload l m (ipRoot l a) = MsgFinish.nativeBytes b := info.bytes short
  have right : (MsgFinish.nativeBytes b).length = 4 ∨ (MsgFinish.nativeBytes b).length = 16 := by
    rw [← size]
    rcases len with eq|eq <;> rw [eq] <;> decide
  rw [bytes]
  exact ⟨by simp only [ip,e,bind,Option.bind,if_pos right],info.bytes_in v short,right⟩

end Discv5.OnPong
