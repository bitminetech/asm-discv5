import ImportedProofs.Discv5OnPong.Emit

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

open LookupAdvance (Unchanged lookupArea)
open RequestEnd (nodeAreaAt node_inside)

variable {code : Address → Prop}

theorem observation_size {obs : Observation} (ok : observation a = some obs) :
    obs.bytes.length = 4 ∨ obs.bytes.length = 16 := by
  unfold observation ip at ok
  cases e : a.children[2]? with
  | none => simp [e,bind,Option.bind] at ok
  | some item =>
    cases item with
    | list => simp [e,bind,Option.bind] at ok
    | bytes b =>
      by_cases yes : (MsgFinish.nativeBytes b).length = 4 ∨ (MsgFinish.nativeBytes b).length = 16
      · cases val : number a 3 with
        | none => simp only [e,yes,if_true,bind,Option.bind,val] at ok; contradiction
        | some port =>
          simp only [e,yes,if_true,bind,Option.bind,val] at ok
          split at ok
          · cases ok
            exact yes
          · contradiction
      · simp [e,yes,bind,Option.bind] at ok

theorem Publication.keep (h : Publication l i d m n) (v : l.Valid d) (eq : Unchanged l n t) :
    Publication l i d m t := by
  cases h with
  | skipped no frame =>
    exact .skipped no (fun q hit => (eq q hit).trans (frame q hit))
  | sent obs seen update out =>
    have size := observation_size seen
    have sub := (slot_in v update.room).1
    have stable : SameBytes n t (slot l d) :=
      ⟨sub.1,fun z hit => eq z (.inr (.inr (sub.2 z hit)))⟩
    have octet (k : Nat) (lt : k < 80) := stable.octet k lt
    obtain ⟨hdr,port,family,ip,pad,sender⟩ := out
    exact .sent obs seen (update.keep v eq) ⟨fun j hj => (octet j (by omega)).trans (hdr j hj),
      (stable.word 16 (by change 16+8 ≤ 80; decide)).trans port,
      (stable.word 24 (by change 24+8 ≤ 80; decide)).trans family,
      fun j hj => (octet _ (by omega)).trans (ip j hj),
      fun j lo hi => (octet _ (by omega)).trans (pad j lo hi),
      fun j hj => (octet _ (by omega)).trans (sender j hj)⟩

theorem target_stack (l : Layout) :
    (sendLayout l).sp = LookupStart.top l - BitVec.ofNat 64 l.linkBytes := rfl

end Discv5.OnPong
