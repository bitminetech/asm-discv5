import ImportedProofs.Discv5HandleMessage.ARM64DecodeCall

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 400000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

open OnPong.ARM64 (CopyArgs CopyMapping Returned)
open RequestDispatch (Copied)
variable {u t : State} {dst src : Word} {n : Nat} {code : Address → Prop}
  {base : Address} {k : Site}


open PacketEncode (SameBytes)
variable {m : Arm64.Memory} {d : SendMessage.Input} {q : Word} {id : ByteArray}

structure CopySpace (l : Layout) (code : Address → Prop) (u : State) : Prop where
  free : ∀ a, code a → ¬l.scratch.Contains a
  aligned : u.sp.toNat % 16 = 0
  map : CopyMapping u code

def Transferred (l : Layout) (code : Address → Prop) (dst src : Word)
    (n : Nat) (u t : State) (xs : List Copy.ARM64.Observation) :=
  Copy.ARM64.Entry u ∧
    Copy.ARM64.Completed u t xs ∧ xs.length ≤ 7 * n + 4 ∧
      Returned u t ∧ Copied l code dst src n u.mem t.mem ∧
      (∀ e ∈ xs, Copy.ARM64.Granted u e)

theorem transferred (args : CopyArgs dst src n (moveCall base k s))
    (ranges : Ranges l dst src n)
    (live : s.status = .Running)
    (env : CopySpace l code (moveCall base k s)) :
    ∃ t xs, Transferred l code dst src n (moveCall base k s) t xs := by
  obtain ⟨entry,t,xs,path⟩ := move_progress args ranges env.free
    live env.aligned env.map
  exact ⟨t,xs,entry,path⟩

theorem transfer_body (v : l.Valid d) (h : Incoming l m plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (size : RLPDecode.Site.admits .message body)
    (args : CopyArgs ((encodedArea l).base+24) (inputStart l offset+1) body.size (moveCall base 28 s))
    (prior : SameBytes (stage l m body.size) (moveCall base 28 s).mem l.scratch)
    (live : s.status = .Running)
    (env : CopySpace l code (moveCall base 28 s)) :
    ∃ t xs, Transferred l code ((encodedArea l).base+24) (inputStart l offset+1)
        body.size (moveCall base 28 s) t xs ∧
      SameBytes (copied l m body) t.mem l.scratch ∧
      Retained l (moveCall base 28 s).mem t.mem := by
  obtain ⟨t,xs,path⟩ := transferred args (body_ranges v h split size.1) live env
  have bytes := path.2.2.2.2.1
  exact ⟨t,xs,path,body_agrees v h split size.1 prior bytes,body_retains v size bytes⟩

theorem transfer_id {rs : Array Rlp.Reference.Record} {rest : List EthLib.Serialization.Rlp.Item}
    (v : l.Valid d) (h : Identifier l m q body id) (bound : body.size ≤ 1279) (small : id.size ≤ 8)
    (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l m rs body) (root : Rlp.Reference.itemAt rs body 0 = .list (.bytes id :: rest))
    (args : CopyArgs (l.scratch.base+64) (OnPong.addr l m q) id.size (moveCall base 62 s))
    (prior : SameBytes (clear l m id.size) (moveCall base 62 s).mem l.scratch)
    (live : s.status = .Running)
    (env : CopySpace l code (moveCall base 62 s)) :
    ∃ t xs, Transferred l code (l.scratch.base+64) (OnPong.addr l m q)
        id.size (moveCall base 62 s) t xs ∧
      Stored l t.mem body id rest ∧
      Retained l (moveCall base 62 s).mem t.mem := by
  obtain ⟨t,xs,path⟩ := transferred args (id_ranges v h bound small) live env
  have bytes := path.2.2.2.2.1
  have liveID := id_agrees v h bound small prior bytes
  exact ⟨t,xs,path,stored v small parsed data root liveID,id_retains v small bytes⟩

end Discv5.HandleMessage.ARM64
