import ImportedProofs.Discv5HandleMessage.X86_64DecodeCall

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 400000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

open OnPong.X86_64 (CopyArgs CopyMapping Returned)
open RequestDispatch (Copied)
variable {u t : Cpu} {dst src : Word} {n : Nat} {code : Address → Prop}
  {g : Copy.X86_64.Grants} {base : Address} {k : Site}


open PacketEncode (SameBytes)
variable {m : Arm64.Memory} {d : SendMessage.Input} {q : Word} {id : ByteArray}

structure CopySpace (g : Copy.X86_64.Grants) (l : Layout) (code : Address → Prop) (u : Cpu) : Prop where
  free : ∀ a, code a → ¬l.scratch.Contains a
  direction : u.flags.df = false
  aligned : u.regs.rsp.toNat % 16 = 8
  valid : (Copy.X86_64.stack u).Valid
  separate : ∀ q, (Copy.X86_64.stack u).Contains q → ¬l.scratch.Contains q
  map : CopyMapping g u code

def Transferred (g : Copy.X86_64.Grants) (l : Layout) (code : Address → Prop) (dst src : Word)
    (n : Nat) (u t : Cpu) (xs : List Copy.X86_64.Observation) :=
  Copy.X86_64.Entry g u ∧
    Copy.X86_64.Completed u t xs ∧ xs.length ≤ 7 * n + 4 ∧
      Returned u t ∧ Copied l code dst src n (byteView u.mem) (byteView t.mem) ∧
      (∀ e ∈ xs, Copy.X86_64.Granted g u e)

theorem transferred (args : CopyArgs dst src n (moveCall base k s))
    (ranges : Ranges l dst src n)
    (live : s.ms = none)
    (env : CopySpace g l code (moveCall base k s)) :
    ∃ t xs, Transferred g l code dst src n (moveCall base k s) t xs := by
  obtain ⟨entry,t,xs,path⟩ := move_progress args ranges env.free
    live env.direction env.aligned env.valid env.separate env.map
  exact ⟨t,xs,entry,path⟩

theorem transfer_body (v : l.Valid d) (h : Incoming l m plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (size : RLPDecode.Site.admits .message body)
    (args : CopyArgs ((encodedArea l).base+24) (inputStart l offset+1) body.size (moveCall base 23 s))
    (prior : SameBytes (stage l m body.size) (byteView (moveCall base 23 s).mem) l.scratch)
    (live : s.ms = none)
    (env : CopySpace g l code (moveCall base 23 s)) :
    ∃ t xs, Transferred g l code ((encodedArea l).base+24) (inputStart l offset+1)
        body.size (moveCall base 23 s) t xs ∧
      SameBytes (copied l m body) (byteView t.mem) l.scratch ∧
      Retained l (byteView (moveCall base 23 s).mem) (byteView t.mem) := by
  obtain ⟨t,xs,path⟩ := transferred args (body_ranges v h split size.1) live env
  have bytes := path.2.2.2.2.1
  exact ⟨t,xs,path,body_agrees v h split size.1 prior bytes,body_retains v size bytes⟩

theorem transfer_id {rs : Array Rlp.Reference.Record} {rest : List EthLib.Serialization.Rlp.Item}
    (v : l.Valid d) (h : Identifier l m q body id) (bound : body.size ≤ 1279) (small : id.size ≤ 8)
    (parsed : RLPDecode.reference .message body = .ok rs)
    (data : Table l m rs body) (root : Rlp.Reference.itemAt rs body 0 = .list (.bytes id :: rest))
    (args : CopyArgs (l.scratch.base+64) (OnPong.addr l m q) id.size (moveCall base 51 s))
    (prior : SameBytes (clear l m id.size) (byteView (moveCall base 51 s).mem) l.scratch)
    (live : s.ms = none)
    (env : CopySpace g l code (moveCall base 51 s)) :
    ∃ t xs, Transferred g l code (l.scratch.base+64) (OnPong.addr l m q)
        id.size (moveCall base 51 s) t xs ∧
      Stored l (byteView t.mem) body id rest ∧
      Retained l (byteView (moveCall base 51 s).mem) (byteView t.mem) := by
  obtain ⟨t,xs,path⟩ := transferred args (id_ranges v h bound small) live env
  have bytes := path.2.2.2.2.1
  have liveID := id_agrees v h bound small prior bytes
  exact ⟨t,xs,path,stored v small parsed data root liveID,id_retains v small bytes⟩

end Discv5.HandleMessage.X86_64
