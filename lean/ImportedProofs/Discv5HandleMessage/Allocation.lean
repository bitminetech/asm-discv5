import ImportedProofs.Discv5OnNodes.Loop
import ImportedProofs.Discv5HandleMessage.Directory

namespace Discv5.HandleMessage
open Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp (Item decode)
open Reference.MsgField (subtreeRecords childrenRecords EncodedTail recordAddress)
open SendMessage (Layout Word)
open Arm64 (Memory)
open Copy.ARM64 (readBytes readBytes_length)
open MsgFinish (nativeBytes)

set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

variable {l : Layout} {m : Memory} {rs : Array Record} {body : ByteArray} {j : Nat}
  {x : Item} {xs : List Item}

open Crypto.Baseline (Region Address)
variable {d : SendMessage.Input} {n : Memory} {id : ByteArray} {b : Directory}
  {code : Address → Prop}

/-- Stack allocation ends at the dispatcher's pre-call stack pointer.
    The architecture-specific return slot occupies its high end. -/
structure FrameAt (frame : Region) (caller : Word) : Prop where
  extent : caller.toNat = frame.base.toNat + frame.bytes
  aligned : caller.toNat % 16 = 0

theorem FrameAt.save {r : Region} {sp u : Word} (a : FrameAt r sp)
    (len ret : Nat) (sz : r.bytes = len + ret) (call : u = sp - BitVec.ofNat 64 ret) :
    len ≤ u.toNat ∧ u - BitVec.ofNat 64 len = r.base ∧
      ∀ q, (Region.mk (u - BitVec.ofNat 64 len) len).Contains q → r.Contains q := by
  have hi := a.extent
  have eq : u.toNat = r.base.toNat + len := by
    rw [call,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show ret < 2^64 by omega)]
    omega
  have base : u - BitVec.ofNat 64 len = r.base := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show len < 2^64 by omega)]
    omega
  refine ⟨by omega,base,?_⟩
  rw [base]
  intro q hit
  exact ⟨hit.1,lt_of_lt_of_le hit.2 (Nat.add_le_add_left (by omega : len ≤ r.bytes) _)⟩

structure ReplyRoom (l : Layout) (d : SendMessage.Input) (r : Reply.Request)
    (code : Word → Prop) : Prop where
  area : Reply.Space l d r (OnPing.loan l code)
  extent : l.sp.toNat + (Reply.upper l).bytes + l.linkBytes + (OnPing.outer l).bytes ≤ 2^64
  separate : ∀ q, code q → ¬ (OnPing.outer l).Contains q

theorem ping_space (data : Stored l n body id xs)
    (room : ReplyRoom l d (OnPing.response (pingInput l m d id)) code) :
    OnPing.Space l d (pingInput l m d id) code :=
  ⟨by change (nativeBytes id).length ≤ 8; rw [native_size]; exact data.small,
    rfl,room.area,room.extent,room.separate⟩

theorem talk_space (data : Stored l n body id xs)
    (room : ReplyRoom l d (OnTalkReq.response (nativeBytes id)) code) :
    OnTalkReq.Space l d (nativeBytes id) code :=
  ⟨by rw [native_size]; exact data.small,room.area,room.extent,room.separate⟩

theorem active_preserved {r s : OnAddNode.Reader}
    (old : OnNodes.Views r m) (now : OnNodes.Views s n)
    (v : l.Valid d) (needs : Needs l m d b id xs .nodes)
    (held : Retained l m n) :
    OnNodes.activeRow s l (nodesInput l m d b id xs) =
      OnNodes.activeRow r l (nodesInput l m d b id xs) := by
  obtain ⟨_,_,_,limit⟩ := needs
  exact OnNodes.active_keep nodes_index old now limit
    (fun k => held.state.inside (LookupAdvance.lookup_inside v k))

end Discv5.HandleMessage
