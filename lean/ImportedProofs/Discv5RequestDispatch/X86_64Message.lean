import Equal.Discv5RequestMessageX86_64
import Equal.Discv5SendMessageX86_64
import ImportedProofs.Discv5Reply.X86_64Read
import ImportedProofs.Discv5RequestDispatch.Read

namespace Discv5.RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : Layout} {i : Input} {q : Word}
variable {auth : MsgFinish.X86_64.Authority}

theorem fixed_message {xs} (en : RequestMessage.X86_64.Entry auth s) (run : RequestMessage.X86_64.completed s t xs) :
    fixedRegs t = fixedRegs s := by
  have fixed := congrArg fixedRegs (X86_64.discv5_request_message.equal.abi auth s t xs en run).2.1
  exact fixed

theorem pair_eq (s : Cpu) (q : Word) :
    (s.mem.readSize .w q).truncate 16 = pairAt (byteView s.mem) q := by
  have combine (a b : BitVec 8) :
      (((((0#64 <<< 8) ||| a.setWidth 64) <<< 8) ||| b.setWidth 64).truncate 16) = a ++ b := by
    simp only [BitVec.truncate_eq_setWidth,BitVec.zero_shiftLeft,BitVec.zero_or,
      ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or,
      BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 64),BitVec.setWidth_eq]
  exact combine (s.mem.read (q+1)) (s.mem.read q)

theorem read_table (addr : RequestMessage.X86_64.request s = q) :
    RequestMessage.X86_64.distances s = tableAt (byteView s.mem) q := by
  unfold RequestMessage.X86_64.distances RequestMessage.X86_64.distanceCount tableAt
  rw [addr]
  apply congrArg₂ List.map _ rfl
  funext j
  unfold RequestMessage.X86_64.distanceWord RequestMessage.X86_64.distanceAddress; rw [addr]
  exact pair_eq s _

theorem output {xs} (en : RequestMessage.X86_64.Entry auth s) (run : RequestMessage.X86_64.completed s t xs)
    (work : RequestMessage.X86_64.scratch s = l.scratch.base) (addr : RequestMessage.X86_64.request s = q)
    (src : Reply.Before (byteView s.mem) l i)
    (ok : (readSlot (byteView s.mem) l q).Valid) (v : l.Valid i) (off : l.messageOffset = 24)
    (frame : Reply.Stable l (byteView s.mem) (byteView t.mem)) :
    SendMessage.Inputs (byteView t.mem) l ((readSlot (byteView s.mem) l q).packet i) ∧
    (byteView t.mem).read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes ∧
    (byteView t.mem).read64 (l.actions.base+8) = 24 := by
  obtain ⟨bytes,enc,read⟩ := X86_64.discv5_request_message.equal.reference auth s t xs en run
  unfold RequestMessage.X86_64.destination at read
  rw [work,Reply.X86_64.bytes_view] at read
  apply Wire.ready _ ok v off src frame (bytes := bytes) _ read
  unfold RequestMessage.X86_64.resultBytes RequestMessage.X86_64.requestIdValue RequestMessage.X86_64.requestType RequestMessage.X86_64.sequence RequestMessage.X86_64.context at enc
  have ctx : (byteView s.mem).read64 (l.scratch.base+8#64) = l.state := src.state
  rw [read_table addr,work,addr,byteView_read64,byteView_read64,byteView_read64,ctx] at enc
  exact enc

end Discv5.RequestDispatch.X86_64
