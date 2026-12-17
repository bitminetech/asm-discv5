import ImportedProofs.Discv5NodesSend.X86_64Host

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

variable {base stop : Address} {u : Cpu} {xs ys : List Access}

theorem Replay.segment_unique (left : Replay base stop s xs t)
    (right : Replay base stop s ys u) (size : xs.length = ys.length) : t = u ∧ xs = ys := by
  induction left generalizing ys with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => simp at size
  | next _ _ fetch _ ih =>
    cases right with
    | done => simp at size
    | next _ _ fetch' tail =>
      rw [fetch] at fetch'
      cases fetch'
      have h := ih tail (Nat.succ.inj size)
      exact ⟨h.1,congrArg (_ :: ·) h.2⟩

open Discv5.NodeAdd.X86_64 (continuation spillAddress spillRegister Nonvolatile platformState)

theorem restore_frame (o : Start l i r code initial)
    (same : SameBytes (byteView (frameState initial).mem) (byteView s.mem) (outer l)) :
    (∀ j < 6, s.mem.readSize .q (spillAddress initial (j+1)) = initial.regs.get (spillRegister j)) ∧
    s.mem.readSize .q initial.regs.rsp = continuation initial := by
  have area : outer l = ⟨initial.regs.rsp-56#64,64⟩ := o.parent
  have top : initial.regs.rsp.toNat + 8 ≤ 2^64 := by
    have valid := o.space.outer_valid
    rw [area] at valid
    have lo : (initial.regs.rsp-56#64).toNat = initial.regs.rsp.toNat - 56 :=
      BitVec.toNat_sub_of_le o.entry.stackLower
    simp only [Crypto.Baseline.Region.Valid] at valid
    have := o.entry.stackLower
    omega
  obtain ⟨words,link⟩ := saved_after (m := (frameState initial).mem) o.entry
    (fun _ _ => rfl) (fun _ _ => rfl) top
  rw [area] at same
  constructor
  · intro j hj
    have addr : initial.regs.rsp-56#64+BitVec.ofNat 64 (56-8*(j+1)) =
        spillAddress initial (j+1) := by
      unfold spillAddress
      have eq : 56#64 = BitVec.ofNat 64 (56-8*(j+1)) + BitVec.ofNat 64 (8*(j+1)) := by
        rw [← BitVec.ofNat_add,show 56-8*(j+1)+8*(j+1) = 56 by omega]
      rw [eq,BitVec.add_comm (BitVec.ofNat 64 (56-8*(j+1))),← BitVec.sub_sub,BitVec.sub_add_cancel]
    have keep := same.word (56-8*(j+1)) (by change 56-8*(j+1)+8 ≤ 64; omega)
    dsimp only at keep
    rw [addr,← byteView_read64,← byteView_read64] at keep
    exact keep.trans (words j hj)
  · have keep := same.word 56 (by change 56+8 ≤ 64; decide)
    change (byteView s.mem).read64 (initial.regs.rsp-56#64+56#64) =
      (byteView (frameState initial).mem).read64 (initial.regs.rsp-56#64+56#64) at keep
    rw [BitVec.sub_add_cancel,← byteView_read64,← byteView_read64] at keep
    exact keep.trans link

end Discv5.NodesSend.X86_64
