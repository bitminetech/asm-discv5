import ImportedProofs.Discv5SendMessage.X86_64Finish
import ImportedProofs.Discv5SendMessage.Vault
import Proofs.Discv5SendMessageX86_64Status
import Proofs.Discv5SendMessageX86_64Saved

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Discv5.NodeAdd.X86_64 (continuation spillAddress spillRegister Nonvolatile platformState)
variable {l : Layout} {i : Input} {initial s : Cpu}

theorem restore_frame (entry : SaveEntry initial) (v : l.Valid i)
    (arch : l.isa = .x86_64) (base : l.sp = initial.regs.rsp)
    (same : SameBytes (byteView (frameState initial).mem) (byteView s.mem) l.savedArea) :
    (∀ j < 6, s.mem.readSize .q (spillAddress initial (j+1)) = initial.regs.get (spillRegister j)) ∧
    s.mem.readSize .q initial.regs.rsp = continuation initial := by
  have area : l.savedArea = ⟨initial.regs.rsp-48#64,56⟩ := by
    unfold Layout.savedArea Layout.saveDepth Layout.linkBytes
    rw [arch,base]
    rfl
  have top := v.stackTop
  unfold Layout.linkBytes at top
  rw [arch,base] at top
  obtain ⟨words,link⟩ := saved_after (m := (frameState initial).mem) entry
    (fun _ _ => rfl) (fun _ _ => rfl) top
  rw [area] at same
  constructor
  · intro j hj
    have addr : initial.regs.rsp-48#64+BitVec.ofNat 64 (48-8*(j+1)) =
        spillAddress initial (j+1) := by
      unfold spillAddress
      have eq : 48#64 = BitVec.ofNat 64 (48-8*(j+1)) + BitVec.ofNat 64 (8*(j+1)) := by
        rw [← BitVec.ofNat_add,show 48-8*(j+1)+8*(j+1) = 48 by omega]
      rw [eq,BitVec.add_comm (BitVec.ofNat 64 (48-8*(j+1))),← BitVec.sub_sub,BitVec.sub_add_cancel]
    have keep := same.word (48-8*(j+1)) (by change 48-8*(j+1)+8 ≤ 56; omega)
    dsimp only at keep
    rw [addr,← byteView_read64,← byteView_read64] at keep
    exact keep.trans (words j hj)
  · have keep := same.word 48 (by change 48+8 ≤ 56; decide)
    change (byteView s.mem).read64 (initial.regs.rsp-48#64+48#64) =
      (byteView (frameState initial).mem).read64 (initial.regs.rsp-48#64+48#64) at keep
    rw [BitVec.sub_add_cancel,← byteView_read64,← byteView_read64] at keep
    exact keep.trans link

def returnTrace (initial : Cpu) := [event initial.rip 79] ++ finishTrace initial

theorem return_nonce (entry : SaveEntry initial) (v : l.Valid i)
    (arch : l.isa = .x86_64) (base : l.sp = initial.regs.rsp)
    (cursor : Cursor initial 79 s) (sp : s.regs.rsp = (stack initial).base)
    (head : s.regs.r13 = l.header.base)
    (same : SameBytes (byteView (frameState initial).mem) (byteView s.mem) l.savedArea)
    (canonicalReturn : canonical (continuation initial) = true)
    (result : Functional l i (byteView initial.mem) (byteView s.mem)) :
    ∃ t, Replay initial.rip (continuation initial) s (returnTrace initial) t ∧
      t.rip = continuation initial ∧ t.regs.rsp = initial.regs.rsp + 8#64 ∧ t.ms = none ∧
      t.mem = s.mem ∧ t.regs.rax = l.nonce.base ∧ Nonvolatile initial t ∧
      platformState t = platformState s ∧ Functional l i (byteView initial.mem) (byteView t.mem) := by
  obtain ⟨step,next⟩ := nonce_pointer entry cursor
  obtain ⟨saved,link⟩ := restore_frame entry v arch base same
  obtain ⟨t,tail,pc,top,live,mem,value,regs,kept⟩ := finish entry next sp saved canonicalReturn link
  change t.mem = s.mem at mem
  change t.regs.rax = s.regs.r13 + 16#64 at value
  rw [head,nonce_address] at value
  exact ⟨t,step.append tail,pc,top,live,mem,value,regs,kept,by rw [mem]; exact result⟩

end Discv5.SendMessage.X86_64
