import ImportedProofs.Discv5OnMessagePacket.X86_64Reply
import ImportedProofs.Discv5OnMessagePacket.QueueData
import Requirements.Discv5SendWhoareyouX86_64
import ImportedProofs.Discv5OnMessagePacket.X86_64Search

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (Readable Writable)

open OnMessagePacket (Recorded QueueData QueueBounds stack_slice challenge_slot workArea work_area
  queue_shape field_alignment)
open OnMessagePacket.X86_64 (Arguments reply_args reply_loan)
open SendMessage (Layout disjoint_flip)

set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

structure PacketHost (l : Layout) (program : Program) (a : Authority) (s : Cpu) (actual : Nat) : Prop where
  relocations : Relocations program.base program.copy program.ctr program.send program.words
  images : Images program s
  ownCode : (⟨program.base, extent⟩ : Region).Valid
  copyCode : (⟨program.copy, 9⟩ : Region).Valid
  maskCode : canonicalSpan program.ctr (literalsOffset + literals.size)
  literalValid : (literalRegion program.ctr).Valid
  sendCode : ∀ r ∈ SendNative.codeRegions program.send, r.Valid
  sendBelow : 6592 ≤ program.send.toNat
  ctrAuthority : CtrCodeAuthority program.ctr a
  text : ∀ q, (⟨program.base,extent⟩ : Region).Contains q ∨
    (⟨program.copy,9⟩ : Region).Contains q ∨ codeBytes program.ctr q ∨
    (literalRegion program.ctr).Contains q ∨ (∃ r ∈ SendNative.codeRegions program.send, r.Contains q) →
    ¬l.stack.Contains q ∧ ¬l.scratch.Contains q ∧ ¬l.actions.Contains q
  code : ∀ p, (program.scope s actual).shared p → canonical p = true
  readable : ∀ p, (program.scope s actual).protected p → Readable a p
  writable : ∀ p, (program.scope s actual).exclusive p → Writable a p
  callerExecutable : ∀ p, (⟨program.base, extent⟩ : Region).Contains p → a.executable p
  copyExecutable : ∀ p, (⟨program.copy, 9⟩ : Region).Contains p → a.executable p
  packetExecutable : ∀ r ∈ SendNative.codeRegions program.send, ∀ p, r.Contains p → a.executable p
  liveReturn : canonical (s.mem.readSize .q s.regs.rsp) = true ∧ a.executable (s.mem.readSize .q s.regs.rsp)
  returnOutside : ¬(program.scope s actual).shared (s.mem.readSize .q s.regs.rsp) ∧
    ¬(program.scope s actual).exclusive (s.mem.readSize .q s.regs.rsp)
  resumeCanonical : canonical (s.regs.rsp + 8#64) = true
  childReturnOutside : ∀ c : Callee, ¬(⟨c.destination program.copy program.ctr program.send,
    match c with | .ctr => literalsOffset + literals.size | .sendPacket => 110 | _ => 9⟩ : Region).Contains
      (c.resume program.base)
  sendReturnOutside : ∀ r ∈ SendNative.codeRegions program.send,
    ¬ r.Contains (Callee.sendPacket.resume program.base)

theorem packet_entry {program : Program} {a : Authority} {s : Cpu}
    {l : Layout} {i : OnMessagePacket.Input} {c : Challenge} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d) (arch : l.isa = .x86_64) (hj : j < 32)
    (args : Arguments l.scratch.base (OnMessagePacket.challengeSlot l j).base s .send)
    (data : QueueData l i (byteView s.mem)) (bounds : QueueBounds l i)
    (record : Recorded (byteView s.mem).read8 (OnMessagePacket.challengeSlot l j).base c)
    (pc : s.rip = program.base) (live : s.ms = none) (forward : s.flags.df = false)
    (ptr : s.regs.rsp = l.sp - 64#64) (aligned : s.regs.rsp.toNat % 16 = 8)
    (host : PacketHost l program a s i.capacity) :
    Entry program a i.capacity s c ∧
      Action.X86_64.capacity s = i.capacity ∧ Action.X86_64.used s = i.used := by
  obtain ⟨work,selected⟩ := reply_args (.inr rfl) args
  have challenge := reply_loan valid hj selected record
  obtain ⟨enough,frame⟩ := stack_slice valid s.regs.rsp 64 1488 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have area := work_area valid
  have region := (challenge_slot valid hj).1
  have addr : Action.X86_64.buffer s = l.actions.base := by
    rw [Action.X86_64.buffer,Action.X86_64.scratchField,work,Crypto.X86_64.byteView_read64]
    exact data.address
  have cap : Action.X86_64.capacity s = i.capacity := by
    rw [Action.X86_64.capacity,addr,Crypto.X86_64.byteView_read64]
    exact data.capacity
  have used : Action.X86_64.used s = i.used := by
    rw [Action.X86_64.used,Action.X86_64.countField,addr,Crypto.X86_64.byteView_read64]
    exact data.used
  refine ⟨?_,cap,used⟩
  obtain ⟨_,_,_,retValid,retIn,_⟩ := SendMessage.X86_64.packet_find_frame valid arch ptr
  have queue : SendNative.queueRegion s i.capacity = l.actions := by
    rw [SendNative.queueRegion,addr,queue_shape bounds]
  have scratchIn : SendMessage.Within (scratchRegion s) l.scratch := by
    rw [scratchRegion,work]
    exact area
  have stackIn : SendMessage.Within (privateStack s) l.stack := frame
  have slotIn : SendMessage.Within (challengeRegion s) l.stateArea := by
    rw [challengeRegion,selected]
    exact region
  have stackLoan : StackLoan s := ⟨enough,retValid,aligned⟩
  have qloan : SendNative.QueueLoan s i.capacity :=
    ⟨by rw [addr,queue_shape bounds]; exact valid.actions.1,cap,
      by rw [used]; exact bounds.fits,by rw [used]; exact bounds.aligned⟩
  refine ⟨pc,live,forward,host.relocations,host.images,host.ownCode,host.copyCode,
    host.maskCode,host.literalValid,host.sendCode,host.sendBelow,host.ctrAuthority,stackLoan,
    challenge,scratchIn.1,qloan,?_,stackIn.left (scratchIn.right valid.stackScratch),
    by rw [queue]; exact stackIn.left valid.stackActions,
    by rw [queue]; exact scratchIn.left valid.scratchActions,host.code,host.readable,
    host.writable,host.callerExecutable,host.copyExecutable,host.packetExecutable,host.liveReturn,
    host.returnOutside,host.resumeCanonical,host.childReturnOutside,host.sendReturnOutside⟩
  intro q shared exclusive
  have outside (h : ¬l.stack.Contains q ∧ ¬l.scratch.Contains q ∧ ¬l.actions.Contains q) :
      False := by
    rcases exclusive with st|ctx|action
    · exact h.1 (stackIn.2 q st)
    · exact h.2.1 (scratchIn.2 q ctx)
    · rw [queue] at action
      exact h.2.2 action
  rcases shared with own|copy|mask|lit|send|cell|ret
  · exact outside (host.text q (.inl own))
  · exact outside (host.text q (.inr (.inl copy)))
  · exact outside (host.text q (.inr (.inr (.inl mask))))
  · exact outside (host.text q (.inr (.inr (.inr (.inl lit)))))
  · exact outside (host.text q (.inr (.inr (.inr (.inr send)))))
  · have state := slotIn.2 q cell
    exact outside ⟨fun st => valid.stackState q ⟨st,state⟩,
      fun ctx => valid.stateScratch q ⟨state,ctx⟩,fun ac => valid.stateActions q ⟨state,ac⟩⟩
  · rcases exclusive with st|ctx|action
    · have base : (s.regs.rsp - 1488#64).toNat = s.regs.rsp.toNat - 1488 :=
        BitVec.toNat_sub_of_le enough
      change _ ∧ q.toNat < (s.regs.rsp - 1488#64).toNat + 1488 at st
      change s.regs.rsp.toNat ≤ q.toNat ∧ _ at ret
      omega
    · exact valid.stackScratch q ⟨retIn _ ret,scratchIn.2 q ctx⟩
    · rw [queue] at action
      exact valid.stackActions q ⟨retIn _ ret,action⟩

end Discv5.SendWhoareyou.X86_64
