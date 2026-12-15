import Proofs.Discv5ShellReceiveMacOSX86Bitmap

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


open Discv5.ShellReceive (Event)
variable {event : Event}

open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellReceive (received)
variable {g : Grants} {table : DescriptorTable}

variable {p x y : Val} {size : Nat}

variable {fd : Val} {bytes : Nat → BitVec 8}


theorem bts_live (u : Cpu) (live : u.ms = none) (granted : canonical (byteAddress u) = true) :
    (step (bitsetAccess .bts) u).ms = none ∧
      (step (bitsetAccess .bts) u).flags.df = u.flags.df := by
  change canonical (bitStringByte u .d bitsetBase .rcx false (u.rip + BitVec.ofNat 64 3)) = true at granted
  have unlocked : bitsetBase.lock = false := rfl
  simp [bitsetAccess,step,live,Cpu.stopped,unlocked,granted,Cpu.writeMem,Cpu.undefBit,
    Cpu.setFlags,Cpu.setRip]

structure MarkAt (pc off : Nat) where
  load : Slot
  set : Slot
  first : offset load = pc
  second : offset set = pc+7
  field : instruction load = ⟨.mov .d (.reg .rcx) (.mem (atStack (BitVec.ofNat 64 off))),7⟩
  mark : instruction set = bitsetAccess .bts

def markSocket : MarkAt 494 152 :=
  ⟨90,91,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

def markQueue : MarkAt 504 160 :=
  ⟨92,93,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem mark_bit {off : Nat} (a : Layout s process) (b : SetSpace s process p x y)
    (h : At s exports u pc) (site : MarkAt pc off) (ptr : u.regs.rax = p)
    (read : u.mem.readSize .d (sp s + BitVec.ofNat 64 off) = fd)
    (bound : fd.toNat < 2^31) (inside : fd.toNat/8 < bitmapBytes x y)
    (data : ContainsBytes p x y u.mem bytes) :
    ∃ tr v, tr.length = 2 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v (pc+10) ∧
      OnSet p x y u.mem v.mem ∧ v.regs.rax = p ∧ v.regs.r13 = u.regs.r13 ∧
      v.regs.r14 = u.regs.r14 ∧ v.regs.r15 = u.regs.r15 ∧
      ContainsBytes p x y v.mem (fun i => bytes i ||| descriptorMaskByte fd.toNat i) := by
  have load := h.retire a.outside site.load site.first _ site.field
  rw [stack_load32 _ _ _ _ h.live,show u.regs.rsp = sp s from h.stack,read,trunc_fd bound] at load
  let w := {u with rip := u.rip+7,regs := u.regs.set .rcx fd}
  have f : Pure u w 7 (u.regs.set .rcx fd) := ⟨h.live,rfl,rfl,rfl,rfl⟩
  have point := f.advance h rfl rfl rfl
  have op := point.retire a.outside site.set site.second _ site.mark
  obtain ⟨addr,idx⟩ := index_effect (u := w) ptr rfl bound
  have grant : canonical (byteAddress w) = true := by rw [addr];exact b.canonicalByte _ inside
  let v := step (bitsetAccess .bts) w
  obtain ⟨mem,regs,dest⟩ := bts_effect w point.live grant
  obtain ⟨live,df⟩ := bts_live w point.live grant
  rw [addr,idx,mark_store] at mem
  have store : v.mem = markByte p fd u.mem := mem
  obtain ⟨delta,result⟩ := mark_effect b data inside
  rw [← store] at delta result
  have safe : Protect s exports w.mem v.mem := b.protect delta
  have context := safe.context point.toContext live df
    (congrArg Regs.rsp regs) (congrArg Regs.rbx regs) (congrArg Regs.r12 regs)
  have endAt : v.rip = s.rip + BitVec.ofNat 64 (pc+10) := by
    rw [show v.rip = _ from dest,point.site,BitVec.ofNat_add,BitVec.ofNat_add,
      BitVec.add_assoc,BitVec.add_assoc];rfl
  refine ⟨_,v,rfl,load.append op,⟨context,endAt⟩,delta,?_,?_,?_,?_,result⟩
  · rw [show v.regs = _ from regs];exact ptr
  all_goals rw [show v.regs = _ from regs];rfl

end Timer

end Discv5.ShellReceive.MacOS.X86_64
