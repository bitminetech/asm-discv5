import ImportedProofs.Discv5RequestDispatch.Separate
import ImportedProofs.Discv5RequestDispatch.X86_64Message

namespace Discv5.RequestMessage.X86_64
open X86 Discv5.Baseline

structure DispatchMapping (authority : Authority) (s : Cpu) (image : Address → Prop) : Prop where
  callerImage : ImageLoaded s.rip s.mem
  storeImage : StoreBE.X86_64.ImageLoaded (storeTarget s.rip) s.mem
  uintImage : RLPUInt.X86_64.ImageLoaded (uintTarget s.rip) s.mem
  finishImage : MsgFinish.X86_64.ImageLoaded (finishTarget s.rip) s.mem
  headerImage : RLPHeader.X86_64.ImageLoaded (MsgFinish.X86_64.headerTarget (finishTarget s.rip)) s.mem
  copyImage : Copy.X86_64.ImageLoaded (MsgFinish.X86_64.copyTarget (finishTarget s.rip)) s.mem
  callerCodeValid : (callerCode s).Valid
  calleesBelow : 10400 ≤ s.rip.toNat
  codeExecutable : ∀ loan ∈ code s, ∀ a, loan.Contains a → authority.executable a
  codeCanonical : ∀ loan ∈ code s, ∀ a, loan.Contains a → canonical a = true
  inputReadable : ∀ loan ∈ readRegions s, ∀ a, loan.Contains a → authority.readable a
  stackReadable : ∀ a, (stack s).Contains a ∨ (nested s).Contains a → authority.readable a
  temporaryReadable : ∀ a, (temporary s).Contains a → authority.readable a
  writable : ∀ loan ∈ writeRegions s, ∀ a, loan.Contains a → authority.writable a
  stackCanonical : ∀ off ≤ 128, canonical (s.regs.rsp - BitVec.ofNat 64 off) = true
  poppedStackCanonical : canonical (s.regs.rsp + 8#64) = true
  returnCanonical : canonical (continuation s) = true
  returnExecutable : authority.executable (continuation s)
  returnOutside : ∀ loan ∈ code s, ¬loan.Contains (continuation s)
  text : ∀ r ∈ code s, ∀ q, r.Contains q → image q

end Discv5.RequestMessage.X86_64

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

open RequestMessage.X86_64

structure MessageArgs (l : Layout) (j : Fin 32) (s : Cpu) : Prop where
  arch : l.isa = .x86_64
  sp : s.regs.rsp = l.sp
  work : scratch s = l.scratch.base
  slot : request s = (record l j.val).base
  running : s.ms = none
  clear : s.flags.df = false
  state : context s = l.state
  count : (requestType s ≠ 1#8 → distanceCount s ≤ 3)

variable {j : Fin 32} {image : Address → Prop}

theorem message_data (input : Core (byteView s.mem) l i)
    (work : scratch s = l.scratch.base) (slot : request s = (record l j.val).base)
    (fit : (byteView s.mem).read8 ((record l j.val).base+125) ≠ 1#8 →
      ((byteView s.mem).read8 ((record l j.val).base+136)).toNat ≤ 3) :
    context s = l.state ∧ (requestType s ≠ 1#8 → distanceCount s ≤ 3) := by
  unfold context requestType distanceCount
  rw [work,slot,byteView_read64]
  exact ⟨input.state,fit⟩

namespace MessageArgs
variable (h : MessageArgs l j s)
include h

theorem room : 64+64 ≤ l.depth := by
  rw [Layout.depth_exact,h.arch]
  decide

theorem input_shape :
    [requestLoan s,stateLoan s,sequenceLoan s] = sources l j.val := by
  rw [requestLoan,stateLoan,sequenceLoan,h.slot,h.work,h.state]
  rfl

theorem output_shape :
    [stack s,nested s,temporary s,RequestMessage.X86_64.output s] = outputs l 64 := by
  rw [stack,nested,temporary,source,RequestMessage.X86_64.output,destination,h.work,h.sp]
  rfl

theorem aligned (g : Space l i image) : (s.regs.rsp).toNat % 16 = 8 := by
  rw [h.sp,g.valid.stackAlign,Layout.linkBytes,h.arch]
  rfl

theorem low (g : Space l i image) : 128 ≤ (s.regs.rsp).toNat := by
  rw [h.sp]
  exact h.room.trans g.valid.stackRoom

end MessageArgs

end Discv5.RequestDispatch.X86_64
