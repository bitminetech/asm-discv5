import ImportedProofs.Discv5OnMessagePacket.ARM64Reply
import ImportedProofs.Discv5OnMessagePacket.QueueData
import Requirements.Discv5SendWhoareyouARM64

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation runDecoded codeLoaded_iff loaded_fetch_of_fetch fetchMem_some_canExec)
open Crypto.AES128CTR.ARM64 (CtrRoutine CtrLiteralsLoaded CtrCodeLoaded literalProgram)
open Crypto.Poly1305.ARM64 (Replay)
open Discv5.Copy.ARM64 (Within)
open Discv5.Reseed.ARM64 (codeLoaded_through_cells)

open OnMessagePacket (Recorded QueueData QueueBounds stack_slice challenge_slot workArea work_area
  queue_shape field_alignment)
open OnMessagePacket.ARM64 (Arguments reply_args reply_loan)
open SendMessage (Layout disjoint_flip)

set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

structure PacketHost (l : Layout) (s : State) (copy ctr send : Address) (calls : CallWords) : Prop where
  slotRead : ∀ q, l.stateArea.Contains q → s.mem.canRead q 1 = true
  stackRead : ∀ q, l.stack.Contains q → s.mem.canRead q 1 = true
  stackWrite : ∀ q, l.stack.Contains q → s.mem.canWrite q 1 = true
  ctxRead : ∀ q, l.scratch.Contains q → s.mem.canRead q 1 = true
  ctxWrite : ∀ q, l.scratch.Contains q → s.mem.canWrite q 1 = true
  countRead : s.mem.canRead (l.actions.base + 16#64) 8 = true
  capacityRead : s.mem.canRead l.actions.base 8 = true
  write : s.mem.canWrite l.actions.base l.actions.bytes = true
  own : CodeLoan s (program calls s.pc)
  copyLoan : CopyImageLoan copy s
  ctrLoan : ∀ routine : CtrRoutine, CodeLoan s (routine.program ctr)
  literals : CodeLoan s (literalProgram ctr)
  relocated : Relocations s.pc copy (CtrRoutine.wrapper.address ctr) send calls
  copyResumeOutside : ¬ Within copy 48 (s.pc + 108#64)
  maskResumeOutside : ∀ routine : CtrRoutine, (routine.program ctr).fetch (s.pc + 128#64) = none
  sendCode : QueueCode s send
  afterIVOutside : ¬ Within copy 48 (s.pc + 176#64)
  afterMaskedOutside : ¬ Within copy 48 (s.pc + 188#64)
  wrapperOffQueue : ∀ p, Within (program calls s.pc).base (program calls s.pc).code.length p →
    ¬ (actionBuffer s).Contains p

theorem packet_entry {s : State} {copy ctr send : Address} {calls : CallWords}
    {l : Layout} {i : OnMessagePacket.Input} {c : Challenge} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d) (arch : l.isa = .arm64) (hj : j < 32)
    (args : Arguments l.scratch.base (OnMessagePacket.challengeSlot l j).base s .send)
    (data : QueueData l i s.mem) (bounds : QueueBounds l i)
    (record : Recorded s.mem.read8 (OnMessagePacket.challengeSlot l j).base c)
    (live : s.status = .Running)
    (ptr : s.sp = l.sp - 96#64) (aligned : s.sp.toNat % 16 = 0)
    (host : PacketHost l s copy ctr send calls) :
    Entry s copy ctr send calls c i.capacity ∧
      Action.ARM64.capacity s = i.capacity ∧ Action.ARM64.used s = i.used := by
  obtain ⟨work,selected⟩ := reply_args (.inr rfl) args
  have challenge := reply_loan valid hj selected record host.slotRead
  obtain ⟨enough,frame⟩ := stack_slice valid s.sp 96 1520 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have area := work_area valid
  have region := (challenge_slot valid hj).1
  have addr : Action.ARM64.buffer s = l.actions.base := by
    rw [Action.ARM64.buffer,Action.ARM64.scratchField,work]
    exact data.address
  have cap : Action.ARM64.capacity s = i.capacity := by
    rw [Action.ARM64.capacity,addr]
    exact data.capacity
  have used : Action.ARM64.used s = i.used := by
    rw [Action.ARM64.used,Action.ARM64.countField,addr]
    exact data.used
  refine ⟨?_,cap,used⟩
  have stackIn : SendMessage.Within (stack s) l.stack := frame
  have scratchIn : SendMessage.Within (scratch s) l.scratch := by
    rw [scratch,work]
    exact area
  have slotIn : SendMessage.Within (slot s) l.stateArea := by
    rw [slot,selected]
    exact region
  have queue : actionBuffer s = l.actions := by
    rw [actionBuffer,addr,cap,queue_shape bounds]
  have prep : PrefixEntry s copy ctr send calls c :=
    ⟨live,⟨enough,aligned,fun q h => host.stackRead q (stackIn.2 q h),
        fun q h => host.stackWrite q (stackIn.2 q h)⟩,
      ⟨scratchIn.1,fun q h => host.ctxRead q (scratchIn.2 q h),
        fun q h => host.ctxWrite q (scratchIn.2 q h)⟩,challenge,
      disjoint_flip (stackIn.left (scratchIn.right valid.stackScratch)),
      disjoint_flip (stackIn.left (slotIn.right valid.stackState)),
      slotIn.left (scratchIn.right valid.stateScratch),host.own,host.copyLoan,host.ctrLoan,
      host.literals,host.relocated,host.copyResumeOutside,host.maskResumeOutside⟩
  refine ⟨prep,?_,host.sendCode,host.afterIVOutside,host.afterMaskedOutside,host.wrapperOffQueue⟩
  refine ⟨by rw [queue]; exact valid.actions.1,cap,by rw [used]; exact bounds.fits,
    by rw [used]; exact bounds.aligned,
    by rw [Action.ARM64.scratchField,work]; exact field_alignment valid,
    by rw [addr]; exact valid.actions.2,by rw [Action.ARM64.countField,addr]; exact host.countRead,
    by rw [addr]; exact host.capacityRead,by rw [addr,← bounds.size]; exact host.write,?_,?_,?_⟩
  · rw [queue]; exact disjoint_flip (stackIn.left valid.stackActions)
  · rw [queue]; exact disjoint_flip (scratchIn.left valid.scratchActions)
  · rw [queue]; exact disjoint_flip (slotIn.left valid.stateActions)

end Discv5.SendWhoareyou.ARM64
