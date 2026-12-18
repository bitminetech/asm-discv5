import ImportedProofs.Discv5OnMessagePacket.RISCV64Reply
import ImportedProofs.Discv5OnMessagePacket.QueueData
import Requirements.Discv5SendWhoareyouRISCV64

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20 (atByte)
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendPacket.RISCV64 (Transcript TextLoan)
open Crypto.AES128CTR.RISCV64 (wrapperSuccessEvents)
open Discv5.Baseline (Region)

open OnMessagePacket (Recorded QueueData QueueBounds stack_slice challenge_slot workArea work_area
  queue_shape field_alignment)
open OnMessagePacket.RISCV64 (Arguments reply_args reply_loan)
open SendMessage (Layout disjoint_flip)

set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

structure PacketHost (l : Layout) (g : Program) (s : CPU) (m : RegisterMachine) (actual : Nat) : Prop where
  platform : PeerPlatform g.layout g.place.ordinary m s
  owns : ∀ a, g.layout.owned a → writablePhysical g.layout s actual a
  caller : CallerText g.binary g.base s s
  seen : ∀ i < byteLength g.binary.chunks, g.layout.observed (g.base + BitVec.ofNat 64 i)
  textCtx : ∀ i < byteLength g.binary.chunks, ¬(scratch s).Contains (g.base + BitVec.ofNat 64 i)
  textStack : ∀ i < byteLength g.binary.chunks, ¬(privateStack s).Contains (g.base + BitVec.ofNat 64 i)
  even : (s.reg 1).toNat % 2 = 0
  mask : MaskImage (Callee.ctr.target g.binary g.base) s g.layout
  isolation : QueueIsolation g.binary g.base s actual g.layout
  queue : QueuePlatform g.binary g.base s g.place actual m
  queueCtx : ∀ a, TextLoan (Callee.sendPacket.target g.binary g.base) a → ¬(scratch s).Contains a
  copies : ∀ seg, SegmentCopyLoan (g.copy seg) g.binary g.base seg s g.layout g.place.ordinary
  copyRAM : ∀ seg, SegmentPlatform (g.copy seg) g.binary g.base seg s g.layout g.place.ordinary m
  image : QueueImage (Callee.sendPacket.target g.binary g.base) s
  code : ∀ a, TextLoan (Callee.sendPacket.target g.binary g.base) a →
    ¬(privateStack s).Contains a ∧ ¬(queueRegion s actual).Contains a
  linkClear : ¬TextLoan (Callee.sendPacket.target g.binary g.base) (Callee.sendPacket.resume g.base)
  linkStack : ¬(privateStack s).Contains (Callee.sendPacket.resume g.base)
  linkQueue : ¬(queueRegion s actual).Contains (Callee.sendPacket.resume g.base)
  linkExec : g.place.executable (Callee.sendPacket.resume g.base)
  mapping : ∀ a, g.place.physical a = g.layout.backing a
  seeStack : ∀ a, (privateStack s).Contains a → g.layout.observed a
  seeQueue : ∀ a, (queueRegion s actual).Contains a → g.layout.observed a
  seeCtx : ∀ a, (scratch s).Contains a → g.layout.observed a
  seeRecord : ∀ a, (challengeSlot s).Contains a → g.layout.observed a
  seeCode : ∀ a, TextLoan (Callee.sendPacket.target g.binary g.base) a → g.layout.observed a
  slotRead : ∀ q, (challengeSlot s).Contains q → s.mem.canRead q 1 = true
  stackRead : ∀ q, (privateStack s).Contains q → s.mem.canRead q 1 = true
  stackWrite : ∀ q, (privateStack s).Contains q → s.mem.canWrite q 1 = true
  ctxRead : ∀ q, (workArea l).Contains q → s.mem.canRead q 1 = true
  ctxWrite : ∀ q, (workArea l).Contains q → s.mem.canWrite q 1 = true
  noAlias : ∀ a, l.stateArea.Contains a → ∀ b, l.stack.Contains b ∨
    l.scratch.Contains b ∨ l.actions.Contains b → g.layout.backing b ≠ g.layout.backing a
  fetch : ∀ a, (s.mem.perm a).x = true → LinkedText g a
  read : ∀ a, (s.mem.perm a).r = true → Readable g s actual a
  write : ∀ a, ((s.mem.perm a).w && !(s.mem.perm a).x) = true → Writable s actual a

theorem packet_entry {g : Program} {s : CPU} {m : RegisterMachine}
    {l : Layout} {i : OnMessagePacket.Input} {c : Challenge} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d) (arch : l.isa = .riscv64) (hj : j < 32)
    (args : Arguments l.scratch.base (OnMessagePacket.challengeSlot l j).base m .send)
    (data : QueueData l i s.mem) (bounds : QueueBounds l i)
    (record : Recorded s.mem.read8 (OnMessagePacket.challengeSlot l j).base c)
    (native : VirtualState g.layout m s) (pc : s.pc = g.base)
    (ptr : (s.reg 2) = l.sp - 112#64) (aligned : (s.reg 2).toNat % 16 = 0)
    (host : PacketHost l g s m i.capacity) :
    Entry g s m i.capacity c ∧
      (s.mem.read64 (queuePointer s)).toNat = i.capacity ∧ queueUsed s = i.used := by
  obtain ⟨work,selected⟩ := reply_args (.inr rfl) args native
  change s.reg 10#5 = l.scratch.base at work
  change s.reg 11#5 = (OnMessagePacket.challengeSlot l j).base at selected
  have challenge := reply_loan valid hj selected record
  obtain ⟨enough,frame⟩ := stack_slice valid (s.reg 2) 112 1600 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have area := work_area valid
  have region := (challenge_slot valid hj).1
  have addr : queuePointer s = l.actions.base := by
    rw [queuePointer,work]
    exact data.address
  have cap : (s.mem.read64 (queuePointer s)).toNat = i.capacity := by
    rw [addr]
    exact data.capacity
  have used : queueUsed s = i.used := by
    rw [queueUsed,addr]
    exact data.used
  refine ⟨?_,cap,used⟩
  have contextIn : ∀ q, (scratch s).Contains q → (workArea l).Contains q := by
    rw [scratch,work]
    exact fun _ h => h
  have slotIn : ∀ q, (challengeSlot s).Contains q → l.stateArea.Contains q := by
    rw [challengeSlot,selected]
    exact region.2
  have queueIn : ∀ q, (queueRegion s i.capacity).Contains q → l.actions.Contains q := by
    rw [queueRegion,addr,← bounds.size]
    exact fun _ h => h
  have header : QueueHeader s i.capacity :=
    ⟨by rw [queueRegion,addr,← bounds.size]; exact valid.actions.1,
      by rw [addr]; exact valid.actions.2,cap,
      by rw [used]; exact bounds.fits,by rw [used]; exact bounds.aligned⟩
  have access : DataAccess s :=
    ⟨by rw [selected]; exact (challenge_slot valid hj).2.1.2,
      fun q cell ctx => valid.stateScratch q ⟨slotIn _ cell,area.2 _ (contextIn _ ctx)⟩,
      fun q h => host.ctxRead q (contextIn _ h),
      fun q h => host.ctxWrite q (contextIn _ h),
      fun q h => host.slotRead q h,
      fun q h => host.stackRead q h,
      fun q h => host.stackWrite q h⟩
  have space : QueueSpace g.binary g.base s g.layout g.place i.capacity :=
    ⟨header,host.image,by rw [scratch,work]; exact area.1,challenge.region,
      by rw [work]; exact valid.scratch.2,enough,aligned,
      fun q st ctx => valid.stackScratch q ⟨frame.2 _ st,area.2 _ (contextIn _ ctx)⟩,
      fun q st cell => valid.stackState q ⟨frame.2 _ st,slotIn _ cell⟩,
      fun q st ac => valid.stackActions q ⟨frame.2 _ st,queueIn _ ac⟩,
      fun q ac ctx => valid.scratchActions q ⟨area.2 _ (contextIn _ ctx),queueIn _ ac⟩,
      fun q ac cell => valid.stateActions q ⟨slotIn _ cell,queueIn _ ac⟩,
      host.code,host.linkClear,host.linkStack,host.linkQueue,host.linkExec,host.mapping,
      host.seeStack,host.seeQueue,host.seeCtx,host.seeRecord,host.seeCode⟩
  refine ⟨⟨native,pc,host.platform,host.owns,host.caller,host.seen,host.textCtx,host.textStack,
    host.even,access,challenge,host.mask,space,host.isolation,host.queue,host.queueCtx,
    host.copies,host.copyRAM⟩,host.fetch,host.read,host.write,?_⟩
  rintro a cell ⟨b,writable,eq⟩
  refine host.noAlias a (slotIn _ cell) b ?_ eq
  rcases writable with ctx|st|ac
  · exact .inr (.inl (area.2 _ (contextIn _ ctx)))
  · exact .inl (frame.2 _ st)
  · exact .inr (.inr (queueIn _ ac))

end Discv5.SendWhoareyou.RISCV64
