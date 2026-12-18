import ImportedProofs.Discv5SendWhoareyouRISCV64.Front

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

set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
attribute [local irreducible] Fragment.run Fragment.events Arm64.Memory.read64 Arm64.Memory.read8

variable {g : Program} {s t : CPU} {m n : RegisterMachine} {actual : Nat} {challenge : Challenge}

structure MiddleTrace where
  init : List (List Access)
  iv : List Discv5.Copy.RISCV64.Access
  shift : List (List Access)
  ciphertext : List Discv5.Copy.RISCV64.Access
  send : List (List Access)

def MiddlePath (plan : Schedule g) (s : CPU) (m n : RegisterMachine) (tr : MiddleTrace) : Prop :=
  ∃ a b c d e f,
    LocalSteps plan s .iv m a tr.init ∧ Branch plan s .copyIV a b ∧ CopyPath plan s .iv b c tr.iv ∧
    LocalSteps plan s .masked c d tr.shift ∧ Branch plan s .copyMasked d e ∧
    CopyPath plan s .masked e f tr.ciphertext ∧ LocalSteps plan s .send f n tr.send

structure PacketSite (s t : CPU) (pc : Addr) : Prop where
  atPC : t.pc = pc
  sp : t.reg 2#5 = s.reg 2#5 - 112#64
  recPtr : t.reg 9#5 = s.reg 11#5
  scratchPtr : t.reg 26#5 = s.reg 10#5

def MiddleShape (g : Program) (s : CPU) (tr : MiddleTrace) : Prop :=
  ∃ start ivOut maskOut,
    PacketSite s start (Callee.ctr.resume g.base) ∧
    start.reg 19#5 = (maskListRegion s).base ∧
    PacketSite s ivOut (Callee.copyIV.resume g.base) ∧
    ivOut.reg 19#5 = (maskListRegion s).base ∧
    ivOut.reg 10#5 = (CopySegment.iv.target s).base + 16#64 ∧
    PacketSite s maskOut (Callee.copyMasked.resume g.base) ∧
    tr.init = Fragment.iv.events start ∧ tr.iv = copyEvents g .iv s ∧
    tr.shift = Fragment.masked.events ivOut ∧ tr.ciphertext = copyEvents g .masked s ∧
    tr.send = Fragment.send.events maskOut

structure AtSend (g : Program) (s t : CPU) (m n : RegisterMachine)
    (actual : Nat) (challenge : Challenge) : Prop where
  view : VirtualState g.layout n t
  system : SystemRegistersAgree m n
  frame : RAMFrame g.place.ordinary m n
  rights : SamePermission s t
  pre : ReadyTail g.binary g.base s t actual
  fixed : ∀ r : Reg, r = 3 ∨ r = 4 → t.reg r = s.reg r
  packet : PacketReady t (s.reg 10#5) (s.reg 11#5) challenge

theorem Masked.recordByte (mask : Masked g s t m n challenge)
    (entry : NativeEntry g s m actual challenge) {a : Addr} (hit : (challengeSlot s).Contains a) :
    t.mem.read8 a = s.mem.read8 a :=
  mask.carried.original entry.space.validStack (entry.space.seeRecord a hit)
    (fun inside => entry.space.stackRecord a inside hit) (.inl (entry.access.recordCtx a hit))

theorem middle_run (entry : NativeEntry g s m actual challenge)
    (plan : Schedule g) (mask : Masked g s t m n challenge) :
    ∃ final current tr, MiddlePath plan s n final tr ∧ MiddleShape g s tr ∧
      AtSend g s current m final actual challenge := by
  have q := entry.space
  have align : (t.reg 2#5).toNat % 16 = 0 := by
    have low := q.lower
    have h := q.align
    rw [mask.carried.sp, BitVec.toNat_sub, show (112#64).toNat = 112 from rfl]
    omega
  have room : t.mem.canWrite (t.reg 26#5) 6800 = true := by
    rw [mask.ctx, carry_write mask.rights]
    exact write_range q.ctx entry.access.scratchWrite (by change 6800 ≤ 65536; decide)
  have endp := slice_within q.record (offset := 32) (bytes := 32)
    (by change _ ≤ 136; decide) (by decide)
  have iv := slice_within q.record (offset := 72) (bytes := 16)
    (by change _ ≤ 136; decide) (by decide)
  have payload := slice_within q.ctx (offset := 11120) (bytes := 47)
    (by change _ ≤ 65536; decide) (by decide)
  have size : challenge.maskedHeader.size = 47 := by
    rw [Challenge.maskedHeader, Crypto.Reference.aes128CtrXor_size]
    change challenge.headerBytes.toArray.size = 47
    rw [List.size_toArray, header_size]
  obtain ⟨a, ivOps, b, ivLink, c, ivOut, ivTrace, d, maskOps, e, maskLink, f, maskOut,
      maskTrace, final, sendOps, ivSetup, ivJump, ivRun, maskSetup, maskJump, maskRun, sendSetup,
      view, sys, ram, rights, image, pc, packet⟩ :=
    linked_packet_from_mask entry.platform mask.view mask.system mask.rights mask.frame
      (entry.text mask.carried mask.rights) entry.seen entry.textCtx mask.pc align mask.ctx
      mask.record mask.output q.ctx q.record entry.access.recordCtx q.seeCtx q.seeRecord
      (by rw [mask.ctx]; exact q.ctxAlign) room
      (fun i => (mask.recordByte entry (endp.2 _ (region_byte endp.1 i.isLt))).trans
        (entry.record.endpoint i)) entry.record.target
      (fun i => (mask.recordByte entry (iv.2 _ (region_byte iv.1 i.isLt))).trans (entry.record.iv i))
      (fun i hi => mask.payload i hi (q.seeCtx _ (payload.2 _ (region_byte payload.1
        (show i < 47 by omega)))))
      (entry.copyText mask.carried .iv) (entry.copyText mask.carried .masked)
      (fun i => (entry.copyCode _ (same_copy _ _ .iv) i).2.1)
      (fun i => (entry.copyCode _ (same_copy _ _ .masked) i).2.1)
      (entry.copies .iv) (entry.copies .masked) (entry.copyRAM .iv) (entry.copyRAM .masked)
      (plan.localList .iv) (plan.localTicks _ _) (plan.jumps .copyIV)
      (plan.copyList .iv) (plan.copyTicks .iv) (plan.localList .masked)
      (by simp [Schedule.localList, Fragment.count]) (plan.jumps .copyMasked)
      (plan.copyList .masked) (plan.copyTicks .masked) (plan.localList .send)
      (by simp [Schedule.localList, Fragment.count])
  have carry := mask.carried.packet q.ctx mask.ctx ivRun maskRun
  have keep (r : Reg) (known : r ∈ ([2,9,19,26] : List Reg)) : ivOut.reg r = t.reg r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl | rfl <;>
      exact (ivRun.saved _ (by decide)).trans
        (iv_keeps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have sp := (keep 2 (by decide)).trans mask.carried.sp
  have record := (keep 9 (by decide)).trans mask.record
  have ptr := (keep 26 (by decide)).trans mask.ctx
  refine ⟨final, _, ⟨_, ivTrace, _, maskTrace, _⟩,
    ⟨a, b, c, d, e, f, ⟨ivOps, ivSetup⟩, ⟨ivLink, ivJump⟩, copy_path ivRun, ⟨maskOps, maskSetup⟩,
      ⟨maskLink, maskJump⟩, copy_path maskRun, ⟨sendOps, sendSetup⟩⟩,
    ⟨t, ivOut, maskOut, ⟨mask.pc, mask.carried.sp, mask.record, mask.ctx⟩, mask.output,
      ⟨ivRun.returned, sp, record, ptr⟩, (keep 19 (by decide)).trans mask.output, ivRun.cursor,
      ⟨maskRun.returned, ?_, ?_, ?_⟩, rfl, ivRun.shape, rfl, maskRun.shape, rfl⟩,
    view, sys, ram, rights, carry.ready q rights entry.slots entry.queueCtx image pc, ?_, packet⟩
  · exact (maskRun.saved 2 (by decide)).trans ((masked_keeps (by decide) (by decide)).trans sp)
  · exact (maskRun.saved 9 (by decide)).trans ((masked_keeps (by decide) (by decide)).trans record)
  · exact (maskRun.saved 26 (by decide)).trans ((masked_keeps (by decide) (by decide)).trans ptr)
  · intro r hr
    have slot : r ∈ ([2, 3, 4, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List Reg) := by
      rcases hr with rfl | rfl <;> decide
    rw [Fragment.fixed _ _ _ hr, maskRun.saved r slot, Fragment.fixed _ _ _ hr,
      ivRun.saved r slot, Fragment.fixed _ _ _ hr, mask.fixed r hr]

end Discv5.SendWhoareyou.RISCV64
