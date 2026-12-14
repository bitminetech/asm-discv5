import ImportedProofs.Discv5SendWhoareyouRISCV64.PublicMask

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

open Crypto.AES128CTR.RISCV64
open Crypto.Poly1305.RISCV64 (PublicFlow)
open EthLibPacket.Networking.Discv5 (maskingKey)
variable {h k : CPU} {other : Challenge}

theorem PacketSite.send {pc : Addr} (a : PacketSite s h pc) (b : PacketSite t k pc)
    (pub : SamePublic s t) : PublicFlow Fragment.send.publicInputs h k := by
  refine ⟨a.atPC.trans b.atPC.symm, ?_⟩
  intro r hit
  simp only [Fragment.publicInputs, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl
  · rw [reg_zero, reg_zero]
  · exact a.sp.trans ((congrArg (· - 112#64) pub.stack).trans b.sp.symm)
  · exact a.recPtr.trans (pub.record.trans b.recPtr.symm)
  · exact a.scratchPtr.trans (pub.scratch.trans b.scratchPtr.symm)

theorem PacketSite.iv {pc : Addr} (a : PacketSite s h pc) (b : PacketSite t k pc)
    (left : h.reg 19#5 = (maskListRegion s).base) (right : k.reg 19#5 = (maskListRegion t).base)
    (pub : SamePublic s t) : PublicFlow Fragment.iv.publicInputs h k := by
  have sub : ∀ r ∈ Fragment.iv.publicInputs, r = 19#5 ∨ r ∈ Fragment.send.publicInputs :=
    by decide +kernel
  refine ⟨a.atPC.trans b.atPC.symm, ?_⟩
  intro r hit
  rcases sub r hit with rfl | old
  · rw [left, right]; simp only [maskListRegion, pub.scratch]
  · exact (a.send b pub).regs r old

theorem PacketSite.shift {pc : Addr} (a : PacketSite s h pc) (b : PacketSite t k pc)
    (left : h.reg 19#5 = (maskListRegion s).base) (right : k.reg 19#5 = (maskListRegion t).base)
    (ptr : h.reg 10#5 = (CopySegment.iv.target s).base + 16#64)
    (ptr' : k.reg 10#5 = (CopySegment.iv.target t).base + 16#64)
    (pub : SamePublic s t) : PublicFlow Fragment.masked.publicInputs h k := by
  have sub : ∀ r ∈ Fragment.masked.publicInputs, r = 10#5 ∨ r ∈ Fragment.iv.publicInputs :=
    by decide +kernel
  refine ⟨a.atPC.trans b.atPC.symm, ?_⟩
  intro r hit
  rcases sub r hit with rfl | old
  · rw [ptr, ptr']; simp only [CopySegment.target, slice, scratch, pub.scratch]
  · exact (a.iv b left right pub).regs r old

theorem middle_public {u v : MiddleTrace} (pub : SamePublic s t)
    (a : MiddleShape g s u) (b : MiddleShape g t v) : u = v := by
  obtain ⟨_, _, _, before, start, iv, mid, ptr, mask, init, first, shift, second, send⟩ := a
  obtain ⟨_, _, _, before', start', iv', mid', ptr', mask', init', first', shift', second', send'⟩ := b
  cases u; cases v
  simp only [MiddleTrace.mk.injEq]
  refine ⟨init.trans ((Fragment.iv.public_trace (before.iv before' start start' pub)).trans init'.symm),
    first.trans ((pub.copy g .iv).trans first'.symm), ?_,
    second.trans ((pub.copy g .masked).trans second'.symm),
    send.trans ((Fragment.send.public_trace (mask.send mask' pub)).trans send'.symm)⟩
  exact shift.trans ((Fragment.masked.public_trace
    (iv.shift iv' mid mid' ptr ptr' pub)).trans shift'.symm)

theorem tail_public {u v : Transcript} {left right : List (List Access)} (pub : SamePublic s t)
    (a : TailFacts g.binary g.base s actual g.place u left)
    (b : TailFacts g.binary g.base t actual g.place v right) : u = v ∧ left = right := by
  obtain ⟨x, _, h, entry, done, pointers, q, link, len, pc, sp, rfl⟩ := a
  obtain ⟨y, _, k, entry', done', pointers', q', link', len', pc', sp', rfl⟩ := b
  have pair : Discv5.SendPacket.RISCV64.SamePublic g.place g.place x y :=
    ⟨pointers.sp.trans ((congrArg (· - 112#64) pub.stack).trans pointers'.sp.symm),
      link.trans link'.symm, pointers.scratchPtr.trans (pub.scratch.trans pointers'.scratchPtr.symm),
      pointers.dst.trans ((congrArg (· + 32#64) pub.record).trans pointers'.dst.symm),
      len.trans len'.symm, q.pointer.trans (pub.queue.trans q'.pointer.symm),
      q.extent.trans q'.extent.symm, q.count.trans (pub.used.trans q'.count.symm)⟩
  refine ⟨RISCV64.discv5_send_packet.equal.publicTrace _ _ _ _ _ _ _ _ _ _ _
    entry entry' pair done done', Fragment.leave.public_trace ⟨pc.trans pc'.symm, ?_⟩⟩
  intro r hit
  have eq : r = 2#5 := List.mem_singleton.mp hit
  subst r
  exact sp.trans ((congrArg (· - 112#64) pub.stack).trans sp'.symm)

theorem TraceShape.public {u v : Observation} (pub : SamePublic s t)
    (a : TraceShape g s actual challenge u) (b : TraceShape g t actual other v) : u = v := by
  obtain ⟨queue, leave⟩ := tail_public (g := g) pub a.tail b.tail
  cases u; cases v
  simp only [Observation.mk.injEq]
  exact ⟨front_public pub a.header b.header, middle_public pub a.packet b.packet, queue, leave⟩

end Discv5.SendWhoareyou.RISCV64
