import ImportedProofs.Discv5SendWhoareyouRISCV64.Carry

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SendPacket.RISCV64
open Discv5.Action.RISCV64 (bufferLoan capacity used available)
open Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 16000
set_option maxHeartbeats 950000

open Discv5.Baseline (Region)
open Discv5.Action.RISCV64 (buffer argScratch)
open Discv5.Bucket.RISCV64 (stackPointer savedGpr)
open Discv5.LogDistance.RISCV64 (link)

open Crypto.ARM64.Imported (read8_write64_outside_ne read8_of_cell)
open Crypto.Keccak256 (byteLength)

attribute [local irreducible] Arm64.Memory.write64 Arm64.Memory.read64 Fragment.run

open Crypto.AES128CTR.RISCV64 (wrapperAllocation wrapperOutputRegion)
variable {s t u : CPU} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {binary : Binary} {base : Addr} {child final : RegisterMachine}
    {peers : List (Option (PeerWrite layout ordinary))} {trace : List Discv5.Copy.RISCV64.Access}

theorem carry_header (ctx : (scratch s).Valid)
    (copied : CopyRun binary base .header s (Fragment.header.run s) child final t peers trace) :
    Carried s t layout ∧ KeepsEager s.mem t.mem ∧ t.reg 26#5 = s.reg 10#5 := by
  have eager : KeepsEager s.mem t.mem :=
    KeepsEager.trans (Fragment.header.keeps_eager s) copied.eager
  refine ⟨⟨(copied.saved 2 (by decide)).trans (header_arguments s).2.1, ?_,
    fun a _ => eager a⟩, eager, (copied.saved 26 (by decide)).trans (header_arguments s).2.2.1⟩
  intro a seen _ outside
  exact (copied.preserved a seen (copy_misses ctx outside .header)).trans (header_after_save ctx outside)

theorem frame_lower_disjoint (valid : (privateStack s).Valid) :
    (callerFrame s).Disjoint (lowerStack s) := by
  rw [callerFrame_slice]
  intro a frame low
  have left := slice_base valid (offset := 0) (bytes := 1488) (by change _ ≤ 1600; decide) (by decide)
  have right := slice_base valid (offset := 1488) (bytes := 112) (by change _ ≤ 1600; decide) (by decide)
  change (slice (privateStack s) 1488 112).base.toNat ≤ a.toNat ∧ _ at frame
  change _ ∧ a.toNat < (slice (privateStack s) 0 1488).base.toNat + 1488 at low
  omega

theorem Carried.mask {challenge : Challenge}
    (pre : Carried s t layout) (ready : HeaderReady s t challenge)
    (ctx : (scratch s).Valid) (stack : (privateStack s).Valid)
    (apart : (privateStack s).Disjoint (scratch s))
    (seen : ∀ a, (privateStack s).Contains a → layout.observed a)
    (sp : u.reg 2#5 = t.reg 2#5)
    (kept : ∀ a, layout.observed a →
      ¬(wrapperAllocation (Callee.ctr.enter binary base (Fragment.mask.run t))).Contains a →
      ¬(wrapperOutputRegion (Callee.ctr.enter binary base (Fragment.mask.run t)) 72).Contains a →
      u.mem.cells a = t.mem.cells a) :
    Carried s u layout := by
  let cpu := Callee.ctr.enter binary base (Fragment.mask.run t)
  have stackAt : cpu.reg 2#5 = s.reg 2#5 - 112#64 :=
    (Callee.ctr.non_link_reg binary base _ 2#5 (by decide)).trans
      ((mask_keeps (by decide) (by decide) (by decide) (by decide)).trans pre.sp)
  have target : cpu.reg 13#5 = (maskListRegion s).base :=
    (Callee.ctr.non_link_reg binary base _ 13#5 (by decide)).trans
      ((mask_arguments t).2.2.2.2.1.trans ready.destination)
  have equal (a : Addr) (obs : layout.observed a) (low : ¬(lowerStack s).Contains a)
      (away : UnchangedByLists s a) : u.mem.cells a = t.mem.cells a := by
    apply kept a obs
    · rw [(mask_stack_slice stackAt).1]
      exact low
    · change ¬(wrapperOutputRegion cpu 72).Contains a
      unfold wrapperOutputRegion
      rw [target]
      exact list_misses ctx (off := 11096) (width := 72) (by decide) (by decide) (by decide) away
  refine ⟨sp.trans pre.sp, ?_, ?_⟩
  · intro a obs low away
    exact (read8_of_cell a (equal a obs low away)).trans (pre.bytes a obs low away)
  · intro a localSlot eager
    have inside := (callerFrame_inside stack).2 a localSlot
    have same := equal a (seen a inside) (frame_lower_disjoint stack a localSlot)
      (.inl (apart a inside))
    simpa only [Arm64.Memory.isLazyFree, same] using pre.eager a localSlot eager

theorem Carried.fragment (pre : Carried s t layout) (frag : Fragment)
    (sp : (frag.run t).reg 2#5 = t.reg 2#5)
    (bytes : ∀ a, UnchangedByLists s a → (frag.run t).mem.read8 a = t.mem.read8 a) :
    Carried s (frag.run t) layout :=
  ⟨sp.trans pre.sp, fun a obs low away => (bytes a away).trans (pre.bytes a obs low away),
    fun a slot eager => frag.keeps_eager t a (pre.eager a slot eager)⟩

theorem Carried.copy {seg : CopySegment} (pre : Carried s t layout) (ctx : (scratch s).Valid)
    (run : CopyRun binary base seg s t child final u peers trace) :
    Carried s u layout :=
  ⟨(run.saved 2 (by decide)).trans pre.sp,
    fun a obs low away => (run.preserved a obs (copy_misses ctx away seg)).trans
      (pre.bytes a obs low away),
    fun a slot eager => run.eager a (pre.eager a slot eager)⟩

theorem Carried.packet {ivOut : CPU} {maskChild maskFinal : RegisterMachine}
    {maskPeers : List (Option (PeerWrite layout ordinary))}
    {maskTrace : List Discv5.Copy.RISCV64.Access}
    (pre : Carried s t layout) (ctx : (scratch s).Valid) (ptr : t.reg 26#5 = s.reg 10#5)
    (iv : CopyRun binary base .iv s (Fragment.iv.run t) child final ivOut peers trace)
    (mask : CopyRun binary base .masked s (Fragment.masked.run ivOut) maskChild maskFinal u
      maskPeers maskTrace) : Carried s (Fragment.send.run u) layout := by
  have first := pre.fragment .iv
    (iv_keeps (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (fun _ away => iv_preserves ptr ctx
      (list_misses ctx (off := 6776) (width := 24) (by decide) (by decide) (by decide) away))
  have second := (first.copy ctx iv).fragment .masked (masked_keeps (by decide) (by decide))
    (fun a _ => by rw [(masked_arguments ivOut).2.2.2.2])
  exact (second.copy ctx mask).fragment .send (send_keeps (by decide) (by decide))
    (fun a _ => by rw [(send_arguments u).2.2.2])

end Discv5.SendWhoareyou.RISCV64
