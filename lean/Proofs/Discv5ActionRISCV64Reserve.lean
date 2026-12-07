import Proofs.Discv5ActionRISCV64Capacity

noncomputable section

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access OrdinaryWordWrite virtualWordWrite patchWord word_regs)

set_option maxRecDepth 15000
set_option maxHeartbeats 1600000

theorem allocation_fits {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (space : size s ≤ available p s) :
    bufferHeader + used p s + size s ≤ capacity p s := by
  have cap := header_fits entry
  unfold available at space
  omega

theorem output_valid {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (space : size s ≤ available p s) : (outputRegion p s).Valid := by
  have own := buffer_valid entry
  have fit := allocation_fits entry space
  have sizeHeader := entry.requestHeader
  change (buffer p s).toNat + capacity p s ≤ 2^64 at own
  change (output p s).toNat + size s ≤ 2^64
  unfold output
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show bufferHeader + used p s < 2^64 by unfold actionHeader at sizeHeader; omega),
    Nat.mod_eq_of_lt (show (buffer p s).toNat + (bufferHeader + used p s) < 2^64 by unfold actionHeader at sizeHeader; omega)]
  omega

theorem output_span {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (space : size s ≤ available p s) :
    Span (bufferLoan p s) (output p s) (size s) :=
  region_span (buffer_valid entry) (allocation_fits entry space)

theorem output_align {p : Placement} {extent : Nat} {s : Machine} {base : Address}
    (entry : Entry p extent s base) (space : size s ≤ available p s) :
    (output p s).toNat % 8 = 0 := by
  have own := buffer_valid entry
  have fit := allocation_fits entry space
  have header := entry.requestHeader
  change (buffer p s).toNat + capacity p s ≤ 2^64 at own
  unfold output
  refine aligned_offset (by unfold actionHeader at header; omega) entry.bufferAligned ?_
  have align := entry.usedAligned
  unfold bufferHeader
  omega

theorem register_store {s : Machine} {address base offset physical word : Address} (reg : regidx)
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : (rX_bits reg).run s = .ok base s)
    (addressAt : base + offset = address) :
    (vmem_write reg offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at pointer unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, pointer, unmasked, writes, addressAt,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map,
    EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem execute_store {s : Machine} {address base physical word : Address} (src dst : regidx)
    (imm : BitVec 12) (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : (rX_bits dst).run s = .ok base s) (addressAt : base + imm.signExtend 64 = address)
    (readSrc : (rX_bits src).run s = .ok word s) :
    (Discv5.Bucket.RISCV64.executeScalar (.STORE (imm, src, dst, 8))).run s =
      .ok (.Retire_Success ()) (patchWord s physical word) := by
  have writes := register_store dst ram aligned pointer addressAt (word := word)
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  change (execute_STORE imm src dst 8).run s = _
  simp only [execute_STORE, run_bind, run_pure]
  erw [width]
  dsimp only
  erw [readSrc]
  dsimp only
  erw [low, writes]
  rfl

def afterStore (p : Placement) (base : Address) (i : SiteIndex) (u : Machine) (addr value : Address) : Machine :=
  put (patchWord (advance base i u) (p.physical addr) value) .PC (fallPC base i)

theorem store_at {p : Placement} {extent : Nat} {s u : Machine} {base : Address}
    (entry : Entry p extent s base) (frame : Frame p s u) (i : SiteIndex)
    (pc : u.regs.get? .PC = some (sitePC base i)) (ptr val : Gpr) (imm : BitVec 12)
    (op : (siteAt i).scalar = .STORE (imm, .Regidx val.number, .Regidx ptr.number, 8))
    (a address value : Address) (readBase : ptr.read u = some a) (readValue : val.read u = some value)
    (addressAt : a + imm.signExtend 64 = address)
    (owned : ∀ i < 8, CanWrite p s (address + BitVec.ofNat 64 i)) (aligned : address.toNat % 8 = 0) :
    Replay base (link s) u [observed u (sitePC base i) (siteAt i)] (afterStore p base i u address value) ∧
    Frame p s (afterStore p base i u address value) := by
  let ready := advance base i u
  have nextFrame := frame.put .nextPC (fallPC base i) (by decide)
  have effect : (Discv5.Bucket.RISCV64.executeScalar (siteAt i).scalar).run ready =
    .ok (.Retire_Success ()) (patchWord ready (p.physical address) value) := by
    rw [op]
    exact execute_store _ _ _ (entry.platform.writeWord ready nextFrame.stable address owned aligned) aligned
      (Gpr.run_read ready ptr a ((read_after_advance base i u ptr).trans readBase)) addressAt
      (Gpr.run_read ready val value ((read_after_advance base i u val).trans readValue))
  have next : (patchWord ready (p.physical address) value).regs.get? .nextPC = some (fallPC base i) := by
    rw [word_regs]
    exact read_put _ _ _
  exact ⟨retire_at entry frame (site_mem i) pc effect next,
    ((nextFrame.write entry owned aligned).put .PC _ (by decide))⟩

end Discv5.Action.RISCV64
