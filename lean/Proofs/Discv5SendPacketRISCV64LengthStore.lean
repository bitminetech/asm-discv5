import Proofs.Discv5SendPacketRISCV64LiveCursor
import Proofs.Discv5SendPacketRISCV64ActionBranch

namespace Discv5.SendPacket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement patchWord word_regs patch_word_outside)
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite virtualWordWrite)
open Sail.ConcurrencyInterfaceV1.PreSail

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem outputWordWrite {s : Machine} {address base offset physical : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x20 = some base) (addressAt : base + offset = address) (word : Address) :
    (vmem_write (.Regidx 20) offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have read : (rX_bits (.Regidx 20#5)).run s = .ok base s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x20 base pointer]
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes, addressAt,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

private theorem run_output_word {s : Machine} {address base physical word : Address} (reg : regidx)
    (imm : BitVec 12) (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x20 = some base) (addressAt : base + sign_extend (m := 64) imm = address)
    (source : (rX_bits reg).run s = .ok word s) :
    (execute_STORE imm reg (.Regidx 20) 8).run s = .ok (.Retire_Success ()) (patchWord s physical word) := by
  have writes := outputWordWrite ram aligned pointer addressAt word
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, source]
  erw [low, writes]
  rfl

def lengthAddress (p : Placement) (s : Machine) : Address :=
  (outputRegion p s).base + BitVec.ofNat 64 lengthOffset

def storedLength (p : Placement) (s t : Machine) (base : Address) : Machine :=
  put (patchWord (prepared base 30 t) (p.physical (lengthAddress p s)) (cacheLengthWord p s)) .PC (sitePC base 31)

theorem record_length_store {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (c : LiveCursor p s base 30 t)
    (reserve : t.regs.get? .x20 = some (outputRegion p s).base)
    (encodedSize : t.regs.get? .x19 = some (cacheLengthWord p s)) :
    BodyReplay base (link s) t [event base 30 (lengthAddress p s)] (storedLength p s t base) ∧
      LiveCursor p s base 31 (storedLength p s t base) := by
  let u := prepared base 30 t
  have addr : (outputRegion p s).base + ((48 : BitVec 12).signExtend 64) = lengthAddress p s := rfl
  obtain ⟨span, aligned⟩ := length_slot entry fits
  have grant : ∀ i < 8, CanWrite p s (lengthAddress p s + BitVec.ofNat 64 i) :=
    fun i within => .inr (action_in_buffer entry fits (.inl (span i within)))
  have frame : Frame p s u := c.frame.put .nextPC _ rfl
  have source : Gpr.read u .x19 = some (cacheLengthWord p s) :=
    (read_put_other _ _ _ _ (by decide)).trans encodedSize
  have pointer : u.regs.get? .x20 = some (outputRegion p s).base :=
    (read_put_other _ _ _ _ (by decide)).trans reserve
  have effect : (executeScalar (siteAt 30).scalar).run u =
      .ok (.Retire_Success ()) (patchWord u (p.physical (lengthAddress p s)) (cacheLengthWord p s)) := by
    exact run_output_word (.Regidx 19) 48 (entry.platform.writeWord u frame.stable _ grant aligned)
      aligned pointer addr (Gpr.run_read _ .x19 _ source)
  have next : fallPC base 30 = sitePC base 31 := by
    change base + 76#64 + 4#64 = base + 80#64
    rw [BitVec.add_assoc]
    rfl
  have npc : (patchWord u (p.physical (lengthAddress p s)) (cacheLengthWord p s)).regs.get? .nextPC =
      some (sitePC base 31) := by
    rw [word_regs, ← next]
    exact read_put _ _ _
  have step := step_with_entry entry c.frame (site_mem 30) c.pc effect npc
  have visible : effectiveAddress t (siteAt 30) = lengthAddress p s := by
    change (t.regs.get? .x20).getD 0 + 48#64 = _
    rw [reserve, Option.getD_some]
    rfl
  refine ⟨?_, ⟨(frame.writeWord entry grant aligned).put .PC _ rfl, read_put _ _ _, ?_, ?_⟩⟩
  · simpa only [observed, event, visible] using step
  · unfold storedLength
    rw [read_put_other _ _ _ _ (by decide), word_regs]
    exact (read_put_other _ _ _ _ (by decide)).trans c.stack
  · intro a owns
    have linear := entry.platform.contiguous (lengthAddress p s) grant aligned
    have unchanged := patch_word_outside (s := u) (physical := p.physical (lengthAddress p s))
      (value := cacheLengthWord p s) (addr := p.physical a) (fun i hi => by
        rw [← linear i hi]
        exact stack_buffer_disjoint entry owns (action_in_buffer entry fits (.inl (span i hi))))
    exact unchanged.trans (c.memory a owns)

end Discv5.SendPacket.RISCV64
