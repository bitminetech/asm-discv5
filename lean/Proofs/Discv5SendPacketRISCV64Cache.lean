import Proofs.Discv5SendPacketRISCV64Scalar
import Proofs.Discv5RequestMessageRISCV64StableData
import Proofs.Discv5IPLANRISCV64Paths
import Proofs.Discv5BucketRISCV64Readback

namespace Discv5.SendPacket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RequestMessage.RISCV64 (mapped_read_equal)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem length_span {p : Placement} {s : Machine} {base : Address} {actual : Nat}
    (entry : Entry p actual s base) : Span (headerLoan s) (lengthField s) 8 := by
  have valid : (headerLoan s).Valid := by
    have bound := entry.scratchExtent
    change (Discv5.Action.RISCV64.argScratch s + 6776#64 + 16#64).toNat + 8 ≤ 2^64
    rw [BitVec.add_assoc, show 6776#64 + 16#64 = 6792#64 from rfl, BitVec.toNat_add,
      show (6792#64).toNat = 6792 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    (Discv5.RequestMessage.RISCV64.regionSpan (r := headerLoan s) (offset := 0) (width := 8) valid (by change 0 + 8 ≤ 8; decide))

theorem cache_word {p : Placement} {initial s : Machine} {actual : Nat} {base address : Address}
    (entry : Entry p actual initial base) (frame : Frame p initial s)
    (span : Span (headerLoan initial) address 8) :
    mappedBytes (view p s) address 8 = mappedBytes (view p initial) address 8 :=
  mapped_read_equal _ _ _ _ (fun i fit => read_unchanged entry frame (.inr (.inr (.inr (.inl (span i fit))))))

theorem cache_aligned {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) : (lengthField s).toNat % 8 = 0 := by
  have aligned : (byteList s).toNat % 8 = 0 :=
    Discv5.RequestMessage.RISCV64.aligned_add entry.scratchAligned (n := 6776) (by decide) (by decide)
  exact Discv5.RequestMessage.RISCV64.aligned_add aligned (n := 16) (by decide) (by decide)

theorem load_cache_at {p : Placement} {initial s : Machine} {actual : Nat} {base : Address} {i j : Fin 50}
    (entry : Entry p actual initial base) (current : Frame p initial s)
    (pc : s.regs.get? .PC = some (sitePC base i)) (dst : Gpr)
    (imm : BitVec 12) (position : s.regs.get? .x18 = some (byteList initial))
    (opcode : (siteAt i).scalar = .LOAD (imm, .Regidx 18, .Regidx dst.number, false, 8))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (span : Span (headerLoan initial) (byteList initial + imm.signExtend 64) 8)
    (aligned : (byteList initial + imm.signExtend 64).toNat % 8 = 0) :
    let addr := byteList initial + imm.signExtend 64
    let t := writeAdvance base i s dst (mappedBytes (view p initial) addr 8) (sitePC base j)
    BodyReplay base (link initial) s [event base i addr] t ∧ Frame p initial t := by
  intro addr
  let ready := prepared base i s
  have frame : Frame p initial ready := current.put .nextPC _ rfl
  have pointer : Gpr.read ready .x18 = some (byteList initial) :=
    (read_put_other s .nextPC .x18 _ (by decide)).trans position
  have source : (rX_bits (.Regidx 18#5)).run ready = .ok (byteList initial) ready := Gpr.run_read _ .x18 _ pointer
  have within : ∀ j < 8, CanRead p initial (addr + BitVec.ofNat 64 j) :=
    fun j bound => .inl (.inr (.inr (.inl (span j bound))))
  have head : CanRead p initial addr := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using within 0 (by decide)
  have readAddr : (get_transformed_data_addr (.Regidx 18#5) (imm.signExtend 64) (.Load .Data) 8).run ready =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) ready := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, run_map, source]
    have address := entry.platform.readAddress ready frame.stable addr head
    change (transform_effective_address (.Virtaddr (byteList initial + imm.signExtend 64)) (.Load .Data)).run ready =
      .ok (.Virtaddr addr) ready at address
    rw [address]
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile ready frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have grant := entry.platform.readWord ready frame.stable addr within aligned
  have native := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mprv user translation grant.ordinary aligned
  have value : (vmem_read (.Regidx 18#5) (imm.signExtend 64) 8 (.Load .Data) false false false).run ready =
      .ok (.Ok (mappedBytes (view p initial) addr 8)) ready := by
    have same := cache_word entry frame span
    change mappedBytes (view p ready) addr 8 = mappedBytes (view p initial) addr 8 at same
    rw [same] at native
    simp only [EStateM.run] at readAddr native
    simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
      MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
      bind, EStateM.bind, pure, EStateM.pure, readAddr, native]
  refine write_at entry current pc dst _ addr ?_ next ?_
  · rw [opcode]
    change (execute_LOAD imm (.Regidx 18) (.Regidx dst.number) false 8).run ready = _
    simp only [execute_LOAD, run_bind, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
    erw [show (LeanRV64D.assert ((8 : Nat) ≤b Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29").run ready = .ok () ready from rfl]
    dsimp only
    erw [value]
    dsimp only
    simp only [run_bind, RETIRE_SUCCESS]
    erw [show extend_value false (mappedBytes (view p initial) addr 8) =
      mappedBytes (view p initial) addr 8 from BitVec.signExtend_eq _, dst.run_write _ _]
    rfl
  · have address : effectiveAddress s (siteAt i) = addr := by
      unfold effectiveAddress
      rw [opcode]
      change (s.regs.get? .x18).getD 0 + imm.signExtend 64 = addr
      rw [position, Option.getD_some]
    simp only [observed, event, address]

theorem Cursor.loadCache {p : Placement} {initial s : Machine} {actual : Nat} {base : Address} {i j : Fin 50}
    (entry : Entry p actual initial base) (c : Cursor p initial base i s) (dst : Gpr)
    (imm : BitVec 12) (position : s.regs.get? .x18 = some (byteList initial))
    (opcode : (siteAt i).scalar = .LOAD (imm, .Regidx 18, .Regidx dst.number, false, 8))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset)
    (span : Span (headerLoan initial) (byteList initial + imm.signExtend 64) 8)
    (aligned : (byteList initial + imm.signExtend 64).toNat % 8 = 0) :
    let addr := byteList initial + imm.signExtend 64
    let t := writeAdvance base i s dst (mappedBytes (view p initial) addr 8) (sitePC base j)
    BodyReplay base (link initial) s [event base i addr] t ∧ Cursor p initial base j t := by
  intro addr t
  obtain ⟨native, frame⟩ := load_cache_at entry c.frame c.pc dst imm position opcode next span aligned
  refine ⟨native, ⟨frame, read_put _ _ _, ?_, ?_⟩⟩
  · cases dst <;> simp (config := {decide := true}) only [t, writeAdvance, Gpr.write, prepared, read_put_other, c.stack]
  · cases dst <;> exact c.memory

theorem rounded_action_size {n : Nat} (fit : n ≤ 1280) :
    ((BitVec.ofNat 64 n + 63#64) &&& (-8#64)) = BitVec.ofNat 64 (length n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have small : n < 2 ^ 64 := by omega
  have sumSmall : n + 63 < 2 ^ 64 := by omega
  have lengthSmall : length n < 2 ^ 64 := by unfold length dataOffset; omega
  change ((n % 2^64 + 63) % 2^64 &&& 18446744073709551608) = length n % 2^64
  rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sumSmall, Nat.mod_eq_of_lt lengthSmall]
  let m := n + 63
  have upper : (m &&& 18446744073709551608) / 8 = m / 8 := by
    change (m &&& 18446744073709551608) / 2^3 = m / 8
    rw [Nat.and_div_two_pow]
    have mask : 18446744073709551608 / 2^3 = 2^61 - 1 := by decide
    rw [mask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by dsimp [m]; omega)]
  have lower : (m &&& 18446744073709551608) % 8 = 0 := by
    change (m &&& 18446744073709551608) % 2^3 = 0
    rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc]
    change m &&& 0 = 0
    exact Nat.and_zero _
  change (m &&& 18446744073709551608) = length n
  have split := Nat.mod_add_div (m &&& 18446744073709551608) 8
  unfold length dataOffset
  omega

end Discv5.SendPacket.RISCV64
