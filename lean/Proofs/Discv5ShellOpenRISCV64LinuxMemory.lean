import Proofs.Discv5ShellReceiveRISCV64LinuxScalar
import Proofs.Discv5ENREndpointRISCV64RAM
import Proofs.Discv5StoreBERISCV64RAM
import Requirements.Discv5ShellOpenRISCV64LinuxEntry

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ENREndpoint.RISCV64
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite virtualByteWrite patchRAM)

set_option linter.unusedSimpArgs false

private theorem readMapped {place : Placement} {initial s : Machine} {ep : UDPEndpoint} (entry : Entry place ep initial)
    (stable : RuntimeStable place initial s)
    (src : GPR) (origin : Address) (known : src.read s = some origin) (off : Address) (width : Nat)
    (validWidth : width = 4 ∨ width = 8) (loan : ∀ i < width, inRegions (readableRegions initial) (origin + off + BitVec.ofNat 64 i))
    (alignment : (origin + off).toNat % width = 0) :
    (vmem_read (.Regidx src.number) off width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (memoryView place s) (origin + off) width)) s := by
  have first : inRegions (readableRegions initial) (origin + off) := by
    have widthPositive : 0 < width := by omega
    simpa only [BitVec.add_zero] using loan 0 widthPositive
  have source : (get_transformed_data_addr (.Regidx src.number) off (.Load .Data) width).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (origin + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, src.runRead s _ known,
      run_map, entry.dataUnmasked s stable _ first]
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.dataProfile s stable
  have user : s.regs.get? .cur_privilege = some .User :=
    stable.1.trans entry.user
  have ram := (entry.loadRAM s stable _ width (by rcases validWidth with rfl | rfl <;> simp) alignment loan).ordinary
  have nativeRead : (vmem_read_addr (.Virtaddr (origin + off)) width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (memoryView place s) (origin + off) width)) s := by
    rcases validWidth with rfl | rfl
    · exact dword_vmem_from_RAM status mode atStatus mprv user translation ram alignment
    · exact Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mprv user translation ram alignment
  simp only [EStateM.run] at source nativeRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, nativeRead]

theorem runLoad64 {place : Placement} {initial s : Machine} {ep : UDPEndpoint} (entry : Entry place ep initial)
    (stable : RuntimeStable place initial s)
    (rf : Registers) (known : agrees s rf) (dst src : GPR) (imm : BitVec 12)
    (loan : ∀ i < 8, inRegions (readableRegions initial) (rf src + imm.signExtend 64 + BitVec.ofNat 64 i))
    (aligned : (rf src + imm.signExtend 64).toNat % 8 = 0) :
    (execute_LOAD imm (r src.number) (r dst.number) false 8).run s =
      .ok (.Retire_Success ()) (dst.write s (mappedBytes (memoryView place s) (rf src + imm.signExtend 64) 8)) := by
  have ram := readMapped entry stable src (rf src) (known src) (imm.signExtend 64) 8 (.inr rfl) loan
    aligned
  have limit : (LeanRV64D.assert ((8 : Nat) ≤b Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29").run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, limit,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, show Int.toNat (8 : Int) = 8 from rfl]
  rw [ram]
  dsimp only [run_bind]
  have data (value : BitVec 64) : extend_value false value = value := by
    change value.signExtend 64 = value
    simp
  let value : BitVec 64 := mappedBytes (memoryView place s) (rf src + imm.signExtend 64) 8
  have committed : (wX_bits (.Regidx dst.number) (extend_value false value)).run s =
      .ok () (dst.write s value) := by rw [data]; exact dst.runWrite s _
  have effect : ((wX_bits (.Regidx dst.number) (extend_value false value) >>= fun _ =>
      pure RETIRE_SUCCESS) : SailM ExecutionResult).run s =
      .ok (.Retire_Success ()) (dst.write s value) := by
    simp only [run_bind, committed, run_pure, RETIRE_SUCCESS]
  simpa only [value] using effect

set_option maxHeartbeats 3500000 in
private theorem writeMapped {place : Placement} {initial s : Machine} {ep : UDPEndpoint} (entry : Entry place ep initial)
    (stable : RuntimeStable place initial s)
    (reg : GPR) (origin : Address) (known : reg.read s = some origin)
    (off : Address) (width : Nat) (widthOK : width = 1 ∨ width = 4 ∨ width = 8)
    (alignment : (origin + off).toNat % width = 0) (loan : ∀ i < width, inRegions (writableRegions initial) (origin + off + BitVec.ofNat 64 i))
    (bytes : BitVec (8 * width)) :
    (vmem_write (.Regidx reg.number) off width bytes (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s (place.backing (origin + off)) width bytes) := by
  have ram := entry.storeRAM s stable _ width (by rcases widthOK with rfl | rfl | rfl <;> simp) alignment loan
  have source : (get_transformed_data_addr (.Regidx reg.number) off (.Store .Data) width).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (origin + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reg.runRead s _ known,
      run_map, ram.unmasked]
  have nativeWrite : (vmem_write_addr (.Virtaddr (origin + off)) width bytes (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s (place.backing (origin + off)) width bytes) :=
    by
      rcases widthOK with rfl | rfl | rfl
      · have single : (split_on_page_boundary (origin + off) 1).run s = .ok (1, 0) s := by
          have sameAddress (v : Address) : Sail.BitVec.subInt (Sail.BitVec.addInt v 1) 1 = v := by
            simp only [Sail.BitVec.subInt, Sail.BitVec.addInt]
            exact BitVec.add_sub_cancel v (BitVec.ofInt 64 1)
          simp [split_on_page_boundary, run_pure, sameAddress]
        have byteState (byte : BitVec 8) : writeRAM s (place.backing (origin + off)) 1 byte =
            patchRAM s (place.backing (origin + off)) byte := by
          have bound := (place.backing (origin + off)).isLt
          simp [writeRAM, patchRAM, List.range_succ, Nat.mod_eq_of_lt bound]
        have byteRAM : OrdinaryByteWrite s (origin + off) (place.backing (origin + off)) :=
          ⟨ram.trans, ram.permit, fun b => byteState b ▸ ram.data b, ram.unmasked, single,
            ram.mstatus, ram.user, ram.translationMode⟩
        exact (byteState bytes).symm ▸ virtualByteWrite byteRAM bytes
      · exact virtualWrite4 ram alignment bytes
      · exact virtualWrite8 ram alignment bytes
  simp only [EStateM.run] at source nativeWrite
  simp [vmem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, nativeWrite]

theorem runStore {place : Placement} {initial s : Machine} {ep : UDPEndpoint} (entry : Entry place ep initial)
    (stable : RuntimeStable place initial s)
    (rf : Registers) (known : agrees s rf) (src dst : GPR) (imm : BitVec 12)
    (width : Nat) (widthOK : width = 1 ∨ width = 4 ∨ width = 8)
    (loan : ∀ i < width, inRegions (writableRegions initial) (rf dst + imm.signExtend 64 + BitVec.ofNat 64 i))
    (aligned : (rf dst + imm.signExtend 64).toNat % width = 0) :
    (execute_STORE imm (r src.number) (r dst.number) width).run s =
      .ok (.Retire_Success ()) (writeRAM s (place.backing (rf dst + imm.signExtend 64)) width ((rf src).setWidth (8 * width))) := by
  have writes := writeMapped entry stable dst (rf dst) (known dst) (imm.signExtend 64) width widthOK aligned loan ((rf src).setWidth (8 * width))
  have bits (w : Nat) (positive : 0 < w) (v : Address) :
      (Sail.BitVec.extractLsb v ((w : Int) * 8 - 1).toNat 0).setWidth (8 * w) =
        v.setWidth (8 * w) := by
    have count : ((w : Int) * 8 - 1).toNat + 1 = 8 * w := by omega
    change (v.extractLsb' 0 _).setWidth (8 * w) = _
    rw [show ((w : Int) * 8 - 1).toNat - 0 + 1 = 8 * w by simpa using count]
    rw [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  have runSource := src.runRead s _ (known src)
  have positive : 0 < width := by rcases widthOK with rfl | rfl | rfl <;> decide
  have check : (LeanRV64D.assert (width ≤b Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29").run s = .ok () s := by
    rcases widthOK with rfl | rfl | rfl <;> rfl
  simp only [execute_STORE, run_bind, run_pure, check,
    show Int.toNat (width : Int) = width from Int.toNat_natCast width,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
  rw [runSource]
  dsimp only [run_bind]
  erw [bits width positive, writes]
  rfl

end Discv5.ShellOpen.RISCV64.Linux
