import Proofs.Discv5ShellSendRISCV64LinuxScalar
import Proofs.Discv5ShellSockaddrRISCV64LinuxHalfStore

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ENREndpoint.RISCV64

set_option linter.unusedSimpArgs false

private theorem readMapped {place : Placement} {initial s : Machine} {table : DescriptorTable}
    {socket : Socket} {action : Action} (entry : Entry place table socket action initial)
    (stable : RuntimeStable place initial s)
    (src : GPR) (origin : Address) (known : src.read s = some origin) (off : Address) (width : Nat)
    (validWidth : width = 4 ∨ width = 8) (loan : ∀ i < width, Readable initial action (origin + off + BitVec.ofNat 64 i))
    (alignment : (origin + off).toNat % width = 0) :
    (vmem_read (.Regidx src.number) off width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (currentView place s) (origin + off) width)) s := by
  have first : Readable initial action (origin + off) := by
    have widthPositive : 0 < width := by omega
    simpa only [BitVec.add_zero] using loan 0 widthPositive
  have source : (get_transformed_data_addr (.Regidx src.number) off (.Load .Data) width).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (origin + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, src.runRead s _ known,
      run_map, entry.dataUnmasked s stable _ first]
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.dataProfile s stable
  have user : s.regs.get? .cur_privilege = some .User :=
    stable.1.trans entry.user
  have ram := (entry.loadRAM s stable _ width validWidth alignment loan).ordinary
  have nativeRead : (vmem_read_addr (.Virtaddr (origin + off)) width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (currentView place s) (origin + off) width)) s := by
    rcases validWidth with rfl | rfl
    · exact dword_vmem_from_RAM status mode atStatus mprv user translation ram alignment
    · exact Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mprv user translation ram alignment
  simp only [EStateM.run] at source nativeRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, nativeRead]

theorem runLoad64 {place : Placement} {initial s : Machine} {table : DescriptorTable}
    {socket : Socket} {action : Action} (entry : Entry place table socket action initial)
    (stable : RuntimeStable place initial s)
    (rf : Registers) (known : agrees s rf) (dst src : GPR) (imm : BitVec 12)
    (loan : ∀ i < 8, Readable initial action (rf src + imm.signExtend 64 + BitVec.ofNat 64 i))
    (aligned : (rf src + imm.signExtend 64).toNat % 8 = 0) :
    (execute_LOAD imm (r src.number) (r dst.number) false 8).run s =
      .ok (.Retire_Success ()) (dst.write s (mappedBytes (currentView place s) (rf src + imm.signExtend 64) 8)) := by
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
  let value : BitVec 64 := mappedBytes (currentView place s) (rf src + imm.signExtend 64) 8
  have committed : (wX_bits (.Regidx dst.number) (extend_value false value)).run s =
      .ok () (dst.write s value) := by rw [data]; exact dst.runWrite s _
  have effect : ((wX_bits (.Regidx dst.number) (extend_value false value) >>= fun _ =>
      pure RETIRE_SUCCESS) : SailM ExecutionResult).run s =
      .ok (.Retire_Success ()) (dst.write s value) := by
    simp only [run_bind, committed, run_pure, RETIRE_SUCCESS]
  simpa only [value] using effect

set_option maxHeartbeats 3500000 in
private theorem writeMapped {place : Placement} {initial s : Machine} {table : DescriptorTable}
    {socket : Socket} {action : Action} (entry : Entry place table socket action initial)
    (stable : RuntimeStable place initial s)
    (reg : GPR) (origin : Address) (known : reg.read s = some origin)
    (off : Address)
    (alignment : (origin + off).toNat % 8 = 0) (loan : ∀ i < 8, Writable initial (origin + off + BitVec.ofNat 64 i))
    (bytes : BitVec (8 * 8)) :
    (vmem_write (.Regidx reg.number) off 8 bytes (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s (place.backing (origin + off)) 8 bytes) := by
  have ram := entry.storeRAM s stable _ 8 (.inr (.inr rfl)) alignment loan
  have source : (get_transformed_data_addr (.Regidx reg.number) off (.Store .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (origin + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reg.runRead s _ known,
      run_map, ram.unmasked]
  have nativeWrite : (vmem_write_addr (.Virtaddr (origin + off)) 8 bytes (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s (place.backing (origin + off)) 8 bytes) :=
    virtualWrite8 ram alignment bytes
  simp only [EStateM.run] at source nativeWrite
  simp [vmem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, nativeWrite]

theorem runStore64 {place : Placement} {initial s : Machine} {table : DescriptorTable}
    {socket : Socket} {action : Action} (entry : Entry place table socket action initial)
    (stable : RuntimeStable place initial s)
    (rf : Registers) (known : agrees s rf) (src dst : GPR) (imm : BitVec 12)
    (loan : ∀ i < 8, Writable initial (rf dst + imm.signExtend 64 + BitVec.ofNat 64 i))
    (aligned : (rf dst + imm.signExtend 64).toNat % 8 = 0) :
    (execute_STORE imm (r src.number) (r dst.number) 8).run s =
      .ok (.Retire_Success ()) (writeRAM s (place.backing (rf dst + imm.signExtend 64)) 8 (rf src)) := by
  have writes := writeMapped entry stable dst (rf dst) (known dst) (imm.signExtend 64) aligned loan (rf src)
  have assertion : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb (rf src) ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) =
      rf src := by
    change ((rf src).extractLsb' 0 64).setWidth 64 = _
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    try rfl
  simp only [execute_STORE, run_bind, run_pure,
    show Int.toNat (8 : Int) = 8 from rfl, assertion,
    src.runRead s _ (known src), show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
  erw [low, writes]
  rfl

end Discv5.ShellSend.RISCV64.Linux
