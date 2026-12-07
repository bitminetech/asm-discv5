import Proofs.Discv5RequestMessageRISCV64Branches
import Proofs.Discv5RequestMessageRISCV64HalfRead
import Proofs.Discv5IPLANRISCV64RAM

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.IPLAN.RISCV64 (word_vmem_from_RAM)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

theorem run_data {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (src : regidx) (origin off : Address) (known : (rX_bits src).run s = .ok origin s) (width : Nat)
    (allowed : inRegion (inputs p initial ++ [stack initial, nested initial, temporary initial]) (origin + off))
    (ram : (vmem_read_addr (.Virtaddr (origin + off)) width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) (origin + off) width)) s) :
    (vmem_read src off width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) (origin + off) width)) s := by
  have address : (get_transformed_data_addr src off (.Load .Data) width).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (origin + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, known,
      run_map, entry.platform.readAddress s frame.stable _ allowed]
  simp only [EStateM.run] at address ram
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, address, ram]

theorem execute_load {s t : Machine} (src dst : regidx) (imm : BitVec 12) (unsigned : Bool)
    (width : Nat) (size : width = 1 ∨ width = 2 ∨ width = 8) (data : BitVec (8 * width))
    (grant : (vmem_read src (imm.signExtend 64) width (.Load .Data) false false false).run s =
      .ok (.Ok data) s)
    (written : (wX_bits dst (extend_value unsigned data)).run s = .ok () t) :
      (executeScalar (.LOAD (imm, src, dst, unsigned, width))).run s =
        .ok (.Retire_Success ()) t := by
  rcases size with rfl | rfl | rfl
  all_goals
    simp only [executeScalar, MsgFinish.RISCV64.executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
      execute_LOAD, run_bind, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
    erw [show (LeanRV64D.assert ((_ : Nat) ≤b Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29").run s = .ok () s from rfl]
    dsimp only
    erw [grant]
    dsimp only
    simp only [run_bind, RETIRE_SUCCESS]
    erw [written]
    rfl

theorem data_from_grant {p : Placement} {initial s : Machine} {base address : Address} {width : Nat}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (size : width = 1 ∨ width = 2 ∨ width = 8) (alignment : address.toNat % width = 0)
    (span : ∃ r ∈ inputs p initial ++ [stack initial, nested initial, temporary initial], Span r address width) :
    (vmem_read_addr (.Virtaddr address) width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) address width)) s := by
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile s frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have ram := (entry.platform.readRam s frame.stable address width size span alignment).ordinary
  rcases size with rfl | rfl | rfl
  · exact byte_vmem_from_RAM status mode atStatus mprv user translation ram
  · exact half_vmem_from_RAM status mode atStatus mprv user translation ram alignment
  · exact word_vmem_from_RAM status mode atStatus mprv user translation ram alignment

end Discv5.RequestMessage.RISCV64
