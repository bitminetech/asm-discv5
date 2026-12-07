import Proofs.Discv5ENREndpointRISCV64RAM
import Proofs.Discv5RequestMessageRISCV64HalfRead

namespace Discv5.ShellSockaddr.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite writeRAM)

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4500000 in
set_option maxRecDepth 20000 in
theorem virtualWrite2 {s : RAMMachine} {address physical : Address}
    (ram : OrdinaryWrite s address physical 2) (aligned : address.toNat % 2 = 0)
    (bytes : BitVec 16) :
    (vmem_write_addr (.Virtaddr address) 2 bytes (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s physical 2 bytes) := by
  obtain ⟨status, storedStatus, userPrivilege⟩ := ram.mstatus
  obtain ⟨mode, selected⟩ := ram.translationMode
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User ram.user
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align := Discv5.RequestMessage.RISCV64.read_half_aligned address aligned
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := Discv5.RequestMessage.RISCV64.read_half_single_page s address aligned
  have data := ram.data bytes
  have low : Sail.BitVec.extractLsb bytes 15 0 = bytes := by
    change bytes.extractLsb' 0 16 = bytes
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]

end Discv5.ShellSockaddr.RISCV64.Linux
