import ImportedProofs.Secp256k1Sign.DatagramEmptyLoaderRISCV64

namespace Discv5.OnDatagram.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM (total ordinary machine Board Backed machine_board machine_byte)
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform TranslatedMemory)
open Crypto.AES128CTR.RISCV64 (CtrRoutine literals)
open Crypto.Baseline (Region)

set_option maxRecDepth 55000
set_option maxHeartbeats 5800000

open Discv5.PacketDecode.RISCV64 (scope inputBuffer nodeIdBuffer headerBuffer stackBuffer
  imageRegion protocolRegion ctrRegion constantRegion linkedAddress ctrAddress literalAddress
  fetchExtent protocolBytes Readable Writable WrapperLoaded DatagramLoader)
open Discv5.MessageDecrypt.RISCV64 (childView child_executable child_code_readonly child_scoped)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.AES128CTR.RISCV64 (CtrCodeLoaded CtrLiteralsLoaded)

variable {s : CPU} {m : RegisterMachine}
open Discv5.RISCV64.UserRAM (Resident resident)
open Discv5.PacketDecode.RISCV64 (Deployment copySites resumePC LoadPlatform authBase loadBEAddress)

theorem board (h : Running runtime m s) : Board m :=
  (machine_board cpu total).transfer h.system

theorem populated (h : Running runtime m s) : Resident m :=
  (resident cpu).retain h.ram

theorem narrow (h : Running runtime m s) : Backed decoder.layout m (childView loan s) := by
  have p := child_scoped loan s
  refine ⟨fun _ => rfl,?_,p.exec,p.read,?_⟩
  · intro q hq
    have l := allowed q hq
    exact ⟨lt_of_lt_of_le l (by decide : total ≤ 16777216),populated h q l⟩
  · intro q hq
    have w : loan.exclusive q := by
      by_contra no
      by_cases atq : loan.protected q
      · cases e : s.mem.perm q <;>
          simp [MessageDecrypt.RISCV64.child_perm,MessageDecrypt.RISCV64.childPermission,atq,e,no] at hq
      · simp [MessageDecrypt.RISCV64.child_perm,MessageDecrypt.RISCV64.childPermission,atq] at hq
    exact ⟨.inr w,w⟩

theorem Mounted.scope (a : Mounted s) :
    PacketDecode.RISCV64.scope .node (childView loan s) input.inbound.size = loan := a.loan_eq

theorem Mounted.deployment (a : Mounted s) (h : Running runtime m s) :
    Deployment decoder.layout ordinary placement .node (childView loan s) input.inbound m := by
  refine ⟨(narrow h).platform (board h) (fun q hq => (stored q hq).1),?_,?_,?_,?_,
    fun _ _ _ _ eq => eq,fun _ => rfl,fun _ hq => hq,?_,?_,?_⟩
  · apply MessageDecrypt.RISCV64.child_virtual_state
    exact ⟨h.mapped.regs,fun q hq => h.mapped.ram q (allowed _ hq)⟩
  · rw [a.scope];exact fun _ => Iff.rfl
  · rw [a.scope];exact fun _ hq => hq
  · rw [a.scope];exact fun q hq => ⟨q,hq,rfl⟩
  · change ∀ k ∈ copySites, executable (resumePC .node k)
    unfold executable
    decide +kernel
  · intro i
    exact (a.image _ (known i).1).trans (known i).2
  · intro ready sys frame src dst width space
    apply copy_boundary ((board h).transfer sys) ((populated h).retain frame) _ _ space.apart
    · intro q hq
      exact allowed _ (a.scope ▸ space.source q hq)
    · intro q hq
      exact stored _ (a.scope ▸ space.target q hq)

end Discv5.OnDatagram.RISCV64.Example
