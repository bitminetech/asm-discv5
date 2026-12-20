import ImportedProofs.Secp256k1Sign.RestoredRISCV64

namespace Discv5.IDSign.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform SamePermission KeepsEager
  NativeEffects applyPeer PeerLocalPath VirtualState)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 5500000
set_option maxRecDepth 34000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    {entered m previous final : RegisterMachine} {s domain challenge ephemeral before prior : CPU}
    {scope : BorrowScope}


open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Crypto.Baseline (Region)
open Crypto.Secp256k1.Sign.RISCV64 (borrowScope privateStack)
open Discv5.Imported.Secp256k1Sign.Supplier (status)

variable {child last : RegisterMachine} {c : Nested (signAddress linked)}
    {schedule : MemorySchedule scope.protected} {events : List (List Access)} {out : CPU}

namespace Prefix
variable (h : Prefix layout ordinary linked env tick entered m previous final s domain challenge ephemeral before prior)
    (call : AtCall layout ordinary linked env tick entered final child scope s before prior c)
include h call

theorem result (loader : SignLoader layout linked s scope)
    (body : Body layout ordinary linked env tick entered child last schedule s before prior c events out)
    (visible : ∀ p, (output s).Contains p → layout.observed p) :
    let after := exitState (translate out)
    let answer := reference (inputs s)
    after.reg 10 = BitVec.ofNat 64 (status answer) ∧
    (answer.toOption = none → ∀ i : Fin 64,
      after.mem.read8 (s.reg 14 + BitVec.ofNat 64 i.val) = s.mem.read8 (s.reg 14 + BitVec.ofNat 64 i.val)) ∧
    (∀ b, answer = .ok b → b.size = 64 ∧ ∀ i : Fin b.size,
      after.mem.read8 (s.reg 14 + BitVec.ofNat 64 i.val) = b[i.val].toBitVec) := by
  obtain ⟨_,_,code,writes⟩ := body.returned.returned
  have dest := call.call.dispatches.2.2.2.2.1.symm.trans call.site.destination
  rw [dest] at writes
  refine ⟨code,?_,writes.success⟩
  intro fail i
  apply Eq.trans (read8_of_cell _ (writes.failure fail i))
  rw [call.call.dispatches.2.2.2.2.2]
  have hit := caller_region_contains_offset _ loader.entry.outputWrite.valid i.val i.isLt
  exact h.hash.outside h.copies loader.entry.stackSize _ (visible _ hit)
    (fun near => loader.entry.outputSeparate _ ⟨near,hit⟩)

end Prefix
end Discv5.IDSign.RISCV64
