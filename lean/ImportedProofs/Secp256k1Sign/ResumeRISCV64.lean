import ImportedProofs.Secp256k1Sign.ResultRISCV64
import ImportedProofs.Secp256k1Sign.TailRunRISCV64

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


structure TailLoader (layout : TranslatedMemory) (linked : LinkLayout) (s : CPU) : Prop where
  execute : ∀ j < (image linked).length, (s.mem.perm (linkedAddress linked + BitVec.ofNat 64 j)).x = true
  away : ∀ j < (image linked).length, ¬ (output s).Contains (linkedAddress linked + BitVec.ofNat 64 j)
  restore : ∀ j < 13, (Access.read (frameSP s + BitVec.ofNat 64 (j * 8)) .double).permitted s.mem = true
  saved : ∀ j < 104, layout.observed (frameSP s + BitVec.ofNat 64 j)

namespace Prefix
variable (h : Prefix layout ordinary linked env tick entered m previous final s domain challenge ephemeral before prior)
    (call : AtCall layout ordinary linked env tick entered final child scope s before prior c)
    (body : Body layout ordinary linked env tick entered child last schedule s before prior c events out)
include h call body

theorem outside (loader : SignLoader layout linked s scope) (p : Addr) (seen : layout.observed p)
    (off : ¬ (stack s).Contains p) (apart : ¬ (output s).Contains p) :
    out.mem.read8 p = s.mem.read8 p := by
  have clear : ¬ (borrowScope (signAddress linked) c.cpu).exclusive p := by
    rintro (scratch | dst)
    · apply off
      have low := call.site.entry.stackSize
      simp only [privateStack,stackRegion,call.site.sp,Region.Contains] at scratch
      simp only [stack,stackRegion,Region.Contains]
      bv_omega
    · rw [call.site.output_eq] at dst
      exact apart dst
  apply Eq.trans (read8_of_cell _ (body.run.2.2.1 _ (loader.protectedBytes _ seen) clear))
  rw [call.call.dispatches.2.2.2.2.2]
  exact h.hash.outside h.copies loader.entry.stackSize p seen off

theorem restore (loader : SignLoader layout linked s scope) (tail : TailLoader layout linked s)
    (j : Nat) (hj : j < 13) :
    (Access.read (out.reg 2 + BitVec.ofNat 64 (j * 8)) .double).permitted out.mem = true := by
  have sp : out.reg 2 = frameSP s := body.run.2.1.stack.trans call.site.sp
  rw [sp]
  apply IDVerify.RISCV64.restore_read_with_permissions _ _ (tail.restore j hj)
  · exact fun _ _ => body.rights _
  intro i hi old
  change i < 8 at hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at old ⊢
  have fit : j * 8 + i < 104 := by omega
  have kept := loader.protectedBytes _ (tail.saved _ fit)
  have low := loader.entry.stackSize
  have clear : ¬ (borrowScope (signAddress linked) c.cpu).exclusive
      (frameSP s + BitVec.ofNat 64 (j * 8 + i)) := by
    rintro (scratch | dst)
    · simp only [privateStack,stackRegion,call.site.sp,frameSP,Region.Contains] at scratch
      bv_omega
    · rw [call.site.output_eq] at dst
      apply loader.entry.outputSeparate _ ⟨?_,dst⟩
      simp only [stack,stackRegion,frameSP,Region.Contains]
      bv_omega
  have eager := h.eager _ old
  simp only [Arm64.Memory.isLazyFree,body.run.2.2.1 _ kept clear,call.call.dispatches.2.2.2.2.2]
  rw [sign_memory] at eager
  exact eager

theorem tail_grants (loader : SignLoader layout linked s scope) (tail : TailLoader layout linked s) :
    FetchForBlock out (statusSites linked (decide (out.reg 10 = 4))) ∧
      FetchForBlock (translate out) (exitSuffix linked) := by
  apply tail_grants_of_loader (body.run.2.1.pc.trans call.site.link)
  · apply loader.caller.retained_sites body.rights
    exact fun i hi => h.outside call body loader _ (loader.caller.observed i hi)
      (loader.away i hi) (tail.away i hi)
  · intro i hi
    rw [← body.rights]
    exact tail.execute i hi
  · exact h.restore call body loader tail

end Prefix
end Discv5.IDSign.RISCV64
