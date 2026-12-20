import ImportedProofs.Secp256k1Sign.BodyRISCV64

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

theorem CopySequence.high_registers (h : CopySequence s domain challenge ephemeral before) :
    before.reg 24 = s.reg 24 ∧ before.reg 25 = s.reg 25 := by
  have old : (entryState s).reg 24 = s.reg 24 ∧ (entryState s).reg 25 = s.reg 25 := by
    simp (config := {decide := true}) [entryState,prefixOps,savedRegs,Instruction.step,CPU.put,CPU.reg,
      CPU.advance,CPU.write]
  exact ⟨h.destinationSaved.s8.trans (h.ephemeralSaved.s8.trans
    (h.challengeSaved.s8.trans (h.domainSaved.s8.trans old.1))),
    h.destinationSaved.s9.trans (h.ephemeralSaved.s9.trans
    (h.challengeSaved.s9.trans (h.domainSaved.s9.trans old.2)))⟩

variable {child last : RegisterMachine} {c : Nested (signAddress linked)}
    {schedule : MemorySchedule scope.protected} {events : List (List Access)} {out : CPU}

namespace Prefix
variable (h : Prefix layout ordinary linked env tick entered m previous final s domain challenge ephemeral before prior)
    (call : AtCall layout ordinary linked env tick entered final child scope s before prior c)
include h call

theorem registers : ∀ r ∈ ([3,4,24,25] : List Reg), c.cpu.reg r = s.reg r := by
  have old := h.copies.sequence.high_registers
  have saved := h.copies.sequence.abi_registers
  intro r hr
  rw [call.call.call,← show signChild linked prior =
    entryStateAt linked (linkedAddress linked) (prepared prior) from rfl, ← sign_entry_eq]
  have setup (k : Reg) (l : k ≠ 1) (a : k ≠ 10) (b : k ≠ 11) (x : k ≠ 12) (d : k ≠ 13) :=
    Edge.sign.entry_preserves_register linked (linkedAddress linked) prior k l a b x d
  have digest (k : Reg) (l : k ≠ 1) (a : k ≠ 10) (b : k ≠ 11) (x : k ≠ 12) (d : k ≠ 13) :
      (hashEntry linked (Edge.digest.prepare before)).reg k = before.reg k :=
    Edge.digest.entry_preserves_register linked (linkedAddress linked) before k l a b x d
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    rw [setup _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  · exact h.hash.gp.trans saved.1
  · exact h.hash.tp.trans saved.2
  · exact (h.hash.returns.saved (24,72) (by decide) (by decide)).trans
      ((digest 24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans old.1)
  · exact (h.hash.returns.saved (25,80) (by decide) (by decide)).trans
      ((digest 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans old.2)

theorem saved (visible : ∀ i < 104, layout.observed (frameSP s + BitVec.ofNat 64 i)) :
    ∀ i < 104, c.cpu.mem.read8 (frameSP s + BitVec.ofNat 64 i) =
      (entryState s).mem.read8 (frameSP s + BitVec.ofNat 64 i) := by
  have low := call.site.entry.stackSize
  rw [call.call.dispatches.2.2.2.2.2]
  exact saved_memory_through_hash (hash_child_stack (linked := linked) h.copies.sequence)
    (hash_arguments_from_copies h.copies.sequence linked).2.2.1
    (by unfold frameSP;bv_omega) (by unfold frameSP;bv_omega)
    (saved_memory_through_copies visible h.copies.domainCopy h.copies.challengeCopy
      h.copies.ephemeralCopy h.copies.destinationCopy) h.hash.frame

theorem abi (loader : SignLoader layout linked s scope) (body : Body layout ordinary linked env tick entered child last schedule s before prior c events out)
    (even : s.reg 1 &&& ~~~(1#64) = s.reg 1)
    (visible : ∀ i < 104, layout.observed (frameSP s + BitVec.ofNat 64 i)) :
    let result := exitState (translate out)
    WrapperReturnABI s result ∧ result.reg 24 = s.reg 24 ∧ result.reg 25 = s.reg 25 := by
  apply body.run.frame call.site.sp even (h.registers call) (h.saved call visible)
  intro i hi
  have low := call.site.entry.stackSize
  have onStack : (stack s).Contains (frameSP s + BitVec.ofNat 64 i) := by
    simp only [stack,stackRegion,frameSP,Region.Contains]
    bv_omega
  refine ⟨?_,?_⟩
  · exact loader.protectedBytes _ (visible i hi)
  · rintro (scratch | dst)
    · simp only [privateStack,stackRegion,call.site.sp,frameSP,Region.Contains] at scratch
      bv_omega
    · rw [call.site.output_eq] at dst
      exact call.site.entry.outputSeparate _ ⟨onStack,dst⟩

end Prefix
end Discv5.IDSign.RISCV64
