import ImportedProofs.Secp256k1LiftX.ARM64.FieldResources
import ImportedProofs.Secp256k1LiftX.ARM64.LocalStores

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice_inside disjoint_subsets)
open Crypto.P256.ModAdd.ARM64 (writeLimbs)
open Crypto.P256.ModPow.ARM64 (cells_preserved limbs_written)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)

def LocalStore.destination : LocalStore → LimbSlot
  | .coordinate => .rawX
  | .one => .one
  | .zero => .zero

theorem LocalStore.destination_address (site : LocalStore) {initial before : State}
    (regs : WorkingRegisters initial before) :
    (site.destination.region initial).base = before.sp + site.slot := by
  rw [regs.stack]
  cases site
  · change initial.sp - 448#64 + 160#64 = initial.sp - 288#64 + 0#64
    bv_omega
  · change initial.sp - 448#64 + 288#64 = initial.sp - 288#64 + 128#64
    bv_omega
  · change initial.sp - 448#64 + 320#64 = initial.sp - 288#64 + 160#64
    bv_omega

structure LocallyAssigned (initial before after : State) (site : LocalStore) : Prop where
  fields : FieldResources initial after
  pc : after.pc = initial.pc + BitVec.ofNat 64 (site.call.offset - 16)
  live : after.status = .Running
  parity : after.readReg64 .x21 = before.readReg64 .x21
  value : site.destination.contents initial after = site.data before
  frame : ∀ p, ¬ (site.destination.region initial).Contains p → after.mem.cells p = before.mem.cells p

theorem LocalStore.assign_exact (site : LocalStore) {initial before : State}
    (r : FieldResources initial before) (pc : before.pc = initial.pc + BitVec.ofNat 64 site.offset)
    (loaded : (image initial.pc).CodeLoaded before.mem) (live : before.status = .Running) :
    LinkedExecution (images initial.pc) before (decodedEvents site.setup before) (runDecoded site.setup before) ∧
      (decodedEvents site.setup before).length ≤ 8 ∧
      LocallyAssigned initial before (runDecoded site.setup before) site := by
  let after := runDecoded site.setup before
  have dest := site.destination_address r.registers
  have grant : Crypto.P256.ModAdd.ARM64.WriteBlock before.mem (before.sp + site.slot) := by
    rw [← dest]
    cases site <;> apply Crypto.P256.ModPow.ARM64.writable_block before.mem (frameRegion initial) _
      r.frame.toReadable.valid r.frame.writes <;> change _ ≤ 448 <;> decide
  obtain ⟨run, write, next⟩ := site.replay pc loaded live grant
  have memory : after.mem = writeLimbs before.mem (site.destination.region initial).base (site.data before) := by
    rw [dest]
    exact write.memory
  have valid := site.destination.valid r
  have size : 32 ≤ (site.destination.region initial).bytes := by
    cases site <;> change 32 ≤ 32 <;> decide
  have separate : (site.destination.region initial).Disjoint (linkedRegion initial.pc) := by
    apply disjoint_subsets r.frameImage _ (fun _ h => h)
    cases site <;> exact regionSlice_inside _ _ _ r.frame.toReadable.valid (by change _ ≤ 448; decide)
  have regs : WorkingRegisters initial after := ⟨write.sp.trans r.registers.stack,
    write.output.trans r.registers.output, write.modulus.trans r.registers.table⟩
  refine ⟨run, ?_, ⟨r.after_write _ valid size separate _ regs memory,
    next, write.status.trans live, write.parity, ?_, ?_⟩⟩
  · rw [decodedEvents_length]
    cases site <;> decide +kernel
  · rw [LimbSlot.contents, memory, limbs_written]
  · intro p away
    rw [memory]
    exact cells_preserved _ _ _ _ size valid away

theorem LocalStore.assign (site : LocalStore) {initial before : State}
    (r : FieldResources initial before) (pc : before.pc = initial.pc + BitVec.ofNat 64 site.offset)
    (loaded : (image initial.pc).CodeLoaded before.mem) (live : before.status = .Running) :
    ∃ events after, LinkedExecution (images initial.pc) before events after ∧
      events.length ≤ 8 ∧ LocallyAssigned initial before after site := by
  obtain ⟨run, cost, result⟩ := site.assign_exact r pc loaded live
  exact ⟨_, _, run, cost, result⟩

end Discv5.Imported.Secp256k1LiftX.ARM64
