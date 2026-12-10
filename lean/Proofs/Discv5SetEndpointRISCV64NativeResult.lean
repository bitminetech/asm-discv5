import Proofs.Discv5SetEndpointRISCV64NativeGuard
import Proofs.Discv5SetEndpointRISCV64Raw

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.EntrySet (capacity slotSize)
open Discv5.EntrySet.RISCV64 (slotByte oldEntries)

theorem native_reference_execution {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) :
    ∃ n t, NativeRun (link s) s n t ∧ t.regs.get? .PC = some (link s) ∧
      Frame p s t ∧ Result p s t ∧
      t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr s i) ∧
      (∀ slot < capacity, ∀ off < slotSize,
        slotByte p s t slot off =
          (Discv5.SetEndpoint.rawUpdate (oldEntries p s) (slotByte p s s) (requestedEntries p s)).bytes slot off) ∧
      (∀ m u, NativeRun (link s) s m u → u.regs.get? .PC = some (link s) → u = t) := by
  obtain ⟨t,trace,completed,frame,result,sp,saved,raw⟩ := reference_execution entry
  have native := completed.1.guarded entry
  refine ⟨trace.length,t,native,completed.2,frame,result,sp,saved,raw,?_⟩
  intro m u candidate ended
  obtain ⟨k,following,count⟩ := native.extension candidate completed.2
  cases following with
  | done => rfl
  | next away step rest => exact (away ended).elim

theorem native_first_return {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) :
    ∃ n t, NativeRun (link s) s n t ∧ t.regs.get? .PC = some (link s) ∧
      Result p s t ∧ Frame p s t ∧
      (∀ m u, NativeRun (link s) s m u → ∃ k, NativeRun (link s) u k t ∧ m + k = n) ∧
      (∀ m u, NativeRun (link s) s m u → m < n → ∃ v, NativeStep u v) ∧
      (∀ m u, NativeRun (link s) s m u → u.regs.get? .PC = some (link s) → u = t) := by
  obtain ⟨n,t,run,finished,frame,result,sp,saved,raw,unique⟩ := native_reference_execution entry
  exact ⟨n,t,run,finished,result,frame,
    fun _ _ part => run.extension part finished,
    fun _ _ part short => run.progress part finished short,unique⟩

theorem completed_reference {p : Placement} {s t : Machine} {base : Address} {trace : List Event}
    (entry : Entry p s base) (done : Completed p base s t trace) :
    Result p s t ∧ Frame p s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr s i) ∧
      ∀ slot < capacity, ∀ off < slotSize,
        slotByte p s t slot off =
          (Discv5.SetEndpoint.rawUpdate (oldEntries p s) (slotByte p s s) (requestedEntries p s)).bytes slot off := by
  obtain ⟨n,expected,run,finished,frame,result,sp,saved,raw,unique⟩ := native_reference_execution entry
  have same := unique trace.length t (done.1.guarded entry) done.2
  subst t
  exact ⟨result,frame,sp,saved,raw⟩

theorem completed_deterministic_length {p : Placement} {s t u : Machine} {base : Address}
    {trace other : List Event} (entry : Entry p s base)
    (left : Completed p base s t trace) (right : Completed p base s u other) :
    t = u ∧ trace.length = other.length := by
  have a := left.1.guarded entry
  have b := right.1.guarded entry
  have boundA := a.prefix_bound b left.2
  have boundB := b.prefix_bound a right.2
  have count : trace.length = other.length := by omega
  have eq : t = u := by
    have sameCount : NativeRun (link s) s trace.length u := count ▸ b
    have ⟨k,following,numbers⟩ := a.extension sameCount left.2
    have zero : k = 0 := by omega
    subst k
    cases following with | done => rfl
  exact ⟨eq,count⟩

end Discv5.SetEndpoint.RISCV64
