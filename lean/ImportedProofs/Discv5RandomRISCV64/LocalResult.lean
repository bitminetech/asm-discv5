import ImportedProofs.Discv5RandomRISCV64.Child

namespace Discv5.Random.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (SamePermission NativeEffects applyPeer_effects)

set_option maxRecDepth 1000000
set_option maxHeartbeats 2500000

theorem LogicalLocalPath.keeps_image {linked : LinkedImage} {base : Addr} {s out : CPU}
    {steps} (path : LogicalLocalPath linked base s steps out)
    (loaded : WrapperLoaded linked base s.mem) (exec : s.mem.canExec base 156 = true) :
    WrapperLoaded linked base out.mem ∧ out.mem.canExec base 156 = true ∧ SamePermission s out := by
  induction path with
  | nil => exact ⟨loaded,exec,fun _ => rfl⟩
  | @cons s out site tail op head rest ih =>
    have valid := head.data
    have fetch := no_local_image_write ⟨op,site.encoding.width⟩ s loaded exec valid
    have next := (permitted_step_exec ⟨op,site.encoding.width⟩ s _ _).trans exec
    obtain ⟨loaded',exec',permission⟩ := ih fetch next
    exact ⟨loaded',exec',fun a => (Discv5.Reseed.RISCV64.step_keeps_permissions
      ⟨op,site.encoding.width⟩ s a).trans (permission a)⟩

theorem ScheduledLocal.effects {layout ordinary linked base before after schedule sites trace}
    (path : ScheduledLocal layout ordinary linked base before schedule sites trace after) :
    NativeEffects before after := by
  induction path with
  | nil => exact .refl _
  | cons _ _ _ _ _ _ effect _ ih =>
    exact ((applyPeer_effects _ _).trans effect).trans ih

theorem LogicalLocalPath.entry {linked : LinkedImage} {base : Addr} {s : CPU}
    (fit : base.toNat + 156 ≤ 2^64) (alignment : base.toNat % 4 = 0)
    (pc : s.pc = base) (loaded : WrapperLoaded linked base s.mem)
    (executable : s.mem.canExec base 156 = true)
    (allowed : ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace
      ((entryBlock linked).filterMap projectedInstruction) s, a.permitted s.mem = true) :
    LogicalLocalPath linked base s (entryBlock linked)
      (run ((entryBlock linked).filterMap projectedInstruction) s) ∧
    (run ((entryBlock linked).filterMap projectedInstruction) s).pc = base + 34#64 := by
  have linear := (linear_spans linked).1
  exact (LinearMemory.of_trace linear loaded executable allowed).replay linear
    (fun site h => List.mem_of_mem_take h) fit alignment (by simpa only [BitVec.add_zero] using pc)

theorem LogicalLocalPath.restore {linked : LinkedImage} {base : Addr} {s : CPU}
    (fit : base.toNat + 156 ≤ 2^64) (alignment : base.toNat % 4 = 0)
    (pc : s.pc = base + 124#64) (loaded : WrapperLoaded linked base s.mem)
    (executable : s.mem.canExec base 156 = true)
    (spAligned : (s.reg 2).toNat % 16 = 0)
    (readable : ∀ a ∈ Discv5.Reseed.RISCV64.saveLocations,
      s.mem.canRead (s.reg 2 + BitVec.ofNat 64 a.2) 8 = true) :
    LogicalLocalPath linked base s (restoreBlock linked ++ [returnSite])
      ((⟨.ret,2⟩ : Instruction).step (run ((restoreBlock linked).filterMap projectedInstruction) s)) := by
  have linear := (linear_spans linked).2.2.2
  have access := restore_accesses linked s spAligned readable
  obtain ⟨first,lastPC⟩ := (LinearMemory.of_trace linear loaded executable access).replay linear
    (fun site h => List.mem_of_mem_drop (List.mem_of_mem_take h)) fit alignment (by simpa only [BitVec.add_zero] using pc)
  obtain ⟨live,fetch,_⟩ := first.keeps_image loaded executable
  exact first.append (return_at lastPC fit alignment live fetch)

end Discv5.Random.RISCV64
