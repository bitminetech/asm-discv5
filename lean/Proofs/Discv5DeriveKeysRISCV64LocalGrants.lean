import Proofs.Discv5DeriveKeysRISCV64DataTrace

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (SamePermission WrapperFetchPermission dataTrace
  step_keeps_permissions step_preserves_permission fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 2500000
set_option maxRecDepth 24000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}

open Crypto.P256.ModPow.RISCV64 (Readable Writable)

theorem AccessFrame.identity (m : Memory) : AccessFrame m m :=
  ⟨fun _ => rfl, fun _ => id⟩

private theorem in_frame (s : CPU) (off : Nat) :
    (stack s).base + BitVec.ofNat 64 (1392 + off) = frameSP s + BitVec.ofNat 64 off := by
  rw [BitVec.ofNat_add]
  change frameSP s - 1392#64 + (1392#64 + BitVec.ofNat 64 off) = _
  bv_omega

theorem Grants.write (g : Grants layout s) (step : AccessFrame s.mem t.mem)
    (off : Nat) (valid : off % 8 = 0 ∧ off + 8 ≤ 864) :
    (Access.write (frameSP s + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  rw [← in_frame]
  exact Writable.window (s := t) (step.writable g.stackWrite) (1392+off) (by omega)
    (by change 1392 + off + 8 ≤ 2256; omega)

theorem Grants.read (g : Grants layout s) (step : AccessFrame s.mem t.mem)
    (off : Nat) (valid : off % 8 = 0 ∧ off + 8 ≤ 864) :
    (Access.read (frameSP s + BitVec.ofNat 64 off) .double).permitted t.mem = true := by
  rw [← in_frame]
  exact Readable.window (s := t) (step.readable g.stackRead) (1392+off) (by omega)
    (by change 1392 + off + 8 ≤ 2256; omega)

theorem Grants.entryData (g : Grants layout s) : Allowed s prefixOps := by
  intro a member
  rw [entry_data, stores] at member
  obtain ⟨i, hit, rfl⟩ := List.mem_map.mp member
  exact g.write (AccessFrame.identity s.mem) i ((by decide +kernel :
    ∀ n ∈ saves ++ [128,112,120], n % 8 = 0 ∧ n + 8 ≤ 864) i hit)

theorem Grants.exitData (g : Grants layout s) (step : AccessFrame s.mem t.mem)
    (ready : ReadyToLeave s t) : Allowed t exitOps := by
  intro a member
  rw [exit_data, ready.stack, loads] at member
  obtain ⟨i, hit, rfl⟩ := List.mem_map.mp member
  exact g.read step i ((by decide +kernel : ∀ n ∈ saves, n % 8 = 0 ∧ n + 8 ≤ 864) i hit)

theorem Grants.setupData (g : Grants layout s) (b : Setup) (active : Active s t) :
    Allowed t b.code := by
  intro a member
  rw [b.data, active.stack, stores] at member
  obtain ⟨i, hit, rfl⟩ := List.mem_map.mp member
  have valid : ∀ n ∈ b.storesAt, n % 8 = 0 ∧ n + 8 ≤ 864 := by cases b <;> decide +kernel
  exact g.write active.progress i (valid i hit)

theorem Grants.publishData (g : Grants layout s) (active : Active s t) :
    Allowed t publishCode := by
  intro a member
  rw [publish_data, active.stack, active.destination] at member
  have output := Writable.window (s := t) (active.progress.writable g.output)
  simp only [outputAccesses, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g.read active.progress 832 (by decide)
  · exact output 0 (by decide) (by change 0 + 8 ≤ 32; decide)
  · exact g.read active.progress 840 (by decide)
  · exact output 8 (by decide) (by change 8 + 8 ≤ 32; decide)
  · exact g.read active.progress 848 (by decide)
  · exact output 16 (by decide) (by change 16 + 8 ≤ 32; decide)
  · exact g.read active.progress 856 (by decide)
  · exact output 24 (by decide) (by change 24 + 8 ≤ 32; decide)

end Discv5.DeriveKeys.RISCV64
