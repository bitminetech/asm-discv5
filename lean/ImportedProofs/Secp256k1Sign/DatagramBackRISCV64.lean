import ImportedProofs.Secp256k1Sign.DatagramContinueRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg projected_read
  copy_preserved_cell)
open Discv5.RecordChange.RISCV64 (projection copy_projection)
open Discv5.RecordBuild.Change (window)

set_option maxHeartbeats 5800000
set_option maxRecDepth 52000

variable {l : LinkLayout} {b : Buffers} {i : Input}
  {layout : TranslatedMemory} {p : Placement} {m n o z : RegisterMachine} {s t : CPU}
  {xs ys : List Copy.RISCV64.Access}


variable {ordinary : Addr → Prop} {r : Runtime layout ordinary}

open Discv5.PacketDecode.RISCV64 (ticks Timeline budget)
open Discv5.Reseed.RISCV64 (projectedMemory projected_permissions_rwx projection_eager SamePermission)

variable {g : Decoder} {base sp : Word}
  {a : Landing g l base sp b i s m} {plan : Timeline g.layout g.ordinary}
  {ops : List instruction} {events : List PacketDecode.RISCV64.Observation}

structure TextProtection (r : Runtime layout ordinary) (g : Decoder)
    (plan : Timeline g.layout g.ordinary) : Prop where
  ram : g.ordinary = ordinary
  decoder : ∀ j < (bytes r.link).length,
    ¬g.layout.owned (layout.backing (r.initial.pc + BitVec.ofNat 64 j))
  peers : ∀ j < (bytes r.link).length, ∀ w, some w ∈ ticks plan 0 budget →
    w.physical ≠ layout.backing (r.initial.pc + BitVec.ofNat 64 j)

theorem Routed.running (p : Routed layout a plan ops events n t) (h : Running r m s)
    (off : TextProtection r g plan) : Running r n (returnedCPU layout s t n) := by
  have full := p.run.full
  have native := full.cursor
  have same : SamePermission s (returnedCPU layout s t n) :=
    fun q => (projected_permissions_rwx layout n s.mem q).symm
  have ram := native.physical
  rw [off.ram] at ram
  refine ⟨h.loaded.retained same ?_,⟨⟨native.view.regs.pc,native.view.regs.gprs⟩,
    fun _ seen => (projected_read seen).symm⟩,h.system.trans native.system,
    fun q => (h.permission q).trans (same q),fun q hq old =>
      projection_eager layout n s.mem q (h.eager q hq old),h.ram.trans ram,
    h.effects.trans full.segment.effects,(full.kept 3 (.inl rfl)).trans h.gp,
    (full.kept 4 (.inr rfl)).trans h.tp⟩
  intro j hj
  let q := r.initial.pc + BitVec.ofNat 64 j
  change (projectedMemory layout n s.mem).read8 q = s.mem.read8 q
  by_cases seen : layout.observed q
  · rw [projected_read seen,← h.mapped.ram _ seen,full.frame.outside]
    rintro (owned | ⟨w,hw,hit⟩)
    · exact off.decoder j hj owned
    · exact off.peers j hj w (ticks_subset (full.bounded a.entry.context) plan hw) hit
  · classical
    simp [projectedMemory,Arm64.Memory.read8,seen]

end Discv5.OnDatagram.RISCV64
