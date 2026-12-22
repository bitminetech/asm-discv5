import ImportedProofs.Secp256k1Sign.DatagramCallerFrameRISCV64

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

open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (projectedMemory projected_permissions_rwx projection_eager
  NativeEffects SamePermission)

/-- The parts of a native call needed to resume the outer CPU view. -/
structure CallFrame (r : Runtime layout ordinary) (m n : RegisterMachine) (s t : CPU) : Prop where
  regs : RegistersAgree n t
  system : SystemRegistersAgree m n
  ram : RAMFrame ordinary m n
  effects : NativeEffects m n
  gp : t.reg 3 = s.reg 3
  tp : t.reg 4 = s.reg 4
  retained : ∀ q, ParentByte r q → layout.observed q →
    n.mem[(layout.backing q).toNat]? = m.mem[(layout.backing q).toNat]?

theorem ParentFrame.tail {h : Handler} (f : ParentFrame r m s) (c : CallFrame r m n s t)
    (ip : t.pc = resume r.initial.pc h) (top : t.reg 2 = frameSP r.initial)
    (access : SafeOperands (rejoin h (returnedCPU layout s t n)) .exit) :
    Tail r h n (returnedCPU layout s t n) := by
  have keep (q : Addr) (hit : ParentByte r q) :
      (returnedCPU layout s t n).mem.read8 q = s.mem.read8 q := by
    change (projectedMemory layout n s.mem).read8 q = _
    by_cases seen : layout.observed q
    · rw [projected_read seen,← f.here.mapped.ram _ seen,c.retained q hit seen]
    · classical
      simp [projectedMemory,Arm64.Memory.read8,seen]
  have same : SamePermission s (returnedCPU layout s t n) :=
    fun q => (projected_permissions_rwx layout n s.mem q).symm
  have before := f.here
  refine ⟨?_,ip,top,?_,access⟩
  · exact ⟨before.loaded.retained same (fun j hj => keep _ (.inr ⟨j,hj,rfl⟩)),
      ⟨⟨c.regs.pc,c.regs.gprs⟩,fun _ seen => (projected_read seen).symm⟩,
      before.system.trans c.system,fun q => (before.permission q).trans (same q),
      fun q hq old => projection_eager layout n s.mem q (before.eager q hq old),
      before.ram.trans c.ram,before.effects.trans c.effects,c.gp.trans before.gp,c.tp.trans before.tp⟩
  · exact fun j hj => (keep _ (.inl ⟨j,hj,rfl⟩)).trans (f.saved j hj)

end Discv5.OnDatagram.RISCV64
