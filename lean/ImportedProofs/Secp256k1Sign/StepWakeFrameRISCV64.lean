import ImportedProofs.Secp256k1Sign.StepTimerRunRISCV64
import Equal.Discv5WakeupRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

open LeanRV64D
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projectedMemory projected_read)
open Discv5.RecordChange.RISCV64 (projection)

variable {layout : TranslatedMemory} {m out : RegisterMachine} {place : Bucket.RISCV64.Placement}

def WakeLoan (P : Word → Prop) (layout : TranslatedMemory)
    (place : Bucket.RISCV64.Placement) (m : RegisterMachine) :=
  ∀ q, P q → layout.observed q →
    ¬ Wakeup.RISCV64.PrivatePhysical place m (layout.backing q) ∧
    ¬ Wakeup.RISCV64.PublishedPhysical place m (layout.backing q)

theorem WakeLoan.keep (g : WakeLoan P layout place m) (view : VirtualState layout m s)
    (frame : ∀ phys, ¬ Wakeup.RISCV64.PrivatePhysical place m phys →
      ¬ Wakeup.RISCV64.PublishedPhysical place m phys → out.mem[phys.toNat]? = m.mem[phys.toNat]?) :
    Stable P s (projection layout out s) := by
  intro q hq
  change (projectedMemory layout out s.mem).read8 q = _
  by_cases seen : layout.observed q
  · obtain ⟨stack,output⟩ := g q hq seen
    rw [projected_read seen,← view.ram q seen,frame _ stack output]
  · classical
    simp [projectedMemory,Arm64.Memory.read8,seen]

end Discv5.Step.RISCV64
