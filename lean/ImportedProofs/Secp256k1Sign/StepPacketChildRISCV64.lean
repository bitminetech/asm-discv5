import ImportedProofs.Secp256k1Sign.StepPacketHostRISCV64

namespace Discv5.OnDatagram.RISCV64

set_option maxHeartbeats 5400000
set_option maxRecDepth 52000

variable {b : Buffers} {i : Input} {d : Delivery} {p : Bucket.RISCV64.Placement} {initial v : LogDistance.RISCV64.Machine}
  {u : Service b i d p initial} {tr : ChildTrace}

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerPlatform)
open Discv5.RecordChange.RISCV64 (projection)

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary} {s : CPU}

open Discv5.Reseed.RISCV64 (projectedMemory projected_read)

def StepMapping (layout : TranslatedMemory) (W : Addr → Prop) (p : Bucket.RISCV64.Placement) :=
  ∀ q, W q → layout.observed q → layout.backing q = p.physical q

def Service.stepLoan (layout : TranslatedMemory) (W : Addr → Prop) : Service b i d p initial → Prop
  | .message g => StepMapping layout W p ∧ ∀ q, W q → layout.observed q →
      ∀ a more x, OnMessagePacket.RISCV64.Reached g.c g.input (a :: more) x →
        OnMessagePacket.RISCV64.CallerFree g.c g.input a x q
  | .handshake g => StepMapping layout W p ∧ ∀ q, W q → layout.observed q →
      ∀ a more x, OnHandshake.RISCV64.Prefix g.c g.input (a :: more) x →
        OnHandshake.RISCV64.CallerFree g.c a x q
  | .challenge g => ∀ q, W q → layout.observed q → ¬g.params.ordinary (layout.backing q)

theorem ChildReport.step_frame {W : Addr → Prop} (report : ChildReport u tr v)
    (frame : ParentFrame r initial s) (loan : u.stepLoan layout W)
    (q : Addr) (hq : W q) :
    (u.exitCPU layout s v tr).mem.read8 q = s.mem.read8 q := by
  have main : (projectedMemory layout v s.mem).read8 q = s.mem.read8 q := by
    by_cases seen : layout.observed q
    · rw [projected_read seen,← frame.here.mapped.ram _ seen]
      cases report with
      | message g call =>
        rw [loan.1 q hq seen]
        exact call.keep (loan.2 q hq seen)
      | handshake g call =>
        rw [loan.1 q hq seen]
        exact call.keep (loan.2 q hq seen)
      | challenge g _ _ last =>
        have eq := last.2.ram.outside _ (loan q hq seen)
        rw [g.start] at eq
        rw [eq]
    · classical
      simp [projectedMemory,Arm64.Memory.read8,seen]
  cases report <;> exact main

end Discv5.OnDatagram.RISCV64
