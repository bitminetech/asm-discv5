import ImportedProofs.Secp256k1Sign.WhoEmptyEntryRISCV64
import Requirements.Discv5OnWhoareyouRISCV64

namespace Discv5.OnWhoareyou.RISCV64.Example

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.Bucket.RISCV64 (view)

set_option maxRecDepth 50000
set_option maxHeartbeats 4600000

def plan : HandshakePlan :=
  let copy : Copy.RISCV64.Placement := ⟨id,executable,writable,ordinary,ordinary⟩
  let party : PartySpace := ⟨ordinary,writable⟩
  let area : DrawSpace := ⟨ordinary,writable,ordinary,copy⟩
  let wire : WirePlan := ⟨placement,.node,party,party,party,2048,fun _ => ⟨.node,copy,.node⟩⟩
  let draw : DrawPlan := ⟨wire,.node,area,area,area,party,party,party⟩
  ⟨⟨⟨draw,party,party,party⟩,.linuxNode⟩,.linuxNode,party⟩

def parameters : Parameters := ⟨flat,ordinary,plan,Empty.code⟩

def schedule : CallSchedule plan :=
  ⟨⟨⟨fun c => c.quiet,0⟩,fun _ _ => none,0⟩,fun _ _ => none,0⟩

def invocation : Invocation parameters where
  runtime := runtime
  input := Empty.input .riscv64
  schedule := schedule
  resources := ⟨Empty.conditions _,entry,by
    intro j wait
    rw [Empty.idle] at wait
    contradiction⟩

theorem inhabited : Nonempty (Invocation parameters) := ⟨invocation⟩

theorem witness :
    ∃ (p : Parameters) (a : Invocation p) (z : Journey),
      waiting a.input = none ∧ reference a.input = [] ∧ Ran a z ∧ Agrees a z ∧
      Returns a z ∧ Safe a z ∧ Bounded a z := by
  let a := invocation
  obtain ⟨z,run⟩ := a.resources.run a.schedule
  have done := a.resources.finished run
  exact ⟨_,a,z,Empty.idle _,Empty.unchanged _,run,done.correct,done.abi,
    ⟨run.fetches,run.safe,run.inside⟩,run.bounded⟩

end Discv5.OnWhoareyou.RISCV64.Example
