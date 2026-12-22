import Requirements.Discv5OnWhoareyouARM64
import ImportedProofs.Secp256k1Sign.WhoEmptyRightsARM64

namespace Discv5.OnWhoareyou.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_canWrite writeWords_outside writeWords_perm)
open Discv5.Baseline (Address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)

set_option maxRecDepth 54000
set_option maxHeartbeats 5200000

def quiet (s : Crypto.Baseline.BorrowScope) : PacketEncode.ARM64.Peer s where
  advance _ c := c
  event _ _ := ⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩
  cpu _ _ := rfl
  cells _ _ _ _ _ := rfl
  accesses _ _ _ := ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩

def environment : CallSchedule := ⟨⟨⟨quiet,0,0⟩⟩,quiet,0⟩

/-- The lookup misses, so none of the subsequent call sites is reached.
    The witness works for every placement of the unused handshake children. -/
def parameters (k : HandshakePlan) : Parameters := ⟨.linuxNode,k,Empty.code⟩

def invocation (k : HandshakePlan) : Invocation (parameters k) where
  cpu := cpu
  input := Empty.input .arm64
  schedule := environment
  resources := ⟨Empty.conditions _,opening,restore,by
    intro j wait
    rw [Empty.idle] at wait
    contradiction⟩
  text := access
  scope := scope
  rights := rights

def plan : HandshakePlan :=
  let children : PacketEncode.ARM64.Children := ⟨0,0,0,0⟩
  let calls : PacketEncode.ARM64.CallWords := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  let wire : WirePlan := ⟨children,calls,2048,fun _ => ⟨0,0,⟨0,0⟩,children,calls⟩⟩
  let draw : DrawPlan := ⟨wire,0,0,⟨0,0⟩⟩
  ⟨⟨⟨draw⟩,.linuxNode,fun _ => False⟩,.linuxNode⟩

theorem inhabited : Nonempty (Invocation (parameters plan)) := ⟨invocation plan⟩

theorem witness :
    ∃ (p : Parameters) (a : Invocation p) (z : Journey),
      waiting a.input = none ∧ reference a.input = [] ∧ Ran a z ∧ Agrees a z ∧
      Returns a z ∧ Safe a z ∧ Bounded a z := by
  let a := invocation plan
  obtain ⟨z,run⟩ := a.resources.run a.schedule
  exact ⟨_,a,z,Empty.idle _,Empty.unchanged _,run,run.finished.correct,run.finished.abi,
    ⟨run.fetches a.resources a.text,run.safe,run.protected a.resources a.rights⟩,run.bounded⟩

end Discv5.OnWhoareyou.ARM64.Example
