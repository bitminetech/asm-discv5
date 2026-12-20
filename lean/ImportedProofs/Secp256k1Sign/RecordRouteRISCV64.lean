import ImportedProofs.Secp256k1Sign.RecordDispatchRISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState NativeEffects PeerLocalPath
  applyPeer_effects applyHistory applyHistory_system applyHistory_frame)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u v : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}

variable {sk : Vector UInt8 32} {r : CPU} {z : RegisterMachine}

def headTick (l : LinkLayout) (kind : Envelope) (tick : Nat) := tick + (listBlock l kind).length + 1
def bodyTick (l : LinkLayout) (kind : Envelope) (tick : Nat) := tick + (bodyBlock l kind).length + 1
def resumeAt {α : Type} (plan : Policy layout p) (tick : Nat) (xs : List α) (u : RegisterMachine) :=
  applyHistory (during plan tick xs.length).reverse u

theorem Ready.header (a : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered) (seen : ObservedWork layout work)
    (fit : (payload x).length ≤ 233) (pc : s.pc = linkedAddress l + BitVec.ofNat 64 (listStart kind))
    (sp : s.reg 2 + 112 = work) (len : s.reg 18 = BitVec.ofNat 64 (payload x).length)
    (buf : Buffer s.mem work (payload x))
    (code : ∀ q, (RLPHeader.RISCV64.textRegion (headPC l kind)).Contains q → layout.observed q)
    (loan : ∀ n, Ready layout p l initial entered (listCall l kind s) n →
      HeaderWindow layout (storeLayout p) (headPC l kind) state work n)
    (plan : Policy layout p) (tick : Nat) :
    ∃ n u t xs, Dispatch layout p l kind.edge plan tick s (listBlock l kind) m n ∧
      ListRun layout p l state work kind x s n plan (headTick l kind tick) u t xs ∧
      Ready layout p l initial entered t (resumeAt plan (headTick l kind tick) xs u) := by
  obtain ⟨steps,site⟩ := list_path a.caller pc
  obtain ⟨n,path,ready⟩ := a.dispatch os steps (by cases kind <;> rfl) site plan tick
  obtain ⟨u,t,xs,h⟩ := list_run pc sp fit len buf ready.view (loan n ready) seen code plan (headTick l kind tick)
  exact ⟨n,u,t,xs,path,h,h.ready ready os fit⟩

theorem Ready.body (a : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered)
    (pc : s.pc = linkedAddress l + BitVec.ofNat 64 (bodyStart kind))
    (plan : Policy layout p) (tick : Nat) :
    ∃ n, Dispatch layout p l kind.bodyEdge plan tick s (bodyBlock l kind) m n ∧
      Ready layout p l initial entered (bodyCall l kind s) n := by
  obtain ⟨steps,site⟩ := body_path a.caller pc
  exact a.dispatch os steps rfl site plan tick

end Discv5.RecordBuild.RISCV64
