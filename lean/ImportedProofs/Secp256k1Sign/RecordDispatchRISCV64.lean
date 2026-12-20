import ImportedProofs.Secp256k1Sign.RecordContentRISCV64
import ImportedProofs.Secp256k1Sign.RecordStartRunRISCV64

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

structure Dispatch (layout : TranslatedMemory) (p : Placement) (l : LinkLayout) (e : Edge)
    (plan : Policy layout p) (tick : Nat) (s : CPU) (code : List Site)
    (m u : RegisterMachine) : Prop where
  path : ∃ mid, Segment layout p l plan tick s code m mid ∧
    PeerLocalPath layout p.ordinary mid [plan (tick+code.length)] [(callSite l e).instr] u
  safeFetch : ∀ a ∈ fetches e l (linkedAddress l), a.Within layout.observed
  effects : NativeEffects m u

theorem Ready.dispatch {code : List Site} {e : Edge}
    (a : Ready layout p l initial entered s m)
    (os : LoopPlatform layout p l state work initial entered)
    (steps : LogicalLocalPath l (linkedAddress l) s code t) (same : t.mem = s.mem)
    (pc : t.pc = linkedAddress l + BitVec.ofNat 64 (callSite l e).offset)
    (plan : Policy layout p) (tick : Nat) :
    ∃ u, Dispatch layout p l e plan tick s code m u ∧
      Ready layout p l initial entered (entryState e l (linkedAddress l) t) u := by
  obtain ⟨mid,ran,ready,effects⟩ := a.linear os steps same _ (window_length plan tick _)
  obtain ⟨out,call,mapped,system,ram,kept,fetch⟩ :=
    ready.caller.call e os.wrapper pc ready.view ready.sys ready.perms ready.ram (plan (tick+code.length))
  exact ⟨out,⟨⟨mid,ran,call⟩,fetch,effects.trans ((applyPeer_effects _ _).trans kept)⟩,
    ready.move os mapped system ram rfl⟩

theorem ListRun.ready {xs : List RLPHeader.RISCV64.Access}
    (h : ListRun layout p l state work kind x s m plan tick u t xs)
    (a : Ready layout p l initial entered (listCall l kind s) m)
    (os : LoopPlatform layout p l state work initial entered) (fit : (payload x).length ≤ 233) :
    Ready layout p l initial entered t (applyHistory (during plan tick xs.length).reverse u) := by
  obtain ⟨_,_,_,high⟩ := kind.bounds fit
  exact a.write os h.view (h.sys.trans (applyHistory_system _ _)) (h.frame.trans (applyHistory_frame _ _))
    (off := kind.offset) (bs := kind.bytes (payload x).length) (by omega)
    (by rw [(list_args l kind s).memory];exact h.written.effect)

theorem AppendRun.ready {xs : List Copy.RISCV64.Access} {sig : Bytes}
    (h : AppendRun layout p l state work kind x sig s m plan tick u t xs)
    (a : Ready layout p l initial entered (bodyCall l kind s) m)
    (os : LoopPlatform layout p l state work initial entered) (fit : (payload x).length ≤ 233) :
    Ready layout p l initial entered t (applyHistory (during plan tick xs.length).reverse u) := by
  obtain ⟨_,high⟩ := kind.body_bounds fit
  exact a.write os h.view (h.sys.trans (applyHistory_system _ _)) (h.transfer.frame.trans (applyHistory_frame _ _))
    (off := kind.start (payload x).length) (bs := payload x) (by omega)
    (by rw [(body_args l kind s).memory];exact h.memory)

end Discv5.RecordBuild.RISCV64
