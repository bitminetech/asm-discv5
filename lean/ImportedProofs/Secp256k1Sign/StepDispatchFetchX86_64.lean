import ImportedProofs.Secp256k1Sign.StepLoopFetchX86_64

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

open EthLibPacket.Networking.Discv5 (NodeId)

variable {s t : Cpu} {b : Stream} {p n : Nat} {es : List Event} {e : Event}
  {base : Word} {l : LinkLayout}

open Crypto.Poly1305.X86_64 (DataGrants)

variable {A : Crypto.Baseline.Authority}

theorem dispatch_fetch (pc : s.rip = base+616)
    (live : s.ms = none)
    (safe : ChoiceTargets base)
    (cur : Cursor s.mem.read (position s) (limit s) b p n (e :: es)) (node : NodeId)
    (apart : ∀ j < n, ∀ k < 8, position s + BitVec.ofNat 64 j ≠ s.regs.rsp + 16 + BitVec.ofNat 64 k)
    (code : Installed l A.executable base s) (sep : ∀ p, A.executable p → ¬A.writable p)
    (data : DataGrants A (dispatchOps s) s) :
    let ops := dispatchOps s
    let t := execute ops s
    Run l A.executable base s ops t ∧ Installed l A.executable base t ∧
    (∃ events, Replay A s ops events t) ∧ Routed base s t ∧
    DispatchData t.mem.read node b p n e es (position s) (limit t) (position t) t.rip t.regs.rsi base site 610 := by
  intro ops t
  have len : 16 ≤ n := cur.head.2.1.trans cur.head.2.2.2.1
  have size : SlotApart s (position s) := fun j hj => apart j (by omega)
  have kind : SlotApart s (position s+8) := by
    intro j hj
    have h := apart (8+j) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at h
    exact h
  obtain ⟨f,h⟩ := dispatch_effect l pc live size kind safe
  have run : Run l A.executable base s ops t := ⟨code,f h.live,rfl⟩
  obtain ⟨tr,loaded⟩ := run.replay A rfl sep data
  exact ⟨run,loaded,tr,h,h.reference cur node apart⟩

end Discv5.Step.X86_64
