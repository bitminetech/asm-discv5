import ImportedProofs.Secp256k1Sign.InitFrontKeepX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open Discv5.EntrySet.X86_64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference nodeId

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {s t : Cpu} {e : Edge}
    {a : Config} {d : Fn} {q : Address} {n : Nat} {z : TableStates} {ts : TableTrace}

theorem EndpointRun.outside {r : EndpointLoan g e s} {tr} (h : EndpointRun r t tr)
    (off : OutsideStage p q n)
    (away : ∀ i < n, let b := q + BitVec.ofNat 64 i
                     ¬(SetEndpoint.X86_64.stack (invoke p.link f e s)).Contains b ∧ ¬(table (invoke p.link f e s)).Contains b) :
    ∀ i < n, window t.mem.read q i = window s.mem.read q i := by
  intro i hi
  have frame := (_root_.X86_64.discv5_set_endpoint.equal.reference _ _ _ _ h.entry h.run).1.2.2.2
  exact (frame _ (away i hi).1 (away i hi).2).trans
    (h.pos.push_keeps (l := p.link) off.link i hi)

theorem EndpointRun.resume {r : EndpointLoan g .endpoint s} {tr} (h : EndpointRun r t tr) :
    After f .endpoint t := by
  exact endpoint_after h.pos h.entry h.run

structure SetterSpace (_g : TablePlan p) (s : Cpu) (z : TableStates) (q : Address) (n : Nat) : Prop where
  stage : OutsideStage p q n
  identity : ∀ i < n,
    let b := q + BitVec.ofNat 64 i
    ¬(stack (invoke p.link f .identity s)).Contains b ∧ ¬(table (invoke p.link f .identity s)).Contains b
  publicEntry : ∀ i < n,
    let b := q + BitVec.ofNat 64 i
    ¬(stack (invoke p.link f .publicEntry (toPublic z.id))).Contains b ∧ ¬(table (invoke p.link f .publicEntry (toPublic z.id))).Contains b
  endpoint : ∀ i < n,
    let b := q + BitVec.ofNat 64 i
    ¬(SetEndpoint.X86_64.stack (invoke p.link f .endpoint (toEndpoint z.key))).Contains b ∧ ¬(table (invoke p.link f .endpoint (toEndpoint z.key))).Contains b

theorem Setters.kept (h : Setters g s a d z ts) (off : SetterSpace g s z q n) :
    ∀ i < n, window (toBuild z.network).mem.read q i = window s.mem.read q i := by
  obtain ⟨r,first⟩ := h.identity
  obtain ⟨j,second⟩ := h.key
  obtain ⟨k,third⟩ := h.endpoint
  obtain ⟨_,idMem,_⟩ := At.public_call first.resume
  obtain ⟨_,keyMem,_⟩ := At.endpoint_call second.resume
  obtain ⟨_,netMem,_⟩ := At.build_call third.resume
  intro i hi
  rw [toBuild,netMem,third.outside off.stage off.endpoint i hi,
    toEndpoint,keyMem,second.outside off.stage off.publicEntry i hi,
    toPublic,idMem,first.outside off.stage off.identity i hi]

end Discv5.Init.X86_64
