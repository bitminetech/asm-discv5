import ImportedProofs.Secp256k1Sign.InitFrontKeepRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (window)
open Discv5.EntrySet.RISCV64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference nodeId

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {s t : CPU} {e : Edge}
    {a : Config} {d : Fn} {q : Address} {n : Nat} {z : TableStates} {ts : TableTrace}

theorem EndpointRun.outside {r : EndpointLoan g e s} {tr} (h : EndpointRun r t tr)
    (off : OutsideStage p q n)
    (away : ∀ i < n, let b := q + BitVec.ofNat 64 i
                     ¬SetEndpoint.RISCV64.OwnsPhysical g.place r.m (g.place.physical b)) :
    ∀ i < n, window t.mem.read8 q i = window s.mem.read8 q i := by
  intro i hi
  obtain ⟨m,done,proj,rfl⟩ := h.run
  have frame := (SetEndpoint.RISCV64.completed_reference h.entry done).2.1.outside
  have kept := congrArg (fun b => b.getD 0) (frame _ (away i hi))
  rw [g.map.physical] at kept
  exact (proj.mapped.ram _ (off.visible i hi)).symm.trans
    (kept.trans (incoming_memory r.view _ (off.visible i hi)))

theorem EndpointRun.resume {r : EndpointLoan g .endpoint s} {tr} (h : EndpointRun r t tr) :
    After f .endpoint t := by
  obtain ⟨m,done,proj,rfl⟩ := h.run
  exact endpoint_after h.pos r.view proj.mapped h.entry done

structure SetterSpace (g : TablePlan p) (s : CPU) (z : TableStates) (q : Address) (n : Nat) : Prop where
  stage : OutsideStage p q n
  identity : ∀ r : EntryLoan g .identity s, ∀ i < n,
    let b := q + BitVec.ofNat 64 i
    ¬OwnsWrite g.place r.m (g.place.physical b)
  publicEntry : ∀ r : EntryLoan g .publicEntry (toPublic z.id), ∀ i < n,
    let b := q + BitVec.ofNat 64 i
    ¬OwnsWrite g.place r.m (g.place.physical b)
  endpoint : ∀ r : EndpointLoan g .endpoint (toEndpoint z.key), ∀ i < n,
    let b := q + BitVec.ofNat 64 i
    ¬SetEndpoint.RISCV64.OwnsPhysical g.place r.m (g.place.physical b)

theorem Setters.kept (h : Setters g s a d z ts) (off : SetterSpace g s z q n) :
    ∀ i < n, window (toBuild z.network).mem.read8 q i = window s.mem.read8 q i := by
  obtain ⟨r,first⟩ := h.identity
  obtain ⟨j,second⟩ := h.key
  obtain ⟨k,third⟩ := h.endpoint
  obtain ⟨_,idMem,_⟩ := At.public_call first.resume
  obtain ⟨_,keyMem,_⟩ := At.endpoint_call second.resume
  obtain ⟨_,netMem,_⟩ := At.build_call third.resume
  intro i hi
  rw [toBuild,netMem,third.outside off.stage (off.endpoint k) i hi,
    toEndpoint,keyMem,second.outside off.stage (off.publicEntry j) i hi,
    toPublic,idMem,first.outside off.stage (off.identity r) i hi]

end Discv5.Init.RISCV64
