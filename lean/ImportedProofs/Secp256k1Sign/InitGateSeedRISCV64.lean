import ImportedProofs.Secp256k1Sign.InitGateHashRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 4900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}
variable {q : Boot g label a} {xs : History} {ys : Callees}

def frontHistory (q : Boot g label a) (z : FrontStates) : History :=
  through (hashHistory q z.zero z.key z.secret z.expand) .reseed z.hash (atSeed z.hash a)

def frontCallees (tr : FrontTrace) : Callees :=
  hashCallees tr.start tr.point tr.entropy.hash ++ [.seed tr.entropy.seed]

structure Seeded (q : Boot g label a) (d : Fn) (z : FrontStates) (tr : FrontTrace) : Prop where
  front : Front p label q.cpu a d z tr
  reached : Reached q (frontHistory q z) (frontCallees tr) z.seed

variable {z : CPU} {tr : StartTrace} {ts : PointTrace} {events : DigestTrace}

theorem Digested.seed (h : Digested q u v t z s d tr ts events) (env : Hardware q) :
    SeedSite f (atSeed s a) a d ∧
    ∃ r : SeedAccess p label (atSeed s a),
      Gate q (hashHistory q u v t z ++ [(.args .reseed,s)]) (hashCallees tr ts events)
        (atSeed s a) .reseed r.m := by
  have loan := q.access.stage.front.entropy _ _ _ h.first _ _ _ _ h.point
  have input := h.point.ready_limits h.digest loan.stage loan.separate
  have site := h.point.seed h.digest loan.stage loan.separate
  have args := h.reached.step env.toPlatform (.args .reseed) ⟨h.digest.post.pos,input⟩ rfl
  obtain ⟨_,jump⟩ := args.jump env.toPlatform site.sitePC
  obtain ⟨_,r,rfl⟩ := env.entropy jump
  exact ⟨site,r,jump⟩

theorem Digested.done {r : SeedAccess p label (atSeed s a)} {output trace}
    (h : Digested q u v t z s d tr ts events) (env : Hardware q)
    (site : SeedSite f (atSeed s a) a d)
    (gate : Gate q (hashHistory q u v t z ++ [(.args .reseed,s)]) (hashCallees tr ts events)
      (atSeed s a) .reseed r.m)
    (run : Reseeding.Return p.layout label p.copy (reseedImage p.link)
      (f.target p.link .reseed) (invoke p.link f .reseed (atSeed s a)) r.m a r.plan trace output n) :
    Seeded q d ⟨u,v,t,z,s,output⟩ ⟨tr,ts,⟨events,trace⟩⟩ := by
  have seed : SeedRun p label (atSeed s a) output a d trace := ⟨site,⟨r,n,run⟩⟩
  have loan := q.access.stage.front.entropy _ _ _ h.first _ _ _ _ h.point
  have cfg := h.point.seed_config h.digest loan.stage loan.separate
  obtain ⟨ready,data⟩ := seed.identity (loan.seed _ _ h.digest).1 cfg
  have off := (env.entropy gate).1
  exact ⟨⟨h.point.scalar,h.first,h.point,h.digest,seed,ready,data⟩,
    gate.release (.seed r run) run.view seed.permissions (seed.kept q.text.first.key.stage off)⟩

theorem Digested.pair {w : Boot g label b} {k : Fn} {i j x y l}
    (h : Digested q u v t z s d tr ts events) (other : Digested w i j x y l k tr ts events)
    (left : Hardware q) (right : Hardware w) :
    ∃ o1 o2 trace,
      Seeded q d ⟨u,v,t,z,s,o1⟩ ⟨tr,ts,⟨events,trace⟩⟩ ∧
      Seeded w k ⟨i,j,x,y,l,o2⟩ ⟨tr,ts,⟨events,trace⟩⟩ := by
  obtain ⟨siteL,r1,gateL⟩ := h.seed left
  obtain ⟨siteR,r2,gateR⟩ := other.seed right
  have first := siteL.loan r1.view r1.grant r1.peers r1.footprint
  have second := siteR.loan r2.view r2.grant r2.peers r2.footprint
  obtain ⟨trace,o1,o2,m,n,one,two⟩ := Reseeding.pair first second
    siteL.payload siteR.payload (siteL.together siteR) r1.plan r2.plan
  exact ⟨o1,o2,trace,h.done left siteL gateL one,other.done right siteR gateR two⟩

end Discv5.Init.RISCV64
