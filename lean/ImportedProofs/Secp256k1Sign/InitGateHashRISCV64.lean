import ImportedProofs.Secp256k1Sign.InitPointsRISCV64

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

def hashHistory (q : Boot g label a) (u v t z : CPU) : History :=
  through (pointHistory q u v t) .hash z (atHash z)

def hashCallees (tr : StartTrace) (ts : PointTrace) (events : DigestTrace) :=
  pointCallees tr ts ++ [.digest events]

variable {z : CPU} {tr : StartTrace} {ts : PointTrace}

structure Digested (q : Boot g label a) (u v t z r : CPU) (d : Fn) (tr : StartTrace)
    (ts : PointTrace) (events : DigestTrace) : Prop where
  first : Started p q.cpu u v a tr
  point : PointRun p v t z a d ts
  digest : DigestRun p (atHash z) r a d events
  reached : Reached q (hashHistory q u v t z) (hashCallees tr ts events) r

theorem Derived.hash (h : Derived q u v t z d tr ts) (env : Hardware q) :
    ∃ r : DigestAccess p (atHash z),
      Gate q (pointHistory q u v t ++ [(.args .hash,z)]) (pointCallees tr ts)
        (atHash z) .hash r.m := by
  have pos := (h.point.point.2.toPost.resume h.point.site.sitePC h.point.site.dst).1
  have args := h.reached.step env.toPlatform (.args .hash) pos rfl
  obtain ⟨_,jump⟩ := args.jump env.toPlatform h.point.ready.sitePC
  obtain ⟨_,r,rfl⟩ := env.digest jump
  exact ⟨r,jump⟩

theorem Derived.done {r : DigestAccess p (atHash z)} {events}
    (h : Derived q u v t z d tr ts) (env : Hardware q)
    (gate : Gate q (pointHistory q u v t ++ [(.args .hash,z)]) (pointCallees tr ts)
      (atHash z) .hash r.m)
    (run : HashCall.Return p.layout p.copy (IDSign.RISCV64.hashImage p.link)
      (invoke p.link f .hash (atHash z)) r.plan r.m n s events) :
    Digested q u v t z s d tr ts events := by
  have ready := h.point.ready
  have hash : DigestRun p (atHash z) s a d events :=
    ⟨ready,h.point.scalar,⟨r,n,run⟩,ready.hashed p.space h.point.scalar run⟩
  have off := (env.digest gate).1
  exact ⟨h.first,h.point,hash,
    gate.release (.digest r run) run.2.1 (hash.permissions off) (hash.kept off)⟩

theorem Derived.pair {w : Boot g label b} {k : Fn} {i j x y}
    (h : Derived q u v t z d tr ts) (other : Derived w i j x y k tr ts)
    (left : Hardware q) (right : Hardware w) :
    ∃ l r events, Digested q u v t z l d tr ts events ∧ Digested w i j x y r k tr ts events := by
  obtain ⟨l,gateL⟩ := h.hash left
  obtain ⟨r,gateR⟩ := other.hash right
  have siteL := h.point.ready
  have siteR := other.point.ready
  have first := siteL.loan l.base l.view l.grant
  have second := siteR.loan r.base r.view r.grant
  obtain ⟨m,n,a1,a2,events,one,two⟩ := HashCall.pair first second l.plan r.plan
    (siteL.args (l := p.link)).2.2.2 (siteR.args (l := p.link)).2.2.2 (siteL.together siteR)
  exact ⟨a1,a2,events,h.done left gateL one,other.done right gateR two⟩

end Discv5.Init.RISCV64
