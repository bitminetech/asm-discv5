import ImportedProofs.Secp256k1Sign.InitGateEntryRISCV64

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

def tableHistory (q : Boot g label a) (u : FrontStates) (v : TableStates) : History :=
  through (through (through (frontHistory q u) .identity u.seed (atIdentity u.seed))
    .publicEntry v.id (toPublic v.id)) .endpoint v.key (toEndpoint v.key)

def tableCallees (tr : FrontTrace) (ts : TableTrace) : Callees :=
  ((frontCallees tr ++ [.entry ts.id]) ++ [.entry ts.key]) ++ [.network ts.network]

structure Inserted (q : Boot g label a) (d : Fn) (u : FrontStates) (v : TableStates)
    (tr : FrontTrace) (ts : TableTrace) : Prop where
  front : Front p label q.cpu a d u tr
  table : Setters g (atIdentity u.seed) a d v ts
  reached : Reached q (tableHistory q u v) (tableCallees tr ts) v.network

theorem Seeded.pair {w : Boot g label b} {z : Fn} {l j tr}
    (h : Seeded q d l tr) (k : Seeded w z j tr)
    (left : Hardware q) (right : Hardware w) (pub : Public a b) :
    ∃ u v ts, Inserted q d l u tr ts ∧ Inserted w z j v tr ts := by
  have first := h.front
  have second := k.front
  have al := q.access.stage
  have ar := w.access.stage
  have pool := first.pool al.front (al.labelsSafe _ _ _ first) al.apart al.pool
  have labels := second.pool ar.front (ar.labelsSafe _ _ _ second) ar.apart ar.pool
  obtain ⟨a1,g1⟩ := h.identity left
  obtain ⟨b1,h1⟩ := k.identity right
  obtain ⟨i,r,xs,x,y,keyL,keyR⟩ :=
    first.entropy.ready.next_pair second.entropy.ready pub pool labels a1 b1
  have l1 := (g1.entry left (.inl rfl) x).step left.toPlatform (.args .publicEntry) x.resume rfl
  have r1 := (h1.entry right (.inl rfl) y).step right.toPlatform (.args .publicEntry) y.resume rfl
  obtain ⟨_,g2⟩ := l1.jump left.toPlatform keyL.sitePC
  obtain ⟨_,h2⟩ := r1.jump right.toPlatform keyR.sitePC
  obtain ⟨_,a2,rfl⟩ := left.entry g2 (.inr rfl)
  obtain ⟨_,b2,rfl⟩ := right.entry h2 (.inr rfl)
  obtain ⟨cfgL,textL⟩ := x.labels first.entropy.data pool
  obtain ⟨cfgR,textR⟩ := y.labels second.entropy.data labels
  obtain ⟨m,n,ys,o,c,endpointL,endpointR⟩ := keyL.next_pair keyR pub first.scalar second.scalar
    textL textR a2 b2
  have l2 := (g2.entry left (.inr rfl) o).step left.toPlatform (.args .endpoint) o.resume rfl
  have r2 := (h2.entry right (.inr rfl) c).step right.toPlatform (.args .endpoint) c.resume rfl
  obtain ⟨_,g3⟩ := l2.jump left.toPlatform endpointL.sitePC
  obtain ⟨_,h3⟩ := r2.jump right.toPlatform endpointR.sitePC
  obtain ⟨_,a3,rfl⟩ := left.endpoint g3
  obtain ⟨_,b3,rfl⟩ := right.endpoint h3
  obtain ⟨u,v,zs,one,two,resultL,resultR⟩ := endpointL.next_pair endpointR pub first.scalar second.scalar
    (o.endpoint cfgL) (c.endpoint cfgR) a3 b3
  exact ⟨⟨i,m,u⟩,⟨r,n,v⟩,⟨xs,ys,zs⟩,
    ⟨first,⟨first.scalar,first.entropy.ready,⟨a1,x⟩,keyL,⟨a2,o⟩,endpointL,⟨a3,one⟩,resultL⟩,
      g3.network left one⟩,
    ⟨second,⟨second.scalar,second.entropy.ready,⟨b1,y⟩,keyR,⟨b2,c⟩,endpointR,⟨b3,two⟩,resultR⟩,
      h3.network right two⟩⟩

end Discv5.Init.RISCV64
