import ImportedProofs.Secp256k1Sign.InitGateTableRISCV64
import ImportedProofs.Secp256k1Sign.InitGateSignRISCV64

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

def signHistory (q : Boot g label a) (z : StageStates) : History :=
  through (tableHistory q z.front z.table) .build z.table.network (toBuild z.table.network)

def signCallees (tr : FrontTrace) (ts : TableTrace) (sig : SignTrace) : Callees :=
  tableCallees tr ts ++ [.sign sig]

structure Staged (q : Boot g label a) (d : Fn) (z : StageStates)
    (tr : FrontTrace) (ts : TableTrace) (sig : SignTrace) : Prop where
  run : StagedRun g label q.cpu a d z.front z.table z.sign tr ts sig
  reached : Reached q (signHistory q z) (signCallees tr ts sig) (afterBuild z.sign)

theorem Inserted.gate {l j tr ts}
    (h : Inserted q d l j tr ts) (env : Hardware q) :
    ∃ m, Gate q (tableHistory q l j ++ [(.args .build,j.network)]) (tableCallees tr ts)
      (toBuild j.network) .build m := by
  obtain ⟨_,endpoint⟩ := h.table.endpoint
  have args := h.reached.step env.toPlatform (.args .build) endpoint.resume rfl
  exact args.jump env.toPlatform h.table.record.sitePC

theorem Inserted.pair {w : Boot g label b} {z : Fn} {l j i c tr ts}
    (h : Inserted q d l j tr ts) (k : Inserted w z i c tr ts)
    (left : Hardware q) (right : Hardware w) (pub : Public a b) :
    ∃ u v sig, Staged q d ⟨l,j,u⟩ tr ts sig ∧ Staged w z ⟨i,c,v⟩ tr ts sig := by
  have ok := h.front.scalar
  have valid := k.front.scalar
  obtain ⟨_,g1⟩ := h.gate left
  obtain ⟨n,h1⟩ := k.gate right
  obtain ⟨r,rfl⟩ := left.sign g1 ok h.table.record
  have both : ∃ o : SignLoan p k.table.record (a.record d), o.grant.entered = n := by
    rw [pub.inputs ok valid]
    exact right.sign h1 valid k.table.record
  obtain ⟨o,rfl⟩ := both
  let first := h.table.record.mount r.grant r.cpu r.input
  let second := k.table.record.mount o.grant o.cpu o.input
  obtain ⟨u,v,m,n,sig,one,two,covered,signedL,signedR⟩ :=
    h.table.record.pair k.table.record pub ok valid first second r.env o.env r.tick o.tick
      r.cpu o.cpu rfl rfl rfl
  exact ⟨u,v,sig,
    ⟨⟨h.front,h.table,⟨h.table.record,⟨_,r,m,one,covered⟩,signedL⟩⟩,g1.signed (r := r) one⟩,
    ⟨⟨k.front,k.table,⟨k.table.record,⟨_,o,n,two,covered⟩,signedR⟩⟩,h1.signed (r := o) two⟩⟩

end Discv5.Init.RISCV64
