import ImportedProofs.Secp256k1Sign.InitGatePointRISCV64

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

def pointCallees (tr : StartTrace) (ts : PointTrace) :=
  (keyCallees tr ++ [.copy ts.copy]) ++ [.expand ts.expand]

structure Derived (q : Boot g label a) (u v t z : CPU) (d : Fn) (tr : StartTrace) (ts : PointTrace) : Prop where
  first : Started p q.cpu u v a tr
  point : PointRun p v t z a d ts
  reached : Reached q (pointHistory q u v t) (pointCallees tr ts) z

theorem Begun.points {w : Boot g label b} {tr y z} {k : Fn}
    (h : Begun q u v tr) (j : Begun w y z tr) (left : Hardware q) (right : Hardware w)
    (pub : Public a b) (ok : a.scalar = some d) (valid : b.scalar = some k) :
    ∃ x t r l ts, Derived q u v x t d tr ts ∧ Derived w y z r l k tr ts := by
  obtain ⟨one,data⟩ := h.started.valid q.access.stage.front.isolation ok
  obtain ⟨two,input⟩ := j.started.valid w.access.stage.front.isolation valid
  obtain ⟨g1,jumpL⟩ := h.secret left ok one
  obtain ⟨g2,jumpR⟩ := j.secret right valid two
  obtain ⟨x,r,xs,a1,a2,first,second⟩ := one.advance_pair two data input g1 g2
  obtain ⟨firstLoan,_,entryL⟩ := jumpL.secret left one a1 first
  obtain ⟨secondLoan,_,entryR⟩ := jumpR.secret right two a2 second
  obtain ⟨ys,t,l,go,ran,r1,r2⟩ := first.pair second p.space pub ok valid firstLoan secondLoan
  have pt : PointRun p v x t a d ⟨xs,ys⟩ := ⟨ok,one,data,⟨g1,a1⟩,first,⟨firstLoan,go⟩,r1⟩
  have other : PointRun p z r l b k ⟨xs,ys⟩ := ⟨valid,two,input,⟨g2,a2⟩,second,⟨secondLoan,ran⟩,r2⟩
  exact ⟨x,t,r,l,⟨xs,ys⟩,⟨h.started,pt,entryL.expanded left pt⟩,
    ⟨j.started,other,entryR.expanded right other⟩⟩

end Discv5.Init.RISCV64
