import ImportedProofs.Secp256k1Sign.WhoRouteRISCV64
import ImportedProofs.Secp256k1Sign.WhoReturnRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}

structure SearchEntry (r : Runtime layout ordinary) (p : Placement) (i : Input) : Prop where
  start : Admitted r
  lookup : ∀ m, Entered r m → SearchGrant r p i m
  marker : MarkerAccess r i
  restore : ExitAccess r
  even : r.initial.reg 1 &&& ~~~(1#64) = r.initial.reg 1

variable {other : TranslatedMemory} {memory : Addr → Prop} {d : Runtime other memory}
    {q : Placement} {u v w : RegisterMachine}

structure Common (r : Runtime layout ordinary) (d : Runtime other memory) : Prop where
  link : r.link = d.link
  pc : r.initial.pc = d.initial.pc
  stack : r.initial.reg 2 = d.initial.reg 2

theorem SearchEntry.pair (left : SearchEntry r p i) (right : SearchEntry d q k)
    (same : Common r d) (pub : SearchPublic i k) :
    ∃ m n z u v w xs, Routed r p i m n z xs ∧ Routed d q k u v w xs ∧ xs.length ≤ 3941 := by
  obtain ⟨m,first⟩ := left.start.enter
  obtain ⟨u,second⟩ := right.start.enter
  have a := left.lookup m first
  have b := right.lookup u second
  have both := b.opening
  rw [← same.link] at both
  obtain ⟨n,v,trace,x,y,bound,_⟩ := a.opening.pair both same.pc
    (by rw [frameSP,frameSP,same.stack]) pub
  rw [same.link] at y
  obtain ⟨z,one⟩ := first.route a left.marker x
  obtain ⟨w,two⟩ := second.route b right.marker y
  exact ⟨m,n,z,u,v,w,trace,one,two,bound⟩

def prefixEvents (l : LinkLayout) (i : Input) (s t : CPU) : List (List Access) :=
  [wrapperObservations s (block l (.args .findRequest)),fetches l .findRequest s.pc,
    wrapperObservations t (block l (.test .found))] ++
    if (find i).isSome then [wrapperObservations (foundTest.step t) (block l (.test .pending))]
    else []

theorem prefix_same {l : LinkLayout} {s' t' : CPU} (pub : SearchPublic i k)
    (pc : s.pc = s'.pc) (sp : s.reg 2 = s'.reg 2)
    (back : t.pc = s.pc + 38) (back' : t'.pc = s'.pc + 38)
    (rc : t.reg 10 = pointer i) (rc' : t'.reg 10 = pointer k) :
    prefixEvents l i s t = prefixEvents l k s' t' := by
  have a := Segment.public .findRequest l pc sp
  have b := Segment.public .found l (back.trans ((congrArg (· + 38) pc).trans back'.symm)) trivial
  have eq : (foundTest.step t).pc = (foundTest.step t').pc := by
    have x : t.reg 10#5 = pointer i := rc
    have y : t'.reg 10#5 = pointer k := rc'
    rw [found_check _ _ back,found_check _ _ back',x,y,pub.pointer_eq,pc]
  have reg : (foundTest.step t).reg 10 = (foundTest.step t').reg 10 := by
    rw [found_check _ _ back,found_check _ _ back']
    exact rc.trans (pub.pointer_eq.trans rc'.symm)
  have c := Segment.public .pending l eq reg
  simp only [Segment.part] at a b c
  rw [prefixEvents,prefixEvents,pub.hit,a,b,c,pc]

theorem Routed.same (x : Routed r p i m n z xs) (y : Routed d q k u v w xs)
    (same : Common r d) (pub : SearchPublic i k) :
    prefixEvents r.link i r.initial (returned r n) =
      prefixEvents d.link k d.initial (returned d v) := by
  obtain ⟨_,back,rc⟩ := x.entered.resume x.grant x.lookup
  obtain ⟨_,back',rc'⟩ := y.entered.resume y.grant y.lookup
  rw [same.link]
  exact prefix_same pub same.pc same.stack back back' rc rc'

end Discv5.OnWhoareyou.RISCV64
