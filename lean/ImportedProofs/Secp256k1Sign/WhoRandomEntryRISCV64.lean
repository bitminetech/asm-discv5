import ImportedProofs.Secp256k1Sign.WhoSearchRISCV64
import ImportedProofs.Secp256k1Sign.WhoBeginRISCV64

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


variable {j : Nat} {y : RegisterMachine}

def PointerAccess (r : Runtime layout ordinary) (i : Input) :=
  spanBytes r.reads (i.layout.scratch.base + 8) 8 ∧
    (Access.read (i.layout.scratch.base + 8) .double).permitted r.initial.mem = true

noncomputable def scalarEntry (r : Runtime layout ordinary) (i : Input) (n : RegisterMachine) :=
  drawEntry r.link r.initial (decisionState r i n)

structure AtRandom (r : Runtime layout ordinary) (p : Placement) (i : Input) (j : Nat)
    (m n z y : RegisterMachine) (xs : List RequestFind.RISCV64.Access) : Prop where
  before : Routed r p i m n z xs
  wait : waiting i = some j
  path : ∃ x, r.localRun 22 z (decisionState r i n) .drawKey x ∧ r.callRun 29 x .drawKey y
  running : Running r y (scalarEntry r i n)

theorem Routed.random (h : Routed r p i m n z xs) (w : waiting i = some j)
    (access : PointerAccess r i) : ∃ y, AtRandom r p i j m n z y xs := by
  have gate := h.lookup.gate
  have ip : (decisionState r i n).pc = r.initial.pc + 54 := by
    have pos := gate.pc
    rw [w] at pos
    exact pos
  have ok : SafeOperands (decisionState r i n) .drawKey := by
    intro a ha
    change a ∈ [Access.read ((decisionState r i n).reg 26 + 8) .double] at ha
    have addr : (decisionState r i n).reg 26 = i.layout.scratch.base := gate.work
    rw [addr,List.mem_singleton] at ha
    rw [ha]
    exact h.running.read _ access.1 access.2
  obtain ⟨x,run,args⟩ := h.running.block 22 .drawKey ip ok
  change Running r x (prepareDraw (decisionState r i n) .key) at args
  obtain ⟨y,call,entry⟩ := args.call 29 .drawKey (gate.draw w r.link).1
  exact ⟨y,h,w,⟨x,run,call⟩,entry⟩

theorem AtRandom.start {a : DrawSpace} {link : Hash.RISCV64.LinkedImage}
    (h : AtRandom r p i j m n z y xs)
    (rights : KeyGrants p a link r.link r.initial i j (scalarEntry r i n) y) :
    ScalarStart p a link r.link r.initial i j (scalarEntry r i n) y ∧
      PacketEncode.SameBytes i.mem (PacketEncode.RISCV64.ramView p y) i.layout.actions :=
  h.before.lookup.scalar h.before.grant.opening h.wait rfl rights

noncomputable def drawEvents (r : Runtime layout ordinary) (i : Input) (n : RegisterMachine) :=
  prefixEvents r.link i r.initial (returned r n) ++
    [wrapperObservations (decisionState r i n) (block r.link (.args .drawKey)),
      fetches r.link .drawKey r.initial.pc]

theorem AtRandom.same {other : TranslatedMemory} {memory} {d : Runtime other memory}
    {q u v w f} (x : AtRandom r p i j m n z y xs) (b : AtRandom d q k j u v w f xs)
    (same : Common r d) (pub : SearchPublic i k) :
    drawEvents r i n = drawEvents d k v := by
  have pc : (decisionState r i n).pc = (decisionState d k v).pc :=
    x.before.lookup.check.same_pc b.before.lookup.check same.pc pub
  have addr : (decisionState r i n).reg 26 = (decisionState d k v).reg 26 :=
    x.before.lookup.gate.work.trans (pub.context.trans b.before.lookup.gate.work.symm)
  have eq := Segment.public .drawKey d.link pc addr
  simp only [Segment.part] at eq
  rw [drawEvents,drawEvents,x.before.same b.before same pub,same.link,eq,same.pc]

end Discv5.OnWhoareyou.RISCV64
