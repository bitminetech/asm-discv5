import ImportedProofs.Secp256k1Sign.DatagramMiddleRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg projected_read
  copy_preserved_cell)
open Discv5.RecordChange.RISCV64 (projection copy_projection)
open Discv5.RecordBuild.Change (window)

set_option maxHeartbeats 5800000
set_option maxRecDepth 52000

variable {l : LinkLayout} {b : Buffers} {i : Input}
  {layout : TranslatedMemory} {p : Placement} {m n o z : RegisterMachine} {s t : CPU}
  {xs ys : List Copy.RISCV64.Access}


variable {ordinary : Addr → Prop} {r : Runtime layout ordinary}

def Runtime.familyTick (r : Runtime layout ordinary) (xs : List Copy.RISCV64.Access) :=
  r.width .entry + 1 + xs.length

def Runtime.decodeTick (r : Runtime layout ordinary) (s : CPU) (xs ys : List Copy.RISCV64.Access) :=
  r.packetTick (r.familyTick xs) s + r.width .packet + 1 + ys.length

structure OpenRun (r : Runtime layout ordinary) (p : Placement) (b : Buffers) (i : Input)
    (m : RegisterMachine) : Prop where
  opened : r.phase 0 r.entered r.initial .entry .copyEndpoint m
  here : Running r m (toEndpoint r.link r.initial)
  start : Start layout r.link b i p r.initial m
  ram : p.ordinary = ordinary
  endpoint : TextApart r (endpointSite r.link r.initial b)
  payload : TextApart r (payloadSite r.link r.initial b i)

structure StageRun (r : Runtime layout ordinary) (p : Placement) (b : Buffers) (i : Input)
    (m n o : RegisterMachine) (t : CPU) (xs : List Copy.RISCV64.Access) : Prop where
  begin : OpenRun r p b i m
  first : Call (target r.link r.initial.pc .copyEndpoint) m n xs
  project : t = projection layout n (toEndpoint r.link r.initial)
  middle : r.middle (r.familyTick xs) n t o
  here : Running r o (toPayload r.link r.initial.pc (normalized t))
  entry : Entry p (target r.link r.initial.pc .copyPacket) o

theorem OpenRun.stage (a : OpenRun r p b i m)
    (first : Call (target r.link r.initial.pc .copyEndpoint) m n xs)
    (post : t = projection layout n (toEndpoint r.link r.initial)) (access : MiddleAccess t)
    (grant : ∀ o, Running r o (toPayload r.link r.initial.pc (normalized t)) →
      Entry p (target r.link r.initial.pc .copyPacket) o) :
    ∃ o, StageRun r p b i m n o t xs := by
  obtain ⟨mid,pc⟩ := a.here.copy a.start.first first a.start.endpoint a.ram a.endpoint
  rw [← post] at mid pc
  obtain ⟨o,steps,ready⟩ := mid.middle (r.familyTick xs) pc access
  exact ⟨o,a,first,post,steps,ready,grant o ready⟩

theorem StageRun.prepared (a : StageRun r p b i m n o t xs) :
    Prepared layout r.link b i p r.initial t o :=
  a.begin.start.prepare a.first a.project a.here.mapped a.entry

structure FrontRun (r : Runtime layout ordinary) (p : Placement) (b : Buffers) (i : Input)
    (m n o z v : RegisterMachine) (t u : CPU) (xs ys : List Copy.RISCV64.Access) : Prop where
  stage : StageRun r p b i m n o t xs
  second : Call (target r.link r.initial.pc .copyPacket) o z ys
  project : u = projection layout z (toPayload r.link r.initial.pc (normalized t))
  decode : r.phase (r.decodeTick t xs ys) z u .decode .packetDecode v
  here : Running r v (toDecoder r.link r.initial.pc u)

theorem StageRun.front {u : CPU} (a : StageRun r p b i m n o t xs)
    (second : Call (target r.link r.initial.pc .copyPacket) o z ys)
    (post : u = projection layout z (toPayload r.link r.initial.pc (normalized t)))
    (access : SafeOperands u .decode) :
    ∃ v, FrontRun r p b i m n o z v t u xs ys := by
  obtain ⟨mid,pc⟩ := a.here.copy a.prepared.next second a.begin.start.payload
    a.begin.ram a.begin.payload
  rw [← post] at mid pc
  obtain ⟨v,steps,ready⟩ := mid.decode (r.decodeTick t xs ys) pc access
  exact ⟨v,a,second,post,steps,ready⟩

theorem FrontRun.copied {v u} (a : FrontRun r p b i m n o z v t u xs ys) :
    CopiedPacket layout r.link b i p r.initial t m n o z xs ys :=
  ⟨a.stage.begin.start,a.stage.first,a.stage.project,a.stage.here.mapped,a.stage.entry,a.second⟩

end Discv5.OnDatagram.RISCV64
