import ImportedProofs.Secp256k1Sign.DatagramLandingRISCV64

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

open Discv5.PacketDecode.RISCV64 (scope ticks ticks_append Timeline budget)
open Discv5.Reseed.RISCV64 (projectedMemory projected_permissions_rwx projection_eager)

variable {g : Decoder} {base sp : Word}
  {a : Landing g l base sp b i s m} {plan : Timeline g.layout g.ordinary}
  {ops : List instruction} {events : List PacketDecode.RISCV64.Observation}

theorem ticks_subset {size limit : Nat} (bound : size ≤ limit)
    (plan : Timeline layout ordinary) {peer} (h : peer ∈ ticks plan 0 size) :
    peer ∈ ticks plan 0 limit := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le bound
  rw [ticks_append]
  exact List.mem_append_left _ h

theorem Continuation.route (h : Continuation layout a plan)
    (run : Decoded a.entry plan ops events n t) : Routed layout a plan ops events n t := by
  have view (q : Word) (seen : layout.observed q ∧ layout.backing q = g.layout.backing q) :
      Viewed g n (projectedMemory layout n s.mem) q := by
    rw [Viewed,projected_read seen.1,seen.2]
  have kept (q : Word) (hq : retained b q) :
      Viewed g m s.mem q ∧ Viewed g n (projectedMemory layout n s.mem) q := by
    have same := h.kept q hq
    refine ⟨?_,view q same⟩
    rw [Viewed,← same.2]
    exact h.view.ram _ same.1
  have bound := run.full.bounded a.entry.context
  obtain ⟨pass,drop,send⟩ := run.resume a.valid a.stored h.space kept h.unique
    (fun q hq w hw => h.peer q hq w (ticks_subset bound plan hw))
    (fun j hj => view _ (h.header j hj)) a.ctx
  exact ⟨run,pass,drop,send⟩

theorem Continuation.pair {c : Landing g l base sp b i t n} {other}
    (h : Continuation layout a plan) (k : Continuation layout c other) :
    ∃ u v x y ops more events, Routed layout a plan ops events x u ∧
      Routed layout c other more events y v ∧ ops.length = more.length ∧ ops.length ≤ budget := by
  obtain ⟨u,v,x,y,ops,more,tr,left,right,len,lim⟩ := a.entry.pair c.entry plan other
  exact ⟨u,v,x,y,ops,more,tr,h.route left,k.route right,len,lim⟩

end Discv5.OnDatagram.RISCV64
