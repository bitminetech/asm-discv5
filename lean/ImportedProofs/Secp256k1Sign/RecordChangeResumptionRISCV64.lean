import ImportedProofs.Secp256k1Sign.RecordChangeFullRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeCarryRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeDispatchRunRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission copy_preserved_cell)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxRecDepth 38000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {c : Copy.RISCV64.Placement} {m n k : RegisterMachine} {s t : CPU}
    {x : Input} {req : Request} {sk : Vector UInt8 32} {live : Addr → Prop}

variable {out : RegisterMachine} {keep : Addr → Prop}

theorem Running.frame (h : Running r k s) (post : Projected layout ordinary k out s)
    (physical : ∀ q, p.physical q = layout.backing q)
    (seen : ∀ q, live q → layout.observed q)
    (text : ∀ q, (r.initial.mem.perm q).x = true → live q)
    (retained : Retained live (view p k).byteAt (view p out).byteAt) :
    Running r out (projection layout out s) := by
  apply h.resume post
  intro q exec
  have allowed := text q (by rw [h.permission];exact exec)
  have eq := retained q allowed
  simp only [Bucket.RISCV64.view,physical] at eq
  rw [← post.mapped.ram q (seen q allowed),← h.mapped.ram q (seen q allowed)]
  exact eq

theorem EntryRound.resumed {e : EntrySet.Entry} {rc tr}
    (a : EntryRound p r.initial t k out x e sk rc tr)
    (h : Running r k (toEntry r.initial.pc t))
    (f : Recovery.EntryFallback layout p c r.initial m k x e sk live keep)
    (ram : p.ordinary = ordinary)
    (sub : ∀ q, live q → keep q)
    (text : ∀ q, (r.initial.mem.perm q).x = true → live q) :
    let s := toEntry r.initial.pc t
    Running r out (projection layout out s) ∧ Projected layout ordinary k out s := by
  have projected := entry_projection a.entered.entry a.run h.mapped
  rw [ram] at projected
  have physical : ∀ q, p.physical q = layout.backing q := by
    rw [f.openCall.physical]
    exact f.openCall.save.physical
  have retained := entry_retains a.entered.entry a.run (live := live) (fun q hq => f.apart q (.inl hq))
  exact ⟨h.frame projected physical (fun q hq => f.closeCall.seen q (sub q hq)) text retained,projected⟩

theorem EndpointRound.resumed {rc tr}
    (a : EndpointRound p r.initial t k out x req sk rc tr)
    (h : Running r k (toEndpoint r.initial.pc t))
    (f : Recovery.EndpointFallback layout p c r.initial m k x req sk live keep)
    (ram : p.ordinary = ordinary)
    (sub : ∀ q, live q → keep q)
    (text : ∀ q, (r.initial.mem.perm q).x = true → live q) :
    let s := toEndpoint r.initial.pc t
    Running r out (projection layout out s) ∧ Projected layout ordinary k out s := by
  have projected := endpoint_projection a.entered.entry a.run h.mapped
  rw [ram] at projected
  have physical : ∀ q, p.physical q = layout.backing q := by
    rw [f.openCall.physical]
    exact f.openCall.save.physical
  have retained := endpoint_retains a.entered.entry a.run (live := live) (fun q hq => f.apart q (.inl hq))
  exact ⟨h.frame projected physical (fun q hq => f.closeCall.seen q (sub q hq)) text retained,projected⟩

end Discv5.RecordChange.RISCV64
