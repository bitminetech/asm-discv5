import Proofs.Discv5DeriveKeysRISCV64Windows

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)
open Crypto.HMACSHA256.RISCV64
open Crypto.RISCV64 (callerImage)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

structure HashLayout (base : Address) (s : CPU) : Prop where
  shaValid : (callerImage (shaAddress base)).Valid
  stackSha : (Discv5.DeriveKeys.RISCV64.stack s).Disjoint (callerImage (shaAddress base))

theorem AtHMAC.resources (e : AtHMAC base s v secret)
    (h : Layout s) (g : Grants layout s) (i : HashLayout base s) :
    EntryResources base v 88 64 136 := by
  obtain ⟨room, aligned⟩ := e.available h
  have k := e.keyWindow h
  have m := e.messageWindow h
  have b := e.scratchWindow h
  have d := e.macWindow h
  have t := e.stackWindow h
  refine ⟨room, aligned,
    k.aligned (by decide) h.frameFacts.2.2 (by decide),
    m.aligned (by decide) h.frameFacts.2.2 (by decide),
    b.aligned (by decide) h.frameFacts.2.2 (by decide),
    d.aligned (by decide) h.frameFacts.2.2 (by decide),
    k.valid, m.valid, b.valid, d.valid,
    t.apart k (by decide), t.apart m (by decide), t.apart b (by decide), t.apart d (by decide),
    t.disjoint i.stackSha, b.apart k (by decide), b.apart m (by decide), b.apart d (by decide),
    d.apart k (by decide), d.apart m (by decide), d.disjoint i.stackSha,
    fun p hit => (e.progress.readable g.stackRead).bytes p (k.inside p hit),
    fun p hit => (e.progress.readable g.stackRead).bytes p (m.inside p hit),
    fun p hit => (e.progress.readable g.stackRead).bytes p (b.inside p hit),
    fun p hit => (e.progress.writable g.stackWrite).bytes p (b.inside p hit),
    fun p hit => (e.progress.writable g.stackWrite).bytes p (d.inside p hit),
    fun p hit => (e.progress.readable g.stackRead).bytes p (t.inside p hit),
    fun p hit => (e.progress.writable g.stackWrite).bytes p (t.inside p hit)⟩

end Discv5.DeriveKeys.RISCV64
