import Proofs.Discv5DeriveKeysARM64Windows

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64
open Crypto.ARM64.Imported (callerImage)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

structure HashLayout (base : Address) (s : State) : Prop where
  shaValid : (callerImage (shaAddress base)).Valid
  stackSha : (Discv5.DeriveKeys.ARM64.stack s).Disjoint (callerImage (shaAddress base))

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
    k.valid, m.valid, b.valid, d.valid, i.shaValid,
    t.apart k (by decide), t.apart m (by decide), t.apart b (by decide), t.apart d (by decide),
    t.disjoint i.stackSha, b.apart k (by decide), b.apart m (by decide), b.apart d (by decide),
    b.disjoint i.stackSha, d.apart k (by decide), d.apart m (by decide), d.disjoint i.stackSha,
    fun p hit => e.progress.read p 1 (g.stackWrite.bytes p (k.inside p hit)),
    fun p hit => e.progress.read p 1 (g.stackWrite.bytes p (m.inside p hit)),
    fun p hit => e.progress.read p 1 (g.stackWrite.bytes p (b.inside p hit)),
    fun p hit => (e.progress.write p 1).trans (g.stackWrite.writes p (b.inside p hit)),
    fun p hit => (e.progress.write p 1).trans (g.stackWrite.writes p (d.inside p hit)),
    fun p hit => e.progress.read p 1 (g.stackWrite.bytes p (t.inside p hit)),
    fun p hit => (e.progress.write p 1).trans (g.stackWrite.writes p (t.inside p hit))⟩

end Discv5.DeriveKeys.ARM64
