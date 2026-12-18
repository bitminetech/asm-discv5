import Proofs.Discv5DeriveKeysX86_64Windows

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.HMACSHA256.X86_64
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (imageRegion codeEnd)
open Crypto.HKDFSHA256.X86_64 (extract extractBorrow extractCallee)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray}

structure HashLayout (base : Address) (s : Cpu) (a : Authority) : Prop where
  shaValid : (imageRegion (shaAddress base)).Valid
  keyValid : (keyImage base).Valid
  entryValid : (entryImage base).Valid
  stackSha : (Discv5.DeriveKeys.X86_64.stack s).Disjoint (imageRegion (shaAddress base))
  stackKey : (Discv5.DeriveKeys.X86_64.stack s).Disjoint (keyImage base)
  stackEntry : (Discv5.DeriveKeys.X86_64.stack s).Disjoint (entryImage base)
  shaCanonical : ∀ p, (imageRegion (shaAddress base)).Contains p → canonical p = true
  keyCanonical : ∀ p, (keyImage base).Contains p → canonical p = true
  entryCanonical : ∀ p, (entryImage base).Contains p → canonical p = true
  exitCanonical : canonical (routineAddress base extract + 9#64) = true
  finishCanonical : canonical (routineAddress base finish) = true
  finishLinks : canonical (routineAddress base finish + 0x21#64) = true ∧
    canonical (routineAddress base finish + 0xaf#64) = true
  shaRead : ∀ p, (imageRegion (shaAddress base)).Contains p → a.readable p
  shaExecutable : ∀ i < codeEnd, a.executable (shaAddress base + BitVec.ofNat 64 i)

def hashRights (base : Address) (u : Cpu) (a : Authority) : Authority :=
  restrict (extractBorrow base u 88 64 136) a

theorem ExtractSite.resources {a : Authority} (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s a) (i : HashLayout base s a) :
    EntryResources base (extractCallee base u) 88 64 136 (hashRights base u a) := by
  have e := site.hmac h base
  obtain ⟨room, aligned⟩ := e.available h
  have k := e.keyWindow h
  have m := e.messageWindow h
  have b := e.scratchWindow h
  have d := e.macWindow h
  have t := e.stackWindow h
  have l := e.retWindow h
  refine ⟨room, aligned,
    k.aligned (by decide) h.frameFacts.2.2 (by decide),
    m.aligned (by decide) h.frameFacts.2.2 (by decide),
    b.aligned (by decide) h.frameFacts.2.2 (by decide),
    k.valid, m.valid, b.valid, d.valid, l.valid, i.shaValid, i.keyValid, i.entryValid,
    t.apart k (by decide), t.apart m (by decide), t.apart b (by decide), t.apart d (by decide),
    t.disjoint i.stackSha, t.disjoint i.stackKey, t.disjoint i.stackEntry,
    l.apart d (by decide), l.apart b (by decide), b.apart m (by decide), b.apart d (by decide),
    b.disjoint i.stackEntry, b.disjoint i.stackSha, d.disjoint i.stackSha,
    fun p hit => (g.stackRead.read p (k.inside p hit)).1,
    fun p hit => (g.stackRead.read p (m.inside p hit)).1,
    fun p hit => (g.stackRead.read p (b.inside p hit)).1,
    fun p hit => (g.stackRead.read p (d.inside p hit)).1,
    fun p hit => (g.stackRead.read p (t.inside p hit)).1,
    i.shaCanonical, i.keyCanonical, i.entryCanonical, ?_, i.finishCanonical, i.finishLinks,
    fun p hit => ⟨(g.stackRead.read p (k.inside p hit)).2, .inl (.inr (.inr (.inr (.inl hit))))⟩,
    fun p hit => ⟨(g.stackRead.read p (m.inside p hit)).2, .inl (.inr (.inr (.inr (.inr hit))))⟩,
    fun p hit => ⟨(g.stackRead.read p (b.inside p hit)).2, .inr (.inr (.inr (.inl hit)))⟩,
    fun p hit => ⟨(g.stackWrite.write p (d.inside p hit)).2, .inr (.inr (.inr hit))⟩,
    fun p hit => ⟨(g.stackRead.read p (t.inside p hit)).2, .inr (.inr (.inl hit))⟩,
    fun p hit => ⟨(g.stackWrite.write p (t.inside p hit)).2, .inr (.inl hit)⟩,
    fun p hit => ⟨i.shaRead p hit, .inl (.inl (.inl hit))⟩, ?_⟩
  · change canonical (returnPC (extractCallee base u)) = true
    rw [e.link]
    exact i.exitCanonical
  · intro j bound
    have fit : codeEnd ≤ (imageRegion (shaAddress base)).bytes := by
      change codeEnd ≤ Crypto.X86_64.image.size
      decide +kernel
    exact ⟨i.shaExecutable j bound, .inl (.inl (.inl
      (caller_region_contains_offset _ i.shaValid j (Nat.lt_of_lt_of_le bound fit))))⟩

end Discv5.DeriveKeys.X86_64
