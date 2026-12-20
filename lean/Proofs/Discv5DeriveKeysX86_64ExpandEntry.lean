import Proofs.Discv5DeriveKeysX86_64ExpandRights

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256 (ExpandBuffers)
open Crypto.HKDFSHA256.X86_64 (expandBuffers expand ExpandCall ExpandInvocation returnSlot expandImage)
open Crypto.HKDFSHA256.X86_64 renaming expandCode → expandText
open Crypto.HMACSHA256 (regionSlice stackRegion)
open X86
open Crypto.X86_64 (byteView imageRegion ImageLoaded byteView_read64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

theorem ExpandSite.call (site : ExpandSite layout s u secret)
    (h : Layout s) (g : Grants layout s a) (i : ExpandImage (hmacBase layout s) s a)
    (target : canonical (Setup.expand.link s) = true) :
    ExpandCall (hmacBase layout s) (expandRights (hmacBase layout s) u a) u (expansion u)
      (keyList (inputs s) secret) (context (inputs s)) 32 := by
  have w := site.areas h
  obtain ⟨room, align⟩ := site.available h
  have ret := site.slot h
  obtain ⟨text, keyText, finishText, shaText⟩ := i.fetch u
  obtain ⟨len, out⟩ := site.readArguments h g (hmacBase layout s)
  refine ⟨⟨rfl, site.parameters, w.valid i.apart, room, align,
    w.prk.aligned (by decide) h.frameFacts.2.2 (by decide),
    w.info.aligned (by decide) h.frameFacts.2.2 (by decide),
    w.length.aligned (by decide) h.frameFacts.2.2 (by decide),
    w.scratch.aligned (by decide) h.frameFacts.2.2 (by decide),
    w.output.aligned (by decide) h.frameFacts.2.2 (by decide), site.address,
    site.live, site.direction, ?_, i.body.transfer site.outside,
    text, ?_,
    fun p hit => ⟨(g.stackRead.read p (w.prk.inside p hit)).2, .inl (.inr (.inl hit))⟩,
    fun p hit => ⟨(g.stackRead.read p (w.info.inside p hit)).2, .inl (.inr (.inr (.inl hit)))⟩,
    len, fun p hit => ⟨(g.stackRead.read p (w.scratch.inside p hit)).2, .inr (.inl hit)⟩,
    fun p hit => ⟨(g.stackWrite.write p (w.scratch.inside p hit)).2, .inl hit,
      fun link => ret.apart w.scratch (by decide) p ⟨link, hit⟩⟩, out,
    fun p hit => ⟨(g.stackWrite.write p (w.output.inside p hit)).2, .inr (.inl hit),
      fun link => ret.apart w.output (by decide) p ⟨link, hit⟩⟩,
    fun p hit => ⟨(g.stackRead.read p (w.stack.inside p hit)).2, .inr (.inr (.inr hit))⟩,
    fun p hit away => ⟨(g.stackWrite.write p (w.stack.inside p hit)).2, .inr (.inr hit), away⟩,
    fun _ hit write => write.2.2 hit⟩,
    i.key.transfer site.outside, i.finish.transfer site.outside, i.shaAt site.outside,
    i.key.valid, i.finish.valid, i.shaValid, keyText, finishText, shaText,
    fun p hit => ⟨i.shaRead p hit, .inl (.inl (.inr (.inr (.inr hit))))⟩,
    fun p hit hw => i.apart p (.inr (.inr (.inr hit))) (w.exclusive p hw.2.1)⟩
  · change canonical (returnPC u) = true
    rw [site.link]; exact target
  · intro p hit
    rcases w.protected p hit with code | frame
    · exact i.canonicalAt _ code
    · exact (g.stackRead.read _ frame).1

def ExpandSite.invocation (site : ExpandSite layout s u secret)
    (h : Layout s) (g : Grants layout s a) (i : ExpandImage (hmacBase layout s) s a)
    (target : canonical (Setup.expand.link s) = true) :
    ExpandInvocation (hmacBase layout s) :=
  ⟨u, expansion u, keyList (inputs s) secret, context (inputs s), 32,
    expandRights (hmacBase layout s) u a, site.call h g i target, expand_scoped⟩

end Discv5.DeriveKeys.X86_64
