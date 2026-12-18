import Proofs.Discv5DeriveKeysRISCV64ExpandAreas

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256 (ExpandBuffers)
open Crypto.HKDFSHA256.RISCV64 (expandBuffers expand ExpandCall ExpandInvocation)
open Crypto.HKDFSHA256.RISCV64 renaming expandCode → expandText
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.RISCV64 (CPU Memory callerImage)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

theorem ExpandSite.call (site : ExpandSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : ExpandImage (hmacBase layout s) s)
    (target : (Setup.expand.link s).toNat % 2 = 0) :
    ExpandCall (hmacBase layout s) u (expansion u)
      (keyList (inputs s) secret) (context (inputs s)) 32 := by
  have w := site.areas h
  obtain ⟨room, align⟩ := site.available h
  have rd := (site.progress.readable g.stackRead).bytes
  have wr := (site.progress.writable g.stackWrite).bytes
  refine ⟨rfl, site.parameters, w.valid i.apart, room, align, by rw [site.link]; exact target,
    w.prk.aligned (by decide) h.frameFacts.2.2 (by decide),
    w.info.aligned (by decide) h.frameFacts.2.2 (by decide),
    w.length.aligned (by decide) h.frameFacts.2.2 (by decide),
    w.scratch.aligned (by decide) h.frameFacts.2.2 (by decide),
    w.output.aligned (by decide) h.frameFacts.2.2 (by decide), site.address,
    i.body.transfer site.outside site.progress, i.key.transfer site.outside site.progress,
    i.finish.transfer site.outside site.progress, i.shaAt site.outside site.progress,
    w.prk.read rd _ le_rfl, w.info.read rd _ le_rfl, w.length.read rd 8 le_rfl,
    w.scratch.read rd _ le_rfl, w.scratch.write wr, w.output.read rd 8 (by change 8 ≤ 56; decide),
    w.output.write wr, fun p hit => rd p (w.stack.inside p hit),
    fun p hit => wr p (w.stack.inside p hit)⟩

def ExpandSite.invocation (site : ExpandSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : ExpandImage (hmacBase layout s) s)
    (target : (Setup.expand.link s).toNat % 2 = 0) :
    ExpandInvocation (hmacBase layout s) :=
  ⟨u, expansion u, keyList (inputs s) secret, context (inputs s), 32,
    site.call h g i target⟩

end Discv5.DeriveKeys.RISCV64
