import Proofs.Discv5DeriveKeysARM64ExpandAreas

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell program codeLoaded_iff)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256 (ExpandBuffers)
open Crypto.HKDFSHA256.ARM64 (expandBuffers expand ExpandCall ExpandInvocation expandProgram)
open Crypto.HKDFSHA256.ARM64 renaming expandCode → expandText
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Arm64 (State)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

theorem ExpandSite.call (site : ExpandSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : ExpandImage (hmacBase layout s) s) :
    ExpandCall (hmacBase layout s) u (expansion u)
      (keyList (inputs s) secret) (context (inputs s)) 32 := by
  have w := site.areas h
  obtain ⟨room, align⟩ := site.available h
  have code := i.codeAt site.outside
  have rd (p : Address) (hit : (Discv5.DeriveKeys.ARM64.stack s).Contains p) :=
    site.progress.read p 1 (g.stackWrite.bytes p hit)
  have wr (p : Address) (hit : (Discv5.DeriveKeys.ARM64.stack s).Contains p) :=
    (site.progress.write p 1).trans (g.stackWrite.writes p hit)
  refine ⟨rfl, site.parameters, w.valid i.apart, room, align,
    w.prk.aligned (by decide) h.frameFacts.2.2 (by decide),
    w.info.aligned (by decide) h.frameFacts.2.2 (by decide),
    w.length.aligned (by decide) h.frameFacts.2.2 (by decide),
    w.scratch.aligned (by decide) h.frameFacts.2.2 (by decide),
    w.output.aligned (by decide) h.frameFacts.2.2 (by decide), site.address,
    site.live, transferText i.separate i.loaded site.outside,
    code.key, code.finish, code.sha, i.shaValid,
    fun p hit => rd p (w.prk.inside p hit), fun p hit => rd p (w.info.inside p hit),
    fun p hit => rd p (w.length.inside p hit), fun p hit => rd p (w.scratch.inside p hit),
    fun p hit => wr p (w.scratch.inside p hit), w.output.read rd 8 (by change 8 ≤ 56; decide),
    fun p hit => wr p (w.output.inside p hit),
    fun p hit => rd p (w.stack.inside p hit), fun p hit => wr p (w.stack.inside p hit)⟩

def ExpandSite.invocation (site : ExpandSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : ExpandImage (hmacBase layout s) s) :
    ExpandInvocation (hmacBase layout s) :=
  ⟨u, expansion u, keyList (inputs s) secret, context (inputs s), 32,
    site.call h g i⟩

end Discv5.DeriveKeys.ARM64
