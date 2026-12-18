import Proofs.Discv5DeriveKeysX86_64HashSerial

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.X86_64
open Crypto.HKDFSHA256.X86_64 (extract extractCallee extractFrame ExtractCall extractReturnSlot extractCodeRegion ExtractTextRights)
open X86
open Crypto.X86_64 (byteView imageRegion ImageLoaded byteView_read64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

open Crypto.HKDFSHA256.X86_64 (ExtractInvocation)
open Discv5.Imported.HKDFExtract.X86_64 (DeriveKeysEntry)

def ExtractSite.invocation (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s a) (i : HashImage (hmacBase layout s) s a)
    (target : canonical (Setup.extract.link s) = true) :
    ExtractInvocation (hmacBase layout s) :=
  ⟨u, salt (inputs s), ikm secret, 88, 64, 136, hashRights (hmacBase layout s) u a,
    site.call h g i target, restrict_scoped _ _⟩

theorem ExtractSite.entry (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s a) (i : HashImage (hmacBase layout s) s a)
    (target : canonical (Setup.extract.link s) = true)
    (size : secret.size = 33) :
    DeriveKeysEntry (site.invocation h g i target) (workspace s) (salt (inputs s)).bytes secret := by
  refine ⟨?_, size, rfl, rfl, rfl, rfl, rfl, ?_, site.saltPtr, site.pointPtr,
    site.scratchPtr, site.prkPtr⟩
  · exact (inputs s).challenge.size_toArray
  · change frameSP s = u.regs.get .rsp + 8#64
    rw [site.stack, BitVec.sub_add_cancel]

theorem ExtractSite.invoke (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s a) (i : HashImage (hmacBase layout s) s a)
    (target : canonical (Setup.extract.link s) = true)
    (size : secret.size = 33) (answer : Answer s secret) :
    ∃ v events, Extraction (site.invocation h g i target) v events ∧ Extracted s v secret := by
  obtain ⟨out, events, ex⟩ := extraction (site.invocation h g i target)
  exact ⟨out, events, ex, site.resume h size answer ex.result ex.run⟩

end Discv5.DeriveKeys.X86_64
