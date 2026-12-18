import Proofs.Discv5DeriveKeysARM64HashSerial

namespace Discv5.DeriveKeys.ARM64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell program codeLoaded_iff)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.ARM64
open Crypto.HKDFSHA256.ARM64 (extract extractCallee extractFrame ExtractCall extractProgram extractStack)
open Arm64 (State)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : State} {layout : LinkLayout} {base : Address} {secret : ByteArray}

open Crypto.HKDFSHA256.ARM64 (ExtractInvocation)
open Discv5.Imported.HKDFExtract.ARM64 (DeriveKeysEntry)

def ExtractSite.invocation (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : HashImage (hmacBase layout s) s) :
    ExtractInvocation (hmacBase layout s) :=
  ⟨u, salt (inputs s), ikm secret, 88, 64, 136,
    site.call h g i⟩

theorem ExtractSite.entry (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : HashImage (hmacBase layout s) s)
    (size : secret.size = 33) :
    DeriveKeysEntry (site.invocation h g i) (workspace s) (salt (inputs s)).bytes secret := by
  refine ⟨?_, size, rfl, rfl, rfl, rfl, rfl, ?_, site.saltPtr, site.pointPtr,
    site.scratchPtr, site.prkPtr⟩
  · exact (inputs s).challenge.size_toArray
  · exact site.stack.symm

theorem ExtractSite.invoke (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : HashImage (hmacBase layout s) s)
    (size : secret.size = 33) (answer : Answer s secret) :
    ∃ v events, Extraction (site.invocation h g i) v events ∧ Extracted s v secret := by
  obtain ⟨out, events, ex⟩ := extraction (site.invocation h g i)
  exact ⟨out, events, ex, site.resume h size answer ex.result ex.run⟩

end Discv5.DeriveKeys.ARM64
