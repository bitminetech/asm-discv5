import Proofs.Discv5DeriveKeysRISCV64HashSerial

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64 (extract extractCallee extractFrame ExtractCall extractStack)
open Crypto.RISCV64 (CPU Memory callerImage)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

open Crypto.HKDFSHA256.RISCV64 (ExtractInvocation)
open Discv5.Imported.HKDFExtract.RISCV64 (DeriveKeysEntry)

def ExtractSite.invocation (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : HashImage (hmacBase layout s) s)
    (target : (Setup.extract.link s).toNat % 2 = 0) :
    ExtractInvocation (hmacBase layout s) :=
  ⟨u, salt (inputs s), ikm secret, 88, 64, 136,
    site.call h g i target⟩

theorem ExtractSite.entry (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : HashImage (hmacBase layout s) s)
    (target : (Setup.extract.link s).toNat % 2 = 0)
    (size : secret.size = 33) :
    DeriveKeysEntry (site.invocation h g i target) (workspace s) (salt (inputs s)).bytes secret := by
  refine ⟨?_, size, rfl, rfl, rfl, rfl, rfl, ?_, site.saltPtr, site.pointPtr,
    site.scratchPtr, site.prkPtr⟩
  · exact (inputs s).challenge.size_toArray
  · change frameSP s + 112#64 = u.reg 2 + 112#64
    rw [site.stack]

theorem ExtractSite.invoke (site : ExtractSite layout s u secret)
    (h : Layout s) (g : Grants layout s) (i : HashImage (hmacBase layout s) s)
    (target : (Setup.extract.link s).toNat % 2 = 0)
    (size : secret.size = 33) (answer : Answer s secret) :
    ∃ v events, Extraction (site.invocation h g i target) v events ∧ Extracted s v secret := by
  obtain ⟨out, events, ex⟩ := extraction (site.invocation h g i target)
  have safe : ∀ e ∈ events, SafeEvent (hmacBase layout s) e := by
    obtain ⟨inner, rfl, trace⟩ := ex.trace
    exact HashTrace.extract_safe (site.invocation h g i target) trace
  exact ⟨out, events, ex, site.resume h size answer ex.result ex.run
    (i.shaAt site.outside site.progress) safe⟩

end Discv5.DeriveKeys.RISCV64
