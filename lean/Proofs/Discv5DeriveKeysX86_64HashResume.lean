import Proofs.Discv5DeriveKeysX86_64HashReturn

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

open Crypto.HKDFSHA256.X86_64 (ExtractResult)

theorem ExtractSite.resume (site : ExtractSite layout s u secret)
    (h : Layout s) (size : secret.size = 33) (answer : Answer s secret)
    (result : ExtractResult base u v (salt (inputs s)) (ikm secret) 136 (fun _ => True))
    {events} (run : LinkedExecution base a u events v) :
    Extracted s v secret := by
  obtain ⟨saved, header, outside⟩ := site.kept h size result
  refine ⟨⟨?_, ?_, ?_, ?_, saved, outside, result.live, ?_⟩,
    result.link.trans site.link, size, answer, header, (site.derived size result).2⟩
  · rw [result.stack, site.stack]; bv_omega
  · exact Eq.trans (show v.regs.get .r12 = u.regs.get .r12 from result.saved ⟨2, by decide⟩) site.challenge
  · exact Eq.trans (show v.regs.get .r13 = u.regs.get .r13 from result.saved ⟨3, by decide⟩) site.ids
  · exact Eq.trans (show v.regs.get .r14 = u.regs.get .r14 from result.saved ⟨4, by decide⟩) site.destination
  · have df := congrArg (fun p => p.2.2.2.2.2) run.platform
    exact df.trans site.direction

end Discv5.DeriveKeys.X86_64
