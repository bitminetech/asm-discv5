import Proofs.Discv5DeriveKeysARM64HashReturn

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

open Crypto.HKDFSHA256.ARM64 (ExtractResult)

theorem hash_forward {events} (run : NativeExecution base u events v) : Forward u.mem v.mem := by
  induction run with
  | nil => exact .refl _
  | @cons p i t out rest _ allowed _ _ _ ih =>
    apply Forward.trans _ ih
    refine ⟨hmac_permissions_preserved _ _ allowed, ?_⟩
    intro q n read
    simp only [hmacLocal, Bool.or_eq_true] at allowed
    rcases allowed with normal | extra
    · exact local_readable i t q n normal read
    · cases i <;> simp only [hmacExtra, Bool.false_eq_true] at extra
      all_goals exact read

theorem ExtractSite.resume (site : ExtractSite layout s u secret)
    (h : Layout s) (size : secret.size = 33) (answer : Answer s secret)
    (result : ExtractResult base u v (salt (inputs s)) (ikm secret) 136 (fun _ => True))
    {events} (run : NativeExecution base u events v) :
    Extracted s v secret := by
  obtain ⟨saved, header, outside⟩ := site.kept h size result
  refine ⟨⟨?_, ?_, ?_, ?_, saved, outside, result.live, site.progress.trans (hash_forward run)⟩,
    result.link.trans site.link, size, answer, header, (site.derived size result).2⟩
  · exact result.sp.trans site.stack
  · exact Eq.trans (show v.readReg64 .x21 = u.readReg64 .x21 from result.saved ⟨4, by decide⟩) site.challenge
  · exact Eq.trans (show v.readReg64 .x22 = u.readReg64 .x22 from result.saved ⟨5, by decide⟩) site.ids
  · exact Eq.trans (show v.readReg64 .x23 = u.readReg64 .x23 from result.saved ⟨6, by decide⟩) site.destination

end Discv5.DeriveKeys.ARM64
