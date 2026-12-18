import Proofs.Discv5DeriveKeysRISCV64Pointers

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

open Crypto.HKDFSHA256.RISCV64 (ExtractResult)

theorem ExtractSite.resume (site : ExtractSite layout s u secret)
    (h : Layout s) (size : secret.size = 33) (answer : Answer s secret)
    (result : ExtractResult base u v (salt (inputs s)) (ikm secret) 136 (fun _ => True))
    {events} (run : ProgramExecution base u events v)
    (code : ShaCode (shaAddress base) u.mem) (safe : ∀ e ∈ events, SafeEvent base e) :
    Extracted s v secret := by
  obtain ⟨saved, header, outside⟩ := site.kept h size result
  refine ⟨⟨?_, ?_, ?_, ?_, saved, outside, (run_reg run code safe (r := 3#5) (.inl rfl)).trans site.gp,
    (run_reg run code safe (r := 4#5) (.inr rfl)).trans site.tp,
    site.progress.trans ⟨run.perm, fun p => (run.permissions p 1).2⟩⟩,
    result.link.trans site.link, size, answer, header, (site.derived size result).2⟩
  · exact result.sp.trans site.stack
  · exact Eq.trans (show v.reg 19 = u.reg 19 from result.saved ⟨4, by decide⟩) site.challenge
  · exact Eq.trans (show v.reg 20 = u.reg 20 from result.saved ⟨5, by decide⟩) site.ids
  · exact Eq.trans (show v.reg 21 = u.reg 21 from result.saved ⟨6, by decide⟩) site.destination

end Discv5.DeriveKeys.RISCV64
