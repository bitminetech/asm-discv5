import ImportedProofs.Discv5ChallengeNew.RISCV64.RandomCopy
import ImportedProofs.Discv5ChallengeNew.RISCV64.NativePrefix

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (ObservedPeerSHAPath applyPeer)
open Discv5.Random.RISCV64 (ScheduledLocal)

theorem random_local_prefix {layout ordinary linked base stop start out peers sites events}
    (path : ScheduledLocal layout ordinary linked base start peers sites events out)
    (away : ∀ site, site ∈ Discv5.Random.RISCV64.sites linked →
      base + BitVec.ofNat 64 site.offset ≠ stop) :
    ∃ instructions, NativePrefix layout ordinary stop start peers instructions out := by
  induction path with
  | nil => exact ⟨[], .done _⟩
  | @cons before after final peer peers site tail remaining s op view position _ _ step _ _ _ ih =>
    have running : before.regs.get? .PC ≠ some stop := by
      intro stopped
      have affected : (applyPeer before peer).regs.get? .PC = some stop := by cases peer <;> exact stopped
      rw [view.regs.pc, position.atPC] at affected
      exact away site position.member (Option.some.inj affected)
    obtain ⟨instructions, suffix⟩ := ih
    exact ⟨site.instr :: instructions, .retire running step suffix⟩

theorem random_sha_prefix {layout ordinary base stop start out peers instructions events}
    (path : ObservedPeerSHAPath layout ordinary base start peers instructions events out)
    (away : codeEnd < (stop - base).toNat) :
    NativePrefix layout ordinary stop start peers instructions out := by
  induction path with
  | nil => exact .done _
  | @cons before after final peer peers ast tail remaining s i view _ decoded _ _ _ _ step _ _ _ ih =>
    have running : before.regs.get? .PC ≠ some stop := by
      intro stopped
      have affected : (applyPeer before peer).regs.get? .PC = some stop := by cases peer <;> exact stopped
      have atStop := Option.some.inj (view.regs.pc.symm.trans affected)
      have extent := (decodeAt_range decoded).2
      rw [atStop] at extent
      omega
    exact .retire running step ih

open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Random.RISCV64 (shaAddress)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

theorem random_site_extent (linked : LinkedImage) :
    ∀ site ∈ Discv5.Random.RISCV64.sites linked, site.offset < 156 := by
  cases linked <;> decide +kernel

theorem random_path_away {linked : LinkedImage} {s : CPU}
    (away : ¬InLoans (codeLoans linked) (s.reg 1)) :
    ∀ site, site ∈ Discv5.Random.RISCV64.sites linked →
      Discv5.Random.RISCV64.wrappedAddress linked + BitVec.ofNat 64 site.offset ≠ s.reg 1 := by
  intro site member equal
  let text : Discv5.Baseline.Region := ⟨Discv5.Random.RISCV64.wrappedAddress linked, 156⟩
  have fit : text.Valid := by
    change (Discv5.Random.RISCV64.wrappedAddress linked).toNat + 156 ≤ 2^64
    cases linked <;> decide +kernel
  have inside := region_contains_offset text fit site.offset (random_site_extent linked site member)
  apply away
  refine ⟨text, ?_, ?_⟩
  · change (⟨Discv5.Random.RISCV64.wrappedAddress linked, 156⟩ : Discv5.Baseline.Region) ∈ _
    rw [← random_address]
    simp [codeLoans]
  · change text.Contains
      (Discv5.Random.RISCV64.wrappedAddress linked + BitVec.ofNat 64 site.offset) at inside
    exact equal ▸ inside

theorem random_sha_path_away {linked : LinkedImage} {s : CPU}
    (away : ¬InLoans (codeLoans linked) (s.reg 1)) :
    codeEnd < (s.reg 1 - shaAddress linked).toNat := by
  by_contra! inside
  have bytes : codeEnd < Crypto.RISCV64.image.size := by decide +kernel
  have atOffset : shaAddress linked + BitVec.ofNat 64 (s.reg 1 - shaAddress linked).toNat = s.reg 1 := by
    rw [BitVec.ofNat_toNat]
    change shaAddress linked + (s.reg 1 - shaAddress linked) = s.reg 1
    rw [BitVec.add_comm, BitVec.sub_add_cancel]
  have offsetFit : (s.reg 1 - shaAddress linked).toNat < Crypto.RISCV64.image.size := by omega
  have loaded := Crypto.ARM64.Imported.caller_region_contains_offset (callerImage (shaAddress linked))
    (random_sha_fits linked) _ offsetFit
  change (callerImage (shaAddress linked)).Contains
    (shaAddress linked + BitVec.ofNat 64 (s.reg 1 - shaAddress linked).toNat) at loaded
  rw [atOffset] at loaded
  exact away ⟨⟨shaAddress linked, Crypto.RISCV64.image.size⟩, by simp [codeLoans], loaded⟩

end Discv5.ChallengeNew.RISCV64
