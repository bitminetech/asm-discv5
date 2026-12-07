import Proofs.Discv5IPFitsARM64Loans
import Proofs.Discv5IPFitsARM64PrefixCall

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read32_agrees savedBytes saved_length)
open Discv5.Copy.ARM64 (writeBytes_allPerm)

theorem lan_base_nat {s : State} (entry : Entry s) :
    (lanTarget s.pc).toNat = s.pc.toNat - 304 := by
  exact BitVec.toNat_sub_of_le entry.codeBelow

theorem prefix_base_nat {s : State} (entry : Entry s) :
    (prefixTarget s.pc).toNat = s.pc.toNat - 80 := by
  apply BitVec.toNat_sub_of_le
  change 80 ≤ s.pc.toNat
  have below := entry.codeBelow
  omega

theorem lan_code_valid {s : State} (entry : Entry s) : (lanCode s).Valid := by
  change (lanTarget s.pc).toNat + 212 ≤ 2^64
  rw [lan_base_nat entry]
  have lower := entry.codeBelow
  have upper := s.pc.isLt
  omega

theorem prefix_code_valid {s : State} (entry : Entry s) : (prefixCode s).Valid := by
  change (prefixTarget s.pc).toNat + 80 ≤ 2^64
  rw [prefix_base_nat entry]
  have upper := s.pc.isLt
  omega

theorem after_spill_word {s : State} (entry : Entry s) {region : Region}
    (valid : region.Valid) (apart : region.Disjoint (stack s))
    {off : Nat} (fits : off + 4 ≤ region.size) :
    let p := region.base + BitVec.ofNat 64 off
    (spilled s).canExec p 4 = s.mem.canExec p 4 ∧
      (spilled s).read32 p = s.mem.read32 p := by
  refine ⟨?_, read32_agrees (loan_footprint entry valid apart fits)⟩
  unfold spilled Memory.canExec
  rw [writeBytes_allPerm]

theorem lan_image_spill {s : State} (entry : Entry s) :
    IPLAN.ARM64.ImageLoaded (lanTarget s.pc) (spilled s) := by
  intro i
  obtain ⟨alignment, grant, value⟩ := entry.lanImage i
  have fits : 4 * i.val + 4 ≤ (lanCode s).size := by
    have bound := i.isLt
    change 4 * i.val + 4 ≤ 212
    omega
  have same := after_spill_word entry (lan_code_valid entry)
    (entry.separateFrame (lanCode s) (by simp)) fits
  exact ⟨alignment, same.1.trans grant, same.2.trans value⟩

theorem prefix_image_spill {s : State} (entry : Entry s) :
    Discv5.Model.PrefixEqual.ARM64.ImageLoaded (prefixTarget s.pc) (spilled s) := by
  intro i hi
  obtain ⟨alignment, grant, value⟩ := entry.prefixImage i hi
  have fits : 4 * i + 4 ≤ (prefixCode s).size := by
    change i < 20 at hi
    change 4 * i + 4 ≤ 80
    omega
  have same := after_spill_word entry (prefix_code_valid entry)
    (entry.separateFrame (prefixCode s) (by simp)) fits
  exact ⟨alignment, same.1.trans grant, same.2.trans value⟩

theorem resume_grant {initial s : State} (entry : Entry initial)
    (site : CallSite) (cursor : Cursor initial site.site s) :
    let resumed := sitePC initial.pc site.resume
    resumed.toNat % 4 = 0 ∧ (enterCall initial s site).mem.canExec resumed 4 = true := by
  have load : ImageLoaded initial.pc (enterCall initial s site).mem := by
    change ImageLoaded initial.pc s.mem
    rw [cursor.mem]
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  exact ⟨(load site.resume).1, (load site.resume).2.1⟩

theorem resume_nat {s : State} (entry : Entry s) (site : CallSite) :
    (sitePC s.pc site.resume).toNat = s.pc.toNat + 4 * site.resume.val := by
  have bound := entry.callerValid
  change s.pc.toNat + 292 ≤ 2^64 at bound
  have inside := site.resume.isLt
  unfold sitePC
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * site.resume.val < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem resume_outside_lan {s : State} (entry : Entry s) (site : CallSite) :
    ¬(lanCode s).Contains (sitePC s.pc site.resume) := by
  intro hit
  have upper : (sitePC s.pc site.resume).toNat < (lanTarget s.pc).toNat + 212 := hit.2
  rw [resume_nat entry, lan_base_nat entry] at upper
  have lower := entry.codeBelow
  omega

theorem resume_outside_prefix {s : State} (entry : Entry s) (site : CallSite) (i : Fin 20) :
    sitePC s.pc site.resume ≠ prefixTarget s.pc + BitVec.ofNat 64 (4 * i.val) := by
  intro same
  have bound := s.pc.isLt
  have valid := i.isLt
  have lower := entry.codeBelow
  have numeric := congrArg BitVec.toNat same
  rw [resume_nat entry, BitVec.toNat_add, BitVec.toNat_ofNat, prefix_base_nat entry,
    Nat.mod_eq_of_lt (by omega : 4 * i.val < 2^64), Nat.mod_eq_of_lt (by omega)] at numeric
  omega

end Discv5.IPFits.ARM64
