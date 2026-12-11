import Proofs.Discv5NodeAddRISCV64FindScalar
import Proofs.Discv5IPFitsRISCV64Replay

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement Access observe)
open Discv5.SetEndpoint.RISCV64 (JumpAligned aligned_add decodeGPR decodeGPR_put_pc regNumber)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def fitsDelta (base : Address) : Access → Address :=
  stackDeltaAt (childPC base .fits) (childPC base .fits + 306#64)

theorem fits_shape {site : Site} (member : site ∈ Discv5.IPFits.RISCV64.sites) :
    ScalarSupported site.scalar ∧ (branchOffset site.scalar).toNat % 2 = 0 ∧ site.offset % 2 = 0 ∧
    ((∃ imm, site.scalar = .ITYPE (imm,.Regidx 2,.Regidx 2,.ADDI)) ∨
      ∀ dst, scalarDestination site.scalar = some dst → regNumber dst ≠ 2) ∧
    (stackMotion site.scalar).getD 0 = (if site.offset = 0 then -112#64 else if site.offset = 306 then 112#64 else 0#64) := by
  simp only [Discv5.IPFits.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide,by decide,by decide,?_,rfl⟩ <;>
    first | exact .inl ⟨_,rfl⟩ | exact .inr (by decide +kernel)

theorem fits_address {site : Site} (member : site ∈ Discv5.IPFits.RISCV64.sites)
    (s : Machine) :
    Discv5.IPFits.RISCV64.effectiveAddress s site = addressFrom (Discv5.IPFits.RISCV64.datum s) site.scalar := by
  simp only [Discv5.IPFits.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fits_known {site : Site} (member : site ∈ Discv5.IPFits.RISCV64.sites)
    {s : Machine} {next : Address} {src : regidx} (which : dataBase site.scalar = some src)
    {v : Address} (known : decodeGPR (put s .nextPC next) src = some v) :
    Discv5.IPFits.RISCV64.datum s src = v := by
  simp only [Discv5.IPFits.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
  all_goals
    have eq := Option.some.inj which
    subst src
    rw [decodeGPR_put_pc] at known
    exact congrArg (fun h : Option Address => h.getD 0) known

private def fitsFetchSite (site : Site) : Discv5.LoadBE.RISCV64.Site :=
  ⟨site.offset,(match site.encoding with | .compressed h => .compressed h | .base w => .base w),site.instr,site.scalar⟩

private theorem fits_fetch_geometry {site : Site} (member : site ∈ Discv5.IPFits.RISCV64.sites) :
    ValidSite (Discv5.IPFits.Image.riscv64.map UInt8.toBitVec) 320 (fitsFetchSite site) := by
  simp only [Discv5.IPFits.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold ValidSite fitsFetchSite; decide +kernel)

theorem fits_alignment {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (childPC base .fits).toNat % 4 = 0 := by
  have below := entry.codeBelow
  have align := entry.alignment
  change (base - 320#64).toNat % 4 = 0
  rw [BitVec.toNat_sub_of_le (show (320#64 : Address) ≤ base by change 320 ≤ base.toNat; omega)]
  change (base.toNat - 320) % 4 = 0
  omega

theorem fits_event_delta {site : Site} (member : site ∈ Discv5.IPFits.RISCV64.sites)
    (s : Machine) (base : Address) :
    fitsDelta base (Discv5.IPFits.RISCV64.observed s (childPC base .fits + BitVec.ofNat 64 site.offset) site) =
      (if site.offset = 0 then -112#64 else if site.offset = 306 then 112#64 else 0#64) := by
  let addr := childPC base .fits + BitVec.ofNat 64 site.offset
  have bounds := Discv5.IPFits.RISCV64.geometry member
  unfold fitsDelta
  change (if addr = childPC base .fits then -112#64 else if addr = childPC base .fits + 306#64 then 112#64 else 0#64) = _

  have index : (BitVec.ofNat 64 site.offset).toNat = site.offset := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have atStart : addr = childPC base .fits ↔ site.offset = 0 := by
    unfold addr
    conv => lhs; rhs; rw [← BitVec.add_zero (childPC base .fits)]
    rw [BitVec.add_right_inj]
    constructor
    · intro h; simpa only [index] using congrArg BitVec.toNat h
    · intro h; rw [h]
  have atEnd : addr = childPC base .fits + 306#64 ↔ site.offset = 306 := by
    unfold addr
    rw [BitVec.add_right_inj]
    constructor
    · intro h; simpa only [index] using congrArg BitVec.toNat h
    · intro h; rw [h]
  simp only [atStart,atEnd]

theorem fits_scalar_step {p : Placement} {initial s t : Machine} {base sp : Address} {offset : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr)
    (frame : Frame p initial s) {site : Site} (member : site ∈ Discv5.IPFits.RISCV64.sites)
    (pc : s.regs.get? .PC = some (childPC base .fits + BitVec.ofNat 64 site.offset))
    (actualCall : childAtOffset offset = some .fits)
    (internal : s.regs.get? .PC ≠ some (resumePC base offset))
    (retired : (Discv5.IPFits.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (atSP : s.regs.get? .x2 = some sp)
    (grant : EventGranted p initial base (Discv5.IPFits.RISCV64.observed s
      (childPC base .fits + BitVec.ofNat 64 site.offset) site))
    (alignedEvent : WordEventAligned (Discv5.IPFits.RISCV64.observed s
      (childPC base .fits + BitVec.ofNat 64 site.offset) site)) :
    let event := Discv5.IPFits.RISCV64.observed s (childPC base .fits + BitVec.ofNat 64 site.offset) site
    Frame p initial t ∧ t.regs.get? .x2 = some (sp + fitsDelta base event) ∧
      (∀ peer byte, PeerOutside p initial base peer →
        NativeStep base (patch s peer byte) event (patch t peer byte)) := by
  let addr := childPC base .fits + BitVec.ofNat 64 site.offset
  let event := Discv5.IPFits.RISCV64.observed s addr site
  change Frame p initial t ∧ t.regs.get? .x2 = some (sp + fitsDelta base event) ∧ _
  obtain ⟨supported,imm,even,shape,motion⟩ := fits_shape member
  have aligned := fits_alignment entry
  have pcEven : addr.toNat % 2 = 0 := aligned_add (by decide) (by omega) (by
    rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    exact even)
  have jump := jump_aligned addr _ pcEven imm
  have loans := observed_loans (s := put s .nextPC (addr + BitVec.ofNat 64 site.encoding.width)) (site := site) (readRegister := Discv5.IPFits.RISCV64.datum s)
    (fun _ => fits_address member s) (fun _ piece _ known => fits_known member piece known)
    grant alignedEvent jump
  have run := check_scalar_retirement entry frame pc supported loans
    (by simpa only [retireScalar,Discv5.IPFits.RISCV64.retireDecoded,Discv5.IPFits.RISCV64.scalar_of_site member] using retired)
  have delta : (stackMotion site.scalar).getD 0 = fitsDelta base event :=
    motion.trans (fits_event_delta member s base).symm
  refine ⟨run.1,?_,?_⟩
  · have post := run.2.1 shape sp atSP
    unfold stackValue at post
    rwa [delta] at post
  · intro peer byte outside
    have insideLink : addr ≠ resumePC base offset := fun eq => internal (eq ▸ pc)
    have fetched := linked_fetch_patch entry frame outside byte (childCode base .fits)
      (by simp [codeRegions]) aligned (entry.childLoaded .fits)
      (by unfold childCode Discv5.IPFits.RISCV64.callerCode; dsimp only; decide +kernel) (fits_fetch_geometry member) pc
    have profile := entry.platform.profile _ (patch_stable frame.1 outside.1 byte).1
    have sameFetch : (fitsFetchSite site).encoding.fetchResult = site.encoding.fetchResult := by
      cases h : site.encoding <;> simp [fitsFetchSite,h] <;> rfl
    rw [sameFetch] at fetched
    have decode := Discv5.IPFits.RISCV64.decoded (patch s peer byte) profile.1 profile.2 member
    have after : (Discv5.IPFits.RISCV64.retireDecoded site.encoding.width site.instr).run (patch s peer byte) =
        .ok true (patch t peer byte) := by
      simpa only [retireScalar,Discv5.IPFits.RISCV64.retireDecoded,Discv5.IPFits.RISCV64.scalar_of_site member] using run.2.2 peer byte outside
    have stableObservation : Discv5.IPFits.RISCV64.observed (patch s peer byte) addr site =
        Discv5.IPFits.RISCV64.observed s addr site := by
      unfold Discv5.IPFits.RISCV64.observed
      rw [fits_address member,fits_address member]
      rfl
    have pcPatch : (patch s peer byte).regs.get? .PC = some addr := pc
    have raw := Discv5.IPFits.RISCV64.BodyReplay.next site member pcPatch insideLink fetched decode after (.done _)
    have actual := NativeStep.fits actualCall raw
    rwa [stableObservation] at actual

end Discv5.NodeAdd.RISCV64
