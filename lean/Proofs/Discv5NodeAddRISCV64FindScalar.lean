import Proofs.Discv5NodeFindRISCV64Fetch
import Proofs.Discv5NodeAddRISCV64ComparePeer
import Proofs.Discv5NodeAddRISCV64FindEntry

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement Access observe)
open Discv5.SetEndpoint.RISCV64 (JumpAligned aligned_add decodeGPR decodeGPR_put_pc regNumber)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def stackDeltaAt (first last : Address) (e : Access) : Address :=
  if e.pc = first then -112#64 else if e.pc = last then 112#64 else 0#64

def findDelta (base : Address) : Access → Address :=
  stackDeltaAt (childPC base .find) (childPC base .find + 114#64)

private def findRegister (s : Machine) : regidx → Address
  | .Regidx 2 => (s.regs.get? .x2).getD 0
  | .Regidx 18 => (s.regs.get? .x18).getD 0
  | .Regidx 26 => (s.regs.get? .x26).getD 0
  | _ => 0

private theorem find_site_scalar {site : Site} (member : site ∈ Discv5.NodeFind.RISCV64.sites) :
    Discv5.NodeFind.RISCV64.execute site.instr = executeScalar site.scalar := by
  simp only [Discv5.NodeFind.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem find_shape {site : Site} (member : site ∈ Discv5.NodeFind.RISCV64.sites) :
    ScalarSupported site.scalar ∧ (branchOffset site.scalar).toNat % 2 = 0 ∧ site.offset % 2 = 0 ∧
    ((∃ imm, site.scalar = .ITYPE (imm,.Regidx 2,.Regidx 2,.ADDI)) ∨
      ∀ dst, scalarDestination site.scalar = some dst → regNumber dst ≠ 2) ∧
    (stackMotion site.scalar).getD 0 = (if site.offset = 0 then -112#64 else if site.offset = 114 then 112#64 else 0#64) := by
  simp only [Discv5.NodeFind.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide,by decide,by decide,?_,rfl⟩ <;>
    first | exact .inl ⟨_,rfl⟩ | exact .inr (by decide +kernel)

private theorem find_address {site : Site} (member : site ∈ Discv5.NodeFind.RISCV64.sites)
    (s : Machine) :
    Discv5.NodeFind.RISCV64.effectiveAddress s site = addressFrom (findRegister s) site.scalar := by
  simp only [Discv5.NodeFind.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem find_known {site : Site} (member : site ∈ Discv5.NodeFind.RISCV64.sites)
    {s : Machine} {next : Address} {src : regidx} (which : dataBase site.scalar = some src)
    {v : Address} (known : decodeGPR (put s .nextPC next) src = some v) :
    findRegister s src = v := by
  simp only [Discv5.NodeFind.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
  all_goals
    have eq := Option.some.inj which
    subst src
    rw [decodeGPR_put_pc] at known
    exact congrArg (fun h : Option Address => h.getD 0) known

private def findFetchSite (site : Site) : Discv5.LoadBE.RISCV64.Site :=
  ⟨site.offset,(match site.encoding with | .compressed h => .compressed h | .base w => .base w),site.instr,site.scalar⟩

private theorem find_fetch_geometry {site : Site} (member : site ∈ Discv5.NodeFind.RISCV64.sites) :
    ValidSite (Discv5.NodeFind.RISCV64.image.map UInt8.toBitVec) 120 (findFetchSite site) := by
  simp only [Discv5.NodeFind.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold ValidSite findFetchSite; dsimp [Discv5.Bucket.RISCV64.storeSite,Discv5.Bucket.RISCV64.loadSite,Discv5.NodeFind.RISCV64.moveSite]; decide +kernel)

private theorem find_alignment {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (childPC base .find).toNat % 4 = 0 := by
  have below := entry.codeBelow
  have align := entry.alignment
  change (base - 784#64).toNat % 4 = 0
  rw [BitVec.toNat_sub_of_le (show (784#64 : Address) ≤ base by change 784 ≤ base.toNat; omega)]
  change (base.toNat - 784) % 4 = 0
  omega

theorem find_scalar_step {p : Placement} {initial s t : Machine} {base sp : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr)
    (frame : Frame p initial s) {site : Site} (member : site ∈ Discv5.NodeFind.RISCV64.sites)
    (pc : s.regs.get? .PC = some (childPC base .find + BitVec.ofNat 64 site.offset))
    (internal : s.regs.get? .PC ≠ some (resumePC base 76))
    (retired : (Discv5.NodeFind.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (atSP : s.regs.get? .x2 = some sp)
    (grant : EventGranted p initial base (findAccess (Discv5.NodeFind.RISCV64.observed s
      (childPC base .find + BitVec.ofNat 64 site.offset) site)))
    (wordAligned : WordEventAligned (findAccess (Discv5.NodeFind.RISCV64.observed s
      (childPC base .find + BitVec.ofNat 64 site.offset) site))) :
    let event := findAccess (Discv5.NodeFind.RISCV64.observed s (childPC base .find + BitVec.ofNat 64 site.offset) site)
    Frame p initial t ∧ t.regs.get? .x2 = some (sp + findDelta base event) ∧
      (∀ peer byte, PeerOutside p initial base peer →
        NativeStep base (patch s peer byte) event (patch t peer byte)) := by
  let addr := childPC base .find + BitVec.ofNat 64 site.offset
  let event := findAccess (Discv5.NodeFind.RISCV64.observed s addr site)
  change Frame p initial t ∧ t.regs.get? .x2 = some (sp + findDelta base event) ∧ _
  obtain ⟨supported,imm,even,shape,motion⟩ := find_shape member
  have aligned := find_alignment entry
  have pcEven : addr.toNat % 2 = 0 := aligned_add (by decide) (by omega) (by
    rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    exact even)
  have jump := jump_aligned addr _ pcEven imm
  have loans := observed_loans (s := put s .nextPC (addr + BitVec.ofNat 64 site.encoding.width)) (site := site) (readRegister := findRegister s)
    (fun _ => find_address member s) (fun _ piece _ known => find_known member piece known)
    grant wordAligned jump
  have run := check_scalar_retirement entry frame pc supported loans
    (by simpa only [retireScalar,Discv5.NodeFind.RISCV64.retireDecoded,find_site_scalar member] using retired)
  have bounds := Discv5.NodeFind.RISCV64.geometry member
  have length : Discv5.NodeFind.RISCV64.image.length = 118 := by decide +kernel
  have inside : site.offset < 120 := by omega
  have delta : (stackMotion site.scalar).getD 0 = findDelta base event := by
    rw [motion]
    change _ = stackDeltaAt (childPC base .find) (childPC base .find + 114#64)
      (findAccess (Discv5.NodeFind.RISCV64.observed s addr site))
    unfold stackDeltaAt
    change _ = (if addr = childPC base .find then -112#64 else if addr = childPC base .find + 114#64 then 112#64 else 0#64)
    have index : (BitVec.ofNat 64 site.offset).toNat = site.offset := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have atStart : addr = childPC base .find ↔ site.offset = 0 := by
      unfold addr
      conv => lhs; rhs; rw [← BitVec.add_zero (childPC base .find)]
      rw [BitVec.add_right_inj]
      constructor
      · intro h; simpa only [index] using congrArg BitVec.toNat h
      · intro h; rw [h]
    have atEnd : addr = childPC base .find + 114#64 ↔ site.offset = 114 := by
      unfold addr
      rw [BitVec.add_right_inj]
      constructor
      · intro h; simpa only [index] using congrArg BitVec.toNat h
      · intro h; rw [h]
    simp only [atStart,atEnd]
  refine ⟨run.1,?_,?_⟩
  · have post := run.2.1 shape sp atSP
    unfold stackValue at post
    rwa [delta] at post
  · intro peer byte outside
    have insideLink : addr ≠ resumePC base 76 := fun eq => internal (eq ▸ pc)
    have fetched := linked_fetch_patch entry frame outside byte (childCode base .find)
      (by simp [codeRegions]) aligned (entry.childLoaded .find)
      (by unfold childCode Discv5.NodeFind.RISCV64.callerCode; dsimp only; decide +kernel) (find_fetch_geometry member) pc
    have profile := entry.platform.profile _ (patch_stable frame.1 outside.1 byte).1
    have sameFetch : (findFetchSite site).encoding.fetchResult = site.encoding.fetchResult := by
      cases h : site.encoding <;> simp [findFetchSite,h] <;> rfl
    rw [sameFetch] at fetched
    have decode := Discv5.NodeFind.RISCV64.decoded (patch s peer byte) profile.1 profile.2 member
    have after : (Discv5.NodeFind.RISCV64.retireDecoded site.encoding.width site.instr).run (patch s peer byte) =
        .ok true (patch t peer byte) := by
      simpa only [retireScalar,Discv5.NodeFind.RISCV64.retireDecoded,find_site_scalar member] using run.2.2 peer byte outside
    have own : (childCode base .find).Contains addr :=
      offset_in_region (entry.textValid (childCode base .find) (by simp [codeRegions])) inside
    have stableObservation : Discv5.NodeFind.RISCV64.observed (patch s peer byte) addr site =
        Discv5.NodeFind.RISCV64.observed s addr site := by
      unfold Discv5.NodeFind.RISCV64.observed
      rw [find_address member,find_address member]
      rfl
    have pcPatch : (patch s peer byte).regs.get? .PC = some addr := pc
    have raw := Discv5.NodeFind.RISCV64.Replay.caller site member pcPatch insideLink fetched decode after (.done _)
    have actual := NativeStep.find raw (by rw [stableObservation]; exact own)
    rwa [stableObservation] at actual

end Discv5.NodeAdd.RISCV64
