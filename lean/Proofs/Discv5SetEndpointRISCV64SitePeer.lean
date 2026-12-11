import Proofs.Discv5SetEndpointRISCV64ScalarPeer
import Proofs.Discv5SetEndpointRISCV64FetchPeer
import Proofs.Discv5SetEndpointRISCV64Children
import Proofs.Discv5EntrySetRISCV64Execute

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.StoreBE.RISCV64 (patchRAM)
set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000

private def dataBase : instruction → Option regidx
  | .LOAD (_,src,_,_,_) | .STORE (_,_,src,_) => some src
  | _ => none

def wordBase : instruction → Option regidx
  | .LOAD (_,src,_,_,8) | .STORE (_,_,src,8) => some src
  | _ => none

private def wordOffset : instruction → Address
  | .LOAD (imm,_,_,_,8) | .STORE (imm,_,_,8) => imm.signExtend 64
  | _ => 0

private def branchOffset : instruction → Address
  | .BTYPE (imm,_,_,_) => imm.signExtend 64
  | .JAL (imm,_) => imm.signExtend 64
  | _ => 0

private def callerBases : List Nat := [2,18]
private def entryBases : List Nat := [2,6,9,24,30,31]

private def SiteChecked (bases : List Nat) (site : Site) : Prop :=
  ScalarSupported site.scalar ∧
    (match dataBase site.scalar with | none => True | some src => bases.contains (regNumber src) = true) ∧
    (wordOffset site.scalar).toNat % 8 = 0 ∧ (branchOffset site.scalar).toNat % 2 = 0 ∧ site.offset % 2 = 0

private instance (src : regidx) : Decidable (allowedDst src) := by unfold allowedDst; infer_instance
private instance (op : instruction) : Decidable (ScalarSupported op) := by
  cases op <;> try (exact isFalse id)
  case ITYPE args =>
    rcases args with ⟨imm,src,dst,op⟩
    cases op <;> first | exact isFalse id | exact (inferInstance : Decidable (allowedDst dst))
  case UTYPE args =>
    rcases args with ⟨imm,dst,op⟩
    cases op <;> first | exact isFalse id | exact (inferInstance : Decidable (allowedDst dst))
  case RTYPE args =>
    rcases args with ⟨b,a,dst,op⟩
    cases op <;> first
      | exact (inferInstance : Decidable (allowedDst dst ∧ True))
      | exact (inferInstance : Decidable (allowedDst dst ∧ False))
  case MUL args => exact (inferInstance : Decidable (allowedDst args.2.2.1))
  case JAL args => exact (inferInstance : Decidable (allowedDst args.2))
  case JALR args => exact (inferInstance : Decidable (allowedDst args.2.2))
  case BTYPE => exact isTrue trivial
  case LOAD args => exact (inferInstance : Decidable (allowedDst args.2.2.1 ∧
    ((args.2.2.2.1 = false ∧ args.2.2.2.2 = 8) ∨ (args.2.2.2.1 = true ∧ args.2.2.2.2 = 1))))
  case STORE args => exact (inferInstance : Decidable (args.2.2.2 = 8 ∨ args.2.2.2 = 1))

private instance (bases : List Nat) (site : Site) : Decidable (SiteChecked bases site) := by
  unfold SiteChecked
  cases dataBase site.scalar <;> infer_instance

private theorem caller_sites_checked (i : SiteIndex) : SiteChecked callerBases (siteAt i) :=
  (by decide +kernel : ∀ j : SiteIndex, SiteChecked callerBases (siteAt j)) i

private theorem entry_sites_checked (i : Discv5.EntrySet.RISCV64.SiteIndex) :
    SiteChecked entryBases (Discv5.EntrySet.RISCV64.siteAt i) :=
  (by decide +kernel : ∀ j : Discv5.EntrySet.RISCV64.SiteIndex,
    SiteChecked entryBases (Discv5.EntrySet.RISCV64.siteAt j)) i

private theorem caller_base_matches {s : Machine} {src : regidx} {v : Address}
    (member : callerBases.contains (regNumber src) = true) (known : decodeGPR s src = some v) :
    baseRegister s src = v := by
  cases src with
  | Regidx n =>
    have localCases : n = 2 ∨ n = 18 := by
      simp [callerBases,regNumber] at member
      rcases member with h | h <;> first | (left; exact BitVec.eq_of_toNat_eq h) | (right; left; exact BitVec.eq_of_toNat_eq h) | (right; right; left; exact BitVec.eq_of_toNat_eq h) | (right; right; right; left; exact BitVec.eq_of_toNat_eq h) | (right; right; right; right; left; exact BitVec.eq_of_toNat_eq h) | (right; right; right; right; right; exact BitVec.eq_of_toNat_eq h) | (right; exact BitVec.eq_of_toNat_eq h)
    rcases localCases with rfl | rfl <;>
      simpa [baseRegister,decodeGPR,regNumber,numberedReg,known] using congrArg (fun q : Option Address => q.getD 0) known

private theorem entry_base_matches {s : Machine} {src : regidx} {v : Address}
    (member : entryBases.contains (regNumber src) = true) (known : decodeGPR s src = some v) :
    Discv5.EntrySet.RISCV64.baseRegister s src = v := by
  cases src with
  | Regidx n =>
    have localCases : n = 2 ∨ n = 6 ∨ n = 9 ∨ n = 24 ∨ n = 30 ∨ n = 31 := by
      simp [entryBases,regNumber] at member
      rcases member with h | h | h | h | h | h <;> first | (left; exact BitVec.eq_of_toNat_eq h) | (right; left; exact BitVec.eq_of_toNat_eq h) | (right; right; left; exact BitVec.eq_of_toNat_eq h) | (right; right; right; left; exact BitVec.eq_of_toNat_eq h) | (right; right; right; right; left; exact BitVec.eq_of_toNat_eq h) | (right; right; right; right; right; exact BitVec.eq_of_toNat_eq h) | (right; exact BitVec.eq_of_toNat_eq h)
    rcases localCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa [Discv5.EntrySet.RISCV64.baseRegister,decodeGPR,regNumber,numberedReg,known] using
        congrArg (fun q : Option Address => q.getD 0) known

private def addressBy (reg : regidx → Address) : instruction → Option (Address × Nat)
  | .LOAD (imm,src,_,_,width) | .STORE (imm,_,src,width) => some (reg src + imm.signExtend 64,width.toNat)
  | _ => none

private theorem scalar_read_address {s : Machine} {op : instruction} {observed : regidx → Address}
    (sameBase : ∀ src, dataBase op = some src → ∀ v, decodeGPR s src = some v → observed src = v)
    {a : Address} {n : Nat} (seen : ScalarRead s op = some (a,n)) :
    addressBy observed op = some (a,n) := by
  cases op <;> try contradiction
  case LOAD args =>
    rcases args with ⟨imm,src,dst,sign,width⟩
    cases known : decodeGPR s src with
    | none => simp [ScalarRead,known] at seen
    | some v =>
      simpa [addressBy,sameBase src rfl v known] using (show some (v + imm.signExtend 64,width.toNat) = some (a,n) by
        simpa [ScalarRead,known] using seen)

private theorem scalar_write_address {s : Machine} {op : instruction} {observed : regidx → Address}
    (sameBase : ∀ src, dataBase op = some src → ∀ v, decodeGPR s src = some v → observed src = v)
    {a : Address} {n : Nat} (seen : ScalarWrite s op = some (a,n)) :
    addressBy observed op = some (a,n) := by
  cases op <;> try contradiction
  case STORE args =>
    rcases args with ⟨imm,src,dst,width⟩
    cases known : decodeGPR s dst with
    | none => simp [ScalarWrite,known] at seen
    | some v =>
      simpa [addressBy,sameBase dst rfl v known] using (show some (v + imm.signExtend 64,width.toNat) = some (a,n) by
        simpa [ScalarWrite,known] using seen)

theorem aligned_add {a b : Address} {k : Nat} (multiple : 2^64 % k = 0)
    (left : a.toNat % k = 0) (right : b.toNat % k = 0) : (a + b).toNat % k = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero multiple), Nat.add_mod, left, right]
  simp

private theorem branches_aligned (op : instruction) (pc : Address)
    (even : pc.toNat % 2 = 0) (offset : (branchOffset op).toNat % 2 = 0) :
    JumpAligned pc op := by
  cases op <;> try trivial
  case JAL args =>
    rcases args with ⟨imm,dst⟩
    exact halfword_aligned_of_toNat _ (aligned_add (by decide) even offset)
  case BTYPE args =>
    rcases args with ⟨imm,a,b,cmp⟩
    exact halfword_aligned_of_toNat _ (aligned_add (by decide) even offset)

def WordEventAligned (event : Event) : Prop :=
  (∀ a, eventRead event = some (a,8) → a.toNat % 8 = 0) ∧
  (∀ a, eventWrite event = some (a,8) → a.toNat % 8 = 0)

private theorem caller_scalar_grants {p : Placement} {initial s : Machine} {base : Address} {i : SiteIndex}
    (entry : Entry p initial base)
    (aligned : WordEventAligned (.caller (observe s (sitePC base i) (siteAt i))))
    (event : EventGranted p initial base (.caller (observe s (sitePC base i) (siteAt i)))) :
    ScalarGrants p initial s base (sitePC base i) (siteAt i).scalar := by
  obtain ⟨support,known,offset,jump,even⟩ := caller_sites_checked i
  have evenPC : (sitePC base i).toNat % 2 = 0 := aligned_add (by decide)
    (by have al := entry.alignment; omega) (by
      rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
      exact even)
  have bases (src : regidx) (which : dataBase (siteAt i).scalar = some src) (v : Address)
      (value : decodeGPR s src = some v) : baseRegister s src = v := by
    rw [which] at known
    exact caller_base_matches known value
  refine ⟨?_,?_,?_,?_,branches_aligned _ _ evenPC jump⟩
  · intro a n seen j fit
    have address := scalar_read_address (observed := baseRegister s) bases seen
    apply (event.2.1 a n _ j fit).1
    unfold observe
    revert seen address
    cases (siteAt i).scalar <;> try (intro h; contradiction)
    case LOAD args => rcases args with ⟨imm,src,dst,sign,width⟩; exact fun _ h => h
  · intro a n seen j fit
    have address := scalar_write_address (observed := baseRegister s) bases seen
    apply (event.2.2 a n _ j fit).1
    unfold observe
    revert seen address
    cases (siteAt i).scalar <;> try (intro h; contradiction)
    case STORE args => rcases args with ⟨imm,src,dst,width⟩; exact fun _ h => h

  · intro a seen
    have address := scalar_read_address (observed := baseRegister s) bases seen
    apply aligned.1 a
    change (observe s (sitePC base i) (siteAt i)).read = _
    unfold observe
    revert seen address
    cases (siteAt i).scalar <;> try (intro h; contradiction)
    case LOAD args => rcases args with ⟨imm,src,dst,sign,width⟩; exact fun _ h => h
  · intro a seen
    have address := scalar_write_address (observed := baseRegister s) bases seen
    apply aligned.2 a
    change (observe s (sitePC base i) (siteAt i)).write = _
    unfold observe
    revert seen address
    cases (siteAt i).scalar <;> try (intro h; contradiction)
    case STORE args => rcases args with ⟨imm,src,dst,width⟩; exact fun _ h => h

private theorem entry_scalar_grants {p : Placement} {initial s : Machine} {base : Address}
    {i : Discv5.EntrySet.RISCV64.SiteIndex}
    (entry : Entry p initial base)
    (aligned : WordEventAligned (.entrySet (Discv5.EntrySet.RISCV64.observe s
      (Discv5.EntrySet.RISCV64.sitePC (entrySetPC base) i) (Discv5.EntrySet.RISCV64.siteAt i))))
    (event : EventGranted p initial base (.entrySet (Discv5.EntrySet.RISCV64.observe s
      (Discv5.EntrySet.RISCV64.sitePC (entrySetPC base) i) (Discv5.EntrySet.RISCV64.siteAt i)))) :
    ScalarGrants p initial s base (Discv5.EntrySet.RISCV64.sitePC (entrySetPC base) i)
      (Discv5.EntrySet.RISCV64.siteAt i).scalar := by
  obtain ⟨support,known,offset,jump,even⟩ := entry_sites_checked i
  have baseEven : (entrySetPC base).toNat % 2 = 0 := by
    rw [entry_pc_nat entry]
    have al := entry.alignment
    have enough := entry.below
    omega
  have evenPC : (Discv5.EntrySet.RISCV64.sitePC (entrySetPC base) i).toNat % 2 = 0 :=
    aligned_add (by decide) baseEven (by
      rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
      exact even)
  have bases (src : regidx) (which : dataBase (Discv5.EntrySet.RISCV64.siteAt i).scalar = some src) (v : Address)
      (value : decodeGPR s src = some v) : Discv5.EntrySet.RISCV64.baseRegister s src = v := by
    rw [which] at known
    exact entry_base_matches known value
  refine ⟨?_,?_,?_,?_,branches_aligned _ _ evenPC jump⟩
  · intro a n seen j fit
    have address := scalar_read_address (observed := Discv5.EntrySet.RISCV64.baseRegister s) bases seen
    apply (event.2.1 a n _ j fit).1
    unfold Discv5.EntrySet.RISCV64.observe
    revert seen address
    cases (Discv5.EntrySet.RISCV64.siteAt i).scalar <;> try (intro h; contradiction)
    case LOAD args => rcases args with ⟨imm,src,dst,sign,width⟩; exact fun _ h => h
  · intro a n seen j fit
    have address := scalar_write_address (observed := Discv5.EntrySet.RISCV64.baseRegister s) bases seen
    apply (event.2.2 a n _ j fit).1
    unfold Discv5.EntrySet.RISCV64.observe
    revert seen address
    cases (Discv5.EntrySet.RISCV64.siteAt i).scalar <;> try (intro h; contradiction)
    case STORE args => rcases args with ⟨imm,src,dst,width⟩; exact fun _ h => h

  · intro a seen
    have address := scalar_read_address (observed := Discv5.EntrySet.RISCV64.baseRegister s) bases seen
    apply aligned.1 a
    change (Discv5.EntrySet.RISCV64.observe s (Discv5.EntrySet.RISCV64.sitePC (entrySetPC base) i) (Discv5.EntrySet.RISCV64.siteAt i)).read = _
    unfold Discv5.EntrySet.RISCV64.observe
    revert seen address
    cases (Discv5.EntrySet.RISCV64.siteAt i).scalar <;> try (intro h; contradiction)
    case LOAD args => rcases args with ⟨imm,src,dst,sign,width⟩; exact fun _ h => h
  · intro a seen
    have address := scalar_write_address (observed := Discv5.EntrySet.RISCV64.baseRegister s) bases seen
    apply aligned.2 a
    change (Discv5.EntrySet.RISCV64.observe s (Discv5.EntrySet.RISCV64.sitePC (entrySetPC base) i) (Discv5.EntrySet.RISCV64.siteAt i)).write = _
    unfold Discv5.EntrySet.RISCV64.observe
    revert seen address
    cases (Discv5.EntrySet.RISCV64.siteAt i).scalar <;> try (intro h; contradiction)
    case STORE args => rcases args with ⟨imm,src,dst,width⟩; exact fun _ h => h

structure SiteResult (p : Placement) (initial s t : Machine) (base : Address) (site : Site) : Prop where
  frame : Frame p initial t
  patch : ∀ peer byte, PeerOutside p initial base peer →
    (retireDecoded site.encoding.width site.instr).run (patchRAM s peer byte) = .ok true (patchRAM t peer byte)
  registers : ∀ r, r ≠ .PC → r ≠ .nextPC →
    (∀ dst, scalarDst site.scalar = some dst → r ≠ numberedReg (regNumber dst)) →
    t.regs.get? r = s.regs.get? r

theorem retire_site_result {p : Placement} {initial s t : Machine} {base pc : Address}
    {site : Site} (entry : Entry p initial base) (frame : Frame p initial s)
    (atPC : s.regs.get? .PC = some pc) (supported : ScalarSupported site.scalar)
    (retire : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (expanded : execute site.instr = executeScalar site.scalar)
    (grants : ScalarGrants p initial s base pc site.scalar) : SiteResult p initial s t base site := by
  let fall := pc + BitVec.ofNat 64 site.encoding.width
  let before := put s .nextPC fall
  obtain ⟨after,next,executed,nextPC,rfl⟩ := execute_before_retire atPC retire
  rw [expanded] at executed
  have ok : ScalarResult p initial before after base site.scalar := by
    have localGrants : ScalarGrants p initial before base pc site.scalar := by
      refine ⟨?_,?_,?_,?_,grants.jumpAligned⟩
      · intro a n r; exact grants.read a n (by
          revert r; cases site.scalar <;> simp [ScalarRead,before,decodeGPR_put_pc])
      · intro a n r; exact grants.write a n (by
          revert r; cases site.scalar <;> simp [ScalarWrite,before,decodeGPR_put_pc])
      · intro a r; exact grants.readAligned a (by
          revert r; cases site.scalar <;> simp [ScalarRead,before,decodeGPR_put_pc])
      · intro a r; exact grants.writeAligned a (by
          revert r; cases site.scalar <;> simp [ScalarWrite,before,decodeGPR_put_pc])
    exact scalar_result entry (frame.put .nextPC fall rfl) site.scalar supported localGrants
      ((read_put_other _ _ _ _ (by decide)).trans atPC) (read_put _ _ _) executed
  refine ⟨ok.frame.put .PC next rfl,?_,?_⟩
  · intro peer byte outside
    have step := ok.patch peer byte outside
    change (executeScalar site.scalar).run (patchRAM (put s .nextPC fall) peer byte) = _ at step
    rw [←expanded,←put_patch] at step
    rw [←put_patch]
    exact retire_after_execute atPC step nextPC
  · intro r noPC noNext untouched
    rw [read_put_other _ _ _ _ noPC,ok.registers r noNext untouched,read_put_other _ _ _ _ noNext]

theorem caller_site_result {p : Placement} {initial s t : Machine} {base : Address} {i : SiteIndex}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (sitePC base i))
    (retire : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true t)
    (grant : EventGranted p initial base (.caller (observe s (sitePC base i) (siteAt i))))
    (aligned : WordEventAligned (.caller (observe s (sitePC base i) (siteAt i)))) :
    SiteResult p initial s t base (siteAt i) :=
  retire_site_result entry frame pc (caller_sites_checked i).1 retire (scalar_of_site (listed i))
    (caller_scalar_grants entry aligned grant)

theorem entry_site_expanded {site : Site} (member : site ∈ Discv5.EntrySet.RISCV64.sites) :
    execute site.instr = executeScalar site.scalar := by
  rw [entry_execute member,Discv5.EntrySet.RISCV64.scalar_of_site member]
  simp only [Discv5.EntrySet.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem entry_site_result {p : Placement} {initial s t : Machine} {base : Address}
    {i : Discv5.EntrySet.RISCV64.SiteIndex}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (Discv5.EntrySet.RISCV64.sitePC (entrySetPC base) i))
    (retire : (Discv5.EntrySet.RISCV64.retireDecoded (Discv5.EntrySet.RISCV64.siteAt i).encoding.width
      (Discv5.EntrySet.RISCV64.siteAt i).instr).run s = .ok true t)
    (grant : EventGranted p initial base (.entrySet (Discv5.EntrySet.RISCV64.observe s
      (Discv5.EntrySet.RISCV64.sitePC (entrySetPC base) i) (Discv5.EntrySet.RISCV64.siteAt i))))
    (aligned : WordEventAligned (.entrySet (Discv5.EntrySet.RISCV64.observe s
      (Discv5.EntrySet.RISCV64.sitePC (entrySetPC base) i) (Discv5.EntrySet.RISCV64.siteAt i)))) :
    SiteResult p initial s t base (Discv5.EntrySet.RISCV64.siteAt i) := by
  let site := Discv5.EntrySet.RISCV64.siteAt i
  have same : retireDecoded site.encoding.width site.instr = Discv5.EntrySet.RISCV64.retireDecoded site.encoding.width site.instr := by
    simp only [retireDecoded,Discv5.EntrySet.RISCV64.retireDecoded,site,
      entry_execute (Discv5.EntrySet.RISCV64.listed i)]
    rfl
  exact retire_site_result entry frame pc (entry_sites_checked i).1 (same ▸ retire) (entry_site_expanded (Discv5.EntrySet.RISCV64.listed i))
    (entry_scalar_grants entry aligned grant)

end Discv5.SetEndpoint.RISCV64
