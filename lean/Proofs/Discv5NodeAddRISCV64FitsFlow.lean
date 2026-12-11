import Proofs.Discv5NodeAddRISCV64FitsScalar

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.SetEndpoint.RISCV64 (regNumber decodeGPR aligned_add)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

/-- The alignment liveness map uses offsets in the linked IPFits image. A value is
tracked only while an aligned address or its source can still be used. -/
def fitsAlignedRegister (offset r : Nat) : Bool :=
  match r with
  | 0 | 2 => true
  | 9 => 30 < offset && offset ≤ 284
  | 10 => offset ≤ 28 || offset == 90 || offset == 208
  | 11 => offset ≤ 30
  | 17 => 40 < offset && offset ≤ 266
  | 20 => 136 < offset && offset ≤ 236
  | 25 => 36 < offset && offset ≤ 300
  | 26 => 28 < offset && offset ≤ 302
  | _ => false

/-- A linking jump has its fall-through address as the continuation. The two
stackless leaves return to that address. The actual return is checked separately. -/
def fitsSuccessors (site : Site) : List Nat :=
  let next := site.offset + site.encoding.width
  match site.scalar with
  | .BTYPE (imm,_,_,_) => [next, (BitVec.ofNat 64 site.offset + imm.signExtend 64).toNat]
  | .JALR _ => []
  | _ => [next]

def fitsRelativeDepth (offset : Nat) : Nat :=
  if offset == 0 || offset == 308 then 0 else 112

private def fitsWidthAligned (site : Site) : Bool :=
  match site.scalar with
  | .LOAD (imm,src,_,_,w) | .STORE (imm,_,src,w) =>
      if w.toNat = 8 then fitsAlignedRegister site.offset (regNumber src) && (imm.signExtend 64).toNat % 8 == 0 else true
  | _ => true

def fitsAssignedAlignment (site : Site) : Bool :=
  match site.scalar with
  | .ITYPE (imm,src,_,.ADDI) =>
      fitsAlignedRegister site.offset (regNumber src) && (imm.signExtend 64).toNat % 8 == 0
  | .RTYPE (rhs,lhs,_,.ADD) =>
      fitsAlignedRegister site.offset (regNumber lhs) && fitsAlignedRegister site.offset (regNumber rhs)
  | .UTYPE (_,_,.LUI) => true
  | .LOAD (8,.Regidx 26,.Regidx 25,false,8) => site.offset == 36
  | _ => false

def fitsOutputAlignment (site : Site) (r : Nat) : Bool :=
  match scalarDestination site.scalar with
  | some dst => if regNumber dst == r then fitsAssignedAlignment site else fitsAlignedRegister site.offset r
  | none => fitsAlignedRegister site.offset r

private def fitsAdjacent (site : Site) (next : Nat) : Bool :=
  next != 0 && next ≤ 308 &&
  decide (BitVec.ofNat 64 (fitsRelativeDepth site.offset) =
    BitVec.ofNat 64 (fitsRelativeDepth next) + (stackMotion site.scalar).getD 0) &&
  (List.range 32).all (fun r => !fitsAlignedRegister next r || fitsOutputAlignment site r)

private def fitsVerifiedSite (site : Site) : Bool :=
  fitsWidthAligned site && (fitsSuccessors site).all (fitsAdjacent site)

theorem fits_flow {site : Site} (mem : site ∈ Discv5.IPFits.RISCV64.sites) :
    fitsVerifiedSite site = true := by
  have all : Discv5.IPFits.RISCV64.sites.all fitsVerifiedSite = true := by decide +kernel
  exact List.all_eq_true.mp all site mem

theorem fits_successor_depth {site : Site} (mem : site ∈ Discv5.IPFits.RISCV64.sites)
    {off : Nat} (next : off ∈ fitsSuccessors site) :
    off ≠ 0 ∧ off ≤ 308 ∧ BitVec.ofNat 64 (fitsRelativeDepth site.offset) =
      BitVec.ofNat 64 (fitsRelativeDepth off) + (stackMotion site.scalar).getD 0 := by
  have siteChecks := (Bool.and_eq_true_iff.mp (fits_flow mem)).2
  have edge := List.all_eq_true.mp siteChecks off next
  simp only [fitsAdjacent, Bool.and_eq_true_iff, bne_iff_ne, decide_eq_true_eq] at edge
  exact ⟨edge.1.1.1,edge.1.1.2,edge.1.2⟩

theorem fits_successor_alignment {site : Site} (mem : site ∈ Discv5.IPFits.RISCV64.sites)
    {off r : Nat} (next : off ∈ fitsSuccessors site) (reg : r < 32)
    (wanted : fitsAlignedRegister off r = true) : fitsOutputAlignment site r = true := by
  have siteChecks := (Bool.and_eq_true_iff.mp (fits_flow mem)).2
  have edge := List.all_eq_true.mp siteChecks off next
  have regs := (Bool.and_eq_true_iff.mp edge).2
  have allowed := List.all_eq_true.mp regs r (List.mem_range.mpr reg)
  simpa only [wanted,Bool.not_true,Bool.false_or] using allowed

def FitsRegistersAligned (s : Machine) (off : Nat) : Prop :=
  ∀ r : regidx, fitsAlignedRegister off (regNumber r) = true →
    ((decodeGPR s r).getD 0).toNat % 8 = 0

private theorem fits_datum_known {site : Site} (mem : site ∈ Discv5.IPFits.RISCV64.sites)
    (s : Machine) {r : regidx} (addressReg : dataBase site.scalar = some r) :
    Discv5.IPFits.RISCV64.datum s r = (decodeGPR s r).getD 0 := by
  have registers : ∀ x ∈ Discv5.IPFits.RISCV64.sites,
      (dataBase x.scalar).all (fun r => [2,9,17,20,26].contains (regNumber r)) = true := by
    exact List.all_eq_true.mp (by decide +kernel)
  have allowed := registers site mem
  rw [addressReg] at allowed
  cases r with
  | Regidx n =>
    have h : n = 2 ∨ n = 9 ∨ n = 17 ∨ n = 20 ∨ n = 26 := by
      change ([2,9,17,20,26].contains n.toNat) = true at allowed
      have mem := List.contains_iff_mem.mp allowed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h | h | h | h <;>
        first | exact .inl (BitVec.eq_of_toNat_eq h) | exact .inr (.inl (BitVec.eq_of_toNat_eq h)) |
          exact .inr (.inr (.inl (BitVec.eq_of_toNat_eq h))) | exact .inr (.inr (.inr (.inl (BitVec.eq_of_toNat_eq h)))) |
          exact .inr (.inr (.inr (.inr (BitVec.eq_of_toNat_eq h))))
    rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem fits_local_alignment {site : Site} (mem : site ∈ Discv5.IPFits.RISCV64.sites)
    {s : Machine} (aligned : FitsRegistersAligned s site.offset) (pc : Address) :
    WordEventAligned (Discv5.IPFits.RISCV64.observed s pc site) := by
  have width : fitsWidthAligned site = true := (Bool.and_eq_true_iff.mp (fits_flow mem)).1
  have data := fits_address mem s
  have reads : ∀ imm src dst z w,
      site.scalar = .LOAD (imm,src,dst,z,w) → w.toNat = 8 →
      (Discv5.IPFits.RISCV64.effectiveAddress s site).toNat % 8 = 0 := by
    intro imm src dst z w eq wide
    have baseEq := fits_datum_known mem s (r := src) (by rw [eq]; rfl)
    have good : fitsAlignedRegister site.offset (regNumber src) = true ∧ (imm.signExtend 64).toNat % 8 = 0 := by
      simp only [fitsWidthAligned,eq,wide,if_true] at width
      exact ⟨(Bool.and_eq_true_iff.mp width).1,by simpa using (Bool.and_eq_true_iff.mp width).2⟩
    rw [data,eq]
    change ((Discv5.IPFits.RISCV64.datum s src) + imm.signExtend 64).toNat % 8 = 0
    rw [baseEq]
    exact aligned_add (by decide) (aligned src good.1) good.2
  have writes : ∀ imm src dst w,
      site.scalar = .STORE (imm,src,dst,w) → w.toNat = 8 →
      (Discv5.IPFits.RISCV64.effectiveAddress s site).toNat % 8 = 0 := by
    intro imm src dst w eq wide
    have baseEq := fits_datum_known mem s (r := dst) (by rw [eq]; rfl)
    have good : fitsAlignedRegister site.offset (regNumber dst) = true ∧ (imm.signExtend 64).toNat % 8 = 0 := by
      simp only [fitsWidthAligned,eq,wide,if_true] at width
      exact ⟨(Bool.and_eq_true_iff.mp width).1,by simpa using (Bool.and_eq_true_iff.mp width).2⟩
    rw [data,eq]
    change ((Discv5.IPFits.RISCV64.datum s dst) + imm.signExtend 64).toNat % 8 = 0
    rw [baseEq]
    exact aligned_add (by decide) (aligned dst good.1) good.2
  constructor <;> intro a seen <;> simp only [Discv5.IPFits.RISCV64.observed,Discv5.Bucket.RISCV64.observe] at seen
  · cases eq : site.scalar <;> rw [eq] at seen <;> try contradiction
    case LOAD args =>
      rcases args with ⟨imm,src,dst,z,w⟩
      obtain ⟨rfl,wide⟩ := Prod.mk.inj (Option.some.inj seen)
      exact reads imm src dst z w eq wide
  · cases eq : site.scalar <;> rw [eq] at seen <;> try contradiction
    case STORE args =>
      rcases args with ⟨imm,src,dst,w⟩
      obtain ⟨rfl,wide⟩ := Prod.mk.inj (Option.some.inj seen)
      exact writes imm src dst w eq wide

end Discv5.NodeAdd.RISCV64
