import ImportedProofs.Discv5ReseedRISCV64.LocalPath

namespace Discv5.Reseed.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LoadBE.RISCV64 (Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

def projectedInstruction (site : Site) : Option Instruction :=
  (scalarOp site.instr).map (fun op => ⟨op, site.encoding.width⟩)

def sequential (op : Op) : Bool :=
  match op with
  | .ret | .jump _ | .branch .. => false
  | _ => true

def linearSite (site : Site) : Bool :=
  (scalarOp site.instr).any (fun op => sequential op && validOperands op)

theorem linear_projection (site : Site) (checked : linearSite site = true) :
    ∃ op, scalarOp site.instr = some op ∧ sequential op = true ∧ validOperands op = true := by
  unfold linearSite at checked
  cases h : scalarOp site.instr with
  | none => simp [h] at checked
  | some op => exact ⟨op, rfl, by simpa [h] using checked⟩

theorem step_sequential (i : Instruction) (s : CPU) (linear : sequential i.op = true) :
    (i.step s).pc = s.pc + BitVec.ofNat 64 i.bytes := by
  rcases i with ⟨op, bytes⟩
  cases op <;> first | rfl | cases linear

def follows : Nat → List Site → Nat → Prop
  | start, [], finish => start = finish
  | start, site :: tail, finish =>
    site.offset = start ∧ linearSite site = true ∧ follows (start + site.encoding.width) tail finish

instance (start : Nat) (block : List Site) (finish : Nat) : Decidable (follows start block finish) := by
  induction block generalizing start with
  | nil => exact inferInstanceAs (Decidable (start = finish))
  | cons site tail ih =>
    letI : Decidable (follows (start + site.encoding.width) tail finish) := ih _
    exact inferInstanceAs (Decidable
      (site.offset = start ∧ linearSite site = true ∧ follows (start + site.encoding.width) tail finish))

theorem fragment_offsets :
    follows 0 prefixSites 76 ∧ follows 80 resumeSites 86 ∧ follows 90 (restoreSites.take 14) 118 := by
  decide +kernel

theorem fragment_members (which : LinkedImage) :
    (∀ site ∈ prefixSites, site ∈ sites which) ∧
    (∀ site ∈ resumeSites, site ∈ sites which) ∧
    (∀ site ∈ restoreSites, site ∈ sites which) := by
  cases which <;> simp only [sites, List.mem_append] <;> grind

/-- Check each local path at its concrete PC. The inductive premise expresses
liveness of the image and that the next operation's data permissions follow
from the current caller-owned buffers. -/
inductive LocalAccesses (which : LinkedImage) (base : Addr) : CPU → List Site → Prop
  | nil (s) : LocalAccesses which base s []
  | cons {s site tail op} (projection : scalarOp site.instr = some op)
      (loaded : WrapperLoaded which base s.mem)
      (executable : s.mem.canExec base (image which).length = true)
      (permitted : ∀ a ∈ op.accesses s, a.permitted s.mem = true)
      (rest : LocalAccesses which base ((⟨op, site.encoding.width⟩ : Instruction).step s) tail) :
      LocalAccesses which base s (site :: tail)

theorem LocalAccesses.linear {which : LinkedImage} {base : Addr} {s : CPU}
    {start finish : Nat} {block : List Site}
    (accesses : LocalAccesses which base s block)
    (order : follows start block finish)
    (member : ∀ site ∈ block, site ∈ sites which)
    (fit : base.toNat + (image which).length ≤ 2^64) (alignment : base.toNat % 4 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 start) :
    let out := run (block.filterMap projectedInstruction) s
    LocalPath which base s block out ∧ out.pc = base + BitVec.ofNat 64 finish := by
  induction accesses generalizing start with
  | nil s =>
    unfold follows at order
    subst finish
    exact ⟨.nil _,pc⟩
  | @cons s site tail op projection loaded executable perms rest ih =>
    obtain ⟨offset, branchless, following⟩ := order
    obtain ⟨checked, projected, linear, valid⟩ := linear_projection site branchless
    rw [projection] at projected
    obtain rfl := Option.some.inj projected
    have atSite : s.pc = base + BitVec.ofNat 64 site.offset := by rw [offset, pc]
    have inImage := member site List.mem_cons_self
    obtain ⟨aligned, fetched⟩ := localFetchPermissions inImage atSite fit alignment loaded executable
    let i : Instruction := ⟨op, site.encoding.width⟩
    have next : (i.step s).pc = base + BitVec.ofNat 64 (start + site.encoding.width) := by
      rw [step_sequential i s linear, pc, BitVec.ofNat_add, BitVec.add_assoc]
    obtain ⟨future, done⟩ := ih following (fun a h => member a (List.mem_cons_of_mem _ h)) next
    have effects : (site :: tail).filterMap projectedInstruction = i :: tail.filterMap projectedInstruction := by
      simp [projectedInstruction, projection, i]
    dsimp only
    rw [effects]
    exact ⟨.cons ⟨inImage, atSite, loaded, projection, fetched, aligned, valid, perms⟩ future, done⟩

end Discv5.Reseed.RISCV64
