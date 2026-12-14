import ImportedProofs.Discv5ENRDecode.RISCV64.Schedule
import ImportedProofs.Discv5ENRDecode.RISCV64.VirtualWord

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


deriving instance DecidableEq for LocalOp

abbrev Row := Nat × LocalOp
abbrev Code := List Row

def projectSite (site : Site) : Option Row :=
  (localOp site.encoding.width site.instr).map (site.offset, ·)

def program (linked : LinkedImage) : Code := (sites linked).filterMap projectSite

def LocalOp.hmac (op : Crypto.HMACSHA256.RISCV64.Op) : LocalOp := .common (.core (.core (.core op)))
def LocalOp.scalar (n : Nat) (op : Op) := LocalOp.hmac (.scalar ⟨op, n⟩)

variable {linked : LinkedImage} {s t u : CPU} {off : Nat} {op : LocalOp}

theorem listed (h : (off, op) ∈ program linked) :
    ∃ site ∈ sites linked, site.offset = off ∧ localOp site.encoding.width site.instr = some op ∧
      op.valid = true ∧ op.width = site.encoding.width := by
  obtain ⟨site, member, matched⟩ := List.mem_filterMap.mp h
  obtain ⟨o, eq, valid, width⟩ := LocalOp.project member
  simp only [projectSite, eq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at matched
  obtain ⟨rfl, rfl⟩ := matched
  exact ⟨site, member, rfl, eq, valid, width⟩

theorem LocalOp.head (op : LocalOp) (s : CPU) :
    op.accesses s = .fetch s.pc op.width :: op.operands s := by
  cases op with
  | common inner =>
    cases inner with
    | core p =>
      cases p with
      | core ch =>
        cases ch with
        | core h =>
          cases h with
          | scalar i => cases i; rfl
          | sub | jal | lui => rfl
        | addImmediateWord => rfl
      | mul | sltu => rfl
    | _ => rfl
  | _ => rfl

structure Resident (linked : LinkedImage) (s : CPU) : Prop where
  loaded : WrapperLoaded linked (linkedAddress linked) s.mem
  executable : s.mem.canExec (linkedAddress linked) fetchExtent = true

theorem access_fetch {site : Site} (member : site ∈ sites linked) (h : Resident linked s)
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 site.offset) :
    (Access.fetch s.pc site.encoding.width).permitted s.mem = true := by
  have fit : (linkedAddress linked).toNat + fetchExtent ≤ 2^64 := by cases linked <;> decide
  have align : (linkedAddress linked).toNat % 4 = 0 := by cases linked <;> decide
  obtain ⟨even, _⟩ := localFetchPermissions member pc fit align h.loaded h.executable
  have small : site.offset + site.encoding.width ≤ fetchExtent := by
    have all : (sites linked).all (fun e => decide (e.offset + e.encoding.width ≤ fetchExtent)) = true := by
      cases linked <;> decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all _ member)
  simp only [Access.permitted, even, beq_self_eq_true, Bool.true_and]
  apply (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mpr
  intro i within
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mp h.executable _ (by omega)

theorem Resident.step (h : Resident linked s) (entry : (off, op) ∈ program linked)
    (atPC : s.pc = linkedAddress linked + BitVec.ofNat 64 off)
    (permitted : ∀ a ∈ op.operands s, a.permitted s.mem = true) (pair : op.halfRead s) :
    ∃ site, VirtualLocalAt linked (linkedAddress linked) s site op := by
  obtain ⟨site, member, rfl, projection, valid, width⟩ := listed entry
  have fit : (linkedAddress linked).toNat + fetchExtent ≤ 2^64 := by cases linked <;> decide
  have align : (linkedAddress linked).toNat % 4 = 0 := by cases linked <;> decide
  obtain ⟨even, fetch⟩ := localFetchPermissions member atPC fit align h.loaded h.executable
  have bits : instructionBits s.mem s.pc = site.encoding.fetchResult := by
    rw [atPC, fetchWord member h.loaded]
    cases site.encoding <;> rfl
  refine ⟨site, member, atPC, projection, width, even, fetch, bits, valid, pair, ?_⟩
  rw [op.head s]
  intro a inside
  rcases List.mem_cons.mp inside with rfl | rest
  · rw [width]; exact access_fetch member h atPC
  · exact permitted _ rest

end Discv5.ENRDecode.RISCV64
