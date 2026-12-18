import Proofs.Discv5DeriveKeysRISCV64CopyPlan
import Equal.Discv5CopyRISCV64

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

variable {s t u : CPU} {layout : LinkLayout} {piece : Piece}

def Setup.child (layout : LinkLayout) (s t : CPU) (b : Setup) : CPU :=
  b.edge.entryState layout s.pc t

def Setup.link (s : CPU) (b : Setup) : Address :=
  s.pc + BitVec.ofNat 64 (b.edge.offset + 4)

theorem Setup.continuation (b : Setup) (layout : LinkLayout) (s t : CPU)
    (pc : t.pc = s.pc + BitVec.ofNat 64 b.edge.offset) :
    (b.child layout s t).reg 1 = b.link s := by
  change (t.put 1 (t.pc + 4#64)).reg 1 = _
  simp (config := {decide := true}) only [reg_put, ↓reduceIte]
  rw [pc, BitVec.add_assoc, Setup.link, BitVec.ofNat_add]

theorem Setup.retained (b : Setup) (layout : LinkLayout) (_h : Active s t)
    {lo hi : Nat} (_bound : hi ≤ 752) :
    Retains t.mem (b.child layout s t).mem (workspace s) lo hi := by
  exact fun _ _ _ => rfl

theorem Setup.away (b : Setup) (layout : LinkLayout) (h : Active s t) (_ok : Layout s)
    (p : Address) (outside : ¬ (stack s).Contains p) :
    (b.child layout s t).mem.cells p = s.mem.cells p := by
  exact h.outside p outside

def copyBase (s : CPU) := s.pc + BitVec.ofInt 64 copyOffset
def copyRegion (s : CPU) : Region := ⟨copyBase s, 20⟩
def resumePC (piece : Piece) (s : CPU) := s.pc + BitVec.ofNat 64 (following piece).offset

theorem resume_eq (piece : Piece) (s : CPU) :
    (copySetup piece).link s = resumePC piece s := by
  cases piece <;> rfl

structure CopySite (piece : Piece) (s u : CPU) : Prop where
  pc : u.pc = copyBase s
  stack : u.reg 2 = frameSP s
  link : u.reg 1 = resumePC piece s
  dst : u.reg 10 = workspace s + BitVec.ofNat 64 piece.offset
  src : u.reg 11 = piece.input (buffers s) (protocol s)
  count : (u.reg 12).toNat = piece.size
  outside : ∀ p, ¬ (Discv5.DeriveKeys.RISCV64.stack s).Contains p →
    u.mem.cells p = s.mem.cells p
  forward : AccessFrame s.mem u.mem

theorem CopyReady.site (h : CopyReady piece s t) (valid : Layout s) (layout : LinkLayout) :
    CopySite piece s ((copySetup piece).child layout s t) := by
  have count : (t.reg 12).toNat = piece.size := by
    rw [h.size]
    cases piece <;> decide
  refine ⟨?_, ?_,
    ((copySetup piece).continuation layout s t h.pc).trans (resume_eq piece s),
    ?_, ?_, ?_, (copySetup piece).away layout h.active valid,
    h.active.progress⟩
  · cases piece <;> rfl
  all_goals
    have reg (r : Crypto.RISCV64.Reg) : ((copySetup piece).child layout s t).reg r =
        (t.put 1 (t.pc + 4#64)).reg r := rfl
    simp (config := {decide := true}) only [reg, reg_put,
    ↓reduceIte]
  · exact h.active.stack
  · exact h.dst
  · exact h.src
  · exact count

theorem CopySite.input_bytes (h : CopySite piece s u) (valid : Layout s) (literal : Literal s) :
    AES128GHASH.RV64.octets u.mem (piece.input (buffers s) (protocol s)) piece.size =
      piece.bytes (inputs s) := by
  have unchanged := octets_preserved _ (piece.valid valid.buffersValid literal.valid)
    (fun p hit => h.outside p (fun hs =>
      piece.separate valid.buffersValid literal.separate p ⟨hs, hit⟩))
  exact unchanged.trans (piece.data ((buffers s).reads s.mem) literal.bytes)

end Discv5.DeriveKeys.RISCV64
