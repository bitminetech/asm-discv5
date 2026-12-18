import Proofs.Discv5DeriveKeysARM64CopyPlan
import Equal.Discv5CopyARM64

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

variable {s t u : State} {layout : LinkLayout} {piece : Piece}

def Setup.child (layout : LinkLayout) (s t : State) (b : Setup) : State :=
  b.edge.child layout s.pc t

def Setup.link (s : State) (b : Setup) : Address :=
  s.pc + BitVec.ofNat 64 (b.edge.offset + 4)

theorem Setup.continuation (b : Setup) (layout : LinkLayout) (s t : State)
    (pc : t.pc = s.pc + BitVec.ofNat 64 b.edge.offset) :
    (b.child layout s t).readReg64 .lr = b.link s := by
  change t.pc + 4#64 = _
  rw [pc, BitVec.add_assoc, Setup.link, BitVec.ofNat_add]

theorem Setup.retained (b : Setup) (layout : LinkLayout) (_h : Active s t)
    {lo hi : Nat} (_bound : hi ≤ 752) :
    Retains t.mem (b.child layout s t).mem (workspace s) lo hi := by
  exact fun _ _ _ => rfl

theorem Setup.away (b : Setup) (layout : LinkLayout) (h : Active s t) (_ok : Layout s)
    (p : Address) (outside : ¬ (stack s).Contains p) :
    (b.child layout s t).mem.cells p = s.mem.cells p := by
  exact h.outside p outside

def copyBase (s : State) := s.pc + BitVec.ofInt 64 copyOffset
def copyRegion (s : State) : Region := ⟨copyBase s, 48⟩
def resumePC (piece : Piece) (s : State) := s.pc + BitVec.ofNat 64 (following piece).offset

theorem resume_eq (piece : Piece) (s : State) :
    (copySetup piece).link s = resumePC piece s := by
  cases piece <;> rfl

structure CopySite (piece : Piece) (s u : State) : Prop where
  pc : u.pc = copyBase s
  stack : u.sp = frameSP s
  link : u.readReg64 .lr = resumePC piece s
  dst : u.readReg64 .x0 = workspace s + BitVec.ofNat 64 piece.offset
  src : u.readReg64 .x1 = piece.input (buffers s) (protocol s)
  count : (u.readReg64 .x2).toNat = piece.size
  outside : ∀ p, ¬ (Discv5.DeriveKeys.ARM64.stack s).Contains p →
    u.mem.cells p = s.mem.cells p
  live : u.status = .Running
  forward : Forward s.mem u.mem

theorem CopyReady.site (h : CopyReady piece s t) (valid : Layout s) (layout : LinkLayout) :
    CopySite piece s ((copySetup piece).child layout s t) := by
  have count : (t.readReg64 .x2).toNat = piece.size := by
    rw [h.size]
    cases piece <;> decide
  refine ⟨?_, h.active.stack,
    ((copySetup piece).continuation layout s t h.pc).trans (resume_eq piece s),
    h.dst, h.src, count, (copySetup piece).away layout h.active valid,
    h.active.live, h.active.progress⟩
  · cases piece <;> rfl

theorem CopySite.input_bytes (h : CopySite piece s u) (valid : Layout s) (literal : Literal s) :
    AES128GHASH.RV64.octets u.mem (piece.input (buffers s) (protocol s)) piece.size =
      piece.bytes (inputs s) := by
  have unchanged := octets_preserved _ (piece.valid valid.buffersValid literal.valid)
    (fun p hit => h.outside p (fun hs =>
      piece.separate valid.buffersValid literal.separate p ⟨hs, hit⟩))
  exact unchanged.trans (piece.data ((buffers s).reads s.mem) literal.bytes)

end Discv5.DeriveKeys.ARM64
