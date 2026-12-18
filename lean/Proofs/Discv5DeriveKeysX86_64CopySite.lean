import Proofs.Discv5DeriveKeysX86_64CopyPlan
import Equal.Discv5CopyX86_64

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

variable {s t u : Cpu} {layout : LinkLayout} {piece : Piece}

def Setup.child (layout : LinkLayout) (s t : Cpu) (b : Setup) : Cpu :=
  b.edge.enter layout s.rip t

def Setup.link (s : Cpu) (b : Setup) : Address :=
  s.rip + BitVec.ofNat 64 (b.edge.offset + 5)

theorem Setup.continuation (b : Setup) (layout : LinkLayout) (s t : Cpu)
    (_pc : t.rip = s.rip + BitVec.ofNat 64 b.edge.offset) :
    returnPC (b.child layout s t) = b.link s := by
  exact b.edge.link layout s.rip t

theorem Setup.retained (b : Setup) (layout : LinkLayout) (h : Active s t)
    {lo hi : Nat} (bound : hi ≤ 752) :
    Retains (byteView t.mem) (byteView (b.child layout s t).mem) (workspace s) lo hi := by
  rw [← h.work_eq]
  exact b.edge.pushed layout _ _ (by omega)

theorem Setup.away (b : Setup) (layout : LinkLayout) (h : Active s t) (ok : Layout s)
    (p : Address) (outside : ¬ (stack s).Contains p) :
    (byteView (b.child layout s t).mem).cells p = (byteView s.mem).cells p := by
  change (byteView (t.mem.writeSize .q (t.regs.get .rsp - 8#64) (b.link s))).cells p = _
  rw [byteView_write64, h.stack, write64_cells_outside, h.outside p outside]
  have delta := caller_outside_delta _ ok.valid _ outside
  change 2088 ≤ (p - (frameSP s - 1272#64)).toNat at delta
  bv_omega

def copyBase (s : Cpu) := s.rip + BitVec.ofInt 64 copyOffset
def copyRegion (s : Cpu) : Region := ⟨copyBase s, 9⟩
def resumePC (piece : Piece) (s : Cpu) := s.rip + BitVec.ofNat 64 (following piece).offset

theorem resume_eq (piece : Piece) (s : Cpu) :
    (copySetup piece).link s = resumePC piece s := by
  cases piece <;> rfl

structure CopySite (piece : Piece) (s u : Cpu) : Prop where
  pc : u.rip = copyBase s
  stack : u.regs.get .rsp = frameSP s - 8#64
  link : returnPC u = resumePC piece s
  dst : u.regs.get .rdi = workspace s + BitVec.ofNat 64 piece.offset
  src : u.regs.get .rsi = piece.input (buffers s) (protocol s)
  count : (u.regs.get .rdx).toNat = piece.size
  outside : ∀ p, ¬ (Discv5.DeriveKeys.X86_64.stack s).Contains p →
    (byteView u.mem).cells p = (byteView s.mem).cells p
  live : u.ms = none
  direction : u.flags.df = false

theorem CopyReady.site (h : CopyReady piece s t) (valid : Layout s) (layout : LinkLayout) :
    CopySite piece s ((copySetup piece).child layout s t) := by
  have count : (t.regs.get .rdx).toNat = piece.size := by
    rw [h.size]
    cases piece <;> decide
  refine ⟨?_, congrArg (· - 8#64) h.active.stack,
    ((copySetup piece).continuation layout s t h.pc).trans (resume_eq piece s),
    h.dst, h.src, count, (copySetup piece).away layout h.active valid,
    h.active.live, h.active.direction⟩
  · cases piece <;> rfl

theorem CopySite.input_bytes (h : CopySite piece s u) (valid : Layout s) (literal : Literal s) :
    AES128GHASH.RV64.octets (byteView u.mem) (piece.input (buffers s) (protocol s)) piece.size =
      piece.bytes (inputs s) := by
  have unchanged := octets_preserved _ (piece.valid valid.buffersValid literal.valid)
    (fun p hit => h.outside p (fun hs =>
      piece.separate valid.buffersValid literal.separate p ⟨hs, hit⟩))
  exact unchanged.trans (piece.data ((buffers s).reads (byteView s.mem)) literal.bytes)

end Discv5.DeriveKeys.X86_64
