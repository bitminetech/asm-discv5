import ImportedProofs.Discv5ENRDecode.RISCV64.Half
import ImportedProofs.Discv5ENRDecode.RISCV64.Sites

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


/-- The shared RV64 instruction model covers arithmetic, branches, indexed
    loads and stores. ENR additionally uses ORI and LHU for key selection. -/
inductive LocalOp where
  | common (op : Crypto.AES128CTR.RISCV64.Op)
  | half (d b : Reg) (imm : BitVec 12)
  | ori (d b : Reg) (imm : BitVec 12)

def localOp (width : Nat) (ast : instruction) : Option LocalOp :=
  match ast with
  | .LOAD (imm, .Regidx b, .Regidx d, true, 2) => some (.half d b imm)
  | .ITYPE (imm, .Regidx b, .Regidx d, .ORI) => some (.ori d b imm)
  | _ => (aesInstruction (width, ast)).map LocalOp.common

namespace LocalOp

def width : LocalOp → Nat
  | .common op => op.width
  | .half .. | .ori .. => 4

def valid : LocalOp → Bool
  | .common op => validAES op
  | .half .. | .ori .. => true

def step : LocalOp → CPU → CPU
  | .common op, s => op.step s
  | .half d b imm, s => (s.advance 4).put d ((readHalf s b imm).zeroExtend 64)
  | .ori d b imm, s => (s.advance 4).put d (s.reg b ||| imm.signExtend 64)

/-- A single halfword instruction reads two adjacent bytes. The two byte
    grants below belong to the same instruction and the same scheduling tick. -/
def accesses : LocalOp → CPU → List Access
  | .common op, s => op.accesses s
  | .half _ b imm, s =>
    let p := s.reg b + imm.signExtend 64
    [.fetch s.pc 4, .read p .byte, .read (p + 1) .byte]
  | .ori .., s => [.fetch s.pc 4]

def halfRead : LocalOp → CPU → Prop
  | .half _ b imm, s =>
    let p := s.reg b + imm.signExtend 64
    p.toNat % 2 = 0 ∧ s.mem.canRead p 2 = true
  | _, _ => True

def checked (site : Site) : Bool :=
  match localOp site.encoding.width site.instr with
  | some op => op.valid && op.width == site.encoding.width
  | none => false

theorem all_checked (linked : LinkedImage) : (sites linked).all checked = true := by
  cases linked <;> decide +kernel

theorem project {linked : LinkedImage} {site : Site} (inside : site ∈ sites linked) :
    ∃ op, localOp site.encoding.width site.instr = some op ∧
      op.valid = true ∧ op.width = site.encoding.width := by
  have h := List.all_eq_true.mp (all_checked linked) site inside
  unfold checked at h
  split at h
  next op eq => exact ⟨op, eq, (Bool.and_eq_true _ _).mp h |>.1,
    beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h).2⟩
  next => contradiction

end LocalOp

end Discv5.ENRDecode.RISCV64
