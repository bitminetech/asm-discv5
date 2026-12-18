import Proofs.Discv5DeriveKeysRISCV64Complete
import Proofs.Discv5DeriveKeysTransfer

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)
open Crypto.Baseline (Region)
open AES128GHASH.RV64 (octets)
open Crypto.HMACSHA256 (regionSlice_valid)

def copySetup : Piece → Setup
  | .salt => .salt
  | .label => .label
  | .ids => .ids

def following : Piece → Setup
  | .salt => .extract
  | .label => .ids
  | .ids => .expand

def protocol (s : CPU) := s.pc + BitVec.ofInt 64 labelOffset

structure Literal (s : CPU) : Prop where
  valid : (⟨protocol s, 26⟩ : Region).Valid
  separate : (stack s).Disjoint ⟨protocol s, 26⟩
  bytes : octets s.mem (protocol s) 26 = domain

variable {s t u : CPU} {layout : LinkLayout} {piece : Piece}

theorem Literal.present (label : Literal s) (h : Active s t) :
    octets t.mem (protocol s) 26 = domain := by
  exact (octets_preserved _ label.valid (fun p hit => h.outside p
    (fun atStack => label.separate p ⟨atStack, hit⟩))).trans label.bytes

theorem Layout.target (valid : Layout s) (copy : Piece) :
    (copy.dst (workspace s)).Valid := by
  unfold Piece.dst
  rw [Layout.workSlice]
  apply regionSlice_valid _ _ _ valid.valid
  change 1504 + copy.offset + copy.size ≤ 2256
  have := copy.fits
  omega

structure CopyReady (piece : Piece) (s t : CPU) : Prop where
  active : Active s t
  pc : t.pc = s.pc + BitVec.ofNat 64 (copySetup piece).edge.offset
  dst : t.reg 10 = workspace s + BitVec.ofNat 64 piece.offset
  src : t.reg 11 = piece.input (buffers s) (protocol s)
  size : t.reg 12 = BitVec.ofNat 64 piece.size

structure Copied (piece : Piece) (s t u : CPU) : Prop where
  active : Active s u
  pc : u.pc = s.pc + BitVec.ofNat 64 (following piece).offset
  cursor : u.reg 10 = workspace s + BitVec.ofNat 64 (piece.offset + piece.size)
  payload : piece.Transferred t.mem u.mem (workspace s) (inputs s)

def Cursor (s t : CPU) (copy : Piece) : Prop :=
  copy = .ids → t.reg 10 = workspace s + 394#64

theorem Copied.next (copied : Copied .label s t u) : Cursor s u .ids :=
  fun _ => copied.cursor

theorem Active.copyReady (h : Active s t) (initial : Admitted layout s) (copy : Piece)
    (start : t.pc = s.pc + BitVec.ofNat 64 (copySetup copy).offset)
    (cursor : Cursor s t copy) :
    let u := (copySetup copy).prepare t
    Staged (copySetup copy) s t u ∧ CopyReady copy s u := by
  have ready := h.stage initial _ start
  refine ⟨ready, ready.active, ready.pc, ?_, ?_, ?_⟩
  · have first : ((copySetup copy).prepare t).reg 10 = ((copySetup copy).arguments t).1 := congrArg Prod.fst ready.prepared.args
    cases copy
    · change _ = t.reg 2 + 200#64 at first
      rw [first, h.stack]
      unfold workspace; rw [BitVec.add_assoc]; rfl
    · change _ = t.reg 2 + 480#64 at first
      rw [first, h.stack]
      unfold workspace; rw [BitVec.add_assoc]; rfl
    · exact first.trans (cursor rfl)
  · have second := congrArg (fun args => args.2.1) ready.prepared.args
    cases copy
    · exact second.trans h.challenge
    · change _ = t.pc - 224#64 at second
      refine second.trans ?_
      rw [start]
      change s.pc + 160#64 - 224#64 = s.pc + BitVec.ofInt 64 (-64)
      bv_omega
    · exact second.trans h.ids
  · have third := congrArg (fun args => args.2.2.1) ready.prepared.args
    cases copy <;> exact third

theorem CopyReady.bytes (h : CopyReady piece s t) (initial : Layout s) (label : Literal s) :
    octets t.mem (t.reg 11) piece.size = piece.bytes (inputs s) := by
  rw [h.src]
  exact piece.data (h.active.reads initial) (label.present h.active)

end Discv5.DeriveKeys.RISCV64
