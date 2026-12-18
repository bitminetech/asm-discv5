import Proofs.Discv5DeriveKeysX86_64Complete
import Proofs.Discv5DeriveKeysTransfer

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 read64_write64)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Crypto.Baseline (Region Authority)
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

def protocol (s : Cpu) := s.rip + BitVec.ofInt 64 labelOffset

structure Literal (s : Cpu) : Prop where
  valid : (⟨protocol s, 26⟩ : Region).Valid
  separate : (stack s).Disjoint ⟨protocol s, 26⟩
  bytes : octets (byteView s.mem) (protocol s) 26 = domain

variable {s t u : Cpu} {layout : LinkLayout} {a : Authority} {piece : Piece}

theorem Literal.present (label : Literal s) (h : Active s t) :
    octets (byteView t.mem) (protocol s) 26 = domain := by
  exact (octets_preserved _ label.valid (fun p hit => h.outside p
    (fun atStack => label.separate p ⟨atStack, hit⟩))).trans label.bytes

theorem Layout.target (valid : Layout s) (copy : Piece) :
    (copy.dst (workspace s)).Valid := by
  unfold Piece.dst
  rw [Layout.workSlice]
  apply regionSlice_valid _ _ _ valid.valid
  change 1272 + copy.offset + copy.size ≤ 2088
  have := copy.fits
  omega

structure CopyReady (piece : Piece) (s t : Cpu) : Prop where
  active : Active s t
  pc : t.rip = s.rip + BitVec.ofNat 64 (copySetup piece).edge.offset
  dst : t.regs.get .rdi = workspace s + BitVec.ofNat 64 piece.offset
  src : t.regs.get .rsi = piece.input (buffers s) (protocol s)
  size : t.regs.get .rdx = BitVec.ofNat 64 piece.size

structure Copied (piece : Piece) (s t u : Cpu) : Prop where
  active : Active s u
  pc : u.rip = s.rip + BitVec.ofNat 64 (following piece).offset
  cursor : u.regs.get .rax = workspace s + BitVec.ofNat 64 (piece.offset + piece.size)
  payload : piece.Transferred (byteView t.mem) (byteView u.mem) (workspace s) (inputs s)

def Cursor (s t : Cpu) (copy : Piece) : Prop :=
  copy = .ids → t.regs.get .rax = workspace s + 394#64

theorem Copied.next (copied : Copied .label s t u) : Cursor s u .ids :=
  fun _ => copied.cursor

theorem Active.copyReady (h : Active s t) (initial : Admitted layout s a) (copy : Piece)
    (start : t.rip = s.rip + BitVec.ofNat 64 (copySetup copy).offset)
    (cursor : Cursor s t copy) :
    let u := (copySetup copy).prepare t
    Staged (copySetup copy) s t u ∧ CopyReady copy s u := by
  have ready := h.stage initial _ start
  refine ⟨ready, ready.active, ready.pc, ?_, ?_, ?_⟩
  · have first : ((copySetup copy).prepare t).regs.get .rdi = ((copySetup copy).arguments t).1 := congrArg Prod.fst ready.prepared.args
    cases copy
    · change _ = t.regs.get .rsp + 88#64 at first
      rw [first, h.stack]
      rfl
    · change _ = t.regs.get .rsp + 368#64 at first
      rw [first, h.stack]
      rfl
    · exact first.trans (cursor rfl)
  · have second := congrArg (fun args => args.2.1) ready.prepared.args
    cases copy
    · exact second.trans h.challenge
    · change _ = t.rip - 278#64 at second
      refine second.trans ?_
      rw [start]
      change s.rip + 206#64 - 278#64 = s.rip + BitVec.ofInt 64 (-72)
      bv_omega
    · exact second.trans h.ids
  · have third := congrArg (fun args => args.2.2.1) ready.prepared.args
    cases copy <;> exact third

theorem CopyReady.bytes (h : CopyReady piece s t) (initial : Layout s) (label : Literal s) :
    octets (byteView t.mem) (t.regs.get .rsi) piece.size = piece.bytes (inputs s) := by
  rw [h.src]
  exact piece.data (h.active.reads initial) (label.present h.active)

end Discv5.DeriveKeys.X86_64
