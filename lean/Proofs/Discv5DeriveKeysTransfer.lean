import Proofs.Discv5DeriveKeysOutcome

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open AES128GHASH.RV64 (octets)

inductive Piece where
  | salt | label | ids

namespace Piece

def offset : Piece → Nat
  | .salt => 88
  | .label => 368
  | .ids => 394

def size : Piece → Nat
  | .salt => 63
  | .label => 26
  | .ids => 64

def input (b : Buffers) (literal : Address) : Piece → Address
  | .salt => b.challenge
  | .label => literal
  | .ids => b.ids

def bytes (i : Input) : Piece → List UInt8
  | .salt => i.challenge.toList
  | .label => domain
  | .ids => participants i

def src (b : Buffers) (literal : Address) (piece : Piece) : Region :=
  ⟨piece.input b literal, piece.size⟩

def dst (p : Address) (piece : Piece) : Region :=
  ⟨p + BitVec.ofNat 64 piece.offset, piece.size⟩

theorem fits (piece : Piece) : piece.offset + piece.size ≤ 752 := by
  cases piece <;> decide

theorem data {m : Memory} {b : Buffers} {i : Input} {literal : Address}
    (piece : Piece) (reads : Reads m b i) (label : octets m literal 26 = domain) :
    octets m (piece.input b literal) piece.size = piece.bytes i := by
  cases piece with
  | salt => exact reads.challenge
  | label => exact label
  | ids => exact reads.ids

theorem valid {b : Buffers} {frame : Region} {literal : Address}
    (piece : Piece) (h : b.Valid frame) (label : (⟨literal, 26⟩ : Region).Valid) :
    (piece.src b literal).Valid := by
  cases piece with
  | salt => exact h.challenge
  | label => exact label
  | ids => exact h.parties

theorem separate {b : Buffers} {frame : Region} {literal : Address}
    (piece : Piece) (h : b.Valid frame) (label : frame.Disjoint ⟨literal, 26⟩) :
    frame.Disjoint (piece.src b literal) := by
  intro a both
  cases piece with
  | salt => exact h.apart a (.inl both.1) (.inr (.inr (.inl both.2)))
  | label => exact label a both
  | ids => exact h.apart a (.inl both.1) (.inr (.inr (.inr both.2)))

structure Transferred (piece : Piece) (m n : Memory) (p : Address) (i : Input) : Prop where
  copied : octets n (p + BitVec.ofNat 64 piece.offset) piece.size = piece.bytes i
  outside : ∀ a, ¬ (piece.dst p).Contains a → n.cells a = m.cells a

theorem delta {r : Region} {a : Address} (hit : r.Contains a) :
    (a - r.base).toNat < r.bytes := by
  rw [BitVec.toNat_sub]
  have := a.isLt
  unfold Region.Contains at hit
  omega

theorem Transferred.before {piece : Piece} {m n : Memory} {p : Address} {i : Input}
    (moved : Transferred piece m n p i) :
    Retains m n p 0 piece.offset := by
  intro k _ fit
  apply moved.outside
  intro hit
  have within := delta hit
  change (p + BitVec.ofNat 64 k - (p + BitVec.ofNat 64 piece.offset)).toNat < piece.size at within
  have bound := piece.fits
  have small (n : Nat) (hn : n ≤ 752) : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [show p + BitVec.ofNat 64 k - (p + BitVec.ofNat 64 piece.offset) =
    BitVec.ofNat 64 k - BitVec.ofNat 64 piece.offset by bv_omega, BitVec.toNat_sub,
    small _ (by omega), small _ (by omega)] at within
  omega

end Piece

end Discv5.DeriveKeys
