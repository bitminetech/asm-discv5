import Proofs.Discv5DeriveKeysX86_64ExpandPublic

namespace Discv5.DeriveKeys.X86_64

open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : Cpu} {layout : LinkLayout} {base : Address} {secret : ByteArray} {a : Authority}

variable {piece : Piece} {t y z : Cpu} {xs ys : List Discv5.Copy.X86_64.Observation} {b : Authority}

theorem Transfer.public (first : Transfer layout piece s u y a xs)
    (second : Transfer layout piece t v z b ys)
    (p : Public s t) (h : Layout s) (g : Layout t) : xs = ys := by
  have i := first.moved.ready.site h layout
  have j := second.moved.ready.site g layout
  have pc : copyBase s = copyBase t := by unfold copyBase; rw [p.pc]
  have src : piece.input (buffers s) (protocol s) = piece.input (buffers t) (protocol t) := by
    unfold protocol
    rw [p.pc, p.pointers]
  have dst := congrArg (· + BitVec.ofNat 64 piece.offset) p.workspace
  have link : resumePC piece s = resumePC piece t := by unfold resumePC; rw [p.pc]
  have same : Discv5.Copy.X86_64.PublicEq (moveEntry layout piece s u) (moveEntry layout piece t v) :=
    ⟨i.pc.trans (pc.trans j.pc.symm), i.dst.trans (dst.trans j.dst.symm),
      i.src.trans (src.trans j.src.symm), BitVec.eq_of_toNat_eq (i.count.trans j.count.symm),
      i.stack.trans ((congrArg (· - 8#64) p.frame).trans j.stack.symm), i.link.trans (link.trans j.link.symm)⟩
  exact (_root_.X86_64.discv5_copy.equal.publicTrace _ _ _ _ _ _ _ _ first.native.entry
    second.native.entry same first.native.run second.native.run).1

theorem Success.copies_public {l : Resources layout s a} {k : Resources layout t b}
    (one : Success l u) (two : Success k v) (p : Public s t) :
    one.saltEvents = two.saltEvents ∧ one.labelEvents = two.labelEvents ∧ one.idEvents = two.idEvents :=
  ⟨one.saltMove.public two.saltMove p l.geometry k.geometry,
   one.labelMove.public two.labelMove p l.geometry k.geometry,
   one.idMove.public two.idMove p l.geometry k.geometry⟩

end Discv5.DeriveKeys.X86_64
