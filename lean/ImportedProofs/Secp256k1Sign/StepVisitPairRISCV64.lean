import ImportedProofs.Secp256k1Sign.StepRoundRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}

theorem same_body {a d size kind : Word} {f g : Word → Word}
    (reads : ∀ k : Nat, k+8 ≤ size.toNat → k%8 = 0 →
      f (a+BitVec.ofNat 64 k) = g (d+BitVec.ofNat 64 k)) :
    bodyPath f a size kind = bodyPath g d size kind := by
  unfold bodyPath
  cases picked kind tags with
  | none => rfl
  | some tag =>
    simp only [taggedPath]
    split
    · rfl
    next room =>
      cases tag <;> simp only [Tag.minimum] at room
      · simp only [fieldPath]
        have eq48 : f (a+48) = g (d+48) := reads 48 (by omega) (by decide)
        have eq24 : f (a+24) = g (d+24) := reads 24 (by omega) (by decide)
        rw [eq48,eq24]
      · simp only [fieldPath]
        have eq16 : f (a+16) = g (d+16) := reads 16 (by omega) (by decide)
        rw [eq16]
      · rfl
      · simp only [fieldPath]
        have eq24 : f (a+24) = g (d+24) := reads 24 (by omega) (by decide)
        have eq16 : f (a+16) = g (d+16) := reads 16 (by omega) (by decide)
        rw [eq24,eq16]
      · simp only [fieldPath]
        have eq16 : f (a+16) = g (d+16) := reads 16 (by omega) (by decide)
        have eq40 : f (a+40) = g (d+40) := reads 40 (by omega) (by decide)
        rw [eq16,eq40]
      · rfl

theorem same_header (left : Pending s.mem.read8 (s.reg 22) (s.reg 23) b p n) (right : Pending t.mem.read8 (t.reg 22) (t.reg 23) b p n) :
    headerPath s = headerPath t := by
  have rem : remaining s = remaining t :=
    BitVec.eq_of_toNat_eq (left.left.trans right.left.symm)
  simp only [headerPath,left.done,right.done,rem]
  by_cases small : remaining t < 16
  · simp only [itemPath,if_pos small]
  have fits : 0+8 ≤ n := by
    have eq : (remaining t).toNat = n := right.left
    rw [BitVec.lt_def] at small
    change ¬ (remaining t).toNat < 16 at small
    omega
  have a : sizeWord s = word b p := by
    have eq := left.bytes.load (word_view s.mem (s.reg 22) n) 0 fits (by decide)
    simpa only [sizeWord,BitVec.add_zero,Nat.add_zero] using eq
  have d : sizeWord t = word b p := by
    have eq := right.bytes.load (word_view t.mem (t.reg 22) n) 0 fits (by decide)
    simpa only [sizeWord,BitVec.add_zero,Nat.add_zero] using eq
  rw [a,d]

theorem same_visit (left : inScan base b s p n) (right : inScan base b t p n) :
    visitPath s b p n = visitPath t b p n := by
  have a := left.2.toPending
  have d := right.2.toPending
  rw [visitPath,visitPath,same_header a d]
  cases choice : head b p n with
  | done | malformed => rfl
  | item size kind =>
    have lview := word_view s.mem (s.reg 22) n
    have rview := word_view t.mem (t.reg 22) n
    have li := a.item lview ((a.inspect lview).trans choice)
    have ri := d.item rview ((d.inspect rview).trans choice)
    have eq : bodyPath s.mem.read64 (s.reg 22) size kind =
        bodyPath t.mem.read64 (t.reg 22) size kind :=
      same_body fun k fits aligned =>
        (li.read lview k fits aligned).trans (ri.read rview k fits aligned).symm
    exact congrArg (headerPath t ++ ·) eq

end Discv5.Step.RISCV64
