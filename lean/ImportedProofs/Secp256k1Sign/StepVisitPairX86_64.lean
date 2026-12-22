import ImportedProofs.Secp256k1Sign.StepRoundX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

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

theorem same_header (left : Pending s.mem.read (position s) (limit s) b p n) (right : Pending t.mem.read (position t) (limit t) b p n) :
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
    have eq := left.bytes.load (qword_view s.mem (position s) n) 0 fits (by decide)
    simpa only [sizeWord,BitVec.add_zero,Nat.add_zero] using eq
  have d : sizeWord t = word b p := by
    have eq := right.bytes.load (qword_view t.mem (position t) n) 0 fits (by decide)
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
    have lview := qword_view s.mem (position s) n
    have rview := qword_view t.mem (position t) n
    have li := a.item lview ((a.inspect lview).trans choice)
    have ri := d.item rview ((d.inspect rview).trans choice)
    have eq : bodyPath (s.mem.readSize .q) (position s) size kind =
        bodyPath (t.mem.readSize .q) (position t) size kind :=
      same_body fun k fits aligned =>
        (li.read lview k fits aligned).trans (ri.read rview k fits aligned).symm
    exact congrArg (headerPath t ++ ·) eq

end Discv5.Step.X86_64
