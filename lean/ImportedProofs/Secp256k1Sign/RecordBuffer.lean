import ImportedProofs.Secp256k1Sign.RecordPart
import Proofs.Discv5CopyARM64Memory

namespace Discv5.RecordBuild
open Arm64 (Memory)
open Discv5.Baseline (Address)
open Discv5.Copy.ARM64 (Within readBytes readBytes_append read_written readBytes_outside)
open AES128GHASH.RV64 (octets)

def Buffer (m : Memory) (p : Address) (bs : Bytes) : Prop := readBytes m p bs.length = bs

variable {m n : Memory} {p : Address} {bs front back : Bytes}

theorem Buffer.empty (m : Memory) (p : Address) : Buffer m p [] := rfl

theorem Buffer.join (a : Buffer m p front) (b : Buffer m (p + BitVec.ofNat 64 front.length) back) :
    Buffer m p (front ++ back) := by
  unfold Buffer at *
  rw [List.length_append,readBytes_append,a,b]

theorem Buffer.keep (a : Buffer m p bs)
    (same : ∀ i < bs.length, n.read8 (p + BitVec.ofNat 64 i) = m.read8 (p + BitVec.ofNat 64 i)) :
    Buffer n p bs := by
  have agree (count : Nat) (start : Address)
      (eq : ∀ i < count, n.read8 (start + BitVec.ofNat 64 i) = m.read8 (start + BitVec.ofNat 64 i)) :
      readBytes n start count = readBytes m start count := by
    induction count generalizing start with
    | zero => rfl
    | succ count ih =>
      have head := eq 0 (by omega)
      simp only [BitVec.add_zero] at head
      rw [readBytes,readBytes,head,ih]
      intro i lt
      have h := eq (1+i) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
      exact h
  exact (agree _ _ same).trans a

theorem Buffer.append (a : Buffer m p front) (fit : front.length + back.length ≤ 2^64) :
    Buffer (m.writeBytes (p + BitVec.ofNat 64 front.length) back) p (front ++ back) := by
  apply Buffer.join
  · unfold Buffer at *
    rw [readBytes_outside,a]
    intro q left right
    obtain ⟨i,hi,rfl⟩ := left
    obtain ⟨j,hj,eq⟩ := right
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
    have same : BitVec.ofNat 64 i = BitVec.ofNat 64 (front.length + j) := by bv_omega
    have h := congrArg BitVec.toNat same
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
      Nat.mod_eq_of_lt (by omega : front.length + j < 2^64)] at h
    omega
  · exact read_written _ _ _ (by omega)

theorem Buffer.as_octets (a : Buffer m p bs) :
    octets m p bs.length = bs.map UInt8.ofBitVec := by
  have read (q : Address) (len : Nat) :
      octets m q len = (readBytes m q len).map UInt8.ofBitVec := by
    induction len generalizing q with
    | zero => rfl
    | succ len ih => rw [octets_cons,readBytes,List.map_cons,ih]
  unfold Buffer at a
  rw [read,a]

theorem Buffer.next {x : Input} {i : Nat} {e : EntrySet.Entry} (it : Iteration x i e)
    (a : Buffer m p (prefixBytes x i))
    (key : Buffer m (p + BitVec.ofNat 64 (prefixBytes x i).length) (field e.key))
    (value : Buffer m (p + BitVec.ofNat 64 (Part.value.prefix x i e).length) (field e.value)) :
    Buffer m p (prefixBytes x (i+1)) := by
  rw [it.cursor]
  exact (a.join key).join value

def header (n : Nat) : Bytes := RLPHeader.reference (BitVec.ofNat 64 n) 0xc0#64

theorem Buffer.content {x : Input}
    (head : Buffer m p (header (payload x).length))
    (body : Buffer m (p + BitVec.ofNat 64 (header (payload x).length).length) (payload x)) :
    Buffer m p (RecordBuild.content x) :=
  head.join body

theorem Buffer.signed {x : Input} {sig : Bytes} (size : sig.length = 64)
    (head : Buffer m p (header ((payload x).length + 66)))
    (signature : Buffer m (p + BitVec.ofNat 64 (header ((payload x).length + 66)).length)
      (RLPBytes.reference sig))
    (body : Buffer m (p + BitVec.ofNat 64 (header ((payload x).length + 66)).length + 66)
      (payload x)) :
    Buffer m p (RecordBuild.signed x sig) := by
  unfold RecordBuild.signed wrap
  rw [List.length_append, signature_size sig size, Nat.add_comm 66]
  apply head.join
  apply signature.join
  rw [signature_size sig size]
  exact body

end Discv5.RecordBuild
