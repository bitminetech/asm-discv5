import ImportedProofs.Secp256k1Sign.RecordSpace

namespace Discv5.RecordBuild
open Discv5.Baseline (Address Region)
open Arm64 (Memory)

inductive Envelope where
  | content | record
  deriving DecidableEq

namespace Envelope

def edge : Envelope → Edge
  | .content => .contentHeader
  | .record => .recordHeader

def offset : Envelope → Nat
  | .content => 1408
  | .record => 1808

def amount : Envelope → Nat → Nat
  | .content, n => n
  | .record, n => n + 66

def bytes (kind : Envelope) (n : Nat) := header (kind.amount n)
def dest (kind : Envelope) (work : Address) := work + BitVec.ofNat 64 kind.offset
def span (kind : Envelope) (work : Address) (n : Nat) := window work kind.offset (kind.bytes n).length

variable {state work : Address} {x : Input} {n : Nat} {m : Memory}

theorem bounds (kind : Envelope) (early : n ≤ 233) :
    1408 ≤ kind.offset ∧ 0 < (kind.bytes n).length ∧ (kind.bytes n).length ≤ 3 ∧
      kind.offset + (kind.bytes n).length + kind.amount n ≤ 2110 := by
  have bound : kind.amount n < 65536 := by cases kind <;> simp [amount] <;> omega
  rw [bytes,header,small_header _ bound]
  cases kind <;> simp only [amount,offset] <;> split_ifs <;> omega

theorem region (kind : Envelope) (space : Space state work) (early : n ≤ 233) :
    Slice ⟨work,2112⟩ (kind.span work n) ∧
      (kind.dest work).toNat + (kind.bytes n).length < 2^64 := by
  obtain ⟨_,_,_,fit⟩ := kind.bounds early
  have room := space.workValid
  refine ⟨window_slice room (by omega) (by omega),?_⟩
  rw [dest,offset_nat (by omega : work.toNat + kind.offset < 2^64)]
  omega

theorem preserve_prefix {buf bs : Bytes} {start : Nat}
    (prior : Buffer m work buf) (before : buf.length ≤ start) (room : start + bs.length ≤ 2112) :
    Buffer (m.writeBytes (work + BitVec.ofNat 64 start) bs) work buf := by
  apply prior.keep
  intro i fit
  apply Crypto.ARM64.Imported.read8_of_cell
  apply Copy.ARM64.writeBytes_outside
  rintro ⟨j,lt,eq⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
  have off : BitVec.ofNat 64 i = BitVec.ofNat 64 (start+j) := by bv_omega
  have h := congrArg BitVec.toNat off
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : start+j < 2^64)] at h
  omega

structure Written (kind : Envelope) (state work : Address) (x : Input) (m t : Memory) : Prop where
  effect : t = m.writeBytes (kind.dest work) (kind.bytes (payload x).length)
  kept : StateKept m t state
  prior : Buffer t work (payload x)
  encoded : Buffer t (kind.dest work) (kind.bytes (payload x).length)

theorem written (kind : Envelope) (space : Space state work) (early : (payload x).length ≤ 233)
    (prior : Buffer m work (payload x)) :
    Written kind state work x m (m.writeBytes (kind.dest work) (kind.bytes (payload x).length)) := by
  obtain ⟨after,_,small,fit⟩ := kind.bounds early
  exact ⟨rfl,space.kept _ _ _ (by omega),preserve_prefix prior (by omega) (by omega),
    Copy.ARM64.read_written _ _ _ (by omega)⟩

end Envelope
end Discv5.RecordBuild
