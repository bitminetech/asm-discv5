import ImportedProofs.Secp256k1Sign.RecordSigner
import ImportedProofs.Secp256k1Sign.LaunchRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.Secp256k1.Sign.RISCV64
open Crypto.Baseline (BorrowScope)
open Discv5.IDSign.RISCV64 (Nested PublicAddresses Scheduled Loan)
open Discv5.Imported.Secp256k1Sign.Supplier (Writes Agrees writes publish)
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference signature Crypto.Secp256k1.Sign.reference expected

variable {base} {x y : Input} {a b : Vector UInt8 32} {c d : Nested base}

def Prepared (c : Nested base) (x : Input) (a : Vector UInt8 32) :=
  Ready x a c.cpu.mem (c.cpu.reg 10) (c.cpu.reg 11)

def Response (c : Nested base) (x : Input) (a : Vector UInt8 32) (out : Crypto.RISCV64.CPU) : Prop :=
  Writes c.cpu.mem out.mem (c.cpu.reg 12) (out.reg 10) (signature x a) ∧
  publish x (expected c.cpu) = reference x a

theorem response (p : Prepared c x a) {out} (post : Published base c.cpu out) :
    Response c x a out := by
  have agree : Agrees (expected c.cpu) (signature x a) := by
    rw [expected]
    exact Ready.agrees p
  refine ⟨writes agree post.status post.unchanged post.length post.byte,?_⟩
  rw [expected]
  exact Ready.publishes p

/-- Two independent schedules are allowed. The public wrapper result recovers
    the signing status even when the completed record exceeds 300 bytes. -/
theorem sign_pair {one two : BorrowScope} (p : Prepared c x a) (q : Prepared d y b)
    (l : Loan c one) (r : Loan d two) (k j : Nat)
    (left : MemorySchedule one.protected) (right : MemorySchedule two.protected)
    (addresses : PublicAddresses c d) (release : (reference x a).1 = (reference y b).1) :
    ∃ u v events, Scheduled c left k events u ∧ Scheduled d right j events v ∧
      Response c x a u ∧ Response d y b v ∧
      u.reg 10 = v.reg 10 := by
  have eq : (expected c.cpu).status = (expected d.cpu).status := by
    rw [expected,expected]
    exact Ready.public p q release
  have same : PublicCall c.cpu d.cpu :=
    ⟨addresses.stack,addresses.key,addresses.hash,addresses.output,eq⟩
  obtain ⟨_,_,events,p₁,p₂,h₁,h₂⟩ := c.invocation.paired d.invocation same
  obtain ⟨u,h⟩ := l.schedule left k p₁ h₁
  obtain ⟨v,i⟩ := r.schedule right j p₂ h₂
  have post := h.2.1
  have post' := i.2.1
  refine ⟨u,v,events,h,i,response p post,response q post',?_⟩
  rw [post.status,post'.status,eq]

end Discv5.RecordBuild.RISCV64
