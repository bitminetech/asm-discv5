import ImportedProofs.Secp256k1Sign.RecordSigner
import ImportedProofs.Secp256k1Sign.LaunchX86_64

namespace Discv5.RecordBuild.X86_64
open Crypto.Secp256k1.Sign.X86_64
open Crypto.Baseline (BorrowScope)
open Discv5.IDSign.X86_64 (Nested PublicAddresses Scheduled Loan)
open Discv5.Imported.Secp256k1Sign.Supplier (Writes Agrees writes publish)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference signature Crypto.Secp256k1.Sign.reference expected

variable {fast os base} {x y : Input} {a b : Vector UInt8 32} {c d : Nested fast os base}

def Prepared (c : Nested fast os base) (x : Input) (a : Vector UInt8 32) :=
  Ready x a (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rdi) (c.cpu.regs.get .rsi)

def Response (c : Nested fast os base) (x : Input) (a : Vector UInt8 32) (out : X86.Cpu) : Prop :=
  Writes (Crypto.X86_64.byteView c.cpu.mem) (Crypto.X86_64.byteView out.mem) (c.cpu.regs.get .rdx) (out.regs.get .rax) (signature x a) ∧
  publish x (expected c.cpu) = reference x a

theorem response (p : Prepared c x a) {out} (post : Published fast os base c.cpu out) :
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
    (left : Crypto.X86_64.Environment one) (right : Crypto.X86_64.Environment two)
    (addresses : PublicAddresses c d) (release : (reference x a).1 = (reference y b).1) :
    ∃ u v events, Scheduled c left k events u ∧ Scheduled d right j events v ∧
      Response c x a u ∧ Response d y b v ∧
      u.regs.get .rax = v.regs.get .rax := by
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

end Discv5.RecordBuild.X86_64
