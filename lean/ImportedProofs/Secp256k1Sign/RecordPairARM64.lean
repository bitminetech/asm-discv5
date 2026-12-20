import ImportedProofs.Secp256k1Sign.RecordSigner
import ImportedProofs.Secp256k1Sign.LaunchARM64

namespace Discv5.RecordBuild.ARM64
open Crypto.Secp256k1.Sign.ARM64
open Crypto.Baseline (BorrowScope)
open Discv5.IDSign.ARM64 (Nested PublicAddresses Scheduled Loan)
open Discv5.Imported.Secp256k1Sign.Supplier (Writes Agrees writes publish)
open Crypto.ARM64.Imported (BorrowEnvironment)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
attribute [local irreducible] reference signature Crypto.Secp256k1.Sign.reference expected

variable {fast os base} {x y : Input} {a b : Vector UInt8 32} {c d : Nested fast os base}

def Prepared (c : Nested fast os base) (x : Input) (a : Vector UInt8 32) :=
  Ready x a c.cpu.mem (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x1)

def Response (c : Nested fast os base) (x : Input) (a : Vector UInt8 32) (out : Arm64.State) : Prop :=
  Writes c.cpu.mem out.mem (c.cpu.readReg64 .x2) (out.readReg64 .x0) (signature x a) ∧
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
    (left : BorrowEnvironment one (fun _ => True)) (right : BorrowEnvironment two (fun _ => True))
    {first second : Arm64.State}
    (oneCPU : Crypto.ARM64.Imported.CPUProjection c.cpu = Crypto.ARM64.Imported.CPUProjection first)
    (oneCells : Crypto.ARM64.Imported.SameCellsOn one.protected c.cpu.mem first.mem)
    (twoCPU : Crypto.ARM64.Imported.CPUProjection d.cpu = Crypto.ARM64.Imported.CPUProjection second)
    (twoCells : Crypto.ARM64.Imported.SameCellsOn two.protected d.cpu.mem second.mem)
    (addresses : PublicAddresses c d) (release : (reference x a).1 = (reference y b).1) :
    ∃ u v events, Scheduled c left k first events u ∧ Scheduled d right j second events v ∧
      Response c x a u ∧ Response d y b v ∧
      u.readReg64 .x0 = v.readReg64 .x0 := by
  have eq : (expected c.cpu).status = (expected d.cpu).status := by
    rw [expected,expected]
    exact Ready.public p q release
  have same : PublicCall c.cpu d.cpu :=
    ⟨addresses.stack,addresses.key,addresses.hash,addresses.output,addresses.link,eq⟩
  obtain ⟨_,_,events,p₁,p₂,h₁,h₂⟩ := c.invocation.paired c.fpcr d.fpcr d.invocation same
  obtain ⟨u,h⟩ := l.schedule left k first oneCPU oneCells p₁ h₁
  obtain ⟨v,i⟩ := r.schedule right j second twoCPU twoCells p₂ h₂
  have post := h.2.1
  have post' := i.2.1
  refine ⟨u,v,events,h,i,response p post,response q post',?_⟩
  rw [post.status,post'.status,eq]

end Discv5.RecordBuild.ARM64
