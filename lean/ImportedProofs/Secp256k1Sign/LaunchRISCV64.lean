import ImportedProofs.Secp256k1Sign.LoanSail

namespace Discv5.IDSign.RISCV64
open Crypto.Secp256k1.Sign.RISCV64
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner Writes status)
open Discv5.Imported.Secp256k1Sign.Supplier (signer_status writes Agrees)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference expected

variable {base} {layout : LinkLayout} {start : Address} {s t : Crypto.RISCV64.CPU} {x y : Input}

def Ready (c : Nested base) (x : IDSign.Input) :=
  AtSigner c.cpu.mem (c.cpu.reg 10) (c.cpu.reg 11) x

structure PublicAddresses (c d : Nested base) : Prop where
  stack : c.cpu.reg 2 = d.cpu.reg 2
  key : c.cpu.reg 10 = d.cpu.reg 10
  hash : c.cpu.reg 11 = d.cpu.reg 11
  output : c.cpu.reg 12 = d.cpu.reg 12


structure Launch (layout : LinkLayout) (start : Address) (s : Crypto.RISCV64.CPU) (x : Input)
    (c : Nested base) : Prop where
  pc : s.pc = start + 0x5e#64
  input : AtSigner s.mem (s.reg 9) (s.reg 2 + 272#64) x
  call : c.cpu = entryStateAt layout start (prepared s)

structure Resumed (start : Address) (s : Crypto.RISCV64.CPU) (x : Input)
    (c : Nested base) (out : Crypto.RISCV64.CPU) : Prop where
  pc : (translate out).pc = start + 0x70#64
  stack : (translate out).reg 2 = s.reg 2
  result : (translate out).reg 10 = BitVec.ofNat 64 (status (reference x))
  written : Writes c.cpu.mem (translate out).mem
    (s.reg 22) (out.reg 10) (reference x)

variable {c d : Nested base}

theorem Launch.dispatches (h : Launch layout start s x c) :
    c.cpu.reg 1 = start + 0x68#64 ∧ c.cpu.reg 2 = s.reg 2 ∧
    c.cpu.reg 10 = s.reg 9 ∧ c.cpu.reg 11 = s.reg 2 + 272#64 ∧ c.cpu.reg 12 = s.reg 22 ∧
    c.cpu.mem = s.mem := by
  rw [h.call]
  exact (dispatch layout start s h.pc).2.2

theorem Launch.ready (h : Launch layout start s x c) : Ready c x := by
  unfold Ready
  rw [h.call]
  exact arguments_ready layout start s h.pc h.input

theorem Launch.resumed (h : Launch layout start s x c) {out}
    (post : Published base c.cpu out) : Resumed start s x c out := by
  have args := h.dispatches
  have agree : Agrees (expected c.cpu) (reference x) := by
    rw [expected]
    exact (AtSigner.bound h.ready).agrees
  have raw := writes agree post.status post.unchanged post.length post.byte
  have translated : (translate out).reg 10 = BitVec.ofNat 64 (status (reference x)) ∧
      Writes c.cpu.mem (translate out).mem
        (c.cpu.reg 12) (out.reg 10) (reference x) := by
    have e := status_effect out
    rw [e.2.2.1]
    exact ⟨e.1.trans raw.code,raw⟩
  obtain ⟨result,writes⟩ := translated
  rw [args.2.2.2.2.1] at writes
  have e := status_effect out
  refine ⟨?_,e.2.2.2.trans (post.stack.trans args.2.1),result,writes⟩
  rw [e.2.1,post.pc,args.1,BitVec.add_assoc]
  rfl

def Scheduled (c : Nested base) {scope : BorrowScope} (env : MemorySchedule scope.protected)
    (tick : Nat) (events : List (List Access)) (out : CPU) : Prop :=
  ∃ final, SailPath base env tick c.machine c.cpu events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree c.machine final ∧
      Published base c.cpu out ∧ Preserved c scope out ∧
      events.length ≤ instructionBudget base ∧
      ∀ e ∈ events, ∀ b ∈ e, CallAccess scope (memoryEvent b)

theorem launch_pair {one two : BorrowScope} (a : Launch layout start s x c) (b : Launch layout start t y d)
    (l : Loan c one) (r : Loan d two) (k j : Nat)
    (left : MemorySchedule one.protected) (right : MemorySchedule two.protected)
    (ram : ∀ p, one.protected p → RAMWindow p 1) (ram' : ∀ p, two.protected p → RAMWindow p 1)
    (stack : s.reg 2 = t.reg 2) (key : s.reg 9 = t.reg 9)
    (dst : s.reg 22 = t.reg 22)
    (release : status (reference x) = status (reference y)) :
    ∃ u v events, Scheduled c left k events u ∧ Scheduled d right j events v ∧
      Resumed start s x c u ∧ Resumed start t y d v ∧
      u.reg 10 = v.reg 10 := by
  have p := a.dispatches
  have q := b.dispatches
  have addresses : PublicAddresses c d := by
    exact ⟨p.2.1.trans (stack.trans q.2.1.symm),p.2.2.1.trans (key.trans q.2.2.1.symm),
      p.2.2.2.1.trans ((congrArg (· + 272#64) stack).trans q.2.2.2.1.symm),
      p.2.2.2.2.1.trans (dst.trans q.2.2.2.2.1.symm)⟩
  have eq : (expected c.cpu).status = (expected d.cpu).status := by
    rw [expected,expected]
    exact signer_status a.ready b.ready release
  have same : PublicCall c.cpu d.cpu :=
    ⟨addresses.stack,addresses.key,addresses.hash,addresses.output,eq⟩
  obtain ⟨_,_,events,p₁,p₂,h₁,h₂⟩ := c.invocation.paired d.invocation same
  obtain ⟨u,f,h⟩ := l.sail left k ram p₁ h₁
  obtain ⟨v,g,i⟩ := r.sail right j ram' p₂ h₂
  have post := h.2.2.2.1
  have post' := i.2.2.2.1
  refine ⟨u,v,events,⟨f,h⟩,⟨g,i⟩,a.resumed post,b.resumed post',?_⟩
  rw [post.status,post'.status,eq]

end Discv5.IDSign.RISCV64
