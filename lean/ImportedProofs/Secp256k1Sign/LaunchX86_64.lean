import ImportedProofs.Secp256k1Sign.LoanX86_64

namespace Discv5.IDSign.X86_64
open Crypto.Secp256k1.Sign.X86_64
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner Writes status)
open Discv5.Imported.Secp256k1Sign.Supplier (signer_status writes Agrees)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.X86_64 (ReportedAccess)
open X86
open Crypto.X86_64 (byteView)
open Discv5.Bucket.X86_64 (read_write_word)

set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference expected

variable {fast os base} {layout : LinkLayout} {start : Address} {s t : X86.Cpu} {x y : Input}

def Ready (c : Nested fast os base) (x : IDSign.Input) :=
  AtSigner (Crypto.X86_64.byteView c.cpu.mem) (c.cpu.regs.get .rdi) (c.cpu.regs.get .rsi) x

structure PublicAddresses (c d : Nested fast os base) : Prop where
  stack : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp
  key : c.cpu.regs.get .rdi = d.cpu.regs.get .rdi
  hash : c.cpu.regs.get .rsi = d.cpu.regs.get .rsi
  output : c.cpu.regs.get .rdx = d.cpu.regs.get .rdx


/-- The nested call starts with the scheduled memory, including any legal
    writes by other threads outside the caller's protected regions. -/
structure Issued (layout : LinkLayout) (start : Address) (s : Cpu) (x : Input) (child : Cpu) : Prop where
  pc : child.rip = start + BitVec.ofInt 64 (signOffset layout)
  stack : child.regs.get .rsp = s.regs.get .rsp - 8#64
  key : child.regs.get .rdi = s.regs.get .rbx
  digest : child.regs.get .rsi = s.regs.get .rsp + 160#64
  output : child.regs.get .rdx = s.regs.get .r15
  live : child.ms = none
  link : child.mem.readSize .q (child.regs.get .rsp) = start + 142#64
  ready : AtSigner (byteView child.mem) (child.regs.get .rdi) (child.regs.get .rsi) x
  exit : canonical (start + 153#64) = true

def Launch (layout : LinkLayout) (start : Address) (s : Cpu) (x : Input)
    (c : Nested fast os base) : Prop := Issued layout start s x c.cpu

structure Resumed (start : Address) (s : X86.Cpu) (x : Input)
    (c : Nested fast os base) (out : X86.Cpu) : Prop where
  pc : (translate out).rip = start + 153#64
  stack : (translate out).regs.get .rsp = s.regs.get .rsp
  result : (translate out).regs.get .rax = BitVec.ofNat 64 (status (reference x))
  written : Writes (byteView c.cpu.mem) (byteView (translate out).mem)
    (s.regs.get .r15) (out.regs.get .rax) (reference x)

variable {c d : Nested fast os base}

theorem Launch.resumed (h : Launch layout start s x c) {out}
    (post : Published fast os base c.cpu out) : Resumed start s x c out := by
  have args : Issued layout start s x c.cpu := h
  have resume : out.rip = start + 142#64 := by
    exact post.pc.trans args.link
  have target : canonical (out.rip + 11#64) = true := by
    rw [resume,BitVec.add_assoc]
    exact args.exit
  have agree : Agrees (expected c.cpu) (reference x) := by
    rw [expected]
    exact (AtSigner.bound args.ready).agrees
  have raw := writes agree post.status post.unchanged post.length post.byte
  have translated : (translate out).regs.get .rax = BitVec.ofNat 64 (status (reference x)) ∧
      Writes (byteView c.cpu.mem) (byteView (translate out).mem)
        (c.cpu.regs.get .rdx) (out.regs.get .rax) (reference x) := by
    rw [status_effect _ post.live target]
    exact ⟨raw.code,raw⟩
  obtain ⟨result,writes⟩ := translated
  rw [args.output] at writes
  refine ⟨?_,?_,result,writes⟩
  · rw [status_effect out post.live target]
    change out.rip + 11#64 = _
    rw [resume,BitVec.add_assoc]
    rfl
  · rw [status_effect out post.live target]
    change out.regs.get .rsp = _
    rw [post.stack,args.stack,BitVec.sub_add_cancel]

def Scheduled (c : Nested fast os base) {scope : BorrowScope} (env : Crypto.X86_64.Environment scope)
    (tick : Nat) (events : List Crypto.X86_64.Event) (out : X86.Cpu) : Prop :=
  Interleaved fast os base c.authority env tick c.cpu events out ∧
      Published fast os base c.cpu out ∧ Preserved c scope out ∧
      events.length ≤ instructionBudget fast os base ∧
      ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)

theorem launch_pair {one two : BorrowScope} (a : Launch layout start s x c) (b : Launch layout start t y d)
    (l : Loan c one) (r : Loan d two) (k j : Nat)
    (left : Crypto.X86_64.Environment one) (right : Crypto.X86_64.Environment two)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (key : s.regs.get .rbx = t.regs.get .rbx)
    (dst : s.regs.get .r15 = t.regs.get .r15)
    (release : status (reference x) = status (reference y)) :
    ∃ u v events, Scheduled c left k events u ∧ Scheduled d right j events v ∧
      Resumed start s x c u ∧ Resumed start t y d v ∧
      u.regs.get .rax = v.regs.get .rax := by
  have p : Issued layout start s x c.cpu := a
  have q : Issued layout start t y d.cpu := b
  have addresses : PublicAddresses c d := by
    constructor
    · rw [p.stack,q.stack,stack]
    · rw [p.key,q.key,key]
    · rw [p.digest,q.digest,stack]
    · rw [p.output,q.output,dst]
  have eq : (expected c.cpu).status = (expected d.cpu).status := by
    rw [expected,expected]
    exact signer_status p.ready q.ready release
  have same : PublicCall c.cpu d.cpu :=
    ⟨addresses.stack,addresses.key,addresses.hash,addresses.output,eq⟩
  obtain ⟨_,_,events,p₁,p₂,h₁,h₂⟩ := c.invocation.paired d.invocation same
  obtain ⟨u,h⟩ := l.schedule left k p₁ h₁
  obtain ⟨v,i⟩ := r.schedule right j p₂ h₂
  have post := h.2.1
  have post' := i.2.1
  refine ⟨u,v,events,h,i,a.resumed post,b.resumed post',?_⟩
  rw [post.status,post'.status,eq]

end Discv5.IDSign.X86_64
