import ImportedProofs.Secp256k1Sign.LoanARM64

namespace Discv5.IDSign.ARM64
open Crypto.Secp256k1.Sign.ARM64
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner Writes status)
open Discv5.Imported.Secp256k1Sign.Supplier (signer_status writes Agrees)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (BorrowEnvironment observedAccessEvent)

set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference expected

variable {fast os base} {layout : LinkLayout} {start : Address} {s t : Arm64.State} {x y : Input}

def Ready (c : Nested fast os base) (x : IDSign.Input) :=
  AtSigner c.cpu.mem (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x1) x

structure PublicAddresses (c d : Nested fast os base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  key : c.cpu.readReg64 .x0 = d.cpu.readReg64 .x0
  hash : c.cpu.readReg64 .x1 = d.cpu.readReg64 .x1
  output : c.cpu.readReg64 .x2 = d.cpu.readReg64 .x2
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr


structure Launch (layout : LinkLayout) (start : Address) (s : Arm64.State) (x : Input)
    (c : Nested fast os base) : Prop where
  pc : s.pc = start + 0x7c#64
  input : AtSigner s.mem (s.readReg64 .x19) (s.sp + 160#64) x
  call : c.cpu = invoke layout s

structure Resumed (start : Address) (s : Arm64.State) (x : Input)
    (c : Nested fast os base) (out : Arm64.State) : Prop where
  pc : (translate out).pc = start + 0x98#64
  stack : (translate out).sp = s.sp
  result : (translate out).readReg64 .x0 = BitVec.ofNat 64 (status (reference x))
  written : Writes c.cpu.mem (translate out).mem
    (s.readReg64 .x24) (out.readReg64 .x0) (reference x)

variable {c d : Nested fast os base}

theorem Launch.dispatches (h : Launch layout start s x c) :
    Dispatched layout start s c.cpu := by
  rw [h.call]
  exact dispatch layout start s h.pc

theorem Launch.ready (h : Launch layout start s x c) : Ready c x := by
  exact arguments_ready h.dispatches h.input

theorem Launch.resumed (h : Launch layout start s x c) {out}
    (post : Published fast os base c.cpu out) : Resumed start s x c out := by
  have args := h.dispatches
  have agree : Agrees (expected c.cpu) (reference x) := by
    rw [expected]
    exact (AtSigner.bound h.ready).agrees
  have raw := writes agree post.status post.unchanged post.length post.byte
  have translated : (translate out).readReg64 .x0 = BitVec.ofNat 64 (status (reference x)) ∧
      Writes c.cpu.mem (translate out).mem
        (c.cpu.readReg64 .x2) (out.readReg64 .x0) (reference x) := by
    have e := status_effect out
    rw [e.2.2.1]
    exact ⟨e.1.trans raw.code,raw⟩
  obtain ⟨result,writes⟩ := translated
  rw [args.output] at writes
  have e := status_effect out
  refine ⟨?_,e.2.2.2.1.trans (post.stack.trans args.stack),result,writes⟩
  rw [e.2.1,post.pc,args.link,BitVec.add_assoc]
  rfl

def Scheduled (c : Nested fast os base) {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True))
    (tick : Nat) (actual : Arm64.State) (events : List Crypto.ARM64.Imported.InstructionObservation) (out : Arm64.State) : Prop :=
  Interleaved fast os base c.authority env tick actual events out ∧
      Published fast os base c.cpu out ∧ Preserved c scope out ∧
      events.length ≤ instructionBudget fast os base ∧
      ∀ e ∈ events, CallAccess scope (observedAccessEvent e)

theorem launch_pair {one two : BorrowScope} (a : Launch layout start s x c) (b : Launch layout start t y d)
    (l : Loan c one) (r : Loan d two) (k j : Nat)
    (left : BorrowEnvironment one (fun _ => True)) (right : BorrowEnvironment two (fun _ => True))
    {first second : Arm64.State}
    (oneCPU : Crypto.ARM64.Imported.CPUProjection c.cpu = Crypto.ARM64.Imported.CPUProjection first)
    (oneCells : Crypto.ARM64.Imported.SameCellsOn one.protected c.cpu.mem first.mem)
    (twoCPU : Crypto.ARM64.Imported.CPUProjection d.cpu = Crypto.ARM64.Imported.CPUProjection second)
    (twoCells : Crypto.ARM64.Imported.SameCellsOn two.protected d.cpu.mem second.mem)
    (stack : s.sp = t.sp) (key : s.readReg64 .x19 = t.readReg64 .x19)
    (dst : s.readReg64 .x24 = t.readReg64 .x24)
    (release : status (reference x) = status (reference y)) :
    ∃ u v events, Scheduled c left k first events u ∧ Scheduled d right j second events v ∧
      Resumed start s x c u ∧ Resumed start t y d v ∧
      u.readReg64 .x0 = v.readReg64 .x0 := by
  have p := a.dispatches
  have q := b.dispatches
  have addresses : PublicAddresses c d := by
    constructor
    · rw [p.stack,q.stack,stack]
    · rw [p.key,q.key,key]
    · rw [p.digest,q.digest,stack]
    · rw [p.output,q.output,dst]
    · rw [p.link,q.link]
  have eq : (expected c.cpu).status = (expected d.cpu).status := by
    rw [expected,expected]
    exact signer_status a.ready b.ready release
  have same : PublicCall c.cpu d.cpu :=
    ⟨addresses.stack,addresses.key,addresses.hash,addresses.output,addresses.link,eq⟩
  obtain ⟨_,_,events,p₁,p₂,h₁,h₂⟩ := c.invocation.paired c.fpcr d.fpcr d.invocation same
  obtain ⟨u,h⟩ := l.schedule left k first oneCPU oneCells p₁ h₁
  obtain ⟨v,i⟩ := r.schedule right j second twoCPU twoCells p₂ h₂
  have post := h.2.1
  have post' := i.2.1
  refine ⟨u,v,events,h,i,a.resumed post,b.resumed post',?_⟩
  rw [post.status,post'.status,eq]

end Discv5.IDSign.ARM64
