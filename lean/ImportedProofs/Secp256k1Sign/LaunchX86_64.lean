import ImportedProofs.Secp256k1Sign.SetupX86_64

namespace Discv5.IDSign.X86_64
open Crypto.Secp256k1.Sign.X86_64
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner Writes status)
open Discv5.Imported.Secp256k1Sign.Supplier.X86_64 (Ready same_path PublicAddresses)
open X86
open Crypto.X86_64 (byteView)
open Discv5.Bucket.X86_64 (read_write_word)

set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference expected

variable {fast os base} {layout : LinkLayout} {start : Address} {s t : X86.Cpu} {x y : Input}

structure Launch (layout : LinkLayout) (start : Address) (s : X86.Cpu) (x : Input)
    (c : Call fast os base) : Prop where
  pc : s.rip = start + 123#64
  input : AtSigner (byteView s.mem) (s.regs.get .rbx) (s.regs.get .rsp + 160#64) x
  call : c.cpu = invoke layout s
  live : s.ms = none
  target : canonical (start + BitVec.ofInt 64 (signOffset layout)) = true
  exit : canonical (start + 153#64) = true
  apart : ∀ i < 32, ∀ j < 8,
    s.regs.get .rbx + BitVec.ofNat 64 i ≠ s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j

structure Resumed (start : Address) (s : X86.Cpu) (x : Input)
    (c : Call fast os base) (out : X86.Cpu) : Prop where
  pc : (translate out).rip = start + 153#64
  stack : (translate out).regs.get .rsp = s.regs.get .rsp
  result : (translate out).regs.get .rax = BitVec.ofNat 64 (status (reference x))
  written : Writes (byteView c.cpu.mem) (byteView (translate out).mem)
    (s.regs.get .r15) (out.regs.get .rax) (reference x)

variable {c d : Call fast os base}

theorem Launch.dispatches (h : Launch layout start s x c) :
    Dispatched layout start s c.cpu := by
  rw [h.call]
  exact dispatch layout start s h.pc h.live h.target

theorem Launch.ready (h : Launch layout start s x c) : Ready c x := by
  exact arguments_ready h.dispatches h.input h.apart

theorem Launch.resumed (h : Launch layout start s x c) {env trace out}
    (run : c.Execution env trace out) : Resumed start s x c out := by
  have post := run.2.2.1
  have args := h.dispatches
  have resume : out.rip = start + 142#64 := by
    rw [post.pc,args.memory,args.stack]
    exact read_write_word _ _ _
  have target : canonical (out.rip + 11#64) = true := by
    rw [resume,BitVec.add_assoc]
    exact h.exit
  obtain ⟨result,writes⟩ := translated_answer h.ready run target
  rw [args.output] at writes
  refine ⟨?_,?_,result,writes⟩
  · rw [status_effect out post.live target]
    change out.rip + 11#64 = _
    rw [resume,BitVec.add_assoc]
    rfl
  · rw [status_effect out post.live target]
    change out.regs.get .rsp = _
    rw [post.stack,args.stack,BitVec.sub_add_cancel]

theorem launch_pair (a : Launch layout start s x c) (b : Launch layout start t y d)
    (left : c.Environment) (right : d.Environment)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (key : s.regs.get .rbx = t.regs.get .rbx)
    (dst : s.regs.get .r15 = t.regs.get .r15)
    (release : status (reference x) = status (reference y)) :
    ∃ u v events, c.Execution left events u ∧ d.Execution right events v ∧
      Resumed start s x c u ∧ Resumed start t y d v ∧
      u.regs.get .rax = v.regs.get .rax := by
  have p := a.dispatches
  have q := b.dispatches
  have addresses : PublicAddresses c d := by
    constructor
    · rw [p.stack,q.stack,stack]
    · rw [p.key,q.key,key]
    · rw [p.digest,q.digest,stack]
    · rw [p.output,q.output,dst]
  obtain ⟨u,v,events,h,k,_,_,rc⟩ := same_path c d left right x y a.ready b.ready addresses release
  exact ⟨u,v,events,h,k,a.resumed h,b.resumed k,rc⟩

end Discv5.IDSign.X86_64
