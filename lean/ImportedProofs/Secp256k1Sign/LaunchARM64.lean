import ImportedProofs.Secp256k1Sign.SetupARM64

namespace Discv5.IDSign.ARM64
open Crypto.Secp256k1.Sign.ARM64
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner Writes status)
open Discv5.Imported.Secp256k1Sign.Supplier.ARM64 (Ready same_path PublicAddresses)

set_option maxRecDepth 26000
set_option maxHeartbeats 3000000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference expected

variable {fast os base} {layout : LinkLayout} {start : Address} {s t : Arm64.State} {x y : Input}

structure Launch (layout : LinkLayout) (start : Address) (s : Arm64.State) (x : Input)
    (c : Call fast os base) : Prop where
  pc : s.pc = start + 0x7c#64
  input : AtSigner s.mem (s.readReg64 .x19) (s.sp + 160#64) x
  call : c.cpu = invoke layout s

structure Resumed (start : Address) (s : Arm64.State) (x : Input)
    (c : Call fast os base) (out : Crypto.ARM64.CallFrame.State) : Prop where
  pc : (translate out.cpu).pc = start + 0x98#64
  stack : (translate out.cpu).sp = s.sp
  result : (translate out.cpu).readReg64 .x0 = BitVec.ofNat 64 (status (reference x))
  written : Writes c.cpu.mem (translate out.cpu).mem
    (s.readReg64 .x24) (out.cpu.readReg64 .x0) (reference x)

variable {c d : Call fast os base}

theorem Launch.dispatches (h : Launch layout start s x c) :
    Dispatched layout start s c.cpu := by
  rw [h.call]
  exact dispatch layout start s h.pc

theorem Launch.ready (h : Launch layout start s x c) : Ready c x := by
  exact arguments_ready h.dispatches h.input

theorem Launch.resumed (h : Launch layout start s x c) {env trace out}
    (run : c.Execution env trace out) : Resumed start s x c out := by
  have post := run.2.2.1.1
  have args := h.dispatches
  obtain ⟨result,writes⟩ := translated_answer h.ready run
  rw [args.output] at writes
  have e := status_effect out.cpu
  refine ⟨?_,e.2.2.2.1.trans (post.stack.trans args.stack),result,writes⟩
  rw [e.2.1,post.pc,args.link,BitVec.add_assoc]
  rfl

theorem launch_pair (a : Launch layout start s x c) (b : Launch layout start t y d)
    (left : c.Environment) (right : d.Environment)
    (stack : s.sp = t.sp) (key : s.readReg64 .x19 = t.readReg64 .x19)
    (dst : s.readReg64 .x24 = t.readReg64 .x24)
    (release : status (reference x) = status (reference y)) :
    ∃ u v events, c.Execution left events u ∧ d.Execution right events v ∧
      Resumed start s x c u ∧ Resumed start t y d v ∧
      u.cpu.readReg64 .x0 = v.cpu.readReg64 .x0 := by
  have p := a.dispatches
  have q := b.dispatches
  have addresses : PublicAddresses c d := by
    constructor
    · rw [p.stack,q.stack,stack]
    · rw [p.key,q.key,key]
    · rw [p.digest,q.digest,stack]
    · rw [p.output,q.output,dst]
    · rw [p.link,q.link]
  obtain ⟨u,v,events,h,k,_,_,rc⟩ := same_path c d left right x y a.ready b.ready addresses release
  exact ⟨u,v,events,h,k,a.resumed h,b.resumed k,rc⟩

end Discv5.IDSign.ARM64
