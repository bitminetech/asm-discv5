import ImportedProofs.Secp256k1Sign.RecordAppendX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address Region)
set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

variable {state work base : Address} {l : LinkLayout} {x : Input} {kind : Envelope}

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RLPHeader.X86_64

variable {s t s' t' : Cpu} {xs ys : List Access} {a b : Authority}

def listCall (l : LinkLayout) (base : Val) (kind : Envelope) (s : Cpu) :=
  enter kind.edge l base (execute (listArgs kind) s)

theorem list_return (l : LinkLayout) (base : Val) (kind : Envelope) (s : Cpu) :
    continuation (listCall l base kind s) = base + BitVec.ofNat 64 (site kind.edge + 5) := by
  let u := execute (listArgs kind) s
  change (u.mem.writeSize .q (u.regs.rsp - 8#64) _).readSize .q (u.regs.rsp - 8#64) = _
  exact Crypto.X86_64.read64_write64 _ _ _

structure ListRun (a : Authority) (l : LinkLayout) (base state work : Address) (kind : Envelope)
    (x : Input) (s t : Cpu) (trace : List Access) : Prop where
  start : s.rip = base + listStart kind
  top : s.regs.rsp = work
  live : s.ms = none
  pos : HeaderPosition kind work x (listCall l base kind s)
  entry : Entry a (listCall l base kind s)
  done : EncodedHeader a (BitVec.ofNat 64 (kind.amount (payload x).length)) (listCall l base kind s) t trace
  frame : StateKept (byteView s.mem) (byteView (listCall l base kind s).mem) state
  prior : ∀ i < 2112, (byteView (listCall l base kind s).mem).cells (work + BitVec.ofNat 64 i) =
    (byteView s.mem).cells (work + BitVec.ofNat 64 i)
  written : Envelope.Written kind state work x (byteView (listCall l base kind s).mem) (byteView t.mem)
  next : t.regs.rax = kind.dest work + BitVec.ofNat 64 (kind.bytes (payload x).length).length
  pc : t.rip = base + BitVec.ofNat 64 (site kind.edge + 5)
  stack : t.regs.rsp = work
  stateReg : t.regs.rbx = s.regs.rbx
  count : t.regs.rbp = s.regs.rbp
  record : kind = .record → t.regs.r12 = work + 1808

theorem list_run (pc : s.rip = base + listStart kind) (top : s.regs.rsp = work) (live : s.ms = none)
    (early : (payload x).length ≤ 233) (len : s.regs.rbp = BitVec.ofNat 64 (payload x).length)
    (prior : Buffer (byteView s.mem) work (payload x)) (room : ReturnSpace state work s.regs.rsp)
    (loan : HeaderWindow a state work (listCall l base kind s)) :
    ∃ t trace, ListRun a l base state work kind x s t trace := by
  let u := listCall l base kind s
  have prep := list_args kind s live
  have pos := prep.position l base early len
  rw [top] at pos
  have same (p : Address) (away : ∀ j < 8, p ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 j) :
      (byteView u.mem).cells p = (byteView s.mem).cells p := by
    change (byteView ((execute (listArgs kind) s).mem.writeSize .q
      ((execute (listArgs kind) s).regs.rsp - 8#64) _)).cells p = _
    rw [prep.memory,prep.stack]
    simp only [byteView,Arm64.Memory.ofFn,push_preserves away]
  have keep := fun i hi => same _ (room.offWork i hi)
  have before := prior.in_work 0 (by simp) (by omega) keep
  obtain ⟨t,trace,done,written,next⟩ := pos.run loan before
  have regs := done.restored.2.2.2.symm
  refine ⟨t,trace,pc,top,live,pos,pos.entry loan,done,fun i hi => same _ (room.offState i hi),keep,
    written,next,done.restored.1.trans (list_return _ _ _ _),?_,?_,?_,?_⟩
  · rw [done.restored.2.1]
    change (execute (listArgs kind) s).regs.rsp - 8#64 + 8#64 = _
    rw [prep.stack,top,BitVec.sub_add_cancel]
  · exact (show (protectedState t).regs.rbx = (protectedState u).regs.rbx from
      congrArg (fun c : Cpu => c.regs.rbx) regs).trans prep.state
  · exact (show (protectedState t).regs.rbp = (protectedState u).regs.rbp from
      congrArg (fun c : Cpu => c.regs.rbp) regs).trans prep.count
  intro h
  have r12 : t.regs.r12 = u.regs.r12 := (show (protectedState t).regs.r12 = (protectedState u).regs.r12 from
      congrArg (fun c : Cpu => c.regs.r12) regs)
  exact r12.trans ((prep.recordBase h).trans (by rw [top]))

theorem ListRun.public (one : ListRun a l base state work kind x s t xs)
    (two : ListRun b l base state work kind x s' t' ys) : xs = ys := by
  have f := list_args kind s one.live
  have g := list_args kind s' two.live
  apply header_trace one.entry two.entry _ one.done two.done
  exact ⟨rfl,one.pos.dest.trans two.pos.dest.symm,one.pos.size.trans two.pos.size.symm,
    one.pos.listTag.trans two.pos.listTag.symm,
    congrArg (fun r => r - 8#64) ((f.stack.trans one.top).trans (g.stack.trans two.top).symm),
    (list_return _ _ _ _).trans (list_return _ _ _ _).symm⟩

end Discv5.RecordBuild.X86_64
