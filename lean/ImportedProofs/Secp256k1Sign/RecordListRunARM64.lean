import ImportedProofs.Secp256k1Sign.RecordAppendARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address Region)
set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

variable {state work base : Address} {l : LinkLayout} {x : Input} {kind : Envelope}

open Arm64
open Discv5.RLPHeader.ARM64

variable {s t s' t' : State} {xs ys : List Access}

structure ListRun (l : LinkLayout) (base state work : Address) (kind : Envelope) (x : Input)
    (s t : State) (trace : List Access) : Prop where
  start : s.pc = base + listStart kind
  top : s.sp = work
  pos : HeaderPosition kind work x (listCall l base kind s)
  entry : Entry (listCall l base kind s)
  done : EncodedHeader (BitVec.ofNat 64 (kind.amount (payload x).length)) (listCall l base kind s) t trace
  written : Envelope.Written kind state work x s.mem t.mem
  next : t.readReg64 .x0 = kind.dest work + BitVec.ofNat 64 (kind.bytes (payload x).length).length
  pc : t.pc = s.pc + 16
  stack : t.sp = work
  stateReg : t.readReg64 .x19 = s.readReg64 .x19
  count : t.readReg64 .x20 = s.readReg64 .x20

theorem list_run (pc : s.pc = base + listStart kind) (top : s.sp = work)
    (early : (payload x).length ≤ 233) (len : s.readReg64 .x20 = BitVec.ofNat 64 (payload x).length)
    (prior : Buffer s.mem work (payload x)) (loan : HeaderWindow state work (listCall l base kind s)) :
    ∃ t trace, ListRun l base state work kind x s t trace := by
  have a := list_args l base kind s
  have pos := a.position early len
  rw [top] at pos
  obtain ⟨t,trace,done,written,next⟩ := pos.run loan (by rw [a.memory];exact prior)
  have regs := done.restored.2.2.2.registers
  rw [a.memory] at written
  exact ⟨t,trace,pc,top,pos,pos.entry loan,done,written,next,done.restored.1.trans a.link,
    done.restored.2.1.trans (a.stack.trans top),(regs 19#5 (by decide)).trans a.state,
    (regs 20#5 (by decide)).trans a.count⟩

theorem ListRun.public (one : ListRun l base state work kind x s t xs)
    (two : ListRun l base state work kind x s' t' ys) : xs = ys := by
  have a := list_args l base kind s
  have b := list_args l base kind s'
  apply header_trace one.entry two.entry _ one.done two.done
  exact ⟨a.targetPC.trans b.targetPC.symm,one.pos.dest.trans two.pos.dest.symm,
    one.pos.size.trans two.pos.size.symm,one.pos.listTag.trans two.pos.listTag.symm,
    (a.stack.trans one.top).trans (b.stack.trans two.top).symm,by
      rw [continuation,continuation,a.link,b.link,one.start,two.start]⟩

end Discv5.RecordBuild.ARM64
