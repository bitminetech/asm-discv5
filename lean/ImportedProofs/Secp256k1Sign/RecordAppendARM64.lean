import ImportedProofs.Secp256k1Sign.RecordFinalARM64
import ImportedProofs.Secp256k1Sign.RecordAppend

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
set_option maxRecDepth 38000
set_option maxHeartbeats 2500000

variable {state work base : Address} {l : LinkLayout} {x : Input}
    {kind : Envelope} {sig sig' : Bytes}

open Arm64
open Discv5.Copy.ARM64 (size destination source continuation Observation)

variable {s t s' t' : State} {events events' : List Observation}

structure AppendRun (l : LinkLayout) (base state work : Address) (kind : Envelope) (x : Input)
    (sig : Bytes) (s t : State) (events : List Observation) : Prop where
  start : s.pc = base + bodyStart kind
  top : s.sp = work
  cursor : s.readReg64 .x0 = kind.cursor work (payload x).length
  size : s.readReg64 .x20 = BitVec.ofNat 64 (payload x).length
  transfer : Transfer (bodyCall l base kind s) t (payload x) events
  result : Assembled kind state work x sig s.mem t.mem (t.readReg64 .x0)
  pc : t.pc = s.pc + 12
  stack : t.sp = work
  stateReg : t.readReg64 .x19 = s.readReg64 .x19
  count : t.readReg64 .x20 = s.readReg64 .x20

theorem append_run (space : Space state work) (pos : ToAppend kind work x sig s.mem)
    (pc : s.pc = base + bodyStart kind) (top : s.sp = work)
    (cursor : s.readReg64 .x0 = kind.cursor work (payload x).length)
    (len : s.readReg64 .x20 = BitVec.ofNat 64 (payload x).length)
    (loan : CopyLoan (scratchInput work) (scratchOutput work) (bodyCall l base kind s)) :
    ∃ t events, AppendRun l base state work kind x sig s t events := by
  have a := body_args l base kind s
  have ready : ToAppend kind work x sig (bodyCall l base kind s).mem := by rw [a.memory];exact pos
  have bound := pos.fits
  have count : size (bodyCall l base kind s) = (payload x).length := by
    rw [size,a.size,len,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,events,done,written,next⟩ := loan.body space bound (a.source.trans top)
    (a.pointer.trans cursor) count pos.size ready.prior ready.front
  refine ⟨t,events,pc,top,cursor,len,done,written.assemble ?_ next,done.pc.trans a.link,
    done.stack.trans (a.stack.trans top),done.state.trans a.state,done.count.trans a.count⟩
  rw [a.memory];intro _ _;rfl

theorem AppendRun.public (one : AppendRun l base state work kind x sig s t events)
    (two : AppendRun l base state work kind x sig' s' t' events') : events = events' := by
  have a := body_args l base kind s
  have b := body_args l base kind s'
  apply one.transfer.public two.transfer
  constructor
  · rw [a.targetPC,b.targetPC]
  · rw [destination,destination,a.pointer,b.pointer,one.cursor,two.cursor]
  · rw [source,source,a.source,b.source,one.top,two.top]
  · rw [Copy.ARM64.size,Copy.ARM64.size,a.size,b.size,one.size,two.size]
  · rw [a.stack,b.stack,one.top,two.top]
  · rw [continuation,continuation,a.link,b.link,one.start,two.start]

end Discv5.RecordBuild.ARM64
