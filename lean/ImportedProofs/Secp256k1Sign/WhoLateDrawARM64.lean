import ImportedProofs.Secp256k1Sign.WhoStoredARM64
import ImportedProofs.Secp256k1Sign.WhoFlagged

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Random.ARM64 (callerOutputRegion callerStackRegion)

set_option maxRecDepth 42000
set_option maxHeartbeats 3200000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}

structure Sending (s : State) (i : Input) (j : Nat) (u : State) : Prop where
  stack : u.sp = s.sp - 96
  live : u.status = .Running
  slot : u.readReg64 .x19 = request i j
  state : u.readReg64 .x20 = i.layout.state
  work : u.readReg64 (.gpr 28) = i.layout.scratch.base
  header : u.readReg64 .x21 = i.layout.header.base
  chosen : u.readReg64 (.gpr 22) = (chosenSlot i).base

structure SampleCall (l : LinkLayout) (s : State) (i : Input) (j : Nat) (d : Sample)
    (backPC : BitVec 64) (u : State) : Prop extends Sending s i j u where
  pc : u.pc = target l s.pc d.edge
  back : u.readReg64 .lr = s.pc + backPC
  source : u.readReg64 .x0 = i.layout.state
  dest : callerOutputRegion u = d.region i

theorem HeaderActive.iv (h : HeaderActive s i j v) (ip : v.pc = s.pc + 276)
    (selected : v.readReg64 .x0 = (chosenSlot i).base)
    (first : v.mem.canWrite ((chosenSlot i).base + 104) 8 = true)
    (second : (withCounter i v.mem).canWrite (i.layout.header.base + 32) 8 = true)
    (l : LinkLayout) :
    SampleCall l s i j .iv 312 (invokeSite l .drawIV v) ∧
    (invokeSite l .drawIV v).mem = flagged i v.mem := by
  unfold withCounter at second
  rw [← selected] at first second
  rw [← h.header] at second
  obtain ⟨pc,live,sp,work,slot,state,header,chosen,mem,a,b,c⟩ := draw_iv v first second
  have pos : (runDecoded (drawArgs .iv) v).pc = s.pc + 308 := by rw [pc,ip,BitVec.add_assoc]; rfl
  rw [h.header] at b mem
  rw [selected] at mem
  have call : runDecoded (block l (.call .drawIV)) (runDecoded (drawArgs .iv) v) =
      ((runDecoded (drawArgs .iv) v).writeReg64 .lr
        ((runDecoded (drawArgs .iv) v).pc + 4)).setPC (target l s.pc .drawIV) :=
    call_effect l .drawIV s.pc _ pos
  have args : block l (.args .drawIV) = drawArgs .iv := draw_decoded l .iv
  rw [invokeSite,args,call]
  generalize runDecoded (drawArgs .iv) v = z at *
  refine ⟨⟨⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,work.trans h.work,
    header.trans h.header,chosen.trans selected⟩,rfl,?_,a.trans h.state,?_⟩,mem⟩
  · change z.pc + 4 = s.pc + 312
    rw [pos,BitVec.add_assoc]; rfl
  · change Crypto.Baseline.Region.mk (z.readReg64 .x1) (z.readReg64 .x2).toNat = _
    rw [b,c]
    rfl

theorem Sending.suffix (h : Sending s i j v) (ip : v.pc = s.pc + 344)
    (l : LinkLayout) :
    SampleCall l s i j .suffix 360 (invokeSite l .drawTail v) ∧
    (invokeSite l .drawTail v).mem = v.mem := by
  obtain ⟨pc,live,mem,sp,work,slot,state,header,chosen,a,b,c⟩ := draw_suffix v
  have pos : (runDecoded (drawArgs .suffix) v).pc = s.pc + 356 := by rw [pc,ip,BitVec.add_assoc]; rfl
  rw [h.header] at b
  have call : runDecoded (block l (.call .drawTail)) (runDecoded (drawArgs .suffix) v) =
      ((runDecoded (drawArgs .suffix) v).writeReg64 .lr
        ((runDecoded (drawArgs .suffix) v).pc + 4)).setPC (target l s.pc .drawTail) :=
    call_effect l .drawTail s.pc _ pos
  have args : block l (.args .drawTail) = drawArgs .suffix := draw_decoded l .suffix
  rw [invokeSite,args,call]
  generalize runDecoded (drawArgs .suffix) v = z at *
  refine ⟨⟨⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,work.trans h.work,
    header.trans h.header,chosen.trans h.chosen⟩,rfl,?_,a.trans h.state,?_⟩,mem⟩
  · change z.pc + 4 = s.pc + 360
    rw [pos,BitVec.add_assoc]; rfl
  · change Crypto.Baseline.Region.mk (z.readReg64 .x1) (z.readReg64 .x2).toNat = _
    rw [b,c,show i.layout.header.base = i.layout.scratch.base + 1200 from rfl,BitVec.add_assoc]
    rfl

end Discv5.OnWhoareyou.ARM64
