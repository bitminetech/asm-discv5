import ImportedProofs.Secp256k1Sign.WhoKeyARM64
import ImportedProofs.Secp256k1Sign.WhoKeyBytes
import ImportedProofs.Secp256k1Sign.WhoGateARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Init.ARM64.KeyCall
open Discv5.Random.ARM64 (callerOutputRegion callerStackRegion)

set_option maxRecDepth 42000
set_option maxHeartbeats 3200000
attribute [local irreducible] keyContext publicKey ephemeral

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}

def invokeSite (l : LinkLayout) (e : Edge) (v : State) :=
  runDecoded (block l (.call e)) (runDecoded (block l (.args e)) v)

structure Active (s : State) (i : Input) (j : Nat) (u : State) : Prop where
  stack : u.sp = s.sp - 96
  live : u.status = .Running
  slot : u.readReg64 .x19 = request i j
  state : u.readReg64 .x20 = i.layout.state
  challenge : u.readReg64 (.gpr 23) = i.layout.scratch.base + 688
  work : u.readReg64 (.gpr 28) = i.layout.scratch.base

structure DrawKey (l : LinkLayout) (s : State) (i : Input) (j : Nat) (u : State) : Prop
    extends Active s i j u where
  pc : u.pc = target l s.pc .drawKey
  back : u.readReg64 .lr = s.pc + 88
  source : u.readReg64 .x0 = i.layout.state
  dest : callerOutputRegion u = Sample.key.region i

theorem Gate.draw (h : Gate s i v) (w : waiting i = some j)
    (read : v.mem.canRead (i.layout.scratch.base + 8) 8 = true) (l : LinkLayout) :
    DrawKey l s i j (invokeSite l .drawKey v) ∧ (invokeSite l .drawKey v).mem = v.mem := by
  rw [← h.work] at read
  obtain ⟨pc,live,mem,sp,work,slot,state,ch,a,b,c⟩ := draw_key v read
  have pos : (runDecoded (drawArgs .key) v).pc = s.pc + 84 := by
    rw [pc,h.pc,w,BitVec.add_assoc]
    rfl
  rw [h.work,h.pointer] at state
  rw [h.work] at ch work b
  have call : runDecoded (block l (.call .drawKey)) (runDecoded (drawArgs .key) v) =
      ((runDecoded (drawArgs .key) v).writeReg64 .lr
        ((runDecoded (drawArgs .key) v).pc + 4)).setPC (target l s.pc .drawKey) :=
    call_effect l .drawKey s.pc _ pos
  have args : block l (.args .drawKey) = drawArgs .key := draw_decoded l .key
  rw [invokeSite,args,call]
  generalize runDecoded (drawArgs .key) v = z at *
  refine ⟨⟨⟨sp.trans h.sp,live.trans h.live,slot.trans (h.slot j w),state,ch,work⟩,
    rfl,?_,a.trans state,?_⟩,mem⟩
  · change z.pc + 4 = s.pc + 88
    rw [pos,BitVec.add_assoc]
    rfl
  · change Crypto.Baseline.Region.mk (z.readReg64 .x1) (z.readReg64 .x2).toNat = _
    rw [b,c]
    rfl

theorem Active.draw_return (h : Active s i j u) (abi : ModeledCPUABI u v)
    (live : v.status = .Running) : Active s i j v :=
  ⟨abi.stack.trans h.stack,live,(congrFun abi.nonvolatile 1).trans h.slot,
    (congrFun abi.nonvolatile 2).trans h.state,(congrFun abi.nonvolatile 5).trans h.challenge,
    (congrFun abi.nonvolatile 10).trans h.work⟩

end Discv5.OnWhoareyou.ARM64
