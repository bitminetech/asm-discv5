import ImportedProofs.Secp256k1Sign.WhoSenderARM64
import ImportedProofs.Secp256k1Sign.WhoLateARM64
import ImportedProofs.Secp256k1Sign.WhoIV

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.SendMessage.ARM64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}


structure CounterCall (l : LinkLayout) (s : State) (i : Input) (j : Nat) (u : State) : Prop
    extends Sending s i j u where
  pc : u.pc = target l s.pc .storeCounter
  back : u.readReg64 .lr = s.pc + 344
  dst : u.readReg64 .x0 = i.layout.nonce.base
  value : u.readReg64 .x1 = 1
  len : u.readReg64 .x2 = 4

theorem Sending.store_counter (h : Sending s i j v) (ip : v.pc = s.pc + 328)
    (l : LinkLayout) :
    CounterCall l s i j (invokeSite l .storeCounter v) ∧
    ∀ p, held i p → (invokeSite l .storeCounter v).mem.read8 p = v.mem.read8 p := by
  obtain ⟨pc,live,mem,sp,work,slot,state,_,header,ch,a,b,c⟩ := prepare_store_counter v
  rw [h.header,show i.layout.header.base = i.layout.scratch.base + 1200 from rfl,BitVec.add_assoc] at a
  have pos : (runDecoded storeCounterArgs v).pc = s.pc + 340 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : runDecoded (block l (.call .storeCounter)) (runDecoded storeCounterArgs v) =
      ((runDecoded storeCounterArgs v).writeReg64 .lr ((runDecoded storeCounterArgs v).pc + 4)).setPC
        (target l s.pc .storeCounter) :=
    call_effect l .storeCounter s.pc _ pos
  rw [invokeSite,store_counter_decoded,call]
  generalize runDecoded storeCounterArgs v = z at *
  refine ⟨⟨⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,
    work.trans h.work,header.trans h.header,ch.trans h.chosen⟩,
    rfl,?_,a,b,c⟩,?_⟩
  · change z.pc + 4 = s.pc + 344
    rw [pos,BitVec.add_assoc]; rfl
  · intro p _
    exact congrArg (fun m : Memory => m.read8 p) mem

end Discv5.OnWhoareyou.ARM64
