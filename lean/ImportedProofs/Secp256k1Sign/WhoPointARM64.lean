import ImportedProofs.Secp256k1Sign.WhoScalarARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Init.ARM64.KeyCall
open Discv5.Random.ARM64 (callerOutputRegion callerStackRegion)

set_option maxRecDepth 42000
set_option maxHeartbeats 3200000
attribute [local irreducible] keyContext publicKey ephemeral

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}

structure PointCall (l : LinkLayout) (s : State) (i : Input) (j : Nat) (u : State) : Prop
    extends Active s i j u where
  key : Entry (target l s.pc .publicKey) u (keyContext i)
  back : u.readReg64 .lr = s.pc + 108
  secret : u.readReg64 .x0 = i.layout.scratch.base + 13096
  output : u.readReg64 .x1 = i.layout.scratch.base + 13128

theorem DrawKey.point {held} (h : DrawKey l s i j u) (abi : ModeledCPUABI u v)
    (live : v.status = .Running) (link : v.pc = u.readReg64 .lr)
    (eff : Sample.key.Effect i held (callerStackRegion u) u.mem v.mem)
    (ok : Ready (target l s.pc .publicKey) (invokeSite l .publicKey v)) :
    PointCall l s i j (invokeSite l .publicKey v) ∧ (invokeSite l .publicKey v).mem = v.mem := by
  have g := h.toActive.draw_return abi live
  obtain ⟨pc,live',mem,sp,work,slot,state,ch,a,b⟩ := public_key v
  have pos : (runDecoded publicArgs v).pc = s.pc + 104 := by
    rw [pc,link,h.back,BitVec.add_assoc]
    rfl
  rw [g.work] at a b
  have call : runDecoded (block l (.call .publicKey)) (runDecoded publicArgs v) =
      ((runDecoded publicArgs v).writeReg64 .lr
        ((runDecoded publicArgs v).pc + 4)).setPC (target l s.pc .publicKey) :=
    call_effect l .publicKey s.pc _ pos
  rw [invokeSite,public_decoded,call] at ok ⊢
  generalize runDecoded publicArgs v = z at *
  refine ⟨⟨⟨sp.trans g.stack,live'.trans live,slot.trans g.slot,state.trans g.state,
    ch.trans g.challenge,work.trans g.work⟩,⟨rfl,?_,ok⟩,?_,a,b⟩,mem⟩
  · apply eff.to_key
    intro n _
    change z.mem.read8 (z.readReg64 .x0 + _) = _
    rw [mem,a]
  · change z.pc + 4 = s.pc + 108
    rw [pos,BitVec.add_assoc]
    rfl

theorem PointCall.together (a : PointCall l s i j u) (b : PointCall l t k j v)
    (pub : SearchPublic i k) (pc : s.pc = t.pc) (sp : s.sp = t.sp) : Together u v := by
  refine ⟨by rw [a.stack,b.stack,sp],?_,by rw [a.back,b.back,pc]⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl
  · exact a.secret.trans (by rw [pub.context]; exact b.secret.symm)
  · exact a.output.trans (by rw [pub.context]; exact b.output.symm)

end Discv5.OnWhoareyou.ARM64
