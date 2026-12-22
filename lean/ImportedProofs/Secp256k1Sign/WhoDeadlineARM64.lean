import ImportedProofs.Secp256k1Sign.WhoDeadline
import ImportedProofs.Secp256k1Sign.WhoNonceCopyARM64
import ImportedProofs.Secp256k1Sign.WhoResendARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.SendMessage.ARM64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}


structure ResendCall (l : LinkLayout) (s : State) (i : Input) (j : Nat) (u : State) : Prop
    extends Sending s i j u where
  pc : u.pc = target l s.pc .resend
  back : u.readReg64 .lr = s.pc + 556
  ctx : u.readReg64 .x0 = i.layout.scratch.base
  addr : u.readReg64 .x1 = request i j

theorem Sending.resend (h : Sending s i j v) (ip : v.pc = s.pc + 524)
    (access0 : v.mem.canWrite (v.readReg64 .x19 + 124) 1 = true)
    (access1 : (v.mem.write8 (v.readReg64 .x19 + 124) 2).canRead (v.readReg64 (.gpr 28) + 24) 8 = true)
    (access2 : (v.mem.write8 (v.readReg64 .x19 + 124) 2).canWrite (v.readReg64 .x19 + 128) 8 = true)
    (l : LinkLayout) :
    ResendCall l s i j (invokeSite l .resend v) ∧
    ∀ p, held i p ∨ i.layout.actions.Contains p → (invokeSite l .resend v).mem.read8 p = (stamped i j v.mem).read8 p := by
  obtain ⟨pc,live,mem,sp,work,slot,state,_,header,ch,a,b⟩ := prepare_resend v access0 access1 access2
  rw [h.slot,h.work] at mem
  have pos : (runDecoded resendArgs v).pc = s.pc + 552 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : runDecoded (block l (.call .resend)) (runDecoded resendArgs v) =
      ((runDecoded resendArgs v).writeReg64 .lr ((runDecoded resendArgs v).pc + 4)).setPC
        (target l s.pc .resend) :=
    call_effect l .resend s.pc _ pos
  rw [invokeSite,resend_decoded,call]
  generalize runDecoded resendArgs v = z at *
  refine ⟨⟨⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,
    work.trans h.work,header.trans h.header,ch.trans h.chosen⟩,
    rfl,?_,a.trans h.work,b.trans h.slot⟩,?_⟩
  · change z.pc + 4 = s.pc + 556
    rw [pos,BitVec.add_assoc]; rfl
  · intro p _
    exact congrArg (fun m : Memory => m.read8 p) mem

variable {idx : Fin 32} {out : PacketEncode.Output} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
    {code : Crypto.Baseline.Address → Prop}

theorem NonceCopy.post {tr} (h : NonceCopy l s i idx.val u)
    (g : RequestDispatch.Space i.layout i.send code)
    (input : i.Valid) (w : waiting i = some idx.val) (counts : RequestsResend.Counts i.layout i.mem)
    (data : Sealed i keys out u.mem)
    (queue : QueueResult i.mem u.mem i.layout i.send out.wire)
    (entry : Copy.ARM64.Entry u) (run : Copy.ARM64.Completed u v tr)
    (access0 : v.mem.canWrite (v.readReg64 .x19 + 124) 1 = true)
    (access1 : (v.mem.write8 (v.readReg64 .x19 + 124) 2).canRead (v.readReg64 (.gpr 28) + 24) 8 = true)
    (access2 : (v.mem.write8 (v.readReg64 .x19 + 124) 2).canWrite (v.readReg64 .x19 + 128) 8 = true) :
    let t := invokeSite l .resend v
    ResendCall l s i idx.val t ∧ Posted i idx keys out u.mem t.mem := by
  obtain ⟨active,ip,moved⟩ := h.leave entry run
  obtain ⟨call,keep⟩ := active.resend ip access0 access1 access2 l
  have copy := moved.nonce (i := i) (j := idx) (m := u.mem) (n := v.mem) g
    (fun _ _ _ _ eq => eq)
  have posted := data.stamp g input w counts queue copy
  exact ⟨call,posted.keep g.valid input w counts keep⟩

end Discv5.OnWhoareyou.ARM64
