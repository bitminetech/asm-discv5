import ImportedProofs.Secp256k1Sign.WhoPlain
import ImportedProofs.Secp256k1Sign.WhoIncludeARM64
import ImportedProofs.Secp256k1Sign.WhoMessageARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.SendMessage.ARM64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}


structure MessageCall (l : LinkLayout) (s : State) (i : Input) (j : Nat) (u : State) : Prop
    extends Sending s i j u where
  pc : u.pc = target l s.pc .message
  back : u.readReg64 .lr = s.pc + 432
  ctx : u.readReg64 .x0 = i.layout.scratch.base
  addr : u.readReg64 .x1 = request i j

theorem Sending.message (h : Sending s i j v) (ip : v.pc = s.pc + 420)
    (l : LinkLayout) :
    MessageCall l s i j (invokeSite l .message v) ∧
    ∀ p, held i p → (invokeSite l .message v).mem.read8 p = v.mem.read8 p := by
  obtain ⟨pc,live,mem,sp,work,slot,state,_,header,ch,a,b⟩ := prepare_message v
  have pos : (runDecoded messageArgs v).pc = s.pc + 428 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : runDecoded (block l (.call .message)) (runDecoded messageArgs v) =
      ((runDecoded messageArgs v).writeReg64 .lr ((runDecoded messageArgs v).pc + 4)).setPC
        (target l s.pc .message) :=
    call_effect l .message s.pc _ pos
  rw [invokeSite,message_decoded,call]
  generalize runDecoded messageArgs v = z at *
  refine ⟨⟨⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,
    work.trans h.work,header.trans h.header,ch.trans h.chosen⟩,
    rfl,?_,a.trans h.work,b.trans h.slot⟩,?_⟩
  · change z.pc + 4 = s.pc + 432
    rw [pos,BitVec.add_assoc]; rfl
  · intro p _
    exact congrArg (fun m : Memory => m.read8 p) mem

variable {pt : Vector UInt8 33} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
    {sig : ByteArray}

theorem Sending.skip_record (h : Sending s i j v) (data : Comparing i pt keys sig v.mem)
    (ip : v.pc = s.pc + (if older i then 400 else 420))
    (no : older i = false) :
    Sending s i j v ∧ v.pc = s.pc + 420 ∧ ForMessage i pt keys sig v.mem :=
  ⟨h,by simpa only [no,Bool.false_eq_true,if_false] using ip,data.skip no⟩

theorem RecordCopy.include_record {tr}
    (h : RecordCopy l s i j u) (data : Comparing i pt keys sig v.mem)
    (valid : i.layout.Valid i.send) (input : i.Valid) (yes : older i = true)
    (prior : ∀ q, held i q → u.mem.read8 q = (markedRecord i v.mem).read8 q)
    (entry : Copy.ARM64.Entry u) (run : Copy.ARM64.Completed u t tr) :
    Sending s i j t ∧ t.pc = s.pc + 420 ∧ ForMessage i pt keys sig t.mem := by
  obtain ⟨active,ip,moved⟩ := h.leave entry run
  exact ⟨active,ip,data.include_record valid input yes moved (fun _ _ _ _ eq => eq) prior
    (fun _ _ => rfl)⟩

theorem Sending.to_message (h : Sending s i j v) (ip : v.pc = s.pc + 420)
    (data : ForMessage i pt keys sig v.mem)
    (valid : i.layout.Valid i.send) (input : i.Valid) (w : waiting i = some j)
    (l : LinkLayout) :
    let u := invokeSite l .message v
    MessageCall l s i j u ∧ MessageArgs i j u ∧ ForMessage i pt keys sig u.mem := by
  obtain ⟨call,same⟩ := h.message ip l
  have kept := data.keep (n := (invokeSite l .message v).mem) valid input same
  exact ⟨call,⟨kept.state.message valid input w,call.ctx,call.addr⟩,kept⟩

end Discv5.OnWhoareyou.ARM64
