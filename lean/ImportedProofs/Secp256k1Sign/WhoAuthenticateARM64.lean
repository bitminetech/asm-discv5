import ImportedProofs.Secp256k1Sign.WhoPreserve
import ImportedProofs.Secp256k1Sign.WhoContextARM64
import ImportedProofs.Secp256k1Sign.WhoEmbeddedARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope)
open Discv5.SendMessage (Within Changes)
open Discv5.IDSign.ARM64 (callScope)

set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference

variable {s u v : State} {i : Input} {j : Nat} {l : LinkLayout} {pt : Vector UInt8 33}

structure SigningCall (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (u : State) : Prop extends Active s i j u where
  pc : u.pc = target l s.pc .sign
  back : u.readReg64 .lr = s.pc + 220
  header : u.readReg64 .x21 = i.layout.scratch.base + 1200
  args : Sign.Args i j pt u

theorem Active.sign (h : Active s i j v) (ip : v.pc = s.pc + 184)
    (data : SignData i j pt v.mem) (l : LinkLayout) :
    SigningCall l s i j pt (invokeSite l .sign v) ∧ (invokeSite l .sign v).mem = v.mem := by
  obtain ⟨pc,live,mem,sp,work,slot,state,ch,a,b,c,d,e,f⟩ := prepare_sign v
  rw [h.work] at c e f
  have pos : (runDecoded signArgs v).pc = s.pc + 216 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : runDecoded (block l (.call .sign)) (runDecoded signArgs v) =
      ((runDecoded signArgs v).writeReg64 .lr
        ((runDecoded signArgs v).pc + 4)).setPC (target l s.pc .sign) :=
    call_effect l .sign s.pc _ pos
  rw [invokeSite,sign_decoded,call]
  generalize runDecoded signArgs v = z at *
  have bytes : SignData i j pt z.mem := by rw [mem]; exact data
  refine ⟨⟨⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,
    ch.trans h.challenge,work.trans h.work⟩,rfl,?_,f,
    ⟨a.trans h.state,b.trans h.challenge,c,d.trans h.slot,e,bytes⟩⟩,mem⟩
  change z.pc + 4 = s.pc + 220
  rw [pos,BitVec.add_assoc]
  rfl

theorem SigningCall.leave {rc layout} {scope : BorrowScope} (h : SigningCall l s i j pt u)
    (r : IDSign.ARM64.Returned u v rc)
    (valid : i.layout.Valid i.send) (sub : Within (IDSign.ARM64.stack u) i.layout.stack)
    (seen : ∀ q, held i q → scope.protected q)
    (frame : ∀ q, scope.protected q → ¬(callScope layout u).exclusive q → v.mem.cells q = u.mem.cells q) :
    Active s i j v ∧ v.readReg64 .x21 = i.layout.scratch.base + 1200 ∧
    Signed i pt u.mem v.mem (v.readReg64 .x0) ∧ Changes (held i) u.mem v.mem (signatureArea i).Contains ∧
    runDecoded (block l (.test .signed)) v =
      v.setPC (s.pc + if (IDSign.reference (signing i pt)).isOk then 224 else 556) := by
  have called := Sign.branch h.args r l s.pc h.back
  have output : IDSign.ARM64.output u = signatureArea i := by
    rw [IDSign.ARM64.output,h.args.output]
    rfl
  refine ⟨⟨r.stack.trans h.stack,r.live,(r.saved 2).trans h.slot,(r.saved 3).trans h.state,
    (r.saved 6).trans h.challenge,(r.saved 11).trans h.work⟩,(r.saved 4).trans h.header,
    called.1,sign_frame valid sub ?_,called.2⟩
  intro p hp away off
  exact read8_of_cell p (frame p (seen p hp) (fun hit => hit.elim away (fun x => off (output ▸ x))))

end Discv5.OnWhoareyou.ARM64
