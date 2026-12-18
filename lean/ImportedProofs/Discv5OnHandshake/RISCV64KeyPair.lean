import ImportedProofs.Discv5OnHandshake.RISCV64KeyRun
import ImportedProofs.Discv5OnHandshake.RISCV64PartyRun

namespace Discv5.OnHandshake.RISCV64

open SendMessage (Layout)
open DeriveKeys.RISCV64 (Derived LinkLayout Public inputs buffers requirements_iff Log)
open Discv5.Copy.RISCV64 (Access SamePublic pointer sourcePointer count link)
open Crypto.RISCV64.SailPort

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {q q' : Pointers}
  {j : Nat} {s t u v : RegisterMachine} {k : LinkLayout} {i i' : Input}
  {side : Party} {p : Bucket.RISCV64.Placement}

theorem party_pair {xs ys : List Copy.RISCV64.Access}
    (call : AtChild base l q side.port s) (other : AtChild base l q' side.port u)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (work' : q'.work = l.scratch.base) (state' : q'.state = l.state)
    (left : Copied base l q side p s t xs)
    (right : Copied base l q' side p u v ys) : xs = ys := by
  obtain ⟨dst,src,len⟩ := party_args call work state
  obtain ⟨dst',src',len'⟩ := party_args other work' state'
  have publicArgs : SamePublic s u := by
    refine ⟨?_,?_,?_,call.sp.trans other.sp.symm,?_⟩ <;>
      simp [pointer,sourcePointer,count,link,dst,dst',src,src',len,len',call.link,other.link]
  exact (_root_.RISCV64.discv5_copy.equal.publicTrace _ _ _ _ _ _ _ _
    left.entry right.entry publicArgs left.run right.run).1

private theorem projected {c : DeriveKeys.RISCV64.Invocation k}
    (entry : c.world.entered = s) (call : AtChild base l q .derive s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (OnMessagePacket.challengeSlot l j).base) :
    c.cpu.pc = childPC base (targetChild .derive) ∧ c.cpu.reg 2 = OnMessagePacket.callSP l ∧
    c.cpu.reg 1 = sitePC base (resumeSite .derive) ∧ buffers c.cpu = keyBuffers l j := by
  subst s
  have pc := c.world.entry.regs.pc
  have sp : (c.world.entered.regs.get? .x2).map id = some (c.cpu.reg 2) := c.world.entry.regs.gprs 2
  have lr : (c.world.entered.regs.get? .x1).map id = some (c.cpu.reg 1) := c.world.entry.regs.gprs 1
  rw [Option.map_id,id_eq] at sp lr
  exact ⟨Option.some.inj (pc.symm.trans call.pc),Option.some.inj (sp.symm.trans call.sp),
    Option.some.inj (lr.symm.trans call.link),key_arguments call work state slot c.world.entry.regs⟩

/-- Only the public peer encoding and the disclosed success status are
    compared here. The private scalar, challenge and IDs may differ. -/
theorem key_pair {xs ys : Log}
    (call : AtChild base l q .derive s) (other : AtChild base l q' .derive u)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (work' : q'.work = l.scratch.base) (state' : q'.state = l.state)
    (slot : q.slot = (OnMessagePacket.challengeSlot l j).base)
    (slot' : q'.slot = (OnMessagePacket.challengeSlot l j).base)
    (publicData : DeriveKeys.Disclosure (derivation i j) (derivation i' j))
    (left : Derived k base l q i j p s t xs)
    (right : Derived k base l q' i' j p u v ys) : xs = ys := by
  obtain ⟨a,entry,data,run,first⟩ := left.model
  obtain ⟨b,entry',data',run',second⟩ := right.model
  have pub : Public a.cpu b.cpu := by
    obtain ⟨pc,sp,lr,args⟩ := projected (c := a) entry call work state slot
    obtain ⟨pc',sp',lr',args'⟩ := projected (c := b) entry' other work' state' slot'
    exact ⟨pc.trans pc'.symm,sp.trans sp'.symm,lr.trans lr'.symm,args.trans args'.symm,
      by rw [data,data']; exact publicData⟩
  have proof := requirements_iff.mp _root_.RISCV64.discv5_derive_keys.equal k
  exact (proof.publicTrace a b _ _ _ _ _ _ _ _ run run' pub).2 _ _ first second

end Discv5.OnHandshake.RISCV64
