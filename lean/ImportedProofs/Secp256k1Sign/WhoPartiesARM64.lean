import ImportedProofs.Secp256k1Sign.WhoParties
import ImportedProofs.Secp256k1Sign.WhoDrewARM64
import ImportedProofs.Secp256k1Sign.WhoCopyARM64
import ImportedProofs.Secp256k1Sign.WhoPrepareARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout} {d : Party}

structure PartyCall (l : LinkLayout) (s : State) (i : Input) (j : Nat) (d : Party) (u : State) : Prop
    extends Active s i j u where
  pc : u.pc = target l s.pc d.edge
  back : continuation u = s.pc + BitVec.ofNat 64 (site d.edge + 4)
  dst : destination u = (d.dst i).base
  src : source u = d.src i j
  len : size u = 32

theorem Active.enter_party (h : Active s i j u)
    (pos : u.pc = s.pc + BitVec.ofNat 64 (site d.edge))
    (dst : u.readReg64 .x0 = (d.dst i).base)
    (src : u.readReg64 .x1 = d.src i j) (len : u.readReg64 .x2 = 32) :
    let v := runDecoded (block l (.call d.edge)) u
    PartyCall l s i j d v ∧ v.mem = u.mem := by
  have step : runDecoded (block l (.call d.edge)) u =
      (u.writeReg64 .lr (u.pc + 4)).setPC (target l s.pc d.edge) :=
    call_effect l d.edge s.pc u pos
  dsimp only
  rw [step]
  refine ⟨⟨⟨h.stack,h.live,h.slot,h.state,h.challenge,h.work⟩,rfl,?_,dst,src,?_⟩,rfl⟩
  · change u.pc + 4 = _
    rw [pos,BitVec.add_assoc,BitVec.ofNat_add]
    rfl
  · change (u.readReg64 .x2).toNat = 32
    rw [len]
    rfl

theorem Active.local_id (h : Active s i j v) (pc : v.pc = s.pc + 112) (l : LinkLayout) :
    PartyCall l s i j .initiator (invokeSite l .copyLocal v) ∧
    (invokeSite l .copyLocal v).mem = v.mem := by
  obtain ⟨pos,live,mem,sp,work,slot,state,ch,a,b,c⟩ := prepare_copy_local v
  rw [invokeSite,copy_local_decoded]
  generalize runDecoded copyLocalArgs v = z at *
  have active : Active s i j z :=
    ⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,
      ch.trans h.challenge,work.trans h.work⟩
  rw [h.work] at a
  rw [h.state] at b
  have ip : z.pc = s.pc + 128 := by rw [pos,pc,BitVec.add_assoc]; rfl
  have e := active.enter_party (l := l) (d := .initiator) ip a b c
  exact ⟨e.1,e.2.trans mem⟩

theorem Active.remote_id (h : Active s i j v) (pc : v.pc = s.pc + 132)
    (cursor : destination v = (localArea i).base + 32) (l : LinkLayout) :
    PartyCall l s i j .recipient (invokeSite l .copyRemote v) ∧
    (invokeSite l .copyRemote v).mem = v.mem := by
  obtain ⟨pos,live,mem,sp,work,slot,state,ch,a,b,c⟩ := prepare_copy_remote v
  rw [invokeSite,copy_remote_decoded]
  generalize runDecoded copyRemoteArgs v = z at *
  have active : Active s i j z :=
    ⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,
      ch.trans h.challenge,work.trans h.work⟩
  have dst : z.readReg64 .x0 = (remoteArea i).base := by
    rw [a,remote_offset i j]
    exact cursor
  have ip : z.pc = s.pc + 140 := by rw [pos,pc,BitVec.add_assoc]; rfl
  have e := active.enter_party (l := l) (d := .recipient) ip dst (b.trans h.slot) c
  exact ⟨e.1,e.2.trans mem⟩

theorem PartyCall.same (a : PartyCall l s i j d u) (b : PartyCall l t k j d v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : SearchPublic i k) : PublicEq u v := by
  obtain ⟨dst,src⟩ := d.same pub j
  exact ⟨by rw [a.pc,b.pc,pc],by rw [a.dst,b.dst,dst],by rw [a.src,b.src,src],
    by rw [a.len,b.len],by rw [a.stack,b.stack,sp],by rw [a.back,b.back,pc]⟩

theorem PartyCall.leave {tr} (h : PartyCall l s i j d u) (g : Loan i j)
    (entry : Entry u) (run : Completed u v tr) :
    Active s i j v ∧ v.pc = s.pc + BitVec.ofNat 64 (site d.edge + 4) ∧
    destination v = (d.dst i).base + 32 ∧ Move i u.mem v.mem (d.dst i) (d.src i j) := by
  have abi := _root_.ARM64.discv5_copy.equal.abi u v tr entry run
  have keep (r : BitVec 5) (lo : 18 ≤ r.toNat) : v.regs.read r = u.regs.read r := by
    have eq := congrArg (fun t : State => t.regs.read r) abi.2
    have a : r ≠ 0#5 := by intro e; subst r; contradiction
    have b : r ≠ 1#5 := by intro e; subst r; contradiction
    have c : r ≠ 2#5 := by intro e; subst r; contradiction
    have f : r ≠ 3#5 := by intro e; subst r; contradiction
    simpa [Copy.ARM64.kept,Arm64.RegFile.read,a,b,c,f] using eq
  have copied := copy_effect entry run h.len
  rw [h.dst,h.src] at copied
  have pointer := (_root_.ARM64.discv5_copy.equal.reference u v tr entry run).1
  rw [h.dst,h.len] at pointer
  exact ⟨⟨(congrArg State.sp abi.2).trans h.stack,run.2.2,(keep 19 (by decide)).trans h.slot,
    (keep 20 (by decide)).trans h.state,(keep 23 (by decide)).trans h.challenge,
    (keep 28 (by decide)).trans h.work⟩,abi.1.trans h.back,pointer,d.direct g copied⟩

end Discv5.OnWhoareyou.ARM64
