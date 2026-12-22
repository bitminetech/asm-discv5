import ImportedProofs.Secp256k1Sign.WhoOffer
import ImportedProofs.Secp256k1Sign.WhoAuthenticateARM64
import ImportedProofs.Secp256k1Sign.WhoCopyARM64
import ImportedProofs.Secp256k1Sign.WhoInstallARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}


structure HeaderActive (s : State) (i : Input) (j : Nat) (u : State) : Prop extends Active s i j u where
  header : u.readReg64 .x21 = i.layout.header.base

structure PointCopy (l : LinkLayout) (s : State) (i : Input) (j : Nat) (u : State) : Prop
    extends HeaderActive s i j u where
  pc : u.pc = target l s.pc .copyPoint
  back : continuation u = s.pc + 244
  dst : destination u = (outgoingPoint i).base
  src : source u = (pointArea i).base
  len : size u = 33

structure InstallEntry (l : LinkLayout) (s : State) (i : Input) (j : Nat) (u : State) : Prop
    extends HeaderActive s i j u where
  pc : u.pc = target l s.pc .install
  back : continuation u = s.pc + 276
  args : PutArgs i j u

theorem HeaderActive.copy_point (h : HeaderActive s i j v) (ip : v.pc = s.pc + 224)
    (l : LinkLayout) :
    PointCopy l s i j (invokeSite l .copyPoint v) ∧
    ∀ p, held i p → (invokeSite l .copyPoint v).mem.read8 p = v.mem.read8 p := by
  obtain ⟨pc,live,mem,sp,work,slot,state,ch,header,a,b,c⟩ := prepare_copy_point v
  rw [h.header,outgoing_base] at a
  rw [h.work] at b
  have pos : (runDecoded copyPointArgs v).pc = s.pc + 240 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : runDecoded (block l (.call .copyPoint)) (runDecoded copyPointArgs v) =
      ((runDecoded copyPointArgs v).writeReg64 .lr ((runDecoded copyPointArgs v).pc + 4)).setPC
        (target l s.pc .copyPoint) :=
    call_effect l .copyPoint s.pc _ pos
  rw [invokeSite,copy_point_decoded,call]
  generalize runDecoded copyPointArgs v = z at *
  refine ⟨⟨⟨⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,
    ch.trans h.challenge,work.trans h.work⟩,header.trans h.header⟩,
    rfl,?_,a,b,?_⟩,?_⟩
  · change z.pc + 4 = s.pc + 244
    rw [pos,BitVec.add_assoc]; rfl
  · change (z.readReg64 .x2).toNat = 33
    rw [c]; rfl
  · intro p _
    exact congrArg (fun m : Memory => m.read8 p) mem

theorem HeaderActive.install (h : HeaderActive s i j v) (ip : v.pc = s.pc + 244)
    (l : LinkLayout) :
    InstallEntry l s i j (invokeSite l .install v) ∧
    ∀ p, held i p → (invokeSite l .install v).mem.read8 p = v.mem.read8 p := by
  obtain ⟨pc,live,mem,sp,work,slot,state,ch,header,a,b,c,d,e⟩ := prepare_install v
  rw [h.work] at a d e
  rw [h.slot] at b c
  have pos : (runDecoded installArgs v).pc = s.pc + 272 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : runDecoded (block l (.call .install)) (runDecoded installArgs v) =
      ((runDecoded installArgs v).writeReg64 .lr ((runDecoded installArgs v).pc + 4)).setPC
        (target l s.pc .install) :=
    call_effect l .install s.pc _ pos
  rw [invokeSite,install_decoded,call]
  generalize runDecoded installArgs v = z at *
  refine ⟨⟨⟨⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,
    ch.trans h.challenge,work.trans h.work⟩,header.trans h.header⟩,
    rfl,?_,⟨a,b,c,d,e⟩⟩,?_⟩
  · change z.pc + 4 = s.pc + 276
    rw [pos,BitVec.add_assoc]; rfl
  · intro p _
    exact congrArg (fun m : Memory => m.read8 p) mem
theorem PointCopy.leave {tr} (h : PointCopy l s i j u)
    (entry : Entry u) (run : Completed u v tr) :
    HeaderActive s i j v ∧ v.pc = s.pc + 244 ∧
    Copied id u.mem.read8 v.mem.read8
      (outgoingPoint i).base (pointArea i).base 33 := by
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
  exact ⟨⟨⟨(congrArg State.sp abi.2).trans h.stack,run.2.2,(keep 19 (by decide)).trans h.slot,
    (keep 20 (by decide)).trans h.state,(keep 23 (by decide)).trans h.challenge,
    (keep 28 (by decide)).trans h.work⟩,(keep 21 (by decide)).trans h.header⟩,abi.1.trans h.back,copied⟩

theorem PointCopy.offer {pt k sig tr} (valid : i.layout.Valid i.send) (input : i.Valid)
    (w : waiting i = some j) (h : HeaderActive s i j u)
    (pc : u.pc = s.pc + 224)
    (cert : Certified i pt k sig u.mem)
    (entry : Entry (invokeSite l .copyPoint u))
    (run : Completed (invokeSite l .copyPoint u) v tr) :
    InstallEntry l s i j (invokeSite l .install v) ∧
    Offer i j pt k sig (invokeSite l .install v).mem := by
  obtain ⟨call,prior⟩ := h.copy_point pc l
  obtain ⟨active,ip,moved⟩ := call.leave entry run
  obtain ⟨put,after⟩ := active.install ip l
  exact ⟨put,cert.offer valid input w (point_move valid moved (fun _ _ _ _ eq => eq) prior after)⟩

end Discv5.OnWhoareyou.ARM64
