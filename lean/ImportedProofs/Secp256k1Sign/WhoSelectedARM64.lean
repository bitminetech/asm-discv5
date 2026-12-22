import ImportedProofs.Secp256k1Sign.WhoSelected
import ImportedProofs.Secp256k1Sign.WhoIdentityARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Secp256k1.PublicKey.ARM64 (frame)
open Discv5.SendMessage (Within)
open Discv5.Init.ARM64.KeyCall (Return budget)
open Discv5.Random.ARM64 (BranchWords callerStackRegion)

set_option maxHeartbeats 3000000
set_option maxRecDepth 42000
attribute [local irreducible] keyContext publicKey ephemeral invokeSite

variable {s t u v x y : State} {l : LinkLayout} {i k : Input} {j : Nat}
  {sha copy : BitVec 64} {calls : BranchWords} {tr xs : List InstructionObservation}

structure ScalarStart (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (sha copy : BitVec 64) (calls : BranchWords) (u : State) : Prop where
  site : DrawKey l s i j u
  valid : i.layout.Valid i.send
  input : i.Valid
  w : waiting i = some j
  data : ∀ p, held i p → u.mem.read8 p = i.mem.read8 p
  stack : Within (callerStackRegion u) i.layout.stack
  grant : Random.ARM64.Entry (target l s.pc .drawKey) sha copy calls u
  next : ∀ v xs, Drew l s i sha copy calls u v xs →
    Init.ARM64.KeyCall.Ready (target l s.pc .publicKey) (invokeSite l .publicKey v) ∧
    Within (frame (invokeSite l .publicKey v)) i.layout.stack

def Sampled (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (sha copy : BitVec 64) (calls : BranchWords) (u x y : State)
    (xs tr : List InstructionObservation) : Prop :=
  Drew l s i sha copy calls u x xs ∧
  PointCall l s i j (invokeSite l .publicKey x) ∧
  Return (target l s.pc .publicKey) (invokeSite l .publicKey x) y (keyContext i) tr ∧
  runDecoded (block l (.test .key)) y =
    y.setPC (s.pc + (if (publicKey (ephemeral i)).isSome then 112 else 556)) ∧
  Active s i j y ∧ Selected i j y.mem (y.readReg64 .x0)

theorem ScalarStart.point (h : ScalarStart l s i j sha copy calls u)
    (draw : Drew l s i sha copy calls u x xs) :
    PointCall l s i j (invokeSite l .publicKey x) ∧ (invokeSite l .publicKey x).mem = x.mem := by
  have ready := (h.next _ _ draw).1
  obtain ⟨_,eff,_,link,abi,live⟩ := draw
  exact h.site.point abi live link eff ready

theorem ScalarStart.selected (h : ScalarStart l s i j sha copy calls u)
    (draw : Drew l s i sha copy calls u x xs)
    (key : Return (target l s.pc .publicKey) (invokeSite l .publicKey x) y (keyContext i) tr) :
    Sampled l s i j sha copy calls u x y xs tr := by
  obtain ⟨call,same⟩ := h.point draw
  obtain ⟨test,active,result⟩ := call.generated key h.valid (h.next _ _ draw).2
  exact ⟨draw,call,key,test,active,Selected.of_draw result h.valid h.input h.w h.stack h.data
    draw.2.1 (fun p _ => by rw [same])⟩

theorem ScalarStart.pair (a : ScalarStart l s i j sha copy calls u)
    (b : ScalarStart l t k j sha copy calls v) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (pub : ControlPublic i k) :
    ∃ x y x' y' xs tr, Sampled l s i j sha copy calls u x y xs tr ∧
      Sampled l t k j sha copy calls v x' y' xs tr ∧ tr.length ≤ budget ∧
      y.readReg64 .x0 = y'.readReg64 .x0 := by
  obtain ⟨x,x',xs,d,e⟩ := a.site.pair b.site pub.toSearchPublic pc sp a.valid b.valid a.input b.input
    a.data b.data a.stack b.stack a.grant b.grant
  have one := (a.point d).1
  have two := (b.point e).1
  have rhs := two.key
  rw [← pc] at rhs
  obtain ⟨tr,y,y',left,right,limit⟩ :=
    key_pair one.key rhs (one.together two pub.toSearchPublic pc sp) pub a.w
  rw [pc] at right
  have r := a.selected d left
  have r' := b.selected e right
  exact ⟨x,y,x',y',xs,tr,r,r',limit,(r.2.2.2.2.2.pair r'.2.2.2.2.2 pub a.w).1⟩

end Discv5.OnWhoareyou.ARM64
