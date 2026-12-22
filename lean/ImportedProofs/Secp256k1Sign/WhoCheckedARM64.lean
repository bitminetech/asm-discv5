import ImportedProofs.Secp256k1Sign.WhoPointReturnARM64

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



variable {ts : List RequestFind.ARM64.Access}

structure AnswerEntry (l : LinkLayout)
    (s : State) (i : Input) (j : Nat) (sha copy : BitVec 64) (calls : BranchWords) : Prop where
  opening : Opening l s i
  wait : waiting i = some j
  access : ∀ t ts, Arrived l s i t ts →
    (dispatch l i t).mem.canRead (i.layout.scratch.base + 8) 8 = true ∧
    KeyGrants l s i j sha copy calls (drawEntry l (dispatch l i t))

structure Checked (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (sha copy : BitVec 64) (calls : BranchWords) (t x y : State) (ts : List RequestFind.ARM64.Access)
    (xs tr : List InstructionObservation) : Prop where
  arrived : Arrived l s i t ts
  start : ScalarStart l s i j sha copy calls (drawEntry l (dispatch l i t))
  sampled : Sampled l s i j sha copy calls (drawEntry l (dispatch l i t)) x y xs tr
  actions : PacketEncode.SameBytes i.mem y.mem i.layout.actions

def keyEvents (l : LinkLayout) (i : Input) (s t x y : State) :=
  prefixEvents l i s t ++ invokeEvents l .drawKey (dispatch l i t) ++ pointEvents l x y

theorem Checked.same {T X Y : State}
    (h : Checked l s i j sha copy calls t x y ts xs tr)
    (h' : Checked l u k j sha copy calls T X Y ts xs tr)
    (left : AnswerEntry l s i j sha copy calls) (right : AnswerEntry l u k j sha copy calls)
    (pc : s.pc = u.pc) (sp : s.sp = u.sp) (pub : ControlPublic i k) :
    keyEvents l i s t x y = keyEvents l k u T X Y ∧
      y.readReg64 .x0 = Y.readReg64 .x0 := by
  have prefixEq := h.arrived.same h'.arrived left.opening right.opening pc sp pub.toSearchPublic
  have callEq := draw_same l h.arrived.gate h'.arrived.gate left.wait pub.toSearchPublic pc sp
    (left.access _ _ h.arrived).1 (right.access _ _ h'.arrived).1
  have pointEq := pointView.same (l := l) pc sp pub left.wait
  constructor
  · rw [keyEvents,keyEvents,prefixEq,callEq,h.start.events h.sampled,h'.start.events h'.sampled,pointEq]
  · exact (h.sampled.2.2.2.2.2.pair h'.sampled.2.2.2.2.2 pub left.wait).1

theorem AnswerEntry.pair
    (left : AnswerEntry l s i j sha copy calls) (right : AnswerEntry l u k j sha copy calls)
    (pc : s.pc = u.pc) (sp : s.sp = u.sp) (pub : ControlPublic i k) :
    ∃ t x y T X Y ts xs tr, Checked l s i j sha copy calls t x y ts xs tr ∧
      Checked l u k j sha copy calls T X Y ts xs tr ∧ ts.length ≤ 3192 ∧ tr.length ≤ budget ∧
      keyEvents l i s t x y = keyEvents l k u T X Y ∧ y.readReg64 .x0 = Y.readReg64 .x0 := by
  obtain ⟨t,T,ts,one,two,limit,_⟩ := left.opening.pair right.opening pc sp pub.toSearchPublic
  obtain ⟨read,first⟩ := left.access _ _ one
  obtain ⟨read',second⟩ := right.access _ _ two
  obtain ⟨x0,same⟩ := one.scalar left.opening left.wait rfl read first
  obtain ⟨x1,same'⟩ := two.scalar right.opening right.wait rfl read' second
  obtain ⟨x,y,X,Y,xs,tr,d,e,bound,_⟩ := x0.pair x1 pc sp pub
  have h : Checked l s i j sha copy calls t x y ts xs tr :=
    ⟨one,x0,d,same.trans (x0.actions d)⟩
  have h' : Checked l u k j sha copy calls T X Y ts xs tr :=
    ⟨two,x1,e,same'.trans (x1.actions e)⟩
  exact ⟨t,x,y,T,X,Y,ts,xs,tr,h,h',limit,bound,h.same h' left right pc sp pub⟩

end Discv5.OnWhoareyou.ARM64
