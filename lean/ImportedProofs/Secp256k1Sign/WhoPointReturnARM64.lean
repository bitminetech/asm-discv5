import ImportedProofs.Secp256k1Sign.WhoPointEntryARM64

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

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.RecordBuild.ARM64 (observation)
open Discv5.RecordChange.ARM64 (linear)

def pointEvents (l : LinkLayout) (x y : State) :=
  invokeEvents l .publicKey x ++ [decodedEvents (block l (.test .key)) y]

def pointView (l : LinkLayout) (s : State) (i : Input) :=
  let frameSP := s.sp - 96
  [linear (s.pc + 88) frameSP [[],[],[],[]],
   [observation (s.pc + 104) (target l s.pc .publicKey) frameSP frameSP],
   [observation (s.pc + 108) (s.pc + if (publicKey (ephemeral i)).isSome then 112 else 556)
     frameSP frameSP]]

theorem point_view (ip : x.pc = s.pc + 88) (sp : x.sp = s.sp - 96)
    (ret : y.pc = s.pc + 108) (stack : y.sp = s.sp - 96)
    (test : runDecoded (block l (.test .key)) y =
      y.setPC (s.pc + if (publicKey (ephemeral i)).isSome then 112 else 556)) :
    pointEvents l x y = pointView l s i := by
  have pc : (runDecoded publicArgs x).pc = s.pc + 104 := by
    rw [(public_key x).1,ip,BitVec.add_assoc]
    rfl
  have top := (public_key x).2.2.2.1
  have pos (v : State) (p : BitVec 64) : (v.setPC p).pc = p := rfl
  have same (v : State) (p : BitVec 64) : (v.setPC p).sp = v.sp := rfl
  rw [pointEvents,invokeEvents,point_events,public_decoded,call_events _ _ s.pc _ pc,pc,top,
    ip,sp,key_events,test,pos,same,ret,stack]
  rfl

theorem ScalarStart.events (h : ScalarStart l s i j sha copy calls u)
    (run : Sampled l s i j sha copy calls u x y xs tr) :
    pointEvents l x y = pointView l s i := by
  obtain ⟨draw,point,key,test,active,_⟩ := run
  obtain ⟨_,_,_,link,abi,live⟩ := draw
  have after := h.site.toActive.draw_return abi live
  exact point_view (link.trans h.site.back) after.stack (key.pc.trans point.back) active.stack test

theorem pointView.same (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : ControlPublic i k)
    (w : waiting i = some j) : pointView l s i = pointView l t k := by
  unfold pointView
  rw [pc,sp,pub.drawn j w]

end Discv5.OnWhoareyou.ARM64
