import ImportedProofs.Discv5SendMessage.X86_64Labels

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


def Event.steps : Event → Nat
  | .body tr => tr.length
  | .random tr => tr.length
  | .copy tr => tr.length
  | .find tr => tr.length
  | .storeBE tr => tr.length
  | .encode tr => tr.instructions
  | .send tr => tr.length

open Discv5.Random.X86_64

private theorem sha_length (base sha : Val) (s : Cpu) :
    (publicDigest base sha s).length = Crypto.X86_64.callSteps 40 := by
  rw [publicDigest,Crypto.X86_64.callEvents_length,message_size]

private theorem iteration_length (base sha : Val) (s : Cpu) {n : Nat}
    (pos : n ≠ 0) (bound : n ≤ 32) :
    (publicLoop base sha s 0 n).length ≤ Crypto.X86_64.callSteps 40 + 96 := by
  rw [publicLoop, dif_neg pos,min_eq_left bound]
  dsimp only
  rw [Nat.sub_self,publicLoop,dif_pos rfl]
  simp only [List.length_append,sha_length,iterationPrefix,publicTransfer,repeatEvents,
    List.length_map,List.length_range,min_eq_left bound,stageSites,tests,backs,clampSites,
    List.length_cons,List.length_nil]
  omega

def drawBound (_d : DrawSite) : Nat :=
  Crypto.X86_64.callSteps 40 + 128

variable {c : Context l i code} {initial : Cpu}

theorem draw_budget {d next e} (h : Observed c initial (.draw d next) e) :
    e.steps ≤ drawBound d := by
  cases h with
  | @draw s child t _ _ _ call _ step =>
    cases step with
    | @random _ _ events entry run =>
      have len : (Random.X86_64.output child).bytes = d.size :=
        congrArg Crypto.Baseline.Region.bytes call.dest
      have bound := iteration_length (childPC c.base .random) c.bind.sha child
        (Nat.ne_of_gt (draw_size d).1) (draw_size d).2.1
      rw [Event.steps,run.1,publicTrace,len,List.length_append,List.length_append]
      simp only [List.length_map,prologueSites,restoreSites,List.length_cons,List.length_nil,drawBound]
      omega

end Discv5.SendMessage.X86_64
