import ImportedProofs.Secp256k1Sign.WhoCompleted
import ImportedProofs.Secp256k1Sign.WhoRebaseRISCV64

noncomputable section

namespace Discv5.OnWhoareyou.RISCV64

open Discv5.Baseline
open Discv5.RequestsResend (Releases)
open Discv5.RequestsResend.RISCV64
open RequestDispatch (record)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.PacketEncode.RISCV64 (ramView)

set_option maxRecDepth 44000
set_option maxHeartbeats 3200000

open EthLibIdentity.Networking.Discv5 (SessionKeys)
open RequestsResend (Counts)

theorem scan_pair {p : Placement} {base : Address} {i r : Input}
    {key key' : SessionKeys} {out out' : PacketEncode.Output} {buf buf' : _root_.Arm64.Memory}
    {j : Fin 32} {code : Address → Prop} {s u : Machine}
    (c : Driver p base i.layout (forwarded i key out) j code s)
    (d : Driver p base i.layout (forwarded r key' out') j code u)
    (left : Boundary c) (right : Boundary d)
    (post : Posted i j key out buf (ramView p s)) (other : Posted r j key' out' buf' (ramView p u))
    (vi : i.layout.Valid i.send) (vr : r.layout.Valid r.send)
    (ci : Counts i.layout i.mem) (cr : Counts r.layout r.mem)
    (pub : ResendPublic i r j (forwarded i key out) (forwarded r key' out'))
    (sp : Bucket.RISCV64.stackPointer s = Bucket.RISCV64.stackPointer u)
    (bind : ∀ j, (c j).bind = (d j).bind) :
    ∃ es v w, Execution c es v ∧ Execution d es w ∧ es.length ≤ 354 ∧
      ResultState i.layout (forwarded i key out) j code p s v ∧
      ResultState i.layout (forwarded r key' out') j code p u w ∧
      Settlement c es v ∧ Settlement d es w ∧
      CompletedScan i j key out code (ramView p s) (ramView p v) ∧
      CompletedScan r j key' out' code (ramView p u) (ramView p w) ∧
      Releases i.layout code (RequestsResend.reference i.mem i.layout (forwarded i key out) (request i j.val))
        (RequestsResend.reference r.mem r.layout (forwarded r key' out') (request r j.val))
        (ramView p s) (ramView p u) (ramView p v) (ramView p w) := by
  have f := post.answer.toResendView
  have g := other.answer.toResendView
  have same : Comparable c d := by
    refine ⟨sp,pub.flags f g,?_,?_,fun _ => pub.message f g ci cr,
      fun a hit => ⟨pub.send_choice f g ci cr hit,bind a⟩⟩
    · intro a
      have eq := ((f.nodes a).trans (pub.nodes a)).trans (g.nodes a).symm
      rwa [← pub.layout] at eq
    · intro a
      have eq := ((f.endpoints a).trans (pub.endpoints a)).trans (g.endpoints a).symm
      rwa [← pub.layout] at eq
  obtain ⟨es,v,w,run,run',lim,res,res',paid,paid',release⟩ := resend_pair c d left right same
  refine ⟨es,v,w,run,run',lim,res,res',paid,paid',post.completed vi ci res.effect,other.completed vr cr ?_,?_⟩
  · have effect := res'.effect
    rw [pub.layout] at effect
    exact effect
  · rw [← f.emissions ci,← g.emissions cr]
    unfold request
    rw [← pub.layout]
    exact release

end Discv5.OnWhoareyou.RISCV64
