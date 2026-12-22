import ImportedProofs.Secp256k1Sign.WhoResend
import Equal.Discv5RequestsResendRISCV64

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

theorem resend_pair {p : Placement} {base : Address} {l : SendMessage.Layout}
    {i k : SendMessage.Input} {j : Fin 32} {code : Address → Prop} {s u : Machine}
    (c : Driver p base l i j code s) (d : Driver p base l k j code u)
    (left : Boundary c) (right : Boundary d) (pub : Comparable c d) :
    ∃ es v w, Execution c es v ∧ Execution d es w ∧ es.length ≤ 354 ∧
      ResultState l i j code p s v ∧ ResultState l k j code p u w ∧
      Settlement c es v ∧ Settlement d es w ∧
      Releases l code (RequestsResend.reference (ramView p s) l i (record l j.val).base)
        (RequestsResend.reference (ramView p u) l k (record l j.val).base)
        (ramView p s) (ramView p u) (ramView p v) (ramView p w) := by
  have eq := RISCV64.discv5_requests_resend.equal
  obtain ⟨⟨es,v,run⟩,limit⟩ := eq.termination p base l i j code s c left
  obtain ⟨fs,w,other⟩ := (eq.termination p base l k j code u d right).1
  have same := eq.publicTrace p base l i k j code s u c d left right pub es fs v w run other
  subst fs
  obtain ⟨a,b⟩ := eq.reference p base l i j code s c left es v run
  obtain ⟨e,f⟩ := eq.reference p base l k j code u d right es w other
  exact ⟨es,v,w,run,other,(limit es v run).1,a,e,b,f,
    eq.disclosure p base l i k j code s u c d left right pub es es v w run other⟩

end Discv5.OnWhoareyou.RISCV64
