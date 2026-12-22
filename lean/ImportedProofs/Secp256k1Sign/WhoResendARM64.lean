import ImportedProofs.Secp256k1Sign.WhoResend
import Equal.Discv5RequestsResendARM64

namespace Discv5.OnWhoareyou.ARM64

open Discv5.Baseline
open Discv5.RequestsResend (Releases)
open Discv5.RequestsResend.ARM64
open RequestDispatch (record)
open Arm64

set_option maxRecDepth 44000
set_option maxHeartbeats 3200000

theorem resend_pair {l : SendMessage.Layout}
    {i k : SendMessage.Input} {j : Fin 32} {code : Address → Prop} {s u : State}
    (c : Driver l i j code s) (d : Driver l k j code u)
    (left : Boundary c) (right : Boundary d) (pub : Comparable c d) :
    ∃ es v w, Execution c es v ∧ Execution d es w ∧ es.length ≤ 354 ∧
      ResultState l i j code s v ∧ ResultState l k j code u w ∧
      Settlement c es v ∧ Settlement d es w ∧
      Releases l code (RequestsResend.reference s.mem l i (record l j.val).base)
        (RequestsResend.reference u.mem l k (record l j.val).base)
        s.mem u.mem v.mem w.mem := by
  have eq := ARM64.discv5_requests_resend.equal
  obtain ⟨⟨es,v,run⟩,limit⟩ := eq.termination l i j code s c left
  obtain ⟨fs,w,other⟩ := (eq.termination l k j code u d right).1
  have same := eq.publicTrace l i k j code s u c d left right pub es fs v w run other
  subst fs
  obtain ⟨a,b⟩ := eq.reference l i j code s c left es v run
  obtain ⟨e,f⟩ := eq.reference l k j code u d right es w other
  exact ⟨es,v,w,run,other,(limit es v run).1,a,e,b,f,
    eq.disclosure l i k j code s u c d left right pub es es v w run other⟩

end Discv5.OnWhoareyou.ARM64
