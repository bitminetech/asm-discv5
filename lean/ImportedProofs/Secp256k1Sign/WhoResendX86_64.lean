import ImportedProofs.Secp256k1Sign.WhoResend
import Equal.Discv5RequestsResendX86_64

namespace Discv5.OnWhoareyou.X86_64

open Discv5.Baseline
open Discv5.RequestsResend (Releases)
open Discv5.RequestsResend.X86_64
open RequestDispatch (record)
open X86
open Crypto.X86_64 (byteView)

set_option maxRecDepth 44000
set_option maxHeartbeats 3200000

theorem resend_pair {auth aux : MsgFinish.X86_64.Authority} {l : SendMessage.Layout}
    {i k : SendMessage.Input} {j : Fin 32} {code : Address → Prop} {s u : Cpu}
    (c : Driver l i j code s) (d : Driver l k j code u)
    (left : Boundary auth c) (right : Boundary aux d) (pub : Comparable c d) :
    ∃ es v w, Execution c es v ∧ Execution d es w ∧ es.length ≤ 354 ∧
      ResultState l i j code s v ∧ ResultState l k j code u w ∧
      Settlement auth c es v ∧ Settlement aux d es w ∧
      Releases l code (RequestsResend.reference (byteView s.mem) l i (record l j.val).base)
        (RequestsResend.reference (byteView u.mem) l k (record l j.val).base)
        (byteView s.mem) (byteView u.mem) (byteView v.mem) (byteView w.mem) := by
  have eq := X86_64.discv5_requests_resend.equal
  obtain ⟨⟨es,v,run⟩,limit⟩ := eq.termination l i j code s auth c left
  obtain ⟨fs,w,other⟩ := (eq.termination l k j code u aux d right).1
  have same := eq.publicTrace l i k j code s u auth aux c d left right pub es fs v w run other
  subst fs
  obtain ⟨a,b⟩ := eq.reference l i j code s auth c left es v run
  obtain ⟨e,f⟩ := eq.reference l k j code u aux d right es w other
  exact ⟨es,v,w,run,other,(limit es v run).1,a,e,b,f,
    eq.disclosure l i k j code s u auth aux c d left right pub es es v w run other⟩

end Discv5.OnWhoareyou.X86_64
