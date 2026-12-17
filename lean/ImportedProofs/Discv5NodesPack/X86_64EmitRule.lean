import ImportedProofs.Discv5NodesPack.X86_64After

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l code R I}

theorem emit_rule (o : Start l I R flag code initial) (w : Group l code initial flag r i (width r) (n+1) 29 s)
    (eq : feed I R n = prepare i (packet r))
    (host : ∃ v : l.Valid (feed I R n), NodesSend.X86_64.PackHost auth v (packet r) (c n) (emitCall initial.rip s)) :
    Total (Step c initial) (Audit auth c initial) (.emit n (packet r)) s
      (Inv l code initial flag (.repeat n r (after (prepare i (packet r))))) := by
  obtain ⟨path,sent⟩ := Group.emit o w
  have en := sent.entry o eq host
  let u := emitCall initial.rip s
  constructor
  · obtain ⟨ys,t,run⟩ := (links.send.termination auth l (feed I R n) (packet r) (loan l code) (c n) u en).1
    exact ⟨_,_,.send path rfl run⟩
  · intro e t run
    cases run with
    | send front len body =>
      obtain ⟨eq1,eq2⟩ := front.segment_unique path len
      rw [eq1] at body
      rw [eq2]
      exact ⟨.send sent.same en sent.target sent.args.sp body,sent.returned o eq en body⟩

end Discv5.NodesPack.X86_64
