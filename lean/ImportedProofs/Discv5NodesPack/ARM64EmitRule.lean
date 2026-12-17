import ImportedProofs.Discv5NodesPack.ARM64After

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {c : Driver l code R I}

theorem emit_rule (o : Start l I R flag code initial) (w : Group l code initial flag r i (width r) (n+1) 30 s)
    (eq : feed I R n = prepare i (packet r))
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true)
    (host : ∃ v : l.Valid (feed I R n), NodesSend.ARM64.PackHost v (packet r) (c n) (emitCall initial.pc s)) :
    Total (Step c initial) (Audit c initial) (.emit n (packet r)) s
      (Inv l code initial flag (.repeat n r (after (prepare i (packet r))))) := by
  obtain ⟨path,sent⟩ := Group.emit o w g
  have en := sent.entry o eq host
  let u := emitCall initial.pc s
  constructor
  · obtain ⟨ys,t,run⟩ := (links.send.termination l (feed I R n) (packet r) (loan l code) (c n) u en).1
    exact ⟨_,_,.send path rfl run⟩
  · intro e t run
    cases run with
    | send front len body =>
      obtain ⟨eq1,eq2⟩ := front.segment_unique path len
      rw [eq1] at body
      rw [eq2]
      exact ⟨.send sent.same en sent.target sent.args.sp body,sent.returned o eq en body⟩

end Discv5.NodesPack.ARM64
