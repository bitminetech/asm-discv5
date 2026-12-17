import ImportedProofs.Discv5NodesPack.X86_64Continue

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

structure ReadGrant (auth : MsgFinish.X86_64.Authority) (l : Layout) (code : Address → Prop)
    (initial : Cpu) (r : Request) (k : Nat) (rec : Record) (s : Cpu) : Prop where
  mapping : NodesSend.X86_64.RecordMapping auth (inspectCall initial.rip l r k rec (tested initial.rip (ix r k) r.hi s))
  text : ∀ q, (Discv5.Requirements.ResultRecord.X86_64.codeExtent (inspectCall initial.rip l r k rec (tested initial.rip (ix r k) r.hi s))).Contains q → code q

variable {rec : Record} {ok : Bool}

theorem read_rule (o : Start l I R flag code initial) (w : Group l code initial flag r i k n 15 s) (choice : Choice r k rec ok)
    (host : ReadGrant auth l code initial r k rec s) :
    Total (Step c initial) (Audit auth c initial) (.read (r.start+k) rec ok) s
      (Inv l code initial flag (following r i n k ok)) := by
  have input := w.here.mem.inputs
  obtain ⟨test,atRead⟩ := Group.select o w
  have site : loopTarget (ix r k) r.hi = 17 :=
    if_neg (Nat.not_le_of_lt (fits_next input.data.ready choice.fit))
  rw [site] at atRead
  obtain ⟨call,visit⟩ := Group.inspect o atRead choice.fit choice.atIndex
  have en := visit.args.enter o.space input.valid host.mapping
  let u := (inspectCall initial.rip l r k rec (tested initial.rip (ix r k) r.hi s))
  have start : Replay initial.rip (continuation initial) s (recordTrace initial l (r.start+k)) u := by
    rw [recordTrace,List.append_assoc]
    exact test.append call
  have fit : r.start + k < 16 := by
    have bound := input.data.ready.count
    have := choice.fit
    unfold Request.stop at bound
    omega
  have ends {v ys} (run : Discv5.Requirements.ResultRecord.X86_64.Completed u v ys) :
      ∃ z, Replay initial.rip (continuation initial) v (continueTrace initial ok) z ∧
        Inv l code initial flag (following r i n k ok) z ∧ Unchanged l (byteView s.mem) (byteView z.mem) := by
    obtain ⟨next,len,stable⟩ := Visit.returned o visit en run
    obtain ⟨z,tail,post,same⟩ := Group.continue_step o next choice len
    exact ⟨z,tail,post,stable.trans same⟩
  constructor
  · obtain ⟨v,ys,run,_⟩ := (links.record.termination (NodesSend.X86_64.recordAuthority auth) u en).1
    obtain ⟨z,tail,_⟩ := ends run
    exact ⟨_,_,.inspect start rfl run tail rfl⟩
  · intro e t path
    cases path with
    | inspect front len body suffix width =>
      obtain ⟨eq1,eq2⟩ := front.segment_unique start len
      rw [eq1] at body
      rw [eq2]
      obtain ⟨z,tail,post,same⟩ := ends body
      obtain ⟨rfl,rfl⟩ := suffix.segment_unique tail width
      exact ⟨.inspect fit same visit.args en visit.target visit.back host.text body,post⟩

end Discv5.NodesPack.X86_64
