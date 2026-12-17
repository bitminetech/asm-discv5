import ImportedProofs.Discv5NodesPack.ARM64Continue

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

structure ReadGrant (l : Layout) (code : Address → Prop)
    (initial : State) (r : Request) (k : Nat) (rec : Record) (s : State) : Prop where
  guard : (∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true)
  load : (∀ j : Site, (tested initial.pc (ix r k) r.hi s).mem.canExec (sitePC initial.pc j) 4 = true)
  read : s.mem.canRead (cell l.scratch.base (ix r k)) 8 = true
  mapping : NodesSend.ARM64.RecordMapping (inspectCall initial.pc l r k rec (tested initial.pc (ix r k) r.hi s))
  text : ∀ q, (Discv5.Requirements.ResultRecord.ARM64.codeExtent (inspectCall initial.pc l r k rec (tested initial.pc (ix r k) r.hi s))).Contains q → code q
  resume : ∀ v ys, Discv5.Requirements.ResultRecord.ARM64.Completed (inspectCall initial.pc l r k rec (tested initial.pc (ix r k) r.hi s)) v ys → (∀ j : Site, v.mem.canExec (sitePC initial.pc j) 4 = true)

variable {rec : Record} {ok : Bool}

theorem read_rule (o : Start l I R flag code initial) (w : Group l code initial flag r i k n 15 s) (choice : Choice r k rec ok)
    (host : ReadGrant l code initial r k rec s) :
    Total (Step c initial) (Audit c initial) (.read (r.start+k) rec ok) s
      (Inv l code initial flag (following r i n k ok)) := by
  have input := w.here.mem.inputs
  obtain ⟨test,atRead⟩ := Group.select o w host.guard
  have site : loopTarget (ix r k) r.hi = 17 :=
    if_neg (Nat.not_le_of_lt (fits_next input.data.ready choice.fit))
  rw [site] at atRead
  obtain ⟨call,visit⟩ := Group.inspect o atRead choice.fit choice.atIndex host.load host.read
  have en := visit.args.enter o.space input.valid host.mapping
  let u := (inspectCall initial.pc l r k rec (tested initial.pc (ix r k) r.hi s))
  have start : Replay initial.pc (continuation initial) s (recordTrace initial l (r.start+k)) u := by
    rw [recordTrace,List.append_assoc]
    exact test.append call
  have fit : r.start + k < 16 := by
    have bound := input.data.ready.count
    have := choice.fit
    unfold Request.stop at bound
    omega
  have ends {v ys} (run : Discv5.Requirements.ResultRecord.ARM64.Completed u v ys) :
      ∃ z, Replay initial.pc (continuation initial) v (continueTrace initial ok) z ∧
        Inv l code initial flag (following r i n k ok) z ∧ Unchanged l s.mem z.mem := by
    obtain ⟨next,len,stable⟩ := Visit.returned visit en run
    obtain ⟨z,tail,post,same⟩ := Group.continue_step o next choice len (host.resume _ _ run)
    exact ⟨z,tail,post,stable.trans same⟩
  constructor
  · obtain ⟨v,ys,run,_⟩ := (links.record.termination u en).1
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

end Discv5.NodesPack.ARM64
